"""t30_external.py -- T30 of the 41-landuse blueprint: the external validation of the layers (E10-E15; protocol M4-M8, M14, D-8).
Inputs: nodes_global.npz (the labelled census nodes and embeddings, T11), register_global.npz (the digits of record, T16),
sector_frames_global.npz (the frames of record, T12), frames_<continent>.npz (the leave-one-continent-out frames, T11),
external_table.npz (T29: CORINE 2018, CDL 2023, JRC seasonality, GHS-BUILT-C, GLAD height 2020, Dynamic World 2023), external_lucas.npz.
Populations: S1 held-out continents under the training-fold frame (the phase sector where the fold declares a ring, the fallback
k-means index refitted with seed 13 otherwise, as t13_koppen.py); S2 the test regions under the frame of record (held out from its fit).
Baselines (M14): k-means with 12 clusters at L2 and the 12 x 12 hierarchy at L2.L3, fitted on the same training nodes; parity = 0.9.
Crosswalks fixed here before the data were read (the table of App. B): CORINE level 3 -> WorldCover class, CDL code -> crop group.
Class digits: chart-grade [approx] (floats in the frames); the exact census objects are the counts.
Usage: python3 t30_external.py --nodes nodes_global.npz --register register_global.npz --frames sector_frames_global.npz
       --folds <dir with frames_<c>.npz> --ext external_table.npz --lucas external_lucas.npz --out t30_global"""
import argparse, json, time, os
import numpy as np
from sklearn.cluster import KMeans
from sklearn.metrics import normalized_mutual_info_score as NMI, adjusted_mutual_info_score as AMI, roc_auc_score
from scipy.stats import mannwhitneyu, spearmanr

from design import B2, B3   # D37-a
SEED = 13; MIN = 40; PARITY = 0.9; NPERM = 200
NAMES = {10: 'tree', 20: 'shrub', 30: 'grass', 40: 'crop', 50: 'built', 60: 'bare', 70: 'snow', 80: 'water', 90: 'wetland', 100: 'moss'}
REGIONS = {'Poland': (14.1, 24.2, 49.0, 54.9), 'Central Valley': (-123.1, -117.6, 34.8, 41.2), 'Mato Grosso': (-56.0, -53.0, -12.0, -9.0)}
CONTS = ['Africa', 'Asia', 'Europe', 'North America', 'Oceania', 'South America']
# --- App. B, table 1: CORINE level-3 code -> WorldCover class(es); a code with more than one class is excluded from M4's NMI.
CORINE = {111: [50], 112: [50], 121: [50], 122: [50], 123: [50], 124: [50], 131: [50, 60], 132: [50, 60], 133: [50], 141: [50, 30], 142: [50, 30],
          211: [40], 212: [40], 213: [40], 221: [40], 222: [40], 223: [40], 231: [30], 241: [40], 242: [40, 30], 243: [40, 10, 20, 30], 244: [40, 10],
          311: [10], 312: [10], 313: [10], 321: [30], 322: [20], 323: [20], 324: [10, 20], 331: [60], 332: [60], 333: [60], 334: [60, 20], 335: [70],
          411: [90], 412: [90], 421: [90], 422: [80, 60], 423: [60, 80], 511: [80], 512: [80], 521: [80], 522: [80], 523: [80]}
# --- App. B, table 2: CDL code -> crop group (cereals, oilseeds, pulses, root and vegetable, orchard and vine, rice, forage and pasture, fallow);
#     codes absent from the table (double crops, cotton, sugarcane, tobacco, mint, hops, non-crop) are excluded.
CDL = {}
for c in (1, 4, 13, 21, 22, 23, 24, 25, 27, 28, 29, 30, 205): CDL[c] = 'cereals'
for c in (5, 6, 31, 32, 33, 34, 35, 38, 10): CDL[c] = 'oilseeds'
for c in (42, 51, 52, 53): CDL[c] = 'pulses'
for c in (12, 41, 43, 46, 47, 48, 49, 50, 54, 57, 206, 207, 208, 209, 213, 214, 216, 219, 221, 222, 227, 229, 243, 244, 245, 246, 247): CDL[c] = 'root and vegetable'
for c in (55, 66, 67, 68, 69, 71, 72, 74, 75, 76, 77, 204, 210, 211, 212, 215, 217, 218, 220, 223, 242, 250): CDL[c] = 'orchard and vine'
CDL[3] = 'rice'
for c in (36, 37, 58, 59, 60, 176, 224): CDL[c] = 'forage and pasture'
CDL[61] = 'fallow'
GROUPS = ['cereals', 'oilseeds', 'pulses', 'root and vegetable', 'orchard and vine', 'rice', 'forage and pasture', 'fallow']

def continent(lon, lat):
    lon = np.asarray(lon); lat = np.asarray(lat); c = np.full(len(lon), 'Asia', dtype=object)
    na = (lon < -30) & ((lat > 15) | ((lat > 7) & (lon < -77))) | ((lon > -75) & (lon < -10) & (lat > 58))
    sa = (lon < -30) & ~na & (lat > -60)
    eu = ((lon >= -25) & (lon < 40) & (lat > 35.5)) | ((lon >= 40) & (lon < 60) & (lat > 42))
    eu &= ~((lon > 26) & (lat < 42) & (lon < 45)); eu &= ~((lon >= 7) & (lon < 12) & (lat < 37.5))
    af = ((lon >= -18) & (lon < 35) & (lat <= 35.5) & (lat > -36)) | ((lon >= 7) & (lon < 12) & (lat < 37.5) & (lat > 30)) | ((lon >= 35) & (lon < 52) & (lat < 15) & (lat > -36))
    oc = ((lon > 110) & (lat < -10)) | ((lon > 130) & (lat < 0)) | ((lon < -168) & (lat < 0))
    c[af] = 'Africa'; c[eu] = 'Europe'; c[oc] = 'Oceania'; c[na] = 'North America'; c[sa] = 'South America'; c[lat < -60] = 'Antarctica'; return c

def in_region(lon, lat, name):
    x0, x1, y0, y1 = REGIONS[name]; return (lon >= x0) & (lon <= x1) & (lat >= y0) & (lat <= y1)

def key(lon, lat): return np.round(lon, 6) * 1000 + np.round(lat, 6) / 1000   # one float key per node (distinct at 1e-6 degrees)

class Frame:
    """A class frame: mu, comp (4), comp2 (2), meta = [ring, arc, origin, ring2, arc2, origin2, amp]; the fallback centres km2/km3
    (from the frame of record, or refitted on the training nodes when the fold stored none)."""
    def __init__(self, mu, comp, comp2, meta, km2=None, km3=None):
        self.mu, self.comp, self.comp2 = mu, comp, comp2
        self.ring, self.arc, self.origin, self.ring2, self.arc2, self.origin2 = bool(meta[0]), bool(meta[1]), float(meta[2]), bool(meta[3]), bool(meta[4]), float(meta[5])
        self.km2, self.km3 = km2, km3
    def fit_fallbacks(self, Xtr, rs):
        R = Xtr - self.mu; Z = R @ self.comp.T; R2 = R - Z @ self.comp
        sub = rs.choice(len(R), min(len(R), 8000), replace=False)
        if not self.ring and self.km2 is None: self.km2 = KMeans(B2, n_init=2, random_state=SEED).fit(R[sub]).cluster_centers_
        if not self.ring2 and self.km3 is None: self.km3 = KMeans(B3, n_init=2, random_state=SEED).fit(R2[sub]).cluster_centers_
    def encode(self, X):
        R = X - self.mu; Z = R @ self.comp.T; th = np.arctan2(Z[:, 1], Z[:, 0])
        L2 = np.floor(((th - self.origin) % (2*np.pi)) / (2*np.pi) * B2).astype(int) if self.ring else nearest(R, self.km2)
        R2 = R - Z @ self.comp; Z2 = R2 @ self.comp2.T; th2 = np.arctan2(Z2[:, 1], Z2[:, 0])
        L3 = np.floor(((th2 - self.origin2) % (2*np.pi)) / (2*np.pi) * B3).astype(int) if self.ring2 else nearest(R2, self.km3)
        return L2, L3, (th - self.origin) % (2*np.pi)

def nearest(R, C):
    out = np.empty(len(R), int)
    for a in range(0, len(R), 20000):
        d = ((R[a:a+20000, None, :] - C[None]) ** 2).sum(-1); out[a:a+20000] = d.argmin(1)
    return out

def record_frames(path):
    f = np.load(path); fr = {}
    for cls in NAMES:
        if f'mu_{cls}' not in f.files: continue
        fr[cls] = Frame(f[f'mu_{cls}'], f[f'comp_{cls}'], f[f'comp2_{cls}'], f[f'meta_{cls}'],
                        f[f'km2_{cls}'] if len(f[f'km2_{cls}']) else None, f[f'km3_{cls}'] if len(f[f'km3_{cls}']) else None)
    return fr

def fold_frames(path):
    f = np.load(path); fr = {}
    for cls in NAMES:
        if f'mu_{cls}' in f.files: fr[cls] = Frame(f[f'mu_{cls}'], f[f'comp_{cls}'], f[f'comp2_{cls}'], f[f'meta_{cls}'])
    return fr

class Baseline:
    """k-means with 12 clusters (L2) and the 12 x 12 hierarchy (L2.L3) on the training nodes of the class."""
    def __init__(self, Xtr, rs):
        sub = rs.choice(len(Xtr), min(len(Xtr), 8000), replace=False); X = Xtr[sub]
        self.k1 = KMeans(B2, n_init=2, random_state=SEED).fit(X); lab = self.k1.labels_
        self.k2 = [KMeans(min(B3, max(1, (lab == j).sum())), n_init=2, random_state=SEED).fit(X[lab == j]) if (lab == j).sum() >= B3 else None for j in range(B2)]
    def encode(self, X):
        a = self.k1.predict(X); b = np.zeros(len(X), int)
        for j in range(B2):
            m = a == j
            if m.any() and self.k2[j] is not None: b[m] = self.k2[j].predict(X[m])
        return a, a * B3 + b

def purity(d, lab):
    tot = 0
    for v in np.unique(d):
        m = d == v; u, c = np.unique(lab[m], return_counts=True); tot += c.max()
    return tot / len(d)

def nmi_block(d2, d3, lab, b2, b3, rs, what='NMI'):
    f = NMI if what == 'NMI' else AMI
    out = dict(n=int(len(lab)), L2=float(f(lab, d2)), L3=float(f(lab, d3)), km2=float(f(lab, b2)), km3=float(f(lab, b3)),
               purity_L2=float(purity(d2, lab)), purity_L3=float(purity(d3, lab)), purity_km2=float(purity(b2, lab)), purity_km3=float(purity(b3, lab)))
    null = [f(lab, rs.permutation(d2)) for _ in range(NPERM)]; out['null99_L2'] = float(np.percentile(null, 99))
    out['parity_L2'] = bool(out['L2'] >= PARITY * out['km2']); out['parity_L3'] = bool(out['L3'] >= PARITY * out['km3'])
    return out

def ring_adjacency(th, lab, parent_of, ring, min_n=MIN):
    """level-3 classes (>= min_n nodes) placed at their circular mean phase; pairs sharing a parent against pairs with different parents,
    the circular distance in sectors; one-sided Mann-Whitney (same-parent smaller)."""
    if not ring: return dict(applicable=False)
    cls = [c for c in np.unique(lab) if (lab == c).sum() >= min_n]
    pos = {c: np.angle(np.mean(np.exp(1j * th[lab == c]))) for c in cls}
    same, diff = [], []
    for i, a in enumerate(cls):
        for b in cls[i+1:]:
            d = abs((pos[a] - pos[b] + np.pi) % (2*np.pi) - np.pi) / (2*np.pi) * B2
            (same if parent_of(a) == parent_of(b) else diff).append(d)
    out = dict(applicable=True, classes=[int(c) for c in cls], positions={int(c): round(float(pos[c] / (2*np.pi) * B2), 2) for c in cls},
               n_same=len(same), n_diff=len(diff), mean_same=float(np.mean(same)) if same else None, mean_diff=float(np.mean(diff)) if diff else None)
    if len(same) >= 2 and len(diff) >= 2: out['p'] = float(mannwhitneyu(same, diff, alternative='less').pvalue)
    return out

def r2_means(d, y):
    """share of the variance of y explained by the means of the cells of d (between / total), on the same nodes."""
    mu = y.mean(); ss = ((y - mu) ** 2).sum()
    if ss == 0: return 0.0
    within = 0.0
    for v in np.unique(d):
        m = d == v; within += ((y[m] - y[m].mean()) ** 2).sum()
    return float(1 - within / ss)

def main():
    ap = argparse.ArgumentParser()
    for k in ('nodes', 'register', 'frames', 'folds', 'ext', 'lucas', 'out'): ap.add_argument('--' + k, required=True)
    a = ap.parse_args(); os.makedirs(a.out, exist_ok=True); t0 = time.time(); rs = np.random.RandomState(SEED)
    N = np.load(a.nodes); X = N['X'].astype(np.float32); y = N['y']; lon = N['lon']; lat = N['lat']; n = len(y)
    E = np.load(a.ext); ekey = key(E['lon'], E['lat']); order = np.argsort(ekey); pos = np.searchsorted(ekey[order], key(lon, lat)); ix = order[np.clip(pos, 0, len(order)-1)]
    assert np.allclose(ekey[ix], key(lon, lat)), 'node -> external table match failed'
    ext = {k: E[k][ix] for k in ('corine', 'cdl', 'gsw', 'ghsl', 'height', 'dw2023', 'cv18')}
    Rg = np.load(a.register); rkey = key(Rg['lon'], Rg['lat']); rorder = np.argsort(rkey); rpos = np.searchsorted(rkey[rorder], key(lon, lat))
    rix = rorder[np.clip(rpos, 0, len(rorder)-1)]; has_reg = np.isclose(rkey[rix], key(lon, lat))
    cont = continent(lon, lat); reg = {k: in_region(lon, lat, k) for k in REGIONS}; test = reg['Poland'] | reg['Central Valley'] | reg['Mato Grosso']
    rec = record_frames(a.frames)
    print(f'nodes {n}; with register {has_reg.sum()}; corine {(ext["corine"] >= 0).sum()}, cdl {(ext["cdl"] >= 0).sum()}, gsw {(ext["gsw"] >= 0).sum()}, ghsl {(ext["ghsl"] > 0).sum()}, height {(ext["height"] >= 0).sum()}', flush=True)
    res = dict(crosswalk_corine={str(k): v for k, v in CORINE.items()}, crosswalk_cdl={str(k): v for k, v in CDL.items()}, E10={}, E11={}, E12={}, E13={}, E14={}, E15={})

    # ---- the digits of record on the test regions (S2) and in sample; the digits of the Europe fold (S1) and of every fold
    def digits_record(cls, m):
        fr = rec[cls]; return fr.encode(X[m])
    folds = {c: fold_frames(os.path.join(a.folds, f'frames_{c.replace(" ", "_")}.npz')) for c in CONTS}
    def digits_fold(cls, c):
        """held-out continent c under the fold frame; returns (mask, L2, L3, theta, baseline L2, baseline L3)."""
        fr = folds[c].get(cls)
        if fr is None: return None
        te = (y == cls) & (cont == c); tr = (y == cls) & (cont != c) & (cont != 'Antarctica')
        if te.sum() < MIN or tr.sum() < 400: return None
        fr.fit_fallbacks(X[tr], np.random.RandomState(SEED)); L2, L3, th = fr.encode(X[te])
        bl = Baseline(X[tr], np.random.RandomState(SEED)); b2, b3 = bl.encode(X[te])
        return te, L2, L3, th, b2, b3, fr
    def baseline_record(cls):
        tr = (y == cls) & ~test; return Baseline(X[tr], np.random.RandomState(SEED))

    # ================= E10 / M4: CORINE within Europe: S1 Europe fold and S2 Poland
    cor = ext['corine']; has_cor = cor >= 0
    adm = {cls: [c for c, v in CORINE.items() if v == [cls]] for cls in NAMES}
    lvl2 = lambda c: c // 10
    for cls in (10, 20, 30, 40, 50, 60, 80, 90):
        for pop in ('S1 Europe', 'S2 Poland'):
            if pop == 'S1 Europe':
                d = digits_fold(cls, 'Europe')
                if d is None: continue
                te, L2, L3, th, b2, b3, fr = d; ring = fr.ring
            else:
                te = (y == cls) & reg['Poland']
                if te.sum() < MIN or cls not in rec: continue
                L2, L3, th = digits_record(cls, te); bl = baseline_record(cls); b2, b3 = bl.encode(X[te]); ring = rec[cls].ring
            c = cor[te]; ok = np.isin(c, adm[cls]); entry = dict(n_class=int(te.sum()), n_corine=int((c >= 0).sum()), n_admitted=int(ok.sum()), ring=bool(ring))
            if ok.sum() >= MIN and len(np.unique(c[ok])) >= 2:
                entry['level2'] = nmi_block(L2[ok], L2[ok] * B3 + L3[ok], lvl2(c[ok]), b2[ok], b3[ok], rs) if len(np.unique(lvl2(c[ok]))) >= 2 else dict(note='one level-2 class among the admitted codes')
                entry['level3'] = nmi_block(L2[ok], L2[ok] * B3 + L3[ok], c[ok], b2[ok], b3[ok], rs)
            if cls in (10, 40):
                strict = ok if cls == 10 else (c // 100 == 2)      # tree: 3.1.x; crop: 2.x.x (the protocol's letter)
                entry['adjacency_strict'] = ring_adjacency(th[strict], c[strict], lvl2, ring) if strict.sum() >= MIN else dict(applicable=False)
                allc = c >= 0
                entry['adjacency_open'] = ring_adjacency(th[allc], c[allc], lvl2, ring) if allc.sum() >= MIN else dict(applicable=False)
                if not ring:   # diagnostic on the top-plane phase of an unordered level
                    entry['adjacency_open_phase_diagnostic'] = ring_adjacency(th[allc], c[allc], lvl2, True)
            res['E10'][f'{NAMES[cls]}|{pop}'] = entry
            print(f'E10 {NAMES[cls]:8s} {pop:10s} n={te.sum():6d} corine={entry["n_corine"]:5d} adm={entry["n_admitted"]:5d} ring={ring} ' + (f'L2 {entry["level3"]["L2"]:.3f} km {entry["level3"]["km2"]:.3f} | L3 {entry["level3"]["L3"]:.3f} km {entry["level3"]["km3"]:.3f} null {entry["level3"]["null99_L2"]:.3f}' if 'level3' in entry else '-'), flush=True)

    # ================= E11 / M5: crop digits against CDL groups: S2 Central Valley (box, and the 18 counties) and all US crop nodes (in sample)
    cdl = ext['cdl']; grp = np.full(n, '', dtype=object)
    for code, g in CDL.items(): grp[cdl == code] = g
    gid = np.array([GROUPS.index(g) if g else -1 for g in grp])
    bl40 = baseline_record(40)
    for pop, m in (('S2 Central Valley box', (y == 40) & reg['Central Valley']), ('S2 18 counties', (y == 40) & (ext['cv18'] == 1)), ('US in sample', (y == 40) & (cdl >= 0) & ~test)):
        if m.sum() < MIN: res['E11'][pop] = dict(n=int(m.sum()), note='below the minimum'); continue
        L2, L3, th = digits_record(40, m); b2, b3 = bl40.encode(X[m]); g = gid[m]; ok = g >= 0
        entry = dict(n_crop=int(m.sum()), n_cdl=int((cdl[m] >= 0).sum()), n_grouped=int(ok.sum()), groups={GROUPS[k]: int((g == k).sum()) for k in range(len(GROUPS)) if (g == k).sum()}, ring=bool(rec[40].ring))
        if ok.sum() >= MIN and len(np.unique(g[ok])) >= 2:
            entry['groups_metric'] = nmi_block(L2[ok], L2[ok] * B3 + L3[ok], g[ok], b2[ok], b3[ok], rs, what='AMI')
            entry['adjacency'] = ring_adjacency(th[ok], cdl[m][ok], lambda c: CDL[c], rec[40].ring)
            entry['adjacency_phase_diagnostic'] = ring_adjacency(th[ok], cdl[m][ok], lambda c: CDL[c], True)
        res['E11'][pop] = entry
        print(f'E11 {pop:22s} crop={m.sum():6d} cdl={entry["n_cdl"]:5d} grouped={entry["n_grouped"]:5d} ' + (f'AMI L2 {entry["groups_metric"]["L2"]:.3f} km {entry["groups_metric"]["km2"]:.3f} | L3 {entry["groups_metric"]["L3"]:.3f} km {entry["groups_metric"]["km3"]:.3f} purity {entry["groups_metric"]["purity_L2"]:.3f}/{entry["groups_metric"]["purity_km2"]:.3f}' if 'groups_metric' in entry else '-'), flush=True)
    Lu = np.load(a.lucas); res['E11']['LUCAS'] = dict(n_matches=int(sum(1 for k in Lu.files if k == 'lc' and len(Lu[k]) or 0)) if 'lc' in Lu.files else {k: int(np.asarray(Lu[k]).size) for k in Lu.files}, note='48 matches within 100 m; M5 on the Polish pixels is T17')

    # ================= E12 / M6: canopy height on tree nodes: held-out continents (S1) and the Mato Grosso box (S2)
    h = ext['height']
    for c in CONTS:
        d = digits_fold(10, c)
        if d is None: continue
        te, L2, L3, th, b2, b3, fr = d; hh = h[te]; ok = hh >= 0
        if ok.sum() < MIN: continue
        idx = L2[ok]; med = np.array([np.median(hh[ok][idx == k]) if (idx == k).sum() >= MIN else np.nan for k in range(B2)]); ks = np.where(np.isfinite(med))[0]
        res['E12'][c] = dict(n=int(ok.sum()), ring=bool(fr.ring), arc=bool(fr.arc), median_height=float(np.median(hh[ok])),
                             R2_L2=r2_means(L2[ok], hh[ok]), R2_L3=r2_means(L2[ok] * B3 + L3[ok], hh[ok]), R2_km2=r2_means(b2[ok], hh[ok]), R2_km3=r2_means(b3[ok], hh[ok]),
                             spearman_sector_vs_median=(float(spearmanr(ks, med[ks]).correlation) if (fr.ring and len(ks) >= 4) else None), sector_medians=[None if not np.isfinite(v) else round(float(v), 1) for v in med])
        e = res['E12'][c]; print(f'E12 {c:14s} n={e["n"]:6d} ring={fr.ring} R2 L2 {e["R2_L2"]:.3f} km {e["R2_km2"]:.3f} | L3 {e["R2_L3"]:.3f} km {e["R2_km3"]:.3f} spearman {e["spearman_sector_vs_median"]}', flush=True)
    m = (y == 10) & reg['Mato Grosso'] & (h >= 0)
    if m.sum() >= MIN:
        L2, L3, th = digits_record(10, m); b2, b3 = baseline_record(10).encode(X[m])
        res['E12']['S2 Mato Grosso'] = dict(n=int(m.sum()), ring=bool(rec[10].ring), R2_L2=r2_means(L2, h[m]), R2_L3=r2_means(L2 * B3 + L3, h[m]), R2_km2=r2_means(b2, h[m]), R2_km3=r2_means(b3, h[m]), median_height=float(np.median(h[m])))
        e = res['E12']['S2 Mato Grosso']; print(f'E12 Mato Grosso    n={e["n"]:6d} R2 L2 {e["R2_L2"]:.3f} km {e["R2_km2"]:.3f} | L3 {e["R2_L3"]:.3f} km {e["R2_km3"]:.3f}', flush=True)

    # ================= E13 / M7: water seasonality: permanent (>= 10 months) against seasonal, held-out continents
    gs = ext['gsw']
    for c in CONTS:
        d = digits_fold(80, c)
        if d is None: continue
        te, L2, L3, th, b2, b3, fr = d; s = gs[te]; ok = s >= 0; perm = (s[ok] >= 10).astype(int)
        if ok.sum() < MIN or perm.min() == perm.max() or min(perm.sum(), len(perm) - perm.sum()) < 10: res['E13'][c] = dict(n=int(ok.sum()), n_seasonal=int((perm == 0).sum()), note='too few of one class'); continue
        tr = (y == 80) & (cont != c) & (cont != 'Antarctica'); L2tr, _, _ = fr.encode(X[tr]); b2tr, _ = Baseline(X[tr], np.random.RandomState(SEED)).encode(X[tr]) if False else (None, None)
        str_ = gs[tr]; oktr = str_ >= 0; ptr = (str_[oktr] >= 10).astype(int)
        rate = np.array([ptr[L2tr[oktr] == k].mean() if (L2tr[oktr] == k).sum() >= 10 else ptr.mean() for k in range(B2)])
        auc_idx = max(roc_auc_score(perm, L2[ok]), roc_auc_score(perm, -L2[ok])) if fr.ring else None
        auc_rate = float(roc_auc_score(perm, rate[L2[ok]]))
        # k-means rule: cluster rates learned on the training fold
        blw = Baseline(X[tr], np.random.RandomState(SEED)); btr, _ = blw.encode(X[tr]); krate = np.array([ptr[btr[oktr] == k].mean() if (btr[oktr] == k).sum() >= 10 else ptr.mean() for k in range(B2)])
        auc_km = float(roc_auc_score(perm, krate[b2[ok]]))
        res['E13'][c] = dict(n=int(ok.sum()), n_seasonal=int((perm == 0).sum()), ring=bool(fr.ring), auc_monotone_sector=(float(auc_idx) if auc_idx is not None else None), auc_sector_rate=auc_rate, auc_kmeans_rate=auc_km)
        e = res['E13'][c]; print(f'E13 {c:14s} n={e["n"]:5d} seasonal={e["n_seasonal"]:4d} ring={fr.ring} AUC monotone {e["auc_monotone_sector"]} rate {auc_rate:.3f} km {auc_km:.3f}', flush=True)

    # ================= E14 / M8: built digits against GHS-BUILT-C (residential 11-15 / non-residential 21-25; the residential height classes), held-out folds pooled
    gh = ext['ghsl']; pooled = dict(d2=[], d3=[], b2=[], b3=[], g=[])
    for c in CONTS:
        d = digits_fold(50, c)
        if d is None: continue
        te, L2, L3, th, b2, b3, fr = d; g = gh[te]; ok = (g >= 11) & (g <= 25)
        for k, v in zip(('d2', 'd3', 'b2', 'b3', 'g'), (L2[ok], L2[ok] * B3 + L3[ok], b2[ok], b3[ok], g[ok])): pooled[k].append(v)
    if pooled['g']:
        d2, d3, b2, b3, g = [np.concatenate(pooled[k]) for k in ('d2', 'd3', 'b2', 'b3', 'g')]
        resnon = (g >= 21).astype(int); hcls = g % 10
        res['E14']['pooled held-out'] = dict(n=int(len(g)), n_nonres=int(resnon.sum()), classes={int(k): int((g == k).sum()) for k in np.unique(g)},
            res_vs_nonres=nmi_block(d2, d3, resnon, b2, b3, rs, what='AMI') if 0 < resnon.sum() < len(g) else None,
            height_class=nmi_block(d2, d3, hcls, b2, b3, rs, what='AMI') if len(np.unique(hcls)) >= 2 else None)
        e = res['E14']['pooled held-out']; print(f'E14 built n={e["n"]} nonres={e["n_nonres"]} res/nonres AMI L2 {e["res_vs_nonres"]["L2"]:.3f} km {e["res_vs_nonres"]["km2"]:.3f} purity {e["res_vs_nonres"]["purity_L2"]:.3f}/{e["res_vs_nonres"]["purity_km2"]:.3f} | height AMI L2 {e["height_class"]["L2"]:.3f} km {e["height_class"]["km2"]:.3f}', flush=True)
    m = (y == 50) & (gh >= 11) & (gh <= 25)
    if m.sum() >= MIN:
        L2, L3, th = digits_record(50, m); b2, b3 = baseline_record(50).encode(X[m]); g = gh[m]
        res['E14']['record in sample'] = dict(n=int(m.sum()), res_vs_nonres=nmi_block(L2, L2 * B3 + L3, (g >= 21).astype(int), b2, b3, rs, what='AMI'), height_class=nmi_block(L2, L2 * B3 + L3, g % 10, b2, b3, rs, what='AMI'))

    # ================= E15: crosswalks: Dynamic World 2023 and CORINE level 1 placed on the register of record by sector co-occurrence
    DW = ['water', 'trees', 'grass', 'flooded', 'crops', 'shrub', 'built', 'bare', 'snow']
    dw = ext['dw2023']
    for cls in rec:
        m = (y == cls) & has_reg
        if m.sum() < 400: continue
        L2 = Rg['digits'][rix[m], 1]; th = (L2 + 0.5) / B2 * 2 * np.pi; d = dw[m]; ok = d >= 0; entry = dict(n=int(m.sum()), ring=bool(rec[cls].ring), arc=bool(rec[cls].arc))
        if ok.sum() >= MIN:
            entry['dw_nmi_L2'] = float(NMI(d[ok], L2[ok])); entry['dw_agreement'] = None
            comp = np.zeros((B2, len(DW)), int)
            for s in range(B2):
                for j in range(len(DW)): comp[s, j] = int(((L2[ok] == s) & (d[ok] == j)).sum())
            entry['dw_composition'] = comp.tolist()
            entry['dw_labels'] = {DW[j]: dict(n=int((d[ok] == j).sum()), mean_sector=round(float((np.angle(np.mean(np.exp(1j * th[ok][d[ok] == j]))) % (2*np.pi)) / (2*np.pi) * B2), 2),
                                             resultant=round(float(abs(np.mean(np.exp(1j * th[ok][d[ok] == j])))), 3)) for j in range(len(DW)) if (d[ok] == j).sum() >= MIN}
        c1 = cor[m] // 100; okc = c1 > 0
        if okc.sum() >= MIN:
            entry['corine_l1_nmi_L2'] = float(NMI(c1[okc], L2[okc]))
            entry['corine_l1'] = {int(v): dict(n=int((c1[okc] == v).sum()), mean_sector=round(float((np.angle(np.mean(np.exp(1j * th[okc][c1[okc] == v]))) % (2*np.pi)) / (2*np.pi) * B2), 2),
                                             resultant=round(float(abs(np.mean(np.exp(1j * th[okc][c1[okc] == v])))), 3)) for v in np.unique(c1[okc]) if (c1[okc] == v).sum() >= MIN}
        res['E15'][NAMES[cls]] = entry
        print(f'E15 {NAMES[cls]:8s} n={entry["n"]:6d} NMI(L2;DW) {entry.get("dw_nmi_L2", float("nan")):.3f} ' + ' '.join(f'{k}:{v["n"]}@{v["mean_sector"]}({v["resultant"]})' for k, v in entry.get('dw_labels', {}).items()), flush=True)
    json.dump(res, open(os.path.join(a.out, 't30_results.json'), 'w'), indent=1, default=lambda o: o.item() if hasattr(o, 'item') else str(o))
    print(f'[{time.time()-t0:.0f} s] written {a.out}/t30_results.json')

if __name__ == '__main__': main()
