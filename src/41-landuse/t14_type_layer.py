"""t14_type_layer.py -- T14 of the 41-landuse blueprint: the region-conditioned type layer (hypothesis Y1) and the regional class
rings of crop and bare (the D19 push of 9 December).
Y1: within each (class, L2 sector) cell of the register of record, a local frame is fitted per continent by the frozen rule R1-R5
(class_frames.fit_frame: PCA, the ladder test, plane-1 excess >= 0.30 for a ring); for every pair of continents with at least 400
nodes each in the cell, the smaller principal angle between the two top planes and the phase agreement (the resultant of the phase
difference on the union of the two continents' nodes, the better of the two orientations, as M2). Accept (blueprint T14): the smaller
principal angle <= 30 degrees and the phase agreement >= 0.6 in the tree and crop cells -> Y1 positive, L3 = type; else negative.
Read per cell pair (protocol D-8). Where a cell is coherent, one pooled local frame is fitted on the cell and read against canopy
height (tree) and the CDL crop groups (crop, US nodes) beside twelve k-means clusters on the same nodes.
Regional class rings: per continent, the class frame of crop and of bare fitted on that continent alone (D19: crop locks on Africa
0.56 and North America 0.53, bare on Asia 0.47 and North America 0.34); the two locking frames compared by the same angle and
agreement; each locking frame read against latitude, the Koeppen group and, for North American crop, the CDL groups.
Chart-grade [approx] throughout. Usage: python3 t14_type_layer.py --nodes nodes_global.npz --register register_global.npz
--ext external_table.npz --classframes <dir of class_frames.py> --out t14_global"""
import argparse, json, time, os, sys, itertools
import numpy as np
from sklearn.cluster import KMeans
from sklearn.metrics import adjusted_mutual_info_score as AMI
from design import B2   # D37-a

SEED = 13; MIN_CELL = 400; ANGLE_MAX = 30.0; AGREE_MIN = 0.6
NAMES = {10: 'tree', 20: 'shrub', 30: 'grass', 40: 'crop', 50: 'built', 60: 'bare', 70: 'snow', 80: 'water', 90: 'wetland', 100: 'moss'}
CONTS = ['Africa', 'Asia', 'Europe', 'North America', 'Oceania', 'South America']
# the CDL crop groups of App. B (the table of t30_external.py, copied)
CDLMAP = {}
for c in (1, 4, 13, 21, 22, 23, 24, 25, 27, 28, 29, 30, 205): CDLMAP[c] = 'cereals'
for c in (5, 6, 31, 32, 33, 34, 35, 38, 10): CDLMAP[c] = 'oilseeds'
for c in (42, 51, 52, 53): CDLMAP[c] = 'pulses'
for c in (12, 41, 43, 46, 47, 48, 49, 50, 54, 57, 206, 207, 208, 209, 213, 214, 216, 219, 221, 222, 227, 229, 243, 244, 245, 246, 247): CDLMAP[c] = 'root and vegetable'
for c in (55, 66, 67, 68, 69, 71, 72, 74, 75, 76, 77, 204, 210, 211, 212, 215, 217, 218, 220, 223, 242, 250): CDLMAP[c] = 'orchard and vine'
CDLMAP[3] = 'rice'
for c in (36, 37, 58, 59, 60, 176, 224): CDLMAP[c] = 'forage and pasture'
CDLMAP[61] = 'fallow'
GROUPS = ['cereals', 'oilseeds', 'pulses', 'root and vegetable', 'orchard and vine', 'rice', 'forage and pasture', 'fallow']
GROUP = {**{k: 'A' for k in range(1, 4)}, **{k: 'B' for k in range(4, 8)}, **{k: 'C' for k in range(8, 17)}, **{k: 'D' for k in range(17, 29)}, **{k: 'E' for k in range(29, 31)}}
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

def key(lon, lat): return np.round(lon, 6) * 1000 + np.round(lat, 6) / 1000

def principal_angle(Pa, Pb):
    """smaller principal angle (degrees) between the 2-planes spanned by the rows of Pa and Pb (orthonormal rows)."""
    s = np.linalg.svd(Pa @ Pb.T, compute_uv=False); return float(np.degrees(np.arccos(np.clip(s.max(), -1, 1))))

def phase(fr, X):
    Z = (X - fr['mu']) @ fr['comp'].T; return np.arctan2(Z[:, 1], Z[:, 0])

def agreement(fa, fb, X):
    ta = phase(fa, X); tb = phase(fb, X); return float(max(abs(np.mean(np.exp(1j * (ta - s * tb)))) for s in (1, -1)))

def excess(fr): return float(fr['ladder'][0][2] - fr['ladder'][0][3])

def sector_of(fr, X):
    th = phase(fr, X); return np.floor(((th - fr['origin']) % (2*np.pi)) / (2*np.pi) * B2).astype(int)

def r2_means(d, v):
    mu = v.mean(); ss = ((v - mu) ** 2).sum()
    if ss == 0: return 0.0
    w = sum(((v[d == u] - v[d == u].mean()) ** 2).sum() for u in np.unique(d)); return float(1 - w / ss)

def main():
    ap = argparse.ArgumentParser()
    for k in ('nodes', 'register', 'ext', 'classframes', 'out'): ap.add_argument('--' + k, required=True)
    ap.add_argument('--classes', default='10,40,30,60'); a = ap.parse_args(); CLASSES = [int(v) for v in a.classes.split(',')]; os.makedirs(a.out, exist_ok=True); t0 = time.time()
    sys.path.insert(0, a.classframes); import class_frames as CF
    N = np.load(a.nodes); X = N['X'].astype(np.float32); y = N['y']; lon = N['lon']; lat = N['lat']; n = len(y)
    Rg = np.load(a.register); rk = key(Rg['lon'], Rg['lat']); o = np.argsort(rk); p = np.searchsorted(rk[o], key(lon, lat)); rix = o[np.clip(p, 0, len(o)-1)]
    has = np.isclose(rk[rix], key(lon, lat)); s2 = np.where(has, Rg['digits'][rix, 1], -1)
    E = np.load(a.ext); ek = key(E['lon'], E['lat']); eo = np.argsort(ek); ep = np.searchsorted(ek[eo], key(lon, lat)); eix = eo[np.clip(ep, 0, len(eo)-1)]
    assert np.allclose(ek[eix], key(lon, lat)); height = E['height'][eix]; cdl = E['cdl'][eix]; kop = E['koppen'][eix]
    cont = CF.continent(lon, lat); rs = np.random.RandomState(SEED)
    cgrp = np.array([GROUPS.index(CDLMAP[c]) if c in CDLMAP else -1 for c in cdl])
    res = dict(cells={}, summary={}, regional={})
    print(f'nodes {n}; with register {has.sum()}', flush=True)

    # ===================== Y1: local frames per continent within (class, sector) cells
    for cls in CLASSES:
        for s in range(B2):
            cell = (y == cls) & (s2 == s)
            per = {c: np.flatnonzero(cell & (cont == c)) for c in CONTS}; per = {c: i for c, i in per.items() if len(i) >= MIN_CELL}
            if len(per) < 2: continue
            fr = {c: CF.fit_frame(X[i], np.random.RandomState(SEED)) for c, i in per.items()}
            pairs = {}
            for ca, cb in itertools.combinations(per, 2):
                U = np.concatenate([per[ca], per[cb]])
                pairs[f'{ca}|{cb}'] = dict(angle=principal_angle(fr[ca]['comp'][:2], fr[cb]['comp'][:2]), agree=agreement(fr[ca], fr[cb], X[U]),
                                          ring_a=bool(fr[ca]['ring']), ring_b=bool(fr[cb]['ring']))
                pairs[f'{ca}|{cb}']['coherent'] = bool(pairs[f'{ca}|{cb}']['angle'] <= ANGLE_MAX and pairs[f'{ca}|{cb}']['agree'] >= AGREE_MIN)
            entry = dict(n=int(cell.sum()), continents={c: dict(n=int(len(i)), excess=round(excess(fr[c]), 3), ring=bool(fr[c]['ring']), arc=bool(fr[c]['arc']), var=round(fr[c]['var'], 3)) for c, i in per.items()},
                         pairs=pairs, coherent_pairs=int(sum(v['coherent'] for v in pairs.values())), n_pairs=len(pairs))
            entry['coherent'] = bool(entry['coherent_pairs'] == entry['n_pairs'])
            # the pooled local frame and its readout, where the cell is coherent (and, for the record, where it is not)
            U = np.concatenate(list(per.values())); fp = CF.fit_frame(X[U], np.random.RandomState(SEED)); sec = sector_of(fp, X[U])
            km = KMeans(B2, n_init=2, random_state=SEED).fit(X[U][np.random.RandomState(SEED).choice(len(U), min(len(U), 8000), replace=False)]).predict(X[U])
            entry['pooled'] = dict(excess=round(excess(fp), 3), ring=bool(fp['ring']), arc=bool(fp['arc']))
            if cls == 10:
                h = height[U]; ok = h >= 0
                if ok.sum() >= 400: entry['pooled']['height_R2_sector'] = r2_means(sec[ok], h[ok]); entry['pooled']['height_R2_kmeans'] = r2_means(km[ok], h[ok]); entry['pooled']['n_height'] = int(ok.sum())
            if cls == 40:
                g = cgrp[U]; ok = g >= 0
                if ok.sum() >= 40 and len(np.unique(g[ok])) >= 2: entry['pooled']['cdl_AMI_sector'] = float(AMI(g[ok], sec[ok])); entry['pooled']['cdl_AMI_kmeans'] = float(AMI(g[ok], km[ok])); entry['pooled']['n_cdl'] = int(ok.sum())
            res['cells'][f'{NAMES[cls]}|{s}'] = entry
            pc = ' '.join(f"{c[:2]}:{v['n']}/{v['excess']:.2f}{'R' if v['ring'] else '-'}" for c, v in entry['continents'].items())
            pp = ' '.join(f"{k.split('|')[0][:2]}-{k.split('|')[1][:2]}:{v['angle']:.0f}/{v['agree']:.2f}" for k, v in pairs.items())
            print(f"{NAMES[cls]:5s} s{s:2d} n={entry['n']:6d} | {pc} | {pp} | coherent {entry['coherent_pairs']}/{entry['n_pairs']} | pooled {entry['pooled']['excess']:.2f}{'R' if fp['ring'] else '-'} {entry['pooled'].get('height_R2_sector', entry['pooled'].get('cdl_AMI_sector', ''))}  [{time.time()-t0:.0f} s]", flush=True)
    for cls in CLASSES:
        cells = {k: v for k, v in res['cells'].items() if k.startswith(NAMES[cls] + '|')}
        pairs = [p for v in cells.values() for p in v['pairs'].values()]
        res['summary'][NAMES[cls]] = dict(cells=len(cells), coherent_cells=int(sum(v['coherent'] for v in cells.values())), pairs=len(pairs), coherent_pairs=int(sum(p['coherent'] for p in pairs)),
                                          angle_median=float(np.median([p['angle'] for p in pairs])) if pairs else None, agree_median=float(np.median([p['agree'] for p in pairs])) if pairs else None,
                                          angle_le_30=int(sum(p['angle'] <= ANGLE_MAX for p in pairs)), agree_ge_06=int(sum(p['agree'] >= AGREE_MIN for p in pairs)),
                                          local_rings=int(sum(c['ring'] for v in cells.values() for c in v['continents'].values())), local_frames=int(sum(len(v['continents']) for v in cells.values())))
        print(NAMES[cls], res['summary'][NAMES[cls]], flush=True)

    # ===================== the regional class rings of crop and bare (D19)
    for cls in (40, 60):
        per = {}
        for c in CONTS:
            m = (y == cls) & (cont == c)
            if m.sum() < MIN_CELL: continue
            fr = CF.fit_frame(X[m], np.random.RandomState(SEED)); sec = sector_of(fr, X[m]); ex = excess(fr)
            d = dict(n=int(m.sum()), excess=round(ex, 3), ring=bool(fr['ring']), arc=bool(fr['arc']), gap_deg=fr['gap_deg'], var=round(fr['var'], 3))
            if fr['ring']:
                la = lat[m]; kg = kop[m]
                d['sector_median_lat'] = [round(float(np.median(la[sec == k])), 1) if (sec == k).sum() >= 40 else None for k in range(B2)]
                d['sector_dominant_group'] = []
                for k in range(B2):
                    mk = (sec == k) & (kg > 0)
                    if mk.sum() >= 40:
                        g, cnt = np.unique([GROUP[int(v)] for v in kg[mk]], return_counts=True); d['sector_dominant_group'].append([k, int(mk.sum()), str(g[cnt.argmax()]), round(float(cnt.max() / mk.sum()), 2)])
                kgv = kg > 0
                if kgv.sum() >= 400:
                    gl = np.array([GROUP[int(v)] for v in kg[kgv]]); d['koppen_AMI_sector'] = float(AMI(gl, sec[kgv]))
                    km = KMeans(B2, n_init=2, random_state=SEED).fit(X[m][np.random.RandomState(SEED).choice(m.sum(), min(m.sum(), 8000), replace=False)]).predict(X[m]); d['koppen_AMI_kmeans'] = float(AMI(gl, km[kgv]))
                if cls == 40 and c == 'North America':
                    g = cgrp[m]; ok = g >= 0
                    if ok.sum() >= 40: d['cdl_AMI_sector'] = float(AMI(g[ok], sec[ok])); d['cdl_AMI_kmeans'] = float(AMI(g[ok], km[ok])) if 'koppen_AMI_kmeans' in d else None; d['n_cdl'] = int(ok.sum())
            per[c] = (fr, d)
        lock = [c for c, (fr, d) in per.items() if fr['ring']]
        pairs = {}
        for ca, cb in itertools.combinations(lock, 2):
            U = np.flatnonzero((y == cls) & np.isin(cont, [ca, cb]))
            pairs[f'{ca}|{cb}'] = dict(angle=principal_angle(per[ca][0]['comp'][:2], per[cb][0]['comp'][:2]), agree=agreement(per[ca][0], per[cb][0], X[U]))
        res['regional'][NAMES[cls]] = dict(continents={c: d for c, (fr, d) in per.items()}, locking=lock, pairs=pairs)
        print(f"regional {NAMES[cls]}: " + ' '.join(f"{c[:2]}:{d['excess']:.2f}{'R' if d['ring'] else '-'}" for c, (fr, d) in per.items()) + f" | pairs {pairs}", flush=True)
        for c in lock: print('   ', c, {k: v for k, v in per[c][1].items() if k not in ('sector_median_lat', 'sector_dominant_group')}, per[c][1].get('sector_median_lat'), per[c][1].get('sector_dominant_group'), flush=True)
    json.dump(res, open(os.path.join(a.out, 't14_results.json'), 'w'), indent=1, default=lambda o: o.item() if hasattr(o, 'item') else str(o))
    print(f'[{time.time()-t0:.0f} s] written {a.out}/t14_results.json')

if __name__ == '__main__': main()
