#!/usr/bin/env python3
"""register32.py -- T36 feasibility (12 December 2026): the 32-bit register of the embedding field under D41-a, D42-a, D43-a, and the
rungs of the ladder biosphere -> biome -> ecosystem -> community -> population -> organism read against the external layers.

The register: a residue of Z/(2^32 + 1) stored as uint32, read in hexadecimal: bit 31 the hemisphere (read from the field by its
ten nearest training neighbours), bits 30-28 the climate cell (eight per hemisphere, by the rule below), then seven nibbles, each a
level of the same rule within its parent cell. The rule at a cell (R1-R7 of validation-design.md with the floor of D43-a): the
frame is the top eigenplane of the cell's residual; the level is a ring if the ladder excess is >= 0.30 and a sector is at least
four collision radii wide (theta_eff = 0.021), and then the digit is the sector from the origin rule (R3); otherwise the digit is
one of sixteen (eight at the climate level) codewords of a k-means fitted on the residual. A cell with fewer than 400 training
nodes takes the level's shared codebook (sixteen codewords fitted on the pooled residuals of all such cells at that level). The
residual handed to the next level is the cell residual minus what the level read (the plane projection for a ring, the codeword for
a codebook). [APPROX] throughout (float32 embeddings; seed 13); the dilation by 16 on the integer register is checked exactly.
Usage: python3 register32.py <nodes_global.npz> <external_table.npz> <census_03_2022.npz> <census_03_2024.npz> <outdir>"""
import sys, os, json, time, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/..')
from sklearn.cluster import KMeans
from sklearn.neighbors import KNeighborsClassifier, NearestNeighbors
from sklearn.metrics import adjusted_mutual_info_score as ami_score
from class_frames import ladder, support_gap, ph, THETA, SEED, MIN_TRAIN, EXCESS_RING
FLOOR = 4.0          # D43-a: a sector at least four collision radii wide
B1, B = 8, 16        # eight climate cells per hemisphere, sixteen per nibble below
DEPTH = 7            # nibbles after the climate nibble: 1 + 3 + 7 * 4 = 32 bits
N_MOD = 2 ** 32 + 1
t0 = time.time()
def log(*a): print(f'[{time.time()-t0:6.0f} s]', *a, flush=True)
def nidx(lon, lat): return np.round((np.asarray(lon) - 0.1) / 0.2).astype(np.int64) * 100000 + np.round((np.asarray(lat) - 0.1) / 0.2).astype(np.int64)
def unit(A): return A / np.maximum(np.linalg.norm(A, axis=1, keepdims=True), 1e-12)

# ---------------------------------------------------------------- the rule at one cell
def fit_level(R, rs, nsec):
    """R: the residual vectors of the cell's training nodes (n x 64). Returns the level's frame."""
    mu = R.mean(0); Rc = R - mu
    sub = rs.choice(len(Rc), min(len(Rc), 60000), replace=False)
    U, S, Vt = np.linalg.svd(Rc[sub], full_matrices=False); comp = Vt[:8]; Z = Rc[sub] @ comp.T
    lad = ladder(Z, rs); excess = lad[0][2] - lad[0][3]
    amp = float(np.hypot(Z[:, 0], Z[:, 1]).mean()); width = 2 * np.pi * amp / nsec / THETA
    ring = bool(excess >= EXCESS_RING and width >= FLOOR)
    th = ph(Z, 0); gap_deg, gap_end = support_gap(th); arc = gap_deg > 60
    origin = gap_end if arc else (np.angle(np.mean(np.exp(1j * th))) - np.pi / nsec)
    km = None if ring else KMeans(n_clusters=nsec, n_init=2, random_state=SEED).fit(Rc[rs.choice(len(Rc), min(len(Rc), 8000), replace=False)])
    return dict(mu=mu, comp=comp[:2], ring=ring, excess=float(excess), amp=amp, width=float(width), arc=bool(arc), origin=float(origin), km=km, n=int(len(R)))
def read_level(fr, R, nsec):
    """the digit and the residual handed down, for residual vectors R at the frame fr."""
    Rc = R - fr['mu']
    if fr['ring']:
        Z = Rc @ fr['comp'].T; th = np.arctan2(Z[:, 1], Z[:, 0])
        digit = np.floor(((th - fr['origin']) % (2 * np.pi)) / (2 * np.pi) * nsec).astype(int)
        return digit, Rc - Z @ fr['comp']
    digit = fr['km'].predict(Rc); return digit, Rc - fr['km'].cluster_centers_[digit]

# ---------------------------------------------------------------- data
nodes, ext_path, y22_path, y24_path, outdir = sys.argv[1:6]; os.makedirs(outdir, exist_ok=True); rs = np.random.RandomState(SEED)
d = np.load(nodes); X = unit(d['X'].astype(np.float32)); y = d['y']; lon = d['lon']; lat = d['lat']; n = len(X)
E = np.load(ext_path); pos = {int(v): i for i, v in enumerate(nidx(E['lon'], E['lat']))}; ie = np.array([pos.get(int(v), -1) for v in nidx(lon, lat)]); has_e = ie >= 0
def col(name, default=-1):
    out = np.full(n, default, dtype=E[name].dtype if E[name].dtype.kind in 'if' else object); out[has_e] = E[name][ie[has_e]]; return out
kop = col('koppen').astype(int); kop5 = np.where(kop < 1, -1, np.where(kop <= 3, 0, np.where(kop <= 7, 1, np.where(kop <= 16, 2, np.where(kop <= 28, 3, 4)))))
dw = col('dw2023').astype(int); cor = col('corine').astype(int); cdl = col('cdl').astype(int); ghsl = col('ghsl').astype(int); height = col('height').astype(float)
hcls = np.where(height < 0, -1, np.digitize(height, [1, 5, 10, 20, 30]))          # 0: no canopy, 1-5, 5-10, 10-20, 20-30, >30 m
from t30_external import CDL as CDL_NAME, GROUPS as CDL_GROUPS   # the crop groups of E11
cdl_group = np.array([CDL_GROUPS.index(CDL_NAME[int(c)]) if c >= 0 and int(c) in CDL_NAME else -1 for c in cdl])
cor1 = np.where(cor < 0, -1, cor // 100)                                              # CORINE level 1 (five), level 3 is cor itself
ycls = sorted(np.unique(y)); yi = np.array([ycls.index(v) for v in y])
A22 = np.load(y22_path); A24 = np.load(y24_path)
def match(lon2, lat2):
    p2 = {int(v): i for i, v in enumerate(nidx(lon2, lat2))}; hit = np.array([p2.get(int(v), -1) for v in nidx(lon, lat)]); return np.where(hit >= 0, hit, 0), hit >= 0
i22, ok22 = match(A22['lon'], A22['lat']); i24, ok24 = match(A24['lon'], A24['lat']); ok3 = ok22 & ok24
X22 = unit(A22['X'][i22].astype(np.float32)); X24 = unit(A24['X'][i24].astype(np.float32))
log(f'nodes {n}; external table at {has_e.sum()}; Koeppen {np.sum(kop > 0)}, DW {np.sum(dw >= 0)}, CORINE {np.sum(cor >= 0)}, CDL {np.sum(cdl >= 0)} (grouped {np.sum(cdl_group >= 0)}), height {np.sum(height >= 0)}, GHSL built {np.sum(ghsl > 0)}; 2022 and 2024 at {ok3.sum()}')
blk = (np.floor(lon / 0.5) * 10000 + np.floor(lat / 0.5)).astype(np.int64); ub = np.unique(blk); rs.shuffle(ub)
trb = set(ub[:int(0.7 * len(ub))].tolist()); tr = np.array([b in trb for b in blk]); te = ~tr; itr = np.flatnonzero(tr); ite = np.flatnonzero(te)
log(f'blocks {len(ub)}: training {tr.sum()}, held-out {te.sum()}')

# ---------------------------------------------------------------- level 0: the hemisphere, read from the field
sub = rs.choice(itr, 60000, replace=False)
hprobe = KNeighborsClassifier(n_neighbors=10).fit(X[sub], (lat[sub] < 0).astype(int))
def hemi(A): return hprobe.predict(A)
H = hemi(X); acc_h = float(np.mean(H[te] == (lat[te] < 0)))
log(f'hemisphere bit: 10-NN on the field, held-out accuracy {acc_h:.4f}')

# ---------------------------------------------------------------- the tower: fit on the training nodes
frames = {}            # (level, prefix tuple) -> frame
shared = {}            # level -> shared codebook
digits_tr = np.zeros((n, DEPTH + 1), int); res_tr = X.copy()
def prefix_key(i, level): return tuple(digits_tr[i, :level])
# level 1: eight climate cells per hemisphere
for h in (0, 1):
    m = tr & (H == h); frames[(1, (h,))] = fit_level(res_tr[m], rs, B1)
    digits_tr[m, 0], res_tr[m] = read_level(frames[(1, (h,))], res_tr[m], B1)
    f = frames[(1, (h,))]; log(f'level 1, hemisphere {"S" if h else "N"}: n {f["n"]}, ring {f["ring"]} (excess {f["excess"]:.2f}, width {f["width"]:.1f}), arc {f["arc"]}')
census = {1: dict(fitted=2, rings=sum(frames[(1, (h,))]['ring'] for h in (0, 1)), shared_cells=0, widths=[frames[(1, (h,))]['width'] for h in (0, 1)])}
def cell_ids(level):
    """integer id of the prefix (hemisphere, digits[:level]) for every node"""
    ids = H.astype(np.int64)
    for l in range(level): ids = ids * 16 + digits_tr[:, l]
    return ids
for level in range(2, DEPTH + 2):
    ids = cell_ids(level - 1); fitted = rings = 0; widths = []; small = np.zeros(n, bool)
    for c in np.unique(ids[tr]):
        m = tr & (ids == c)
        if m.sum() >= MIN_TRAIN:
            fr = fit_level(res_tr[m], rs, B); frames[(level, int(c))] = fr; fitted += 1; rings += fr['ring']; widths.append(fr['width'])
            digits_tr[m, level - 1], res_tr[m] = read_level(fr, res_tr[m], B)
        else: small |= m
    if small.any():
        km = KMeans(n_clusters=B, n_init=2, random_state=SEED).fit(res_tr[small][rs.choice(small.sum(), min(small.sum(), 20000), replace=False)]); shared[level] = km
        digits_tr[small, level - 1] = km.predict(res_tr[small]); res_tr[small] -= km.cluster_centers_[digits_tr[small, level - 1]]
    census[level] = dict(fitted=fitted, rings=rings, shared_cells=int(len(np.unique(ids[small]))) if small.any() else 0, shared_nodes=int(small.sum()), widths=widths)
    log(f'level {level}: {fitted} cells fitted ({rings} rings; widths {min(widths) if widths else 0:.1f}-{max(widths) if widths else 0:.1f}), {census[level]["shared_cells"]} small cells on the shared codebook ({small.sum()} nodes)')

# ---------------------------------------------------------------- read any embedding with the fitted register
def encode(A):
    h = hemi(A); dg = np.zeros((len(A), DEPTH + 1), int); R = A.copy()
    for hh in (0, 1):
        m = h == hh
        if m.any(): dg[m, 0], R[m] = read_level(frames[(1, (hh,))], R[m], B1)
    for level in range(2, DEPTH + 2):
        ids = h.astype(np.int64)
        for l in range(level - 1): ids = ids * 16 + dg[:, l]
        done = np.zeros(len(A), bool)
        for c in np.unique(ids):
            fr = frames.get((level, int(c)))
            if fr is None: continue
            m = ids == c; dg[m, level - 1], R[m] = read_level(fr, R[m], B); done |= m
        if (~done).any():
            km = shared.get(level)
            if km is None: dg[~done, level - 1] = 0
            else: dg[~done, level - 1] = km.predict(R[~done]); R[~done] -= km.cluster_centers_[dg[~done, level - 1]]
    reg = (h.astype(np.uint64) << np.uint64(31)) | (dg[:, 0].astype(np.uint64) << np.uint64(28))
    for l in range(1, DEPTH + 1): reg |= dg[:, l].astype(np.uint64) << np.uint64(4 * (DEPTH - l))
    return h, dg, reg.astype(np.uint32)
H23, D23, REG = encode(X); assert np.array_equal(D23[tr], digits_tr[tr]) and np.array_equal(H23, H)
H22, D22, REG22 = encode(X22); H24, D24, REG24 = encode(X24)
log('encoded 2023, 2022, 2024')
np.savez_compressed(os.path.join(outdir, 'register32.npz'), reg=REG, hemi=H23, digits=D23, lon=lon, lat=lat, y=y, reg2022=REG22, reg2024=REG24, ok3=ok3, test=te)

# ---------------------------------------------------------------- the dilation by sixteen on the integer register, exactly
m = REG.astype(np.int64); shifted = ((m << 4) & 0xffffffff) - (m >> 28)          # the negacyclic nibble shift
assert np.all((16 * m) % N_MOD == shifted % N_MOD), 'dilation'
ord16 = next(k for k in range(1, 100) if pow(16, k, N_MOD) == 1)
dil = dict(modulus=N_MOD, order_of_16=ord16, pow16_4_is_2_16=pow(16, 4, N_MOD) == 2 ** 16, pow16_8_is_minus_one=pow(16, 8, N_MOD) == N_MOD - 1, negacyclic_shift_checked_on=int(len(m)))
log(f'dilation: 16 has order {ord16} in Z/(2^32+1); 16^4 = 2^16 {dil["pow16_4_is_2_16"]}, 16^8 = -1 {dil["pow16_8_is_minus_one"]}; the negacyclic nibble shift holds on every register')

json.dump(dict(hemisphere_accuracy=acc_h, dilation=dil, census={str(k): {kk: (vv if not isinstance(vv, list) else [round(float(x), 2) for x in vv]) for kk, vv in v.items()} for k, v in census.items()}, n_train=int(tr.sum()), n_test=int(te.sum())), open(os.path.join(outdir, 'register32_tower.json'), 'w'), indent=1)
log('tower written; the rungs are read by register32_metrics.py')
