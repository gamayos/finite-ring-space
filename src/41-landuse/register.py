"""register.py -- the register of the 41-landuse paper under decisions D41-a to D47-a of 12 December 2026 (T37): the rule at every
level, the tower, the word and the class.

The word: a 32-bit unsigned integer per pixel, a residue of Z/(2^32 + 1), written as eight hexadecimal digits from the first level
down, its bits numbered from the most significant, bit 0, to the least, bit 31. Bit 0 is the hemisphere, registered from the field
by the vote of the ten nearest training nodes; bits 1-3 the biome digit (eight cells per hemisphere), the two together the first
hexadecimal digit; then the digits L2..L8, bits 4-31, each a level of the same rule within its parent prefix. The class is the first four digits (the leading sixteen
bits), written as the hemisphere letter, the biome digit and three hexadecimal digits (N53DA); as an integer the class is below
2^16, the two-digit prefix (hemisphere, biome, L2) below 2^8 and the first digit below 16, residues of the moduli 65537, 257, 17.
The four digits beyond the class (the last sixteen bits) are determined by the field by the same rule and lie beyond the coherence
horizon of this census; they are kept in the word and omitted from the class. The dilation by sixteen is the level operator:
16 m mod (2^32 + 1) moves every digit one place up, the first digit leaving and re-entering at the last place with a minus sign, so
that the next level becomes the first digit.

The rule at a prefix (R1-R7 of validation-design.md with the floor of D43-a): the frame is the top eigenplane of the prefix's
residual (principal components, seed 13); the level is a ring if the ladder excess of plane 1 is at least 0.30 and a sector is at
least four collision radii wide (theta_eff = 0.021 rad); then the digit is the sector of the phase from the origin of rule R3 (the
largest density gap on an arc, the circular mean on a circle), sixteen sectors of 22.5 degrees (eight of 45 degrees at the biome
level). Otherwise the digit is the nearest of sixteen (eight) codewords of a k-means on the residual. A prefix with fewer than 400
training nodes takes the level's shared codebook (sixteen codewords on the pooled residuals of all such prefixes at the level).
The residual handed to the next level is the prefix residual minus what the level registered (the plane projection for a ring, the
codeword for a codebook). [APPROX] throughout (float32 embeddings, seed 13); the arithmetic of the word is exact.
"""
import json, os, numpy as np
from sklearn.cluster import KMeans
from sklearn.neighbors import KNeighborsClassifier
from class_frames import ladder, support_gap, ph, THETA, SEED, MIN_TRAIN, EXCESS_RING

FLOOR = 4.0          # D43-a: a sector at least four collision radii wide
B1, B = 8, 16        # eight biome cells per hemisphere, sixteen per digit below
DEPTH = 7            # digits after the biome digit: 1 + 3 + 7 * 4 = 32 bits
CLASS_DEPTH = 3      # digits of the class after the biome digit: L2, L3, L4 (sixteen bits in all)
N_MOD = 2 ** 32 + 1  # the modulus of the word
TOWER = (17, 257, 65537, N_MOD)   # the Fermat moduli F2..F5: the digit, the registrable observation, the class, the word
HEMI = ('N', 'S')

def unit(A): return A / np.maximum(np.linalg.norm(A, axis=1, keepdims=True), 1e-12)

# ---------------------------------------------------------------- the rule at one prefix
def orientation(th, origin, lat, nsec):
    """the orientation convention (Definition D3): the digit increases with the median |latitude| of its sectors (Spearman >= 0)."""
    from scipy.stats import spearmanr
    digit = np.floor(((th - origin) % (2 * np.pi)) / (2 * np.pi) * nsec).astype(int)
    med = [(k, np.median(np.abs(lat[digit == k]))) for k in range(nsec) if (digit == k).sum() >= 40]
    if len(med) < 3: return 1.0
    rho = spearmanr([k for k, m in med], [m for k, m in med]).correlation
    return -1.0 if rho < 0 else 1.0

def fit_level(R, rs, nsec, lat=None):
    """R: the residual vectors of the prefix's training nodes (n x 64), lat their latitudes. Returns the level's frame (a dict of arrays and numbers)."""
    mu = R.mean(0); Rc = R - mu
    sub = rs.choice(len(Rc), min(len(Rc), 60000), replace=False)
    U, S, Vt = np.linalg.svd(Rc[sub], full_matrices=False); comp = Vt[:8].copy(); Z = Rc[sub] @ comp.T
    lad = ladder(Z, rs); excess = lad[0][2] - lad[0][3]
    amp = float(np.hypot(Z[:, 0], Z[:, 1]).mean()); width = 2 * np.pi * amp / nsec / THETA
    ring = bool(excess >= EXCESS_RING and width >= FLOOR)
    def origin_of(th):
        gap_deg, gap_end = support_gap(th); arc = gap_deg > 60
        return (gap_end if arc else (np.angle(np.mean(np.exp(1j * th))) - np.pi / nsec)), gap_deg, arc
    th = ph(Z, 0); origin, gap_deg, arc = origin_of(th); sign = 1.0
    if ring and lat is not None:
        sign = orientation(th, origin, np.asarray(lat)[sub], nsec)
        if sign < 0: comp[1] = -comp[1]; th = -th; origin, gap_deg, arc = origin_of(th)
    centres = None
    if not ring:
        km = KMeans(n_clusters=nsec, n_init=2, random_state=SEED).fit(Rc[rs.choice(len(Rc), min(len(Rc), 8000), replace=False)])
        centres = km.cluster_centers_.astype(np.float32)
    return dict(mu=mu.astype(np.float32), comp=comp[:2].astype(np.float32), ring=ring, excess=float(excess), ladder=[(int(k), int(m), float(r), float(nl)) for k, m, r, nl in lad],
                amp=amp, width=float(width), arc=bool(arc), gap_deg=float(gap_deg), origin=float(origin), flipped=bool(sign < 0), centres=centres, n=int(len(R)), nsec=int(nsec))

def nearest(centres, R):
    """index of the nearest centre for every row of R (chunked)."""
    out = np.empty(len(R), int)
    for a in range(0, len(R), 20000):
        D = ((R[a:a + 20000, None, :] - centres[None, :, :]) ** 2).sum(-1); out[a:a + 20000] = np.argmin(D, axis=1)
    return out

def read_level(fr, R):
    """the digit and the residual handed down, for residual vectors R at the frame fr."""
    Rc = R - fr['mu']; nsec = fr['nsec']
    if fr['ring']:
        Z = Rc @ fr['comp'].T; th = np.arctan2(Z[:, 1], Z[:, 0])
        digit = np.floor(((th - fr['origin']) % (2 * np.pi)) / (2 * np.pi) * nsec).astype(int)
        return digit, Rc - Z @ fr['comp']
    digit = nearest(fr['centres'], Rc); return digit, Rc - fr['centres'][digit]

# ---------------------------------------------------------------- the tower
def prefix_ids(h, digits, level):
    """integer id of the prefix (hemisphere, digits[:level]) for every node; level 0 is the hemisphere alone."""
    ids = np.asarray(h).astype(np.int64)
    for l in range(level): ids = ids * 16 + digits[:, l]
    return ids

def fit_tower(X, lat, rs, log=print, depth=DEPTH, probe_n=60000):
    """fit the hemisphere probe and the frames of every level on the training nodes X (unit vectors) with their latitude."""
    n = len(X); sub = rs.choice(n, min(n, probe_n), replace=False)
    probe = KNeighborsClassifier(n_neighbors=10).fit(X[sub], (lat[sub] < 0).astype(int))
    H = probe.predict(X); acc = float(np.mean(H == (lat < 0)))
    log(f'hemisphere: 10-NN probe on {len(sub)} training nodes; agreement with the sign of the latitude on the training nodes {acc:.4f}')
    frames = {}; shared = {}; digits = np.zeros((n, depth + 1), int); R = X.copy(); census = {}
    for h in (0, 1):
        m = H == h; fr = fit_level(R[m], rs, B1, lat[m]); frames[(1, int(h))] = fr; digits[m, 0], R[m] = read_level(fr, R[m])
        log(f'level 1 (biome), hemisphere {HEMI[h]}: n {fr["n"]}, ring {fr["ring"]} (excess {fr["excess"]:.2f}, width {fr["width"]:.1f} collision radii), arc {fr["arc"]}')
    census[1] = dict(fitted=2, rings=int(sum(frames[(1, h)]['ring'] for h in (0, 1))), shared_prefixes=0, shared_nodes=0, widths=[frames[(1, h)]['width'] for h in (0, 1)])
    for level in range(2, depth + 2):
        ids = prefix_ids(H, digits, level - 1); fitted = rings = 0; widths = []; small = np.zeros(n, bool)
        for c in np.unique(ids):
            m = ids == c
            if m.sum() >= MIN_TRAIN:
                fr = fit_level(R[m], rs, B, lat[m]); frames[(level, int(c))] = fr; fitted += 1; rings += fr['ring']; widths.append(fr['width'])
                digits[m, level - 1], R[m] = read_level(fr, R[m])
            else: small |= m
        if small.any():
            km = KMeans(n_clusters=B, n_init=2, random_state=SEED).fit(R[small][rs.choice(small.sum(), min(small.sum(), 20000), replace=False)])
            shared[level] = km.cluster_centers_.astype(np.float32)
            digits[small, level - 1] = nearest(shared[level], R[small]); R[small] -= shared[level][digits[small, level - 1]]
        census[level] = dict(fitted=fitted, rings=rings, shared_prefixes=int(len(np.unique(ids[small]))) if small.any() else 0, shared_nodes=int(small.sum()), widths=widths)
        log(f'level {level}: {fitted} prefixes fitted ({rings} rings; widths {min(widths) if widths else 0:.1f}-{max(widths) if widths else 0:.1f}), {census[level]["shared_prefixes"]} small prefixes on the shared codebook ({small.sum()} nodes)')
    return dict(probe=probe, frames=frames, shared=shared, depth=depth, census=census, hemisphere_train_agreement=acc, n_train=int(n))

def encode(model, A, residuals=False):
    """the word of every row of A (unit vectors): hemisphere, digits (n x (depth+1)), word (uint32); with residuals=True also the
    list of residual vectors entering every level (level 1 first), for the per-prefix statistics of the metrics."""
    frames, shared, depth = model['frames'], model['shared'], model['depth']
    h = model['probe'].predict(A); dg = np.zeros((len(A), depth + 1), int); R = A.copy(); res = []
    if residuals: res.append(R.copy())
    for hh in (0, 1):
        m = h == hh
        if m.any(): dg[m, 0], R[m] = read_level(frames[(1, hh)], R[m])
    for level in range(2, depth + 2):
        if residuals: res.append(R.copy())
        ids = prefix_ids(h, dg, level - 1); done = np.zeros(len(A), bool)
        for c in np.unique(ids):
            fr = frames.get((level, int(c)))
            if fr is None: continue
            m = ids == c; dg[m, level - 1], R[m] = read_level(fr, R[m]); done |= m
        if (~done).any():
            cb = shared.get(level)
            if cb is None: dg[~done, level - 1] = 0
            else: dg[~done, level - 1] = nearest(cb, R[~done]); R[~done] -= cb[dg[~done, level - 1]]
    out = (h, dg, word(h, dg))
    return out + (res,) if residuals else out

def word(h, dg):
    """the 32-bit word from the hemisphere and the digits: the hemisphere bit 0 (the most significant), the biome digit bits 1-3,
    L2..L8 the following seven hexadecimal digits down to bit 31; digits a tower of smaller depth does not carry are zero."""
    depth = dg.shape[1] - 1
    w = (np.asarray(h).astype(np.uint64) << np.uint64(31)) | (dg[:, 0].astype(np.uint64) << np.uint64(28))
    for l in range(1, depth + 1): w |= dg[:, l].astype(np.uint64) << np.uint64(4 * (DEPTH - l))
    return w.astype(np.uint32)

def prefix_of(w, depth):
    """the prefix of the word to `depth` digits: its first 4*depth bits, as an integer below 16^depth."""
    return (np.asarray(w).astype(np.uint32) >> np.uint32(32 - 4 * depth))

def class_of(w):
    """the class: the first four digits of the word (the leading sixteen bits), as uint16."""
    return prefix_of(w, 4).astype(np.uint16)

def class_str(c):
    """the class written as the hemisphere letter, the biome digit and the digits L2, L3, L4 (N53DA)."""
    c = int(c); return f"{HEMI[c >> 15]}{(c >> 12) & 7}{c & 0xfff:03X}"

def class_from_str(s):
    return (HEMI.index(s[0]) << 15) | (int(s[1]) << 12) | int(s[2:], 16)

def dilate(w, k=1):
    """the level operator applied k times: 16^k m mod (2^32 + 1), in exact integers (for checks on small arrays)."""
    return np.array([(16 ** k * int(v)) % N_MOD for v in np.asarray(w).ravel()], dtype=object)

def negacyclic_shift(w):
    """the shift of the word by one hexadecimal digit, every digit one place up, the first digit re-entering at the last place with a
    minus sign: equals 16 m mod (2^32 + 1)."""
    m = np.asarray(w).astype(np.int64); return (((m << 4) & 0xffffffff) - (m >> 28)) % N_MOD

# ---------------------------------------------------------------- storage of the frame data of record
def save_model(model, path):
    """the frame data: a JSON index and an npz of the arrays."""
    frames = model['frames']; keys = sorted(frames); arrays = {}; index = []
    for i, k in enumerate(keys):
        fr = frames[k]; arrays[f'mu_{i}'] = fr['mu']; arrays[f'comp_{i}'] = fr['comp']
        if fr['centres'] is not None: arrays[f'centres_{i}'] = fr['centres']
        index.append(dict(i=i, level=int(k[0]), prefix=int(k[1]), **{kk: fr[kk] for kk in ('ring', 'excess', 'ladder', 'amp', 'width', 'arc', 'gap_deg', 'origin', 'flipped', 'n', 'nsec')}))
    for level, cb in model['shared'].items(): arrays[f'shared_{level}'] = cb
    p = model['probe']; arrays['probe_X'] = p._fit_X.astype(np.float32); arrays['probe_y'] = p._y.astype(np.int8)
    np.savez_compressed(path + '.npz', **arrays)
    json.dump(dict(depth=model['depth'], frames=index, shared_levels=sorted(model['shared']), census={str(k): v for k, v in model['census'].items()},
                   hemisphere_train_agreement=model['hemisphere_train_agreement'], n_train=model['n_train'], floor=FLOOR, excess=EXCESS_RING, theta=THETA, min_train=MIN_TRAIN, seed=SEED),
              open(path + '.json', 'w'), indent=1)

def load_model(path):
    z = np.load(path + '.npz'); j = json.load(open(path + '.json')); frames = {}
    for e in j['frames']:
        i = e['i']; frames[(e['level'], e['prefix'])] = dict(mu=z[f'mu_{i}'], comp=z[f'comp_{i}'], centres=z[f'centres_{i}'] if f'centres_{i}' in z.files else None,
                                                             **{kk: e[kk] for kk in ('ring', 'excess', 'ladder', 'amp', 'width', 'arc', 'gap_deg', 'origin', 'flipped', 'n', 'nsec')})
    shared = {int(l): z[f'shared_{l}'] for l in j['shared_levels']}
    probe = KNeighborsClassifier(n_neighbors=10).fit(z['probe_X'], z['probe_y'].astype(int))
    return dict(probe=probe, frames=frames, shared=shared, depth=j['depth'], census={int(k): v for k, v in j['census'].items()}, hemisphere_train_agreement=j['hemisphere_train_agreement'], n_train=j['n_train'])
