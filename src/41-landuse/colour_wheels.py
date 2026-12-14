#!/usr/bin/env python3
"""colour_wheels.py -- builds the wheel tables of the visualisation schemas of 41-landuse (13 December 2026; the colour study
reports/colour-study-20261213.md, decisions D55-a and D56). The register's word carries no colour: this script reads the register of
record (register_nodes.npz, register_frames.npz) and the WorldCover label of the census nodes (nodes_global.npz) and writes
colour_wheels.json, the data every schema of colour_schemes.py consumes. Nothing here changes a digit.

The tables:
  value     b_eq per hemisphere: the biome sector of the lowest median |latitude| (one datum per hemisphere), the origin of the
            value scale of D55-a (the value falls with the ring distance from it);
  ranks     the content order of every level's cells: a ring keeps its digit order, a codebook's codewords are ranked by their
            angle on the prefix's own top plane (a property of the frame data, label-free); per prefix, the permutation
            digit -> rank, for the levels L1, L2, L3 (the levels 2, 3, 4 of the frame data);
  WA1       per sector (H, B): the hue band 0..15 of every L1 rank, the tree ranks in the green bands (4, 5, 6), water in the blue
            (9), built in the red (15, 0), snow in the grey bands (8, 10) at the saturation floor, the rest in the free bands in
            content order; the overflow of an anchored group goes to the nearest free band;
  WA2b      per sector: for every (L1 rank, L2 rank) cell its hue byte and saturation byte on the anchored disc: tree cells in
            hue 95-150, water 195-235, built 345-15, bare 40-60 (all at S 0.62-1.0), snow at S 0.50-0.58 in hue 180-260, the other
            cells in the free ranges 65-90 and 240-340 at S 0.62-1.0, every group on a grid in content order.
The anchor of a cell is the WorldCover majority of the labelled census nodes in it; a cell with no labelled node takes the free
range. The majorities are recorded in the table (class, share, nodes) so that the keying is auditable.
Usage: python3 colour_wheels.py <register_nodes.npz> <register_frames stem> <nodes_global.npz> <out json>"""
import sys, json, numpy as np
from register import load_model, prefix_ids, B1, B, HEMI

CLS = [10, 20, 30, 40, 50, 60, 70, 80, 90, 100]; NAME = dict(zip(CLS, ['tree', 'shrub', 'grass', 'crops', 'built', 'bare', 'snow', 'water', 'wetland', 'moss']))
GROUP = {10: 'tree', 80: 'water', 50: 'built', 70: 'snow', 60: 'bare'}
SFLOOR = 0.5
WA1_BANDS = {'tree': [4, 5, 6], 'water': [9], 'built': [15, 0], 'snow': [8, 10], 'free': [1, 2, 3, 7, 11, 12, 13, 14]}
WA2_REGIONS = {'tree': (95, 150, 0.62, 1.0), 'water': (195, 235, 0.62, 1.0), 'built': (345, 375, 0.62, 1.0), 'bare': (40, 60, 0.62, 1.0), 'snow': (180, 260, SFLOOR, 0.58)}
WA2_FREE = [(65, 90, 0.62, 1.0), (240, 340, 0.62, 1.0)]

def cell_rank(model, level, c):
    fr = model['frames'].get((level, int(c)))
    if fr is not None and fr['ring']: return np.arange(B)
    centres = fr['centres'] if fr is not None else model['shared'][level]
    comp = fr['comp'][:2] if fr is not None else np.linalg.svd(centres - centres.mean(0), full_matrices=False)[2][:2]
    Zc = (centres - centres.mean(0)) @ comp.T; a = np.arctan2(Zc[:, 1], Zc[:, 0]) % (2 * np.pi); return np.argsort(np.argsort(a))

def majority(code, y):
    out = {}
    for c in np.unique(code):
        m = code == c; d = np.bincount(y[m], minlength=101)[CLS]; out[int(c)] = (CLS[int(d.argmax())], float(d.max() / d.sum()), int(m.sum()))
    return out

def place(cells, h0, h1, s0, s1):
    """the cells of one group on a grid inside the region (h0, h1) x (s0, s1), in the order given: returns (hue byte, sat byte) per cell."""
    n = len(cells); out = {}
    if not n: return out
    nh = max(1, int(np.ceil(np.sqrt(n * (h1 - h0) / 60.0 / max(s1 - s0, 1e-6) * 0.5)))); ns = int(np.ceil(n / nh))
    for i, c in enumerate(cells):
        ih, i_s = i % nh, i // nh; hue = ((h0 + (h1 - h0) * (ih + 0.5) / nh) % 360) / 360.0; sat = s0 + (s1 - s0) * (i_s + 0.5) / ns
        out[c] = (int(round(hue * 256)) % 256, int(round(sat * 255)))
    return out

def main():
    reg_path, frames_stem, nodes, out = sys.argv[1:5]
    Rg = np.load(reg_path); N = np.load(nodes); assert np.array_equal(Rg['lon'], N['lon'])
    lat = Rg['lat']; y = np.where(Rg['y'] == 95, 90, Rg['y']).astype(int); hemi = Rg['hemi'].astype(int); dg = Rg['digits'].astype(int); model = load_model(frames_stem)
    Bd = dg[:, 0]
    table = dict(schema_version='2026-12-13', value={}, ranks={}, WA1={}, WA2b={}, anchors=dict(WA1=WA1_BANDS, WA2b=dict(regions=WA2_REGIONS, free=WA2_FREE)))
    # value: the equator-most sector per hemisphere
    for h in (0, 1):
        med = [float(np.median(np.abs(lat[(hemi == h) & (Bd == b)]))) for b in range(B1)]; table['value'][HEMI[h]] = dict(b_eq=int(np.argmin(med)), median_abs_lat=[round(v, 1) for v in med])
    # ranks per prefix at the levels 2, 3, 4 (L1, L2, L3)
    ranks = np.zeros((len(y), 3), int)
    for lev in (2, 3, 4):
        ids = prefix_ids(hemi, dg, lev - 1); perm = {}
        for c in np.unique(ids): perm[int(c)] = cell_rank(model, lev, c)
        table['ranks'][f'L{lev - 1}'] = {str(c): p.tolist() for c, p in perm.items() if not np.array_equal(p, np.arange(B))}   # identity omitted
        ranks[:, lev - 2] = np.array([perm[int(c)][d] for c, d in zip(ids, dg[:, lev - 1])])
    r1, r2 = ranks[:, 0], ranks[:, 1]; sect = hemi * 8 + Bd
    maj1 = majority(sect * 16 + r1, y); maj12 = majority(sect * 256 + r1 * 16 + r2, y)
    for s_ in range(16):
        key = f'{HEMI[s_ // 8]}{s_ % 8}'
        # WA1: the bands of the sixteen L1 ranks
        groups = {g: [] for g in WA1_BANDS}
        for k in range(B):
            mj = maj1.get(s_ * 16 + k); groups[GROUP.get(mj[0], 'free') if (mj and mj[0] != 60) else 'free'].append(k)
        taken = set(); band = [None] * B; grey = [False] * B
        for g in ('tree', 'water', 'built', 'snow'):
            for i, k in enumerate(groups[g]):
                cands = [b for b in WA1_BANDS[g] if b not in taken]
                if cands: b = cands[0]
                else:
                    free = [b_ for b_ in range(B) if b_ not in taken]; centre = 15.5 if g == 'built' else float(np.mean(WA1_BANDS[g]))
                    b = min(free, key=lambda b_: min(abs(b_ - centre), 16 - abs(b_ - centre)))
                band[k] = b; taken.add(b); grey[k] = g == 'snow'
        free = [b for b in range(B) if b not in taken]
        for i, k in enumerate(groups['free']): band[k] = free[i]
        table['WA1'][key] = dict(band=band, grey=grey, majority=[[NAME[maj1[s_ * 16 + k][0]], round(maj1[s_ * 16 + k][1], 3), maj1[s_ * 16 + k][2]] if (s_ * 16 + k) in maj1 else None for k in range(B)])
        # WA2b: the disc of the 256 cells
        cells = sorted(c for c in maj12 if c // 256 == s_); groups = {g: [] for g in list(WA2_REGIONS) + ['free']}
        for c in cells: groups[GROUP.get(maj12[c][0], 'free')].append(c)
        pos = {}
        for g, (h0, h1, s0, s1) in WA2_REGIONS.items(): pos.update(place(groups[g], h0, h1, s0, s1))
        fr = groups['free']; k = int(round(len(fr) * 25 / 125.0)); pos.update(place(fr[:k], *WA2_FREE[0])); pos.update(place(fr[k:], *WA2_FREE[1]))
        table['WA2b'][key] = dict(cells=[[c % 256 // 16, c % 16, pos[c][0], pos[c][1], NAME[maj12[c][0]], round(maj12[c][1], 3), maj12[c][2]] for c in cells])
    json.dump(table, open(out, 'w'), indent=None, separators=(',', ':'))
    n_cells = sum(len(v['cells']) for v in table['WA2b'].values())
    print(f'written {out}: value origins {table["value"]}; {sum(len(v) for v in table["ranks"].values())} codebook permutations; WA1 16 sectors; WA2b {n_cells} cells')

if __name__ == '__main__': main()
