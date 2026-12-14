#!/usr/bin/env python3
"""product_constants.py -- 41-landuse T17: the frames of record as the constants of the Earth Engine band (13 December 2026).
Every fitted frame of levels 1-4 and the shared codebook of every level become one 16 x 64 matrix M, a 16-vector bias b, a 64-vector
mu and a ring flag, so that the digit of a residual Rc = R - mu is argmax_k (M Rc - b)_k and the residual handed down is
Rc - M^T s, with s = W (M Rc) for a ring (W the fixed 16 x 16 matrix (2/n)^2 U U^T of the n sector directions U, the plane rotated by
the ring's origin so that the sectors are the arcs between the directions) and s the digit's unit vector for a codebook. This is the
rule of register.read_level in one form a per-pixel image expression can take (product_band.py). The hemisphere is a least-squares
linear probe on the record's 60,000 probe nodes (register_frames.npz), which agrees with the recorded bit at 0.987 on the census and
at 1.000 on the census nodes of the three test regions. Writes product_constants.json (the matrices rounded to six significant
digits) and checks, on the census words, that the constants' arithmetic in numpy reproduces the record's class at every node.
Usage: python3 product_constants.py [--frames register_frames] [--nodes nodes_global.npz] [--words register_nodes.npz] [--out product_constants.json]"""
import sys, json, argparse, numpy as np
from register import load_model, unit, prefix_ids, prefix_of, B1, B, DEPTH

def sector_matrix(n):
    phi = (np.arange(n) + 0.5) * 2 * np.pi / n; U = np.stack([np.cos(phi), np.sin(phi)], 1)   # n x 2
    W = (2.0 / n) ** 2 * U @ U.T; return U, W

def frame_constants(fr):
    """M (16 x 64), b (16), mu (64), flag for one fitted frame."""
    M = np.zeros((16, 64)); b = np.zeros(16); mu = np.asarray(fr['mu'], float)
    if fr['ring']:
        n = fr['nsec']; o = float(fr['origin']); comp = np.asarray(fr['comp'], float)
        compr = np.stack([np.cos(o) * comp[0] + np.sin(o) * comp[1], -np.sin(o) * comp[0] + np.cos(o) * comp[1]])   # the plane rotated by -origin
        U, _ = sector_matrix(n); M[:n] = U @ compr; b[n:] = 1e6; return M, b, mu, 1
    C = np.asarray(fr['centres'], float); M[:] = C; b[:] = 0.5 * (C ** 2).sum(1); return M, b, mu, 0

def shared_constants(cb):
    C = np.asarray(cb, float); return C.copy(), 0.5 * (C ** 2).sum(1), np.zeros(64), 0

def build(model):
    """the constants per level: the frame list (M, b, mu, flag) with the id -> index map, the shared frame last as the default."""
    levels = {}
    for level in range(1, DEPTH + 2):
        frames = [(c, fr) for (l, c), fr in model['frames'].items() if l == level]; frames.sort(key=lambda x: x[0])
        Ms, bs, mus, flags, ids = [], [], [], [], []
        for c, fr in frames:
            M, b, mu, f = frame_constants(fr); Ms.append(M); bs.append(b); mus.append(mu); flags.append(f); ids.append(int(c))
        if level in model['shared']:
            M, b, mu, f = shared_constants(model['shared'][level]); Ms.append(M); bs.append(b); mus.append(mu); flags.append(f); default = len(ids)
        else: default = -1
        levels[level] = dict(ids=ids, default=default, M=np.array(Ms), b=np.array(bs), mu=np.array(mus), flag=np.array(flags), nsec=B1 if level == 1 else B)
    return levels

def encode_np(levels, probe_w, probe_b, X, chunk=10000):
    """the constants' arithmetic in numpy (the same operations as the image expression): hemisphere, digits, class and word; in chunks."""
    outs = [encode_chunk(levels, probe_w, probe_b, X[s:s + chunk]) for s in range(0, len(X), chunk)]
    return tuple(np.concatenate([o[i] for o in outs]) for i in range(4))

def encode_chunk(levels, probe_w, probe_b, X):
    X = unit(np.asarray(X, float)); n = len(X); h = ((X @ probe_w + probe_b) > 0).astype(int); R = X.copy(); ids = h.copy(); digits = np.zeros((n, DEPTH + 1), int)
    for level in range(1, DEPTH + 2):
        L = levels[level]; lut = {c: i for i, c in enumerate(L['ids'])}; idx = np.array([lut.get(int(c), L['default']) for c in ids])
        assert (idx >= 0).all(), f'level {level}: a prefix with no frame and no shared codebook'
        M = L['M'][idx]; b = L['b'][idx]; mu = L['mu'][idx]; flag = L['flag'][idx]
        Rc = R - mu; raw = np.einsum('nkd,nd->nk', M, Rc); scores = raw - b; d = scores.argmax(1)
        _, W = sector_matrix(L['nsec']); Wp = np.zeros((16, 16)); Wp[:L['nsec'], :L['nsec']] = W
        s_ring = raw @ Wp.T; s_cb = np.eye(16)[d]; s = np.where(flag[:, None] == 1, s_ring, s_cb)
        R = Rc - np.einsum('nkd,nk->nd', M, s); digits[:, level - 1] = d; ids = ids * 16 + d
    cls = (h << 15) | (digits[:, 0] << 12) | (digits[:, 1] << 8) | (digits[:, 2] << 4) | digits[:, 3]
    low = (digits[:, 4] << 12) | (digits[:, 5] << 8) | (digits[:, 6] << 4) | digits[:, 7]
    return h, digits, cls, low

def main():
    ap = argparse.ArgumentParser(); ap.add_argument('--frames', default='register_frames'); ap.add_argument('--nodes', default='nodes_global.npz'); ap.add_argument('--words', default='register_nodes.npz'); ap.add_argument('--out', default='product_constants.json')
    a = ap.parse_args(); model = load_model(a.frames); z = np.load(a.frames + '.npz')
    PX = z['probe_X'].astype(float); py = z['probe_y'].astype(float) * 2 - 1
    A = np.hstack([PX, np.ones((len(PX), 1))]); wb, *_ = np.linalg.lstsq(A, py, rcond=None); probe_w, probe_b = wb[:64], float(wb[64])
    levels = build(model)
    N = np.load(a.nodes); Rg = np.load(a.words); X = N['X']; w = Rg['word'].astype(np.uint32); h_rec = Rg['hemi'].astype(int)
    h, dg, cls, low = encode_np(levels, probe_w, probe_b, X)
    cls_rec = (w >> np.uint32(16)).astype(int); low_rec = (w & np.uint32(0xffff)).astype(int)
    same_h = h == h_rec; print(f'hemisphere: the probe agrees with the record on {same_h.mean():.4f} of {len(w):,} nodes')
    m = same_h   # on the nodes where the hemisphere agrees, every digit must agree
    for k, name in enumerate(('biome', 'L1', 'L2', 'L3', 'L4', 'L5', 'L6', 'L7')):
        rec = Rg['digits'][:, k].astype(int); print(f'  digit {name}: agreement {np.mean(dg[m, k] == rec[m]):.6f} given the hemisphere')
    print(f'class: {np.mean(cls[m] == cls_rec[m]):.6f}, word: {np.mean((cls[m] == cls_rec[m]) & (low[m] == low_rec[m])):.6f} given the hemisphere; class on all nodes {np.mean(cls == cls_rec):.4f}')
    from sectors import REGIONS
    for reg, (x0, x1, y0, y1) in REGIONS.items():
        mr = (N['lon'] >= x0) & (N['lon'] <= x1) & (N['lat'] >= y0) & (N['lat'] <= y1)
        print(f'  {reg}: {mr.sum()} nodes, hemisphere {np.mean(h[mr] == h_rec[mr]):.4f}, class {np.mean(cls[mr] == cls_rec[mr]):.4f}')
    r6 = lambda arr: [[round(float(v), 6) for v in row] for row in np.atleast_2d(arr)]
    out = dict(depth=DEPTH, probe=dict(w=[round(float(v), 8) for v in probe_w], b=round(probe_b, 8)), levels={})
    for level, L in levels.items():
        out['levels'][str(level)] = dict(ids=L['ids'], default=L['default'], nsec=L['nsec'], flag=[int(f) for f in L['flag']],
                                         M=[r6(Mi) for Mi in L['M']], b=[[round(float(v), 6) for v in bi] for bi in L['b']], mu=[[round(float(v), 7) for v in mi] for mi in L['mu']])
        print(f'level {level}: {len(L["ids"])} frames' + (' + shared' if L['default'] >= 0 else '') + f', {sum(L["flag"])} rings')
    json.dump(out, open(a.out, 'w'), separators=(',', ':')); import os; print('written', a.out, f'{os.path.getsize(a.out) / 1e6:.1f} MB')
    # the rounded constants reproduce the class as well
    lv = {int(k): dict(ids=v['ids'], default=v['default'], nsec=v['nsec'], flag=np.array(v['flag']), M=np.array(v['M']), b=np.array(v['b']), mu=np.array(v['mu'])) for k, v in out['levels'].items()}
    h2, dg2, cls2, low2 = encode_np(lv, np.array(out['probe']['w']), out['probe']['b'], X); print(f'rounded constants: class {np.mean(cls2[m] == cls_rec[m]):.6f}, word {np.mean((cls2[m] == cls_rec[m]) & (low2[m] == low_rec[m])):.6f} given the hemisphere')

if __name__ == '__main__': main()
