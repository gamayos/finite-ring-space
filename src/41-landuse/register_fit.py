#!/usr/bin/env python3
"""register_fit.py -- T37-A2 of the 41-landuse blueprint (12 December 2026): the register of record under D41-a to D47-a on the
global census. The tower of register.py is fitted on the labelled census nodes outside the three test regions (protocol F3: the
regions are pure hold-out; the pool of sectors.py), and every labelled node is encoded for 2023 and, where present, 2022 and 2024.
Outputs (in <outdir>): register_frames.npz/.json (the frame data of record), register_nodes.npz (word, class, hemisphere, digits,
lon, lat, WorldCover label, the 2022 and 2024 words), register_fit.json (the census of the levels, the exact checks of the word,
the occupancy of the class states). The word's layout: the hemisphere the first (most significant) bit, the biome digit the next
three, then L2..L8; the class the first four digits. [APPROX] for the frames (float32, seed 13); the checks of the word are exact.
Usage: python3 register_fit.py <nodes_global.npz> <census_03_2022.npz> <census_03_2024.npz> <outdir>"""
import sys, os, json, time, numpy as np
from register import fit_tower, encode, save_model, class_of, class_str, class_from_str, negacyclic_shift, prefix_of, N_MOD, TOWER, CLASS_DEPTH, unit
from sectors import in_regions
from class_frames import SEED
t0 = time.time()
def log(*a): print(f'[{time.time()-t0:6.0f} s]', *a, flush=True)
def nidx(lon, lat): return np.round((np.asarray(lon) - 0.1) / 0.2).astype(np.int64) * 100000 + np.round((np.asarray(lat) - 0.1) / 0.2).astype(np.int64)

nodes, y22_path, y24_path, outdir = sys.argv[1:5]; os.makedirs(outdir, exist_ok=True); rs = np.random.RandomState(SEED)
d = np.load(nodes); X = unit(d['X'].astype(np.float32)); y = d['y']; lon = d['lon']; lat = d['lat']; n = len(X)
reg, per = in_regions(lon, lat); pool = ~reg
log(f'labelled census nodes {n}; in the test regions {reg.sum()} ({per}); the pool of the frames of record {pool.sum()}')
model = fit_tower(X[pool], lat[pool], rs, log=log)
save_model(model, os.path.join(outdir, 'register_frames'))
H, D, W = encode(model, X); C = class_of(W)
log(f'encoded 2023: hemisphere agreement with the sign of the latitude on all nodes {np.mean(H == (lat < 0)):.4f}, in the test regions {np.mean(H[reg] == (lat[reg] < 0)):.4f}')
A22 = np.load(y22_path); A24 = np.load(y24_path)
def match(lon2, lat2):
    p2 = {int(v): i for i, v in enumerate(nidx(lon2, lat2))}; hit = np.array([p2.get(int(v), -1) for v in nidx(lon, lat)]); return np.where(hit >= 0, hit, 0), hit >= 0
i22, ok22 = match(A22['lon'], A22['lat']); i24, ok24 = match(A24['lon'], A24['lat']); ok3 = ok22 & ok24
H22, D22, W22 = encode(model, unit(A22['X'][i22].astype(np.float32))); H24, D24, W24 = encode(model, unit(A24['X'][i24].astype(np.float32)))
W22[~ok22] = 0; W24[~ok24] = 0
log(f'encoded 2022 ({ok22.sum()} nodes) and 2024 ({ok24.sum()}); both at {ok3.sum()}')
np.savez_compressed(os.path.join(outdir, 'register_nodes.npz'), word=W, cls=C, hemi=H.astype(np.int8), digits=D.astype(np.int8), lon=lon, lat=lat, y=y, pool=pool,
                    word2022=W22, word2024=W24, ok2022=ok22, ok2024=ok24, ok3=ok3)
# ---------------------------------------------------------------- exact checks of the word
m = W.astype(np.int64); assert np.all(negacyclic_shift(W) == (16 * m) % N_MOD), 'the level operator is the negacyclic shift'
assert np.all(C == (m >> 16)) and np.all(C < 65536) and np.all(prefix_of(W, 2) < 256) and np.all(prefix_of(W, 1) < 16)
strs = [class_str(c) for c in np.unique(C)]; assert all(class_from_str(s) == c for s, c in zip(strs, np.unique(C)))
ord16 = next(k for k in range(1, 100) if pow(16, k, N_MOD) == 1)
checks = dict(modulus=N_MOD, order_of_16=ord16, pow16_4_is_2_16=pow(16, 4, N_MOD) == 2 ** 16, pow16_8_is_minus_one=pow(16, 8, N_MOD) == N_MOD - 1,
              negacyclic_shift_checked_on=int(n), tower=list(TOWER), tower_nesting=[(TOWER[i] - 1) ** 2 == TOWER[i + 1] - 1 for i in range(3)],
              class_is_first_four_digits=True, two_digit_prefix_below_256=True, first_digit_below_16=True, class_strings_round_trip=len(strs))
# ---------------------------------------------------------------- the census of the register
ent = lambda v: float(-(np.bincount(v) / len(v))[np.bincount(v) > 0] @ np.log2((np.bincount(v) / len(v))[np.bincount(v) > 0]))
cls_states = int(len(np.unique(C))); word_states = int(len(np.unique(W)))
prefix_states = {f'depth_{k}': int(len(np.unique(prefix_of(W, k)))) for k in range(1, 9)}
same22 = {f'depth_{k}': float(np.mean(prefix_of(W[ok3], k) == prefix_of(W22[ok3], k))) for k in range(1, 9)}
same24 = {f'depth_{k}': float(np.mean(prefix_of(W[ok3], k) == prefix_of(W24[ok3], k))) for k in range(1, 9)}
top = [(class_str(c), int(k)) for c, k in sorted(zip(*np.unique(C, return_counts=True)), key=lambda t: -t[1])[:12]]
out = dict(n=int(n), pool=int(pool.sum()), in_regions=per, hemisphere_agreement_all=float(np.mean(H == (lat < 0))), hemisphere_agreement_regions=float(np.mean(H[reg] == (lat[reg] < 0))),
           census={str(k): {kk: (vv if not isinstance(vv, list) else [round(float(x), 2) for x in vv]) for kk, vv in v.items()} for k, v in model['census'].items()},
           class_states=cls_states, class_entropy_bits=ent(C.astype(int)), word_states=word_states, prefix_states=prefix_states,
           same_prefix_2023_2022=same22, same_prefix_2023_2024=same24, n_both_years=int(ok3.sum()), top_classes=top, checks=checks)
json.dump(out, open(os.path.join(outdir, 'register_fit.json'), 'w'), indent=1)
log(f'class states {cls_states} of 65,536 (entropy {out["class_entropy_bits"]:.2f} bits); word states {word_states}; same class 2023/2022 {same22["depth_4"]:.3f}, 2023/2024 {same24["depth_4"]:.3f}')
log(f'checks: 16 has order {ord16}; 16^4 = 2^16 {checks["pow16_4_is_2_16"]}; 16^8 = -1 {checks["pow16_8_is_minus_one"]}; the tower nests {checks["tower_nesting"]}; top classes {top[:5]}')
