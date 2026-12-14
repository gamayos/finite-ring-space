"""one_cycle.py -- T16 of the 41-landuse blueprint: the one-cycle form of the register on the global census (B5, Def. 3.x).
The register of a node is the four digits (c, s2, s3, t): the class index c of the eleven WorldCover classes, the sector s2 of the
class ring, the sector s3 of the second ring, the tail code t, read from the frame data of record of T12 (sector_frames_global.npz).
With the level orders the coprime primes 13, 17, 29, 37 (all of the form 4k+1), the Chinese remainder theorem makes the four
cyclic groups one cyclic group of order N = 13*17*29*37 = 237,133: the residue r in Z/N with r = c (mod 13), r = s2 (mod 17),
r = s3 (mod 29), r = t (mod 37) is recovered by the four remainders.  The generator 1 of Z/N steps every digit by one at once
(its image is (1, 1, 1, 1)); the element stepping the tail alone has order 37.  The positional integer m = t + 37 (s3 + 29 (s2 + 17 c))
is the storage form: its digits are recovered by successive remainders (by 37, 29, 17), and m + 1 steps the tail and carries.  The two
integers are bijections of the same state set, related through the digits (r -> the four remainders -> m).
Checks on the census (every labelled node with a frame): decode(encode) exact; distinct registers <-> distinct residues; the spare
symbols never emitted; r < 2^18; the generator's action; m's decode and carry; the occupied states of the 11*12*12*32 = 50,688 admissible.
Status: MIXED -- the digits are read by the chart-grade encoding [approx] (float32 projections, nearest centres); every statement
about r, the decode, the generator and the bijection is exact integer arithmetic.
Usage: python3 one_cycle.py <nodes.npz> <sector_frames_global.npz> <design json of T12> [outdir]
"""
import numpy as np, json, sys, os, time
from math import prod

from design import PRIMES, CLASSES, RADIX, B2 as DB2, B3 as DB3   # D37-a: (10, 10, 10, 100) and 13, 17, 29, 101
P = PRIMES; N = prod(P); B = RADIX
names = {10: 'tree', 20: 'shrub', 30: 'grass', 40: 'crop', 50: 'built', 60: 'bare', 70: 'snow', 80: 'water', 90: 'wetland', 95: 'mangrove', 100: 'moss'}

def load_record(path):
    d = np.load(path); out = {}
    for k in d.files:
        name, cls = k.rsplit('_', 1); out.setdefault(int(cls), {})[name] = d[k]
    return out

def nearest(R, C, block=20000):
    return np.concatenate([np.argmin(((R[a:a+block, None, :] - C[None, :, :])**2).sum(-1), axis=1) for a in range(0, len(R), block)])

def encode_record(fr, X, B2=DB2, B3=DB3):
    """the encoding of class_frames.encode from the stored frame data (no sklearn objects)."""
    ring, arc, origin, ring2, arc2, origin2, amp = fr['meta']
    R = X - fr['mu']; Z = R @ fr['comp'].T; th = np.arctan2(Z[:, 1], Z[:, 0])
    s2 = np.floor(((th - origin) % (2*np.pi)) / (2*np.pi) * B2).astype(int) if ring else nearest(R, fr['km2'])
    R2 = R - Z @ fr['comp']; Z2 = R2 @ fr['comp2'].T; th2 = np.arctan2(Z2[:, 1], Z2[:, 0])
    s3 = np.floor(((th2 - origin2) % (2*np.pi)) / (2*np.pi) * B3).astype(int) if (ring2 or len(fr['km3']) == 0) else nearest(R2, fr['km3'])
    R3 = R2 - Z2 @ fr['comp2']; t = nearest(R3, fr['tail'])
    return s2, s3, t

def crt_basis():
    """e_i = M_i * (M_i^-1 mod p_i): e_i = 1 mod p_i, 0 mod p_j (j != i); exact integers."""
    E = []
    for p in P:
        M = N // p; E.append(M * pow(M, -1, p))
    for i, e in enumerate(E):
        assert all((e % q) == (1 if q == P[i] else 0) for q in P)
    return E

def to_residue(digits, E):
    return (sum(int(a) * e for a, e in zip(digits, E))) % N

def run(nodes_path, record_path, design_json, outdir='t16_global'):
    t0 = time.time(); os.makedirs(outdir, exist_ok=True)
    d = np.load(nodes_path, allow_pickle=True); X = (d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True)).astype(np.float32); y = d['y'].astype(int)
    rec = load_record(record_path); design = json.load(open(design_json))['design']
    E = crt_basis(); print(f'N = {N} = {"*".join(map(str, P))}; bits {np.log2(N):.2f}; CRT basis e = {E}')
    assert all(p % 4 == 1 for p in P) and all(p > b for p, b in zip(P, B))
    cidx = {c: i for i, c in enumerate(CLASSES)}
    n = len(X); C = np.full(n, -1); S2 = np.full(n, -1); S3 = np.full(n, -1); Tt = np.full(n, -1)
    print('class      n   occupancy of the twelve class-ring sectors matches the T12 design')
    for cls in CLASSES:
        m = y == cls
        if cls not in rec:
            print(f'{names[cls]:9s} {int(m.sum()):6d}   no frame of record (below the fitting minimum); no register'); continue
        s2, s3, t = encode_record(rec[cls], X[m]); C[m] = cidx[cls]; S2[m] = s2; S3[m] = s3; Tt[m] = t
        occ = np.bincount(s2, minlength=DB2).tolist(); ok = occ == design[str(cls)]['occupancy']
        occ3 = np.bincount(s3, minlength=DB3).tolist(); ok3 = occ3 == design[str(cls)]['occupancy3']
        # a node whose phase sits on a sector boundary can move by the last bit of the float32 matrix product between two
        # evaluations (observed once, water, 11 December 2026): a tie of at most two nodes with the same total is reported, not failed
        tie = lambda a, b: a != b and sum(a) == sum(b) and sum(abs(u - v) for u, v in zip(a, b)) <= 4
        t2 = tie(occ, design[str(cls)]['occupancy']); t3 = tie(occ3, design[str(cls)]['occupancy3'])
        print(f'{names[cls]:9s} {int(m.sum()):6d}   L2 {"exact" if ok else "boundary tie " + str(occ) if t2 else "DIFFERS " + str(occ)}; L3 {"exact" if ok3 else "boundary tie " + str(occ3) if t3 else "DIFFERS " + str(occ3)}; max digits {s2.max()}, {s3.max()}, {t.max()}')
        assert (ok or t2) and (ok3 or t3)
    has = C >= 0; D = np.stack([C[has], S2[has], S3[has], Tt[has]], 1).astype(np.int64)
    assert (D.max(0) < np.array(B)).all(), 'a spare symbol was emitted'
    # the residue, exact int64 (every product < 2^63)
    Ev = np.array(E, dtype=np.int64); r = (D @ Ev) % N
    back = np.stack([r % p for p in P], 1); assert (back == D).all(), 'decode failed'
    assert r.max() < N; print(f'r < N = {N} < 2^{int(np.ceil(np.log2(N)))}')
    # bijection on the census: distinct registers <-> distinct residues
    regs = {tuple(x) for x in D.tolist()}; res = set(r.tolist()); assert len(regs) == len(res)
    # the generator: r + 1 steps every digit by one
    step = np.stack([(r + 1) % N % p for p in P], 1); assert (step == (D + 1) % np.array(P)).all()
    e_tail = E[3] % N; one_tail = np.stack([(r + e_tail) % N % p for p in P], 1); assert (one_tail[:, :3] == D[:, :3]).all() and (one_tail[:, 3] == (D[:, 3] + 1) % P[3]).all()
    # the positional storage integer: successive remainders decode it; m + 1 steps the tail and carries
    mpos = D[:, 3] + P[3] * (D[:, 2] + P[2] * (D[:, 1] + P[1] * D[:, 0])); assert len(set(mpos.tolist())) == len(regs) and mpos.max() < N
    q = mpos.copy(); t_ = q % P[3]; q //= P[3]; s3_ = q % P[2]; q //= P[2]; s2_ = q % P[1]; q //= P[1]; c_ = q
    assert (np.stack([c_, s2_, s3_, t_], 1) == D).all()
    q = (mpos + 1); t1 = q % P[3]; carry = (D[:, 3] == P[3] - 1); assert (t1 == (D[:, 3] + 1) % P[3]).all() and ((q // P[3] % P[2] == D[:, 2]) | carry).all()
    occupied = len(regs); admissible = prod(B)
    per_class = {names[c]: int(len({tuple(x) for x in D[D[:, 0] == i].tolist()})) for c, i in cidx.items() if (D[:, 0] == i).any()}
    out = dict(N=N, primes=P, branching=B, admissible=admissible, nodes_with_register=int(has.sum()), nodes_without=int((~has).sum()),
               occupied_states=occupied, occupied_fraction=occupied/admissible, per_class_states=per_class, r_max=int(r.max()), bits=int(r.max()).bit_length(),
               crt_basis=E, checks=dict(decode_exact=True, bijective=True, spare_never_emitted=True, generator_steps_all_digits=True, tail_step_order=P[3], positional_decode_and_carry=True))
    json.dump(out, open(os.path.join(outdir, 't16_results.json'), 'w'), indent=1)
    np.savez(os.path.join(outdir, 'register_global.npz'), lon=d['lon'][has], lat=d['lat'][has], label=y[has], digits=D.astype(np.int16), r=r.astype(np.int32), m=mpos.astype(np.int32))
    print(f'\nnodes with a register {int(has.sum())} (without: {int((~has).sum())}, mangrove); residues r < 2^{out["bits"]} (max {out["r_max"]}); decode exact on every node; '
          f'distinct registers = distinct residues = {occupied} of {admissible} admissible states ({occupied/admissible:.3f}); per class {per_class}')
    print('the generator 1 of Z/N steps every digit by one (checked on every node); e_4 = %d steps the tail alone (order %d); the positional m decodes by successive remainders and m + 1 steps the tail and carries' % (e_tail, P[3]))
    print(f'[{time.time()-t0:.0f} s] written {outdir}/t16_results.json, register_global.npz')
    return out

if __name__ == '__main__':
    a = sys.argv[1:]; run(a[0], a[1], a[2], a[3] if len(a) > 3 else 't16_global')
