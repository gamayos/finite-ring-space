"""level_dependence.py -- the dependence between the levels of the register on the census (decision D22-a of 9 December 2026;
a report-only statistic of T18 and T27).  On the census register of one_cycle.py (register_global.npz: per node the four
digits c, s2, s3, t under the frames of record), the Shannon entropies of the digits and of the full register, the
multi-information (sum of the marginal entropies minus the joint), the pairwise mutual informations, and within each class
the conditional mutual informations between the levels and the occupancy of the 12 x 12 x 32 = 4,608 admissible states.
The statistic measures how far the content is from the product of its levels; it is a statistical dependence [approx] in
the chart, and no claim rests on it.  Usage: python3 level_dependence.py <register_global.npz> [out.json]"""
import numpy as np, sys, json

from design import CLASSES, NAMES, B2, B3, K_TAIL   # D37-a
names = {i: NAMES[c] for i, c in enumerate(CLASSES)}; STATES = B2 * B3 * K_TAIL

def H(A):
    cnt = np.unique(A, axis=0, return_counts=True)[1]; p = cnt / len(A); return float(-(p * np.log2(p)).sum())

def run(path, out):
    D = np.load(path)['digits'].astype(int); n = len(D); col = lambda *k: D[:, list(k)]
    Hs = {k: H(col(i)) for i, k in enumerate(('class', 's2', 's3', 'tail'))}; Hall = H(D); multi = sum(Hs.values()) - Hall
    I = lambda a, b: H(col(a)) + H(col(b)) - H(col(a, b))
    pair = {'c;s2': I(0, 1), 'c;s3': I(0, 2), 'c;t': I(0, 3), 's2;s3': I(1, 2), 's2;t': I(1, 3), 's3;t': I(2, 3)}
    print(f'nodes {n}; entropies (bits) ' + ', '.join(f'{k} {v:.2f}' for k, v in Hs.items()) + f'; joint {Hall:.2f}; sum of marginals {sum(Hs.values()):.2f}; multi-information {multi:.2f}')
    print('pairwise mutual information (bits): ' + ', '.join(f'I({k}) {v:.2f}' for k, v in pair.items()))
    per = {}; w = {'s2;s3|c': 0.0, 's2;t|c': 0.0, 's3;t|c': 0.0}
    print(f'class      n   I(s2;s3|c) I(s2;t|c) I(s3;t|c) | occupied of {STATES} | H(s2,s3,t) sum of marginals')
    for c in np.unique(D[:, 0]):
        Dc = D[D[:, 0] == c]; nc = len(Dc); h = lambda *k: H(Dc[:, list(k)])
        i23 = h(1) + h(2) - h(1, 2); i2t = h(1) + h(3) - h(1, 3); i3t = h(2) + h(3) - h(2, 3)
        occ = len(np.unique(Dc, axis=0)); per[names[int(c)]] = dict(n=int(nc), I_s2_s3=i23, I_s2_t=i2t, I_s3_t=i3t, occupied=occ, occupied_fraction=occ / STATES, H_joint=h(1, 2, 3), H_sum=h(1) + h(2) + h(3))
        for k, v in zip(w, (i23, i2t, i3t)): w[k] += v * nc / n
        print(f"{names[int(c)]:9s} {nc:6d}   {i23:.2f}       {i2t:.2f}      {i3t:.2f}    | {occ:4d} ({occ/STATES:.3f})      | {h(1,2,3):.2f} {h(1)+h(2)+h(3):.2f}")
    print('node-weighted conditional mutual information (bits): ' + ', '.join(f'I({k}) {v:.2f}' for k, v in w.items()))
    json.dump(dict(n=int(n), entropies=Hs, joint=Hall, multi_information=multi, pairwise=pair, per_class=per, conditional_weighted=w), open(out, 'w'), indent=1)

if __name__ == '__main__':
    run(sys.argv[1] if len(sys.argv) > 1 else 't16_global/register_global.npz', sys.argv[2] if len(sys.argv) > 2 else 't16_global/level_dependence.json')
