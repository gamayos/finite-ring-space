#!/usr/bin/env python3
"""register_folds.py -- T37-C1 of the 41-landuse blueprint (12 December 2026; protocol deviation D-10): the register's tower fitted on
the protocol's folds and read on their held-out nodes, the input of register_metrics.py.
  S1, the continental folds: for each of the six continents (class_frames.continent, deviation D-1), the tower of register.py to the
      class's depth (the biome level and L2-L4) fitted on the labelled census nodes of the other continents outside the three test
      regions, and every node of the held-out continent encoded with it; the residual entering each level is kept for M2 and M16.
  S4, the block rule: 0.5-degree blocks on the pool, 70 % of the blocks fit the tower and 30 % are evaluated, seed 13, five
      repetitions (sectors.py); the held-out digits of every repetition are kept for M11.
Outputs (in <outdir>): fold_<continent>_frames.npz/.json (the fold's frame data), fold_<continent>.npz (the held-out nodes' index,
hemisphere, digits, class and the residuals entering levels 1-4), block_<rep>_frames.npz/.json and block_<rep>.npz (the evaluated
nodes' index, hemisphere, digits and class; the training mask), register_folds.json (the census of every fold).
[APPROX] (float32, seed 13). Usage: python3 register_folds.py <nodes_global.npz> <outdir> [--folds S1,S4]"""
import sys, os, json, time, numpy as np
from register import fit_tower, encode, save_model, class_of, CLASS_DEPTH, unit
from sectors import in_regions
from class_frames import continent, SEED
CONTINENTS = ('North America', 'South America', 'Europe', 'Africa', 'Asia', 'Oceania')
t0 = time.time()
def log(*a): print(f'[{time.time()-t0:6.0f} s]', *a, flush=True)

def census_of(model):
    return {str(k): {kk: (vv if not isinstance(vv, list) else [round(float(x), 2) for x in vv]) for kk, vv in v.items()} for k, v in model['census'].items()}

def main():
    nodes, outdir = sys.argv[1], sys.argv[2]; which = sys.argv[sys.argv.index('--folds') + 1].split(',') if '--folds' in sys.argv else ['S1', 'S4']
    os.makedirs(outdir, exist_ok=True)
    d = np.load(nodes); X = unit(d['X'].astype(np.float32)); y = d['y']; lon = d['lon']; lat = d['lat']; n = len(X)
    held, per = in_regions(lon, lat); pool = ~held; cont = continent(lon, lat)
    out_path = os.path.join(outdir, 'register_folds.json'); res = json.load(open(out_path)) if os.path.exists(out_path) else {}
    log(f'nodes {n}; pool {pool.sum()}; continents {dict(zip(*np.unique(cont, return_counts=True)))}')
    if 'S1' in which:
        for f in CONTINENTS:
            tag = f.replace(' ', '_'); fp = os.path.join(outdir, f'fold_{tag}')
            if os.path.exists(fp + '.npz'): log(f'{f}: done before, skipped'); continue
            tr = pool & (cont != f) & (cont != 'Antarctica'); te = cont == f; rs = np.random.RandomState(SEED)
            model = fit_tower(X[tr], lat[tr], rs, log=log, depth=CLASS_DEPTH)
            save_model(model, fp + '_frames')
            h, dg, w, R = encode(model, X[te], residuals=True); c = class_of(w)
            np.savez_compressed(fp + '.npz', idx=np.flatnonzero(te), hemi=h.astype(np.int8), digits=dg.astype(np.int8), cls=c,
                                **{f'res{l}': R[l].astype(np.float32) for l in range(len(R))})
            res[f'S1|{f}'] = dict(n_train=int(tr.sum()), n_test=int(te.sum()), hemisphere_agreement=float(np.mean(h == (lat[te] < 0))), census=census_of(model))
            json.dump(res, open(out_path, 'w'), indent=1)
            log(f'fold {f}: train {tr.sum()}, held out {te.sum()}; hemisphere {res[f"S1|{f}"]["hemisphere_agreement"]:.4f}; classes on the held-out continent {len(np.unique(c))}')
    if 'S4' in which:
        blocks = (np.floor(lon / 0.5).astype(int) + 1000) * 10000 + (np.floor(lat / 0.5).astype(int) + 1000)
        ub = np.unique(blocks); rs = np.random.RandomState(SEED)
        for rep in range(5):
            perm = rs.permutation(ub); ntr = int(round(0.7 * len(ub))); intr = np.isin(blocks, perm[:ntr]); tr = intr & pool; ev = ~intr
            fp = os.path.join(outdir, f'block_{rep}')
            if os.path.exists(fp + '.npz'): log(f'block rep {rep}: done before, skipped'); continue
            model = fit_tower(X[tr], lat[tr], rs, log=log, depth=CLASS_DEPTH); save_model(model, fp + '_frames')
            h, dg, w = encode(model, X); c = class_of(w)
            np.savez_compressed(fp + '.npz', train=tr, eval=ev, hemi=h.astype(np.int8), digits=dg.astype(np.int8), cls=c)
            res[f'S4|{rep}'] = dict(train_blocks=ntr, eval_blocks=int(len(ub) - ntr), n_train=int(tr.sum()), n_eval=int(ev.sum()), census=census_of(model))
            json.dump(res, open(out_path, 'w'), indent=1)
            log(f'block rep {rep}: train {tr.sum()} eval {ev.sum()}; rings per level {[res[f"S4|{rep}"]["census"][k]["rings"] for k in sorted(res[f"S4|{rep}"]["census"])]}')
    log('done')

if __name__ == '__main__':
    main()
