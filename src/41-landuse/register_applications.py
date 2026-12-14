#!/usr/bin/env python3
"""register_applications.py -- T28 on the register of record (13 December 2026; protocol deviation D-10): the application
demonstrations F6 and F8 read on the prefixes of the hexadecimal register instead of the per-class frames of the earlier design
(t28_applications.py). The register carries no label, so the populations are still named by WorldCover and the strata by the prefix.
  F6  cross-product harmonisation: WorldCover against Dynamic World 2023 at the census nodes (the crosswalk of t28_applications.py);
      on the nodes WorldCover calls trees, for each Dynamic World label with at least forty nodes, where those nodes sit in the
      register: the share of them in their modal prefix at depth 1, 2 and 3 against the share of the agreeing nodes in that same
      prefix (the lift), the effective number of prefixes 2^H of the label's nodes against the agreeing nodes' at each depth, and on
      the biome ring of each hemisphere the resultant, the mean sector and the share within one sector of it against the agreeing
      nodes. The figure data (lon, lat, agreement, label, the depth-2 prefix) go to f6_tree_register.npz.
  F8  a stratified sampling design on the CORINE 2018 nodes (the Poland box; the whole CORINE domain): the share of every CORINE
      level-1 and level-2 class with at least twenty nodes estimated from a stratified sample of 1,000 under proportional allocation,
      strata the prefix at depth 1, 2 and 3 (label-free) and (WorldCover class, depth-2 prefix), against strata = WorldCover class and
      simple random sampling; the variance ratio per target and its share-weighted mean. A stratum with fewer than two nodes merges
      into its parent (the prefix one digit shorter; the class alone for the joint strata).
Chart-grade [approx] (the embeddings and the frames are floats); the counts and the shares are exact.
Usage: python3 register_applications.py <nodes_global.npz> <external_table.npz> <register_nodes.npz> <outdir>"""
import sys, os, json, time, numpy as np
from register import load_model, read_level, unit, prefix_of, class_str, B1, B, HEMI
from register_external import nidx
from t30_external import in_region

t0 = time.time()
def log(*a): print(f'[{time.time()-t0:6.0f} s]', *a, flush=True)
DW2WC = {0: 80, 1: 10, 2: 30, 3: 90, 4: 40, 5: 20, 6: 50, 7: 60, 8: 70}
DWNAME = ['water', 'trees', 'grass', 'flooded', 'crops', 'shrub', 'built', 'bare', 'snow']
MIN = 40

def prefix_name(p, depth):
    """the prefix p (an integer of 4*depth bits) written as the class string is: the hemisphere letter, the biome digit, the digits."""
    h = p >> (4 * depth - 1); b = (p >> (4 * depth - 4)) & 7; rest = p & ((1 << (4 * depth - 4)) - 1)
    return f'{HEMI[h]}{b}' + (f'{rest:0{depth-1}X}' if depth > 1 else '')

def entropy_bits(codes):
    c = np.bincount(codes).astype(float); c = c[c > 0]; p = c / c.sum(); return float(-(p * np.log2(p)).sum())

def circ_dist(a, b, n):
    d = np.abs((np.asarray(a) - np.asarray(b)) % n); return np.minimum(d, n - d)

def strat_var(strata, target, n):
    v = 0.0; N = len(strata)
    for s in np.unique(strata):
        m = strata == s; W = m.sum() / N; p = target[m].mean(); v += W * p * (1 - p)
    return v / n

def merged(strata, parent):
    """strata with fewer than two nodes merged into their parent stratum (coded apart from the children by a high bit)."""
    u, cnt = np.unique(strata, return_counts=True); small = set(u[cnt < 2].tolist())
    if not small: return strata
    return np.where(np.isin(strata, list(small)), (parent.astype(np.int64) | (1 << 40)), strata.astype(np.int64))

def main():
    nodes, ext_path, reg_path, outdir = sys.argv[1:5]; os.makedirs(outdir, exist_ok=True)
    d = np.load(nodes); X = unit(d['X'].astype(np.float32)); y = np.where(d['y'] == 95, 90, d['y']).astype(int); lon = d['lon']; lat = d['lat']; n = len(X)
    Rg = np.load(reg_path); assert np.array_equal(Rg['lon'], lon); W = Rg['word']; hemi = Rg['hemi'].astype(int); dg = Rg['digits'].astype(int)
    model = load_model(os.path.splitext(reg_path)[0].replace('register_nodes', 'register_frames'))
    E = np.load(ext_path); pos = {int(v): i for i, v in enumerate(nidx(E['lon'], E['lat']))}; ie = np.array([pos.get(int(v), -1) for v in nidx(lon, lat)]); has = ie >= 0
    def col(name):
        out = np.full(n, -1, int); out[has] = E[name][ie[has]]; return out
    dw = col('dw2023'); cor = col('corine')
    P = {k: prefix_of(W, k).astype(np.int64) for k in (1, 2, 3)}
    res = dict(F6={}, F8={})
    # ---------------------------------------------------------------- F6
    okd = dw >= 0; wc_of_dw = np.array([DW2WC[v] if v >= 0 else -1 for v in dw]); agree = okd & (wc_of_dw == y)
    res['F6']['n_compared'] = int(okd.sum()); res['F6']['agreement'] = round(float(agree.sum() / okd.sum()), 4)
    log(f'F6: {okd.sum()} nodes with Dynamic World; agreement {agree.sum()/okd.sum():.4f}')
    mt = (y == 10) & okd; ag = agree[mt]; dwt = dw[mt]
    th = np.full(n, np.nan)
    for h in (0, 1):
        m = hemi == h; fr = model['frames'][(1, h)]; Z = (X[m] - fr['mu']) @ fr['comp'].T; th[m] = (np.arctan2(Z[:, 1], Z[:, 0]) - fr['origin']) % (2 * np.pi)
    sec1 = th / (2 * np.pi) * B1
    entry = dict(n=int(mt.sum()), n_disagree=int((~ag).sum()), disagree_share=round(float((~ag).mean()), 4), labels={})
    for v in range(9):
        md = (dwt == v)
        if md.sum() < MIN or DW2WC[v] == 10: continue
        lab = dict(n=int(md.sum()), depth={}, biome_ring={})
        for k in (1, 2, 3):
            pk = P[k][mt]; cnt = np.bincount(pk[md]); modal = int(cnt.argmax()); share = float(cnt.max() / md.sum()); share_ag = float((pk[ag] == modal).mean())
            lab['depth'][k] = dict(modal_prefix=prefix_name(modal, k), modal_share=round(share, 3), agreeing_share=round(share_ag, 3),
                                   lift=round(share / share_ag, 2) if share_ag > 0 else None,
                                   effective_prefixes=round(2 ** entropy_bits(pk[md]), 1), agreeing_effective_prefixes=round(2 ** entropy_bits(pk[ag]), 1))
        for h in (0, 1):
            mh = md & (hemi[mt] == h); mah = ag & (hemi[mt] == h)
            if mh.sum() < MIN: continue
            z = np.exp(1j * th[mt][mh]).mean(); ms = (np.angle(z) % (2 * np.pi)) / (2 * np.pi) * B1
            lab['biome_ring'][HEMI[h]] = dict(n=int(mh.sum()), mean_sector=round(float(ms), 2), resultant=round(float(abs(z)), 3),
                                              within_one_sector=round(float((circ_dist(sec1[mt][mh], ms, B1) <= 1).mean()), 3),
                                              agreeing_within_one_sector=round(float((circ_dist(sec1[mt][mah], ms, B1) <= 1).mean()), 3))
        entry['labels'][DWNAME[v]] = lab
        d2 = lab['depth'][2]; br = ' '.join(f"{hh}: sector {b['mean_sector']:.1f} R {b['resultant']:.2f} within one {b['within_one_sector']:.2f}/{b['agreeing_within_one_sector']:.2f}" for hh, b in lab['biome_ring'].items())
        log(f"  tree/DW {DWNAME[v]:8s} n={md.sum():6d} depth 2: modal {d2['modal_prefix']} share {d2['modal_share']:.3f} vs agreeing {d2['agreeing_share']:.3f} (lift {d2['lift']}); effective prefixes {d2['effective_prefixes']} vs {d2['agreeing_effective_prefixes']}; biome ring {br}")
    res['F6']['tree'] = entry
    np.savez_compressed(os.path.join(outdir, 'f6_tree_register.npz'), lon=lon[mt], lat=lat[mt], agree=ag, dw=dwt, prefix2=P[2][mt], hemi=hemi[mt], digits=dg[mt, :2])
    # ---------------------------------------------------------------- F8
    nsamp = 1000; poland = in_region(lon, lat, 'Poland')
    for popname, popmask in (('Poland box', poland & (cor >= 0)), ('CORINE domain', cor >= 0)):
        c3 = cor[popmask]; c1 = c3 // 100; c2 = c3 // 10; cls = y[popmask]
        designs = {'class': cls.astype(np.int64)}
        for k in (1, 2, 3): designs[f'prefix{k}'] = merged(P[k][popmask], P[k - 1][popmask] if k > 1 else np.zeros(popmask.sum(), np.int64))
        designs['class_x_prefix2'] = merged(cls.astype(np.int64) * (1 << 8) + P[2][popmask], cls.astype(np.int64))
        entry = dict(n=int(popmask.sum()), strata={k: int(len(np.unique(v))) for k, v in designs.items()}, n_sample=nsamp, targets={})
        rows = []
        for levname, lab in (('level1', c1), ('level2', c2)):
            for v in np.unique(lab):
                t = lab == v; share = float(t.mean())
                if t.sum() < 20: continue
                vs = share * (1 - share) / nsamp; vd = {k: strat_var(s, t, nsamp) for k, s in designs.items()}
                entry['targets'][f'{levname}:{int(v)}'] = dict(share=round(share, 4), var_srs=vs, **{f'var_{k}': val for k, val in vd.items()},
                                                               **{f'ratio_{k}_class': round(val / vd['class'], 3) for k, val in vd.items() if k != 'class'},
                                                               ratio_class_srs=round(vd['class'] / vs, 3))
                rows.append((levname, share, vd, vs))
        for levname in ('level1', 'level2'):
            r = [x for x in rows if x[0] == levname]; w = np.array([x[1] for x in r])
            entry[f'{levname}_targets'] = len(r)
            entry[f'{levname}_mean_ratio_class_srs'] = round(float(np.average([x[2]['class'] / x[3] for x in r], weights=w)), 3)
            for k in designs:
                if k == 'class': continue
                entry[f'{levname}_mean_ratio_{k}_class'] = round(float(np.average([x[2][k] / x[2]['class'] for x in r], weights=w)), 3)
                entry[f'{levname}_targets_improved_{k}'] = int(sum(1 for x in r if x[2][k] < x[2]['class']))
            log(f"  F8 {popname:14s} n={entry['n']:6d} {levname}: {len(r)} targets; variance ratio to class strata: " + ', '.join(f"{k} {entry[f'{levname}_mean_ratio_{k}_class']:.3f} ({entry[f'{levname}_targets_improved_{k}']}/{len(r)})" for k in designs if k != 'class') + f"; class/SRS {entry[f'{levname}_mean_ratio_class_srs']:.3f}")
        res['F8'][popname] = entry
    json.dump(res, open(os.path.join(outdir, 'register_applications.json'), 'w'), indent=1)
    log(f'written {outdir}/register_applications.json')

if __name__ == '__main__': main()
