"""t28_applications.py -- T28 of the 41-landuse blueprint: the application demonstrations on the global census (F2, F5, F6, F8).
F1, F4 and F7 need the 10 m products (T17), the change exports (T26) and the aggregated products (T25) and wait; F3 (type layers
where Y1 holds) has no demonstration, Y1 having closed negative (T14).
  F2  the climate-regime sub-classes: leave-one-continent-out (S1), the sector -> dominant Koeppen group table fitted on the
      training continents under the fold frame (T11), the group of a held-out node predicted from its (class, L2) stratum;
      accuracy against the class-only prediction (the class's dominant group on the training continents) and against the held-out
      continent's own majority group (an oracle no design reaches), per fold within support (D-8) and pooled.
  F5  content retrieval by prefix (M12): on 5,000 probe nodes the ten 64-D cosine nearest neighbours among all census nodes; per
      prefix level (class; class.L2; class.L2.L3; the full register) the recall@10 of the prefix set and its size as a fraction of
      the census; against product quantisation 4 x 256 (32 bits, fitted on a 60,000-node training sample, seed 13) read by its
      first 1, 2, 3, 4 sub-codes (8, 16, 24, 32 bits).
  F6  cross-product harmonisation: WorldCover against Dynamic World 2023 at the census nodes (crosswalk water->80, trees->10,
      grass->30, flooded->90, crops->40, shrub->20, built->50, bare->60, snow->70); for each class with a ring or arc of record,
      the disagreeing nodes placed on the class ring: their resultant and mean sector per Dynamic World label (E15's table), the
      share within one sector of that label's position against the same share for the agreeing nodes (the lift), and the figure
      harmonisation.pdf (the tree nodes Dynamic World does not call trees, by sector hue).
  F8  a stratified sampling design: the CORINE 2018 nodes of the Poland box (the test region) and of the whole CORINE domain as
      the population; the share of each CORINE level-1 and level-2 class estimated from a stratified sample under proportional
      allocation, strata = (class, L2) against strata = class and simple random sampling; the variance ratio per target and its
      mean over targets weighted by the target's share (a stratum with fewer than two nodes merges into its class stratum).
Chart-grade [approx] (floats in the frames and the embeddings); the counts are exact.
Usage: python3 t28_applications.py --nodes nodes_global.npz --register register_global.npz --frames sector_frames_global.npz
       --folds <dir with frames_<c>.npz> --ext external_table.npz --t13 t13_results.json --out t28_global"""
import argparse, json, os, time
import numpy as np
from sklearn.cluster import KMeans
from sklearn.neighbors import NearestNeighbors
from t30_external import NAMES, CONTS, REGIONS, CORINE, Frame, record_frames, fold_frames, continent, in_region, key, B2, B3, SEED, MIN

GROUP = np.array([-1] + [0]*3 + [1]*4 + [2]*9 + [3]*12 + [4]*2); GNAME = 'ABCDE'
DW2WC = {0: 80, 1: 10, 2: 30, 3: 90, 4: 40, 5: 20, 6: 50, 7: 60, 8: 70}
DWNAME = ['water', 'trees', 'grass', 'flooded', 'crops', 'shrub', 'built', 'bare', 'snow']
CLS = list(NAMES)

def grid_key(lon, lat): return np.round((lon - 0.1) / 0.2).astype(np.int64) * 100000 + np.round((lat - 0.1) / 0.2).astype(np.int64)

def circ_dist(a, b, n=B2):
    """circular distance in sectors between sector positions a and b (floats, mod n)."""
    d = np.abs((np.asarray(a) - np.asarray(b)) % n); return np.minimum(d, n - d)

def strat_var(strata, target, n):
    """variance of the stratified estimator of the share of `target` (bool) under proportional allocation of n draws:
    (1/n) sum_h W_h p_h (1 - p_h); strata as integer labels."""
    v = 0.0; N = len(strata)
    for s in np.unique(strata):
        m = strata == s; W = m.sum() / N; p = target[m].mean(); v += W * p * (1 - p)
    return v / n

def main():
    ap = argparse.ArgumentParser()
    for k in ('nodes', 'register', 'frames', 'folds', 'ext', 't13', 'out'): ap.add_argument('--' + k, required=True)
    a = ap.parse_args(); os.makedirs(a.out, exist_ok=True); t0 = time.time(); rs = np.random.RandomState(SEED)
    N = np.load(a.nodes); X = N['X'].astype(np.float32); y = N['y']; lon = N['lon']; lat = N['lat']; n = len(y)
    E = np.load(a.ext); ekey = key(E['lon'], E['lat']); order = np.argsort(ekey); pos = np.searchsorted(ekey[order], key(lon, lat)); ix = order[np.clip(pos, 0, len(order)-1)]
    assert np.allclose(ekey[ix], key(lon, lat)), 'node -> external table match failed'
    kop = E['koppen'][ix].astype(int); dw = E['dw2023'][ix].astype(int); cor = E['corine'][ix].astype(int)
    Rg = np.load(a.register); rkey = grid_key(Rg['lon'], Rg['lat']); rorder = np.argsort(rkey); rpos = np.searchsorted(rkey[rorder], grid_key(lon, lat))
    rix = rorder[np.clip(rpos, 0, len(rorder)-1)]; has_reg = rkey[rix] == grid_key(lon, lat)   # by grid node, as t15_identity.py
    D = np.full((n, 4), -1, int); D[has_reg] = Rg['digits'][rix[has_reg]]
    assert (Rg['label'][rix[has_reg]] == y[has_reg]).all(), 'register label disagrees with the node label'
    cont = continent(lon, lat); support = {k: v['support'] for k, v in json.load(open(a.t13))['cells'].items()}
    rec = record_frames(a.frames); folds = {c: fold_frames(os.path.join(a.folds, f'frames_{c.replace(" ", "_")}.npz')) for c in CONTS}
    print(f'nodes {n}; with register {has_reg.sum()}; koppen {(kop > 0).sum()}; dynamic world {(dw >= 0).sum()}; corine {(cor >= 0).sum()}  [{time.time()-t0:.0f} s]', flush=True)
    res = dict(F2={}, F5={}, F6={}, F8={})

    # ================= F2: the climate-regime sub-classes, leave-one-continent-out
    print('\nF2 climate regime from (class, L2): accuracy of the Koeppen group, held-out continent under the fold frame, vs class-only', flush=True)
    okk = GROUP[np.clip(kop, 0, 30)] >= 0; okk &= kop > 0
    for cls in CLS:
        name = NAMES[cls]; cells = {}
        for c in CONTS:
            fr = folds[c].get(cls)
            if fr is None: continue
            te = (y == cls) & (cont == c) & okk; tr = (y == cls) & (cont != c) & (cont != 'Antarctica') & okk
            if te.sum() < MIN or tr.sum() < 400: continue
            fr.fit_fallbacks(X[tr], np.random.RandomState(SEED))
            L2tr = fr.encode(X[tr])[0]; L2te = fr.encode(X[te])[0]; gtr = GROUP[kop[tr]]; gte = GROUP[kop[te]]
            base = np.bincount(gtr, minlength=5).argmax()
            table = np.full(B2, base)
            for s in range(B2):
                m = L2tr == s
                if m.sum() >= MIN: table[s] = np.bincount(gtr[m], minlength=5).argmax()
            pred = table[L2te]
            acc = float((pred == gte).mean()); acc0 = float((gte == base).mean()); acc1 = float((gte == np.bincount(gte, minlength=5).argmax()).mean())
            cells[c] = dict(n_test=int(te.sum()), ring=bool(fr.ring), arc=bool(fr.arc), support=support.get(f'{name}|{c}', '?'),
                            acc_regime=round(acc, 3), acc_class=round(acc0, 3), acc_majority=round(acc1, 3), gain=round(acc - acc0, 3), gain_majority=round(acc - acc1, 3),
                            table=''.join(GNAME[g] for g in table), base=GNAME[base])
            print(f'  {name:8s} {c:14s} n={te.sum():6d} {"ring" if fr.ring else "arc " if fr.arc else "none"} {cells[c]["support"]:3s} regime {acc:.3f} class-only {acc0:.3f} majority {acc1:.3f} gain {acc-acc0:+.3f} / {acc-acc1:+.3f} table {cells[c]["table"]} base {GNAME[base]}', flush=True)
        if cells:
            ins = [v for v in cells.values() if v['support'] == 'in']
            pooled_n = sum(v['n_test'] for v in cells.values())
            res['F2'][name] = dict(cells=cells,
                                   in_support=dict(folds=len(ins), gain_min=min(v['gain'] for v in ins) if ins else None, gain_max=max(v['gain'] for v in ins) if ins else None,
                                                   acc_min=min(v['acc_regime'] for v in ins) if ins else None, acc_max=max(v['acc_regime'] for v in ins) if ins else None),
                                   pooled=dict(n=pooled_n, acc_regime=round(sum(v['acc_regime'] * v['n_test'] for v in cells.values()) / pooled_n, 3),
                                               acc_class=round(sum(v['acc_class'] * v['n_test'] for v in cells.values()) / pooled_n, 3),
                                               acc_majority=round(sum(v['acc_majority'] * v['n_test'] for v in cells.values()) / pooled_n, 3)))
            print(f'  {name:8s} in support: {len(ins)} folds, gain {res["F2"][name]["in_support"]["gain_min"]}..{res["F2"][name]["in_support"]["gain_max"]}; pooled regime {res["F2"][name]["pooled"]["acc_regime"]} class {res["F2"][name]["pooled"]["acc_class"]}', flush=True)

    # ================= F5: retrieval by prefix against product quantisation
    print(f'\nF5 retrieval by prefix  [{time.time()-t0:.0f} s]', flush=True)
    ok = has_reg; idx = np.flatnonzero(ok); Xn = X[idx] / np.linalg.norm(X[idx], axis=1, keepdims=True); Dn = D[idx]; m = len(idx)
    probe = rs.choice(m, 5000, replace=False)
    nn = NearestNeighbors(n_neighbors=11, metric='cosine', algorithm='brute').fit(Xn); _, NB = nn.kneighbors(Xn[probe]); NB = NB[:, 1:]
    print(f'  64-D ten nearest neighbours of {len(probe)} probes among {m} nodes  [{time.time()-t0:.0f} s]', flush=True)
    def prefix_eval(codes, name, bits):
        """codes: (m, levels) integer digits; per level the recall@10 of the prefix set and its mean size fraction."""
        out = []
        for lev in range(codes.shape[1]):
            mult = np.array([np.prod([int(codes[:, j].max()) + 1 for j in range(k + 1, lev + 1)]) for k in range(lev + 1)], dtype=np.int64)
            pid = np.unique((codes[:, :lev + 1] * mult).sum(1), return_inverse=True)[1]
            counts = np.bincount(pid); rec = (pid[NB] == pid[probe][:, None]).mean(1); size = counts[pid[probe]] / m
            out.append(dict(level=lev + 1, bits=bits[lev], recall10=round(float(rec.mean()), 4), recall10_median=round(float(np.median(rec)), 3),
                            set_fraction=round(float(size.mean()), 5), set_fraction_median=round(float(np.median(size)), 6), prefixes=int(len(np.unique(pid)))))
            print(f'  {name:14s} level {lev+1} ({bits[lev]:4.1f} bits, {out[-1]["prefixes"]:6d} prefixes): recall@10 {rec.mean():.3f} (median {np.median(rec):.2f}); set fraction {size.mean():.5f} (median {np.median(size):.6f})', flush=True)
        return out
    from design import RADIX
    res['F5']['register'] = prefix_eval(Dn, 'register', [float(np.log2(np.prod(RADIX[:k + 1]))) for k in range(4)])
    sub = rs.choice(m, 60000, replace=False); PQ = np.zeros((m, 4), int); cents = []
    for q in range(4):
        sl = slice(16 * q, 16 * q + 16); km = KMeans(256, n_init=1, random_state=SEED, max_iter=50).fit(Xn[sub][:, sl]); PQ[:, q] = km.predict(Xn[:, sl]); cents.append(km.cluster_centers_)
    print(f'  PQ 4 x 256 fitted on {len(sub)} nodes  [{time.time()-t0:.0f} s]', flush=True)
    res['F5']['pq_4x256'] = prefix_eval(PQ, 'PQ 4 x 256', [8.0, 16.0, 24.0, 32.0])
    # the class prefix alone, read as the label: the share of a probe's ten neighbours with the same WorldCover label
    res['F5']['same_label_neighbours'] = round(float((y[idx][NB] == y[idx][probe][:, None]).mean()), 4)

    # ================= F6: harmonisation with Dynamic World on the class ring
    print(f'\nF6 harmonisation: WorldCover against Dynamic World 2023 on the class ring  [{time.time()-t0:.0f} s]', flush=True)
    okd = (dw >= 0) & has_reg; wc_of_dw = np.array([DW2WC[d] if d >= 0 else -1 for d in dw])
    agree = okd & (wc_of_dw == y); disagree = okd & (wc_of_dw != y)
    res['F6']['n_compared'] = int(okd.sum()); res['F6']['agreement'] = round(float(agree.sum() / okd.sum()), 4)
    print(f'  {okd.sum()} nodes compared; agreement {agree.sum()/okd.sum():.4f}', flush=True)
    fig = {}
    for cls in CLS:
        fr = rec.get(cls)
        if fr is None or not (fr.ring or fr.arc): continue
        name = NAMES[cls]; mc = (y == cls) & okd
        if mc.sum() < 400: continue
        th = fr.encode(X[mc])[2]; sec = th / (2 * np.pi) * B2; dwc = dw[mc]; ag = agree[mc]
        entry = dict(n=int(mc.sum()), n_disagree=int((~ag).sum()), disagree_share=round(float((~ag).mean()), 4), ring=bool(fr.ring), arc=bool(fr.arc), labels={})
        for d in range(9):
            md = dwc == d
            if md.sum() < MIN or DW2WC[d] == cls: continue
            z = np.exp(1j * th[md]).mean(); mean_sec = (np.angle(z) % (2 * np.pi)) / (2 * np.pi) * B2; R = abs(z)
            near_d = float((circ_dist(sec[md], mean_sec) <= 1).mean()); near_all = float((circ_dist(sec[ag], mean_sec) <= 1).mean())
            entry['labels'][DWNAME[d]] = dict(n=int(md.sum()), mean_sector=round(float(mean_sec), 2), resultant=round(float(R), 3),
                                              within_one_sector=round(near_d, 3), agreeing_within_one_sector=round(near_all, 3),
                                              lift=round(near_d / near_all, 2) if near_all > 0 else None)
            print(f'  {name:8s} DW {DWNAME[d]:8s} n={md.sum():6d} sector {mean_sec:5.2f} R {R:.3f} within one sector {near_d:.3f} vs agreeing {near_all:.3f} lift {near_d/max(near_all,1e-9):.2f}', flush=True)
        res['F6'][name] = entry
        if cls == 10: fig = dict(lon=lon[mc], lat=lat[mc], sector=sec, agree=ag, dw=dwc)
    np.savez_compressed(os.path.join(a.out, 'f6_tree_dw.npz'), **fig)

    # ================= F8: stratified sampling design on the CORINE nodes
    print(f'\nF8 stratified sampling: strata (class, L2) against class and simple random sampling  [{time.time()-t0:.0f} s]', flush=True)
    nsamp = 1000
    for popname, popmask in (('Poland box', in_region(lon, lat, 'Poland') & (cor >= 0) & has_reg), ('CORINE domain', (cor >= 0) & has_reg)):
        c3 = cor[popmask]; c1 = c3 // 100; c2 = c3 // 10; cls_s = D[popmask, 0]; l2 = D[popmask, 1]
        st_class = cls_s; st_reg = cls_s * B2 + l2
        # a (class, L2) stratum with fewer than two nodes merges into its class stratum (coded as sector 99)
        u, cnt = np.unique(st_reg, return_counts=True); small = set(u[cnt < 2].tolist())
        st_reg = np.where(np.isin(st_reg, list(small)), cls_s * B2 + 99, st_reg) if small else st_reg
        entry = dict(n=int(popmask.sum()), strata_class=int(len(np.unique(st_class))), strata_register=int(len(np.unique(st_reg))), n_sample=nsamp, targets={})
        rows = []
        for levname, lab in (('level1', c1), ('level2', c2)):
            for v in np.unique(lab):
                t = lab == v; share = float(t.mean())
                if t.sum() < 20: continue
                vs = share * (1 - share) / nsamp; vc = strat_var(st_class, t, nsamp); vr = strat_var(st_reg, t, nsamp)
                entry['targets'][f'{levname}:{int(v)}'] = dict(share=round(share, 4), var_srs=vs, var_class=vc, var_register=vr,
                                                               ratio_class_srs=round(vc / vs, 3), ratio_register_class=round(vr / vc, 3), ratio_register_srs=round(vr / vs, 3))
                rows.append((levname, share, vc / vs, vr / vc, vr / vs))
        for levname in ('level1', 'level2'):
            r = [x for x in rows if x[0] == levname]; w = np.array([x[1] for x in r])
            entry[f'{levname}_mean_ratio_register_class'] = round(float(np.average([x[3] for x in r], weights=w)), 3)
            entry[f'{levname}_mean_ratio_class_srs'] = round(float(np.average([x[2] for x in r], weights=w)), 3)
            entry[f'{levname}_mean_ratio_register_srs'] = round(float(np.average([x[4] for x in r], weights=w)), 3)
            entry[f'{levname}_targets'] = len(r); entry[f'{levname}_targets_improved'] = int(sum(1 for x in r if x[3] < 1))
            print(f'  {popname:14s} n={entry["n"]:6d} strata {entry["strata_class"]}/{entry["strata_register"]} {levname}: {len(r)} targets; variance ratio register/class {entry[f"{levname}_mean_ratio_register_class"]:.3f} (improved {entry[f"{levname}_targets_improved"]}/{len(r)}); class/SRS {entry[f"{levname}_mean_ratio_class_srs"]:.3f}; register/SRS {entry[f"{levname}_mean_ratio_register_srs"]:.3f}', flush=True)
        res['F8'][popname] = entry
    json.dump(res, open(os.path.join(a.out, 't28_results.json'), 'w'), indent=1)
    print(f'\nwritten {a.out}/t28_results.json  [{time.time()-t0:.0f} s]')

if __name__ == '__main__': main()
