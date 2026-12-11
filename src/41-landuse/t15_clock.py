"""t15_clock.py -- T15 of the 41-landuse blueprint, the crop clock (hypothesis Y3, row E17): is the phase of the crop ring the cropping
calendar, reversed between the hemispheres at matched climate?  The test as fixed in Section 6.4 of the manuscript (T15):
 (i)  the Jammalamadaka-Sarma circular correlation between the crop phase and the planting date (Sacks et al. 2010, filled 5-arcmin
      calendars, the date as the angle 2*pi*day/365) per hemisphere and pooled, with a 2-degree-block permutation null (the planting
      angles permuted between blocks, 500 draws); the orientation of a plane is a convention, so |rho| is read;
 (ii) the circular mean phase difference between southern- and northern-hemisphere crop nodes at matched |latitude| (5-degree bins)
      and matched Koeppen class (>= 40 nodes each hemisphere): a calendar puts it within 45 degrees of pi, an invariant reading
      within 45 degrees of 0.
Y3 closes positive iff (i) |rho| >= 0.5 with p < 0.01 in both hemispheres and (ii) within 45 degrees of pi in at least three
quarters of the populated bins.  The "dominant crop" of a node is not in the Sacks data; four fixed readings of the planting
angle are reported: maize, spring wheat, rice, and the circular mean of all 25 calendars.  The crop phase is read on the frame
of record (the top plane; the crop level is unordered there, R2's fallback) and on the regional rings that lock (Africa 0.57,
North America 0.52; class_frames.fit_frame per continent).  Chart-grade [approx].
Usage: python3 t15_clock.py --nodes nodes_global.npz --frames sector_frames_global.npz --ext external_table.npz --classframes <dir> --out t15_global"""
import argparse, json, os, sys, time
import numpy as np

SEED = 13; NPERM = 500; MIN_BIN = 40
CROPS = ['barley', 'barley_winter', 'cassava', 'cotton', 'groundnuts', 'maize', 'maize_2', 'millet', 'oats', 'oats_winter', 'potatoes', 'pulses', 'rapeseed_winter',
         'rice', 'rice_2', 'rye_winter', 'sorghum', 'sorghum_2', 'soybeans', 'sugarbeets', 'sunflower', 'sweet_potatoes', 'wheat', 'wheat_winter', 'yams']

def key(lon, lat): return np.round(lon, 6) * 1000 + np.round(lat, 6) / 1000
def cmean(a): return float(np.angle(np.mean(np.exp(1j * a))))
def circ_corr(a, b):
    """Jammalamadaka-Sarma circular correlation."""
    sa = np.sin(a - cmean(a)); sb = np.sin(b - cmean(b)); d = np.sqrt((sa**2).sum() * (sb**2).sum())
    return float((sa * sb).sum() / d) if d > 0 else 0.0
def wrap_deg(x): return float(np.degrees((x + np.pi) % (2*np.pi) - np.pi))

def block_null(th, ang, blocks, rs, n=NPERM):
    """the planting angles permuted between 2-degree blocks (every node of a block takes the angle of another block's nodes, matched by rank
    within the block); returns the null distribution of |rho|."""
    ub, inv = np.unique(blocks, return_inverse=True); nb = len(ub)
    members = [np.flatnonzero(inv == j) for j in range(nb)]; out = []
    for _ in range(n):
        perm = rs.permutation(nb); ang_p = np.empty_like(ang)
        for j in range(nb):
            src = members[perm[j]]; dst = members[j]
            ang_p[dst] = rs.choice(ang[src], len(dst), replace=True)
        out.append(abs(circ_corr(th, ang_p)))
    return np.array(out)

def test_i(th, ang, lat, lon, rs):
    res = {}
    blocks = (np.floor(lon / 2) * 1000 + np.floor(lat / 2)).astype(int)
    for name, m in (('north', lat > 0), ('south', lat < 0), ('pooled', np.ones(len(lat), bool))):
        if m.sum() < 100: res[name] = dict(n=int(m.sum())); continue
        rho = circ_corr(th[m], ang[m]); null = block_null(th[m], ang[m], blocks[m], rs)
        res[name] = dict(n=int(m.sum()), rho=rho, abs_rho=abs(rho), null99=float(np.percentile(null, 99)), p=float((null >= abs(rho)).mean()), blocks=int(len(np.unique(blocks[m]))))
    return res

def test_ii(th, lat, kop):
    bins = {}
    ab = np.floor(np.abs(lat) / 5).astype(int)
    for b in np.unique(ab):
        for k in np.unique(kop):
            if k <= 0: continue
            n_ = (ab == b) & (kop == k) & (lat > 0); s_ = (ab == b) & (kop == k) & (lat < 0)
            if n_.sum() >= MIN_BIN and s_.sum() >= MIN_BIN:
                d = cmean(th[s_]) - cmean(th[n_])
                bins[f'{int(b)*5}-{int(b)*5+5}|k{int(k)}'] = dict(n_north=int(n_.sum()), n_south=int(s_.sum()), delta_deg=round(wrap_deg(d), 1), to_pi=round(abs(wrap_deg(d - np.pi)), 1), to_0=round(abs(wrap_deg(d)), 1))
    npop = len(bins); near_pi = sum(v['to_pi'] <= 45 for v in bins.values()); near_0 = sum(v['to_0'] <= 45 for v in bins.values())
    return dict(bins=bins, populated=npop, within_45_of_pi=near_pi, within_45_of_0=near_0, pass_ii=bool(npop > 0 and near_pi >= 0.75 * npop))

def main():
    ap = argparse.ArgumentParser()
    for k in ('nodes', 'frames', 'ext', 'classframes', 'out'): ap.add_argument('--' + k, required=True)
    a = ap.parse_args(); os.makedirs(a.out, exist_ok=True); t0 = time.time(); rs = np.random.RandomState(SEED)
    sys.path.insert(0, a.classframes); import class_frames as CF
    N = np.load(a.nodes); X = N['X'].astype(np.float32); y = N['y']; lon = N['lon']; lat = N['lat']
    E = np.load(a.ext); ek = key(E['lon'], E['lat']); o = np.argsort(ek); p = np.searchsorted(ek[o], key(lon, lat)); ix = o[np.clip(p, 0, len(o)-1)]; assert np.allclose(ek[ix], key(lon, lat))
    kop = E['koppen'][ix]; plant = {c: E[f'sacks_{c}_plant'][ix].astype(float) for c in CROPS}
    m = y == 40; cont = CF.continent(lon, lat)
    f = np.load(a.frames); mu, comp, meta = f['mu_40'], f['comp_40'], f['meta_40']
    Z = (X[m] - mu) @ comp.T; th_rec = np.arctan2(Z[:, 1], Z[:, 0])
    frames = {'record (top plane; level unordered)': (th_rec, np.ones(m.sum(), bool), dict(excess=None, ring=bool(meta[0])))}
    for c in ('Africa', 'North America'):
        mc = cont[m] == c; fr = CF.fit_frame(X[m][mc], np.random.RandomState(SEED)); Zc = (X[m][mc] - fr['mu']) @ fr['comp'].T
        thc = np.full(m.sum(), np.nan); thc[mc] = np.arctan2(Zc[:, 1], Zc[:, 0])
        frames[f'regional {c}'] = (thc, mc, dict(excess=round(float(fr['ladder'][0][2] - fr['ladder'][0][3]), 3), ring=bool(fr['ring'])))
    # planting-angle readings
    def ang_of(cols):
        A = np.stack([plant[c] for c in cols], 1); ok = A >= 0; z = np.where(ok, np.exp(2j * np.pi * A / 365), 0).sum(1); cnt = ok.sum(1)
        return np.where(cnt > 0, np.angle(z), np.nan), cnt
    readings = {'maize': ang_of(['maize']), 'wheat (spring)': ang_of(['wheat']), 'rice': ang_of(['rice']), 'all 25 calendars (circular mean)': ang_of(CROPS)}
    res = dict(n_crop=int(m.sum()), frames={}, verdict={})
    lat_c = lat[m]; lon_c = lon[m]; kop_c = kop[m]
    for fname, (th, mask, info) in frames.items():
        entry = dict(info=info, n=int(mask.sum()), i={}, ii=None)
        for rname, (ang, cnt) in readings.items():
            am = ang[m]; ok = mask & np.isfinite(am) & np.isfinite(th)
            entry['i'][rname] = test_i(th[ok], am[ok], lat_c[ok], lon_c[ok], rs)
            print(f"{fname:40s} {rname:34s} " + ' '.join(f"{h}: n={v.get('n')} |rho|={v.get('abs_rho', float('nan')):.3f} null99={v.get('null99', float('nan')):.3f} p={v.get('p', float('nan')):.3f}" for h, v in entry['i'][rname].items()), flush=True)
        ok = mask & np.isfinite(th)
        entry['ii'] = test_ii(th[ok], lat_c[ok], kop_c[ok])
        print(f"{fname:40s} (ii): populated bins {entry['ii']['populated']}, within 45 of pi {entry['ii']['within_45_of_pi']}, within 45 of 0 {entry['ii']['within_45_of_0']} -> {'pass' if entry['ii']['pass_ii'] else 'fail'}", flush=True)
        for k, v in entry['ii']['bins'].items(): print('    ', k, v)
        res['frames'][fname] = entry
    # the verdict on each frame and reading: (i) in both hemispheres and (ii)
    for fname, entry in res['frames'].items():
        for rname, r in entry['i'].items():
            both = all(h in r and r[h].get('abs_rho', 0) >= 0.5 and r[h].get('p', 1) < 0.01 for h in ('north', 'south'))
            res['verdict'][f'{fname} | {rname}'] = dict(i_both_hemispheres=bool(both), ii=entry['ii']['pass_ii'], positive=bool(both and entry['ii']['pass_ii']))
    json.dump(res, open(os.path.join(a.out, 't15_results.json'), 'w'), indent=1, default=lambda o: o.item() if hasattr(o, 'item') else str(o))
    print(f'[{time.time()-t0:.0f} s] written {a.out}/t15_results.json')

if __name__ == '__main__': main()
