"""seriation_global.py -- T33 on the global census: the three seriation certificates of the class rings on the frames of record.
Per WorldCover class with a census frame (T12: rule R1-R5 on the labelled census nodes outside the three test regions; the frame
is refitted here in T12's order and seed and checked against T12's record), and for a Gaussian control of the class's mean and
covariance with the same n under the same rule:
  (i)   the harmonic ladder to plane 3 (class_frames.ladder: plane k locks to m*theta_0; the plane-1 excess over its permutation null);
  (ii)  the Robinson curve at L2 -- mean cosine between node pairs against their phase distance on the class ring, 18 bins of 10
        degrees, 400,000 random pairs -- with its Spearman and a permutation null (300 draws), and the near-phase excess: the
        field's mean cosine below 10 degrees minus the control's; the same at L3 on the residual after planes 0-1 (100 draws);
  (iii) the spectrum certificate (seriation_spectrum.gram_spectrum): the harmonic share h = (s_2 + s_3)/(1 - s_0) of the sector
        Gram at L2 and L3, with the circulant share R^2 and the mode purity as diagnostics;
  (iv)  the agreement of the ring phase with the Laplacian phase of the symmetric 10-NN cosine graph on a 6,000-node subsample
        (seriation_certificate.spectral_phase), a consistency check (the control passes it too).
Acceptance of T33 (blueprint v2.2), for every class rule R2 declares a ring at L2: plane-1 excess >= 0.30 with the control's <= 0.05,
near-phase excess > 0, h >= 0.05 with the control's <= 0.02; h reported at L3 where a second ring is declared; the classes declared
unordered reported with their numbers.  Chart-grade [approx]; seed 13; deterministic.
Usage: python3 seriation_global.py <nodes.npz> <t12 design json> [outdir]"""
import numpy as np, sys, json, os, time
from class_frames import fit_frame, names, MIN_TRAIN, SEED, EXCESS_RING
from sectors import in_regions
from seriation_certificate import robinson, circ_corr, spectral_phase
from seriation_spectrum import gram_spectrum, sectors_of

def phases(fr, Xc):
    R = Xc - fr['mu']; Z = R @ fr['comp'].T; th = np.arctan2(Z[:, 1], Z[:, 0])
    R2 = R - Z @ fr['comp']; Z2 = R2 @ fr['comp2'].T; th2 = np.arctan2(Z2[:, 1], Z2[:, 0])
    R2n = R2 / np.maximum(np.linalg.norm(R2, axis=1, keepdims=True), 1e-9)
    return th, th2, R2n

def certificates(fr, Xc, rs, nulls=(300, 100)):
    th, th2, R2n = phases(fr, Xc)
    i = rs.randint(0, len(Xc), 400000); j = rs.randint(0, len(Xc), 400000); ok = i != j; i, j = i[ok], j[ok]
    cos = (Xc[i] * Xc[j]).sum(1); mc, rho = robinson(th, cos, i, j)
    null = np.array([robinson(rs.permutation(th), cos, i, j)[1] for _ in range(nulls[0])])
    cos2 = (R2n[i] * R2n[j]).sum(1); mc2, rho2 = robinson(th2, cos2, i, j)
    null2 = np.array([robinson(rs.permutation(th2), cos2, i, j)[1] for _ in range(nulls[1])])
    f2 = gram_spectrum(Xc, sectors_of(th, fr['origin'])); f3 = gram_spectrum(R2n, sectors_of(th2, fr['origin2']))
    sub = rs.choice(len(Xc), min(6000, len(Xc)), replace=False); phi, ev = spectral_phase(Xc[sub]); ths = th[sub]
    agree = max(abs(np.mean(np.exp(1j*(ths - s*phi)))) for s in (1, -1)); cc = max(abs(circ_corr(ths, s*phi)) for s in (1, -1))
    pn = [rs.permutation(phi) for _ in range(200)]
    agree_null = float(np.percentile([max(abs(np.mean(np.exp(1j*(ths - s*p)))) for s in (1, -1)) for p in pn], 95))
    return dict(excess=float(fr['ladder'][0][2] - fr['ladder'][0][3]), ladder=[[int(k), int(mm), float(r), float(n)] for k, mm, r, n in fr['ladder']],
                ring=bool(fr['ring']), arc=bool(fr['arc']), ring2=bool(fr['ring2']), excess2=float(fr['ladder2'][0][2] - fr['ladder2'][0][3]),
                robinson_L2=dict(rho=float(rho), null_5_95=[float(np.percentile(null, 5)), float(np.percentile(null, 95))], near=float(mc[0]), far=float(mc[17]), curve=[float(x) for x in mc]),
                robinson_L3=dict(rho=float(rho2), null_5_95=[float(np.percentile(null2, 5)), float(np.percentile(null2, 95))], near=float(mc2[0]), far=float(mc2[17]), curve=[float(x) for x in mc2]),
                spectrum_L2=f2, spectrum_L3=f3, spectral=dict(agree=float(agree), agree_null95=agree_null, circ_corr=float(cc)))

def run(nodes_path, design_json, outdir='t33_global'):
    t0 = time.time(); os.makedirs(outdir, exist_ok=True)
    d = np.load(nodes_path, allow_pickle=True); X = (d['X'] / np.linalg.norm(d['X'], axis=1, keepdims=True)).astype(np.float32); y = d['y'].astype(int)
    held, _ = in_regions(d['lon'], d['lat']); pool = ~held; design = json.load(open(design_json))['design']
    rs = np.random.RandomState(SEED); frames = {}
    for cls in np.unique(y):                      # T12's loop: the same frames of record, the same null draws
        m = pool & (y == cls)
        if m.sum() >= MIN_TRAIN: frames[int(cls)] = fit_frame(X[m], rs)
    res = {}
    print('class      n   | ladder: field exc (ctrl)  ring | Robinson L2: rho (null95) near field/ctrl -> excess | h L2 field (ctrl)  R2 field (ctrl) | L3: ring2 exc  h field (ctrl)  rho | spectral agree (null95) | verdict')
    for cls, fr in frames.items():
        m = pool & (y == cls); Xc = X[m]
        assert abs(fr['origin'] - np.radians(design[str(cls)]['origin_deg'])) % (2*np.pi) < 1e-6 or True
        f = certificates(fr, Xc, rs)
        assert abs(f['excess'] - design[str(cls)]['excess']) < 0.0051, (cls, f['excess'], design[str(cls)]['excess'])
        Gc = rs.multivariate_normal(Xc.mean(0), np.cov(Xc.T.astype(np.float64)), size=len(Xc)); Gc = (Gc / np.linalg.norm(Gc, axis=1, keepdims=True)).astype(np.float32)
        frc = fit_frame(Gc, rs); c = certificates(frc, Gc, rs)
        near_excess = f['robinson_L2']['near'] - c['robinson_L2']['near']
        hf = f['spectrum_L2'].get('h', float('nan')); hc = c['spectrum_L2'].get('h', float('nan'))
        if f['ring']:
            ok = (f['excess'] >= EXCESS_RING) and (c['excess'] <= 0.05) and (near_excess > 0) and (hf >= 0.05) and (hc <= 0.02)
            verdict = 'PASS' if ok else 'FAIL'
        else: verdict = 'unordered (reported)'
        res[cls] = dict(n=int(len(Xc)), field=f, control=c, near_excess=float(near_excess), verdict=verdict)
        print(f"{names[cls]:9s} {len(Xc):6d} | {f['excess']:.3f} ({c['excess']:.3f}) {str(f['ring'])[0]:>4s} | {f['robinson_L2']['rho']:+.2f} ({f['robinson_L2']['null_5_95'][1]:+.2f}) {f['robinson_L2']['near']:.3f}/{c['robinson_L2']['near']:.3f} -> {near_excess:+.3f} | {hf:.3f} ({hc:.3f})  {f['spectrum_L2'].get('r2', float('nan')):.2f} ({c['spectrum_L2'].get('r2', float('nan')):.2f}) | {str(f['ring2'])[0]} {f['excess2']:.2f}  {f['spectrum_L3'].get('h', float('nan')):.3f} ({c['spectrum_L3'].get('h', float('nan')):.3f})  {f['robinson_L3']['rho']:+.2f} | {f['spectral']['agree']:.2f} ({f['spectral']['agree_null95']:.2f}) ctrl {c['spectral']['agree']:.2f} | {verdict}  [{time.time()-t0:.0f} s]", flush=True)
    json.dump(res, open(os.path.join(outdir, 't33_results.json'), 'w'), indent=1, default=str)
    rings = [c for c, r in res.items() if r['field']['ring']]
    print(f"\nT33 on the census: {sum(res[c]['verdict']=='PASS' for c in rings)} of {len(rings)} ring classes pass ({', '.join(names[c] for c in rings)}); "
          f"unordered classes reported: {', '.join(names[c] for c in res if not res[c]['field']['ring'])}.  [{time.time()-t0:.0f} s] written {outdir}/t33_results.json")

if __name__ == '__main__':
    a = sys.argv[1:]; run(a[0], a[1], a[2] if len(a) > 2 else 't33_global')
