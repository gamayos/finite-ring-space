#!/usr/bin/env python3
"""dispersion_test.py — the dynamical-temperature identification of the spread against measured H I dispersions
(Section 5.1 of 32-dark; ticket T76, decision D170 (a) of 6 December 2026).

The identification takes the spread of the rotation angle to be arctan(sigma_v / v_circ), read through
g_obs = g_b sec^2(alpha) with sin^2(alpha) = exp(-sqrt x). Three readings are simulated against the residuals of the
SPARC rotation curves: A, an independent phase at each point; B, one phase offset for each galaxy; C, a spread that
each ring averages in its speed. The simulation is seeded (numpy, 20,000 samples; 60 x 400 for the drawn dispersions)
and holds the phase below a cap; it runs at the caps of 89 and 80 degrees. It is the record script
reports/review-20261205-2/y2_ring_checks.py of the paper's revision, as a function of the cap.

Measured H I dispersions [import]:
  THINGS        Ianjamasimanana et al. 2012 (AJ 144, 96), Table 1: single-Gaussian sigma_1G, narrow component sigma_n (km/s)
  LITTLE THINGS Iorio et al. 2017 (MNRAS 466, 4159), Table 2: median sigma_v of the 3D fit (km/s)
  VLA-ANGST/THINGS dwarfs  Stilp et al. 2013 (ApJ 765, 136), Table 4: width of the central peak, sigma_central (km/s)

    python3 dispersion_test.py        (reads data/ beside this file; about 20 s)"""
import numpy as np, zipfile, io, os, sys
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data")
RESULTS = {}                          # cap -> the statistics of each selection (the registry's checks read them)
FAILS = {}                            # cap -> the failed checks of the run


def run_cap(CAP):
    """The whole test at the cap CAP (degrees) of the phase; returns (the statistics of each selection, the failed checks)."""
    rng = np.random.default_rng(20261205); NSIM = 20000; OUT = {}
    c = 2.99792458e8; H0 = 67.4e3/3.0857e22; a0 = c*H0/(2*np.pi); kpc = 3.0857e19
    nu    = lambda y: 1/(1-np.exp(-np.sqrt(y)))
    alpha = lambda x: np.arcsin(np.exp(-np.sqrt(x)/2))
    THINGS = {"NGC2366":(12.1,7.9),"NGC2403":(11.1,6.6),"UGC04305":(9.1,5.2),"NGC2841":(16.3,10.4),"NGC2903":(13.3,8.8),
     "NGC2976":(11.9,8.4),"NGC3198":(13.1,8.8),"IC2574":(10.1,5.9),"NGC3521":(17.4,12.4),"NGC4214":(8.8,4.5),
     "DDO154":(9.7,6.0),"NGC5055":(14.0,8.3),"NGC6946":(10.4,6.1),"NGC7331":(19.5,11.5),"NGC7793":(10.6,6.6)}
    STILP = {"NGC7793":8.1,"IC2574":7.2,"NGC4214":6.5,"UGC04305":7.1,"NGC2366":10.1,"DDO154":7.5,"NGC3741":7.2,"UGC07577":6.0,"UGC04483":8.5}
    LT = {"DDO154":8.5,"DDO168":8.8,"NGC2366":12.6,"UGC04305":9.0,"UGC05918":6.3,"UGC07559":9.1}
    rows = {}
    for l in open(os.path.join(DATA,"SPARC_Lelli2016c.mrt")).readlines()[98:]:
        p = l.split()
        if len(p) < 19: continue
        try: rows[p[0]] = dict(inc=float(p[5]), vflat=float(p[15]), Q=int(p[17]))
        except Exception: pass
    z = zipfile.ZipFile(os.path.join(DATA,"Rotmod_LTG.zip")); G = {}
    for fn in sorted(z.namelist()):
        if not fn.endswith("_rotmod.dat"): continue
        name = os.path.basename(fn).replace("_rotmod.dat","")
        if name not in rows: continue
        dd = np.loadtxt(io.StringIO(z.read(fn).decode()))
        R,Vobs,eV,Vgas,Vdisk,Vbul = dd[:,0],dd[:,1],dd[:,2],dd[:,3],dd[:,4],dd[:,5]
        vb2 = Vgas*np.abs(Vgas)+0.5*Vdisk**2+0.7*Vbul**2
        m = (vb2>0)&(Vobs>0)&(eV/Vobs<0.10)
        if m.sum() < 5: continue
        gb = vb2[m]*1e6/(R[m]*kpc); go = Vobs[m]**2*1e6/(R[m]*kpc); x = gb/a0
        G[name] = dict(x=x, r=np.log10(go)-np.log10(gb*nu(x)), e=2*eV[m]/Vobs[m]/np.log(10), V=Vobs[m], **rows[name])
    print(f"a0 = {a0:.4e} m/s^2; {len(G)} galaxies with at least 5 points at dV/V < 10 %")
    fails = 0
    def check(name, ok):
        nonlocal fails; print(("  PASS  " if ok else "  FAIL  ")+name); fails += (not ok)

    def lin(g, sig):                       # the paper's linear law, dex
        return 2*np.tan(alpha(g["x"]))*np.arctan(sig/g["V"])/np.log(10)
    def draw(g, sig, mode):                # exact law: log10 of sec^2(alpha+eps)/sec^2(alpha), eps ~ N(0, arctan(sigma/V))
        a = alpha(g["x"]); da = np.arctan(sig/g["V"]); n = NSIM
        eps = rng.standard_normal((n,1))*da if mode=="B" else rng.standard_normal((n,len(a)))*da
        t = np.clip(np.abs(a+eps), 0, np.radians(CAP))
        return 2*np.log10(np.cos(a)/np.cos(t))

    def run(sel, label, smin=0.10, quiet=False):
        """A: independent phase at each point, galaxy mean removed.  B: one phase offset per galaxy.  C: mean shift of an unresolved spread.
           Statistic: sum of squared residuals over the points where the linear law predicts at least smin dex.  No measurement error is
           added to the simulation, so the observed sum is an upper bound of the intrinsic one."""
        say = (lambda *a, **k: None) if quiet else print
        obsA=obsB=0.0; simA=np.zeros(NSIM); simB=np.zeros(NSIM); npt=0; ng=0; biasP=[]; biasO=[]; rowsout=[]
        for name,sig in sel:
            g = G[name]; m = lin(g,sig) >= smin
            if m.sum() < 3: continue
            ng += 1; npt += m.sum(); r = g["r"][m]
            dA = draw(g,sig,"A")[:,m]; dB = draw(g,sig,"B")[:,m]
            obsA += np.sum((r-r.mean())**2); simA += np.sum((dA-dA.mean(1,keepdims=True))**2,1)
            obsB += np.sum(r**2);            simB += np.sum(dB**2,1)
            biasP.append(np.mean(2*np.log10(np.mean(10**(dA/2),0)))); biasO.append(r.mean())   # a ring measures a speed: the square of the mean speed
            rowsout.append((name,m.sum(),sig,np.degrees(np.mean(np.arctan(sig/g["V"][m]))),np.sqrt(np.mean(lin(g,sig)[m]**2)),r.std(),np.sqrt(np.mean(r**2)),r.mean(),biasP[-1]))
        pA = (simA<=obsA).mean(); pB = (simB<=obsB).mean()
        say(f"\n== {label}: {ng} galaxies, {npt} points with a predicted scatter of at least {smin} dex")
        if len(rowsout) <= 20:
            say("   galaxy     n  sigma d_alpha  law_rms  obs_within  obs_total  obs_mean  C_shift")
            for t in rowsout: say("   %-9s %3d %5.1f  %5.1f   %.3f    %.3f       %.3f     %+.3f    %+.3f" % t)
        say(f"   A: observed within-galaxy sum of squares {obsA:.3f}; simulated median {np.median(simA):.3f}; ratio of rms {np.sqrt(obsA/np.median(simA)):.2f}; fraction of simulations at or below the observed: {pA:.5f}")
        say(f"   B: observed total sum of squares {obsB:.3f}; simulated median {np.median(simB):.3f}; ratio of rms {np.sqrt(obsB/np.median(simB)):.2f}; fraction at or below: {pB:.5f}")
        bo = np.array(biasO); bp = np.array(biasP); se = bo.std(ddof=1)/np.sqrt(len(bo)) if len(bo)>1 else float('nan')
        say(f"   C: mean residual of the galaxies {bo.mean():+.3f} +- {se:.3f} dex; mean shift predicted {bp.mean():+.3f}; difference {(bp.mean()-bo.mean())/se:.1f} standard errors")
        OUT[label.split(':')[0].split('.')[0].strip() if label != 'mix' else 'mix'] = dict(ratio_A=np.sqrt(obsA/np.median(simA)), ratio_B=np.sqrt(obsB/np.median(simB)), p_A=pA, p_B=pB,
            shift=bp.mean(), observed=bo.mean(), se=se, galaxies=ng, points=npt)
        return pA, pB, (bp.mean()-bo.mean())/se, ng, npt

    # 1-3: galaxies with a measured dispersion
    r1 = run([(n,THINGS[n][0]) for n in THINGS if n in G], "1. THINGS, single-Gaussian dispersion")
    r2 = run([(n,THINGS[n][1]) for n in THINGS if n in G], "2. THINGS, narrow component (the smaller measured width)")
    r3 = run([(n,LT[n]) for n in LT if n in G], "3. LITTLE THINGS, dispersion of the 3D fit")
    print("   not in the cut sample:", [n for n in list(LT)+list(STILP) if n not in G])
    r3b = run([(n,STILP[n]) for n in STILP if n in G], "3b. Stilp et al. 2013, width of the central peak")
    best = dict(STILP); best.update({n:THINGS[n][0] for n in THINGS}); best.update(LT)     # 3D fit, else single Gaussian, else central peak
    low = {}
    for d in (STILP, LT, {n:THINGS[n][1] for n in THINGS}):
        for n,v in d.items(): low[n] = min(low.get(n,99.0), v)
    r4 = run([(n,best[n]) for n in sorted(best) if n in G], "4. every galaxy with a measured dispersion (3D fit, else single Gaussian, else central peak)")
    r4b = run([(n,low[n]) for n in sorted(low) if n in G], "4b. the same galaxies, each at its smallest measured width")
    check("A refuted on the measured dispersions (no simulation at or below the observed)", r4[0] == 0)
    GASDOM = ["DDO154","DDO168","NGC2366","NGC3741","UGC04483"]     # gas gives a median 0.69 to 0.88 of the baryonic field (gas_share.py)
    r4c = run([(n,best[n]) for n in GASDOM], "4c. the five galaxies whose baryonic field is mostly gas")
    check("A refuted on the five gas-dominated galaxies (no simulation at or below the observed)", r4c[0] == 0)
    check("A refuted on the smallest measured width of each galaxy (no simulation at or below the observed)", r4b[0] == 0)
    print(f"   B on these galaxies alone: p = {r4[1]:.3f} (dispersions), {r4b[1]:.3f} (smallest widths); C: {r4[2]:.1f} and {r4b[2]:.1f} standard errors")

    # 5: the whole sample at dispersions that bracket the measured range
    print("\n== 5. the whole sample (Q <= 2, i >= 30) at one dispersion")
    pop = [n for n in G if G[n]["Q"]<=2 and G[n]["inc"]>=30]
    out5 = {}
    for sig,why in ((4.5,"the smallest narrow component of the 15 THINGS galaxies"),(6.5,"the mean narrow component"),(8.0,"the median of the LITTLE THINGS 3D fits"),(11.7,"the THINGS mean of Mogotsi et al. 2016")):
        out5[sig] = run([(n,sig) for n in pop], f"5. sigma = {sig} km/s ({why})")

    # 6: does the within-galaxy scatter track the measured dispersion at all?
    print("\n== 6. the phase spread implied by each galaxy against arctan(sigma/V)")
    def rank(a):                            # average ranks, ties shared
        a=np.asarray(a,float); o=np.argsort(a,kind="stable"); r=np.empty(len(a)); i=0
        while i < len(a):
            j=i
            while j+1 < len(a) and a[o[j+1]]==a[o[i]]: j+=1
            r[o[i:j+1]] = (i+j)/2; i=j+1
        return r
    def spearman(a,b): return np.corrcoef(rank(a),rank(b))[0,1]
    imp=[]; mea=[]
    for n in sorted(best):
        if n not in G: continue
        g=G[n]; w=(2*np.tan(alpha(g["x"]))/np.log(10)); r=g["r"]
        num=np.sum((r-r.mean())**2)-np.sum(g["e"]**2); d=np.degrees(np.sqrt(max(num,0)/np.sum(w**2))); dm=np.degrees(np.mean(np.arctan(best[n]/g["V"])))
        imp.append(d); mea.append(dm); print(f"   {n:9s} implied {d:5.2f} deg; arctan(sigma/V) {dm:5.1f} deg; ratio {d/dm:.2f}")
    imp=np.array(imp); mea=np.array(mea)
    print(f"   median ratio {np.median(imp/mea):.2f}; Spearman rho = {spearman(imp,mea):+.2f} over {len(imp)} galaxies (|rho| < 0.47 is p > 0.05 at n = 18)")

    # 7: the whole sample with dispersions drawn from the measured ones
    print("\n== 7. the whole sample, each galaxy at a dispersion drawn from the measured values")
    LTV = [7.7,7.9,9.0,8.0,7.9,6.3,4.8,9.1,8.1,8.5,8.8,6.2,5.6,12.6,9.1,7.7]      # Iorio 2017, 16 dwarfs (NGC 1569 left out: starburst, 21 km/s)
    THV = [v[0] for v in THINGS.values()]                                        # the 15 THINGS values above
    NSIM = 400; pA=[]; pB=[]; zC=[]
    for trial in range(60):
        sel = []
        for n in pop:
            vf = G[n]["vflat"] if G[n]["vflat"]>0 else G[n]["V"].max()
            sel.append((n, best[n] if n in best else float(rng.choice(LTV if vf<100 else THV))))
        a,b,cz,ng,npt = run(sel,"mix",quiet=True)
        pA.append(a); pB.append(b); zC.append(cz)
    check("A refuted on the measured distribution (no simulation at or below the observed)", np.max(pA)==0)
    print(f"   60 assignments x 400 simulations: A fraction at or below the observed {np.mean(pA):.5f}; B {np.mean(pB):.5f} (largest {np.max(pB):.4f}); C difference {np.mean(zC):.1f} standard errors (smallest {np.min(zC):.1f})")
    check("B refuted on the measured distribution of dispersions (p < 1e-3)", np.mean(pB) < 1e-3)
    check("C refuted on the measured distribution of dispersions (more than 3 standard errors)", np.mean(zC) > 3)
    print(f"\ndispersion_test.py, cap {CAP:g} degrees:", "PASS" if fails==0 else f"FAIL ({fails})")
    return OUT, fails


for _cap in (89.0, 80.0):
    print(f"\n######## the cap of the phase at {_cap:g} degrees")
    RESULTS[_cap], FAILS[_cap] = run_cap(_cap)
fails = sum(FAILS.values())
