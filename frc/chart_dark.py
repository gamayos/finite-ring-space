"""frc.chart_dark — the readings of 32-dark against the continuum and the SPARC tables (the chart theme; 32-dark's
migration, 18 October 2026).

The chart theme holds the floats (frc/themes.py, rank 31 since 19 October 2026, the super theme at 30). This file serves the continuum-comparison layer of the paper
32-dark, whose ledger file frc/ledgers/p32_dark.py decides every exact clause through frc/dark.py and compares these
readings with rational bounds (it converts each float exactly, with Fraction). Each function computes what one script
of the paper's validation package (src/32-dark) computes in floating point, with the same inputs: the floor a₀ = cH₀/2π
and its comparison with the fitted g_†, the Λ-face of the floor and Λ = 3π/S, the interpolation ν(x) = 1/(1 − e^{−√x})
against the simple rational form, the deep and Newtonian slopes, the rotation angle, the Tully–Fisher speed and slope, the
exponential disk's rotation curve (the Bessel kernel by quadrature) with and without an external field, the scatter law
and its bound, the SPARC residuals at the fixed floor (the tables under frc/data/sparc/, read by their published byte
layout), the within-galaxy scatter and the amplitude-sum boost from the rotation curves, the binned shape test of the
two forms, the stationary Fokker–Planck slope of the noisy link, E(z)^{1/4}, the factor of a wide pair,
and the first-passage reduction's coefficient and wrap term. The standard library only.

The measured constants are declared data (DATA), each with its source. The three SPARC tables (Lelli, McGaugh and
Schombert 2016, Table 1; Lelli et al. 2017, the data behind Figure 2; the rotation-curve decompositions Rotmod_LTG) are
the paper's confrontation data (row A7), copied from the package's data/ into frc/data/sparc/.
"""
import io
import math
import os
import random
import zipfile
from fractions import Fraction as Q

from frc import chart as CH

# ---- declared data ------------------------------------------------------------------------------------------------------
DATA = {
    "constants": dict(c=Q(CH.C_LIGHT), G=Q("6.67430e-11"), M_sun=Q("1.98847e30"), AU=Q("1.495978707e11"),
                      Mpc_m=CH.MPC_KM * 1000, l_P=CH.PLANCK_LENGTH),            # SI; CODATA 2018 G, IAU 2015 M_⊙ and 2012 AU
    "cosmology": dict(H0=CH.H0_ENTAILED, g_dagger=CH.A0_FIT[0], g_dagger_err=CH.A0_FIT[1],   # km s⁻¹ Mpc⁻¹; m s⁻² (McGaugh 2016)
                      S=Q(33 * 10 ** 121), Omega_m=Q("0.316"),                       # the de Sitter entropy (32:A1); 1 − tanh²(3π/8)
                      g_dagger2=Q("1.19e-10"), g_dagger2_err=(Q("0.04e-10"), Q("0.09e-10")),      # the second fit, stat. and syst.
                      g_dagger_stat=Q("0.02e-10"), H0_ladder=Q("73.04")),      # the first fit's statistical error; km s⁻¹ Mpc⁻¹
    "galactic": dict(sun=(Q("229.0"), Q("8.122")),                              # the rotation speed at the Sun, km s⁻¹, and R₀, kpc
                     pair=(Q("0.75"), Q("0.75")), pair_unequal=(Q(1), Q("0.5")),      # the masses of a wide pair, M_⊙
                     sun_accel_dr4=Q("2.69e-10"),                                # the acceleration of the solar system, m s⁻²
                     jupiter=Q("9.55e-4"),                                       # the mass of Jupiter, M_⊙
                     efe_disk=(Q("6e10"), Q(3), Q(40)),                          # M_⊙, R_d in kpc, the outer radius in kpc (eq. efe)
                     disk=(Q("5e10"), Q(3)), btfr_mass=Q("5e10"),                # the figure's disk and the Tully–Fisher mass, M_⊙
                     efe_fields=(Q(0), Q("0.03"), Q("0.1"), Q("0.5"))),          # the registered outside acceleration of the four curves, in a₀
    "pairs": dict(                                                               # Pasquini and others, arXiv:2610.28220v2, Table B.4:
        log_accel=tuple(Q(x) for x in (                                          # the weighted median log₁₀ A_N (m s⁻²) of the 27 pairs below −9
            "-9.50 -9.29 -9.18 -10.40 -9.93 -10.98 -9.05 -10.24 -9.27 -9.06 -9.93 -10.47 "        # HARPS 1, 3, 5, 6, 9, 12, 14, 19, 25, 26, 28, 31
            "-11.92 -12.31 -12.03 -11.27 -11.47 -12.00 -11.05 -10.54 -10.36 "                     # Chanamé 1 to 6, 8, 9, 10
            "-9.18 -9.92 -10.03 -9.70 -9.44 -10.63").split()),                                    # M stars 3, 7, 8, 10, 12, 17
        gamma=(Q("0.98"), Q("0.93"), Q("1.03"))),                                # their fitted factor in velocity and its 1σ interval
    "redshift": dict(refit=(Q("1.40e-10"), Q("0.03e-10")),                       # the amplitude A of a₀ = A·E(z) on the survey's four bins, m s⁻²
                     bins=((Q("0.50"), Q("1.99e-10")), (Q("1.28"), Q("2.71e-10"))),  # the survey's first and last bins: z and the fitted scale
                     slope=Q("1.59e-10"),                                        # the survey's linear rise a₁ of a₀(z) = a₀(0) + a₁z, m s⁻²
                     z1=(Q("2.38e-10"), Q("0.10e-10")),                          # the survey's a₀(z ≃ 1) and its statistical error, m s⁻²
                     btfr_zero=(Q(0), Q("0.06")),                                # the evolution of the Tully–Fisher zero point of 95 lensed galaxies, dex
                     btfr_local=dict(slope=(Q("3.14"), Q("0.08")), intercept=(Q("3.54"), Q("0.16")),   # the local relation at twice the effective radius
                                     scatter=Q("0.26"), galaxies=142)),          # (Lelli et al. 2019, Table 1): log M = s log v + I, v in km/s; observed scatter, dex
    "cluster": dict(gas_mass=Q("1.4e14"), gas_core_kpc=Q(150), gas_radius_kpc=Q(2000), central_mass=Q("1e12"),   # the paper's cluster
                    M200=Q("1e15"), c200=Q(5), r200_kpc=Q(2000),                 # (validation/cluster_coherent.py, part 2), M_⊙
                    N500=Q(56), N500_pivot=Q("2e14"), N500_slope=Q("0.84"), c_gal=Q("2.9"),      # Lin, Mohr & Stanford 2004:
                    schechter=((Q("-0.84"), Q("-24.02")), (Q("-1.1"), Q("-24.34"))),             # satellites to M_K = −21 inside r₅₀₀,
                    MK_sun=Q("3.39"), upsilon_K=Q("0.75")),                      # their profile and K-band functions; M/L in the K band
    "merger": dict(radius_kpc=Q(100),                                            # 1E 0657-558 (Clowe et al. 2006, Table 2): within 100 kpc
                   apertures={"main": ((Q("5.5"), Q("0.54"), Q("0.36")), (Q("6.6"), Q("0.23"), Q("0.05"))),      # (gas, stars in 10¹² M_⊙,
                              "sub": ((Q("2.7"), Q("0.58"), Q("0.20")), (Q("5.8"), Q("0.12"), Q("0.02")))},      #  mean convergence): galaxies, gas peak
                   z_lens=Q("0.296"), z_source=(Q("0.85"), Q("1.2")), Om=Q("0.3"), h=Q("0.7")),               # the lens and the range of sources
    "link": dict(D=(Q("0.3"), Q("0.6")), tilts=(Q("0.01"), Q("0.02"), Q("0.04"), Q("0.08"), Q("0.16"), Q("0.32"))),
    "sparc": dict(dir=os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "sparc"),
                  rar="RAR.mrt", sample="SPARC_Lelli2016c.mrt", rotmod="Rotmod_LTG.zip",
                  ml_disk=Q("0.5"), ml_bulge=Q("0.7"), max_rel_err=Q("0.10"), min_inc=Q(30), min_points=5),
}

LN10 = math.log(10)
BIN_EDGES = ("-2", "-1.5", "-1", "-0.5", "0", "0.5", "1", "1.5")           # the bins of log₁₀ x of the SPARC scatter test


def _f(x): return float(x)
def reading(x): return float(x)          # the chart reading of an exact value, for a ledger file (an exact tier calls no float)
def sqrt(x): return math.sqrt(x)          # the chart square root of a reading


# ---- the floor and the cosmological constant ------------------------------------------------------------------------------------------
def floor():
    """a₀ = cH₀/2π in m s⁻² at the entailed H₀ (32:C2, 32:X2; the chart theme's floor)."""
    return CH.floor(DATA["cosmology"]["H0"])


def floor_comparison():
    """(a₀, the percentage below the fitted g_†, the deficit in units of g_†'s systematic)."""
    a0 = floor(); g, e = _f(DATA["cosmology"]["g_dagger"]), _f(DATA["cosmology"]["g_dagger_err"])
    return a0, 100 * (g - a0) / g, (g - a0) / e


def lambda_face(S=None):
    """The floor read from the entropy alone: r_H = √(S/π) ℓ_P, H_Λ = c/r_H, (r_H, H_Λ, cH_Λ/2π) (32:X10)."""
    S = _f(DATA["cosmology"]["S"] if S is None else S)
    rH = math.sqrt(S / math.pi) * _f(DATA["constants"]["l_P"])
    HL = _f(DATA["constants"]["c"]) / rH
    return rH, HL, _f(DATA["constants"]["c"]) * HL / (2 * math.pi)


def lambda_measured():
    """The fitted Λ (Planck 2018, the chart theme's LAMBDA_FIT in m⁻²) in Planck units, Λ ℓ_P²."""
    return _f(CH.LAMBDA_FIT) * _f(CH.PLANCK_LENGTH) ** 2


def lambda_planck(S=None):
    """Λ = 3/r_H² = 3π/S in Planck units, and the product ΛS (32:C11, 32:X9)."""
    S = _f(DATA["cosmology"]["S"] if S is None else S)
    lam = 3 * math.pi / S
    return lam, lam * S


# ---- the interpolation ----------------------------------------------------------------------------------------------------------------
def nu(x):
    """ν(x) = 1/(1 − e^{−√x}), the registration factor g_obs/g_b."""
    x = _f(x)
    return 1 / (1 - math.exp(-math.sqrt(x)))


def nu_simple(x):
    """The simple rational interpolant with the same limits, (1 + √(1 + 4/x))/2."""
    x = _f(x)
    return 0.5 * (1 + math.sqrt(1 + 4 / x))


def _logspace(lo, hi, n):
    return [10 ** (lo + (hi - lo) * k / (n - 1)) for k in range(n)]


def discriminant(n=30001):
    """max(ν_simple − ν) over 0.1 ≤ x ≤ 100 on a log grid: (the maximum, its x, the maximum in dex) (32:C6, 32:X4)."""
    best = (0.0, 0.0, 0.0)
    for x in _logspace(-1, 2, n):
        d = nu_simple(x) - nu(x)
        if d > best[0]: best = (d, x, math.log10(nu_simple(x) / nu(x)))
    return best


def log_slope(f, x1, x2):
    return (math.log(f(x2)) - math.log(f(x1))) / (math.log(x2) - math.log(x1))


def slopes():
    """(the deep slope of x ν(x) over 10⁻³..10⁻², the Newtonian slope over 10²..10³)."""
    g = lambda x: x * nu(x)
    return log_slope(g, 1e-3, 1e-2), log_slope(g, 1e2, 1e3)


def tan_alpha(x):
    """tan α(x) with sin²α = e^{−√x}: √(e^{−√x}/(1 − e^{−√x}))."""
    e = math.exp(-math.sqrt(_f(x)))
    return math.sqrt(e / (1 - e))


def chart_angle(x=1.0):
    """α(x) = arcsin(e^{−√x/2}) in degrees; 37.3° at the floor."""
    return math.degrees(math.asin(math.exp(-math.sqrt(x) / 2)))


# ---- the Tully–Fisher relation and the exponential disk --------------------------------------------------------------------------------
def _si():
    c = DATA["constants"]
    return _f(c["G"]), _f(c["M_sun"]), _f(c["Mpc_m"]) / 1000, _f(c["AU"])


def btfr_speed(mass_sun=None):
    """v_flat = (GMa₀)^{1/4} in km s⁻¹ (32:C5, 32:X3)."""
    G, Msun, kpc, AU = _si()
    M = _f(DATA["galactic"]["btfr_mass"] if mass_sun is None else mass_sun) * Msun
    return (G * M * floor()) ** 0.25 / 1e3


def btfr_slope():
    """d ln v_flat / d ln M between 10⁸ and 10¹² M_⊙: 1/4."""
    return log_slope(lambda m: btfr_speed(m), 1e8, 1e12)


def _simpson(f, a, b, n=2000):
    """Composite Simpson's rule on [a, b] with n (even) intervals."""
    h = (b - a) / n
    s = f(a) + f(b)
    for k in range(1, n):
        s += (4 if k % 2 else 2) * f(a + k * h)
    return s * h / 3


def bessel_i(n, x):
    """I_n(x) = (1/π) ∫₀^π e^{x cos θ} cos(nθ) dθ."""
    return _simpson(lambda t: math.exp(x * math.cos(t)) * math.cos(n * t), 0.0, math.pi) / math.pi


def bessel_k(n, x):
    """K_n(x) = ∫₀^∞ e^{−x cosh t} cosh(nt) dt, the tail cut sixty e-folds below the integrand's peak e^{−x}."""
    tmax = math.acosh(1 + 60 / x)
    return _simpson(lambda t: math.exp(-x * math.cosh(t)) * math.cosh(n * t), 0.0, tmax, 4000)


def disk_curve(mass_sun, rd_kpc, radii_kpc, g_ext_over_a0=0.0):
    """The exponential disk's Newtonian speed v_b and the registered speed v_obs = √(r g_in ν((g_in + g_ext)/a₀)) in
    km s⁻¹ at the radii (kpc): v_b² = 2 (GM/R_d) y² (I₀K₀ − I₁K₁)(y), y = r/2R_d (Freeman 1970) (32:C5, 32:C9)."""
    G, Msun, kpc, AU = _si()
    a0 = floor(); M = mass_sun * Msun; Rd = rd_kpc * kpc; gext = g_ext_over_a0 * a0
    vb, vo = [], []
    for rk in radii_kpc:
        r = rk * kpc; y = r / (2 * Rd)
        vb2 = 2 * (G * M / Rd) * y * y * (bessel_i(0, y) * bessel_k(0, y) - bessel_i(1, y) * bessel_k(1, y))
        gin = vb2 / r
        gobs = gin * nu((gin + gext) / a0)
        vb.append(math.sqrt(vb2) / 1e3); vo.append(math.sqrt(gobs * r) / 1e3)
    return vb, vo


def _root(f, lo, hi):
    """The root of an increasing f on [lo, hi], by bisection."""
    for _ in range(200):
        mid = (lo + hi) / 2
        if f(mid) > 0: hi = mid
        else: lo = mid
    return (lo + hi) / 2


def baryonic_of_registered(a_over_a0):
    """The baryonic field g (in a₀) whose registered acceleration g ν(g) is the given one (in a₀)."""
    a = _f(a_over_a0)
    return 0.0 if a == 0 else _root(lambda g: g * nu(g) - a, 1e-12, 50.0)


def galactic_field(accel=None):
    """The baryonic Galactic field at the Sun in a₀: the root of g ν(g) = v²/(R₀ a₀) at the declared rotation speed and
    R₀, or of g ν(g) = accel/a₀ for a measured acceleration in m s⁻² (32:C9, 32:P3)."""
    G, Msun, kpc, AU = _si(); a0 = floor()
    if accel is None:
        v, R0 = (_f(x) for x in DATA["galactic"]["sun"]); accel = (v * 1e3) ** 2 / (R0 * kpc)
    return baryonic_of_registered(_f(accel) / a0)


def efe_speeds():
    """The outer rotation speed of the fixed disk (DATA galactic.efe_disk) in an outside field whose registered
    acceleration is 0, 0.03, 0.1, 0.5 a₀: [(the baryonic outside field in a₀, the speed for a field perpendicular to the
    disk, the speeds on the side where the two fields add and on the opposite side)] in km s⁻¹ (32:C9, 32:X6)."""
    G, Msun, kpc, AU = _si(); a0 = floor()
    M, Rd, rout = (_f(v) for v in DATA["galactic"]["efe_disk"])
    r = rout * kpc; gin = (disk_curve(M, Rd, [rout])[0][0] * 1e3) ** 2 / r / a0
    out = []
    for areg in DATA["galactic"]["efe_fields"]:
        gb = baryonic_of_registered(areg)
        sp = lambda y: math.sqrt(gin * nu(y) * a0 * r) / 1e3
        out.append((gb, sp(math.hypot(gin, gb)), sp(gin + gb), sp(abs(gin - gb))))
    return out


def pair_factor(s_kau, cos_theta, m1, m2, ge=None):
    """The factor 1/f₁₂ = (m₂ν₁ + m₁ν₂)/(m₁ + m₂) on the closing acceleration of a pair of masses m₁, m₂ (M_⊙) at the
    separation s (kAU) in the outside field ge (a₀): cos θ is taken between the outside field and the internal field at
    member 1, and the internal field at member 2 is opposite (32:C9)."""
    G, Msun, kpc, AU = _si(); a0 = floor()
    ge = galactic_field() if ge is None else _f(ge); m1, m2, c = _f(m1), _f(m2), _f(cos_theta)
    r = _f(s_kau) * 1e3 * AU
    g1 = G * m2 * Msun / r ** 2 / a0; g2 = G * m1 * Msun / r ** 2 / a0
    y1 = math.sqrt(ge * ge + g1 * g1 + 2 * ge * g1 * c); y2 = math.sqrt(ge * ge + g2 * g2 - 2 * ge * g2 * c)
    return (m2 * nu(y1) + m1 * nu(y2)) / (m1 + m2)


def pair_orientation(s_kau, m1, m2, ge=None, n=2001):
    """Over the orientations of a pair, uniform in cos θ: (the mean of the factor, its least and largest value, its value
    with the internal field at member 1 against the outside field, and along it) (32:C9, 32:P3)."""
    ge = galactic_field() if ge is None else _f(ge)
    v = [pair_factor(s_kau, -1 + 2 * k / (n - 1), m1, m2, ge) for k in range(n)]
    return (sum(v) - 0.5 * (v[0] + v[-1])) / (n - 1), min(v), max(v), v[0], v[-1]


def pairs_confrontation(ge=None, n=401):
    """The law of the pair on the 27 pairs below 10⁻⁹ m s⁻² of Pasquini and others, each at its weighted median
    Newtonian acceleration A_N = GM/r², for equal masses and averaged over orientation: (the mean of the factor in
    velocity, the root of the factor in acceleration; its least and largest value over the pairs; the distance of the
    mean from the fitted factor, in the upper half of its 1σ interval). The comparison of a sample mean with one fitted
    factor is an approximation (32:P3)."""
    G, Msun, kpc, AU = _si(); m1, m2 = (_f(x) for x in DATA["galactic"]["pair"])
    v = []
    for la in DATA["pairs"]["log_accel"]:
        s_kau = math.sqrt(G * (m1 + m2) * Msun / 10 ** _f(la)) / AU / 1e3           # the separation with this A_N at the declared masses
        v.append(math.sqrt(pair_orientation(s_kau, m1, m2, ge=ge, n=n)[0]))
    fit, lo, hi = (_f(x) for x in DATA["pairs"]["gamma"])
    mean = sum(v) / len(v)
    return mean, min(v), max(v), (mean - fit) / (hi - fit)


def pair_crossing(m=None):
    """The separation (kAU) at which the internal field of an equal pair equals the Galactic field."""
    G, Msun, kpc, AU = _si(); a0 = floor(); m = _f(DATA["galactic"]["pair"][0] if m is None else m)
    return math.sqrt(G * m * Msun / (galactic_field() * a0)) / AU / 1e3


def rotation_curve():
    """The figure's disk (5 × 10¹⁰ M_⊙, R_d = 3 kpc) over 0.1–30 kpc: (the peak baryonic speed, the mean registered
    speed over 20–30 kpc, the Tully–Fisher speed of its mass) in km s⁻¹ (32:C5)."""
    M, Rd = (_f(v) for v in DATA["galactic"]["disk"])
    radii = [0.1 + 29.9 * k / 299 for k in range(300)]
    vb, vo = disk_curve(M, Rd, radii)
    outer = [v for r, v in zip(radii, vo) if r >= 20]
    return max(vb), sum(outer) / len(outer), btfr_speed(M)


# ---- the scatter law -------------------------------------------------------------------------------------------------------------------
def scatter_law(x, r):
    """σ(x, σ_v/v) = (2 tan α(x)/ln 10)·arctan(σ_v/v) in dex (32:C8, 32:P2)."""
    return 2 * tan_alpha(x) / LN10 * math.atan(_f(r))


def scatter_at_angle(x, da_deg):
    """σ = (2 tan α(x)/ln 10) δα for a spread δα in degrees."""
    return 2 * tan_alpha(x) / LN10 * math.radians(_f(da_deg))


def delta_alpha_bound(sigma_dex=0.04, x=1.0):
    """The spread δα in degrees that gives σ = sigma_dex at x: δα = σ ln10/(2 tan α(x))."""
    return math.degrees(_f(sigma_dex) * LN10 / (2 * tan_alpha(x)))


def scatter_rise(xs=(1e-2, 1e-3, 1e-4)):
    """tan α(x)·x^{1/4} at deep x: → 1, the x^{−1/4} rise."""
    return [tan_alpha(x) * x ** 0.25 for x in xs]


# ---- the SPARC tables -----------------------------------------------------------------------------------------------------------------
def _path(key): return os.path.join(DATA["sparc"]["dir"], DATA["sparc"][key])


def load_rar():
    """The 2693 points of the radial acceleration relation (Lelli et al. 2017, the data behind Figure 2): the columns
    log g_bar, its error, log g_obs, its error, by the file's byte layout (bytes 1–6, 8–11, 13–18, 20–23)."""
    rows = []
    with open(_path("rar"), encoding="utf-8") as fh:
        dashes = 0                                        # the data follow the third line of dashes
        for line in fh:
            if line.startswith("-" * 20):
                dashes += 1; continue
            if dashes < 3 or len(line) < 23: continue
            rows.append((float(line[0:6]), float(line[7:11]), float(line[12:18]), float(line[19:23])))
    return rows


def load_sample():
    """Table 1 of Lelli, McGaugh and Schombert (2016): name → (inclination in degrees, V_flat in km s⁻¹, the quality
    flag). The table's rows carry the nineteen fields of its byte-by-byte description in that order (Galaxy, T, D, e_D,
    f_D, Inc, e_Inc, L, e_L, R_eff, SB_eff, R_disk, SB_disk, M_HI, R_HI, V_flat, e_V_flat, Q, Ref.) with wider spacing
    than the description states, so the fields are split on whitespace; the data follow the fourth line of dashes."""
    out = {}
    with open(_path("sample"), encoding="utf-8") as fh:
        dashes = 0
        for line in fh:
            if line.startswith("-" * 20):
                dashes += 1; continue
            p = line.split()
            if dashes < 4 or len(p) != 19: continue
            out[p[0]] = (float(p[5]), float(p[15]), int(p[17]))
    return out


def load_rotmods():
    """The rotation-curve decompositions (Rotmod_LTG): name → rows (R kpc, V_obs, e_V, V_gas, V_disk, V_bul)."""
    out = {}
    with zipfile.ZipFile(_path("rotmod")) as z:
        for fn in sorted(z.namelist()):
            if not fn.endswith("_rotmod.dat"): continue
            name = os.path.basename(fn)[:-len("_rotmod.dat")]
            rows = []
            for line in io.StringIO(z.read(fn).decode("utf-8")):
                if line.startswith("#") or not line.strip(): continue
                p = line.split()
                rows.append(tuple(float(v) for v in p[:6]))
            out[name] = rows
    return out


def _mean(xs): return sum(xs) / len(xs)


def _std(xs):
    m = _mean(xs)
    return math.sqrt(sum((x - m) ** 2 for x in xs) / len(xs))


def _median(xs):
    s = sorted(xs); n = len(s)
    return s[n // 2] if n % 2 else 0.5 * (s[n // 2 - 1] + s[n // 2])


def _percentile(xs, q):
    s = sorted(xs); k = (len(s) - 1) * q / 100; i = int(math.floor(k)); j = min(i + 1, len(s) - 1)
    return s[i] + (s[j] - s[i]) * (k - i)


def _ranks(xs):
    order = sorted(range(len(xs)), key=lambda i: xs[i]); r = [0] * len(xs)
    for k, i in enumerate(order): r[i] = k
    return r


def spearman(a, b):
    ra, rb = _ranks(a), _ranks(b); ma, mb = _mean(ra), _mean(rb)
    cov = sum((x - ma) * (y - mb) for x, y in zip(ra, rb))
    return cov / math.sqrt(sum((x - ma) ** 2 for x in ra) * sum((y - mb) ** 2 for y in rb))


def residual_slope(x):
    """d log(g_b ν)/d log g_b = 1 − (√x/2) e^{−√x}/(1 − e^{−√x}), the error propagation of log g_b."""
    s = math.sqrt(x); e = math.exp(-s)
    return 1 - 0.5 * s * e / (1 - e)


def sparc_residuals():
    """The SPARC points at the fixed floor: (n, the rms residual log g_obs − log(g_b ν(g_b/a₀)), the error-expected rms,
    the intrinsic scatter √(rms² − expected²), the mean residual, {(lo, hi): (count, intrinsic scatter) in the bin of
    log₁₀ x, the edges BIN_EDGES as strings}) (32:C8, 32:X5, 32:P2)."""
    a0 = floor(); rows = load_rar()
    res, err, lx = [], [], []
    for lgb, egb, lgo, ego in rows:
        gb = 10 ** lgb; x = gb / a0
        res.append(lgo - math.log10(gb * nu(x)))
        err.append(math.sqrt(ego ** 2 + (residual_slope(x) * egb) ** 2))
        lx.append(math.log10(x))
    rms = _std(res); exp_rms = math.sqrt(_mean([e * e for e in err]))
    intr = math.sqrt(max(rms ** 2 - exp_rms ** 2, 0.0))
    bins = {}
    for lo, hi in zip(BIN_EDGES[:-1], BIN_EDGES[1:]):
        idx = [i for i, v in enumerate(lx) if float(lo) <= v < float(hi)]
        if len(idx) < 2: continue
        rr = [res[i] for i in idx]; ee = [err[i] for i in idx]
        bins[(lo, hi)] = (len(idx), math.sqrt(max(_std(rr) ** 2 - _mean([e * e for e in ee]), 0.0)))
    return len(rows), rms, exp_rms, intr, _mean(res), bins


def sparc_within_galaxy():
    """The within-galaxy intrinsic scatter of the SPARC disks (Q ≤ 2, i > 30°, V_flat > 0, points with δV/V < 10 %, at
    least five of them) against 1/V_flat: (the number of disks, the median within-galaxy intrinsic scatter, Spearman's ρ
    of the intrinsic scatter with 1/V_flat) (read in 32:C8's check)."""
    a0 = floor(); G, Msun, kpc, AU = _si(); S = DATA["sparc"]
    sample = load_sample(); curves = load_rotmods()
    mld, mlb, maxrel, minc, minn = _f(S["ml_disk"]), _f(S["ml_bulge"]), _f(S["max_rel_err"]), _f(S["min_inc"]), S["min_points"]
    intr, inv_vf = [], []
    for name in sorted(curves):
        if name not in sample: continue
        inc, vflat, q = sample[name]
        if q == 3 or inc < minc or vflat <= 0: continue
        rg, eg = [], []
        for R, Vobs, eV, Vgas, Vdisk, Vbul in curves[name]:
            vb2 = Vgas * abs(Vgas) + mld * Vdisk ** 2 + mlb * Vbul ** 2
            if vb2 <= 0 or Vobs <= 0 or eV / Vobs >= maxrel: continue
            gbg = vb2 * 1e6 / (R * kpc); gog = Vobs ** 2 * 1e6 / (R * kpc)
            rg.append(math.log10(gog) - math.log10(gbg * nu(gbg / a0))); eg.append(2 * eV / Vobs / LN10)
        if len(rg) < minn: continue
        intr.append(math.sqrt(max(_std(rg) ** 2 - _mean([e * e for e in eg]), 0.0))); inv_vf.append(1 / vflat)
    return len(intr), _median(intr), spearman(intr, inv_vf)


def sparc_amplitude_boost():
    """If a galaxy's gas, disk and bulge added as amplitudes, the RAR would rise by ½ log₁₀ N_eff with
    N_eff = (Σ√g_i)²/Σg_i over its components at each radius: (the number of points, the median boost in dex, the 16th
    and 84th percentiles) (the within-galaxy constraint on the coherent addition, read in 32:C8's check)."""
    S = DATA["sparc"]; mld, mlb = _f(S["ml_disk"]), _f(S["ml_bulge"])
    boost = []
    for rows in load_rotmods().values():
        for R, Vobs, eV, Vgas, Vdisk, Vbul in rows:
            comps = [c for c in (max(Vgas * abs(Vgas), 0.0), mld * Vdisk ** 2, mlb * Vbul ** 2) if c > 0]
            if not comps: continue
            neff = sum(math.sqrt(c) for c in comps) ** 2 / sum(comps)
            boost.append(0.5 * math.log10(neff))
    return len(boost), _median(boost), _percentile(boost, 16), _percentile(boost, 84)


def binned_shape(grid=(0.8e-10, 1.6e-10, 801)):
    """The named test of 32:B8 on the binned relation: 0.2-dex bins of log g_b with at least ten points, each bin's
    mean of the pointwise residuals log g_obs − log(g_b ν(g_b/a₀)) with their scatter as the uncertainty; both forms with
    a₀ free on a grid. Returns (the bin count, the exponential form's best a₀ and χ², the simple form's best a₀ and χ²,
    floor/fit, the largest mean residual from the exponential form in the band 2 < x < 10 as a fraction of the bin
    scatter, the band's χ² of both forms, the fixed-floor χ² of both forms) (32:C6, 32:X4, 32:X11, 32:P6)."""
    a0 = floor(); rows = load_rar()
    edges = [-12.0 + 0.2 * k for k in range(18)]
    bins = []
    for lo, hi in zip(edges[:-1], edges[1:]):
        sel = [(lgb, lgo) for lgb, egb, lgo, ego in rows if lo <= lgb < hi]
        if len(sel) < 10: continue
        bins.append((0.5 * (lo + hi), sel))

    def chi2(form, a, band=False):
        tot = 0.0; worst = 0.0
        for cb, sel in bins:
            if band and not (2 < 10 ** cb / a < 10): continue
            res = [lgo - lgb - math.log10(form(10 ** lgb / a)) for lgb, lgo in sel]
            r = _mean(res) / _std(res)
            tot += r * r; worst = max(worst, abs(r))
        return tot, worst

    lo, hi, n = grid
    best = {}
    for name, form in (("exp", nu), ("simple", nu_simple)):
        vals = [(chi2(form, lo + (hi - lo) * k / (n - 1))[0], lo + (hi - lo) * k / (n - 1)) for k in range(n)]
        c, a = min(vals)
        best[name] = (a, c)
    a_e, c_e = best["exp"]; a_s, c_s = best["simple"]
    band_e = chi2(nu, a_e, True); band_s = chi2(nu_simple, a_s, True)
    return (len(bins), a_e, c_e, a_s, c_s, a0 / a_e, band_e[1], band_e[0], band_s[0], chi2(nu, a0)[0], chi2(nu_simple, a0)[0])


def binned_errors():
    """The same 17 bins as binned_shape, with the mean residual of a bin divided by its standard error, the scatter of
    the bin over √n: (the points in the bins, the points of the table; the sums of squares at the floor for the
    exponential and the rational form; each form's best scale on the grid of binned_shape with its sum; the largest mean
    difference of the two forms in a bin at the floor, dex; the median, the least and the largest scatter of a bin about
    the exponential form at the floor). The best scale is searched on every tenth point of the grid and then on the
    points around the best of those (32:C6, 32:X4)."""
    a0 = floor(); rows = load_rar()
    edges = [-12.0 + 0.2 * k for k in range(18)]
    bins = []
    for lo, hi in zip(edges[:-1], edges[1:]):
        sel = [(lgb, lgo) for lgb, egb, lgo, ego in rows if lo <= lgb < hi]
        if len(sel) >= 10: bins.append(sel)

    def total(form, a):
        tot = 0.0
        for sel in bins:
            res = [lgo - lgb - math.log10(form(10 ** lgb / a)) for lgb, lgo in sel]
            r = _mean(res) / (_std(res) / math.sqrt(len(res)))
            tot += r * r
        return tot

    def best(form, lo=0.8e-10, hi=1.6e-10, n=801):
        point = lambda k: lo + (hi - lo) * k / (n - 1)
        k0 = min(range(0, n, 10), key=lambda k: total(form, point(k)))
        k1 = min(range(max(0, k0 - 10), min(n, k0 + 11)), key=lambda k: total(form, point(k)))
        return point(k1), total(form, point(k1))

    sds, diffs = [], []
    for sel in bins:
        sds.append(_std([lgo - lgb - math.log10(nu(10 ** lgb / a0)) for lgb, lgo in sel]))
        diffs.append(_mean([math.log10(nu_simple(10 ** lgb / a0)) - math.log10(nu(10 ** lgb / a0)) for lgb, lgo in sel]))
    return (sum(len(sel) for sel in bins), len(rows), total(nu, a0), total(nu_simple, a0), best(nu), best(nu_simple),
            max(diffs), _median(sds), min(sds), max(sds))


def excluded_attributions():
    """The two attributions of the flux that the data exclude (Section 5.2 of 32-dark). If every flux were attributed on
    the member's phase: the radius (AU) inside which a planet of Jupiter's mass holds its star above the floor, the
    Newtonian speed at the Sun (km s⁻¹) and the Newtonian acceleration of the solar system (m s⁻²). If each flux were
    attributed at the fraction of its own gradient: the boost ν(g_N) of the closing acceleration of the declared pair at
    10 and 40 kAU. Returns (radius, speed, acceleration, boost at 10 kAU, boost at 40 kAU) (32:B11, 32:C9)."""
    G, Msun, kpc, AU = _si(); a0 = floor(); gal = DATA["galactic"]
    v, R0 = (_f(x) for x in gal["sun"]); y = galactic_field(); m1, m2 = (_f(x) for x in gal["pair"])
    radius = math.sqrt(G * _f(gal["jupiter"]) * Msun / a0) / AU
    boost = lambda s: nu(G * (m1 + m2) * Msun / (s * 1e3 * AU) ** 2 / a0)
    return radius, v / math.sqrt(nu(y)), y * a0, boost(10), boost(40)


def pair_lower_bound(s_kau, ge=None):
    """ν at the largest field at a member of the declared equal pair at the separation s (kAU): the outside field and
    the companion's field aligned. Under any attribution of the flux the factor of the pair is at least this
    (Proposition 3 (iii) of 32-dark; 32:P3)."""
    G, Msun, kpc, AU = _si(); a0 = floor(); m = _f(DATA["galactic"]["pair"][0])
    ge = galactic_field() if ge is None else _f(ge)
    return nu(ge + G * m * Msun / (s_kau * 1e3 * AU) ** 2 / a0)


def scale_response(x):
    """n/(1 − n) with n = residual_slope(x): the shift of the fitted scale, in dex, for a shift of one dex of the baryonic
    acceleration at fixed registered acceleration (32:P1)."""
    n = residual_slope(_f(x))
    return n / (1 - n)


def mass_shift(z, x=None):
    """The shift (dex) of the baryonic mass at fixed speed and fixed radius under the running floor at the redshift z:
    −log₁₀E(z) in the deep regime (x None); at the count ratio x of the disk at the floor cH₀/2π, log₁₀ξ with
    ξ F(x) = F(ξx/E), F(x) = 1 − e^{−√x}: the registered acceleration x a₀/F(x) of the disk at the floor a₀ equals that of
    the mass ξ at the floor E a₀. The left side less the right is convex in ξ, not positive at ξ = 1/E and positive at
    ξ = 1, so the root between them is the only one (32:P1)."""
    E = e_of_z(_f(z))
    if x is None: return -math.log10(E)
    x = _f(x); F = lambda t: -math.expm1(-math.sqrt(t))
    return math.log10(_root(lambda m: m * F(x) - F(m * x / E), 1 / E, 1.0))


def mass_shift_rate(z, x):
    """mass_shift(z, x) over log₁₀E(z): the full shift per dex of the change of the floor. It tends to the first-order
    value −(1 − ζ)/ζ, ζ = residual_slope(x), as z falls to 0 (32:P1)."""
    return mass_shift(z, x) / math.log10(e_of_z(_f(z)))


def speed_identity(x, dlnR=0.0, dlna=0.0, eps=1e-6):
    """At fixed speed, for disks that differ in mass and radius alone (g_b ∝ M/R² and v² = R g at a radius R that is a
    fixed multiple of the scale length): the change of
    ln M over eps for the changes eps·dlnR of ln R and eps·dlna of ln a₀, by solving v² = R a₀ y ν(y) for y = g_b/a₀, and
    its first-order value ((2ζ − 1) dlnR − (1 − ζ) dlna)/ζ with ζ = residual_slope(x), the log-slope of the relation.
    Units R = a₀ = 1 (32:P1)."""
    x = _f(x); v2 = x * nu(x)
    R, a = math.exp(eps * dlnR), math.exp(eps * dlna)
    y = _root(lambda t: R * a * t * nu(t) - v2, x / 4, 4 * x)
    n = residual_slope(x)
    return math.log(y * a * R * R / x) / eps, ((2 * n - 1) * dlnR - (1 - n) * dlna) / n


def refit_excess():
    """The amplitude A of the refit a₀ = A·E(z) of the survey's four bins against the floor: (A over the floor less one,
    the same in dex, the difference in the refit's standard errors) (32:P1)."""
    A, err = (_f(x) for x in DATA["redshift"]["refit"]); a0 = floor()
    return A / a0 - 1, math.log10(A / a0), (A - a0) / err


def z1_tension():
    """The survey's a₀(z ≃ 1) against the law's cH(1)/2π, in its statistical standard errors (32-dark Section sub:running, P1)."""
    v, err = (_f(x) for x in DATA["redshift"]["z1"])
    return (v - ez_quarter()[1]) / err


def offset_needed(k, x, law=True):
    """The offset (dex) of the baryonic acceleration that takes the fitted scale of the survey's bin k (0 the first, 1
    the last) to the running floor (law) or to the constant local fit: log₁₀ξ with ξ F(x_f) = F(ξλx_f),
    F(x) = 1 − e^{−√x}, λ the fitted scale over the target and x_f (the argument x) the modelled baryonic acceleration
    over the fitted scale; the count ratio at the target is ξλx_f. At one registered acceleration g the fit reads
    g = g_b/F(x_f) and the target g = ξ g_b/F(ξλx_f). The left side less the right is convex in ξ, negative at ξ = 1 and
    positive at ξ = 1/F(x_f) for λ > 1, so the root between them is the only one (32:P1)."""
    z, fitted = (_f(v) for v in DATA["redshift"]["bins"][k])
    target = floor() * e_of_z(z) if law else _f(DATA["cosmology"]["g_dagger"])
    lam, x = fitted / target, _f(x); F = lambda t: -math.expm1(-math.sqrt(t))
    if not lam > 1: raise ValueError("the fitted scale does not exceed the target")
    return math.log10(_root(lambda m: m * F(x) - F(m * lam * x), 1.0, 1 / F(x)))


def offset_crossing(k, level, law=False):
    """The x_f below which offset_needed(k, x_f, law) exceeds the level (dex), between 0.02 and 1 (32:P1)."""
    return _root(lambda x: _f(level) - offset_needed(k, x, law), 0.02, 1.0)


def local_zero_point():
    """The local Tully–Fisher relation at twice the effective radius, at the fixed slope of the lensed sample's fit:
    (the uncertainty of its normalisation at the speeds of its galaxies, the observed scatter over the root of the
    number of galaxies, dex, for samples of one mean speed; the uncertainty of its slope carried over two decades of
    speed, which equals the published uncertainty of the intercept at 1 km/s and is not an uncertainty of the comparison
    at fixed slope) (32:P1)."""
    d = DATA["redshift"]["btfr_local"]
    return _f(d["scatter"]) / math.sqrt(d["galaxies"]), 2 * _f(d["slope"][1])


def zero_point_tension(x=None, local=False):
    """The distance of the measured evolution of the Tully–Fisher zero point from mass_shift(1, x): in the standard
    errors of the lensed sample, or (local) with the normalisation of the local relation at fixed slope added in
    quadrature, local_zero_point()[0] (32:P1)."""
    value, err = (_f(v) for v in DATA["redshift"]["btfr_zero"])
    if local: err = math.hypot(err, local_zero_point()[0])
    return (value - mass_shift(1, x)) / err


def monotone_grid(n=2001):
    """x ν(x) strictly increasing on a log grid 10⁻⁴..10⁴: True when every step rises (32:X11, 32:P6)."""
    xs = _logspace(-4, 4, n)
    return all(x1 * nu(x1) < x2 * nu(x2) for x1, x2 in zip(xs[:-1], xs[1:]))


# ---- the noisy link's stationary solution ------------------------------------------------------------------------------------------
def mean_sin(T, D, n=4000):
    """⟨sin φ⟩ in the stationary density of dφ = (T − sin φ)dt + √(2D) dW on the circle: P(φ) ∝ e^{−U(φ)/D} ∫_φ^{φ+2π}
    e^{U(ψ)/D} dψ with U = −Tφ − cos φ; the inner integral from the cumulative trapezoid over one period and the
    periodicity e^{U(ψ+2π)/D} = e^{−2πT/D} e^{U(ψ)/D} (32:C4)."""
    h = 2 * math.pi / n
    phi = [k * h for k in range(n + 1)]
    g = [math.exp((-T * p - math.cos(p)) / D) for p in phi]            # e^{U/D} on [0, 2π]
    cum = [0.0]
    for k in range(n): cum.append(cum[-1] + 0.5 * (g[k] + g[k + 1]) * h)
    total = cum[-1]; decay = math.exp(-2 * math.pi * T / D)
    P = [math.exp(-(-T * p - math.cos(p)) / D) * ((total - cum[k]) + decay * cum[k]) for k, p in enumerate(phi[:-1])]
    norm = sum(P) * h
    return sum(math.sin(p) * q for p, q in zip(phi[:-1], P)) * h / norm


def fokker_planck_slope(D):
    """At the noise level D: (the small-tilt log-slope d ln T/d ln⟨sin φ⟩ over the three smallest tilts, the boosts
    T/⟨sin φ⟩ at every tilt) — the mean response Newtonian, the boost constant to rising (32:C4)."""
    D = _f(D); tilts = [_f(t) for t in DATA["link"]["tilts"]]
    flux = [mean_sin(t, D) for t in tilts]
    xs = [math.log(f) for f in flux[:3]]; ys = [math.log(t) for t in tilts[:3]]
    mx, my = _mean(xs), _mean(ys)
    slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    return slope, [t / f for t, f in zip(tilts, flux)]


# ---- the predictions ---------------------------------------------------------------------------------------------------------------------
def e_of_z(z):
    """E(z) = √(Ω_m(1 + z)³ + 1 − Ω_m) at the declared Ω_m."""
    om = _f(DATA["cosmology"]["Omega_m"])
    return math.sqrt(om * (1 + z) ** 3 + 1 - om)


def tully_fisher_shift(z):
    """v_flat(z)/v_flat(0) = E(z)^{1/4} under the running floor a₀(z) = cH(z)/2π (32:P1)."""
    return e_of_z(_f(z)) ** 0.25


def ez_quarter():
    """(the percentages E(z)^{1/4} − 1 at z = 0.5, 1, 2; cH(1)/2π in m s⁻²; the rise a₀(1) − a₀(0))."""
    a0 = floor()
    return [100 * (tully_fisher_shift(z) - 1) for z in (0.5, 1.0, 2.0)], a0 * e_of_z(1.0), a0 * (e_of_z(1.0) - 1)


def omega_lambda_octant():
    """The dark-energy fraction of the octant lemma, tanh²(3π/8) (14-entropy's row C7, carried as 32:A14)."""
    return math.tanh(3 * math.pi / 8) ** 2


def nu_core(xs=(0.1, 0.25)):
    """ν at the cluster-core accelerations g_b/a₀ = 0.1, 0.25, and the boosts √6 and √(8/3) (32:C12)."""
    return [nu(x) for x in xs], math.sqrt(6), math.sqrt(8 / 3)


def _inc_gamma(a, x_lo, x_hi=60.0, n=4000):
    """∫ x^{a−1} e^{−x} dx from x_lo to x_hi, by Simpson's rule in ln x."""
    l0, l1 = math.log(x_lo), math.log(x_hi); h = (l1 - l0) / n
    return sum((1 if i in (0, n) else 4 if i % 2 else 2) * math.exp(a * (l0 + i * h) - math.exp(l0 + i * h)) for i in range(n + 1)) * h / 3


def cluster_core(radii_kpc=(100, 250, 1000, 1500)):
    """The coherent amplitude sum on the paper's representative cluster with the galaxy population of X-ray clusters
    (Lin, Mohr & Stanford 2004). The cluster: a β-model gas, a central galaxy and an NFW total (DATA["cluster"]).
    The components: the gas, the central galaxy and the satellites inside r, each by its enclosed mass. Returns a dict:
      residual[r]     M_obs/(ν(g_b/a₀) M_bar), the residual of the registered acceleration; its square is the N_eff needed
      neff[name][r]   N_eff = (Σ√M_i)²/ΣM_i for six selections of components: "bright", "all", "steep" (the gas coherent;
                      satellites to M_K = −21, to L*/10⁴, and with α = −1.1), "nogas" (bright satellites, the gas added as a
                      count), "major" (satellites above L*, the gas coherent), "major_nogas"
      satellites      the number of satellites brighter than M_K = −21 inside r₅₀₀; r500_kpc, M500 in M_⊙."""
    d = DATA["cluster"]; G, Msun, Mpc, a0 = _si()[0], _si()[1], float(DATA["constants"]["Mpc_m"]), floor()
    kpc = Mpc / 1000; rc, rmax, r200 = (float(d[k]) * kpc for k in ("gas_core_kpc", "gas_radius_kpc", "r200_kpc"))
    mgas, mbcg, m200, c200, cg = (float(d[k]) for k in ("gas_mass", "central_mass", "M200", "c200", "c_gal"))
    beta = lambda r: r / rc - math.atan(r / rc)
    nfw = lambda r, c: math.log(1 + c * r / r200) - (c * r / r200) / (1 + c * r / r200)
    m_gas = lambda r: mgas * beta(r) / beta(rmax); m_tot = lambda r: m200 * nfw(r, c200) / nfw(r200, c200)
    lo, hi = 0.05 * r200, r200
    for _ in range(100):
        mid = 0.5 * (lo + hi); lo, hi = (mid, hi) if m_tot(mid) / mid ** 3 > 2.5 * m200 / r200 ** 3 else (lo, mid)
    r500 = 0.5 * (lo + hi); m500 = m_tot(r500); n500 = float(d["N500"]) * (m500 / float(d["N500_pivot"])) ** float(d["N500_slope"])

    def population(alpha, mstar, x_cut):
        lstar = 10 ** (-0.4 * (mstar - float(d["MK_sun"]))); a = n500 / _inc_gamma(alpha + 1, 10 ** (-0.4 * (-21.0 - mstar)))
        ups = float(d["upsilon_K"])
        return a * math.sqrt(ups * lstar) * _inc_gamma(alpha + 1.5, x_cut), a * ups * lstar * _inc_gamma(alpha + 2, x_cut)

    (a1, m1), (a2, m2) = ((float(v) for v in pair) for pair in d["schechter"]); x21 = 10 ** (-0.4 * (-21.0 - m1))
    pops = {"bright": (population(a1, m1, x21), True), "all": (population(a1, m1, 1e-4), True), "steep": (population(a2, m2, 1e-4), True),
            "nogas": (population(a1, m1, x21), False), "major": (population(a1, m1, 1.0), True), "major_nogas": (population(a1, m1, 1.0), False)}
    out = {"residual": {}, "neff": {k: {} for k in pops}, "satellites": n500, "r500_kpc": r500 / kpc, "M500": m500}
    for rk in radii_kpc:
        r = rk * kpc; mb = m_gas(r) + mbcg; x = G * mb * Msun / r ** 2 / a0
        out["residual"][rk] = m_tot(r) / mb / nu(x); f = nfw(r, cg) / nfw(r500, cg)
        for name, ((s_half, s_one), gas) in pops.items():
            roots, total = math.sqrt(mbcg) + f * s_half, mbcg + f * s_one
            out["neff"][name][rk] = ((roots + math.sqrt(m_gas(r))) ** 2 if gas else roots ** 2 + m_gas(r)) / (total + m_gas(r))
    return out


def baryons_needed(mass_sun, r_kpc):
    """The baryonic mass M (M_⊙) inside the radius r with M ν(GM/r²a₀) equal to the given dynamical mass: the relation
    read as ordinary matter (Section 6.2 of the paper; 32:C12)."""
    G, Msun, kpc, AU = _si(); m = _f(mass_sun); s = G * Msun / (_f(r_kpc) * kpc) ** 2 / floor()
    return _root(lambda M: M * nu(s * M) - m, 1e-6 * m, m)


def cluster_unseen(radii_kpc=(100, 1000, 1500, 2000), hold_kpc=1000, step_kpc=25):
    """The paper's representative cluster read as ordinary matter under the relation. Returns a dict, masses in M_⊙:
      visible[r], needed[r], unseen[r]   the gas and the central galaxy inside r, baryons_needed of the NFW total, their difference
      gas[r]       the gas inside r
      held[r]      for r beyond hold_kpc: the dynamical mass that the relation gives for the visible mass and the unseen
                   mass of hold_kpc, with no unseen mass added beyond it, over the NFW total
      peak_kpc     the radius, on a grid of step_kpc to 2 Mpc, where the cumulative unseen mass is largest (32:C12)."""
    d = DATA["cluster"]; G, Msun, kpc, AU = _si(); a0 = floor()
    rc, rmax, r200 = (float(d[k]) for k in ("gas_core_kpc", "gas_radius_kpc", "r200_kpc"))
    mgas, mbcg, m200, c200 = (float(d[k]) for k in ("gas_mass", "central_mass", "M200", "c200"))
    beta = lambda r: r / rc - math.atan(r / rc)
    nfw = lambda r: math.log(1 + c200 * r / r200) - (c200 * r / r200) / (1 + c200 * r / r200)
    vis = lambda r: mgas * beta(r) / beta(rmax) + mbcg; tot = lambda r: m200 * nfw(r) / nfw(r200)
    unseen = lambda r: baryons_needed(tot(r), r) - vis(r)
    out = {"visible": {r: vis(r) for r in radii_kpc}, "needed": {r: baryons_needed(tot(r), r) for r in radii_kpc},
           "unseen": {r: unseen(r) for r in radii_kpc}, "gas": {r: vis(r) - mbcg for r in radii_kpc}, "held": {}}
    for r in radii_kpc:
        if r > hold_kpc:
            B = vis(r) + unseen(hold_kpc)
            out["held"][r] = B * nu(G * B * Msun / (r * kpc) ** 2 / a0) / tot(r)
    out["peak_kpc"] = max(range(step_kpc, int(rmax) + 1, step_kpc), key=unseen)
    return out


def merger_unseen():
    """The unseen mass (10¹² M_⊙) inside 100 kpc of the two galaxy apertures of 1E 0657-558 under the relation read as
    ordinary matter: baryons_needed of the measured lensing mass less the gas and the stars, for the two source
    redshifts at the cosmology of the measurement. Returns (the least, the largest) (Section 6.2 of the paper; 32:C12)."""
    d = DATA["merger"]; G, Msun, kpc, AU = _si(); Om, h, zl = _f(d["Om"]), _f(d["h"]), _f(d["z_lens"]); R = _f(d["radius_kpc"])
    Dc = lambda z: _simpson(lambda t: 1 / math.sqrt(Om * (1 + t) ** 3 + 1 - Om), 0, z) * _f(DATA["constants"]["c"]) / (h * 1e5) * 1e3   # kpc
    out = []
    for zs in d["z_source"]:
        zs = _f(zs); Dl = Dc(zl) / (1 + zl); Ds = Dc(zs) / (1 + zs); Dls = (Dc(zs) - Dc(zl)) / (1 + zs)
        Sc = _f(DATA["constants"]["c"]) ** 2 / (4 * math.pi * G) * Ds / (Dl * Dls) / kpc / Msun * kpc ** 2        # M_⊙ per kpc²
        for name, (gal, gas) in d["apertures"].items():
            lensing = _f(gal[2]) * Sc * math.pi * R ** 2                                                              # M_⊙
            out.append(baryons_needed(lensing, R) / 1e12 - _f(gal[0]) - _f(gal[1]))
    return min(out), max(out)


# ---- the first-passage reduction ---------------------------------------------------------------------------------------------------
def passage_reduction(s, linear=False):
    """The coefficient of the reduction of the exponent to √(2s): (arccosh(1/w)/√(2s) − 1)/s, which is 1/6 at the weight
    w = e^{−s} and 5/12 at the weight w = 1 − s of the crossover (linear=True) (32:C7)."""
    s = _f(s); inv_w = 1 / (1 - s) if linear else math.exp(s)
    return (math.acosh(inv_w) / math.sqrt(2 * s) - 1) / s


def wrap_term(N=200, a=8, s=0.02):
    """The killed walk on Z_N against the line at per-step survival e^{−s}, f = e^{−arccosh e^s}: (the two-image
    difference (f^a + f^{N−a})/(1 + f^N) − f^a = f^{N−a}(1 − f^{2a})/(1 + f^N), the wrap term f^{N−a}) (32:C7)."""
    d = math.acosh(math.exp(s)); f = math.exp(-d)
    wrap = f ** (N - a)
    return wrap * (1 - f ** (2 * a)) / (1 + f ** N), wrap


def passage_decrement(s):
    """arccosh(1/(1 − s))/√(2s), the decrement of the walk at the weight w = 1 − s over its chart value: between 1 and
    1 + s for 0 < s ≤ 1/2 (32:C7)."""
    s = _f(s)
    return math.acosh(1 / (1 - s)) / math.sqrt(2 * s)


def passage_law(a, x):
    """The finite law of the first passage on the line at 2sa² = x, the weight w = 1 − s: (e^{−√x} − η^a, its bound
    s·√x·e^{−√x}, the bound s/e of that bound) (32:C7)."""
    x = _f(x); s = x / (2 * a * a); t = math.sqrt(x)
    eta = math.exp(-math.acosh(1 / (1 - s)))
    return math.exp(-t) - eta ** a, t * s * math.exp(-t), s / math.e


def passage_law_grid(barriers=(1, 2, 5, 20, 100, 1000), xs=(0.05, 0.5, 1, 2, 5, 9, 20)):
    """The law on a grid of barriers and count ratios with s = x/(2a²) ≤ 1/2: (the least gap, the largest gap over its
    bound, the largest bound over s/e, the largest gap over s/e) (32:C7)."""
    gaps = [(a, passage_law(a, x)) for a in barriers for x in xs if x <= a * a]
    return (min(g[0] for _, g in gaps), max(g[0] / g[1] for _, g in gaps), max(g[1] / g[2] for _, g in gaps),
            max(g[0] / g[2] for _, g in gaps))


def cycle_route(L, a, s):
    """The term of the long route on the cycle of L steps at the weight 1 − s: (q − η^a) over η^{L−a}, between 0 and 1
    (32:C7)."""
    eta = math.exp(-math.acosh(1 / (1 - _f(s))))
    q = (eta ** a + eta ** (L - a)) / (1 + eta ** L)
    return (q - eta ** a) / eta ** (L - a)


def walk_scales(s):
    """The mean-square displacement of the killed walk at its kill, (1 − s)/s steps, in squared decay lengths
    1/arccosh(1/(1 − s))² of the walk: between 2(1 − s) and 2(1 − s)(1 + s)² (32:B8)."""
    s = _f(s)
    return (1 - s) / s * math.acosh(1 / (1 - s)) ** 2


def barrier_rounding(s, a, d):
    """The move of the line weight when the barrier of a steps is displaced by d steps, |e^{−√(2s)(a+d)} − e^{−√(2s)a}|,
    over √(2s)·|d|: at most 1 (32:C7)."""
    r = math.sqrt(2 * _f(s))
    return abs(math.exp(-r * (a + d)) - math.exp(-r * a)) / (r * abs(d))


def floor_sigmas(scale=1.0):
    """The distances of scale·a₀ from the two fitted transitions, in units of their errors, statistical and systematic in
    quadrature (32:C2)."""
    a = scale * floor(); cos = DATA["cosmology"]
    e1 = math.hypot(_f(cos["g_dagger_stat"]), _f(cos["g_dagger_err"])); e2 = math.hypot(*[_f(e) for e in cos["g_dagger2_err"]])
    return (_f(cos["g_dagger"]) - a) / e1, (_f(cos["g_dagger2"]) - a) / e2


def floor_neighbour():
    """The transition of a barrier counted in root-mean-square displacements of the walk, cH₀/4π, and its distances from
    the two fitted transitions in units of their errors (32:B8)."""
    return (floor() / 2,) + floor_sigmas(0.5)


def merger_apertures():
    """The registered lensing mass of the four apertures of the merging cluster 1E 0657-558 (32:P5, 32:C10): the Newtonian
    part of all baryons and the enhancement (ν − 1) of the coherent part, with ν at the field of the coherent part alone,
    each aperture by its own enclosed mass. Returns {name: (model at the galaxies, model at the gas peak with the gas at
    weight zero, model at the galaxies with every baryon coherent, the first two with ν at the total field)} in 10¹² M_⊙,
    and the range of the measured lensing mass of the galaxy apertures over the model, for the two source redshifts at
    the cosmology of the measurement (Ω_m = 0.3, h = 0.7)."""
    d = DATA["merger"]; G, Msun, kpc, AU = _si(); a0 = floor(); R = _f(d["radius_kpc"]) * kpc
    xof = lambda M: G * M * 1e12 * Msun / R ** 2 / a0
    def lens(MX, Ms, wgas):
        Mc = Ms + wgas * MX
        return MX + Ms + (nu(xof(Mc)) - 1) * Mc
    out = {}
    for name, (gal, gas) in d["apertures"].items():
        tot = lambda MX, Ms: MX + Ms + (nu(xof(MX + Ms)) - 1) * Ms                 # ν at the total field, as in eq. (efe)
        out[name] = (lens(_f(gal[0]), _f(gal[1]), 0.0), lens(_f(gas[0]), _f(gas[1]), 0.0), lens(_f(gal[0]), _f(gal[1]), 1.0),
                     tot(_f(gal[0]), _f(gal[1])), tot(_f(gas[0]), _f(gas[1])))
    Om, h, zl = _f(d["Om"]), _f(d["h"]), _f(d["z_lens"])
    Dc = lambda z: _simpson(lambda t: 1 / math.sqrt(Om * (1 + t) ** 3 + 1 - Om), 0, z) * _f(DATA["constants"]["c"]) / (h * 1e5) * 1e3   # kpc
    ratios = []
    for zs in d["z_source"]:
        zs = _f(zs); Dl = Dc(zl) / (1 + zl); Ds = Dc(zs) / (1 + zs); Dls = (Dc(zs) - Dc(zl)) / (1 + zs)
        Sc = _f(DATA["constants"]["c"]) ** 2 / (4 * math.pi * G) * Ds / (Dl * Dls) / kpc / Msun * kpc ** 2        # M_⊙ per kpc²
        for name, (gal, gas) in d["apertures"].items():
            ratios.append(_f(gal[2]) * Sc * math.pi * _f(d["radius_kpc"]) ** 2 / 1e12 / out[name][0])
    return out, (min(ratios), max(ratios))


def sparc_one_spread(blocks=153, resamples=400):
    """The binned intrinsic scatter of the SPARC points at the fixed floor against the first-order form at one spread
    (32:P2, 32:X5). Returns (bins, spread in degrees, χ² with the points taken as independent, the correlation of
    neighbouring residuals of the table, χ² with the variances resampled in contiguous blocks of the table, the deepest
    bin's intrinsic variance in its block standard errors). A bin is (lo, hi, n, the variance of the residuals, the mean
    squared error, the mean squared coefficient, the sampling error v√(2/n) of the variance for independent points).
    The fit takes the five bins below x = 3. The points of the table stand in the order of the galaxies."""
    a0 = floor(); res, err, lx = [], [], []
    for lgb, egb, lgo, ego in load_rar():
        gb = 10 ** lgb; x = gb / a0
        res.append(lgo - math.log10(gb * nu(x))); err.append(math.sqrt(ego ** 2 + (residual_slope(x) * egb) ** 2)); lx.append(math.log10(x))
    coef2 = lambda x: (2 / math.log(10)) ** 2 / math.expm1(math.sqrt(x))
    bins = []
    for lo, hi in zip(BIN_EDGES[:-1], BIN_EDGES[1:]):
        idx = [i for i, v in enumerate(lx) if float(lo) <= v < float(hi)]; n = len(idx)
        rr = [res[i] for i in idx]; m = sum(rr) / n; var = sum((r - m) ** 2 for r in rr) / n
        bins.append((lo, hi, n, var, _mean([err[i] ** 2 for i in idx]), _mean([coef2(10 ** lx[i]) for i in idx]), var * math.sqrt(2 / n)))
    low = bins[:5]
    d2 = sum((v - e) * c / s ** 2 for _, _, _, v, e, c, s in low) / sum(c * c / s ** 2 for _, _, _, v, e, c, s in low)
    chi = sum(((v - e - c * d2) / s) ** 2 for _, _, _, v, e, c, s in low)
    n = len(res); m = sum(res) / n
    lag1 = sum((res[i] - m) * (res[i + 1] - m) for i in range(n - 1)) / sum((r - m) ** 2 for r in res)
    def intr(ix):                                                              # the intrinsic variance of the five bins on a resample
        out = []
        for lo, hi in zip(BIN_EDGES[:5], BIN_EDGES[1:6]):
            idx = [i for i in ix if float(lo) <= lx[i] < float(hi)]
            if len(idx) < 2: return None
            rr = [res[i] for i in idx]; mm = sum(rr) / len(rr)
            out.append(sum((r - mm) ** 2 for r in rr) / len(rr) - _mean([err[i] ** 2 for i in idx]))
        return out
    rng = random.Random(blocks); size = n / blocks; B = [list(range(int(b * size), int((b + 1) * size))) for b in range(blocks)]
    samp = [s for s in (intr([i for b in (rng.randrange(blocks) for _ in range(blocks)) for i in B[b]]) for _ in range(resamples)) if s]
    se = [_std([s[j] for s in samp]) for j in range(5)]
    b2 = sum((v - e) * c / s ** 2 for (_, _, _, v, e, c, _), s in zip(low, se)) / sum(c * c / s ** 2 for (_, _, _, v, e, c, _), s in zip(low, se))
    chi_b = sum(((v - e - c * b2) / s) ** 2 for (_, _, _, v, e, c, _), s in zip(low, se))
    return bins, math.degrees(math.sqrt(d2)), chi, lag1, chi_b, (low[0][3] - low[0][4]) / se[0]
