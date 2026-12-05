"""frc.chart_flavour — the readings of 28-flavour against the continuum (the chart theme; 28-flavour's migration,
17 October 2026).

The chart theme holds the floats (frc/themes.py, rank 31 since 19 October 2026, the super theme at 30). This file serves the continuum-comparison layer of the paper
28-flavour, whose ledger file frc/ledgers/p28_flavour.py decides every exact clause through frc/flavour.py and compares
these readings with rational bounds (it converts each float exactly, with Fraction). Each function computes what one
script of the paper's validation package (src/28-flavour) computes in floating point, with the same inputs: the
charged-lepton Koide value and the circulant data (a, r, δ) of each sector, the up-quark Koide value in three schemes,
the Georgi–Jarlskog dressing and double ratio, the cube invariants and the lock relations, the Gatto relation and its
phase, the effective Froggatt–Nielsen powers, the leading-order spectrum, the reactor-angle estimate, the TM2 relation
and its band, the lopsided split's two angles, the neutrino floor, the signed circulant on both orderings, the Majorana
band, the scale readings and the fine-structure anchor. The standard library only: the eigenvectors of a symmetric
3×3 matrix are computed by Jacobi rotations. One block reproduces no package script: the charged-lepton contribution to
θ₁₃ on the lopsided texture (28:C13, 4 December 2026), solved by Newton's method with a Hermitian Jacobi routine.

The measured constants are declared data (DATA), each table with its source: the masses as the validation suite states
them (PDG; the leptons to the PDG precision, the light quarks MS-bar at 2 GeV, m_c(m_c), m_b(m_b), the pole top), the
pole and MS-bar(M_Z) up sets of quark_amp.py and revision_checks.py, the NuFIT 6.0 splittings and angles (normal
ordering without Super-Kamiokande atmospheric data; the inverted |Δm²₃₂|), V_us, and the constants of scale_a.py and
alpha_probe.py.
"""
import math
from fractions import Fraction as Q

from frc import chart_fields as CF

# ---- declared data ------------------------------------------------------------------------------------------------------
DATA = {
    "leptons": dict(m_e=Q("0.51099895"), m_mu=Q("105.6583755"), m_tau=Q("1776.86")),                    # MeV, PDG
    "down": dict(m_d=Q("4.67"), m_s=Q("93.4"), m_b=Q("4180")),                                     # MeV, MS-bar 2 GeV, m_b(m_b)
    "ratios": dict(ms_md=Q("20.0"), ms_md_err=Q("1.0")),                                             # m_s/m_d as the paper states it (§ Georgi–Jarlskog)
    "up": dict(m_u=Q("2.16"), m_c=Q("1270"), m_t=Q("172570")),                                       # MeV, the working scheme
    "up_pole": dict(m_u=Q("2.2"), m_c=Q("1670"), m_t=Q("172800")),                                   # MeV, pole charm and top
    "up_mz": dict(m_u=Q("1.27"), m_c=Q("619"), m_t=Q("168300")),                                     # MeV, MS-bar at M_Z
    "ckm": dict(V_us=Q("0.2243"), V_us_err=Q("0.0008"), lam_tier_b=Q("0.225"), sigma=Q("1.3")),                              # the Cabibbo parameter; tier_b's λ and σ
    "pmns": dict(s12sq=Q("0.307"), s13sq=Q("0.02215"), s13=Q("0.1488"), s13_err=Q("0.0019"), th13_deg=Q("8.57"),
                 th23_nosk=Q("48.5"), th23_sk=Q("43.3"), th23_lo=Q("41.0"), th23_hi=Q("50.6"),
                 dcp_sk_deg=Q("212")),                                                                 # NuFIT 6.0, normal ordering
    "nu": dict(dm21=Q("7.49e-5"), dm31=Q("2.513e-3"), dm32_io=Q("2.484e-3")),                         # eV², NuFIT 6.0
    "scales": dict(v=Q("246.22"), M_P=Q("1.22e19"), m_t=Q("172.57"), m_tau=Q("1.77686")),              # GeV
    "alpha": dict(alpha0_inv=Q("137.035999084"), m_P=Q("1.220890e19"), m_p=Q("0.9382720813"),
                  m_e=Q("0.51099895e-3"), b_em_sum=Q(32, 3)),                                        # GeV; b_em = (4/3)·Σ Q² N_c = (4/3)·8 over three generations
}

TWO_PI_THIRD = 2 * math.pi / 3
SQRT2, SQRT3, FOUR_PI = math.sqrt(2), math.sqrt(3), 4 * math.pi        # the continuum constants the ledger file compares with


def _f(x): return float(x)


def _masses(table):
    return [_f(v) for v in DATA[table].values()]


# ---- the Koide value and the circulant data of a sector ----------------------------------------------------------------
def koide(masses):
    a = [math.sqrt(m) for m in masses]
    return sum(masses) / sum(a) ** 2


def circulant_data(masses):
    """(Q, a, r, δ) of a sector: a = Σ√m/3, r = √(6Q − 2), δ from √m_heaviest = a(1 + r cos δ) (the heaviest at k = 0,
    the lightest at k = 1, the middle at k = 2)."""
    s = [math.sqrt(m) for m in masses]
    a = sum(s) / 3
    Qv = koide(masses)
    r = math.sqrt(6 * Qv - 2)
    delta = math.acos((s[2] / a - 1) / r)
    return Qv, a, r, delta


def spectrum_check(masses):
    """The reconstruction √m_k = a(1 + r cos(δ + 2πk/3)) for k = (1, 2, 0) against the three √m (the largest deviation)."""
    Qv, a, r, d = circulant_data(masses)
    pred = [a * (1 + r * math.cos(d + TWO_PI_THIRD * k)) for k in (1, 2, 0)]
    return max(abs(p - math.sqrt(m)) for p, m in zip(pred, masses))


def koide_measured():
    """(Q_ℓ, Q_ℓ − 2/3, dQ/dm_τ per MeV, ρ, the democratic angle in degrees, r, δ_ℓ, a² in MeV)."""
    m = _masses("leptons")
    Qv, a, r, d = circulant_data(m)
    h = 1e-3
    dQ = (koide([m[0], m[1], m[2] + h]) - koide([m[0], m[1], m[2] - h])) / (2 * h)
    s = [math.sqrt(x) for x in m]
    rho = math.sqrt(max(3 * sum(x * x for x in s) - sum(s) ** 2, 0) / 2) / sum(s)
    angle = math.degrees(math.acos(sum(s) / math.sqrt(3 * sum(x * x for x in s))))
    return Qv, Qv - 2 / 3, dQ, rho, angle, r, d, a * a


def lepton_spectrum_residual():
    """The largest deviation of the circulant reconstruction from the three measured √m of the charged leptons."""
    return spectrum_check(_masses("leptons"))


def electron_prediction():
    """m_e from m_μ, m_τ with r = √2 exactly: a and δ solved from the two heavier masses, the electron the k = 1 root."""
    me, mmu, mtau = _masses("leptons")
    target = math.sqrt(mmu / mtau)
    lo, hi = 0.0, math.pi / 3
    f = lambda d: (1 + math.sqrt(2) * math.cos(d + 2 * TWO_PI_THIRD)) / (1 + math.sqrt(2) * math.cos(d)) - target
    for _ in range(200):                              # bisection: f increases with δ on (0, π/3)
        mid = (lo + hi) / 2
        if f(mid) < 0: lo = mid
        else: hi = mid
    d = (lo + hi) / 2
    a = math.sqrt(mtau) / (1 + math.sqrt(2) * math.cos(d))
    return (a * (1 + math.sqrt(2) * math.cos(d + TWO_PI_THIRD))) ** 2, d


def up_schemes():
    """Q_u in the working scheme, with pole masses and MS-bar at M_Z; r_u in the working and pole schemes."""
    out = {}
    for key in ("up", "up_pole", "up_mz"):
        Qv, a, r, d = circulant_data(_masses(key))
        out[key] = (Qv, r, d)
    return out


def down_sector():
    """(Q_d, r_d, δ_d) and the Georgi–Jarlskog-dressed lepton spectrum's Q (3m_e, m_μ/3, m_τ)."""
    Qd, a, rd, dd = circulant_data(_masses("down"))
    me, mmu, mtau = _masses("leptons")
    return Qd, rd, dd, koide([3 * me, mmu / 3, mtau])


def phase_lock():
    """(δ_ℓ, δ_d, δ_u, δ_u with the pole charm mass): the lock 1 : 1/2 : 1/3 in the working scheme, 0.388 pole."""
    dl = circulant_data(_masses("leptons"))[3]
    dd = circulant_data(_masses("down"))[3]
    du = circulant_data(_masses("up"))[3]
    dup = circulant_data(_masses("up_pole"))[3]
    return dl, dd, du, dup


def cube_invariants():
    """c = cos 3δ of each sector from its masses through the circulant determinant: ∏√m = a³ + 2|b|³ c − 3a|b|², with
    a = Σ√m/3 and |b| = ra/2; returns (c_ℓ, c_d, c_u)."""
    out = []
    for key in ("leptons", "down", "up"):
        m = _masses(key); s = [math.sqrt(x) for x in m]
        Qv, a, r, d = circulant_data(m)
        b = r * a / 2
        out.append((s[0] * s[1] * s[2] - a ** 3 + 3 * a * b * b) / (2 * b ** 3))
    return tuple(out)


# ---- the texture, Gatto and Georgi–Jarlskog ------------------------------------------------------------------------------
def gatto():
    """(√(m_d/m_s), √(m_u/m_c), the relation at φ = π/2, the band ends at φ = 0 and φ = π, the φ in degrees solving
    |√(m_d/m_s) − e^{iφ}√(m_u/m_c)| = V_us)."""
    md, ms, mb = _masses("down"); mu, mc, mt = _masses("up"); Vus = _f(DATA["ckm"]["V_us"])
    x, y = math.sqrt(md / ms), math.sqrt(mu / mc)
    at90 = math.sqrt(x * x + y * y)
    # |x − y e^{iφ}|² = x² + y² − 2xy cos φ = V_us²
    c = (x * x + y * y - Vus * Vus) / (2 * x * y)
    phi = math.degrees(math.acos(max(-1.0, min(1.0, c))))
    return x, y, at90, (abs(x - y), x + y), phi


def effective_powers():
    """log(m_i/m_3)/log λ for the down, lepton and up sectors at λ = V_us."""
    lam = _f(DATA["ckm"]["V_us"])
    out = {}
    for key in ("down", "leptons", "up"):
        m = _masses(key)
        out[key] = (math.log(m[0] / m[2]) / math.log(lam), math.log(m[1] / m[2]) / math.log(lam))
    return out


def gj_double_ratio():
    me, mmu, mtau = _masses("leptons"); md, ms, mb = _masses("down")
    return (mmu / me) / (ms / md), ms / md, mtau / mb


def lo_ratio():
    """(7 − 4√3, the observed m_μ/m_τ)."""
    me, mmu, mtau = _masses("leptons")
    return 7 - 4 * math.sqrt(3), mmu / mtau


# ---- the mixing ----------------------------------------------------------------------------------------------------------
def theta13():
    """(sin θ_C/√2, the measured sin θ₁₃, the excess, θ₁₂ + θ_C in degrees): the relation of the package record
    flv.theta13, which no solution of reactor_readings() has."""
    d = DATA["pmns"]; Vus = _f(DATA["ckm"]["V_us"])
    est = Vus / math.sqrt(2); s13 = _f(d["s13"])
    th12 = math.degrees(math.asin(math.sqrt(_f(d["s12sq"])))); thC = math.degrees(math.asin(Vus))
    return est, s13, est / s13 - 1, th12 + thC


def tm2_cos(th13_deg, th23_deg):
    """cos δ_CP = cot 2θ₂₃ (1 − 2s₁₃²)/(s₁₃ √(2 − 3s₁₃²)), the TM2 relation (eq. tm2 of the paper)."""
    s = math.sin(math.radians(th13_deg)); t = math.radians(th23_deg)
    return (math.cos(2 * t) / math.sin(2 * t)) * (1 - 2 * s * s) / (s * math.sqrt(2 - 3 * s * s))


def tm2_readings():
    """|δ_CP| in degrees at θ₂₃ = 45°, the NuFIT 6.0 best fits without and with atmospheric data, 49°; the band over the
    3σ range; the drive-sign band (204°, 310°); the exact-TM2 solar value."""
    d = DATA["pmns"]; t13 = _f(d["th13_deg"])
    deg = lambda c: math.degrees(math.acos(max(-1.0, min(1.0, c))))
    at = {lab: deg(tm2_cos(t13, th)) for lab, th in (("45", 45.0), ("48.5", _f(d["th23_nosk"])), ("49", 49.0), ("43.3", _f(d["th23_sk"])))}
    lo, hi = _f(d["th23_lo"]), _f(d["th23_hi"])
    band = [deg(tm2_cos(t13, lo + (hi - lo) * k / 400)) for k in range(401)]
    solar = 1 / (3 * (1 - _f(d["s13sq"])))
    signs = (tm2_cos(t13, _f(d["th23_sk"])) > 0, math.cos(math.radians(_f(d["dcp_sk_deg"]))) < 0)
    return at, (min(band), max(band)), (360 - max(band), 360 - min(band)), solar, signs


def _jacobi_eig(H, sweeps=60):
    """Eigenvalues (ascending) and eigenvectors (columns) of a real symmetric 3×3 matrix by Jacobi rotations."""
    A = [row[:] for row in H]; V = [[1.0 if i == j else 0.0 for j in range(3)] for i in range(3)]
    for _ in range(sweeps):
        off = sum(A[i][j] ** 2 for i in range(3) for j in range(3) if i != j)
        if off < 1e-30: break
        for p in range(3):
            for q in range(p + 1, 3):
                if abs(A[p][q]) < 1e-300: continue
                theta = (A[q][q] - A[p][p]) / (2 * A[p][q])
                t = (1 if theta >= 0 else -1) / (abs(theta) + math.sqrt(theta * theta + 1))
                c = 1 / math.sqrt(t * t + 1); s = t * c
                for k in range(3):
                    akp, akq = A[k][p], A[k][q]
                    A[k][p], A[k][q] = c * akp - s * akq, s * akp + c * akq
                for k in range(3):
                    apk, aqk = A[p][k], A[q][k]
                    A[p][k], A[q][k] = c * apk - s * aqk, s * apk + c * aqk
                for k in range(3):
                    vkp, vkq = V[k][p], V[k][q]
                    V[k][p], V[k][q] = c * vkp - s * vkq, s * vkp + c * vkq
    order = sorted(range(3), key=lambda i: A[i][i])
    return [A[i][i] for i in order], [[V[k][i] for i in order] for k in range(3)]


def _mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
def _tr(A): return [[A[j][i] for j in range(3)] for i in range(3)]


def lopsided():
    """tier_b's lopsided mechanism at λ = 0.225, σ = 1.3: M_d with σ in the (3,2) slot, M_u diagonal; the CKM θ₂₃ from
    the left rotations of M_u and M_d; from the left rotation U_e of M_e = M_dᵀ, the angle of the lepton mixing matrix for a
    neutrino matrix that mixes only the first two generations, tan θ₂₃ = |U_μ3|/|U_τ3| = |(U_e)₃₂|/|(U_e)₃₃|, and the
    charged-lepton 2–3 rotation |(U_e)₂₃|/|(U_e)₃₃|, which is the hidden right angle of M_d.
    Returns (θ_CKM23, θ_PMNS23, the rotation, θ_right) in degrees."""
    lam = _f(DATA["ckm"]["lam_tier_b"]); sig = _f(DATA["ckm"]["sigma"])
    Md = [[lam ** 4, lam ** 3, 0.0], [lam ** 3, lam ** 2, 0.0], [0.0, sig, 1.0]]
    Mu = [[lam ** 8, 0.0, 0.0], [0.0, lam ** 4, 0.0], [0.0, 0.0, 1.0]]
    left = lambda M: _jacobi_eig(_mm(M, _tr(M)))[1]
    right = lambda M: _jacobi_eig(_mm(_tr(M), M))[1]
    th23 = lambda U: math.degrees(math.atan2(abs(U[1][2]), abs(U[2][2])))
    Ue = left(_tr(Md)); mix = math.degrees(math.atan2(abs(Ue[2][1]), abs(Ue[2][2])))
    return th23(_mm(_tr(left(Mu)), left(Md))), mix, th23(Ue), th23(right(Md))


# ---- the charged-lepton contribution to θ₁₃ on the lopsided texture (28:C13) ---------------------------------------------
# The texture, every entry of its 1–2 block free:  M_d = (x y' 0; y z 0; 0 σ 1),  M_e = M_dᵀ with the factor k on its (2,2)
# entry (the colour count, k = ±3);  x carries the one relative phase.  The up-quark matrix is diagonal, so the Cabibbo
# angle is the down-quark angle.  Left rotations diagonalise M M†: columns are mass states, rows are flavours.  For a
# neutrino matrix that mixes only the first two generations the third column of the lepton mixing matrix U = U_e† U_ν is
# the conjugate of the third row of U_e:  |U_e3| = |(U_e)₃₁|  and  tan θ₂₃ = |U_μ3|/|U_τ3| = |(U_e)₃₂|/|(U_e)₃₃|.
NC = 3                                                                  # the colour count on the (2,2) entry of M_e (28:B4)


def _jacobi_eig_h(H, sweeps=60):
    """Eigenvalues (ascending) and eigenvectors (columns) of a Hermitian 3×3 matrix by complex Jacobi rotations."""
    A = [[complex(v) for v in row] for row in H]; V = [[1.0 + 0j if i == j else 0j for j in range(3)] for i in range(3)]
    for _ in range(sweeps):
        if sum(abs(A[i][j]) ** 2 for i in range(3) for j in range(3) if i != j) < 1e-40: break
        for p in range(3):
            for q in range(p + 1, 3):
                r = abs(A[p][q])
                if r == 0.0: continue
                w = A[p][q] / r                                        # the phase of the entry
                d = A[q][q].real - A[p][p].real                         # t = tan of the rotation angle, with no quotient by r
                t = (1 if d >= 0 else -1) * 2 * r / (abs(d) + math.sqrt(d * d + 4 * r * r))
                c = 1 / math.sqrt(t * t + 1); s = t * c
                for k in range(3):                                     # columns: A J, with J_pp = c, J_qp = −s w̄, J_pq = s w, J_qq = c
                    akp, akq = A[k][p], A[k][q]
                    A[k][p], A[k][q] = c * akp - s * w.conjugate() * akq, s * w * akp + c * akq
                for k in range(3):                                     # rows: J† A
                    apk, aqk = A[p][k], A[q][k]
                    A[p][k], A[q][k] = c * apk - s * w * aqk, s * w.conjugate() * apk + c * aqk
                for k in range(3):
                    vkp, vkq = V[k][p], V[k][q]
                    V[k][p], V[k][q] = c * vkp - s * w.conjugate() * vkq, s * w * vkp + c * vkq
    order = sorted(range(3), key=lambda i: A[i][i].real)
    return [A[i][i].real for i in order], [[V[k][i] for i in order] for k in range(3)]


def lopsided_texture(sig, y, y2, z, x, k):
    """M_d = (x y2 0; y z 0; 0 σ 1) and M_e = M_dᵀ with the factor k on the (2,2) entry; x may be complex."""
    return [[x, y2, 0.0], [y, z, 0.0], [0.0, sig, 1.0]], [[x, y, 0.0], [y2, k * z, sig], [0.0, 0.0, 1.0]]


def lopsided_read(sig, y, y2, z, x, k):
    """The readings of the texture: tan θ₂₃ = |(U_e)₃₂|/|(U_e)₃₃|, tan θ_C = |(U_d)₁₂|/|(U_d)₁₁|, m_d/m_s, m_e/m_μ, m_μ/m_τ,
    m_μ/m_s (both matrices have the (3,3) entry 1), |U_e3| = |(U_e)₃₁| and tan θ₁₂ of the charged leptons."""
    Md, Me = lopsided_texture(sig, y, y2, z, x, k)
    herm = lambda M: [[sum(M[i][l] * complex(M[j][l]).conjugate() for l in range(3)) for j in range(3)] for i in range(3)]
    wd, Ud = _jacobi_eig_h(herm(Md)); we, Ue = _jacobi_eig_h(herm(Me))
    md = [math.sqrt(abs(v)) for v in wd]; me = [math.sqrt(abs(v)) for v in we]
    return dict(t23=abs(Ue[2][1]) / abs(Ue[2][2]), tC=abs(Ud[0][1]) / abs(Ud[0][0]), rd=md[0] / md[1], re=me[0] / me[1],
                rmu=me[1] / me[2], R=me[1] / md[1], ue3=abs(Ue[2][0]),
                t12e=math.sqrt(max(0.0, 1 - abs(Ue[0][0]) ** 2)) / abs(Ue[0][0]))


def role_order(q):
    """The order of the role depths on a solution q = (σ, ln y, ln y2, ln z, ln |x|, k): |x| < min(y, y'), max(y, y') < z
    and |k| z < 1."""
    y, y2, z, x = (math.exp(v) for v in q[1:5])
    return x < min(y, y2) and max(y, y2) < z and abs(q[5]) * z < 1


def _solve_linear(J, r):
    """Gaussian elimination with partial pivoting: the solution d of J d = r (None when J is singular)."""
    n = len(r); M = [J[i][:] + [r[i]] for i in range(n)]
    for c in range(n):
        piv = max(range(c, n), key=lambda i: abs(M[i][c]))
        if abs(M[piv][c]) < 1e-14: return None
        M[c], M[piv] = M[piv], M[c]
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            for j in range(c, n + 1): M[i][j] -= f * M[c][j]
    d = [0.0] * n
    for i in range(n - 1, -1, -1): d[i] = (M[i][n] - sum(M[i][j] * d[j] for j in range(i + 1, n))) / M[i][i]
    return d


def _targets(th23_deg, ms_md, tC=None):
    """The five numbers a solution reproduces: tan θ₂₃, tan θ_C, m_d/m_s, m_e/m_μ, m_μ/m_τ (DATA; tC and a scale of m_μ
    may be overridden for the sensitivities)."""
    me, mmu, mtau = _masses("leptons")
    return [math.tan(math.radians(th23_deg)), math.tan(math.asin(_f(DATA["ckm"]["V_us"]))) if tC is None else tC, 1 / ms_md, me / mmu, mmu / mtau]


def lopsided_solve(tgt, phase_deg, start, zero=False, tol=1e-9):
    """Newton's method on the five equations of the texture at one phase of x, for the unknowns q = (σ, ln y, ln y2, ln z,
    ln |x|) at the fixed factor k = q[5], from the start q. With zero=True the (1,1) entry is the texture zero x = 0 and
    the factor k is the fifth unknown. Returns (q, readings) or None when the iteration does not converge. No exponent
    above 30 is formed."""
    ph = complex(math.cos(math.radians(phase_deg)), math.sin(math.radians(phase_deg)))
    free = (0, 1, 2, 3, 5) if zero else (0, 1, 2, 3, 4)
    def res(q):
        if max(abs(q[j]) for j in (1, 2, 3, 4)) > 30 or abs(q[0]) > 1e6 or abs(q[5]) > 1e6: return None, None
        try:
            o = lopsided_read(abs(q[0]), math.exp(q[1]), math.exp(q[2]), math.exp(q[3]), 0.0 if zero else math.exp(q[4]) * ph, q[5])
            return [math.log(v / t) for v, t in zip((o["t23"], o["tC"], o["rd"], o["re"], o["rmu"]), tgt)], o
        except (ValueError, ZeroDivisionError, OverflowError):
            return None, None
    q = list(start); r, o = res(q)
    if r is None: return None
    for _ in range(40):
        nr = max(abs(v) for v in r)
        if nr < tol: return q, o
        J = [[0.0] * 5 for _ in range(5)]
        for c, j in enumerate(free):
            h = 1e-6 * max(1.0, abs(q[j])); q2 = q[:]; q2[j] += h; r2, _ = res(q2)
            if r2 is None: return None
            for i in range(5): J[i][c] = (r2[i] - r[i]) / h
        d = _solve_linear(J, r)
        if d is None: return None
        step = 1.0
        while step > 1e-4:                                              # damped step: the residual must fall
            q2 = q[:]
            for c, j in enumerate(free): q2[j] = q[j] - step * d[c]
            r2, o2 = res(q2)
            if r2 is not None and max(abs(v) for v in r2) < nr: break
            step /= 2
        else: return None
        q, r, o = q2, r2, o2
    return None


def lopsided_starts(k, tgt):
    """The two real solutions at leading order for the factor k, as starts of lopsided_solve: (phase, q). With u = x z/(y y')
    and ρ = k² (m_e/m_μ)/(m_d/m_s), the two determinants give |1 − k u| = ρ |1 − u|: for k > 0, u = (1 − ρ)/(k − ρ) and
    (1 + ρ)/(k + ρ) at phase 0; for k < 0, u = −(1 − ρ)/(|k| + ρ) and −(1 + ρ)/(|k| − ρ), that is phase 180. A value of
    u ≥ 1 or a ρ ≥ |k| gives no start."""
    t23, tC, rd, re, rmu = tgt; K = abs(k); rho = k * k * re / rd; c2 = 1 / (1 + t23 * t23); out = []
    if not 0 < rho < K: return out
    us = ((1 - rho) / (K - rho), (1 + rho) / (K + rho)) if k > 0 else (-(1 - rho) / (K + rho), -(1 + rho) / (K - rho))
    for u in us:
        if u == 0 or u >= 1: continue
        z = rmu / (c2 * K); y2 = z * tC; y = rd * math.sqrt(c2) * z * z / (y2 * (1 - u)); x = abs(u) * y * y2 / z
        out.append((0 if u > 0 else 180, [t23, math.log(y), math.log(y2), math.log(z), math.log(x), float(k)]))
    return out


def reactor_bound(k, th23_deg, ms_md, step_deg=30, tC=None):
    """The charged-lepton contribution to θ₁₃ at one factor k and one (θ₂₃, m_s/m_d): the solutions reached from the two
    real leading-order solutions by continuation in the phase of x in steps of step_deg (0: the real solutions alone),
    those in the order of the role depths. Returns (the largest |U_e3|, its phase in degrees, its tan θ₁₂ of the charged
    leptons, its m_μ/m_s, the list of (phase, |U_e3|) of every such solution); the largest value is 0.0 when there is none."""
    tgt = _targets(th23_deg, ms_md, tC); sols = []
    for phase0, start in lopsided_starts(k, tgt):
        first = lopsided_solve(tgt, phase0, start)
        if first is None: continue
        if role_order(first[0]): sols.append((phase0, first[1]))
        for sgn in (1, -1):                                              # continuation both ways until the branch folds
            q, ph = first[0], phase0
            for _ in range(180 // step_deg if step_deg else 0):
                ph += sgn * step_deg; nxt = lopsided_solve(tgt, ph, q)
                if nxt is None: break
                q = nxt[0]
                if role_order(q): sols.append((ph % 360, nxt[1]))
    if not sols: return 0.0, None, 0.0, 0.0, []
    top = max(sols, key=lambda v: v[1]["ue3"])
    return top[1]["ue3"], top[0], top[1]["t12e"], top[1]["R"], [(v[0], v[1]["ue3"]) for v in sols]


def reactor_zero(th23_deg, ms_md):
    """The texture at the texture zero x = 0 (the hypothesis of the Gatto relation, 28:C6), the factor k solved from the
    masses: (|U_e3|, tan θ₁₂ of the charged leptons, k, g, v) of the solution with a positive k; the solution with the
    negative k has the same readings to the fourth decimal. With c the cosine of the right-handed 2–3 rotation of M_d
    (tan = σ), g = tan²θ_C · y/(y' c · m_d/m_s), which is 1 when the Gatto relation holds with the factor y' c/y, and
    v = √(c · m_d/m_s), the leading term of the relation for equal entries y = y'."""
    tgt = _targets(th23_deg, ms_md); t23, tC, rd, re, rmu = tgt; c2 = 1 / (1 + t23 * t23); k = math.sqrt(rd / re)
    z = rmu / (c2 * k); y2 = z * tC; y = rd * math.sqrt(c2) * z * z / y2
    sol = lopsided_solve(tgt, 0, [t23, math.log(y), math.log(y2), math.log(z), 0.0, k], zero=True)
    if sol is None: return None
    c = 1 / math.sqrt(1 + sol[0][0] ** 2)
    return (sol[1]["ue3"], sol[1]["t12e"], sol[0][5], tC * tC * math.exp(sol[0][1] - sol[0][2]) / (c * rd), math.sqrt(c * rd))


def down_angle(phase_deg):
    """tan of the down-quark 1–2 angle when the up-quark matrix has the 1–2 rotation sin θ_u = √(m_u/m_c) of the Gatto
    relation at the relative phase φ: the θ_d with |sin θ_d cos θ_u − cos θ_d sin θ_u e^{iφ}| = V_us, by bisection."""
    mu, mc, _ = _masses("up"); su = math.sqrt(mu / mc); cu = math.sqrt(1 - su * su); V = _f(DATA["ckm"]["V_us"])
    cph = math.cos(math.radians(phase_deg))
    f = lambda t: math.sqrt((math.sin(t) * cu) ** 2 + (math.cos(t) * su) ** 2 - 2 * math.sin(t) * math.cos(t) * su * cu * cph) - V
    lo, hi = math.asin(su), math.pi / 4                                # f(lo) < 0 < f(hi)
    for _ in range(60):
        mid = (lo + hi) / 2
        if f(mid) < 0: lo = mid
        else: hi = mid
    return math.tan((lo + hi) / 2)


def reactor_enumeration(k, phase_deg, th23_deg, ms_md, n, seed):
    """Every solution found from n random starts over nine decades of each entry, at one factor k and one phase: the
    list of (|U_e3|, role-order flag, q), one entry per distinct solution."""
    import random
    rng = random.Random(seed); tgt = _targets(th23_deg, ms_md); out = []
    for _ in range(n):
        start = [rng.uniform(0.3, 3.0)] + [rng.uniform(-20.0, 0.7) for _ in range(4)] + [float(k)]
        sol = lopsided_solve(tgt, phase_deg, start)
        if sol is None: continue
        if not any(abs(sol[1]["ue3"] - v[0]) < 1e-5 and abs(sol[0][3] - v[2][3]) < 1e-3 for v in out):
            out.append((sol[1]["ue3"], role_order(sol[0]), sol[0]))
    return out


def reactor_readings():
    """The readings of the check D1 of 28:C13, all floats, at the measured data (DATA): θ₂₃ on its 3σ range, m_s/m_d on its
    band, the factor k = ±NC.
      top, phase, sign, t12_top, R_top   the largest |U_e3| over the six corners, both signs of k and the 30° grid of phases
      t12_max                            the largest tan θ₁₂ of the charged leptons over the six corners
      R_range                            (least, largest) m_μ/m_s of the texture over the real solutions of the six corners
      corners                            {(θ₂₃, m_s/m_d): largest |U_e3| over both signs, real solutions}
      corner_is_top, top_real            the largest of them is at (θ₂₃ high, m_s/m_d low); its value
      n_solutions, n_phases              of the continuation at the top corner
      vus_lo, th23_paper                 the top corner with V_us one standard deviation low, and with θ₂₃ = 50.7° (lopsided()'s value)
      up_75, up_85, up_95                the top corner with the up-quark term of the Gatto relation at its phase 85° ± 10°
      up_140, up_141, up_180             the same at these phases (the datum lies between the first two)
      k_266, k_267                       the top corner at the factors 2.66 and 2.67 (the datum lies between)
      unordered                          (least |U_e3|, least y/z, count) of the two solution families outside the order of the
                                         role depths (the (2,1) entry of M_d above its (2,2) entry), over the six corners
      zero_top, zero_t12, zero_k         at the texture zero: the largest |U_e3|, the largest tan θ₁₂, the range of k
      zero_gatto, zero_equal             at the texture zero: the range of tan²θ_C · y/(y' c · m_d/m_s) over the six corners, and the
                                         range of √(c · m_d/m_s) at m_s/m_d = 20.0 (the leading Gatto term for equal entries y = y')
      est, excess, tC                    sin θ_C/√2, its excess over the measured sin θ₁₃, tan θ_C"""
    d = DATA["pmns"]; lo, hi = _f(d["th23_lo"]), _f(d["th23_hi"]); ms, err = _f(DATA["ratios"]["ms_md"]), _f(DATA["ratios"]["ms_md_err"])
    V, Verr = _f(DATA["ckm"]["V_us"]), _f(DATA["ckm"]["V_us_err"]); out = {}
    best = None; nsol = 0; phases = set()
    for k in (NC, -NC):
        b = reactor_bound(k, hi, ms - err)
        nsol += len(b[4]); phases |= {p for p, _ in b[4]}
        if best is None or b[0] > best[0]: best = b + (k,)
    out.update(top=best[0], phase=best[1], t12_top=best[2], R_top=best[3], sign=best[5], n_solutions=nsol, n_phases=len(phases))
    real = lambda t, m, **kw: max((reactor_bound(k, t, m, 0, **kw) for k in (NC, -NC)), key=lambda b: b[0])
    corners = {(t, m): real(t, m) for t in (lo, hi) for m in (ms - err, ms, ms + err)}
    out["corners"] = {c: b[0] for c, b in corners.items()}; out["t12_max"] = max(b[2] for b in corners.values())
    out["corner_is_top"] = max(corners, key=lambda c: corners[c][0]) == (hi, ms - err); out["top_real"] = corners[(hi, ms - err)][0]
    Rs = []
    for t in (lo, hi):
        for m in (ms - err, ms, ms + err):
            for k in (NC, -NC):
                for ph, st in lopsided_starts(k, _targets(t, m)):
                    s = lopsided_solve(_targets(t, m), ph, st)
                    if s is not None and role_order(s[0]): Rs.append(s[1]["R"])
    out["R_range"] = (min(Rs), max(Rs))
    out["vus_lo"] = real(hi, ms - err, tC=math.tan(math.asin(V - Verr)))[0]
    out["th23_paper"] = real(lopsided()[1], ms - err)[0]
    for ph in (75, 85, 95, 140, 141, 180): out[f"up_{ph}"] = real(hi, ms - err, tC=down_angle(ph))[0]
    out["k_266"] = reactor_bound(2.66, hi, ms - err, 0)[0]; out["k_267"] = reactor_bound(2.67, hi, ms - err, 0)[0]
    un = [lopsided_solve(_targets(t, m), 0, [sg] + [math.log(v) for v in ent] + [float(NC)])
          for t in (lo, hi) for m in (ms - err, ms, ms + err)
          for sg, ent in ((3.11, (0.176, 0.050, 0.081, 0.039)), (3.75, (0.214, 0.068, 0.094, 0.048)))]
    un = [u for u in un if u is not None and not role_order(u[0])]
    out["unordered"] = (min(u[1]["ue3"] for u in un), min(math.exp(u[0][1] - u[0][3]) for u in un), len(un)) if un else None
    zero = [reactor_zero(t, m) for t in (lo, hi) for m in (ms - err, ms, ms + err)]
    out.update(zero_top=max(v[0] for v in zero), zero_t12=max(v[1] for v in zero), zero_k=(min(v[2] for v in zero), max(v[2] for v in zero)))
    out["zero_gatto"] = (min(v[3] for v in zero), max(v[3] for v in zero))
    equal = [reactor_zero(t, ms)[4] for t in (lo, hi)]; out["zero_equal"] = (min(equal), max(equal))
    est, s13, excess, _ = theta13(); out.update(est=est, excess=excess, tC=math.tan(math.asin(V)))
    return out


# ---- the neutrinos --------------------------------------------------------------------------------------------------------
def neutrino_floor():
    """√Δm²₂₁ + √Δm²₃₁ in meV at NuFIT 6.0 (the m₁ = 0 floor), with the two square roots."""
    d = DATA["nu"]
    m2, m3 = math.sqrt(_f(d["dm21"])), math.sqrt(_f(d["dm31"]))
    return 1e3 * (m2 + m3), 1e3 * m2, 1e3 * m3


def _amps(delta): return [1 + math.sqrt(2) * math.cos(delta + TWO_PI_THIRD * k) for k in range(3)]


def signed_circulant(inverted=False, n=720000):
    """The signed circulant with r = √2 solving the two measured splittings: √m_k = A(1 + √2 cos(δ + 2πk/3)), one
    amplitude negative. Returns (δ_ν, the masses in meV ascending, Σm_ν in meV, the signed Q, the positive-root Q, the
    lightest amplitude 1 + √2 cos θ, the distance in radians of the lightest state's angle from the zero at 3π/4)."""
    d = DATA["nu"]; dm21 = _f(d["dm21"])
    big = _f(d["dm32_io"]) if inverted else _f(d["dm31"])    # IO: m₂² − m₃² = |Δm²₃₂|; NO: m₃² − m₁² = Δm²₃₁
    target = dm21 / big
    best = None
    for i in range(n):
        delta = i * 2 * math.pi / n
        v = _amps(delta); m = sorted(x * x for x in v)
        if inverted: num, den = m[2] ** 2 - m[1] ** 2, m[2] ** 2 - m[0] ** 2       # (m₂² − m₁²)/(m₂² − m₃²)
        else: num, den = m[1] ** 2 - m[0] ** 2, m[2] ** 2 - m[0] ** 2             # (m₂² − m₁²)/(m₃² − m₁²)
        if den <= 0: continue
        err = abs(num / den - target)
        if best is None or err < best[0]: best = (err, delta, v)
    _, delta, v = best
    m = [x * x for x in v]; s = sorted(m)
    scale = math.sqrt(big / (s[2] ** 2 - s[0] ** 2))
    masses = sorted(1e3 * x * scale for x in m)
    amps = [x * math.sqrt(scale) for x in v]
    Qs = sum(x * x for x in amps) / sum(amps) ** 2
    Qpos = sum(x * x for x in amps) / sum(abs(x) for x in amps) ** 2
    k = min(range(3), key=lambda j: v[j] * v[j])
    angle = (delta + TWO_PI_THIRD * k) % (2 * math.pi)
    return delta % TWO_PI_THIRD, masses, sum(masses), Qs, Qpos, v[k], abs(angle - 3 * math.pi / 4)


def majorana_band(m1_meV=0.0):
    """The two terms c₁₃² s₁₂² m₂ and s₁₃² m₃ (meV) at the floor masses, the band |t₂ ± t₃| with the m₁ term, over the
    Majorana phases: (t₁, t₂, t₃, low, high)."""
    d = DATA["pmns"]; s12sq, s13sq = _f(d["s12sq"]), _f(d["s13sq"])
    _, m2, m3 = neutrino_floor()
    t1 = (1 - s13sq) * (1 - s12sq) * m1_meV; t2 = (1 - s13sq) * s12sq * m2; t3 = s13sq * m3
    return t1, t2, t3, abs(t2 - t3) - t1, t1 + t2 + t3


# ---- the scales and the fine-structure anchor ---------------------------------------------------------------------------------
def scales():
    """(ln(M_P/v), y_t = √2 m_t/v, y_τ = √2 m_τ/v, the lepton scale a² in MeV from the charged leptons)."""
    d = {k: _f(v) for k, v in DATA["scales"].items()}
    a2 = koide_measured()[7]
    return math.log(d["M_P"] / d["v"]), math.sqrt(2) * d["m_t"] / d["v"], math.sqrt(2) * d["m_tau"] / d["v"], a2


def alpha_anchor():
    """(4π, α_GUT⁻¹ at the one-loop α₁ = α₂ scale of 27-fields' p1 data, that scale in GeV, the one-loop fermion sum
    Δα⁻¹ = (b_em/2π) ln(M_P/m_e) added to 4π, the EM/gravity hierarchy α (m_P/m_p)²)."""
    d = {k: _f(v) for k, v in DATA["alpha"].items()}
    mu_U = CF.unification_scale()
    p1 = CF.DATA["p1"]
    a1_inv_MZ = 0.6 * (1 - _f(p1["sin2"])) * _f(p1["ainv_em"])
    b1 = _f(p1["b"][0])
    a_gut_inv = a1_inv_MZ - b1 / (2 * math.pi) * math.log(mu_U / _f(p1["M_Z"]))
    dalpha = d["b_em_sum"] / (2 * math.pi) * math.log(d["m_P"] / d["m_e"])
    hier = (1 / d["alpha0_inv"]) * (d["m_P"] / d["m_p"]) ** 2
    return 4 * math.pi, a_gut_inv, mu_U, dalpha, hier
