"""frc.dark — the dark theme (programme tier, rank 28; 32-dark's migration, 18 October 2026).

The exact content of *The Dark Sector over Finite Relational Substrate* (32-dark), above the gravity theme's Gauss law
(frc/drift.py) and the extension theme's F_{p²} (frc/extension.py: Ext, Quad). Everything here is integer, finite-field
arithmetic on the laboratory Subjects 13, 173 and 1549: a quantity is a residue of the shell, a framed rational
a·b⁻¹, and no rational number off a shell enters (the author's ruling of 6 December 2026); the readings of the continuum and of the SPARC tables live in the chart theme
(frc/chart_dark.py). The Lean side is lean/FrcCore/Theme/Dark.lean, whose theorems these functions mirror: the discrete
Gauss law on a finite box (the enclosed flux, the source-free field, the superposition), the amplitude identity (the
coherent stack n², the mean over all sign patterns n), the first-passage quadratic and its two roots (Vieta), the
killed walk on the cycle Z_N against the two-image closed form, the passage factor, the coherence sum at C = 1 and
C = 0 and N_eff, the Tully–Fisher identity, and the divisor lattice of Ω − 1 on the laboratory carrier.

    frac(a, b, p), root(x, p)       the framed rational a·b⁻¹ of the shell p; a square root of a residue, None for a non-square
    GaussBox(n, p)                  the n³ box with Dirichlet boundary on the shell p: field(source, boundary), flux(U, R)
    gauss_law(p, seed)              (flux R=0, flux R=1, source-free flux, superposed flux) of a unit source and a noise field
    coherent_count(K, u, n)         norm(n·u) = n² norm(u): the aligned stack
    sign_pattern_total(K, us)       Σ over all sign patterns of norm(Σ ε_k u_k) = 2^n Σ norm(u_k): the incoherent mean n
    incoherent_mean(n)              the mean of (Σ ε_k)² over all sign patterns of n units, the whole number n
    passage_roots(z, p)             the two roots of z f² − 2f + z = 0 for a unit z with 1 − z² a square of the shell; product 1
    passage_factor(u, p)            f = u − √(u² − 1) and its reciprocal for u with u² − 1 a square of the shell
    cycle_system_mod(L, w, p)       the killed walk on the cycle of L steps, solved on the shell
    cycle_closed(L, a, f, p)        the two-image form (f^a + f^{L−a})/(1 + f^L), None where 1 + f^L reads 0
    n_eff(amps, p)                  (ΣA)²/ΣA² on the amplitudes A of the components
    coherence_sum(amps, C, p)       ΣA² + 2C Σ_{i<j} A_i A_j: (ΣA)² at C = 1, ΣA² at C = 0
    tully_fisher(G, M, a0, p)       s² = GMa₀, v² = s ⟹ v⁴ = GMa₀ where GMa₀ is a fourth power of the shell
    divisor_lattice(n)              the divisors of n and the ratios n/d, exact
"""
import itertools
import random

from frc.arith import factorize, legendre, sqrt_mod
from frc.extension import Ext, Quad

CARRIER = 2408561                                   # the laboratory Carrier of 37-sim; Ω − 1 = 2 408 560 = 2⁴·5·7·11·17·23


SUBJECTS = (13, 173, 1549)                          # the laboratory Subjects


def frac(a, b, p):
    """The framed rational a/b on the shell p: the residue a·b⁻¹, b a unit."""
    return a * pow(b % p, -1, p) % p


def root(x, p):
    """A square root of the residue x on the shell p (the smaller of the two), or None where x is no square of the shell."""
    x %= p
    if x and legendre(x, p) != 1: return None
    return sqrt_mod(x, p)


# ---- the discrete Gauss law on a finite box ---------------------------------------------------------------------------------
class GaussBox:
    """The n³ box of sites, the Laplacian with Dirichlet boundary (the boundary sites fixed), solved on the shell p: the
    linear synchronisation statics L u = source, every value a residue. flux(U, R) is the net flux through the surface of
    the cube of radius R about the centre, Σ (U(s) − U(q)) over the edges leaving it (32:C1, 32:X1). The determinant of
    the 27 equations of the 5³ box is 2²⁰·3⁹·7³·17⁶, a unit on the Subjects 13, 173 and 1549."""

    def __init__(self, n=5, p=1549):
        self.n = n; self.p = p
        self.pts = list(itertools.product(range(n), repeat=3))
        self.interior = [s for s in self.pts if all(0 < c < n - 1 for c in s)]
        self.boundary = [s for s in self.pts if not all(0 < c < n - 1 for c in s)]
        self.pos = {s: i for i, s in enumerate(self.interior)}
        self.centre = (n // 2,) * 3

    @staticmethod
    def nbrs(s):
        x, y, z = s
        for d in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
            yield (x + d[0], y + d[1], z + d[2])

    @staticmethod
    def solve(A, b, p):
        """Gauss–Jordan elimination over F_p; ValueError where the system is singular on the shell."""
        n = len(b); A = [[v % p for v in r] for r in A]; b = [v % p for v in b]
        for c in range(n):
            piv = next((r for r in range(c, n) if A[r][c]), None)
            if piv is None: raise ValueError(f"the system is singular on the shell {p}")
            A[c], A[piv] = A[piv], A[c]; b[c], b[piv] = b[piv], b[c]
            inv = pow(A[c][c], -1, p); A[c] = [v * inv % p for v in A[c]]; b[c] = b[c] * inv % p
            for r in range(n):
                if r != c and A[r][c]:
                    m = A[r][c]; A[r] = [(x - m * y) % p for x, y in zip(A[r], A[c])]; b[r] = (b[r] - m * b[c]) % p
        return b

    def field(self, source, boundary):
        """The field U with 6U(s) − Σ_q U(q) = source(s) on the interior and U = boundary on the boundary sites."""
        M = len(self.interior); p = self.p
        A = [[0] * M for _ in range(M)]; b = [0] * M
        for s in self.interior:
            i = self.pos[s]; A[i][i] = 6
            for q in self.nbrs(s):
                if q in self.pos: A[i][self.pos[q]] -= 1
                else: b[i] += boundary.get(q, 0)
            b[i] += source.get(s, 0)
        x = self.solve(A, b, p)
        U = {q: boundary.get(q, 0) % p for q in self.boundary}
        for s in self.interior: U[s] = x[self.pos[s]]
        return U

    def flux(self, U, R):
        c = self.centre
        def inside(s): return max(abs(s[k] - c[k]) for k in range(3)) <= R
        tot = 0
        for s in self.pts:
            if not inside(s): continue
            for q in self.nbrs(s):
                if not inside(q): tot += U.get(s, 0) - U.get(q, 0)
        return tot % self.p


def gauss_law(p, seed=1, n=5):
    """On the n³ box read on the shell p: the unit source at the centre with zero boundary (its flux through R = 0 and
    R = 1), a source-free field with random boundary residues, the quarters k·4⁻¹ (its flux through R = 1), and the
    superposition (its flux through R = 1). The Gauss law: (1, 1, 0, 1)."""
    box = GaussBox(n, p)
    Us = box.field({box.centre: 1}, {})
    rng = random.Random(seed)
    noise = {s: frac(rng.randint(-9, 9), 4, p) for s in box.boundary}
    Un = box.field({}, noise)
    Usn = box.field({box.centre: 1}, noise)
    return box.flux(Us, 0), box.flux(Us, 1), box.flux(Un, 1), box.flux(Usn, 1)


def superposition(U1, U2, p):
    return {s: (U1.get(s, 0) + U2.get(s, 0)) % p for s in set(U1) | set(U2)}


# ---- the amplitude identity: coherent n², incoherent mean n -----------------------------------------------------------
GI = Quad(-1)                                        # Z[i]


def scale(K, u, n):
    """n·u in the ring K (repeated addition)."""
    s = K.el(0, 0) if isinstance(K, Quad) else (0, 0)
    for _ in range(n): s = K.add(s, u)
    return s


def coherent_count(K, u, n):
    """(norm(n·u), n² norm(u)): the aligned stack of n copies has norm n² times the unit's (32:C3)."""
    p = getattr(K, "p", None)
    rhs = n * n * K.norm(u)
    return K.norm(scale(K, u, n)), (rhs % p if p else rhs)


def sign_pattern_total(K, us):
    """(Σ_ε norm(Σ_k ε_k u_k), 2^n Σ_k norm(u_k)) over all 2^n sign patterns: the cross terms cancel (32:C3)."""
    n = len(us)
    zero = K.el(0, 0) if isinstance(K, Quad) else (0, 0)
    tot = 0
    for eps in itertools.product((1, -1), repeat=n):
        s = zero
        for e, u in zip(eps, us): s = K.add(s, u if e == 1 else K.neg(u))
        tot += K.norm(s)
    rhs = 2 ** n * sum(K.norm(u) for u in us)
    p = getattr(K, "p", None)
    return (tot % p, rhs % p) if p else (tot, rhs)


def incoherent_mean(n):
    """The mean of (Σ ε_k)² over all sign patterns of n units: the total over the 2ⁿ patterns divided by their number,
    the whole number n (32:C3)."""
    tot = sum(sum(eps) ** 2 for eps in itertools.product((1, -1), repeat=n))
    mean, rest = divmod(tot, 2 ** n)
    assert rest == 0
    return mean


def shell_ext(p):
    """F_{p²} = F_p(√ν) for the shell p, ν its least nonresidue."""
    from frc.arith import nonresidue
    return Ext(p, nonresidue(p))


# ---- the first-passage quadratic ---------------------------------------------------------------------------------------
def passage_roots(z, p):
    """The two roots f, f' of z f² − 2f + z = 0, the first-passage quadratic (z/2)f² − f + z/2 = 0 cleared of its 2, for
    a unit z of the shell p with 1 − z² a square of the shell: f = (1 − r)/z, f' = (1 + r)/z with r² = 1 − z²; ff' = 1 and
    f + f' = 2/z (Vieta). None where 1 − z² is no square (32:C6, 32:C7)."""
    r = root(1 - z * z, p)
    if r is None: return None
    iz = pow(z % p, -1, p)
    return (1 - r) * iz % p, (1 + r) * iz % p


def passage_residual(z, f, p):
    """z f² − 2f + z on the shell p."""
    return (z * f * f - 2 * f + z) % p


def passage_factor(u, p):
    """f = u − r and its reciprocal u + r with r² = u² − 1, for u with u² − 1 a square of the shell p; the two roots of
    the quadratic at z = 1/u. None where u² − 1 is no square (32:C7)."""
    r = root(u * u - 1, p)
    if r is None: return None
    return (u - r) % p, (u + r) % p


def cycle_closed(L, a, f, p):
    """The two-image form of the cycle's weight at the barrier a, (f^a + f^{L−a})/(1 + f^L), on the shell p for a root f
    of the quadratic; None where 1 + f^L reads 0."""
    den = (1 + pow(f, L, p)) % p
    if den == 0: return None
    return (pow(f, a, p) + pow(f, L - a, p)) * pow(den, -1, p) % p


def chebyshev_u_table(n, z, p):
    """[U_0(z), …, U_n(z)] on the shell p, the Chebyshev polynomials of the second kind: U_0 = 1, U_1 = 2z,
    U_{k+1} = 2zU_k − U_{k−1} (32:C6, 32:C7)."""
    us = [1, 2 * z % p]
    while len(us) <= n: us.append((2 * z * us[-1] - us[-2]) % p)
    return us[:n + 1]


def cycle_system_mod(L, w, p):
    """The killed walk on the cycle of L steps read on the shell p, the barrier at step 0: the L − 1 equations
    h_k = (w/2)(h_{k−1} + h_{k+1}) for 0 < k < L with h_0 = h_L = 1, solved by elimination over F_p with a choice of
    pivot at every column. Returns [h_1, …, h_{L−1}], or None where the system is singular (32:C6, 32:C7)."""
    n = L - 1; half = w * pow(2, p - 2, p) % p
    lo = (p - half) % p
    # row k as [the entries at the columns k, k+1, k+2, the right side]; the entry below the diagonal is kept apart
    rows = [[1, lo if k + 1 < n else 0, 0, ((half if k == 0 else 0) + (half if k == n - 1 else 0)) % p] for k in range(n)]
    sub = [lo] * n                                          # the entry of row k at the column k − 1
    for k in range(n):
        if rows[k][0] == 0:                                 # the pivot: row k, else row k + 1 moved up
            if k + 1 == n or sub[k + 1] == 0: return None
            below = rows[k + 1]; rows[k + 1] = [rows[k][1], rows[k][2], 0, rows[k][3]]
            rows[k] = [sub[k + 1], below[0], below[1], below[3]]; sub[k + 1] = 0
        inv = pow(rows[k][0], p - 2, p)
        rows[k] = [1, rows[k][1] * inv % p, rows[k][2] * inv % p, rows[k][3] * inv % p]
        if k + 1 < n and sub[k + 1]:
            m = sub[k + 1]; r = rows[k + 1]
            rows[k + 1] = [(r[0] - m * rows[k][1]) % p, (r[1] - m * rows[k][2]) % p, r[2], (r[3] - m * rows[k][3]) % p]
            sub[k + 1] = 0
    h = [0] * (n + 2)
    for k in range(n - 1, -1, -1):
        h[k] = (rows[k][3] - rows[k][1] * h[k + 1] - rows[k][2] * h[k + 2]) % p
    return h[:n]


# ---- the coherence sum and N_eff --------------------------------------------------------------------------------------------
def coherence_sum(amps, C, p):
    """g_amp² = Σ g_i + 2 Σ_{i<j} A_i A_j C on the shell p, for components of amplitudes A_i with g_i = A_i² and a
    constant coherence C (32:C10, 32:P5)."""
    tot = sum(a * a for a in amps)
    for i in range(len(amps)):
        for j in range(i + 1, len(amps)):
            tot += 2 * amps[i] * amps[j] * C
    return tot % p


def n_eff(amps, p):
    """N_eff = (ΣA)²/ΣA² on the shell p for components of amplitudes A; None where ΣA² reads 0 (32:C12)."""
    den = sum(a * a for a in amps) % p
    if den == 0: return None
    return sum(amps) ** 2 * pow(den, -1, p) % p


def phasor_cycle_sum(K, zeta, n):
    """Σ_{l<n} ζ^l in K for ζ of order n: zero (the full cycle's bulk-coherence weight 0, 32:C10); the aligned sum of n
    units is n (weight 1)."""
    s = K.scalar(0) if isinstance(K, Ext) else K.el(0, 0)
    z = K.scalar(1) if isinstance(K, Ext) else K.el(1, 0)
    for _ in range(n):
        s = K.add(s, z); z = K.mul(z, zeta)
    return s


# ---- the Tully–Fisher identity ------------------------------------------------------------------------------------------------
def tully_fisher(G, M, a0, p):
    """A root s of s² = GMa₀ that is itself a square, and v with v² = s, on the shell p: (v⁴, GMa₀, v², s), so
    v⁴ = GMa₀. None where GMa₀ is no fourth power of the shell (32:C5, 32:X3)."""
    x = G * M * a0 % p
    s = root(x, p)
    if s is None: return None
    for cand in (s, (p - s) % p):
        v = root(cand, p)
        if v is not None: return pow(v, 4, p), x, v * v % p, cand
    return None


# ---- the divisor lattice of Ω − 1 ----------------------------------------------------------------------------------------------
def divisor_lattice(n):
    """The divisors of n in increasing order and the whole-number ratios n/d (the running a₀(d)/a₀(carrier) = (Ω − 1)/d of
    32:Z1), from the factorisation."""
    fac = factorize(n)
    divs = [1]
    for p, e in sorted(fac.items()):
        divs = [d * p ** k for d in divs for k in range(e + 1)]
    divs.sort()
    return fac, divs, [n // d for d in divs]
