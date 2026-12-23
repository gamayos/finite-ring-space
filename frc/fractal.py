"""frc.fractal — the Weil representation of a prime shell, its phase plane, and the quadratic family on a finite plane
(programme tier; 42-fractal, 22 December 2026).

On a prime shell p = 4κ + 1 with drive g and quarter-turn i = g^(−κ), the theme holds the cyclotomic kernels of the
Schrödinger model: ψ(t) = ζ^t, the Fourier kernel W(x, y) = ψ(xy), the Cayley kernel V(x, y) = ψ(i(h x² − 2xy + y²))
with h = 2⁻¹, its conjugate transpose V̄ and the two kernels of conjugate entries, and the Gauss sum G = Σ ψ(y²). An
element of ℤ[ζ_p] is the list of its p coefficients on ζ⁰, …, ζ^(p−1); two lists are one element exactly when their
difference is constant, since 1 + ζ + … + ζ^(p−1) = 0. A matrix of powers of ζ is held by its exponents, a matrix over
ℤ[ζ_p] by its rows of coefficient lists, and a dilation dmat b, (dmat b · B)(x, w) = B(bx, w), by its multiplier. The
theme holds the Wigner function W_{f,k}(x, ξ) = Σ_y ψ(−ξy) f(x + hy) k(x − hy), the Cayley element and the rotations
over F_p, the transform i·W on the exponent cycle, the sign of the Gauss sum over the frames, and the picture: the
step (x, y) ↦ (R(x² − y²) + a, R(2xy) + b) on the plane of a shell r = 4κ + 1, with R(m) = ⌊m/κ⌋ + [2(m mod κ) > κ] the
laboratory's nearest integer, decided by Brent's search for a return; the register drawn once and the precession of a
hosted pair. Every function is integer arithmetic. The Lean side is lean/FrcCore/Theme/CycloSum.lean, Gauss.lean,
Weil.lean, WeilCycle.lean, CayleyPlane.lean, Wigner.lean, Defect.lean, WeilCardinal.lean and Picture.lean.
"""
from math import gcd, isqrt


# ---- shells --------------------------------------------------------------------------------------------------------

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True


def prime_factors(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out


def primitive_roots(p):
    """Every primitive root of the prime p."""
    fs = prime_factors(p - 1)
    return [g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in fs)]


def primitive_root(p):
    fs = prime_factors(p - 1)
    return next(g for g in range(2, p) if all(pow(g, (p - 1) // q, p) != 1 for q in fs))


def inv(a, p):
    return pow(a % p, p - 2, p)


def shell(p, g=None):
    """The frame of the prime shell p = 4κ + 1: κ, the drive g, its inverse, the quarter-turn i = g^(−κ) and h = 2⁻¹."""
    if p % 4 != 1 or not is_prime(p): raise ValueError(f"{p} is no prime shell 4κ + 1")
    g = g or primitive_root(p); k = (p - 1) // 4
    return dict(p=p, kappa=k, g=g, ginv=inv(g, p), i=inv(pow(g, k, p), p), h=inv(2, p))


def shells_upto(n):
    return [p for p in range(5, n, 4) if is_prime(p)]


# ---- Z[zeta_p] -----------------------------------------------------------------------------------------------------

def cz(p, e=None, c=1):
    """The element c·ζ^e (zero for e None)."""
    v = [0] * p
    if e is not None: v[e % p] += c
    return v


def cz_const(p, c):
    """The integer c as an element: c·ζ⁰."""
    return cz(p, 0, c)


def cz_eq(u, v):
    """u = v in ℤ[ζ_p]: the difference is constant."""
    d = [a - b for a, b in zip(u, v)]
    return all(x == d[0] for x in d)


def cz_is_zero(u):
    return all(x == u[0] for x in u)


def cz_add(u, v):
    return [a + b for a, b in zip(u, v)]


def cz_mul(u, v):
    p = len(u); out = [0] * p
    for a, ua in enumerate(u):
        if ua:
            for b, vb in enumerate(v):
                if vb: out[(a + b) % p] += ua * vb
    return out


def cz_shift(u, e):
    """ζ^e · u."""
    p = len(u); e %= p
    return u[-e:] + u[:-e] if e else list(u)


def gauss(p):
    """G = Σ_y ζ^(y²)."""
    v = [0] * p
    for y in range(p): v[y * y % p] += 1
    return v


# ---- kernels as exponent tables ------------------------------------------------------------------------------------

def k_W(p): return [[x * y % p for y in range(p)] for x in range(p)]
def k_Wbar(p): return [[-x * y % p for y in range(p)] for x in range(p)]


def k_V(S):
    p, i, h = S["p"], S["i"], S["h"]
    return [[i * (h * x * x - 2 * x * y + y * y) % p for y in range(p)] for x in range(p)]


def k_Vbar(S):
    p, i, h = S["p"], S["i"], S["h"]
    return [[-i * (h * y * y - 2 * x * y + x * x) % p for y in range(p)] for x in range(p)]


def k_Vconj(S):
    p, i, h = S["p"], S["i"], S["h"]
    return [[-i * (h * x * x - 2 * x * y + y * y) % p for y in range(p)] for x in range(p)]


def k_Vtr(S):
    V = k_V(S); p = S["p"]
    return [[V[y][x] for y in range(p)] for x in range(p)]


def e_dil_right(E, b, p):
    """(E · dmat b)(x, w) = E(x, b⁻¹ w) on an exponent table."""
    bi = inv(b, p)
    return [[row[bi * w % p] for w in range(p)] for row in E]


def e_dil_left(E, b, p):
    """(dmat b · E)(x, w) = E(bx, w)."""
    return [E[b * x % p] for x in range(p)]


def mono_mono(E1, E2, p):
    """(K1 · K2)(x, w) = Σ_y ζ^(E1(x,y) + E2(y,w)) for two exponent tables: a matrix over ℤ[ζ_p]."""
    out = []
    for x in range(p):
        r1 = E1[x]; row = []
        for w in range(p):
            v = [0] * p
            for y in range(p): v[(r1[y] + E2[y][w]) % p] += 1
            row.append(v)
        out.append(row)
    return out


def m_dil_right(M, b, p):
    """(M · dmat b)(x, w) = M(x, b⁻¹ w)."""
    bi = inv(b, p)
    return [[row[bi * w % p] for w in range(p)] for row in M]


def m_mono(M, E, p):
    """(M · K)(x, w) = Σ_y M(x, y) ζ^(E(y, w))."""
    out = []
    for x in range(p):
        row = []
        for w in range(p):
            v = [0] * p
            for y in range(p):
                e = E[y][w]; m = M[x][y]
                for t in range(p):
                    if m[t]: v[(t + e) % p] += m[t]
            row.append(v)
        out.append(row)
    return out


def m_eq(A, B):
    return all(cz_eq(a, b) for ra, rb in zip(A, B) for a, b in zip(ra, rb))


def m_scale(c, M):
    """c · M for c in ℤ[ζ_p]."""
    return [[cz_mul(c, v) for v in row] for row in M]


def m_from_exp(E, p, c=None):
    """The matrix of powers ζ^E(x,w), times c ∈ ℤ[ζ_p] when given."""
    M = [[cz(p, e) for e in row] for row in E]
    return m_scale(c, M) if c is not None else M


def m_dil(b, p, c=1):
    """c · dmat b: the entry (x, w) is c when w = bx."""
    return [[cz(p, 0, c) if w == b * x % p else cz(p) for w in range(p)] for x in range(p)]


def m_trace(M):
    p = len(M); t = [0] * p
    for x in range(p): t = cz_add(t, M[x][x])
    return t


def e_trace(E, p):
    v = [0] * p
    for x in range(p): v[E[x][x]] += 1
    return v


def column(kernels, a, p):
    """The column (K₁ K₂ ⋯ K_m) δ_a, each K a pair ('exp', E) or ('dil', b): applied right to left, a vector over ℤ[ζ_p]."""
    vec = [cz(p) for _ in range(p)]; vec[a] = cz_const(p, 1)
    for kind, K in reversed(kernels):
        if kind == "dil":
            vec = [vec[K * x % p] for x in range(p)]
        else:
            new = []
            for x in range(p):
                v = [0] * p; row = K[x]
                for y in range(p):
                    m = vec[y]; e = row[y]
                    for t in range(p):
                        if m[t]: v[(t + e) % p] += m[t]
                new.append(v)
            vec = new
    return vec


# ---- the Wigner function -------------------------------------------------------------------------------------------

def wigner(f, k, S, x, xi):
    """W_{f,k}(x, ξ) = Σ_y ζ^(−ξy) f(x + hy) k(x − hy) for vectors f, k over ℤ[ζ_p]."""
    p, h = S["p"], S["h"]; out = [0] * p
    for y in range(p):
        prod = cz_mul(f[(x + h * y) % p], k[(x - h * y) % p])
        out = cz_add(out, cz_shift(prod, -xi * y))
    return out


def apply(E, f, p):
    """(K f)(x) = Σ_y ζ^(E(x,y)) f(y)."""
    out = []
    for x in range(p):
        v = [0] * p
        for y in range(p):
            m = f[y]; e = E[x][y]
            for t in range(p):
                if m[t]: v[(t + e) % p] += m[t]
        out.append(v)
    return out


def ivec(vals, p):
    """An integer vector as a vector over ℤ[ζ_p]."""
    return [cz_const(p, v) for v in vals]


# ---- 2 × 2 matrices over F_p ---------------------------------------------------------------------------------------

def mat_mul(A, B, p):
    return [[(A[0][0] * B[0][0] + A[0][1] * B[1][0]) % p, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % p],
            [(A[1][0] * B[0][0] + A[1][1] * B[1][0]) % p, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % p]]


def mat_inv(A, p):
    d = inv((A[0][0] * A[1][1] - A[0][1] * A[1][0]) % p, p)
    return [[A[1][1] * d % p, -A[0][1] * d % p], [-A[1][0] * d % p, A[0][0] * d % p]]


def cayley(S):
    """C = [[1, (2i)⁻¹], [−i, 2⁻¹]]."""
    p, i, h = S["p"], S["i"], S["h"]
    return [[1, inv(2 * i, p)], [-i % p, h]]


def rotation(z, S):
    """R(z) of entries c = (z + z⁻¹)/2 and d = (z − z⁻¹)/(2i)."""
    p, i, h = S["p"], S["i"], S["h"]; zi = inv(z, p)
    c = (z + zi) * h % p; d = (z - zi) * inv(2 * i, p) % p
    return [[c, -d % p], [d, c]]


# ---- the exponent cycle --------------------------------------------------------------------------------------------

def cycle_transform(S):
    """The transform i·W on the exponent cycle of 4κ indices: Ft(k, j) = i g^(jk) over F_p."""
    p, g, i = S["p"], S["g"], S["i"]; n = p - 1
    return [[i * pow(g, j * k, p) % p for j in range(n)] for k in range(n)]


def f_mul(A, B, p):
    n = len(A)
    return [[sum(A[r][t] * B[t][c] for t in range(n)) % p for c in range(n)] for r in range(n)]


def f_trace(A, p):
    return sum(A[r][r] for r in range(len(A))) % p


def shift_matrix(n, s, p):
    """σ^s on n indices: entry (k, j) is 1 when (j + s) mod n = k."""
    return [[1 if (j + s) % n == k else 0 for j in range(n)] for k in range(n)]


# ---- the sign of the Gauss sum over the frames ---------------------------------------------------------------------

def jacobi(a, n):
    a %= n; r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: r = -r
        a %= n
    return r if n == 1 else 0


def frame_sign(p, g):
    """ε with Σ_{k<4κ} g^(k²) = ε(1 + i), i = g^(−κ), or None."""
    k = (p - 1) // 4; n = p - 1; i = inv(pow(g, k, p), p)
    G = sum(pow(g, t * t % n, p) for t in range(n)) % p
    for s in (1, -1):
        if G == s * (1 + i) % p: return s
    return None


# ---- the picture ---------------------------------------------------------------------------------------------------

def register_unit(m, k):
    """The laboratory's nearest integer to m/k: ⌊m/k⌋ + [2(m mod k) > k]."""
    q, r = divmod(m, k)
    return q + 1 if 2 * r > k else q


def nearest_set(m, k):
    """Every integer q at the least distance |m − qk|."""
    q0 = m // k
    cand = [(abs(m - q * k), q) for q in (q0 - 1, q0, q0 + 1, q0 + 2)]
    best = min(c[0] for c in cand)
    return sorted(q for d, q in cand if d == best)


def step(a, b, ca, cb, k):
    return register_unit(a * a - b * b, k) + ca, register_unit(2 * a * b, k) + cb


def orbit_verdict(ca, cb, k, H):
    """Brent's search on the orbit started at the parameter: (escape count or 0, period or 0, largest product)."""
    ta = tb = 0; ha, hb = ca, cb; power = lam = 1; steps = 1; big = 0
    while ta != ha or tb != hb:
        if power == lam: ta, tb = ha, hb; power *= 2; lam = 0
        s = ha * ha - hb * hb; t = 2 * ha * hb
        m = max(abs(s), abs(t))
        if m > big: big = m
        na, nb = register_unit(s, k) + ca, register_unit(t, k) + cb
        steps += 1; lam += 1
        if na > H or na < -H or nb > H or nb < -H: return steps, 0, big
        ha, hb = na, nb
    return 0, lam, big


def picture(r):
    """The picture of the shell r = 4κ + 1 on its plane |a|, |b| ≤ 2κ: count[idx] (0 inside), period, largest product,
    inside, with idx = (b + H)W + (a + H)."""
    k = (r - 1) // 4; H = 2 * k; W = 2 * H + 1
    count, period = [0] * (W * W), [0] * (W * W); big = inside = 0
    for idx in range(W * W):
        c, lam, m = orbit_verdict(idx % W - H, idx // W - H, k, H)
        count[idx] = c; period[idx] = lam
        if m > big: big = m
        if c == 0: inside += 1
    return dict(r=r, kappa=k, H=H, W=W, count=count, period=period, max_product=big, inside=inside)


def decide_within(ca, cb, k, H, bound):
    """The orbit of the parameter for at most `bound` steps: ('escape', t), ('return', i, j) or ('open',)."""
    seen = {(ca, cb): 0}; a, b = ca, cb
    for t in range(1, bound + 1):
        a, b = step(a, b, ca, cb, k)
        if a > H or a < -H or b > H or b < -H: return ("escape", t)
        if (a, b) in seen: return ("return", seen[(a, b)], t)
        seen[(a, b)] = t
    return ("open",)


def label_map(S, s):
    """The drive D_g^s on the labels: label x ↦ the balanced g^(−s) x."""
    p = S["p"]; m = pow(S["ginv"], s % (4 * S["kappa"]), p); H = (p - 1) // 2
    bal = lambda x: x - p if x > H else x
    return {x: bal(m * x % p) for x in range(-H, H + 1)}


def window_injective(p, i, w):
    seen = set()
    for a in range(-w, w + 1):
        for b in range(-w, w + 1):
            x = (a + b * i) % p
            if x in seen: return False
            seen.add(x)
    return True


def window_kernel_free(p, i, w):
    return all((d + e * i) % p != 0 for d in range(-2 * w, 2 * w + 1) for e in range(-2 * w, 2 * w + 1) if (d, e) != (0, 0))


def precession(p, Om):
    """The precession of the hosted pair (p, Ω): the advance 4S mod 4κ, the positions, the closure, d = gcd(κ, S)."""
    k = (p - 1) // 4; S = (Om - 1) // 4; L = 4 * k; adv = (Om - 1) % L
    pos, x = [], 0
    while True:
        x = (x + adv) % L; pos.append(x)
        if x == 0: break
    return dict(kappa=k, S=S, advance=adv, positions=sorted(set(pos)), closure=len(pos), d=gcd(k, S))


def quarter_census(S, i=None):
    """The entries (x, w) where p U_C D_i U_C⁻¹ and p F differ, each entry compared as a sum of p powers of ζ:
    Σ_y ζ^(V(x,y) + V̄(−i y, w)) against Σ_t ζ^(t² + xw). Returns the number of differing entries."""
    p, h = S["p"], S["h"]; i = S["i"] if i is None else i; b = -i % p
    sq = [0] * p
    for t in range(p): sq[t * t % p] += 1
    bad = 0
    for x in range(p):
        vx = [i * (h * x * x - 2 * x * y + y * y) % p for y in range(p)]
        for w in range(p):
            lhs = [0] * p
            for y in range(p):
                u = b * y % p
                lhs[(vx[y] - i * (h * w * w - 2 * u * w + u * u)) % p] += 1
            xw = x * w % p
            if any(lhs[(e + xw) % p] != sq[e] for e in range(p)): bad += 1
    return bad
