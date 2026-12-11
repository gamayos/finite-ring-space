"""frc.countlaw — the reduced forms of a prime shell, the map of its directions and its norm-one cycle (programme tier;
48-monster, 11 December 2026).

On a prime shell p = 4κ + 1 a reduced form is a triple (a, b, c) of integers with ac = p + b², −a < 2b ≤ a ≤ c, and
b ≥ 0 when a = c. Their number is F, and N = ⌈κ/3⌉. The theme counts the forms, the residues b modulo a with
a ∣ b² + p, and the divisors of a number. It holds the three laws on the p + 1 directions of a shell (the successor,
the inversion and their product) with their cycles and the genus of the map they define. It holds the arithmetic of the
quadratic extension by pairs over the least nonsquare, with the conjugation and the norm. Every function is integer
arithmetic. The Lean side is lean/FrcCore/Theme/CountLaw.lean.
"""
from math import isqrt


def primes_upto(n):
    """The primes below n."""
    s = bytearray([1]) * max(n, 2); s[0:2] = b"\0\0"
    for i in range(2, isqrt(max(n, 2)) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n) if s[i]]


def shells_upto(n):
    """The prime shells p = 4κ + 1 below n."""
    return [p for p in primes_upto(n) if p % 4 == 1]


def largest_a(p):
    """The largest A with 3A² ≤ 4p."""
    return isqrt(4 * p // 3)


def bits(a):
    """The number L of binary digits of a: 2^(L−1) ≤ a < 2^L."""
    return a.bit_length()


def capacity(p):
    """κ of the shell p = 4κ + 1."""
    if p % 4 != 1: raise ValueError(f"{p} is no shell 4κ + 1")
    return (p - 1) // 4


def invariants(kappa):
    """N = ⌈κ/3⌉."""
    return -(-kappa // 3)


def reduced_forms(p):
    """The reduced forms (a, b, c) of p."""
    out = []
    for a in range(1, largest_a(p) + 1):
        for b in range(-((a - 1) // 2), a // 2 + 1):
            if (b * b + p) % a == 0:
                c = (b * b + p) // a
                if c > a or (c == a and b >= 0): out.append((a, b, c))
    return out


def forms(p):
    """F: the number of reduced forms of p."""
    return len(reduced_forms(p))


def forms_by_residue(p, bound):
    """The count of the Lean definition `forms p bound`: the residues r < a, for a ≤ bound, that give a reduced form."""
    n = 0
    for a in range(1, bound + 1):
        for r in range(a):
            if (r * r + p) % a: continue
            bsq = r * r if 2 * r <= a else (a - r) * (a - r)
            if a * a < bsq + p or (a * a == bsq + p and 2 * r <= a): n += 1
    return n


def roots(a, p):
    """The residues b modulo a with a ∣ b² + p."""
    return sum(1 for b in range(a) if (b * b + p) % a == 0)


def divisors(a):
    """d(a)."""
    return sum(1 for k in range(1, a + 1) if a % k == 0)


# ---- the map of a shell: three laws on the p + 1 directions, the antipode written p ----------------------------------

def laws(p):
    """(successor, inversion, product) on the directions 0, …, p − 1 and the antipode p."""
    inv = [p if x == 0 else (-pow(x, -1, p)) % p for x in range(p)] + [0]
    suc = [(x + 1) % p for x in range(p)] + [p]
    return suc, inv, [inv[suc[x]] for x in range(p + 1)]


def cycles(law):
    """The cycles of a law, each from its least member."""
    seen, out = [False] * len(law), []
    for i in range(len(law)):
        if not seen[i]:
            c = []
            while not seen[i]: seen[i] = True; c.append(i); i = law[i]
            out.append(c)
    return out


def genus(p):
    """g with v + e + f − (p + 1) = 2 − 2g for the cycles of the product, the inversion and the successor."""
    suc, inv, pro = laws(p)
    chi = len(cycles(pro)) + len(cycles(inv)) + len(cycles(suc)) - (p + 1)
    if chi % 2: raise ArithmeticError("odd Euler count")
    return (2 - chi) // 2


# ---- the quadratic extension by pairs x + y w, w² = ν the least nonsquare --------------------------------------------

def nonsquare(p):
    """The least nonsquare of the shell."""
    sq = {x * x % p for x in range(1, p)}
    return next(n for n in range(2, p) if n not in sq)


def ext_mul(u, v, p, nu):
    return ((u[0] * v[0] + nu * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)


def ext_pow(u, n, p, nu):
    r = (1, 0)
    while n:
        if n & 1: r = ext_mul(r, u, p, nu)
        u = ext_mul(u, u, p, nu); n >>= 1
    return r


def conj(u, p):
    return (u[0], (-u[1]) % p)


def norm(u, p, nu):
    return (u[0] * u[0] - nu * u[1] * u[1]) % p


# ---- the two residues of Kurepa's event --------------------------------------------------------------------------------

def left_factorial(p):
    """K(p) = 0! + 1! + … + (p − 1)! modulo p."""
    k, f = 0, 1
    for j in range(p):
        k = (k + f) % p; f = f * (j + 1) % p
    return k


def cut_exponential(x, p):
    """E(x) = Σ_{j<p} x^j / j! modulo the prime p."""
    s, t = 0, 1
    for j in range(p):
        s = (s + t) % p
        if j + 1 < p: t = t * x % p * pow(j + 1, -1, p) % p
    return s


# ---- the Weil pairing of a supersingular curve of a shell (48:F3; from reports/d7-pairing-push-20261211/pairing.py) ----

def pairing(p, a, b, tri=False):
    """The Weil pairing on the curve y² = x³ + ax + b over the extension of the shell p, of order p + 1, by Miller's
    loop. With tri = False: a generator G of the base points against a generator H of the points that the
    conjugation inverts. With tri = True (the curve y² = x³ + 1, p ≡ 2 mod 3): G against (ωx, y) of G. Returns the
    order of the value and the properties that the ledger check 48:F3 reads. The auxiliary points come from a fixed
    sequence of indices; no entropy enters."""
    state = [20261211]
    def index(lo, hi):
        state[0] = (state[0] * 6364136223846793005 + 1442695040888963407) % 2 ** 64
        return lo + (state[0] >> 33) % (hi - lo)
    chi = [-1] * p; chi[0] = 0; rt = {0: 0}
    for x in range(1, p): chi[x * x % p] = 1; rt.setdefault(x * x % p, x)
    n0 = next(x for x in range(2, p) if chi[x] == -1)
    add = lambda u, v: ((u[0] + v[0]) % p, (u[1] + v[1]) % p)
    sub = lambda u, v: ((u[0] - v[0]) % p, (u[1] - v[1]) % p)
    mul = lambda u, v: ((u[0] * v[0] + u[1] * v[1] * n0) % p, (u[0] * v[1] + u[1] * v[0]) % p)
    def inv(u):
        d = pow((u[0] * u[0] - n0 * u[1] * u[1]) % p, -1, p); return (u[0] * d % p, -u[1] * d % p)
    def fpow(u, e):
        r = (1, 0)
        while e:
            if e & 1: r = mul(r, u)
            u = mul(u, u); e >>= 1
        return r
    def padd(P, Q):
        if P is None: return Q
        if Q is None: return P
        (x1, y1), (x2, y2) = P, Q
        if x1 == x2:
            if add(y1, y2) == (0, 0): return None
            m = mul(add(mul((3, 0), mul(x1, x1)), (a, 0)), inv(mul((2, 0), y1)))
        else: m = mul(sub(y2, y1), inv(sub(x2, x1)))
        x3 = sub(sub(mul(m, m), x1), x2); return (x3, sub(mul(m, sub(x1, x3)), y1))
    def pmul(k, P):
        R = None
        while k:
            if k & 1: R = padd(R, P)
            P = padd(P, P); k >>= 1
        return R
    neg = lambda P: None if P is None else (P[0], ((-P[1][0]) % p, (-P[1][1]) % p))
    def lv(T1, T2, R):
        if T1 is None or T2 is None: return (1, 0)
        S = padd(T1, T2)
        if S is None: return sub(R[0], T1[0])
        (x1, y1), (x2, y2) = T1, T2
        m = mul(add(mul((3, 0), mul(x1, x1)), (a, 0)), inv(mul((2, 0), y1))) if T1 == T2 else mul(sub(y2, y1), inv(sub(x2, x1)))
        return mul(sub(sub(R[1], y1), mul(m, sub(R[0], x1))), inv(sub(R[0], S[0])))
    def miller(P, R, n):
        f = (1, 0); T = P
        for bit in bin(n)[3:]:
            f = mul(mul(f, f), lv(T, T, R)); T = padd(T, T)
            if bit == '1': f = mul(f, lv(T, P, R)); T = padd(T, P)
        return f
    n = p + 1
    def weil(P, Q, G, H):
        if P is None or Q is None: return (1, 0)
        for _ in range(200):
            S = padd(pmul(index(1, n), G), pmul(index(1, n), H))
            try:
                QS, mS, PmS = padd(Q, S), neg(S), padd(P, neg(S))
                if S is None or QS is None or PmS is None: continue
                vals = [miller(P, QS, n), miller(P, S, n), miller(Q, PmS, n), miller(Q, mS, n)]
                if (0, 0) in vals: continue
                return mul(mul(vals[0], inv(vals[1])), inv(mul(vals[2], inv(vals[3]))))
            except ValueError: continue
        raise RuntimeError('no auxiliary point')
    def order_pt(P):
        o = n
        for q in [d for d in range(2, n + 1) if n % d == 0 and all(d % e for e in range(2, d) if e * e <= d)]:
            while o % q == 0 and pmul(o // q, P) is None: o //= q
        return o
    def order_el(w):
        k, u = 1, w
        while u != (1, 0): u = mul(u, w); k += 1
        return k
    base = [((x, 0), (rt[(x * x * x + a * x + b) % p], 0)) for x in range(p) if chi[(x * x * x + a * x + b) % p] >= 0]
    G = next(P for P in base if order_pt(P) == n)
    out = {}
    if tri:
        c = rt[(-3 * pow(n0, -1, p)) % p]; h = pow(2, -1, p)
        om = ((-h) % p, c * h % p)
        assert add(add(mul(om, om), om), (1, 0)) == (0, 0)
        phi = lambda P, w=om: None if P is None else (mul(w, P[0]), P[1])
        q = weil(G, phi(G), G, phi(G))
        out['norm one'] = mul(q, (q[0], -q[1] % p)) == (1, 0)
        out['order'] = order_el(q)
        pairs = [(index(1, n), index(1, n)) for _ in range(6)] + [(2, 3), (3, 1), (n // 3, 1), (1, n // 3)]
        out['bilinear'] = all(weil(pmul(i, G), phi(pmul(j, G)), G, phi(G)) == fpow(q, i * j) for i, j in pairs)
        K3 = pmul(n // 3, G)
        out['kernel is (0, +-1)'] = K3[0] == (0, 0) and fpow(q, n // 3) == (1, 0)
        om2 = mul(om, om)
        out['other root gives the inverse'] = mul(weil(G, phi(G, om2), G, phi(G)), q) == (1, 0)
    else:
        tw = []
        for x in range(p):
            v = (x * x * x + a * x + b) % p
            if chi[v] == -1: tw.append(((x, 0), (0, rt[v * pow(n0, -1, p) % p])))
        H = next(P for P in tw if order_pt(P) == n)
        w = weil(G, H, G, H)
        out['norm one'] = mul(w, (w[0], -w[1] % p)) == (1, 0)
        out['order'] = order_el(w)
        pairs = [(index(1, n), index(1, n)) for _ in range(6)] + [(2, 3), (n // 2, 1), (1, n // 2)]
        out['bilinear'] = all(weil(pmul(i, G), pmul(j, H), G, H) == fpow(w, i * j) for i, j in pairs)
        out['base with base is 1'] = all(weil(G, pmul(k, G), G, H) == (1, 0) for k in (2, 3, 5))
    return out


def curve_of(j, p):
    """(a, b) of a curve y² = x³ + ax + b with the invariant j on the shell p."""
    if j == 0: return 0, 1
    if j == 1728 % p: return 1, 0
    k = j * pow(1728 - j, -1, p) % p; return 3 * k % p, 2 * k % p


def curve_trace(p, a, b):
    """p + 1 less the number of base points of y² = x³ + ax + b; zero exactly on a supersingular curve, p ≥ 5."""
    chi = [-1] * p; chi[0] = 0
    for x in range(1, p): chi[x * x % p] = 1
    return -sum(chi[(x * x * x + a * x + b) % p] for x in range(p))
