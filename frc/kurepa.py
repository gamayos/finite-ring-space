"""frc.kurepa — the left factorial on a finite system (programme tier; 24-kurepa, 9 December 2026).

Kurepa's left factorial K(N) = 0! + 1! + ... + (N-1)! counts the laws of the parts of a system of N states, where a law
is a permutation of the states. The theme holds the exact arithmetic of "Kurepa's Hypothesis and the Limit of Arithmetic
Coherence": the residues of K(N), of N! and of the derangement numbers D_n; the cycles of a walk x -> x + s; the counts
of laws by enumeration; the vectors P and f on a prime shell, the Bell numbers and the truncated exponential; and the
bounded sentence that states "l does not divide K(l)" in an arithmetic frame; and the replay of the certificate of
the congruences of bounded degree (Theorem 6.3).

Every function but the replay works on residues or on small integers. No function forms N! or K(N) as an integer above
N = 82, the last cardinality whose factorial is below the cardinality of the Carrier. The replay computes determinants
of integer vectors as integers. Integers and the standard library only.
"""
import sys
from math import gcd, isqrt
from itertools import permutations

INTEGER_RANGE = 82          # N! and K(N) are below the cardinality of the Carrier for N <= 82: 82! < 10^123 < 83!


def primes_upto(n):
    """The primes up to n, by the sieve."""
    s = bytearray([1]) * (n + 1); s[0:2] = b"\0\0"
    for i in range(2, isqrt(n) + 1):
        if s[i]: s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


# ---- the residues of the three counts ------------------------------------------------------------------------------
def left_factorials(m, n):
    """[K(N) mod m for N = 0..n], by the walk of residues: K(N+1) = K(N) + N!."""
    out = [0]; f = 1 % m
    for k in range(n):
        out.append((out[-1] + f) % m); f = f * (k + 1) % m
    return out


def factorials(m, n):
    """[N! mod m for N = 0..n]."""
    out = [1 % m]
    for k in range(n): out.append(out[-1] * (k + 1) % m)
    return out


def derangements(m, n):
    """[D_i mod m for i = 0..n], by the recurrence D_i = i D_(i-1) + (-1)^i on residues."""
    D = [1 % m]
    for i in range(1, n + 1): D.append((i * D[-1] + (-1) ** i) % m)
    return D


def integers(n=INTEGER_RANGE):
    """(K, F): the integers K(N) and N! for N = 0..n, with n at most INTEGER_RANGE."""
    if n > INTEGER_RANGE: raise ValueError(f"N! exceeds the cardinality of the Carrier above N = {INTEGER_RANGE}")
    K, F = [0], [1]
    for k in range(n):
        K.append(K[-1] + F[-1]); F.append(F[-1] * (k + 1))
    return K, F


def derangement_number(n):
    """D_n as an integer, for a small n."""
    D = 1
    for i in range(1, n + 1): D = i * D + (-1) ** i
    return D


def half_coprime(m):
    """gcd(K(m)/2, m) = 1, read on the residue of K(m) modulo 2m."""
    r = left_factorials(2 * m, m)[m]
    return r % 2 == 0 and gcd(r // 2, m) == 1


def residues_K_A(p):
    """(K(p) mod p, A mod p), with A = sum over k < p of (-1)^k k!."""
    f = 1; K = 0; A = 0
    for k in range(p):
        K = (K + f) % p; A = (A + (f if k % 2 == 0 else -f)) % p; f = f * (k + 1) % p
    return K, A


# ---- walks and laws --------------------------------------------------------------------------------------------------
def walk_cycles(step, n):
    """The number of cycles of the walk x -> x + step on n states, by following every state."""
    seen = bytearray(n); c = 0
    for x in range(n):
        if not seen[x]:
            c += 1; y = x
            while not seen[y]: seen[y] = 1; y = (y + step) % n
    return c


def joint_cycles(a, b):
    """The number of cycles of (x, y) -> (x + 1, y + 1) on the a * b joint states of two cycles."""
    seen = set(); c = 0
    for x in range(a):
        for y in range(b):
            if (x, y) not in seen:
                c += 1; u, v = x, y
                while (u, v) not in seen: seen.add((u, v)); u, v = (u + 1) % a, (v + 1) % b
    return c


def cycle_through_origin(s):
    """The length of the cycle of the law s through the state 0."""
    x, L = s[0], 1
    while x != 0: x = s[x]; L += 1
    return L


def short_cycle_derangements(n):
    """The number of laws on n states with no fixed state that are not single cycles, by enumeration."""
    return sum(1 for s in permutations(range(n)) if all(s[i] != i for i in range(n)) and cycle_through_origin(s) < n)


def single_cycles(n):
    """The number of laws on n states that are single cycles, by enumeration."""
    return sum(1 for s in permutations(range(n)) if cycle_through_origin(s) == n)


# ---- a shell of odd prime cardinality --------------------------------------------------------------------------------
class Shell:
    """The residues of an odd prime l with the counts of the paper: fa[k] = k!, Kn[n] = K(n), D[n] = D_n, K = K(l)."""
    def __init__(self, l):
        self.l, self.h = l, (l - 1) // 2
        self.fa = factorials(l, l - 1)
        self.Kn = left_factorials(l, l)
        self.K = self.Kn[l]
        self.D = derangements(l, l - 1)

    def inv(self, x): return pow(x, self.l - 2, self.l)

    def f(self, a):
        """f(a) = sum over k < l of k! a^k."""
        return sum(self.fa[k] * pow(a, k, self.l) for k in range(self.l)) % self.l

    def exp(self, x):
        """The truncated exponential series: sum over k < l of x^k / k!."""
        return sum(pow(x, k, self.l) * self.inv(self.fa[k]) for k in range(self.l)) % self.l

    def A(self): return sum((-1) ** k * self.fa[k] for k in range(self.l)) % self.l

    def V(self): return sum(self.fa[2 * j - 1] * self.inv(j) for j in range(1, self.h + 1)) % self.l

    def P(self):
        """The vector with P(-1) = 1 and P(z - 1) = 1 + z P(z)."""
        l = self.l; Pv = [0] * l; Pv[l - 1] = 1
        for n in range(1, l): Pv[(-n - 1) % l] = (1 - n * Pv[(-n) % l]) % l
        return Pv

    def mirror(self):
        """(u, s, U, Vq): u = h!, s = (-1)^(h+1), and the two parts of K = U + u Vq that do not contain u."""
        l, h = self.l, self.h
        u = self.fa[h]; s = (-1) ** (h + 1); m = h // 2; c = h - m
        G = lambda j, x: (x - (-1) ** j * self.inv(x)) % l
        U = sum(G(j, self.fa[j]) for j in range(c)) % l
        d = [(-2) % l]
        for j in range(m): d.append(-2 * d[-1] * self.inv(2 * j + 3) % l)
        Vq = (1 + sum(G(j, d[j]) for j in range(m))) % l
        return u, s, U, Vq

    def chi(self, x):
        """The quadratic character in Euler's form."""
        return 1 if pow(x, self.h, self.l) == 1 else -1


def bell(n, l):
    """[B_0, ..., B_n] modulo l, by the Bell triangle."""
    row = [1]; B = [1]
    for _ in range(n):
        new = [row[-1]]
        for x in row: new.append((new[-1] + x) % l)
        row = new; B.append(row[0])
    return B


# ---- the bounded sentence of an arithmetic frame ---------------------------------------------------------------------
# Terms: variables (de Bruijn), 0, 1, sum, product. Formulas: =, <, not, and, and the bounded quantifier "for every
# x <= t". In the frame of N states a term whose value reaches N is undefined, an atom with an undefined term is false,
# and a quantifier with an undefined bound is false.
ZERO, ONE = ("zero",), ("one",)


def numeral(n):
    t = ZERO
    for _ in range(n): t = ("add", t, ONE)
    return t


def step_condition(m, n):
    """One step of the walk modulo l = m + 1, with its quotients; the context s', f', e, c, s, f is the variables 0..5."""
    L = numeral(m + 1)
    return ("and", ("eq", ("mul", numeral(n + 1), ("var", 5)), ("add", ("mul", ("var", 3), L), ("var", 1))),
                   ("eq", ("add", ("var", 4), ("var", 5)), ("add", ("mul", ("var", 2), L), ("var", 0))))


def walk_formula(m, r, n):
    if r == 0: return ("not", ("eq", ("var", 0), ZERO))
    body = ("not", ("and", step_condition(m, n), ("not", walk_formula(m, r - 1, n + 1))))
    return ("all", numeral(m), ("all", ONE, ("all", numeral(m), ("all", numeral(m), body))))


def sentence(m):
    """The sentence of l = m + 1: the walk of the residues of k! and K(k) modulo l ends, after l steps, off zero."""
    start = ("and", ("eq", ("var", 1), ONE), ("eq", ("var", 0), ZERO))
    return ("all", ONE, ("all", ZERO, ("not", ("and", start, ("not", walk_formula(m, m + 1, 0))))))


class Frame:
    """The arithmetic frame of N states (N = None: the integers); top records the largest term evaluated."""
    def __init__(self, N): self.N, self.top = N, 0

    def term(self, env, t):
        k = t[0]
        if k == "var": v = env[t[1]]
        elif k == "zero": v = 0
        elif k == "one": v = 1
        else:
            a, b = self.term(env, t[1]), self.term(env, t[2])
            if a is None or b is None: return None
            v = a + b if k == "add" else a * b
        self.top = max(self.top, v)
        return v if self.N is None or v < self.N else None

    def holds(self, env, f):
        k = f[0]
        if k in ("eq", "lt"):
            a, b = self.term(env, f[1]), self.term(env, f[2])
            return a is not None and b is not None and (a == b if k == "eq" else a < b)
        if k == "not": return not self.holds(env, f[1])
        if k == "and": return self.holds(env, f[1]) and self.holds(env, f[2])
        b = self.term(env, f[1])
        return b is not None and all(self.holds((x,) + env, f[2]) for x in range(b + 1))


def sentence_value(l, N=None):
    """(the value of the sentence of l in the frame of N states, the largest term evaluated)."""
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
    F = Frame(N); v = F.holds((0,) * 6, sentence(l - 1))
    return v, F.top


# "the variable 0 is prime": 1 < n, and no d and e up to n have d e = n with d not 1 and d not n (the core's FRC.Logic.prime 0)
PRIME = ("and", ("lt", ONE, ("var", 0)),
         ("all", ("var", 0), ("all", ("var", 1),
          ("not", ("and", ("eq", ("mul", ("var", 1), ("var", 0)), ("var", 2)),
                   ("and", ("not", ("eq", ("var", 1), ONE)), ("not", ("eq", ("var", 1), ("var", 2)))))))))


def prime_value(n, N=None):
    """(the value of the sentence "n is prime" in the frame of N states, the largest term evaluated)."""
    F = Frame(N); v = F.holds((n,), PRIME)
    return v, F.top


def prime_residues(p):
    """The prime residues of a Subject of p states: the residues n of its window, n^2 < p, at which the frame of p
    states holds the sentence "n is prime"."""
    return [n for n in range(1, p) if n * n < p and prime_value(n, p)[0]]


def walk_terms(l):
    """The walk of the sentence of l with its quotients: (the last residue of K, the largest term)."""
    f, s, top = 1 % l, 0, 0
    for n in range(l):
        c, f2 = divmod((n + 1) * f, l); e, s2 = divmod(s + f, l)
        top = max(top, (n + 1) * f, c * l + f2, s + f, e * l + s2)
        f, s = f2, s2
    return s, top


# ---- the arithmetic of the largest coherent count, on a model --------------------------------------------------------
def first_failure_model(failures, bound):
    """A model of the range: `failures` is a set of odd primes that divide their own left factorial in the model. Returns
    (the first failure, the coherent counts below `bound`): an odd prime is coherent when no failure is at most it."""
    ps = [q for q in primes_upto(bound) if q > 2]
    first = min(failures)
    return first, [q for q in ps if all(f > q for f in failures)]


# ---- the certificate of the congruences of bounded degree (24:F6; Theorem 6.3 of the paper) --------------------------------
# class of l modulo 8: (shells used, relations found, bound), Table 2 of the paper
CERTIFICATE = {3: (178, 42, 885149), 7: (178, 42, 1119464), 1: (418, 30, 35681), 5: (418, 30, 7469)}


def primes_in_class(lo, hi, c):
    """The primes q with lo <= q < hi and q = c modulo 8."""
    return [q for q in range(lo, hi) if q % 8 == c and all(q % d for d in range(3, isqrt(q) + 1, 2))]


def bernoulli_residue(n, l):
    """The residue of the Bernoulli number B_n on the shell of l states, from the power sum modulo l^2."""
    m = l * l
    return (sum(pow(k, n, m) for k in range(1, l)) % m) // l % l


def unit_residues(l):
    """The residues t/2 and w/2 on a shell l = 4k + 1, for the least solution of t^2 - l w^2 = -4, from the period of
    the reduced forms of discriminant l. No integer above l is formed: the two numbers are carried as residues."""
    s = isqrt(l); P, Q = 1, 2
    a = (P + s) // Q; P = a * Q - P; Q = (l - P * P) // Q
    P1, Q1 = P, Q; A, B = 1, 0
    while True:
        iq = pow(Q, l - 2, l)
        A, B = A * P * iq % l, (A + B * P) * iq % l
        a = (P + s) // Q; P = a * Q - P; Q = (l - P * P) // Q
        if (P, Q) == (P1, Q1): break
    return A, B


def class_number_of_periods(l):
    """The class number on a shell l = 4k + 1: the number of periods of the reduced forms of discriminant l."""
    s = isqrt(l); red = set()
    for P in range(1, s + 1, 2):
        for Q in range(2, 2 * s + 2, 2):
            if (l - P * P) % (2 * Q) == 0 and s - P < Q <= s + P: red.add((P, Q))
    seen = set(); cycles = 0
    for x in red:
        if x in seen: continue
        cycles += 1; P, Q = x
        while (P, Q) not in seen:
            seen.add((P, Q)); a = (P + s) // Q; P = a * Q - P; Q = (l - P * P) // Q
    return cycles


def class_quantities(l):
    """The quantities of Theorem 6.3 on the shell of l states, as residues: u = h!, the quarter sums U and V
    (K = U + u V), A, L = K(h), E, W1, W2, W3, and the class-number data of the class of l. On l = 4m + 3: hm, the class
    number from the half sum of the quadratic character, and bq, the Bernoulli number B_(h+1). On l = 4k + 1: tau = t/2,
    om = w/2, hp, the class number, and bq, the Bernoulli number B_h. The sign of u is checked against the class number."""
    h = (l - 1) // 2; m = h // 2; c = h - m
    f = [1] * l
    for k in range(1, l): f[k] = f[k - 1] * k % l
    inv = lambda x: pow(x % l, l - 2, l)
    chi = [-1] * l; chi[0] = 0
    for k in range(1, h + 1): chi[k * k % l] = 1
    u = f[h]
    K = sum(f) % l; A = sum(f[k] if k % 2 == 0 else -f[k] for k in range(l)) % l
    U = (sum(f[:c]) + sum(f[l - c:])) % l
    V = (K - U) * inv(u) % l
    L = sum(f[:h]) % l; E = (L - K) % l
    W1 = sum(chi[k] * f[k] for k in range(l)) % l
    cf = 1; W2 = 0; W3 = 0
    for k in range(l):
        if k: cf *= chi[k]
        W2 += cf * f[k]; W3 += cf
    q = dict(u=u, U=U, V=V, A=A, L=L, E=E, W1=W1, W2=W2 % l, W3=W3 % l)
    if l % 4 == 3:
        S = sum(chi[1:h + 1]); hm = S // (2 - chi[2])
        if hm * (2 - chi[2]) != S or u != (1 if ((hm + 1) // 2) % 2 == 0 else l - 1): raise ValueError(f"shell {l}: the sign of u")
        q.update(hm=hm % l, bq=bernoulli_residue((l + 1) // 2, l))
    else:
        tau, om = unit_residues(l); hp = class_number_of_periods(l)
        if tau * tau % l != l - 1 or u != (tau if ((hp + 1) // 2) % 2 == 0 else l - tau): raise ValueError(f"shell {l}: the sign of u")
        q.update(tau=tau, om=om, hp=hp % l, bq=bernoulli_residue((l - 1) // 2, l))
    return q


def certificate_monomials(c):
    """The monomials of Theorem 6.3 in the class c: 1 or u times a monomial of degree at most 2 in the other quantities.
    A monomial is (the power of u, the tuple of the names)."""
    others = ["U", "V", "A", "L", "E", "W1", "W2", "W3"] + (["hm", "bq"] if c % 4 == 3 else ["tau", "om", "hp", "bq"])
    base = [()]
    for d in (1, 2): base += _multisets(others, d)
    return [(0, m) for m in base] + [(1, m) for m in base]


def _multisets(names, d):
    if d == 0: return [()]
    return [(names[i],) + rest for i in range(len(names)) for rest in _multisets(names[i:], d - 1)]


def reduce_by_known_relations(poly, c):
    """Reduce an integer polynomial {monomial: coefficient} by the known relations of the class c, each used as a rule on
    its leading monomial: u^2 -> s, L -> U + E + u V, and hm -> -2 bq (classes 3, 7) or tau^2 -> -1, hp om -> tau bq
    (classes 1, 5). A monomial is a sorted tuple of names. Every step subtracts an integer multiple of one relation, so a
    polynomial that reduces to nothing is a consequence of the known relations with integer coefficients."""
    s = 1 if c % 4 == 3 else -1
    def rewrite(mono):
        m = list(mono)
        if "L" in m:
            m.remove("L"); return [(1, m + ["U"]), (1, m + ["E"]), (1, m + ["u", "V"])]
        if m.count("u") >= 2:
            m.remove("u"); m.remove("u"); return [(s, m)]
        if c % 4 == 3 and "hm" in m:
            m.remove("hm"); return [(-2, m + ["bq"])]
        if c % 4 == 1 and m.count("tau") >= 2:
            m.remove("tau"); m.remove("tau"); return [(-1, m)]
        if c % 4 == 1 and "hp" in m and "om" in m:
            m.remove("hp"); m.remove("om"); return [(1, m + ["tau", "bq"])]
        return None
    poly = {tuple(sorted(k)): v for k, v in poly.items() if v}
    while True:
        for mono, coef in poly.items():
            r = rewrite(mono)
            if r is not None: break
        else: return poly
        del poly[mono]
        for k, m in r:
            key = tuple(sorted(m)); poly[key] = poly.get(key, 0) + coef * k
            if poly[key] == 0: del poly[key]


def certificate_vectors(c):
    """The reduced vectors of the published program for the class c (docs/24-kurepa/congruence_search.py), with the
    relations found first: (the number of relations found, the vectors)."""
    import json, os
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "kurepa", f"congruence_basis_{c}.json")
    with open(path, encoding="utf-8") as fh: d = json.load(fh)
    return d["rho"], d["order"]


def replay_certificate(c):
    """Replay the certificate of Theorem 6.3 in the class c, in integers. The vectors b_0, ..., b_n have n + 1
    coordinates: the coefficients of the n monomials and one last coordinate. Returns a dict:
      shells         the shells used: the first primes of the class above 1000
      in_lattice     every vector lies in the lattice, checked shell by shell: the last coordinate is 2^40 t, and t is
                     the sum of the coefficients times the residues of the monomials, modulo the shell
      relations      the number of relations found; they stand first, with last coordinate 0
      in_ideal       every relation found reduces to nothing by the known relations
      generate       the vectors generate the lattice: the last leading minor of their Gram matrix is divisible by 2^80
                     and then by the square of each shell in turn, with quotient 1
      dual           for each k beyond the relations found, an integer vector w_k has product 0 with every earlier vector
                     and a positive product N_k with b_k
      least          the least integer part of N_k^2 / (w_k . w_k) over these k
      bound          the largest integer whose square is at most `least`
    By the bound on a short vector (FRC.Kurepa.short_vector_bound) an integer combination of the vectors with a nonzero
    coefficient beyond the relations found has squared norm at least `least`. The vectors w_k come from a fraction-free
    elimination on the Gram matrix; the check of their products is made on the vectors themselves. No rational number is
    formed. The product of the shells is not formed: the last leading minor is divided by the square of each shell in turn."""
    nshell, _, _ = CERTIFICATE[c]
    shells = primes_in_class(1000, 10 ** 6, c)[:nshell]
    monos = certificate_monomials(c); n = len(monos); m = n + 1
    rho, order = certificate_vectors(c)
    def value(q, mono, l):
        r = q["u"] if mono[0] else 1
        for x in mono[1]: r = r * q[x] % l
        return r
    res = {}
    for l in shells:
        q = class_quantities(l); res[l] = [value(q, mono, l) for mono in monos]
    in_lattice = len(order) == m and all(len(row) == m and row[n] % (1 << 40) == 0 and
        all((row[n] >> 40) % l == sum(ci * x for ci, x in zip(row, res[l])) % l for l in shells) for row in order)
    first = all(row[n] == 0 and any(row) for row in order[:rho])
    in_ideal = True
    for row in order[:rho]:
        poly = {}
        for ci, (pu, names) in zip(row, monos):
            if ci: poly[tuple(sorted(("u",) * pu + names))] = ci
        in_ideal = in_ideal and not reduce_by_known_relations(poly, c)
    # the fraction-free elimination: G on its upper triangle; row i of the multipliers is Lr[i] + [Ld[i]] on b_0..b_k, b_i
    G = [[sum(x * y for x, y in zip(order[i], order[j])) if j >= i else 0 for j in range(m)] for i in range(m)]
    Lr = [[] for _ in range(m)]; Ld = [1] * m
    prev = 1; last = 0; dual = True; least = None
    for k in range(m):
        pk = G[k][k]; rk = G[k]; Lk = Lr[k]; dk = Ld[k]; last = pk
        if pk <= 0: return dict(shells=shells, in_lattice=in_lattice, relations=rho, in_ideal=in_ideal, generate=False, dual=False, least=0, bound=0)
        if k >= rho:
            w = [sum(Lk[j] * order[j][i] for j in range(k)) + dk * order[k][i] for i in range(m)]
            N = sum(x * y for x, y in zip(w, order[k])); ww = sum(x * x for x in w)
            dual = dual and N > 0 and all(sum(x * y for x, y in zip(w, order[j])) == 0 for j in range(k))
            q = N * N // ww; least = q if least is None else min(least, q)
        for i in range(k + 1, m):
            f = rk[i]; ri = G[i]
            for j in range(i, m): ri[j] = (ri[j] * pk - f * rk[j]) // prev
            Lr[i] = [(x * pk - f * y) // prev for x, y in zip(Lr[i], Lk)] + [-f * dk // prev]
            Ld[i] = Ld[i] * pk // prev
        prev = pk
    x = last; generate = x % (1 << 80) == 0; x >>= 80
    for l in shells:
        generate = generate and x % (l * l) == 0; x //= l * l
    generate = generate and x == 1
    return dict(shells=shells, in_lattice=in_lattice and first, relations=rho, in_ideal=in_ideal, generate=generate, dual=dual,
                least=least, bound=isqrt(least))
