"""frc.kurepa — the left factorial on a finite system (programme tier; 24-kurepa, 9 December 2026).

Kurepa's left factorial K(N) = 0! + 1! + ... + (N-1)! counts the laws of the parts of a system of N states, where a law
is a permutation of the states. The theme holds the exact arithmetic of "Kurepa's Hypothesis and the Limit of Arithmetic
Coherence": the residues of K(N), of N! and of the derangement numbers D_n; the cycles of a walk x -> x + s; the counts
of laws by enumeration; the vectors P and f on a prime shell, the Bell numbers and the truncated exponential; and the
bounded sentence that states "l does not divide K(l)" in an arithmetic frame.

Every function works on residues or on small integers. No function forms N! or K(N) as an integer above N = 82, the
last cardinality whose factorial is below the cardinality of the Carrier. Integers and the standard library only.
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
