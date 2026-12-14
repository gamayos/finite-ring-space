#!/usr/bin/env python3
"""Search for a congruence between the factorial sums of a shell and its class-number data (24-kurepa, Theorem 6.3,
row 24:F6). One run per class of l modulo 8.
Run: python3 congruence_search.py CLASS [FACTOR]   (CLASS = 3, 7, 1 or 5; shells used = FACTOR times the number of
monomials, default 1.35; the paper's runs use 1.35 for the classes 3 and 7 and 2.3 for the classes 1 and 5)

Quantities on the shell F_l, h = (l-1)/2, chi the quadratic character:
  u = h!                        (u^2 = 1 for l = 4m+3; u = iota, iota^2 = -1, for l = 4k+1)
  U, V                          the quarter sums (K = U + u V), which are formed without u
  A                             the alternating factorial sum
  L = K(h),  E = sum_{k<=h} (-1)^k/k!      (K = L - E)
  W1 = sum chi(k) k!,  W2 = sum chi(k!) k!,  W3 = sum chi(k!)
  l = 4m+3:  hm = the class number of Q(sqrt(-l)), from the half character sum;  bq = the Bernoulli number B_{(l+1)/2}
  l = 4k+1:  tau = t/2, om = w/2 for the fundamental unit (t + w sqrt l)/2;  hp = the class number of Q(sqrt l);
             bq = the Bernoulli number B_{(l-1)/2}
Monomials: {1, u} times every monomial of degree <= 2 in the other quantities.  A relation F + u G = 0 with G not
identically zero would give the class-number sign from the other quantities.
Shells used: the first primes above 1000 of the class; the next 50 primes of the class are fresh shells for the test.
Method: the residues of each monomial on the shells used are combined by the Chinese remainder theorem into one
integer (a number of this computation only: it stands for the list of the residues); exact lattice reduction
(python-flint); test on the fresh shells.
Certificate: with the relations found placed first, the Gram-Schmidt norms of the rest of the reduced basis are
computed in exact rationals; every integer combination of the monomials that vanishes on all the shells used and has
Euclidean norm below the least of them is an integer combination of the relations found. The run also checks that
the reduced vectors are a basis of the lattice: each lies in it, and their determinant is the determinant of the
lattice, 2^40 times the product of the shells used. The run writes its reduced vectors, the relations found first,
to congruence_basis_CLASS.json; the ledger file of the paper checks the certificate on them in integers.
The sign of a reduced vector depends on the version of the library. A change of sign changes neither the lattice
nor the bound, and the ledger file checks the vectors stored in the repository."""
import sys, itertools
from math import isqrt
from fractions import Fraction
from flint import fmpz_mat
cls = int(sys.argv[1])
def primes_in_class(lo, hi, c): return [q for q in range(lo, hi) if q % 8 == c and all(q % d for d in range(3, isqrt(q) + 1, 2))]
def bern(n, l):
    m = l * l
    return (sum(pow(k, n, m) for k in range(1, l)) % m) // l % l
def unit(l):
    s = isqrt(l); P, Q = 1, 2
    a = (P + s) // Q; P = a * Q - P; Q = (l - P * P) // Q
    P1, Q1 = P, Q; A, B = 1, 0
    while True:
        iq = pow(Q, l - 2, l)
        A, B = A * P * iq % l, (A + B * P) * iq % l
        a = (P + s) // Q; P = a * Q - P; Q = (l - P * P) // Q
        if (P, Q) == (P1, Q1): break
    return A, B
def classnumber(l):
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
def quantities(l):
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
        S = sum(chi[1:h + 1]); hm = S // (2 - chi[2]); assert hm * (2 - chi[2]) == S and u in (1, l - 1)
        assert u == (1 if ((hm + 1) // 2) % 2 == 0 else l - 1)             # Mordell
        q.update(hm=hm % l, bq=bern((l + 1) // 2, l))
    else:
        tau, om = unit(l); hp = classnumber(l)
        assert u * u % l == l - 1 and tau * tau % l == l - 1
        assert u == (tau if ((hp + 1) // 2) % 2 == 0 else l - tau)          # Chowla
        q.update(tau=tau, om=om, hp=hp % l, bq=bern((l - 1) // 2, l))
    return q
others = ["U", "V", "A", "L", "E", "W1", "W2", "W3"] + (["hm", "bq"] if cls % 4 == 3 else ["tau", "om", "hp", "bq"])
base = [()] + [m for d in (1, 2) for m in itertools.combinations_with_replacement(others, d)]
monos = [(0, m) for m in base] + [(1, m) for m in base]          # (power of u, monomial)
def mval(q, mono, l):
    r = q["u"] if mono[0] else 1
    for a in mono[1]: r = r * q[a] % l
    return r
factor = float(sys.argv[2]) if len(sys.argv) > 2 else 1.35
n = len(monos); ntrain = int(n * factor); ntest = 50
allp = primes_in_class(1000, 10 ** 6, cls)[:ntrain + ntest]; train, test = allp[:ntrain], allp[ntrain:]
qs = {l: quantities(l) for l in allp}
print(f"class {cls} mod 8: monomials {n}, shells used {len(train)} (largest {train[-1]}), fresh shells {len(test)}; Mordell or Chowla holds on all", flush=True)
Q = 1
for l in train: Q *= l
vec = []
for mono in monos:
    x = 0
    for l in train:
        Ml = Q // l; x = (x + mval(qs[l], mono, l) * Ml * pow(Ml % l, l - 2, l)) % Q
    vec.append(x)
W = 1 << 40
rows = [[(1 if j == i else 0) for j in range(n)] + [vec[i] * W] for i in range(n)] + [[0] * n + [Q * W]]
M = fmpz_mat(rows).lll()
basis = [[int(M[i, j]) for j in range(n + 1)] for i in range(M.nrows())]
in_lattice = all((row[n] - W * sum(c * x for c, x in zip(row[:n], vec))) % (Q * W) == 0 for row in basis)
det = abs(int(fmpz_mat(basis).det())) if len(basis) == n + 1 else 0
print(f"basis check: {len(basis)} reduced vectors, all in the lattice: {in_lattice}; determinant equal to 2^40 times the "
      f"product of the shells used: {det == Q * W}; last coordinate 0 on {sum(1 for r in basis if r[n] == 0)} of them")
def is_rel(row):
    return row[n] == 0 and any(row[:n]) and all(sum(ci * mval(qs[l], mono, l) for ci, mono in zip(row[:n], monos)) % l == 0 for l in test)
rel = [r for r in basis if is_rel(r)]; rest = [r for r in basis if not is_rel(r)]
def show(c):
    out = []
    for ci, mono in zip(c, monos):
        if ci: out.append(f"{ci:+d}*" + "*".join((["u"] if mono[0] else []) + list(mono[1]) or ["1"]))
    return " ".join(out)
print(f"relations found: {len(rel)}")
for r in rel: print("  ", show(r[:n]))
import json
with open(f"congruence_basis_{cls}.json", "w") as fh: json.dump({"cls": cls, "rho": len(rel), "order": rel + rest}, fh, separators=(",", ":"))
# exact Gram-Schmidt: relations first
order = rel + rest; gs = []; least = None
for i, b in enumerate(order):
    v = [Fraction(x) for x in b]
    for (w, ww) in gs:
        mu = sum(x * y for x, y in zip(v, w)) / ww
        if mu: v = [x - mu * y for x, y in zip(v, w)]
    vv = sum(x * x for x in v); gs.append((v, vv))
    if i >= len(rel): least = vv if least is None else min(least, vv)
print(f"certificate: least squared Gram-Schmidt norm beyond the relations = {float(least):.3e}; so no further combination of Euclidean norm below {isqrt(int(least))} vanishes on the shells used")
print(f"least squared Gram-Schmidt norm beyond the relations, integer part: {least.numerator // least.denominator}; "
      f"least Euclidean norm of a reduced vector beyond the relations, squared: {min(sum(x * x for x in r) for r in rest)}")
