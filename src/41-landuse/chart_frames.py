"""chart_frames.py -- T34 of the 41-landuse blueprint (decision D5-a of 1 December 2026): the frame data of a ring digit are a chart.
Exact, integers only. A ring level of the register has L = 10 sectors (D-9 of 11 December 2026; twelve under D4), the cycle
C_10 = <25> in F_41^x of the smallest laboratory Subject whose unit cycle holds a ten-cycle (C_12 = F_13^x under D4). 9-system (row F4, a chart is an eigenfunction) counts the charts of a cycle of L states in the shell F_p: the injective maps
psi with psi(f(x)) = lambda psi(x) are x_j -> a lambda^j with a a unit and lambda of order L, (p - 1) phi(L) of them.  A chart reads
the sector of index j as the unit a lambda^j; the sector index is recovered as the discrete logarithm of the label to the base lambda.
The seriation of the ring fixes the cyclic ORDER of the sectors (adjacent sectors are adjacent contents, the Robinson property, P2)
and leaves the origin and the orientation free: the dihedral group D_L of order 2L.  In F4's terms the multiplier of a chart is the
step from one state to the next; the register's digit convention (a step of one digit is a step to an adjacent content) fixes that
step as the adjacency generator lambda_0 up to inversion.  Claim (exact): the charts whose multiplier is lambda_0 or lambda_0^{-1}
-- the Robinson-compatible charts -- number 2(p - 1) of the (p - 1) phi(L); on each of the (p - 1)/L cosets of labels they are the
dihedral orbit of order 2L (origin x orientation), and the frame data of a ring digit are one element of it.  The other charts
(multiplier lambda_0^k, gcd(k, L) = 1, k != +-1) are the skip orderings: the label of sector j + 1 is the label of sector j times
lambda_0^k, so adjacent labels are k sectors apart in content.  On the Subject 13 with L = 12 there is one coset: 24 of 48, the skip
multipliers 6 = 2^5 and 11 = 2^7.  Verified below by enumeration for (12, 13) and for every (L, p) with L | p - 1, 3 <= L < p <= 61.
Output: the counts, the 80 compatible charts of (10, 41) on their four cosets and the 24 of (12, 13), with their (origin, orientation)."""
from math import gcd

def units(p): return [a for a in range(1, p)]
def order(l, p):
    k, x = 1, l % p
    while x != 1: x = x * l % p; k += 1
    return k
def phi(n): return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)

def charts(L, p):
    """All (a, lambda) with a a unit and lambda of order L: the chart j -> a lambda^j mod p."""
    return [(a, l) for a in units(p) for l in units(p) if order(l, p) == L]

def label_order(a, l, L, p):
    """The sector index j as read from the label a lambda^j: the list of labels in sector order."""
    return [a * pow(l, j, p) % p for j in range(L)]

def robinson_compatible(a, l, l0, L, p):
    """The chart's multiplier is the adjacency step or its inverse: consecutive sector labels differ by the factor lambda_0^{+-1}.
    Equivalently, read on the cycle of its own coset a <lambda_0>, the chart visits the sectors in cyclic order up to origin and
    reflection (the induced permutation of Z/L is j -> c +- j)."""
    pos = {a * pow(l0, j, p) % p: j for j in range(L)}   # the discrete logarithm to the base lambda_0 on the chart's coset
    perm = [pos[x] for x in label_order(a, l, L, p)]       # sector j is read at position perm[j] of the coset cycle
    c, s = perm[0], (perm[1] - perm[0]) % L
    return s in (1, L - 1) and all(perm[j] == (c + s * j) % L for j in range(L))

def verify(L, p, verbose=False):
    C = charts(L, p); assert len(C) == (p - 1) * phi(L), (L, p, len(C))
    g = min(a for a in units(p) if order(a, p) == p - 1)   # the frame's generator g, the smallest primitive root (2 for p = 13, 6 for p = 41)
    l0 = pow(g, (p - 1) // L, p)                            # the adjacency step lambda_0 = g^((p-1)/L) (2 for (12, 13), 25 for (10, 41), as in ChartFrames41.lean); the counts do not depend on the choice
    good = [(a, l) for a, l in C if robinson_compatible(a, l, l0, L, p)]
    gens = sorted({l for a, l in good})
    assert len(good) == 2 * (p - 1), (L, p, len(good))
    assert gens == sorted({l0, pow(l0, p - 2, p)}), (L, p, gens)          # lambda_0 and its inverse, and no other multiplier
    cos = {pow(l0, j, p) for j in range(L)}
    one_coset = [(a, l) for a, l in good if a in cos]; assert len(one_coset) == 2 * L
    if verbose:
        print(f"(L, p) = ({L}, {p}): charts (p-1) phi(L) = {len(C)}; Robinson-compatible 2(p-1) = {len(good)}, on one coset 2L = {len(one_coset)}; multipliers {gens} (lambda_0 = {l0}, inverse {pow(l0, p-2, p)}); cosets (p-1)/L = {(p-1)//L}")
        print("  the charts (a, lambda) of the coset of 1 with (origin j0 = log_lambda0 a, orientation):")
        pos = {pow(l0, j, p): j for j in range(L)}
        for a, l in one_coset: print(f"    a={a:2d} lambda={l:2d}  origin {pos[a]:2d}  orientation {'+' if l == l0 else '-'}")
        skip = sorted({l for a, l in C} - set(gens)); print(f"  skip multipliers {skip} = lambda_0^k for k in {[ [k for k in range(L) if pow(l0,k,p)==s][0] for s in skip]}: adjacent labels are k sectors apart in content")
    return len(C), len(good), len(one_coset)

if __name__ == '__main__':
    verify(10, 41, verbose=True)   # the decimal laboratory pair (D-9); ChartFrames41.lean decides it in the field itself
    verify(12, 13, verbose=True)
    checked = 0
    for p in [q for q in range(5, 62) if all(q % d for d in range(2, int(q**0.5) + 1))]:
        for L in range(3, p):
            if (p - 1) % L == 0: verify(L, p); checked += 1
    print(f"verified on {checked} pairs (L, p) with L | p - 1, 3 <= L < p <= 61: charts (p-1) phi(L); Robinson-compatible 2(p-1), with multiplier lambda_0 or its inverse and no other; 2L on each coset")
