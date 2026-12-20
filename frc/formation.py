"""frc.formation — formation universes, traces and bounded certificates (the logic theme; 29-finitism, 9 October 2026).

The python side of `lean/FrcCore/Theme/Formation.lean` and `Theme/SecondOrder.lean`: a universe of formations is a finite
set of objects 0, …, size − 1 with a formation image of each (None where the act fails); a trace is what a completed check
reads, t mentioned objects and the formation atoms it asserts among them; a check passes in a universe under a reading of
its objects. The constructions of 29-finitism: the minimal realization (Theorem idleness), padding (Corollary symmetry),
the disjoint double and its swap (Lemma boundary), the buffer frame (Proposition horizon), induction from the least
element (Lemma innocence), the record count of a bounded agent (Definition agent), and the full second-order theory of a
finite structure decided by exhaustive evaluation (Corollary determinacy). Since 11 December 2026 also the python side
of `Theme/Operations.lean` and `Theme/Derivation.lean`: universes of operations of finite arity, terms as their objects, the conditions that a
table of arrows certifies, and derivations as formation tables. Exact, the standard library only (gate G09).

    A universe is (size, form), form a list of length size with entries in range(size) or None.
    A trace is (t, atom), atom a t × t table of booleans: atom[i][j] reads "the formation image of i is j".

    passes(T, U, e)              the check of trace T passes in U under the reading e (a list of t objects): Lean `Passes`
    minimal(T)                   the minimal realization, exactly the trace's objects: Lean `minimal`
    pad(U, k)                    k fresh objects appended, formation failing at each: Lean `pad`
    double(U), swap(U, x)        the disjoint double and the swap of its copies: Lean `double`, `swap`
    count_invariant(U, D)        the number of satisfiers of a condition D (a list over the double) : Lean `count`
    buffer(sigma, D), chain(sigma, D, s, k)   the buffer frame and the chain from seed s: Lean `buffer`, `chain`
    cycle(M)                     the cycle of M formations, every object formed: Lean `cycle`
    presented(U, held, r)        the universe of the presented objects, read through the chosen records: Lean `presented`
    spur(D)                      the chain of depth D with one further object that no arrow touches: Lean `spur`
    isolated(U), iso_or_datum(U, a)   the isolated objects and the satisfiers of the description of Lemma boundary (iv)
    least_below(P, n), finite_induction_holds(P)   the least element and the induction schema on [0, n)
    stages(U, z, n), good(st, m), license_up_to(st, n)   the stages from a seed and the license up to a length: Lean
                                 `stage`, `Good`, `LicenseUpTo`
    records(s, K)                Σ_{i≤K} s^i, the strings of length at most K: Lean `records`
    record(T)                    the atom table as a list of t² booleans: Lean `record`
    certificate(T, refs)         the table and one reference for each name: Lean `certificate`
    passes_ops, minimal_ops, pad_ops, presented_ops   the same for operations of finite arity: Lean `Derivation.Passes` …
    unary_ops(U), unary_table(T) the unary model as the case of one operation of one argument: Lean `unary_iff`
    free, substitute, instance, subterms, term_table, term_universe   terms as objects of a universe of operations
    TableConditions              position in the chain of variables, instance of a schema, freedom of a variable, substitution
    valid_certificate, certificate_of, lines_derivable, random_derivation   derivations as formation tables: Lean `Valid`, `Prov`
    random_universe(rng, n), random_passed_trace(rng, U)   test data
    sval2(M, env, senv, renv, phi)   second-order exhaustive evaluation over a finite structure: Lean `sval2`
    sval2_table(M, phi)          the same sentence decided a second way, by tables of satisfying assignments
"""
from itertools import product

from frc.logic import fval


# ---- universes and traces ------------------------------------------------------------------------------------------------

def closed(U):
    """Every formation image is an object of the universe (Lean `Universe.Closed`)."""
    size, form = U
    return len(form) == size and all(f is None or 0 <= f < size for f in form)


def passes(T, U, e):
    """The three clauses of Lean `Passes`: e reads the t objects into U, injectively, and every asserted atom holds."""
    t, atom = T
    size, form = U
    return (all(0 <= e[i] < size for i in range(t)) and len(set(e[:t])) == t
            and all(form[e[i]] == e[j] for i in range(t) for j in range(t) if atom[i][j]))


def minimal(T):
    """The minimal realization: the trace's objects, each formed to the least object the trace asserts for it."""
    t, atom = T
    return t, [next((j for j in range(t) if atom[i][j]), None) for i in range(t)]


def pad(U, k):
    """U with k fresh objects, formation failing at each."""
    size, form = U
    return size + k, list(form) + [None] * k


def double(U):
    """The disjoint double U ⊔ U: objects x < size the first copy, size + x the second, each formed inside its copy."""
    size, form = U
    return 2 * size, list(form) + [None if f is None else size + f for f in form]


def swap(U, x):
    """The swap of the two copies of the double."""
    size = U[0]
    return size + x if x < size else x - size


def is_automorphism(U, sigma):
    """sigma (a list over the objects of U) commutes with formation and is a bijection."""
    size, form = U
    if sorted(sigma) != list(range(size)): return False
    return all((form[sigma[x]] is None and form[x] is None) or
               (form[x] is not None and form[sigma[x]] == sigma[form[x]]) for x in range(size))


def count_invariant(U, D):
    """The number of satisfiers of the condition D (a list of booleans over the objects of U)."""
    return sum(1 for x in range(U[0]) if D[x])


def swap_invariant(U, D):
    """D is invariant under the swap of the double U."""
    return all(D[swap((U[0] // 2, None), x)] == D[x] for x in range(U[0]))


# ---- the buffer frame ------------------------------------------------------------------------------------------------------

def buffer(sigma, D):
    """sigma seeds, each the root of a chain of D formations; object s (D + 1) + k is seed s at level k ≤ D."""
    M = sigma * (D + 1)
    return M, [x + 1 if x % (D + 1) < D else None for x in range(M)]


def chain(sigma, D, s, k):
    """k acts of formation from seed s in the buffer frame: the object reached, or None past the top."""
    _, form = buffer(sigma, D)
    x = s * (D + 1)
    for _ in range(k):
        if x is None: return None
        x = form[x]
    return x


def reachable(U, seeds, r):
    """The objects reachable from the seeds by at most r formation acts."""
    _, form = U
    reach = set(seeds)
    for _ in range(r):
        reach |= {form[x] for x in reach if form[x] is not None}
    return reach


def cycle(M):
    """The cycle of M formations as a universe: x -> x + 1 mod M, every object formed (Lean `cycle`)."""
    return M, [(x + 1) % M for x in range(M)]


def presented(U, held, r):
    """The universe of the presented objects of an agent of r records (Lean `presented`): the record i presents the
    object held[i], and the records from len(held) on are unused. Two records may present one object. The chosen
    record of an object is the first record that presents it, and every reading goes through the chosen records. The
    chosen record of x is formed to the chosen record of the formation image of x exactly when that image is
    presented. Every other record has no arrow."""
    _, form = U
    return r, [held.index(form[x]) if held.index(x) == i and form[x] in held else None
               for i, x in enumerate(held)] + [None] * (r - len(held))


def spur(D):
    """The chain of depth D from object 0, with one further object D + 1 that no arrow touches (Lean `spur`)."""
    return D + 2, [x + 1 if x < D else None for x in range(D + 2)]


def isolated(U):
    """The objects of U that have no formation image and are the image of no object (Lean `isoB`)."""
    size, form = U
    return [x for x in range(size) if form[x] is None and x not in form]


def iso_or_datum(U, a):
    """The satisfiers in U of the description "the isolated object, if there is exactly one, and otherwise the datum a",
    found by evaluating the description at every object (Lean `isoOrDatum`)."""
    iso = isolated(U)
    return [x for x in range(U[0]) if (len(iso) == 1 and x in iso) or (len(iso) != 1 and x == a)]


# ---- the least element and induction ---------------------------------------------------------------------------------------

def least_below(P, n):
    """The least x < n with P[x], or None (Lean `leastBelow`)."""
    return next((x for x in range(n) if P[x]), None)


def finite_induction_holds(P):
    """The induction schema on [0, n) for the property P (a list of n booleans): P[0] and closure under successor below n
    give P everywhere; checked by the least counterexample (Lean `finite_induction`)."""
    n = len(P)
    hyp = n == 0 or (P[0] and all((not P[x]) or P[x + 1] for x in range(n - 1)))
    if not hyp: return True                                   # the schema asserts nothing
    bad = least_below([not p for p in P], n)
    return bad is None


def stages(U, z, n):
    """The stages 0, …, n from the seed z: stage k + 1 is the formation image of stage k, None once an act has failed
    (Lean `stage`)."""
    out = [z]
    for _ in range(n):
        x = out[-1]
        out.append(None if x is None else U[1][x])
    return out


def good(st, m):
    """The stages 0, …, m exist and are pairwise distinct (Lean `Good`)."""
    s = st[:m + 1]
    return all(x is not None for x in s) and len(set(s)) == len(s)


def license_up_to(st, n):
    """The license up to the length n: each run of at most n pairwise distinct stages admits a further stage, distinct from
    each of them (Lean `LicenseUpTo`). The list st holds the stages 0, …, n at least."""
    for m in range(n):
        if good(st, m):
            nxt = st[m + 1]
            if nxt is None or nxt in st[:m + 1]:
                return False
    return True


# ---- records -------------------------------------------------------------------------------------------------------------------

def records(s, K):
    """The strings of length at most K over s letters: Σ_{i≤K} s^i (Lean `records`)."""
    return sum(s ** i for i in range(K + 1))


def record(T):
    """The atom table of a trace, row by row: a record of t² symbols (Lean `record`)."""
    t, atom = T
    return [bool(atom[i][j]) for i in range(t) for j in range(t)]


def certificate(T, refs):
    """The certificate of a check that stands alone (Lean `certificate`): the atom table, then one reference, a list
    of booleans, for each of the t names."""
    return record(T) + [b for r in refs[:T[0]] for b in r]


# ---- test data -----------------------------------------------------------------------------------------------------------------

def random_universe(rng, n):
    """n objects with a random formation image each, or none."""
    return n, [rng.choice([None] + list(range(n))) for _ in range(n)]


def random_passed_trace(rng, U):
    """A trace and a reading under which it passes in U: t distinct objects and some of the formations among them."""
    size, form = U
    t = rng.randrange(1, size + 1)
    e = rng.sample(range(size), t)
    atom = [[(form[e[i]] == e[j]) and rng.randrange(2) == 0 for j in range(t)] for i in range(t)]
    return (t, atom), e


# ---- the full second-order theory of a finite structure -----------------------------------------------------------------------

def mem_bit(n, x):
    """Bit x of the code n: whether element x belongs to the subset coded by n (Lean `memBit`)."""
    return n // 2 ** x % 2 == 1


def tuple_index(m, xs):
    """The code of a tuple in base m: x0 + m x1 + m² x2 + … (Lean `tupleIndex`)."""
    idx = 0
    for x in reversed(xs): idx = x + m * idx
    return idx


def sval2(M, env, senv, renv, phi):
    """Exhaustive second-order evaluation (Lean `sval2`): env, senv, renv are tuples (variable 0 first) of element values,
    subset codes and relation codes. Formulas: ("rel", r, (i, …)), ("eq", i, j), ("setmem", k, i), ("relapp", k, (i, …)),
    ("neg", φ), ("conj", φ, ψ), ("all", φ), ("allset", φ), ("allrel", a, φ)."""
    m, rel = M
    t = phi[0]
    if t == "rel": return rel(phi[1], tuple(env[i] for i in phi[2]))
    if t == "eq": return env[phi[1]] == env[phi[2]]
    if t == "setmem": return mem_bit(senv[phi[1]], env[phi[2]])
    if t == "relapp": return mem_bit(renv[phi[1]], tuple_index(m, [env[i] for i in phi[2]]))
    if t == "neg": return not sval2(M, env, senv, renv, phi[1])
    if t == "conj": return sval2(M, env, senv, renv, phi[1]) and sval2(M, env, senv, renv, phi[2])
    if t == "all": return all(sval2(M, (x,) + tuple(env), senv, renv, phi[1]) for x in range(m))
    if t == "allset": return all(sval2(M, env, (S,) + tuple(senv), renv, phi[1]) for S in range(2 ** m))
    if t == "allrel": return all(sval2(M, env, senv, (R,) + tuple(renv), phi[2]) for R in range(2 ** (m ** phi[1])))
    raise ValueError(t)


def so_arities(phi):
    """The (element, set, relation) variable counts a formula reads: one more than the largest free index of each sort."""
    t = phi[0]
    if t == "rel": return (max(phi[2]) + 1 if phi[2] else 0, 0, 0)
    if t == "eq": return (max(phi[1], phi[2]) + 1, 0, 0)
    if t == "setmem": return (phi[2] + 1, phi[1] + 1, 0)
    if t == "relapp": return (max(phi[2]) + 1 if phi[2] else 0, 0, phi[1] + 1)
    if t == "neg": return so_arities(phi[1])
    if t == "conj":
        a, b = so_arities(phi[1]), so_arities(phi[2]); return tuple(max(x, y) for x, y in zip(a, b))
    if t == "all":
        e, s, r = so_arities(phi[1]); return (max(e - 1, 0), s, r)
    if t == "allset":
        e, s, r = so_arities(phi[1]); return (e, max(s - 1, 0), r)
    if t == "allrel":
        e, s, r = so_arities(phi[2]); return (e, s, max(r - 1, 0))
    raise ValueError(t)


def sval2_table(M, phi, ke, ks, kr, amax):
    """A second way: the set of assignments (elements^ke, subsets^ks, relations^kr) satisfying phi, built bottom-up by tables
    (complement for ¬, intersection for ∧, and for a quantifier the assignments all of whose extensions lie in the body's
    table). Relation variables range over the codes of relations of arity at most amax, since a relation quantifier's
    arity is fixed by the formula; amax bounds the codes tried."""
    m, rel = M
    E = range(m); S = range(2 ** m); R = range(2 ** (m ** amax))
    full = set(product(product(E, repeat=ke), product(S, repeat=ks), product(R, repeat=kr)))
    t = phi[0]
    if t in ("rel", "eq", "setmem", "relapp"):
        return {a for a in full if sval2(M, a[0], a[1], a[2], phi)}
    if t == "neg": return full - sval2_table(M, phi[1], ke, ks, kr, amax)
    if t == "conj": return sval2_table(M, phi[1], ke, ks, kr, amax) & sval2_table(M, phi[2], ke, ks, kr, amax)
    if t == "all":
        body = sval2_table(M, phi[1], ke + 1, ks, kr, amax)
        return {a for a in full if all(((x,) + a[0], a[1], a[2]) in body for x in E)}
    if t == "allset":
        body = sval2_table(M, phi[1], ke, ks + 1, kr, amax)
        return {a for a in full if all((a[0], (s,) + a[1], a[2]) in body for s in S)}
    if t == "allrel":
        body = sval2_table(M, phi[2], ke, ks, kr + 1, amax)
        return {a for a in full if all((a[0], a[1], (r,) + a[2]) in body for r in range(2 ** (m ** phi[1])))}
    raise ValueError(t)


def random_sformula(rng, d, ke, ks, kr):
    """A random second-order formula of depth at most d over ke element, ks set and kr relation variables (arity 1 or 2)."""
    if d == 0 or rng.randrange(4) == 0:
        c = rng.randrange(4)
        if c == 0 and ke: return ("eq", rng.randrange(ke), rng.randrange(ke))
        if c == 1 and ke and ks: return ("setmem", rng.randrange(ks), rng.randrange(ke))
        if c == 2 and ke and kr: return ("relapp", rng.randrange(kr), (rng.randrange(ke),) if rng.randrange(2) else (rng.randrange(ke), rng.randrange(ke)))
        if ke: return ("rel", rng.choice([0, 1]), (rng.randrange(ke),) if rng.randrange(2) else (rng.randrange(ke), rng.randrange(ke)))
        return ("all", ("eq", 0, 0))
    c = rng.randrange(5)
    if c == 0: return ("neg", random_sformula(rng, d - 1, ke, ks, kr))
    if c == 1: return ("conj", random_sformula(rng, d - 1, ke, ks, kr), random_sformula(rng, d - 1, ke, ks, kr))
    if c == 2: return ("all", random_sformula(rng, d - 1, ke + 1, ks, kr))
    if c == 3: return ("allset", random_sformula(rng, d - 1, ke, ks + 1, kr))
    return ("allrel", rng.choice([1, 2]), random_sformula(rng, d - 1, ke, ks, kr + 1))


# ---- the bounded (Δ₀) language and its frames (5-reductio B6, the python counterpart of Lean `stable`) ----------------------

def d0_term(env, t):
    """Terms over ℕ: ("var", i), ("zero",), ("one",), ("add", s, t), ("mul", s, t) (Lean `evalT`)."""
    k = t[0]
    if k == "var": return env[t[1]]
    if k == "zero": return 0
    if k == "one": return 1
    if k == "add": return d0_term(env, t[1]) + d0_term(env, t[2])
    if k == "mul": return d0_term(env, t[1]) * d0_term(env, t[2])
    raise ValueError(k)


def d0_term_frame(N, env, t):
    """The same term in the frame W_N: defined only while every intermediate value stays below N (Lean `evalT?`)."""
    k = t[0]
    if k == "var": return env[t[1]] if env[t[1]] < N else None
    if k == "zero": return 0 if 0 < N else None
    if k == "one": return 1 if 1 < N else None
    a, b = d0_term_frame(N, env, t[1]), d0_term_frame(N, env, t[2])
    if a is None or b is None: return None
    v = a + b if k == "add" else a * b
    return v if v < N else None


def d0_eval(env, phi):
    """Δ₀ formulas over ℕ: ("eq", s, t), ("lt", s, t), ("neg", φ), ("conj", φ, ψ), ("ball", t, φ) — ∀ x ≤ t, φ, x variable 0
    (Lean `evalF`)."""
    k = phi[0]
    if k == "eq": return d0_term(env, phi[1]) == d0_term(env, phi[2])
    if k == "lt": return d0_term(env, phi[1]) < d0_term(env, phi[2])
    if k == "neg": return not d0_eval(env, phi[1])
    if k == "conj": return d0_eval(env, phi[1]) and d0_eval(env, phi[2])
    if k == "ball": return all(d0_eval((x,) + tuple(env), phi[2]) for x in range(d0_term(env, phi[1]) + 1))
    raise ValueError(k)


def d0_eval_frame(N, env, phi):
    """The same formula in W_N: an atom with an undefined term is false, a bounded quantifier is guarded (Lean `evalF?`)."""
    k = phi[0]
    if k in ("eq", "lt"):
        a, b = d0_term_frame(N, env, phi[1]), d0_term_frame(N, env, phi[2])
        if a is None or b is None: return False
        return a == b if k == "eq" else a < b
    if k == "neg": return not d0_eval_frame(N, env, phi[1])
    if k == "conj": return d0_eval_frame(N, env, phi[1]) and d0_eval_frame(N, env, phi[2])
    if k == "ball":
        b = d0_term_frame(N, env, phi[1])
        if b is None: return False
        return all(d0_eval_frame(N, (x,) + tuple(env), phi[2]) for x in range(b + 1))
    raise ValueError(k)


def d0_bound(env, phi):
    """t(φ): the largest integer the standard evaluation of φ touches (Lean `boundF`)."""
    def bt(env, t):
        k = t[0]
        if k == "var": return env[t[1]]
        if k in ("zero", "one"): return d0_term(env, t)
        return max(bt(env, t[1]), bt(env, t[2]), d0_term(env, t))
    k = phi[0]
    if k in ("eq", "lt"): return max(bt(env, phi[1]), bt(env, phi[2]))
    if k == "neg": return d0_bound(env, phi[1])
    if k == "conj": return max(d0_bound(env, phi[1]), d0_bound(env, phi[2]))
    if k == "ball":
        b = d0_term(env, phi[1])
        return max([bt(env, phi[1])] + [d0_bound((x,) + tuple(env), phi[2]) for x in range(b + 1)])
    raise ValueError(k)


def random_d0(rng, d, k):
    """A random Δ₀ formula of depth at most d over k free variables, with small terms."""
    def term(d, k):
        if d == 0 or rng.randrange(3) == 0:
            c = rng.randrange(3)
            if c == 0 and k: return ("var", rng.randrange(k))
            return ("one",) if c == 1 else ("zero",)
        return (rng.choice(["add", "mul"]), term(d - 1, k), term(d - 1, k))
    if d == 0 or rng.randrange(4) == 0:
        return (rng.choice(["eq", "lt"]), term(2, k), term(2, k))
    c = rng.randrange(3)
    if c == 0: return ("neg", random_d0(rng, d - 1, k))
    if c == 1: return ("conj", random_d0(rng, d - 1, k), random_d0(rng, d - 1, k))
    return ("ball", term(1, k), random_d0(rng, d - 1, k + 1))


# ---- operations of finite arity and derivations as formation tables (29-finitism, 11 December 2026) --------------------------
# The python side of `lean/FrcCore/Theme/Operations.lean` and `Theme/Derivation.lean`. A universe of operations is
# (size, form): form(l, args) is the image of the operation l on the tuple of objects args, or None. A table is
# (t, arrows): t names and a list of arrows (l, args, out) in names, "the operation l on the named objects args
# yields the named object out".

def passes_ops(T, U, e):
    """Lean `Derivation.Passes`: e reads the t names into U, injectively, and every asserted arrow holds."""
    t, arrows = T
    size, form = U
    return (all(0 <= e[i] < size for i in range(t)) and len(set(e[:t])) == t
            and all(all(0 <= x < t for x in args) and 0 <= out < t and form(l, tuple(e[x] for x in args)) == e[out]
                    for l, args, out in arrows))


def minimal_ops(T):
    """The universe of the table itself: its t names as objects, its first asserted images as formations."""
    t, arrows = T
    def form(l, args):
        return next((out for m, a, out in arrows if m == l and tuple(a) == tuple(args)), None)
    return t, form


def pad_ops(U, k):
    """U with k fresh objects that no formation involves."""
    size, form = U
    return size + k, (lambda l, args: form(l, args) if all(x < size for x in args) else None)


def unary_ops(U):
    """A universe of one unary formation as a universe of operations: the operation 0 on one argument."""
    size, form = U
    return size, (lambda l, args: form[args[0]] if l == 0 and len(args) == 1 else None)


def unary_table(T):
    """The table of a unary trace: the arrow (0, (i,), j) for every asserted atom."""
    t, atom = T
    return t, [(0, (i,), j) for i in range(t) for j in range(t) if atom[i][j]]


def presented_ops(U, held, r):
    """The universe of the presented objects for operations of finite arity (Lean `Derivation.presented`): the chosen
    record of an object is the first record that presents it, and an operation on chosen records yields the chosen
    record of its image on the presented objects, when that image is presented."""
    _, form = U
    chosen = {x: held.index(x) for x in held}
    back = {i: x for x, i in chosen.items()}
    def pform(l, args):
        if any(a not in back for a in args): return None
        return chosen.get(form(l, tuple(back[a] for a in args)))
    return r, pform


# Terms: ("v", j) a variable, ("c", c) a constant, ("p", l, a, b) a binary symbol with the label l, ("q", m, b) the
# universal quantification of the body b over the variable m. The label 0 is the implication. Arrows:
# (0, (v,), w) the next variable, (c, (), n) the constant c, (0, (x, b), n) the quantification over the variable
# named x, (l + 1, (a, b), n) the symbol l. The variable ("v", 0) is the datum. A schema is a pattern: ("mv", k) a
# metavariable, ("pc", c) a constant, ("pp", l, P, Q).

def t_var(j): return ("v", j)
def t_imp(a, b): return ("p", 0, a, b)
def t_all(i, b): return ("q", i, b)


def free(i, f):
    """The variable of index i is free in the term (Lean `Free`)."""
    if f[0] == "v": return f[1] == i
    if f[0] == "c": return False
    if f[0] == "p": return free(i, f[2]) or free(i, f[3])
    return f[1] != i and free(i, f[2])


def substitute(i, t, f):
    """f with t in the place of the free occurrences of the variable i, where t is free for that variable in f; None
    where it is not (Lean `Sub`)."""
    if not free(i, f): return f
    if f[0] == "v": return t
    if f[0] == "p":
        a2, b2 = substitute(i, t, f[2]), substitute(i, t, f[3])
        return None if a2 is None or b2 is None else ("p", f[1], a2, b2)
    if free(f[1], t): return None
    b2 = substitute(i, t, f[2])
    return None if b2 is None else ("q", f[1], b2)


def is_substitution(i, a, a2):
    """Some term t is free for the variable i in a, and a2 is a with t in the place of its free occurrences."""
    cands, bound = [], set()
    def walk(a, a2):
        if not free(i, a): return a2 == a
        if a[0] == "v": cands.append(a2); return True
        if a[0] == "p": return a2[0] == "p" and a2[1] == a[1] and walk(a[2], a2[2]) and walk(a[3], a2[3])
        bound.add(a[1])
        return a2[0] == "q" and a2[1] == a[1] and walk(a[2], a2[2])
    if not walk(a, a2): return False
    return not cands or (all(c == cands[0] for c in cands) and not any(free(m, cands[0]) for m in bound))


def instance(p, s):
    """The instance of a schema under an assignment of terms to its metavariables (Lean `Pat.inst`)."""
    if p[0] == "mv": return s[p[1]]
    if p[0] == "pc": return ("c", p[1])
    return ("p", p[1], instance(p[2], s), instance(p[3], s))


def matches(p, f, s):
    """f is an instance of the schema p; s collects the assignment."""
    if p[0] == "mv":
        if p[1] in s: return s[p[1]] == f
        s[p[1]] = f; return True
    if p[0] == "pc": return f == ("c", p[1])
    return f[0] == "p" and f[1] == p[1] and matches(p[2], f[2], s) and matches(p[3], f[3], s)


def line_derivable(schemas, G, have, f):
    """A direct check on the terms: f is a hypothesis, an instance of a schema, or follows from the lines `have` by
    modus ponens, instantiation, distribution or generalisation (Lean `Prov`)."""
    if f in G or any(matches(p, f, {}) for p in schemas): return True
    if any(y == t_imp(x, f) for x in have for y in have): return True
    if f[0] == "p" and f[1] == 0 and f[2][0] == "q":
        i, body = f[2][1], f[2][2]
        if is_substitution(i, body, f[3]): return True
        if body[0] == "p" and body[1] == 0:
            a, b = body[2], body[3]
            if f[3] == t_imp(a, t_all(i, b)) and not free(i, a): return True
    return f[0] == "q" and f[2] in have


def lines_derivable(schemas, G, fms):
    """Every formula of the list is derivable from G and the formulas before it, in one step."""
    have = []
    for f in fms:
        if not line_derivable(schemas, G, have, f): return False
        have.append(f)
    return True


def subterms(fs):
    """The subterms of the terms fs, with the chain of variables down to the datum; the datum first."""
    F = [("v", 0)]
    def add(f):
        if f not in F:
            F.append(f)
            if f[0] == "v": add(("v", f[1] - 1))
            elif f[0] == "p": add(f[2]); add(f[3])
            elif f[0] == "q": add(("v", f[1])); add(f[2])
    for f in fs: add(f)
    return F


def term_table(F, nm):
    """The table of a list of terms closed under subterms, in the names nm: one formation arrow for every term other
    than the datum (Lean `arrs`)."""
    A = []
    for f in F:
        if f[0] == "v" and f[1] > 0: A.append((0, (nm[("v", f[1] - 1)],), nm[f]))
        elif f[0] == "c": A.append((f[1], (), nm[f]))
        elif f[0] == "p": A.append((f[1] + 1, (nm[f[2]], nm[f[3]]), nm[f]))
        elif f[0] == "q": A.append((0, (nm[("v", f[1])], nm[f[2]]), nm[f]))
    return A


def term_universe(F, obj, pad=0):
    """The universe whose objects are the terms of F (the term F[i] is the object obj[i]) and pad further objects.
    Its operations form the next variable, the constants, the quantifications and the binary symbols; den reads its
    objects as terms."""
    at = {F[i]: obj[i] for i in range(len(F))}
    den = {obj[i]: F[i] for i in range(len(F))}
    def form(l, args):
        if any(a not in den for a in args): return None
        if len(args) == 0: return at.get(("c", l))
        if len(args) == 1: return at.get(("v", den[args[0]][1] + 1)) if l == 0 and den[args[0]][0] == "v" else None
        if len(args) == 2 and l == 0: return at.get(("q", den[args[0]][1], den[args[1]])) if den[args[0]][0] == "v" else None
        if len(args) == 2: return at.get(("p", l - 1, den[args[0]], den[args[1]]))
        return None
    return (len(F) + pad, form), den


class TableConditions:
    """The conditions of Lean `IsVar`, `InstT`, `NoFree` and `SubT`: least fixed points computed from the table alone,
    for the datum named d."""
    def __init__(self, A, d, t):
        self.arrows = set(A); self.by_out = {}
        for a in A: self.by_out.setdefault(a[2], []).append(a)
        self.pos = {d: {0}}; frontier = {(d, 0)}
        for _ in range(t + 2):
            new = set()
            for v, j in frontier:
                for l, args, out in A:
                    if l == 0 and args == (v,) and j + 1 not in self.pos.get(out, ()):
                        self.pos.setdefault(out, set()).add(j + 1); new.add((out, j + 1))
            frontier = new

    def is_var(self, x, i): return i in self.pos.get(x, ())

    def other_var(self, x, i): return any(j != i for j in self.pos.get(x, ()))

    def is_instance(self, s, p, n):
        if p[0] == "mv": return s.get(p[1]) == n
        if p[0] == "pc": return (p[1], (), n) in self.arrows
        return any(l == p[1] + 1 and len(args) == 2 and self.is_instance(s, p[2], args[0]) and self.is_instance(s, p[3], args[1])
                   for l, args, _ in self.by_out.get(n, ()))

    def no_free(self, i, n, stack=frozenset()):
        if (i, n) in stack: return False
        if self.other_var(n, i): return True
        st = stack | {(i, n)}
        for l, args, _ in self.by_out.get(n, ()):
            if len(args) == 0: return True
            if len(args) != 2: continue
            if l > 0 and self.no_free(i, args[0], st) and self.no_free(i, args[1], st): return True
            if l == 0 and (self.is_var(args[0], i) or (self.other_var(args[0], i) and self.no_free(i, args[1], st))): return True
        return False

    def substitution(self, i, tn, n, n2, stack=frozenset()):
        if (n, n2) in stack: return False
        if (self.is_var(n, i) and n2 == tn) or (n2 == n and self.no_free(i, n)): return True
        st = stack | {(n, n2)}
        for l, args, _ in self.by_out.get(n, ()):
            if len(args) != 2: continue
            if l > 0:
                if any(l2 == l and len(a2) == 2 and self.substitution(i, tn, args[0], a2[0], st)
                       and self.substitution(i, tn, args[1], a2[1], st) for l2, a2, _ in self.by_out.get(n2, ())): return True
            else:
                x, b = args
                if any(j != i and self.no_free(j, tn) for j in self.pos.get(x, ())) and any(
                        l2 == 0 and len(a2) == 2 and a2[0] == x and self.substitution(i, tn, b, a2[1], st)
                        for l2, a2, _ in self.by_out.get(n2, ())): return True
        return False
    def names_term(self, sig, n, stack=frozenset()):
        """Lean `TmT`: the name names an individual term (a variable, an individual constant, a function symbol on
        individual terms). sig = (the relation symbols, the propositional constants)."""
        if n in stack: return False
        if self.pos.get(n): return True
        st = stack | {n}
        for l, args, _ in self.by_out.get(n, ()):
            if len(args) == 0 and l not in sig[1]: return True
            if (len(args) == 2 and l > 1 and l - 1 not in sig[0] and self.names_term(sig, args[0], st)
                    and self.names_term(sig, args[1], st)): return True
        return False

    def names_formula(self, sig, n, stack=frozenset()):
        """Lean `FmT`: the name names a formula (a propositional constant, a relation symbol on individual terms, an
        implication of formulas, a quantification of a formula)."""
        if n in stack: return False
        st = stack | {n}
        for l, args, _ in self.by_out.get(n, ()):
            if len(args) == 0 and l in sig[1]: return True
            if len(args) != 2: continue
            if l == 1 and self.names_formula(sig, args[0], st) and self.names_formula(sig, args[1], st): return True
            if l > 1 and l - 1 in sig[0] and self.names_term(sig, args[0]) and self.names_term(sig, args[1]): return True
            if l == 0 and self.pos.get(args[0]) and self.names_formula(sig, args[1], st): return True
        return False
    def named(self, sig, n, stack=frozenset()):
        """Lean `tmT_fixed`, `fmT_fixed`: the expressions that the table alone gives the name n, where n names an
        individual term or a formula. A variable has its count from the datum, a constant its arrow, a compound its
        arrow and the expressions of its parts. A table that passes gives such a name exactly one expression."""
        if n in stack or not (self.names_term(sig, n) or self.names_formula(sig, n)): return set()
        st = stack | {n}; out = {("v", j) for j in self.pos.get(n, ())}
        for l, args, _ in self.by_out.get(n, ()):
            if len(args) == 0: out.add(("c", l))
            elif len(args) == 2 and l == 0: out |= {("q", j, b) for j in self.pos.get(args[0], ()) for b in self.named(sig, args[1], st)}
            elif len(args) == 2: out |= {("p", l - 1, a, b) for a in self.named(sig, args[0], st) for b in self.named(sig, args[1], st)}
        return out


def valid_certificate(schemas, H, A, d, t, cert):
    """Lean `Valid`: every line (name, justification) is justified by the table A, the hypothesis names H and the
    lines before it. It reads no universe."""
    C = TableConditions(A, d, t); done = set()
    I = lambda x, y, z: (1, (x, y), z) in C.arrows
    Q = lambda x, y, z: (0, (x, y), z) in C.arrows
    for n, j in cert:
        k = j[0]
        if k == "hyp": ok = n in H
        elif k == "ax": ok = 0 <= j[1] < len(schemas) and C.is_instance(dict(j[2]), schemas[j[1]], n)
        elif k == "mp": _, a, c = j; ok = a in done and c in done and I(a, n, c)
        elif k == "inst":
            _, x, i, tn, phi, phi2, q = j
            ok = C.is_var(x, i) and Q(x, phi, q) and C.substitution(i, tn, phi, phi2) and I(q, phi2, n)
        elif k == "dist":
            _, x, i, phi, psi, pq, ap, aq, r = j
            ok = (C.is_var(x, i) and C.no_free(i, phi) and I(phi, psi, pq) and Q(x, pq, ap) and Q(x, psi, aq)
                  and I(phi, aq, r) and I(ap, r, n))
        else: _, x, i, phi = j; ok = C.is_var(x, i) and phi in done and Q(x, phi, n)
        if not ok: return False
        done.add(n)
    return True


def certificate_of(G, lines, nm, schemas=None):
    """The certificate of a derivation in the names nm (Lean `Der.cert`): its hypothesis names and its lines. With the
    schemas given, a schema assignment is stored on the metavariables of its schema and no other. A line of the derivation
    is (formula, step), the step one of ("hyp",), ("ax", k, s), ("mp", x, y), ("inst", i, t, a, a2), ("dist", i, a, b),
    ("gen", i, a) on terms."""
    cert = []
    for f, j in lines:
        k = j[0]
        if k == "hyp": c = ("hyp",)
        elif k == "ax":
            keep = None if schemas is None else set(schema_vars(schemas[j[1]]))
            c = ("ax", j[1], tuple(sorted((m, nm[u]) for m, u in j[2].items() if u in nm and (keep is None or m in keep))))
        elif k == "mp": c = ("mp", nm[j[1]], nm[j[2]])
        elif k == "inst": i, t, a, a2 = j[1:]; c = ("inst", nm[t_var(i)], i, nm[t], nm[a], nm[a2], nm[t_all(i, a)])
        elif k == "dist":
            i, a, b = j[1:]
            c = ("dist", nm[t_var(i)], i, nm[a], nm[b], nm[t_imp(a, b)], nm[t_all(i, t_imp(a, b))], nm[t_all(i, b)],
                 nm[t_imp(a, t_all(i, b))])
        else: i, a = j[1:]; c = ("gen", nm[t_var(i)], i, nm[a])
        cert.append((nm[f], c))
    return [nm[g] for g in G], cert


def random_term_formula(rng, d, nv=3):
    """A random formula over membership (label 1), equality (label 2), the falsum (the constant 0), implication and
    the universal quantifier, of depth at most d over nv variables."""
    r = rng.randrange(100)
    if d == 0 or r < 30:
        if r < 5: return ("c", 0)
        return ("p", rng.choice((1, 2)), ("v", rng.randrange(nv)), ("v", rng.randrange(nv)))
    if r < 70: return t_imp(random_term_formula(rng, d - 1, nv), random_term_formula(rng, d - 1, nv))
    return t_all(rng.randrange(nv), random_term_formula(rng, d - 1, nv))


def random_derivation(rng, schemas, G, steps, nv=3):
    """A random derivation from the hypotheses G: lines (formula, step) in which every step is correct."""
    lines = []
    add = lambda f, j: lines.append((f, j))
    for _ in range(steps):
        have = [f for f, _ in lines]; r = rng.randrange(100)
        mps = [(x, y) for x in have for y in have if y[0] == "p" and y[1] == 0 and y[2] == x and y[3] not in have]
        if mps and r < 35: x, y = rng.choice(mps); add(y[3], ("mp", x, y))
        elif r < 45 and G: add(rng.choice(G), ("hyp",))
        elif r < 62:
            k = rng.randrange(len(schemas)); s = {m: random_term_formula(rng, 1, nv) for m in range(3)}
            add(instance(schemas[k], s), ("ax", k, s))
        elif r < 80:
            i = rng.randrange(nv); t = ("v", rng.randrange(nv + 1)) if rng.randrange(100) < 85 else ("c", 1)
            a = rng.choice(have) if have and rng.randrange(100) < 50 else random_term_formula(rng, 2, nv)
            a2 = substitute(i, t, a)
            if a2 is None: continue
            if a in have and rng.randrange(100) < 80:                      # generalise, instantiate, detach
                if t_all(i, a) not in have: add(t_all(i, a), ("gen", i, a))
                add(t_imp(t_all(i, a), a2), ("inst", i, t, a, a2))
                if a2 not in [f for f, _ in lines]: add(a2, ("mp", t_all(i, a), t_imp(t_all(i, a), a2)))
            else: add(t_imp(t_all(i, a), a2), ("inst", i, t, a, a2))
        elif r < 90:
            i, a, b = rng.randrange(nv), random_term_formula(rng, 1, nv), random_term_formula(rng, 1, nv)
            if free(i, a): continue
            add(t_imp(t_all(i, t_imp(a, b)), t_imp(a, t_all(i, b))), ("dist", i, a, b))
        elif have:
            i, a = rng.randrange(nv), rng.choice(have); add(t_all(i, a), ("gen", i, a))
        if have and rng.randrange(100) < 30:                               # an instance of the first schema on an earlier line
            s = {0: rng.choice(have), 1: random_term_formula(rng, 1, nv), 2: ("c", 0)}
            add(instance(schemas[0], s), ("ax", 0, s))
    return lines


# ---------------------------------------------------------------------------------------------------------------------
# The two sorts of first-order logic (Lean Theme/Syntax.lean). A signature sig = (rel, prop): the binary symbols in rel
# are relation symbols and the others, the implication 0 apart, are function symbols; the constants in prop are
# propositional and the others are individual constants.

def is_term(sig, f):
    """An individual term (Lean `IsTm`)."""
    if f[0] == "v": return True
    if f[0] == "c": return f[1] not in sig[1]
    return f[0] == "p" and f[1] != 0 and f[1] not in sig[0] and is_term(sig, f[2]) and is_term(sig, f[3])


def is_formula(sig, f):
    """A formula of first-order logic (Lean `IsFm`)."""
    if f[0] == "c": return f[1] in sig[1]
    if f[0] == "q": return is_formula(sig, f[2])
    if f[0] != "p": return False
    if f[1] == 0: return is_formula(sig, f[2]) and is_formula(sig, f[3])
    return f[1] in sig[0] and is_term(sig, f[2]) and is_term(sig, f[3])


def schema_vars(p):
    """The metavariables of a schema (Lean `Pat.mvs`)."""
    if p[0] == "mv": return [p[1]]
    if p[0] == "pc": return []
    return schema_vars(p[2]) + schema_vars(p[3])


def propositional(sig, p):
    """A propositional schema: metavariables, propositional constants and the implication (Lean `PProp`)."""
    if p[0] == "mv": return True
    if p[0] == "pc": return p[1] in sig[1]
    return p[1] == 0 and propositional(sig, p[2]) and propositional(sig, p[3])


def within(schemas, H, d, t, cert):
    """Lean `Within`: the datum, the hypothesis names, the names of the lines and the names that the justifications cite
    are names of the table, 0 to t - 1. A schema assignment is stored on the metavariables of its schema and no other."""
    ok = lambda n: type(n) is int and 0 <= n < t                      # a name is an integer, and a truth value is no name
    if not ok(d) or not all(ok(h) for h in H): return False
    for n, j in cert:
        k = j[0]
        if k == "hyp": names = ()
        elif k == "ax":
            if not 0 <= j[1] < len(schemas) or sorted(m for m, _ in j[2]) != sorted(set(schema_vars(schemas[j[1]]))): return False
            names = [u for _, u in j[2]]
        elif k == "mp": names = j[1:]
        elif k in ("inst", "dist"): names = (j[1],) + tuple(j[3:])
        else: names = (j[1], j[3])
        if not ok(n) or not all(ok(x) for x in names): return False
    return True


def valid_certificate_fo(sig, schemas, H, A, d, t, cert):
    """Lean `ValidF`: the certificate is valid, its names lie within the table, its schemas are propositional, and its
    hypotheses and its lines name formulas. It reads no universe."""
    if not all(propositional(sig, p) for p in schemas) or not within(schemas, H, d, t, cert): return False
    if not valid_certificate(schemas, H, A, d, t, cert): return False
    C = TableConditions(A, d, t)
    return all(C.names_formula(sig, h) for h in H) and all(C.names_formula(sig, n) for n, _ in cert)


def lines_derivable_fo(sig, schemas, G, fms):
    """A direct check on the terms (Lean `ProvF`): the hypotheses and the lines are formulas, and every line is
    derivable from G and the lines before it in one step."""
    return all(is_formula(sig, g) for g in G) and all(is_formula(sig, f) for f in fms) and lines_derivable(schemas, G, fms)


def random_expression(rng, d, nv=3):
    """A random expression of the one category of Lean `Tm`, well formed or not: any symbol on any arguments."""
    r = rng.randrange(100)
    if d == 0 or r < 30: return ("v", rng.randrange(nv)) if r % 2 else ("c", rng.randrange(3))
    if r < 75: return ("p", rng.randrange(4), random_expression(rng, d - 1, nv), random_expression(rng, d - 1, nv))
    return ("q", rng.randrange(nv), random_expression(rng, d - 1, nv))
