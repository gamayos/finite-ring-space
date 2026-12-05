"""The ledger file of 28-flavour (frc/ledgers/p28_flavour.py; the 28-flavour migration of 17 October 2026), the flavour
theme's exact algebra it uses (frc/flavour.py) and the chart file of its readings (frc/chart_flavour.py): each helper
computed two ways, and the ledger green, every check EXACT or CHART, its markers on its deciding checks, its checks
reproducing the package's 16 records (the rows the package cited on the import A2 and the realisations B3, B4 carry no
witness after the migration; the rows the ledger file witnesses beyond the package are listed in ADDED_ROWS below)."""
import json
import math
import random
import re
import unittest
from fractions import Fraction
from pathlib import Path

from frc import flavour as FL
from frc import chart_flavour as CFL
from frc.registry import MARKER

ROOT = Path(__file__).resolve().parents[2]

# the checks that are continuum readings, and the chart clauses split from an exact parent
CHART_CHECKS = {"A3c", "B1c", "B2c", "B3c", "C1c", "C2c", "C3c", "D1", "D2c", "E2c", "F2", "H1", "H2", "H3", "Z1", "Z3",
                "Z4", "Z4b"}
SPLIT = ("A3c", "B1c", "B2c", "B3c", "C1c", "C2c", "C3c")             # D2c and E2c reproduce records of their own (tm2_jointfit, neutrino)
# the rows the ledger file decides or corroborates beyond the package's records, and the package rows left unwitnessed
# (the revision of 20 November 2026: B2 and Y3 gain checks; Z1 and Z2 are the tasks T1, T2; 4 December 2026: the theorem row C13,
# the charged-lepton contribution to θ₁₃, decided by the check D1, which also evaluates the relation sin θ_C/√2 of flv.theta13)
ADDED_ROWS = {"28:X8", "28:P3", "28:P7", "28:C12", "28:C13", "28:B2", "28:Y3", "28:T1", "28:T2"}
DROPPED_ROWS = {"28:A2", "28:B3", "28:B4", "28:C9", "28:X9", "28:Z1", "28:Z2"}
NO_RECORD = {"revision4"}                                             # the checks of that revision reproduce no package record
# the rows with a Mathlib reading (the chart theme's FrcMathlib/Theme/Flavour.lean)
ML_ROWS = {"C3", "C4", "C6", "C7", "C10", "X1", "X2", "X3", "X4", "X5", "X6", "X7", "X10", "X11", "P1", "P2", "P3",
           "P5", "P6", "P7", "P8"}


def _rows(s): return [t.strip() for t in s.split(",") if t.strip()]


class FlavourTest(unittest.TestCase):
    def test_qomega(self):
        w = FL.OMEGA
        self.assertEqual(w ** 3, 1)
        self.assertEqual(1 + w + w * w, 0)
        self.assertEqual(w.conj(), w * w)
        self.assertEqual(w.norm(), 1)
        self.assertEqual((1 - w).norm(), 3)
        z = FL.QOmega(Fraction(3, 2), Fraction(-5, 7))
        self.assertEqual(z * z.conj(), FL.QOmega(z.norm()))
        self.assertEqual(z + z.conj(), FL.QOmega(z.re2()))
        self.assertEqual((z - z.conj()) * (z - z.conj()), FL.QOmega(-z.im2sq()))

    def test_circulant(self):
        rng = random.Random(3)
        for _ in range(10):
            a, b, c = (FL.QOmega(Fraction(rng.randint(-9, 9), rng.randint(1, 5)), Fraction(rng.randint(-9, 9), rng.randint(1, 5))) for _ in range(3))
            self.assertTrue(FL.eigen_identities(a, b, c))
            self.assertTrue(FL.transpose_eigen(a, b, c))
            M = FL.circ(a, b, c)
            self.assertTrue(FL.is_circ(M) and FL.is_circ(FL.adj3(M)) and FL.is_circ(FL.mmul(M, M)))
            self.assertEqual(FL.det3(M), FL.eigenvalues(a, b, c)[0] * FL.eigenvalues(a, b, c)[1] * FL.eigenvalues(a, b, c)[2])
        # the Koide functional on rational eigenvalues equals the chart's Q on their squares
        lam = [Fraction(7, 2), Fraction(1, 3), Fraction(5, 4)]
        self.assertAlmostEqual(float(FL.koide_functional(lam)), CFL.koide([float(l * l) for l in lam]), places=14)

    def test_shells(self):
        for p in (173,):                                                          # the Subject 173
            S = FL.Shell(p); K = S.K
            self.assertEqual(K.pow(S.omega, 3), (1, 0))
            self.assertEqual(K.add(K.add(K.mul(S.omega, S.omega), S.omega), (1, 0)), (0, 0))
            self.assertEqual((S.i * S.i) % p, p - 1)
            self.assertEqual((2 * S.h) % p, 1)
            self.assertEqual(K.mul(S.s3, S.s3), (3 % p, 0))
            self.assertTrue(FL.norms_two_three(p))
            self.assertTrue(FL.boundary(p, a=3)[0])
            self.assertTrue(FL.trace_relations(p))
            self.assertTrue(FL.jarlskog_framed(p))
            ls, Qv, b = S.koide_point(1, Fraction(1, 2))
            self.assertEqual(Qv, S.frac(Fraction(2, 3)))
            self.assertEqual(S.K.norm(b), S.frac(Fraction(1, 2)))
        with self.assertRaises(ValueError): FL.Shell(13)                          # 13 ≡ 1 (mod 12): no shell of the paper

    def test_texture_and_mixing(self):
        down, up, Ed, Eu = FL.texture_exponents()
        self.assertEqual((down, up), ((4, 2, 0), (8, 4, 0)))
        M, e11, e12 = FL.gst_relation(Fraction(3, 5), Fraction(4, 5), Fraction(-16, 9), 1)       # m₁ = −m₂ s²/c²: the texture zero
        self.assertTrue(e11 and e12 and M[0][0] == 0)
        self.assertEqual(M[0][1], (Fraction(-16, 9) - 1) * Fraction(12, 25))
        self.assertEqual(FL.protected_column(), (True, True, True))
        tri, q, J2 = FL.magic_matrix()
        self.assertTrue(tri and q)
        self.assertEqual(J2, Fraction(1, 108))
        self.assertAlmostEqual(math.sqrt(float(J2)), 1 / (6 * math.sqrt(3)), places=15)
        self.assertEqual(FL.colour_count(), (3, 1, 9))
        self.assertEqual(FL.sixteen(), (True, True, (1, 10, 5)))
        rng = random.Random(4)
        for _ in range(5):
            L, R = FL.random_matrix(rng), FL.random_matrix(rng)
            self.assertTrue(FL.lopsided_transpose(L, [Fraction(1), Fraction(2), Fraction(3)], R))
            mD = FL.random_circ(rng)
            self.assertTrue(FL.transpose_fixed_point(Fraction(2, 3), mD))
            self.assertTrue(FL.seesaw_closure(mD, FL.random_circ(rng))[0])


class ChartFlavourTest(unittest.TestCase):
    def test_koide(self):
        Qv, dev, dQ, rho, angle, r, dl, a2 = CFL.koide_measured()
        self.assertAlmostEqual(Qv, 2 / 3 + dev, places=15)
        self.assertAlmostEqual(Qv, 1 / 3 + 2 / 3 * rho * rho, places=6)        # the Parseval form on the measured masses
        self.assertAlmostEqual(math.cos(math.radians(angle)) ** 2, 1 / (3 * Qv), places=12)
        self.assertAlmostEqual(r, math.sqrt(6 * Qv - 2), places=15)
        self.assertLess(CFL.spectrum_check([float(x) for x in CFL.DATA["leptons"].values()]), 1e-9)
        me_pred, d = CFL.electron_prediction()
        self.assertAlmostEqual(d, dl, places=4)

    def test_mixing(self):
        self.assertAlmostEqual(CFL.tm2_cos(8.57, 45.0), 0.0, places=15)
        # the relation against the direct PMNS construction: cos δ from |U_μ1|² in the standard parametrisation at the
        # TM2 point sin²θ₁₂ = 1/(3c₁₃²)
        th13, th23 = math.radians(8.57), math.radians(49.0)
        s13, c13 = math.sin(th13), math.cos(th13); s23, c23 = math.sin(th23), math.cos(th23)
        s12 = math.sqrt(1 / (3 * c13 * c13)); c12 = math.sqrt(1 - s12 * s12)
        cosd = CFL.tm2_cos(8.57, 49.0)
        Umu2_sq = c12 * c12 * c23 * c23 + s12 * s12 * s23 * s23 * s13 * s13 - 2 * c12 * c23 * s12 * s23 * s13 * cosd
        self.assertAlmostEqual(Umu2_sq, 1 / 3, places=12)                        # TM2: the second column trimaximal, |U_μ2|² = 1/3
        at, band, drive, solar, signs = CFL.tm2_readings()
        self.assertAlmostEqual(drive[0], 360 - band[1], places=12)
        ckm, pmns, rot, right = CFL.lopsided()
        self.assertAlmostEqual(rot, right, places=9)                             # the rotation is the hidden right angle of M_d
        self.assertLess(pmns, rot)                                               # the mixing-matrix angle, smaller by the 1–2 rotation

    def test_neutrinos(self):
        tot, m2, m3 = CFL.neutrino_floor()
        self.assertAlmostEqual(tot, m2 + m3, places=12)
        no = CFL.signed_circulant(False, n=72000)
        d = CFL.DATA["nu"]
        m = [x / 1e3 for x in no[1]]
        self.assertAlmostEqual((m[1] ** 2 - m[0] ** 2) / (m[2] ** 2 - m[0] ** 2), float(d["dm21"]) / float(d["dm31"]), places=5)
        self.assertAlmostEqual(m[2] ** 2 - m[0] ** 2, float(d["dm31"]), places=12)
        self.assertAlmostEqual(no[3], 2 / 3, places=9)
        t1, t2, t3, lo, hi = CFL.majorana_band(0.0)
        self.assertAlmostEqual(lo, t2 - t3, places=12); self.assertAlmostEqual(hi, t2 + t3, places=12)

    def test_jacobi(self):
        H = [[2.0, 1.0, 0.5], [1.0, 3.0, 0.2], [0.5, 0.2, 1.0]]
        vals, V = CFL._jacobi_eig(H)
        for j in range(3):
            v = [V[k][j] for k in range(3)]
            Hv = [sum(H[i][k] * v[k] for k in range(3)) for i in range(3)]
            for i in range(3): self.assertAlmostEqual(Hv[i], vals[j] * v[i], places=10)
        self.assertEqual(vals, sorted(vals))


class ReactorBoundTest(unittest.TestCase):
    """The lopsided texture of 28:C13 (frc/chart_flavour.py): the Hermitian Jacobi routine against the symmetric one, the
    determinants of the texture (the core theorem lopsided_det), the real solutions at one point, and the enumeration of
    the solutions from random starts."""

    def test_hermitian_jacobi(self):
        rng = random.Random(5)
        for _ in range(20):
            M = [[rng.uniform(-1, 1) for _ in range(3)] for _ in range(3)]
            H = [[sum(M[i][l] * M[j][l] for l in range(3)) for j in range(3)] for i in range(3)]
            w, V = CFL._jacobi_eig(H); wh, Vh = CFL._jacobi_eig_h(H)
            for a, b in zip(w, wh): self.assertAlmostEqual(a, b, places=10)
            for i in range(3):
                for j in range(3): self.assertAlmostEqual(abs(V[i][j]), abs(Vh[i][j]), places=7)
        # a Hermitian matrix with complex entries: H v = w v on every eigenvector
        z = [[complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for _ in range(3)] for _ in range(3)]
        H = [[sum(z[i][l] * z[j][l].conjugate() for l in range(3)) for j in range(3)] for i in range(3)]
        w, V = CFL._jacobi_eig_h(H)
        for c in range(3):
            for i in range(3):
                self.assertAlmostEqual(abs(sum(H[i][j] * V[j][c] for j in range(3)) - w[c] * V[i][c]), 0, places=10)

    def test_texture(self):
        sig, y, y2, z, x, k = 1.2, 0.015, 0.0125, 0.049, 0.0018, 3
        Md, Me = CFL.lopsided_texture(sig, y, y2, z, x, k)
        det = lambda M: (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                         + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
        self.assertAlmostEqual(det(Md), x * z - y * y2, places=15)              # FRC.Flavour.lopsided_det
        self.assertAlmostEqual(det(Me), x * k * z - y * y2, places=15)
        self.assertEqual([Me[i][j] for i in range(3) for j in range(3) if (i, j) != (1, 1)],
                         [Md[j][i] for i in range(3) for j in range(3) if (i, j) != (1, 1)])   # M_e = M_dᵀ off the (2,2) entry
        o = CFL.lopsided_read(sig, y, y2, z, x, k)
        self.assertAlmostEqual(o["t23"], sig, delta=0.05)                        # tan θ₂₃ is σ cos θ₁₂ᵉ
        self.assertAlmostEqual(o["R"], k, delta=0.5)                             # m_μ/m_s is k at leading order (second-order term 0.35 here)
        self.assertTrue(CFL.role_order([sig, math.log(y), math.log(y2), math.log(z), math.log(x), k]))
        self.assertFalse(CFL.role_order([sig, math.log(0.176), math.log(0.05), math.log(0.081), math.log(0.039), k]))

    def test_solutions(self):
        top, phase, t12, R, sols = CFL.reactor_bound(3, 50.6, 19.0, step_deg=0)
        self.assertEqual(sorted(round(v[1], 4) for v in sols), [0.0701, 0.1247])  # the two real solutions at k = +3, phase 0
        self.assertEqual(phase, 0)
        self.assertEqual(sorted(round(v[1], 4) for v in CFL.reactor_bound(-3, 50.6, 19.0, step_deg=0)[4]), [0.0342, 0.0575])
        self.assertEqual(CFL.reactor_bound(3, 50.6, 21.0, step_deg=0, tC=5.0)[4], [])            # no start, no error
        u, t, k, g, v = CFL.reactor_zero(50.6, 19.0)
        self.assertAlmostEqual(u, 0.0532, places=4)
        self.assertAlmostEqual(g, 1.0, delta=0.01)                               # the Gatto relation with the factor y' c/y
        self.assertLess(v, 0.2)                                                  # equal entries: the leading term falls below 0.2
        self.assertAlmostEqual(k * k, (105.6583755 / 0.51099895) / 19.0, delta=1.5)              # at the zero the double ratio is k² at leading order
        s2 = (0.2243 ** 2 - 2.16 / 1270) / (1 - 2 * 2.16 / 1270)                                 # at 90°: sin²θ_d cos²θ_u + cos²θ_d sin²θ_u = V²
        self.assertAlmostEqual(CFL.down_angle(90) ** 2, s2 / (1 - s2), places=9)

    def test_enumeration(self):
        """Random starts over nine decades at the top corner, k = +3, phase 0: the two solutions in the order of the role
        depths, and solutions with the (2,1) entry of M_d above its (2,2) entry; no other."""
        found = CFL.reactor_enumeration(3, 0, 50.6, 19.0, 200, 1)
        self.assertEqual(sorted(round(v[0], 4) for v in found if v[1]), [0.0701, 0.1247])
        for ue3, ordered, q in found:
            if not ordered:
                self.assertGreater(q[1], q[3])                                                    # y > z
                self.assertGreater(ue3, 0.8)
        self.assertEqual(CFL.reactor_enumeration(3, 90, 50.6, 19.0, 60, 2), [])                   # no solution at phase 90°
        # the corner with the least value outside the order, and the other sign of k at phase 0 (no solution in the order)
        found = CFL.reactor_enumeration(3, 0, 41.0, 19.0, 120, 7)
        self.assertEqual(sorted(round(v[0], 4) for v in found if v[1]), [0.0596, 0.1062])
        self.assertEqual(sorted(round(v[0], 4) for v in found if not v[1]), [0.8407, 0.8872])
        found = CFL.reactor_enumeration(-3, 0, 41.0, 19.0, 120, 7)
        self.assertTrue(found and all(not v[1] and v[0] > 0.84 for v in found))


class LedgerTest(unittest.TestCase):
    def test_ledger_file(self):
        from frc.ledgers import p28_flavour as L
        self.assertTrue(L.R.verify_all())
        self.assertEqual(L.PAPER, "28-flavour")
        # the Lean side: every row with a declaration has a deciding python check (gate G12; no Lean-only row), every
        # theorem row has a core declaration (P6 and P7 by closed integer brackets since 20 November 2026), and the
        # Mathlib readings are the twenty-one that remain
        self.assertEqual(L.LEAN_ONLY, ())
        for lab in L.LEAN: self.assertIn(f"28:{lab}", L.PREDICATES, lab)
        if L.LEAN:                                                          # the table is empty until make_ledgers runs
            for lab in L.R.predicates:
                lab = lab.split(":")[1]
                if lab[0] in "BCXP":
                    self.assertEqual(L.LEAN[lab].split(", ")[0], "core", lab)
            self.assertEqual({lab for lab, v in L.LEAN.items() if "ml" in v}, ML_ROWS)
        self.assertEqual(sorted(L.FAMILY), sorted(L.LEDGER))
        # the kinds: EXACT or CHART, one per check, 34 checks, the chart ones labelled [chart]
        kinds = {r["id"]: r["kind"] for r in L.R.results}
        self.assertEqual(len(kinds), 34)
        self.assertEqual(sorted(kinds), sorted(L.LEDGER))
        self.assertEqual(set(kinds.values()), {"EXACT", "CHART"})
        self.assertEqual({pid for pid, k in kinds.items() if k == "CHART"}, CHART_CHECKS)
        for r in L.R.results:
            self.assertEqual(r["kind"] == "CHART", "[chart]" in r["label"], r["id"])
            self.assertNotIn("[approx]", r["label"], r["id"])
        for pid in SPLIT:                                            # a chart clause split from its exact parent
            parent = pid[:-1]
            self.assertEqual(kinds[parent], "EXACT", pid)
            self.assertEqual(L.FAMILY[pid], L.FAMILY[parent], pid)
        # every T row of the paper is decided by one check; the open rows T1, T2, Y3 and the Ω rows Z3, Z4 by readings
        led = json.loads((ROOT / "docs" / "28-flavour" / "28-flavour-ledger.json").read_text(encoding="utf-8"))
        trows = {f"28:{r['label']}" for b in led["blocks"] for r in b["rows"] if r["tag"] == "T" and not r["label"].startswith("V")}
        self.assertEqual(trows, {k for k in L.PREDICATES if k[3] in "BCXP"})
        # the markers: one marker line per decided predicate, on the line before its deciding check, with the row's key
        src = (ROOT / "frc" / "ledgers" / "p28_flavour.py").read_text(encoding="utf-8").split("\n")
        marks = L.R.markers()
        for lab, pid in L.R.predicates.items():
            self.assertIn(lab, marks)
            line = next(j for j in range(marks[lab][1], len(src)) if src[j].strip())
            self.assertIn(f'R.check("{pid}"', src[line], lab)        # the marker sits on its deciding check
            self.assertIn(f"{lab} ({L.KEYS[lab.split(':')[1]]})", src[marks[lab][1] - 1])
            marker_lines = [j for j, s in enumerate(src) if MARKER.match(s) and re.search(rf"(?<![\w:]){re.escape(lab)}(?![\w])", s)]
            self.assertEqual(len(marker_lines), 1, lab)

    @unittest.skipUnless((ROOT / "src" / "28-flavour" / "results.json").exists(), "the package src/28-flavour is not in this tree")
    def test_package_records(self):
        """Every record of the package's results.json is reproduced by at least one check, every row a record cites is
        witnessed by some check (the import A2 and the realisations B3, B4 excepted: they carry no witness after the
        migration), a record the package classed EXACT has only EXACT checks, and every row a check cites that the
        package also cites names the deciding check in its source cell once the ledger carries the tokens."""
        from frc.ledgers import p28_flavour as L
        L.R.verify_all()
        recs = {r["id"]: r for r in json.loads((ROOT / "src" / "28-flavour" / "results.json").read_text(encoding="utf-8"))}
        self.assertEqual(sorted("flv." + f for f in set(L.FAMILY.values()) - NO_RECORD), sorted(recs))
        kinds = {r["id"]: r["kind"] for r in L.R.results}
        witnessed = set()
        for pid, fam in L.FAMILY.items():
            witnessed.update(_rows(L.LEDGER[pid]))
            if fam in NO_RECORD: continue
            self.assertIn(recs["flv." + fam]["kind"], ("EXACT", "MIXED", "APPROX"))
            if recs["flv." + fam]["kind"] == "EXACT": self.assertEqual(kinds[pid], "EXACT", pid)
        package = set()
        for rec in recs.values(): package.update(_rows(rec["rows"]))
        self.assertLessEqual(package - DROPPED_ROWS, witnessed)
        self.assertLessEqual(witnessed - package, ADDED_ROWS)
        led = json.loads((ROOT / "docs" / "28-flavour" / "28-flavour-ledger.json").read_text(encoding="utf-8"))
        keys = {r["label"]: r["key"] for b in led["blocks"] for r in b["rows"] if r["tag"] == "T"}
        source = {r["label"]: re.sub(r"\\allowbreak|\s|\\", "", r.get("source") or "") for b in led["blocks"] for r in b["rows"]}
        if any("pywit{flavour}" in s for s in source.values()):                 # the ledger carries the tokens
            for lab, pid in L.R.predicates.items():
                l = lab.split(":")[1]
                if l in source and keys.get(l):
                    self.assertIn("pywit{flavour}{" + keys[l] + "}{" + l + "}", source[l], (pid, lab))


if __name__ == "__main__":
    unittest.main()
