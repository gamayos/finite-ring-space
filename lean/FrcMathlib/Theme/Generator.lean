import Mathlib

/-!
# FrcMathlib.Theme.Generator — the chart of the generator (20:X3 [chart], 19 December 2026)

In the continuum chart a nonconstant mode is `x^(−1/2 + it)` on the half-line `x > 0`, and the generator takes the form
`−i(x ∂_x + ½)`: it multiplies `x^(−1/2 + it)` by the height `t`.
-/

open Complex

namespace FRC.Chart.Generator

/-- 20:X3 [chart] — `−i(x·d/dx + ½)` multiplies the chart of a mode `x^(−1/2 + it)` by `t`, for every `x > 0` and real `t`. -/
theorem chart_generator_eigen (t : ℝ) {x : ℝ} (hx : 0 < x) :
    -I * ((x : ℂ) * deriv (fun y : ℝ => (y : ℂ) ^ ((-1 / 2 : ℂ) + t * I)) x
        + (1 / 2 : ℂ) * (x : ℂ) ^ ((-1 / 2 : ℂ) + t * I))
      = t * (x : ℂ) ^ ((-1 / 2 : ℂ) + t * I) := by
  set s : ℂ := (-1 / 2 : ℂ) + t * I with hs
  have hs0 : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hs] at this
  have hd := (hasDerivAt_ofReal_cpow_const (x := x) hx.ne' hs0).deriv
  rw [hd]
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hpow : (x : ℂ) * (x : ℂ) ^ (s - 1) = (x : ℂ) ^ s := by
    rw [cpow_sub _ _ hx0, cpow_one]; field_simp
  have hk : -I * (s + 1 / 2) = (t : ℂ) := by
    rw [hs]
    have hI : I * I = -1 := I_mul_I
    linear_combination (-(t : ℂ)) * hI
  calc -I * ((x : ℂ) * (s * (x : ℂ) ^ (s - 1)) + 1 / 2 * (x : ℂ) ^ s)
      = -I * (s + 1 / 2) * (x : ℂ) ^ s := by
        rw [show (x : ℂ) * (s * (x : ℂ) ^ (s - 1)) = s * ((x : ℂ) * (x : ℂ) ^ (s - 1)) by ring, hpow]; ring
    _ = t * (x : ℂ) ^ s := by rw [hk]

end FRC.Chart.Generator
