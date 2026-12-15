import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace CB

private theorem abs_minorant (x r : ℝ) (hr : 0 ≤ r) :
    12 * r ^ 2 * x ^ 2 - x ^ 4 ≤ 16 * r ^ 3 * |x| := by
  have factor (t : ℝ) (ht : 0 ≤ t) :
      12 * r ^ 2 * t ^ 2 - t ^ 4 ≤ 16 * r ^ 3 * t := by
    rw [← sub_nonneg, show 16 * r ^ 3 * t - (12 * r ^ 2 * t ^ 2 - t ^ 4) =
      t * (t + 4 * r) * (t - 2 * r) ^ 2 by ring]
    exact mul_nonneg (mul_nonneg ht (add_nonneg ht (mul_nonneg (by norm_num) hr)))
      (sq_nonneg _)
  simpa only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs] using factor |x| (abs_nonneg x)

/-- A fourth moment bound gives a lower bound on the absolute first moment. -/
theorem expect_abs_ge {Ω : Type} [Fintype Ω] {X : Ω → ℝ} {v : ℝ}
    (h2 : (𝔼 w, X w ^ 2) = v) (h4 : (𝔼 w, X w ^ 4) ≤ 4 * v ^ 2) :
    (𝔼 w, |X w|) ≥ Real.sqrt v / 2 := by
  rcases le_or_gt v 0 with hv | hv
  · rw [Real.sqrt_eq_zero_of_nonpos hv, zero_div]
    exact Finset.expect_nonneg fun _ _ ↦ abs_nonneg _
  let r := Real.sqrt v
  have hr : 0 < r := Real.sqrt_pos.mpr hv
  have hr2 : r ^ 2 = v := Real.sq_sqrt hv.le
  have havg : (𝔼 w, (12 * r ^ 2 * X w ^ 2 - X w ^ 4)) ≤ 𝔼 w, 16 * r ^ 3 * |X w| :=
    Finset.expect_le_expect fun w _ ↦ abs_minorant (X w) r hr.le
  rw [Finset.expect_sub_distrib, ← Finset.mul_expect, ← Finset.mul_expect, h2] at havg
  rw [← hr2] at h4 havg
  change r / 2 ≤ 𝔼 w, |X w|
  apply le_of_mul_le_mul_left _ (show 0 < 16 * r ^ 3 from mul_pos (by norm_num) (pow_pos hr _))
  linarith only [havg, h4]

end CB
