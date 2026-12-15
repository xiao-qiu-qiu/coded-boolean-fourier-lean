import CBTailCut
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators

namespace CB.Tail

private theorem density_le {x : ℝ} (hx : 4.599 ≤ x) :
    Real.exp (-(x ^ 2) / 2) ≤ 0.000026 := by
  have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hstep : 2.718 * 1.0575 ≤ Real.exp (1 + 0.0575) := by
    rw [Real.exp_add]
    exact mul_le_mul he (by linarith [Real.add_one_le_exp 0.0575]) (by norm_num)
      (Real.exp_pos _).le
  rw [neg_div, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc
    (1 : ℝ) ≤ 0.000026 * (2.718 * 1.0575) ^ 10 := by norm_num
    _ ≤ 0.000026 * Real.exp (1 + 0.0575) ^ 10 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hstep _) (by norm_num)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      norm_num
      nlinarith [sq_nonneg (x - 4.599)]

private theorem gauss_tent : gaussInt tent ≤ 0.000026 := by
  have hcont : Continuous (fun x : ℝ ↦ tent x * Real.exp (-(x ^ 2) / 2)) :=
    tent_cont.mul (by fun_prop)
  calc
    gaussInt tent ≤ ∫ x in (-6 : ℝ)..6, tent x * 0.000026 := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _)
        ((tent_cont.mul continuous_const).intervalIntegrable _ _)
      intro x _
      by_cases hx : tent x = 0
      · simp [hx]
      exact mul_le_mul_of_nonneg_left (density_le (tent_support hx).1.le) (tent_nonneg _)
    _ = _ := by rw [intervalIntegral.integral_mul_const, tent_integral, one_mul]

variable {Ω : Type} [Fintype Ω] {U : Ω → ℝ} {c : ℝ}

theorem expect_tent (hc : 0 ≤ c) (hg : SmoothLaw U c) :
    (𝔼 w, tent (U w)) ≤ c * 0.000026 + 1 / 10 ^ 20 := by
  have hsupp (x : ℝ) (hx : 6 ≤ |x|) : tent x = 0 := by
    by_contra hn
    obtain ⟨hl, hr⟩ := tent_support hn
    rw [abs_of_pos (by linarith : 0 < x)] at hx
    linarith
  have h := hg tent hsupp (fun x ↦ (tent_bound x).trans (by norm_num))
    (fun x y ↦ (tent_lip x y).trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
  linarith only [(abs_le.mp h).2, mul_le_mul_of_nonneg_left gauss_tent hc]

theorem stein_neg (hs : SteinLaw U) : SteinLaw (fun w ↦ -U w) := by
  intro f g L hL hd hl
  have hd' (x : ℝ) : HasDerivAt (fun t ↦ -f (-t)) (g (-x)) x := by
    have h := ((hd (-x)).comp x (hasDerivAt_id' x).neg).neg
    rw [mul_neg_one, neg_neg] at h
    exact h
  have hl' (x y : ℝ) : |g (-x) - g (-y)| ≤ L * |x - y| := by
    simpa only [neg_sub_neg, abs_sub_comm y x] using hl (-x) (-y)
  simpa only [neg_mul, mul_neg] using
    hs (fun x ↦ -f (-x)) (fun x ↦ g (-x)) L hL hd' hl'

theorem smooth_neg (hg : SmoothLaw U c) : SmoothLaw (fun w ↦ -U w) c := by
  intro g hs hb hl
  have he : gaussInt (fun x ↦ g (-x)) = gaussInt g := by
    have h := intervalIntegral.integral_comp_neg (a := -6) (b := 6)
      (fun x : ℝ ↦ g x * Real.exp (-(x ^ 2) / 2))
    simp only [neg_sq, neg_neg] at h
    exact h
  have hl' (x y : ℝ) : |g (-x) - g (-y)| ≤ 10 ^ 22 * |x - y| := by
    simpa only [neg_sub_neg, abs_sub_comm y x] using hl (-x) (-y)
  simpa only [he] using hg (fun x ↦ g (-x))
    (fun x hx ↦ hs (-x) (by rwa [abs_neg])) (fun x ↦ hb (-x)) hl'

end CB.Tail
