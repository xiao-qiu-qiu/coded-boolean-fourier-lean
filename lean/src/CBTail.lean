import CBTailGauss
import CBTailStein

open scoped BigOperators

namespace CB
open Tail

private theorem charge_nonneg {b : ℝ} (hb : -1 ≤ b) (x : ℝ) : 0 ≤ charge b x := by
  unfold charge
  rcases le_total x 4.599 with hx | hx
  · rw [cut_left hx, mul_zero]
  refine mul_nonneg ?_ (cut_nonneg x)
  have h : 4 * 3 ≤ x * (1.001 * x + b) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  linarith

private theorem tail_pointwise (x : ℝ) :
    (if 23 / 5 ≤ |x| then
        (1001 / 1000) * (x + 299 / 500) ^ 2 + (4 / 3 + 1 / 100) * (1 / 500) ^ 2
      else 0) ≤ charge 1.51 x + charge (-0.88) (-x) := by
  have hp : 0 ≤ charge 1.51 x := charge_nonneg (by norm_num) _
  have hn : 0 ≤ charge (-0.88) (-x) := charge_nonneg (by norm_num) _
  split
  next hx =>
    rcases le_abs.mp hx with hx | hx
    · refine le_add_of_le_of_nonneg ?_ hn
      rw [charge, cut_right (by linarith : 4.6 ≤ x), mul_one]
      linarith
    · refine le_add_of_nonneg_of_le hp ?_
      rw [charge, cut_right (by linarith : 4.6 ≤ -x), mul_one]
      linarith
  next => exact add_nonneg hp hn

variable {Ω : Type} [Fintype Ω]

/-- Two-sided quadratic tail cost under Stein and smooth Gaussian comparison. -/
theorem tail_bill (U : Ω → ℝ) (c : ℝ) (hc : 38 / 100 ≤ c)
    (hs : SteinLaw U) (hg : SmoothLaw U c) :
    (𝔼 x, if 23 / 5 ≤ |U x| then
      (1001 / 1000) * (U x + 299 / 500) ^ 2 + (4 / 3 + 1 / 100) * (1 / 500) ^ 2
    else 0) ≤ c * (27 / 100000) := by
  have hc₀ : 0 ≤ c := by linarith
  have hp := expect_charge hs (b := 1.51) (by norm_num)
  have hn := expect_charge (stein_neg hs) (b := -0.88) (by norm_num)
  calc
    _ ≤ 𝔼 x, (charge 1.51 (U x) + charge (-0.88) (-U x)) :=
      Finset.expect_le_expect fun x _ ↦ tail_pointwise (U x)
    _ ≤ _ := by
      rw [Finset.expect_add_distrib]
      linarith only [hc, hp, hn, expect_tent hc₀ hg, expect_tent hc₀ (smooth_neg hg)]

end CB
