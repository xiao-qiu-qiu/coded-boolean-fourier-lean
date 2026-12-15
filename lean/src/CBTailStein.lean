import CBTailCut
import Mathlib.Algebra.Order.BigOperators.Expect

open scoped BigOperators

noncomputable section
namespace CB.Tail

private def test (b x : ℝ) : ℝ := (1.001 * x + b) * cut x

private def slope (b x : ℝ) : ℝ := 1.001 * cut x + (1.001 * x + b) * tent x

def charge (b x : ℝ) : ℝ := (x * (1.001 * x + b) - 1.001) * cut x

private theorem test_deriv (b x : ℝ) : HasDerivAt (test b) (slope b x) x := by
  have h := (((hasDerivAt_id' x).const_mul 1.001).add_const b).mul (cut_deriv x)
  rw [mul_one] at h
  exact h

private theorem weighted_lip {b : ℝ} (hb : |b| ≤ 2) (x y : ℝ) :
    |(1.001 * x + b) * tent x - (1.001 * y + b) * tent y| ≤ 30000000 * |x - y| := by
  have bound (s t : ℝ) (hs : tent s ≠ 0) :
      |(1.001 * s + b) * tent s - (1.001 * t + b) * tent t| ≤ 30000000 * |s - t| := by
    obtain ⟨hl, hr⟩ := tent_support hs
    have hcoeff : |1.001 * s + b| ≤ 7 := by
      obtain ⟨h₁, h₂⟩ := abs_le.mp hb
      rw [abs_le]
      constructor <;> linarith
    rw [show (1.001 * s + b) * tent s - (1.001 * t + b) * tent t =
      (1.001 * s + b) * (tent s - tent t) + 1.001 * (s - t) * tent t by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1.001)]
    have hfirst := mul_le_mul hcoeff (tent_lip s t) (abs_nonneg _) (by norm_num)
    have hsecond := mul_le_mul_of_nonneg_left (tent_bound t)
      (show 0 ≤ 1.001 * |s - t| by positivity)
    linarith only [hfirst, hsecond, abs_nonneg (s - t)]
  by_cases hx : tent x = 0
  · by_cases hy : tent y = 0
    · rw [hx, hy, mul_zero, mul_zero, sub_zero, abs_zero]
      positivity
    rw [abs_sub_comm, abs_sub_comm x y]
    exact bound y x hy
  exact bound x y hx

private theorem slope_lip {b : ℝ} (hb : |b| ≤ 2) (x y : ℝ) :
    |slope b x - slope b y| ≤ 10 ^ 8 * |x - y| := by
  unfold slope
  rw [add_sub_add_comm, ← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1.001)]
  linarith only [cut_lip x y, weighted_lip hb x y, abs_nonneg (x - y)]

theorem expect_charge {Ω : Type} [Fintype Ω] {U : Ω → ℝ} (hs : SteinLaw U)
    {b : ℝ} (hb : |b| ≤ 2) :
    (𝔼 w, charge b (U w)) ≤ (4.6046 + b) * (𝔼 w, tent (U w)) + 10 * 10 ^ 8 / 10 ^ 55 := by
  have hstein := (abs_le.mp (hs (test b) (slope b) (10 ^ 8) (by norm_num)
    (test_deriv b) (slope_lip hb))).2
  have hpoint (x : ℝ) :
      charge b x ≤ (4.6046 + b) * tent x + (x * test b x - slope b x) := by
    have h : (1.001 * x + b) * tent x ≤ (4.6046 + b) * tent x := by
      by_cases hx : tent x = 0
      · simp [hx]
      exact mul_le_mul_of_nonneg_right (by linarith [(tent_support hx).2]) (tent_nonneg _)
    unfold charge test slope
    linarith only [h]
  calc
    _ ≤ 𝔼 w, ((4.6046 + b) * tent (U w) + (U w * test b (U w) - slope b (U w))) :=
      Finset.expect_le_expect fun w _ ↦ hpoint (U w)
    _ ≤ _ := by
      rw [Finset.expect_add_distrib, ← Finset.mul_expect]
      exact add_le_add le_rfl hstein

end CB.Tail
