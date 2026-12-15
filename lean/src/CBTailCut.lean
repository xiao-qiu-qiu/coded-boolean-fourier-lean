import CBLaw
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace CB.Tail

/-- The triangular density on [4.599, 4.6] has area one. -/
def tent (x : ℝ) : ℝ := max (2000 - 4000000 * |x - 4.5995|) 0

def cut (x : ℝ) : ℝ := ∫ t in (4.599 : ℝ)..x, tent t

theorem tent_cont : Continuous tent := by
  unfold tent
  fun_prop

theorem tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_right _ _

theorem tent_bound (x : ℝ) : |tent x| ≤ 2000 := by
  rw [abs_of_nonneg (tent_nonneg x)]
  exact max_le (by linarith [abs_nonneg (x - 4.5995)]) (by norm_num)

theorem tent_lip (x y : ℝ) : |tent x - tent y| ≤ 4000000 * |x - y| := by
  unfold tent
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4000000)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simpa only [sub_sub_sub_cancel_right, abs_sub_comm y x] using
    abs_abs_sub_abs_le_abs_sub (y - 4.5995) (x - 4.5995)

theorem tent_support {x : ℝ} (hx : tent x ≠ 0) : 4.599 < x ∧ x < 4.6 := by
  have h : 0 < 2000 - 4000000 * |x - 4.5995| :=
    lt_of_not_ge fun h ↦ hx (max_eq_right h)
  constructor
  · linarith [neg_le_abs (x - 4.5995)]
  · linarith [le_abs_self (x - 4.5995)]

theorem cut_deriv (x : ℝ) : HasDerivAt cut (tent x) x :=
  intervalIntegral.integral_hasDerivAt_right (tent_cont.intervalIntegrable _ _)
    tent_cont.aestronglyMeasurable.stronglyMeasurableAtFilter tent_cont.continuousAt

theorem cut_lip (x y : ℝ) : |cut x - cut y| ≤ 2000 * |x - y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (cut_deriv t).hasDerivWithinAt)
      (fun t _ ↦ (Real.norm_eq_abs _).trans_le (tent_bound t))
      (Set.mem_univ y) (Set.mem_univ x)

private theorem tent_area : (∫ t in (4.599 : ℝ)..4.6, tent t) = 1 := by
  have left : (∫ t in (4.599 : ℝ)..4.5995, tent t) = 1 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ 2000000 * (t - 4.599) ^ 2) _ (tent_cont.intervalIntegrable _ _)]
    · norm_num
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (4.599 : ℝ) ≤ 4.5995)] at hx
    have hx' : tent x = 4000000 * (x - 4.599) := by
      unfold tent
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2), max_eq_left (by linarith [hx.1])]
      ring
    rw [hx']
    convert (((hasDerivAt_id' x).sub_const 4.599).pow 2).const_mul 2000000 using 1
    ring
  have right : (∫ t in (4.5995 : ℝ)..4.6, tent t) = 1 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ -2000000 * (t - 4.6) ^ 2) _ (tent_cont.intervalIntegrable _ _)]
    · norm_num
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (4.5995 : ℝ) ≤ 4.6)] at hx
    have hx' : tent x = -4000000 * (x - 4.6) := by
      unfold tent
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1), max_eq_left (by linarith [hx.2])]
      ring
    rw [hx']
    convert (((hasDerivAt_id' x).sub_const 4.6).pow 2).const_mul (-2000000) using 1
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (tent_cont.intervalIntegrable _ 4.5995) (tent_cont.intervalIntegrable _ _), left, right]
  norm_num

private theorem tent_zero_interval {a b : ℝ} (hab : a ≤ b)
    (h : b ≤ 4.599 ∨ 4.6 ≤ a) : (∫ t in a..b, tent t) = 0 := by
  have he : Set.EqOn tent (fun _ ↦ (0 : ℝ)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    change tent t = 0
    by_contra hn
    obtain ⟨hl, hr⟩ := tent_support hn
    rcases h with h | h <;> linarith [ht.1, ht.2]
  rw [intervalIntegral.integral_congr he]
  simp

theorem cut_left {x : ℝ} (hx : x ≤ 4.599) : cut x = 0 := by
  rw [cut, intervalIntegral.integral_symm, tent_zero_interval hx (Or.inl le_rfl), neg_zero]

theorem cut_right {x : ℝ} (hx : 4.6 ≤ x) : cut x = 1 := by
  rw [cut, ← intervalIntegral.integral_add_adjacent_intervals
    (tent_cont.intervalIntegrable _ 4.6) (tent_cont.intervalIntegrable _ _),
    tent_area, tent_zero_interval hx (Or.inr le_rfl), add_zero]

theorem cut_nonneg (x : ℝ) : 0 ≤ cut x := by
  rcases le_total x 4.599 with hx | hx
  · exact (cut_left hx).ge
  exact intervalIntegral.integral_nonneg hx fun t _ ↦ tent_nonneg t

theorem tent_integral : (∫ t in (-6 : ℝ)..6, tent t) = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ cut_deriv x)
    (tent_cont.intervalIntegrable _ _), cut_left (by norm_num : (-6 : ℝ) ≤ 4.599),
    cut_right (by norm_num : (4.6 : ℝ) ≤ 6), sub_zero]

end CB.Tail
