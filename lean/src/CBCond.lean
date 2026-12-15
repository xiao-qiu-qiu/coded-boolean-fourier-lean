import CBMoment
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Ring

/-! Conditional means on a finite uniform space, with arbitrary observation type. -/

open scoped BigOperators

namespace CB

variable {Ω A : Type} [Fintype Ω] (F : Ω → A) (X : Ω → ℝ)

open Classical in
/-- Average on the fiber of `F` at `a`, with value zero on an empty fiber. -/
noncomputable def condMean (a : A) : ℝ :=
  𝔼 w ∈ Finset.univ.filter (fun w => F w = a), X w

/-- Testing against any function of the observation preserves the mean. -/
theorem condMean_tower (g : A → ℝ) :
    (𝔼 x, g (F x) * condMean F X (F x)) = 𝔼 x, g (F x) * X x := by
  classical
  have hF : ∀ w ∈ Finset.univ, F w ∈ Finset.univ.image F :=
    fun _ hw => Finset.mem_image_of_mem F hw
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  apply congrArg (· / (Fintype.card Ω : ℝ))
  refine (Finset.sum_fiberwise_of_maps_to' hF (fun a => g a * condMean F X a)).symm.trans ?_
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to hF (fun w => g (F w) * X w))
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, Finset.sum_const, condMean, Finset.card_smul_expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [(Finset.mem_filter.mp hw).2]

/-- The tangent to the fourth power at `m` is a global lower bound. -/
private lemma fourth_tangent (m x : ℝ) : 4 * m ^ 3 * x - 3 * m ^ 4 ≤ x ^ 4 := by
  rw [← sub_nonneg]
  have h : x ^ 4 - (4 * m ^ 3 * x - 3 * m ^ 4) =
      (x - m) ^ 2 * ((x + m) ^ 2 + 2 * m ^ 2) := by ring
  rw [h]
  exact mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (sq_nonneg _)))

/-- Conditioning contracts the fourth moment. -/
theorem condMean_fourth_le :
    (𝔼 x, (condMean F X (F x)) ^ 4) ≤ 𝔼 x, (X x) ^ 4 := by
  let m := condMean F X
  calc
    _ = 𝔼 x, (4 * m (F x) ^ 3 * m (F x) - 3 * m (F x) ^ 4) := by
      refine Finset.expect_congr rfl fun x _ => ?_
      dsimp [m]
      ring
    _ = 𝔼 x, (4 * m (F x) ^ 3 * X x - 3 * m (F x) ^ 4) := by
      rw [Finset.expect_sub_distrib, Finset.expect_sub_distrib,
        condMean_tower F X (fun a => 4 * m a ^ 3)]
    _ ≤ _ := Finset.expect_le_expect fun x _ => fourth_tangent (m (F x)) (X x)

/-- Any predictor based on `F` gives a lower bound on the conditional second moment. -/
theorem condMean_variational (g : A → ℝ) :
    (𝔼 x, (2 * g (F x) * X x - (g (F x)) ^ 2)) ≤ 𝔼 x, (condMean F X (F x)) ^ 2 := by
  rw [Finset.expect_sub_distrib, ← condMean_tower F X (fun a => 2 * g a),
    ← Finset.expect_sub_distrib]
  refine Finset.expect_le_expect fun x _ => ?_
  rw [← sub_nonneg]
  have h (u v : ℝ) : v ^ 2 - (2 * u * v - u ^ 2) = (v - u) ^ 2 := by ring
  rw [h]
  exact sq_nonneg _

variable [Nonempty Ω] {I : Type} [Fintype I] [DecidableEq I]

/-- Resample one coordinate at a time, keeping all other observations fixed. -/
theorem condMean_tower_sum (g : (I → A) → ℝ) :
    (𝔼 x : I → Ω, g (fun i => F (x i)) * (∑ i, condMean F X (F (x i)))) =
      𝔼 x : I → Ω, g (fun i => F (x i)) * (∑ i, X (x i)) := by
  simp only [Finset.mul_sum, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (resample i _).trans (Eq.trans ?_ (resample i _).symm)
  refine Finset.expect_congr rfl fun x _ => ?_
  have obs (w : Ω) : (fun j => F (Function.update x i w j)) =
      Function.update (F ∘ x) i (F w) := Function.comp_update F x i w
  simp only [Function.update_self, obs]
  exact condMean_tower F X (fun a => g (Function.update (F ∘ x) i a))

end CB
