import CBMoment
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace CB

variable {Ω I : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] [DecidableEq I]
variable {X : Ω → ℝ} {v : ℝ}

private theorem expect_insert (X : Ω → ℝ) {s : Finset I} {i : I} (hi : i ∉ s)
    (g : ℝ → ℝ) :
    (𝔼 x : I → Ω, g (∑ j ∈ insert i s, X (x j))) =
      𝔼 x : I → Ω, 𝔼 w, g (X w + ∑ j ∈ s, X (x j)) := by
  rw [resample i]
  refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_insert hi, Function.update_self]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (show j ≠ i from fun e ↦ hi (e ▸ hj))]

private theorem mean_sum (s : Finset I) (h1 : (𝔼 w, X w) = 0) :
    (𝔼 x : I → Ω, ∑ i ∈ s, X (x i)) = 0 := by
  rw [Finset.expect_sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [resample i]
  simp only [Function.update_self, h1, Finset.expect_const_zero]

private theorem second_sum (s : Finset I) (h1 : (𝔼 w, X w) = 0)
    (h2 : (𝔼 w, X w ^ 2) = v) :
    (𝔼 x : I → Ω, (∑ i ∈ s, X (x i)) ^ 2) = s.card * v := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    refine (expect_insert X hi (fun z ↦ z ^ 2)).trans ?_
    simp only [add_sq, Finset.expect_add_distrib, ← Finset.expect_mul, ← Finset.mul_expect,
      Fintype.expect_const, h1, h2, mul_zero, zero_mul, add_zero, ih,
      Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    ring

private theorem fourth_sum (s : Finset I) (h1 : (𝔼 w, X w) = 0)
    (h2 : (𝔼 w, X w ^ 2) = v) :
    (𝔼 x : I → Ω, (∑ i ∈ s, X (x i)) ^ 4) =
      3 * (s.card * v) ^ 2 + s.card * ((𝔼 w, X w ^ 4) - 3 * v ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have expand (a b : ℝ) : (a + b) ^ 4 =
        a ^ 4 + 4 * a ^ 3 * b + 6 * a ^ 2 * b ^ 2 + 4 * a * b ^ 3 + b ^ 4 := by ring
    refine (expect_insert X hi (fun z ↦ z ^ 4)).trans ?_
    simp only [expand, Finset.expect_add_distrib, ← Finset.expect_mul, ← Finset.mul_expect,
      Fintype.expect_const, h1, h2, mul_zero, zero_mul, add_zero, mean_sum s h1,
      second_sum s h1 h2, ih, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    ring

theorem iid_sum_mean (h1 : (𝔼 w, X w) = 0) :
    (𝔼 x : I → Ω, ∑ i, X (x i)) = 0 :=
  mean_sum Finset.univ h1

theorem iid_sum_second (h1 : (𝔼 w, X w) = 0) (h2 : (𝔼 w, X w ^ 2) = v) :
    (𝔼 x : I → Ω, (∑ i, X (x i)) ^ 2) = Fintype.card I * v := by
  simpa only [Finset.card_univ] using second_sum (Finset.univ : Finset I) h1 h2

theorem iid_sum_fourth (h1 : (𝔼 w, X w) = 0) (h2 : (𝔼 w, X w ^ 2) = v) :
    (𝔼 x : I → Ω, (∑ i, X (x i)) ^ 4) =
      3 * (Fintype.card I * v) ^ 2 + Fintype.card I * ((𝔼 w, X w ^ 4) - 3 * v ^ 2) := by
  simpa only [Finset.card_univ] using fourth_sum (Finset.univ : Finset I) h1 h2

theorem iid_sum_fourth_le (h1 : (𝔼 w, X w) = 0) (h2 : (𝔼 w, X w ^ 2) = v)
    (h4 : (𝔼 w, X w ^ 4) ≤ 4 * v ^ 2) :
    (𝔼 x : I → Ω, (∑ i, X (x i)) ^ 4) ≤
      3 * (Fintype.card I * v) ^ 2 + Fintype.card I * v ^ 2 := by
  rw [iid_sum_fourth h1 h2]
  refine add_le_add le_rfl ?_
  exact mul_le_mul_of_nonneg_left ((sub_le_iff_le_add).2
    (h4.trans_eq (by ring))) (Nat.cast_nonneg _)

theorem iid_sum_fourth_le_four (h1 : (𝔼 w, X w) = 0) (h2 : (𝔼 w, X w ^ 2) = v)
    (h4 : (𝔼 w, X w ^ 4) ≤ 4 * v ^ 2) :
    (𝔼 x : I → Ω, (∑ i, X (x i)) ^ 4) ≤ 4 * (Fintype.card I * v) ^ 2 := by
  have hn : (Fintype.card I : ℝ) ≤ (Fintype.card I : ℝ) ^ 2 := by
    rw [← Nat.cast_pow, Nat.cast_le]
    exact Nat.le_self_pow (by decide) _
  refine (iid_sum_fourth_le h1 h2 h4).trans ?_
  calc
    _ ≤ 3 * (Fintype.card I * v) ^ 2 + (Fintype.card I : ℝ) ^ 2 * v ^ 2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
    _ = _ := by ring

end CB
