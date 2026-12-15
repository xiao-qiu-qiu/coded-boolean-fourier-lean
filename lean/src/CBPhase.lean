import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace CB

noncomputable section

abbrev M : ℕ := 1000
def h : ℝ := 1 / 500

def center (k : Fin M) (z : ℤ) : ℝ :=
  4 * h * z + (k.val : ℝ) * (4 * h) / M

/-- In units of `4 * h / M`, a cell has width 1000 and includes its left endpoint. -/
def round (k : Fin M) (x : ℝ) : ℤ :=
  ⌊(125000 * x + 500 - k.val) / 1000⌋

def inside (k : Fin M) (x : ℝ) : Prop :=
  |x - center k (round k x)| < h

instance (k : Fin M) (x : ℝ) : Decidable (inside k x) :=
  inferInstanceAs (Decidable (|x - center k (round k x)| < h))

theorem round_eq_of_inside {k : Fin M} {x y : ℝ}
    (hx : inside k x) (hxy : |x - y| ≤ h) : round k x = round k y := by
  obtain ⟨hl, hr⟩ := abs_lt.mp hx
  obtain ⟨ha, hb⟩ := abs_le.mp hxy
  norm_num [center, h, M] at hl hr ha hb
  symm
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith

/- For `125000 * x + 500 = q + t`, with `0 ≤ t < 1`, the phase
   `k = (q - j) mod 1000` has signed error `(j + t - 500) / 125000`. -/
private def phase (q : ℤ) (j : Fin M) : Fin M :=
  ⟨((q - j.val) % 1000).toNat, by unfold M; omega⟩

private lemma phase_involutive (q : ℤ) : Function.Involutive (phase q) := by
  intro j
  apply Fin.ext
  have hj : j.val < 1000 := j.isLt
  unfold phase
  dsimp only
  omega

private lemma phase_error (x t : ℝ) (q : ℤ) (he : 125000 * x + 500 = q + t)
    (ht : 0 ≤ t) (ht' : t < 1) (j : Fin M) :
    x - center (phase q j) (round (phase q j) x) = (j.val + t - 500) / 125000 := by
  let z := (q - j.val) / 1000
  have hq : ((phase q j).val : ℝ) + 1000 * (z : ℝ) = (q : ℝ) - j.val := by
    have hi : ((phase q j).val : ℤ) + 1000 * z = q - j.val := by
      dsimp [phase, z]
      omega
    exact_mod_cast hi
  have hj : (j.val : ℝ) ≤ 999 := by exact_mod_cast (show j.val ≤ 999 from Nat.le_of_lt_succ j.isLt)
  have hj' : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hz : round (phase q j) x = z := by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  rw [hz]
  norm_num [center, h, M]
  linarith

private lemma phase_average (x : ℝ) (f : ℝ → ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧
      (𝔼 k : Fin M, f (x - center k (round k x))) =
        (∑ j ∈ range M, f (((j : ℝ) + t - 500) / 125000)) / 1000 := by
  let q := ⌊125000 * x + 500⌋
  let t := 125000 * x + 500 - q
  have ht : 0 ≤ t := sub_nonneg.mpr (Int.floor_le _)
  have ht' : t < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  have he : 125000 * x + 500 = q + t := (add_sub_cancel _ _).symm
  refine ⟨t, ht, ht', ?_⟩
  symm
  have hc : (Fintype.card (Fin M) : ℝ) = 1000 := by norm_num [M]
  rw [← Fin.sum_univ_eq_sum_range, ← hc, ← Fintype.expect_eq_sum_div_card]
  apply Fintype.expect_bijective (phase q) (phase_involutive q).bijective
  intro j
  rw [phase_error x t q he ht ht']

/-- The squared progression splits into its squared mean and its variance. -/
private lemma grid_sum (u t : ℝ) (n : ℕ) :
    (∑ j ∈ range n, (u + ((j : ℝ) + t - 500) / 125000)^2) =
      n * ((u + (((n : ℝ) - 1) / 2 + t - 500) / 125000)^2 +
        ((n : ℝ)^2 - 1) / (12 * 125000^2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem phase_lower (x : ℝ) :
    (0.179 : ℝ) ≤ 𝔼 k : Fin M,
      if inside k x then (x + 3/5 - center k (round k x))^2 else 0 := by
  obtain ⟨t, ht, ht', he⟩ := phase_average x
    (fun d ↦ if |d| < h then (3/5 + d)^2 else 0)
  have shift (a b : ℝ) : a + 3/5 - b = 3/5 + (a - b) := by ring
  simp only [inside, shift]
  rw [he]
  -- These 499 indices stay strictly inside even when the grid hits a boundary.
  let f (j : ℕ) := if |((j : ℝ) + t - 500) / 125000| < h then
    (3/5 + ((j : ℝ) + t - 500) / 125000)^2 else 0
  have hsub : Ico 251 750 ⊆ range M := by
    intro j hj
    exact mem_range.mpr (lt_trans (mem_Ico.mp hj).2 (by unfold M; omega))
  have hsum : (∑ j ∈ Ico 251 750, f j) ≤ ∑ j ∈ range M, f j := by
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro j _ _
    unfold f
    split
    · exact sq_nonneg _
    · exact le_rfl
  have hmid : (∑ j ∈ Ico 251 750, f j) =
      ∑ j ∈ Ico (251 : ℕ) 750, (3/5 + ((j : ℝ) + t - 500) / 125000)^2 := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨hl, hr⟩ := mem_Ico.mp hj
    have h₁ : (251 : ℝ) ≤ j := by exact_mod_cast hl
    have h₂ : (j : ℝ) ≤ 749 := by exact_mod_cast Nat.le_of_lt_succ hr
    apply ite_eq_left
    unfold h
    rw [abs_lt]
    constructor <;> linarith
  refine le_trans ?_ (div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 1000))
  rw [hmid, sum_Ico_eq_sub _ (by omega), grid_sum, grid_sum]
  norm_num
  linarith only [ht, sq_nonneg t]

theorem phase_upper (x u : ℝ) :
    (𝔼 k : Fin M, (u + x - center k (round k x))^2) ≤
      (1 + 1/1000)*u^2 + (4/3 + 1/100)*h^2 := by
  obtain ⟨t, ht, ht', he⟩ := phase_average x (fun d ↦ (u + d)^2)
  simp only [add_sub_assoc]
  rw [he, grid_sum]
  norm_num [M, h]
  -- Absorb the mean error by completing the square, using `t * (1 - t) ≥ 0`.
  linarith only [sq_nonneg (u - 1000 * ((t - 1/2) / 125000)),
    mul_nonneg ht (sub_nonneg.mpr ht'.le)]

end

end CB
