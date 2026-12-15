import CBTable
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Translated bins and the two parts of the cost estimate. -/

open Finset
open scoped BigOperators

noncomputable section
namespace CB
namespace Bins

def center (j : ℕ) : ℝ := -23/5 + 1/500 + j/250

def mid (j : Fin 2300) : ℝ := center j.val + 3/5

def star : Fin 2300 := 1000

theorem mid_star : mid star = 1/500 := by
  norm_num [mid, center, star]

theorem center_bounds (j : Fin 2300) :
    |center j.val| ≤ 26/5 ∧ |mid j| ≤ 5.198 := by
  have hj : (j.val : ℝ) ≤ 2299 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hn : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
  unfold mid center
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith

-- The floor fixes the convention at shared endpoints.
def locate (u : ℝ) : Option (Fin 2300) :=
  if h : -23/5 ≤ u ∧ u < 23/5 then
    some ⟨⌊250 * (u + 23/5)⌋₊, (Nat.floor_lt' (by decide)).mpr (by
      norm_num
      linarith [h.2])⟩
  else none

theorem locate_iff (u : ℝ) (j : Fin 2300) :
    locate u = some j ↔ center j.val - 1/500 ≤ u ∧ u < center j.val + 1/500 := by
  have hj : (j.val : ℝ) ≤ 2299 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hn : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
  unfold locate center
  split
  · rename_i h
    rw [Option.some.injEq, Fin.ext_iff]
    change ⌊250 * (u + 23/5)⌋₊ = j.val ↔ _
    rw [Nat.floor_eq_iff (by linarith [h.1] : 0 ≤ 250 * (u + 23/5))]
    constructor <;> intro h' <;> constructor <;> linarith [h'.1, h'.2]
  · rename_i h
    refine iff_of_false (by simp) fun h' => h ?_
    constructor <;> linarith [h'.1, h'.2]

def tag (u : ℝ) := locate (u - 3/5)

def pick (u : ℝ) := (locate u).getD star

theorem tag_iff (u : ℝ) (j : Fin 2300) :
    tag u = some j ↔ mid j - 1/500 ≤ u ∧ u < mid j + 1/500 := by
  rw [tag, locate_iff, mid]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem outside {u : ℝ} (h : locate u = none) : 23/5 ≤ |u| := by
  by_contra! hu
  obtain ⟨hl, hr⟩ := abs_lt.mp hu
  have hin : -23/5 ≤ u ∧ u < 23/5 := ⟨by linarith, hr⟩
  simp [locate, hin] at h

-- The Gaussian ratio of the two windows increases by exp (0.0024) per bin.
def ratio (j : ℕ) : ℝ := Real.exp (3/5 * center j + 9/50)

theorem ratio_step (j : ℕ) : 0.0024 * ratio j ≤ ratio (j+1) - ratio j := by
  have he : ratio (j+1) = Real.exp 0.0024 * ratio j := by
    unfold ratio center
    rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  rw [he, le_sub_iff_add_le, ← add_one_mul]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
    (Real.exp_pos _).le

theorem ratio_end : ratio 2300 ≤ 20 := by
  have hexp : Real.exp 3 ≤ (2.72 : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 2.72)) 3
    rw [← Real.exp_nat_mul] at h
    rw [Nat.cast_ofNat, mul_one] at h
    exact h
  have he : ratio 2300 = Real.exp 3 / Real.exp 0.0588 := by
    rw [← Real.exp_sub]
    norm_num [ratio, center]
  rw [he, div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp 0.0588]

theorem ratio_sum : (∑ j : Fin 2300, ratio j.val) ≤ 20 / 0.0024 := by
  have h := sum_le_sum (s := range 2300) (fun j _ => ratio_step j)
  rw [← mul_sum, sum_range_sub] at h
  rw [Fin.sum_univ_eq_sum_range, le_div_iff₀ (by norm_num : (0 : ℝ) < 0.0024), mul_comm]
  exact h.trans ((sub_le_self _ (Real.exp_pos _).le).trans ratio_end)

variable {Ω : Type} [Fintype Ω] (U : Ω → ℝ)

def p (j : Fin 2300) := mass (fun x => locate (U x)) (some j)
def q (j : Fin 2300) := mass (fun x => tag (U x)) (some j)

def window (a : ℝ) : ℝ :=
  𝔼 x, if a - 1/500 ≤ U x ∧ U x < a + 1/500 then (1 : ℝ) else 0

theorem p_window (j : Fin 2300) : p U j = window U (center j.val) := by
  unfold p mass window
  simp only [locate_iff]

theorem q_window (j : Fin 2300) : q U j = window U (mid j) := by
  unfold q mass window
  simp only [tag_iff]

theorem ratio_bound (c : ℝ) (j : Fin 2300) (hq : 0 < q U j)
    (hu : p U j ≤ c * (0.00405 * Real.exp (-(center j.val ^ 2)/2)))
    (hl : c * (0.00395 * Real.exp (-(mid j ^ 2)/2)) ≤ q U j) :
    p U j / q U j ≤ 0.00405 / 0.00395 * ratio j.val := by
  have he : Real.exp (-(center j.val ^ 2)/2) =
      ratio j.val * Real.exp (-(mid j ^ 2)/2) := by
    unfold ratio mid
    rw [← Real.exp_add]
    congr 1
    ring
  rw [div_le_iff₀ hq]
  refine hu.trans ?_
  rw [he]
  calc
    _ = 0.00405 / 0.00395 * ratio j.val *
        (c * (0.00395 * Real.exp (-(mid j ^ 2)/2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl
      (mul_nonneg (by norm_num) (Real.exp_pos _).le)

theorem sum_p_div_q (h : ∀ j, p U j / q U j ≤ 0.00405 / 0.00395 * ratio j.val) :
    (∑ j, p U j / q U j) ≤ 8550 := by
  refine (sum_le_sum (fun j _ => h j)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left ratio_sum (by norm_num :
    (0 : ℝ) ≤ 0.00405 / 0.00395)).trans (by norm_num)

def cap : ℝ := (1001/1000 + 4/3 + 1/100) * (1/500)^2

def tail (u : ℝ) : ℝ := if 23/5 ≤ |u| then toll (u + 299/500) else 0

theorem local_cap {u : ℝ} {j : Fin 2300} (h : locate u = some j) :
    toll (u + 3/5 - mid j) ≤ cap := by
  obtain ⟨hl, hr⟩ := (locate_iff u j).mp h
  have hd : |u + 3/5 - mid j| ≤ 1/500 := by
    rw [abs_le, mid]
    constructor <;> linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hs
  unfold cap toll
  linarith

-- The tail indicator also includes the left endpoint of the central region.
theorem pointwise (hq : ∀ j, 0 < q U j) (u : ℝ) :
    toll (u + 3/5 - mid (pick u)) / q U (pick u) ≤
      cap * (∑ j : Fin 2300, (if locate u = some j then (1 : ℝ) else 0) / q U j) +
        tail u / q U star := by
  cases h : locate u with
  | none =>
    have he : pick u = star := by simp [pick, h]
    rw [he, mid_star, show u + 3/5 - 1/500 = u + 299/500 by ring]
    simp [tail, outside h]
  | some j =>
    have he : pick u = j := by simp [pick, h]
    have ht : 0 ≤ tail u := by
      unfold tail toll
      split <;> positivity
    rw [he]
    refine le_add_of_le_of_nonneg ?_ (div_nonneg ht (hq star).le)
    simp only [Option.some.injEq, ite_div, zero_div, sum_ite_eq, mem_univ, ↓reduceIte,
      ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (local_cap h) (hq j).le

theorem bill_bound (hq : ∀ j, 0 < q U j) (hsum : (∑ j, p U j / q U j) ≤ 8550)
    (ht : (𝔼 x, tail (U x)) / q U star ≤ 0.06853) :
    (𝔼 x, toll (U x + 3/5 - mid (pick (U x))) / q U (pick (U x))) ≤ 15/100 := by
  have h := expect_le_expect (s := univ) fun x _ => pointwise U hq (U x)
  rw [expect_add_distrib, ← mul_expect, expect_sum_comm, ← expect_div] at h
  simp_rw [← expect_div] at h
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hsum
    (by norm_num [cap] : 0 ≤ cap)) ht).trans (by norm_num [cap]))

end Bins

open Bins in
/-- Construct the translated-bin table from the two-sided window and tail estimates. -/
theorem table_of_bounds {Ω : Type} [Fintype Ω] [Nonempty Ω] (U : Ω → ℝ) (c : ℝ)
    (hc : 38/100 ≤ c)
    (hw : ∀ a : ℝ, |a| ≤ 26/5 →
      let w := 𝔼 x, if a - 1/500 ≤ U x ∧ U x < a + 1/500 then (1 : ℝ) else 0
      c * (0.00395 * Real.exp (-(a^2)/2)) ≤ w ∧ w ≤ c * (0.00405 * Real.exp (-(a^2)/2)))
    (hlo : ∀ a : ℝ, |a| ≤ 5.198 →
      2/(10 : ℝ)^9 ≤ (38/100) * (0.00395 * Real.exp (-(a^2)/2)))
    (h0 : (0.00394 : ℝ) ≤ 0.00395 * Real.exp (-((1/500)^2)/2))
    (htail : (𝔼 x, if 23/5 ≤ |U x| then toll (U x + 299/500) else 0) ≤ c * (27/100000)) :
    Nonempty (Table U 2300) := by
  have hcpos : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hl (j : Fin 2300) : c * (0.00395 * Real.exp (-(mid j ^ 2)/2)) ≤ q U j := by
    rw [q_window]
    exact (hw _ ((center_bounds j).2.trans (by norm_num))).1
  have hf (j : Fin 2300) : 2/(10 : ℝ)^9 ≤ q U j := by
    exact (hlo _ (center_bounds j).2).trans ((mul_le_mul_of_nonneg_right hc
      (mul_nonneg (by norm_num) (Real.exp_pos _).le)).trans (hl j))
  have hq (j : Fin 2300) : 0 < q U j := lt_of_lt_of_le (by norm_num) (hf j)
  have hstar : c * 0.00394 ≤ q U star := by
    have h := hl star
    rw [mid_star] at h
    exact (mul_le_mul_of_nonneg_left h0 hcpos.le).trans h
  have ht : (𝔼 x, tail (U x)) / q U star ≤ 0.06853 := by
    rw [div_le_iff₀ (hq star)]
    refine htail.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hstar
      (by norm_num : (0 : ℝ) ≤ 0.06853)))
    linarith
  have hsum : (∑ j, p U j / q U j) ≤ 8550 := by
    apply sum_p_div_q
    intro j
    apply ratio_bound U c j (hq j) _ (hl j)
    rw [p_window]
    exact (hw _ (center_bounds j).1).2
  refine ⟨{
    label := fun x => tag (U x)
    pick := fun x => Bins.pick (U x)
    mid := Bins.mid
    close := ?_
    freq := hf
    bill := bill_bound U hq hsum ht
    label_eq := fun _ _ he => congrArg tag he
    pick_eq := fun _ _ he => congrArg Bins.pick he
  }⟩
  intro x j hx
  obtain ⟨hlower, hupper⟩ := (tag_iff (U x) j).mp hx
  rw [abs_le]
  constructor <;> linarith

end CB
