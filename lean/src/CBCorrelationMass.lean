import CBInterleave
import CBMomentSum
import CBMomentAbs

open Finset
open scoped BigOperators

namespace CB

private theorem block_abs_mean (b : ℕ) :
    Real.sqrt b / 2 ≤ 𝔼 x : Cube (Fin b), |total x| := by
  have h1 : (𝔼 w, bit w) = 0 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
    norm_num [bit]
  have h2 : (𝔼 w, bit w ^ 2) = 1 := by
    simp only [sq, bit_self, Fintype.expect_const]
  have h4 : (𝔼 w, bit w ^ 4) ≤ 4 * (1 : ℝ) ^ 2 := by
    norm_num [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, bit]
  simpa only [total, Fintype.card_fin, mul_one] using
    expect_abs_ge (iid_sum_second (I := Fin b) h1 h2) (iid_sum_fourth_le_four h1 h2 h4)

variable {s b : ℕ} {Y : Cube (Fin b) → Bool}

-- After fixing all other blocks the loss has just two possible weights.
private theorem binary_loss (hbal : (𝔼 x, bit (Y x)) = 0)
    (q : Bool → ℝ) (hq : ∀ z, 0 ≤ q z) :
    (𝔼 x, |total x| * q (Y x)) ≤
      (𝔼 x : Cube (Fin b), |total x|) * 2 * (𝔼 x, q (Y x)) := by
  rw [expect_balanced hbal q, Fintype.expect_eq_sum_div_card q, Fintype.sum_bool,
    Fintype.card_bool, Nat.cast_ofNat]
  calc
    _ ≤ 𝔼 x : Cube (Fin b), |total x| * (q true + q false) := by
      refine expect_le_expect fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      cases Y x
      · exact le_add_of_nonneg_left (hq true)
      · exact le_add_of_nonneg_right (hq false)
    _ = _ := by rw [← expect_mul]; ring

private theorem coordinate_loss (hbal : (𝔼 x, bit (Y x)) = 0)
    (B : Cube (Fin s) → ℝ) (hB : ∀ y, 0 ≤ B y) (i : Fin s) :
    (𝔼 w : Fin s → Cube (Fin b), |total (w i)| * B (fun j ↦ Y (w j))) ≤
      (𝔼 x : Cube (Fin b), |total x|) * 2 * (𝔼 y, B y) := by
  rw [← expect_balanced_pi hbal s B, resample i, resample i (fun w ↦ B (fun j ↦ Y (w j))),
    mul_expect]
  refine expect_le_expect fun w _ ↦ ?_
  have he (x : Cube (Fin b)) :
      (fun j ↦ Y (Function.update w i x j)) = Function.update (fun j ↦ Y (w j)) i (Y x) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  simp only [he, Function.update_self]
  exact binary_loss hbal (fun z ↦ B (Function.update (fun j ↦ Y (w j)) i z))
    (fun _ ↦ hB _)

theorem selected_mass [NeZero s] (hbal : (𝔼 x, bit (Y x)) = 0)
    (sel : Cube (Fin s) → Option (Fin s))
    (hsel : (𝔼 y, if sel y = none then (1 : ℝ) else 0) ≤ 1 / 4) :
    Real.sqrt b / 4 ≤ 𝔼 w : Fin s → Cube (Fin b),
      if sel (fun i ↦ Y (w i)) = none then 0 else 𝔼 i, |total (w i)| := by
  let B (y : Cube (Fin s)) : ℝ := if sel y = none then 1 else 0
  have hB (y) : 0 ≤ B y := by unfold B; split <;> norm_num
  let m := 𝔼 x : Cube (Fin b), |total x|
  have hm : 0 ≤ m := expect_nonneg fun _ _ ↦ abs_nonneg _
  have hsingle (i : Fin s) : (𝔼 w : Fin s → Cube (Fin b), |total (w i)|) = m := by
    rw [resample i]
    simp only [Function.update_self, Fintype.expect_const, m]
  calc
    _ ≤ 𝔼 i : Fin s, 𝔼 w : Fin s → Cube (Fin b),
        (|total (w i)| - |total (w i)| * B (fun j ↦ Y (w j))) := by
      refine le_expect univ_nonempty fun i _ ↦ ?_
      rw [expect_sub_distrib, hsingle]
      have hl : (𝔼 w : Fin s → Cube (Fin b), |total (w i)| * B (fun j ↦ Y (w j))) ≤
          m * 2 * (1 / 4) :=
        (coordinate_loss hbal B hB i).trans (mul_le_mul_of_nonneg_left hsel
          (mul_nonneg hm (by norm_num)))
      have hmean : Real.sqrt b / 2 ≤ m := block_abs_mean b
      linarith only [hl, hmean]
    _ = _ := by
      rw [expect_comm]
      refine expect_congr rfl fun w _ ↦ ?_
      by_cases h : sel (fun i ↦ Y (w i)) = none <;> simp [B, h]

end CB
