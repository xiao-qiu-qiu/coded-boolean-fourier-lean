import CBFourier

open Finset
noncomputable section
namespace CB

def parity {I : Type} [Fintype I] (x : Cube I) : Bool :=
  decide (walsh univ x = 1)

theorem bit_parity {I : Type} [Fintype I] (x : Cube I) :
    bit (parity x) = walsh univ x := by
  have h : walsh univ x * walsh univ x = 1 := by
    simp only [walsh, ← prod_mul_distrib, bit_self, prod_const_one]
  by_cases he : walsh univ x = 1
  · simp [parity, bit, he]
  have hn : walsh univ x = -1 := by
    have hz : (walsh univ x - 1) * (walsh univ x + 1) = 0 := by linarith
    linarith [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr he)]
  norm_num [parity, bit, hn]

def maj {b : ℕ} (x : Cube (Fin b)) : Bool := decide (0 ≤ total x)

theorem total_ne_zero_of_odd {b : ℕ} (hb : Odd b) (x : Cube (Fin b)) : total x ≠ 0 := by
  have h : total x = 2 * ((univ.filter fun i ↦ x i).card : ℝ) - b := by
    have he (i : Fin b) : bit (x i) = 2 * (if x i then (1 : ℝ) else 0) - 1 := by
      cases hx : x i <;> norm_num [bit]
    simp only [total, he, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  intro hz
  have he : 2 * (univ.filter fun i ↦ x i).card = b := by
    exact_mod_cast (sub_eq_zero.mp (h.symm.trans hz))
  obtain ⟨k, hk⟩ := hb
  omega

theorem maj_flip {b : ℕ} (hb : Odd b) (x : Cube (Fin b)) : maj (flip x) = !(maj x) := by
  unfold maj
  rw [total_flip]
  rcases lt_or_gt_of_ne (total_ne_zero_of_odd hb x) with h | h
  · simp [h.not_ge, neg_nonneg.mpr h.le]
  · simp [h.le, (neg_neg_of_pos h).not_ge]

theorem maj_antipodal {b : ℕ} (hb : Odd b) : Antipodal (maj (b := b)) := maj_flip hb

def rotateRead {s b : ℕ} [NeZero s] (Y Z : Cube (Fin b) → Bool)
    (sel : Cube (Fin s) → Option (Fin s)) (g : Cube (Fin s) → Bool)
    (a : Fin s) (negate : Bool) (w : Fin s → Cube (Fin b)) : Bool :=
  match sel (fun i ↦ Y (w i)) with
  | some j => g (fun i ↦ maj (w (i + (j + a))))
  | none => if negate then !(parity (fun i ↦ Z (w i))) else parity (fun i ↦ Z (w i))

end CB
