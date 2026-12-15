import CBCyclicDef
import CBInterleave

open Finset
open scoped BigOperators
noncomputable section
namespace CB

variable {s b : ℕ}

private def orient (x : Cube (Fin b)) (z : Bool) : Cube (Fin b) :=
  if maj x = z then x else flip x

private theorem orient_maj (hb : Odd b) (x : Cube (Fin b)) (z : Bool) :
    maj (orient x z) = z := by
  unfold orient
  split
  · assumption
  next h =>
    rw [maj_flip hb]
    cases z <;> cases he : maj x <;> simp_all

private theorem orient_back (hb : Odd b) (x : Cube (Fin b)) (z : Bool) :
    orient (orient x z) (maj x) = x := by
  rw [orient, orient_maj hb]
  by_cases h : maj x = z
  · simp [orient, h]
  · simp [orient, h, Ne.symm h, flip, funext_iff]

private theorem orient_total (hb : Odd b) (x : Cube (Fin b)) (z : Bool) :
    total (orient x z) = bit z * |total x| := by
  have he (u : Cube (Fin b)) : total u = bit (maj u) * |total u| := by
    by_cases h : 0 ≤ total u
    · simp [maj, h, bit, abs_of_nonneg h]
    · simp [maj, h, bit, abs_of_neg (lt_of_not_ge h)]
  have ha : |total (orient x z)| = |total x| := by
    unfold orient
    split <;> simp [total_flip]
  exact (he (orient x z)).trans (by rw [orient_maj hb, ha])

-- Swap the vector of majorities with an auxiliary word and keep all unsigned blocks.
private theorem expect_orient (hb : Odd b) (F : (Fin s → Cube (Fin b)) → ℝ) :
    (𝔼 w, F w) = 𝔼 w : Fin s → Cube (Fin b), 𝔼 y : Cube (Fin s),
      F (fun i ↦ orient (w i) (y i)) := by
  let swap : (Fin s → Cube (Fin b)) × Cube (Fin s) → (Fin s → Cube (Fin b)) × Cube (Fin s) :=
    fun p ↦ (fun i ↦ orient (p.1 i) (p.2 i), fun i ↦ maj (p.1 i))
  have hinv : Function.Involutive swap := by
    intro p
    simp only [swap, orient_back hb, orient_maj hb]
  calc
    _ = 𝔼 w, 𝔼 _ : Cube (Fin s), F w := by simp only [Fintype.expect_const]
    _ = _ := by
      rw [← expect_product', ← expect_product']
      exact Fintype.expect_bijective swap hinv.bijective (fun p ↦ F p.1)
        (fun p ↦ F (swap p).1) (fun p ↦ by rw [hinv])

private theorem total_blocks (x : Cube (Fin (s * b))) :
    total x = ∑ i : Fin s, total (block x i) := by
  let e : Fin s × Fin b ≃ Fin (s * b) :=
    (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm b s)))
  unfold total
  rw [← e.sum_comp (fun k ↦ bit (x k)), Fintype.sum_prod_type]
  rfl

private theorem corr_blocks (F : (Fin s → Cube (Fin b)) → Bool) :
    corr (fun x ↦ F (block x)) = 𝔼 w, bit (F w) * ∑ i, total (w i) := by
  simp only [corr, total_blocks]
  exact expect_block (fun w ↦ bit (F w) * ∑ i, total (w i))

variable [NeZero s]

private theorem weighted_shift (g : Cube (Fin s) → Bool) (d : Fin s → ℝ) (k : Fin s) :
    (𝔼 y : Cube (Fin s), bit (g (fun i ↦ y (i + k))) * ∑ i, bit (y i) * d i) =
      𝔼 y, bit (g y) * ∑ i, bit (y i) * d (i + k) := by
  let e := Equiv.addRight k
  rw [← expect_precomp e (fun y ↦ bit (g y) * ∑ i, bit (y i) * d (i + k))]
  refine expect_congr rfl fun y _ ↦ ?_
  rw [← Equiv.sum_comp e (fun i ↦ bit (y i) * d i)]
  rfl

private theorem weighted_average (g : Cube (Fin s) → Bool) (d : Fin s → ℝ) (j : Fin s) :
    (𝔼 y : Cube (Fin s), 𝔼 a, bit (g (fun i ↦ y (i + (j + a)))) * ∑ i, bit (y i) * d i) =
      (𝔼 i, d i) * corr g := by
  have hd (i : Fin s) : (𝔼 a, d (i + (j + a))) = 𝔼 a, d a :=
    Fintype.expect_equiv ((Equiv.addLeft j).trans (Equiv.addLeft i)) _ d (fun _ ↦ rfl)
  rw [expect_comm]
  simp_rw [weighted_shift g d]
  rw [expect_comm, corr, mul_expect]
  refine expect_congr rfl fun y _ ↦ ?_
  rw [← mul_expect, expect_sum_comm]
  simp only [← mul_expect, hd, ← sum_mul, total]
  ring

private theorem fallback_cancel (z : Bool) (r : ℝ) :
    (𝔼 n : Bool, bit (if n then !z else z) * r) = 0 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  simp

private theorem average_word (hb : Odd b) (Y Z : Cube (Fin b) → Bool)
    (hY : ∀ x, Y (flip x) = Y x) (sel : Cube (Fin s) → Option (Fin s))
    (g : Cube (Fin s) → Bool) (w : Fin s → Cube (Fin b)) :
    (𝔼 y : Cube (Fin s), 𝔼 a, 𝔼 n,
      bit (rotateRead Y Z sel g a n (fun i ↦ orient (w i) (y i))) *
        ∑ i, total (orient (w i) (y i))) =
    (if sel (fun i ↦ Y (w i)) = none then 0 else 𝔼 i, |total (w i)|) * corr g := by
  have ho (x : Cube (Fin b)) (z : Bool) : Y (orient x z) = Y x := by
    unfold orient
    split <;> simp [hY]
  simp only [rotateRead, ho, orient_maj hb, orient_total hb]
  cases h : sel (fun i ↦ Y (w i)) with
  | none => simp only [fallback_cancel, expect_const_zero, ite_true, zero_mul]
  | some j =>
    simp only [Fintype.expect_const, reduceCtorEq, ↓reduceIte]
    exact weighted_average g (fun i ↦ |total (w i)|) j

theorem rotateRead_average (hb : Odd b) (Y Z : Cube (Fin b) → Bool)
    (hY : ∀ x, Y (flip x) = Y x) (sel : Cube (Fin s) → Option (Fin s))
    (g : Cube (Fin s) → Bool) :
    (𝔼 a, 𝔼 n, corr (fun x ↦ rotateRead Y Z sel g a n (block x))) =
      (𝔼 w : Fin s → Cube (Fin b),
        if sel (fun i ↦ Y (w i)) = none then 0 else 𝔼 i, |total (w i)|) * corr g := by
  simp_rw [corr_blocks, expect_comm (univ : Finset Bool) (univ : Finset (Fin s → Cube (Fin b)))]
  rw [expect_comm, expect_orient hb, expect_mul]
  exact expect_congr rfl fun w _ ↦ average_word hb Y Z hY sel g w

end CB
