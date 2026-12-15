import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic

/-!
Arrange the word as a 5 by 7 array. Count the minority bits in its two
vectors of line parities. Flipping whole rows and columns randomizes these
vectors independently up to global flips, which preserve minority counts.
-/

namespace CB

open scoped BigOperators

namespace Necklace

open Finset

private abbrev Bits (n : ℕ) := Fin n → Fin 2

private def weight {n : ℕ} (x : Bits n) : ℕ := ∑ i, (x i).val

private def minority {n : ℕ} (x : Bits n) : ℕ := min (weight x) (n - weight x)

private theorem minority_translate {n : ℕ} (x : Bits n) (b : Fin 2) :
    minority (fun i => x i + b) = minority x := by
  rcases (show ∀ t : Fin 2, t = 0 ∨ t = 1 by decide) b with rfl | rfl
  · simp
  have h : weight (fun i => x i + 1) + weight x = n := by
    unfold weight
    rw [← sum_add_distrib]
    simp [show ∀ t : Fin 2, (t + 1).val + t.val = 1 by decide]
  unfold minority
  rw [Nat.sub_eq_of_eq_add h.symm, Nat.sub_eq_of_eq_add' h.symm, min_comm]

private theorem minority_permute {n : ℕ} (x : Bits n) (e : Equiv.Perm (Fin n)) :
    minority (fun i => x (e i)) = minority x := by
  have h : weight (fun i => x (e i)) = weight x :=
    Equiv.sum_comp e fun i => (x i).val
  rw [minority, h, minority]

private def setBits (n : ℕ) : Finset (Fin n) ≃ Bits n where
  toFun s i := if i ∈ s then 1 else 0
  invFun x := univ.filter fun i => x i = 1
  left_inv s := by ext i; simp
  right_inv x := by
    funext i
    simp only [mem_filter, mem_univ, true_and]
    exact (show ∀ t : Fin 2, (if t = 1 then 1 else 0 : Fin 2) = t by decide) (x i)

private theorem sum_minority (n : ℕ) (f : ℕ → ℤ) :
    (∑ x : Bits n, f (minority x)) =
      ∑ k ∈ range (n + 1), n.choose k • f (min k (n - k)) := by
  have h (s : Finset (Fin n)) : weight (setBits n s) = s.card := by
    simp [weight, setBits, apply_ite Fin.val]
  rw [← (setBits n).sum_comp (fun x => f (minority x)), ← powerset_univ, sum_powerset]
  simp only [minority, h, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  simpa only [card_univ, Fintype.card_fin] using
    sum_powersetCard k (univ : Finset (Fin n)) (fun j => f (min j (n - j)))

-- With antipodal vectors identified, the positive cells have weights
-- 1 + 21 + 5 * (7 + 21) + 10 * 35 = 512 out of 16 * 64.
private def select (i j : ℕ) : Bool :=
  (i == 0 && (j == 0 || j == 2)) ||
  (i == 1 && (j == 1 || j == 2)) ||
  (i == 2 && j == 3)

private def score (b : Bool) : ℤ := if b then 1 else -1

private theorem mask_sum :
    (∑ r : Bits 5, ∑ c : Bits 7, score (select (minority r) (minority c))) = 0 := by
  rw [sum_minority 5 (fun i => ∑ c : Bits 7, score (select i (minority c)))]
  simp_rw [fun i => sum_minority 7 (fun j => score (select i j))]
  simp only [sum_range_succ, sum_range_zero, nsmul_eq_mul]
  decide +kernel

private def parity {m n : ℕ} (x : Fin m → Bits n) : Bits m := fun i => ∑ j, x i j

private theorem parity_permute {m n : ℕ} (x : Fin m → Bits n)
    (e : Equiv.Perm (Fin m)) (d : Equiv.Perm (Fin n)) :
    minority (parity (fun i j => x (e i) (d j))) = minority (parity x) := by
  rw [← minority_permute (parity x) e]
  exact congrArg minority (funext fun i => Equiv.sum_comp d (x (e i)))

private theorem parity_flip {m n : ℕ} (x : Fin m → Bits n) :
    minority (parity (fun i j => x i j + 1)) = minority (parity x) := by
  unfold parity
  simp only [sum_add_distrib, minority_translate]

-- Each row flip changes its own parity since n is odd. Column flips add
-- the same bit to every row parity, so the minority count ignores them.
private theorem parity_mask {m n : ℕ} (x : Fin m → Bits n) (r : Bits m) (c : Bits n)
    (hn : ∀ t : Fin 2, n • t = t) :
    minority (parity (fun i j => x i j + (r i + c j))) =
      minority (parity x + r) := by
  unfold parity
  simp only [← add_assoc, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    hn, minority_translate, Pi.add_def]

private abbrev Grid := Fin 5 → Bits 7

private def readout (x : Grid) : Bool :=
  select (minority (parity x)) (minority (parity (Function.swap x)))

private def mask (p : Bits 5 × Bits 7) : Grid := fun i j => p.1 i + p.2 j

private theorem readout_mask (x : Grid) (r : Bits 5) (c : Bits 7) :
    readout (x + mask (r, c)) =
      select (minority (parity x + r)) (minority (parity (Function.swap x) + c)) := by
  have ht : Function.swap (x + mask (r, c)) =
      fun j i => Function.swap x j i + (c j + r i) := by
    funext j i
    exact congrArg (x i j + ·) (add_comm (r i) (c j))
  unfold readout
  rw [ht, parity_mask (Function.swap x) c r (by decide)]
  exact congrArg (fun k => select k _) (parity_mask x r c (by decide))

private theorem sum_masks (x : Grid) :
    (∑ p : Bits 5 × Bits 7, score (readout (x + mask p))) = 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [readout_mask]
  calc
    _ = ∑ r : Bits 5, ∑ c : Bits 7, score (select (minority r) (minority c)) := by
      refine (sum_congr rfl fun r _ => Equiv.sum_comp (Equiv.addLeft (parity (Function.swap x)))
        (fun c => score (select (minority (parity x + r)) (minority c)))).trans ?_
      exact Equiv.sum_comp (Equiv.addLeft (parity x))
        (fun r => ∑ c : Bits 7, score (select (minority r) (minority c)))
    _ = 0 := mask_sum

private theorem sum_zero_of_translates {A B : Type} [AddCommGroup A] [Fintype A]
    [Fintype B] [Nonempty B] (f : A → ℤ) (g : B → A)
    (h : ∀ x, ∑ b, f (x + g b) = 0) : ∑ x, f x = 0 := by
  have he (b : B) : ∑ x, f (x + g b) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addRight (g b)) f
  have hz : (∑ b, ∑ x, f (x + g b)) = 0 := by rw [sum_comm]; simp_rw [h, sum_const_zero]
  simp only [he, sum_const, card_univ, nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Int.natCast_ne_zero.mpr Fintype.card_ne_zero)

private def index : Fin 5 × Fin 7 ≃ Fin 35 where
  toFun p := ⟨(21 * p.1.val + 15 * p.2.val) % 35, Nat.mod_lt _ (by decide)⟩
  invFun k := (⟨k.val % 5, Nat.mod_lt _ (by decide)⟩, ⟨k.val % 7, Nat.mod_lt _ (by decide)⟩)
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private def grid : (Fin 35 → Bool) ≃ Grid :=
  (Equiv.arrowCongr index.symm finTwoEquiv.symm).trans (Equiv.curry _ _ _)

private theorem flip (x : Fin 35 → Bool) :
    readout (grid (fun i => !(x i))) = readout (grid x) := by
  have h : grid (fun i => !(x i)) = fun i j => grid x i j + 1 := by
    funext i j
    exact (show ∀ b, finTwoEquiv.symm (!b) = finTwoEquiv.symm b + 1 by decide) (x (index (i, j)))
  rw [h]
  exact congrArg₂ select (parity_flip (grid x)) (parity_flip (Function.swap (grid x)))

private theorem rotate (x : Fin 35 → Bool) :
    readout (grid (fun i => x (i + 1))) = readout (grid x) := by
  have hi : ∀ (i : Fin 5) (j : Fin 7), index (i, j) + 1 = index (i + 1, j + 1) := by
    decide
  have h : grid (fun i => x (i + 1)) = fun i j => grid x (i + 1) (j + 1) := by
    funext i j
    exact congrArg (fun k => finTwoEquiv.symm (x k)) (hi i j)
  rw [h]
  exact congrArg₂ select
    (parity_permute (grid x) (Equiv.addRight 1) (Equiv.addRight 1))
    (parity_permute (Function.swap (grid x)) (Equiv.addRight 1) (Equiv.addRight 1))

private theorem balanced :
    (𝔼 x, if readout (grid x) then (1 : ℝ) else -1) = 0 := by
  have hz : (∑ x, score (readout (grid x))) = 0 :=
    (Equiv.sum_comp grid (fun y => score (readout y))).trans
      (sum_zero_of_translates (fun y => score (readout y)) mask sum_masks)
  have hs (b : Bool) : (score b : ℝ) = if b then 1 else -1 := by
    cases b <;> simp [score]
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [← hs, ← Int.cast_sum, hz, Int.cast_zero, zero_div]

end Necklace

open Necklace in
/-- An even, cyclically invariant and balanced Boolean selector on 35 bits. -/
theorem necklace_base : ∃ ξ : (Fin 35 → Bool) → Bool,
    (∀ x, ξ (fun i => !(x i)) = ξ x) ∧
    (∀ x, ξ (fun i => x (i + 1)) = ξ x) ∧
    (𝔼 x, (if ξ x then (1 : ℝ) else -1)) = 0 :=
  ⟨fun x => readout (grid x), flip, rotate, balanced⟩

end CB
