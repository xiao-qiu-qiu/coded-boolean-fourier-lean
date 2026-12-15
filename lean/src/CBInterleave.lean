import CBFourier
import CBMoment
import Mathlib.Logic.Equiv.Fin.Basic

/-! Interleaved blocks and uniform substitution of balanced Boolean functions. -/

open Finset
open scoped BigOperators
noncomputable section
namespace CB

variable {s b : ℕ}

/-- Block `i`, position `j` occupies coordinate `i + s * j`. -/
def blockIndex (i : Fin s) (j : Fin b) : Fin (s * b) :=
  Fin.cast (Nat.mul_comm b s) (finProdFinEquiv (j, i))

theorem blockIndex_val (i : Fin s) (j : Fin b) :
    (blockIndex i j).val = i.val + s * j.val := rfl

def block (x : Cube (Fin (s * b))) (i : Fin s) (j : Fin b) : Bool :=
  x (blockIndex i j)

def blockEquiv (s b : ℕ) : Cube (Fin (s * b)) ≃ (Fin s → Cube (Fin b)) :=
  let e : Fin s × Fin b ≃ Fin (s * b) :=
    (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm b s)))
  (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

theorem expect_block (g : (Fin s → Cube (Fin b)) → ℝ) :
    (𝔼 x, g (block x)) = 𝔼 w, g w :=
  Fintype.expect_equiv (blockEquiv s b) _ _ fun _ => rfl

theorem Cost.block {A : Type} {d : ℕ} {f : Cube (Fin b) → A} (h : Cost d f) (i : Fin s) :
    Cost d (fun x : Cube (Fin (s * b)) => f (CB.block x i)) :=
  h.reindex (blockIndex i)

private theorem val_next {n : ℕ} [NeZero n] (i : Fin n) :
    (i + 1).val = (i.val + 1) % n := Nat.add_mod_mod i.val 1 n

variable [NeZero s] [NeZero b]

-- A carry into the next column rotates just block zero.
theorem block_rotate (x : Cube (Fin (s * b))) :
    block (fun k => x (k + 1)) = fun i =>
      Function.update (block x) 0 (fun j => block x 0 (j + 1)) (i + 1) := by
  funext i j
  by_cases hi : i.val + 1 = s
  · have hz : i + 1 = 0 := Fin.ext (by rw [val_next, hi, Nat.mod_self, Fin.val_zero])
    rw [hz, Function.update_self]
    apply congrArg x
    apply Fin.ext
    rw [val_next, blockIndex_val, blockIndex_val, Fin.val_zero, zero_add, val_next,
      ← Nat.mul_mod_mul_left, Nat.mul_add, Nat.mul_one, Nat.add_right_comm, hi, Nat.add_comm]
  · have hlt : i.val + 1 < s := lt_of_le_of_ne i.isLt hi
    have hv : (i + 1).val = i.val + 1 := by rw [val_next, Nat.mod_eq_of_lt hlt]
    have hn : i + 1 ≠ 0 := by
      intro h
      rw [h, Fin.val_zero] at hv
      exact Nat.succ_ne_zero _ hv.symm
    rw [Function.update_of_ne hn]
    apply congrArg x
    apply Fin.ext
    rw [val_next, blockIndex_val, Nat.add_right_comm, ← hv, ← blockIndex_val,
      Nat.mod_eq_of_lt (blockIndex (i + 1) j).isLt]

theorem cyclic_block (F : (Fin s → Cube (Fin b)) → Bool)
    (inner : ∀ w i, F (Function.update w i (fun j => w i (j + 1))) = F w)
    (outer : ∀ w, F (fun i => w (i + 1)) = F w) :
    Cyclic (fun x => F (block x)) := by
  intro x
  dsimp only
  rw [block_rotate, outer, inner]

theorem Cyclic.block_comp {f : Cube (Fin s) → Bool} {g : Cube (Fin b) → Bool}
    (hf : Cyclic f) (hg : Cyclic g) :
    Cyclic (fun x => f (fun i => g (block x i))) := by
  apply cyclic_block (fun w => f (fun i => g (w i)))
  · intro w i
    apply congrArg f
    funext k
    by_cases h : k = i
    · subst k
      rw [Function.update_self, hg (w i)]
    · rw [Function.update_of_ne h]
  · exact fun w => hf (fun i => g (w i))

variable {I : Type} [Fintype I] [DecidableEq I] {Y : Cube I → Bool}

theorem expect_balanced (hY : (𝔼 x, bit (Y x)) = 0) (f : Bool → ℝ) :
    (𝔼 x, f (Y x)) = 𝔼 y, f y := by
  have hf (z : Bool) : f z = (f true - f false) / 2 * bit z + (f true + f false) / 2 := by
    cases z <;> simp [bit] <;> ring
  calc
    _ = 𝔼 x, ((f true - f false) / 2 * bit (Y x) + (f true + f false) / 2) :=
      expect_congr rfl fun x _ => hf (Y x)
    _ = _ := by
      rw [expect_add_distrib, ← mul_expect, hY, mul_zero, zero_add, Fintype.expect_const,
        Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]

/-- Independent balanced block outputs give the uniform law on Boolean words. -/
theorem expect_balanced_pi (hY : (𝔼 x, bit (Y x)) = 0) (s : ℕ) (g : Cube (Fin s) → ℝ) :
    (𝔼 x : Fin s → Cube I, g (fun i => Y (x i))) = 𝔼 y, g y := by
  let cell (a b : Bool) : ℝ := if b = a then 1 else 0
  have expand : g = fun z => ∑ y, g y * ∏ i, cell (y i) (z i) := by
    funext z
    rw [sum_eq_single_of_mem z (mem_univ _)]
    · simp [cell]
    · intro y _ hy
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      rw [prod_eq_zero (mem_univ i) (by simp [cell, Ne.symm hi] : cell (y i) (z i) = 0),
        mul_zero]
  rw [expand, expect_sum_comm, expect_sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← mul_expect, ← mul_expect, expect_prod_pi (fun i w => cell (y i) (Y w)),
    expect_prod_pi (fun i => cell (y i))]
  exact congrArg (g y * ·) (prod_congr rfl fun i _ => expect_balanced hY (cell (y i)))

end CB
