import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Degrees via linear combinations of functions on small coordinate sets. -/
open Finset
open scoped BigOperators
noncomputable section
namespace CB

abbrev Cube (I : Type) := I → Bool

def bit (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem bit_not (b : Bool) : bit (!b) = -bit b := by cases b <;> simp [bit]

@[simp] theorem bit_self (b : Bool) : bit b * bit b = 1 := by cases b <;> simp [bit]

theorem bit_inj : Function.Injective bit := by
  intro b c
  cases b <;> cases c <;> norm_num [bit]

variable {I J A : Type} {d e : ℕ}

inductive Low (d : ℕ) : (Cube I → ℝ) → Prop
  | onSet (s : Finset I) (hs : s.card ≤ d) (f : Cube I → ℝ)
      (hf : ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y) : Low d f
  | add {f g} (hf : Low d f) (hg : Low d g) : Low d (fun x => f x + g x)

def Cost (d : ℕ) (F : Cube I → A) : Prop :=
  ∀ g : A → ℝ, Low d (fun x => g (F x))

namespace Low
variable {f g : Cube I → ℝ}

theorem congr (hf : Low d f) (h : ∀ x, f x = g x) : Low d g := funext h ▸ hf

theorem const (d : ℕ) (a : ℝ) : Low d (fun _ : Cube I => a) :=
  .onSet ∅ (by simp) _ (by intros; rfl)

theorem full [Fintype I] (f : Cube I → ℝ) : Low (Fintype.card I) f :=
  .onSet univ (by simp) _ fun _ _ h => congrArg f (funext fun i => h i (mem_univ i))

theorem mono (hf : Low d f) (h : d ≤ e) : Low e f := by
  induction hf with
  | onSet s hs f hf => exact .onSet s (hs.trans h) f hf
  | add _ _ ha hb => exact ha.add hb

theorem mul (hf : Low d f) (hg : Low e g) : Low (d + e) (fun x => f x * g x) := by
  classical
  induction hf with
  | add _ _ ha hb => exact (ha.add hb).congr fun x => (add_mul ..).symm
  | onSet s hs f hf =>
    induction hg with
    | add _ _ ha hb => exact (ha.add hb).congr fun x => (mul_add ..).symm
    | onSet t ht g hg =>
      refine .onSet (s ∪ t) ((card_union_le ..).trans (Nat.add_le_add hs ht)) _ ?_
      intro x y h
      rw [hf x y (fun i hi => h i (mem_union_left _ hi)),
          hg x y (fun i hi => h i (mem_union_right _ hi))]

theorem scale (hf : Low d f) (a : ℝ) : Low d (fun x => a * f x) := by
  simpa only [zero_add] using (const 0 a).mul hf

theorem sub (hf : Low d f) (hg : Low d g) : Low d (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem sum (s : Finset J) (F : J → Cube I → ℝ) (h : ∀ i ∈ s, Low d (F i)) :
    Low d (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (I := I) d 0)
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem prod (s : Finset J) (F : J → Cube I → ℝ) (h : ∀ i ∈ s, Low d (F i)) :
    Low (s.card * d) (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (I := I) 0 1)
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    simp only [prod_insert ha]
    exact (h a (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem reindex (hf : Low d f) (p : I → J) : Low d (fun x : Cube J => f (x ∘ p)) := by
  classical
  induction hf with
  | add _ _ ha hb => exact ha.add hb
  | onSet s hs f hf =>
    exact .onSet (s.image p) (card_image_le.trans hs) _ fun x y h =>
      hf _ _ fun i hi => h (p i) (mem_image_of_mem _ hi)

end Low

namespace Cost
variable {F : Cube I → A}

theorem mono (h : Cost d F) (hle : d ≤ e) : Cost e F := fun g => (h g).mono hle

theorem map (h : Cost d F) (p : A → J) : Cost d (fun x => p (F x)) := fun g => h (g ∘ p)

theorem reindex (h : Cost d F) (p : I → J) :
    Cost d (fun x : Cube J => F (x ∘ p)) := fun g => (h g).reindex p

theorem of_bit {f : Cube I → Bool} (h : Low d (fun x => bit (f x))) : Cost d f := by
  intro g
  apply ((h.scale ((g true - g false) / 2)).add
    (Low.const _ ((g true + g false) / 2))).congr
  intro x
  cases f x <;> simp [bit] <;> ring

theorem onSet [Fintype I] (s : Finset J) (G : J → Cube I → A)
    (h : ∀ j ∈ s, Cost d (G j)) (g : (J → A) → ℝ)
    (hg : ∀ x y, (∀ i ∈ s, x i = y i) → g x = g y) :
    Low (s.card * d) (fun x => g (fun j => G j x)) := by
  classical
  let T := fun (x : Cube I) (j : s) => G j (x)
  let extend (t : s → A) (i : J) := if hi : i ∈ s then t ⟨i, hi⟩ else G i (fun _ => false)
  let cell (t : s → A) (j : s) (x : Cube I) : ℝ := if G j x = t j then 1 else 0
  have hp (t : s → A) : Low (s.card * d) (fun x => ∏ j : s, cell t j x) := by
    simpa only [card_univ, Fintype.card_coe] using
      (Low.prod (d := d) univ (cell t) fun j _ =>
        h j j.property (fun a => if a = t j then 1 else 0))
  apply (Low.sum (univ.image T) (fun t x => g (extend t) * ∏ j : s, cell t j x)
    (fun t _ => (hp t).scale _)).congr
  intro x
  rw [sum_eq_single_of_mem (T x) (mem_image_of_mem _ (mem_univ _))]
  · simp only [cell, T, ite_true, prod_const_one, mul_one]
    exact hg _ _ fun i hi => by simp [extend, hi]
  · intro t _ hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    rw [prod_eq_zero (mem_univ j) (by simp [cell, Ne.symm hj, T] : cell t j x = 0), mul_zero]

theorem tuple [Fintype I] [Fintype J] (G : J → Cube I → A) (h : ∀ j, Cost d (G j)) :
    Cost (Fintype.card J * d) (fun x j => G j x) := by
  intro g
  simpa only [card_univ] using onSet univ G (fun j _ => h j) g
    (fun _ _ he => congrArg g (funext fun j => he j (mem_univ _)))

end Cost

theorem Low.comp [Fintype J] {f : Cube I → ℝ} (hf : Low d f)
    (G : I → Cube J → Bool) (h : ∀ i, Cost e (G i)) :
    Low (d * e) (fun x => f (fun i => G i x)) := by
  induction hf with
  | add _ _ ha hb => exact ha.add hb
  | onSet s hs f hf =>
    exact (Cost.onSet s G (fun j _ => h j) f hf).mono (Nat.mul_le_mul_right _ hs)

end CB
