import CBTable
import CBPhase

open Finset
open scoped BigOperators
open scoped Classical
noncomputable section
namespace CB

abbrev Word (m b : ℕ) := Fin m → Option (Fin b)

structure Packing (m b : ℕ) where
  words : Finset (Word m b)
  slot : Word m b → Fin b → Fin m
  hit : ∀ y ∈ words, ∀ j, y (slot y j) = some j
  sep : ∀ y ∈ words, ∀ z ∈ words, ∀ i k, (∀ l, l ≠ i → l ≠ k → y l = z l) → y = z

variable {Ω : Type} [Fintype Ω] {m b : ℕ} {U : Ω → ℝ}

def leafSum (U : Ω → ℝ) (z : Fin m → Ω) := ∑ i, U (z i)

def allMatch (t : Table U b) (y : Word m b) (z : Fin m → Ω) : Prop :=
  (fun i => t.label (z i)) = y

def partialMatch (t : Table U b) (y : Word m b) (i : Fin m) (z : Fin m → Ω) : Prop :=
  ∀ l, l ≠ i → t.label (z l) = y l

def cut (t : Table U b) (j : Fin b) (i : Fin m) (z : Fin m → Ω) :=
  leafSum U z - U (z i) - 3/5 + t.mid j

def predict (k : Fin M) (x : ℝ) := center k (round k x)

variable (t : Table U b) (p : Packing m b) (k : Fin M)

def outer (y : Word m b) (u : Ω) (z : Fin m → Ω) :=
  partialMatch t y (p.slot y (t.pick u)) z

def inner (y : Word m b) (z : Fin m → Ω) :=
  allMatch t y z ∧ inside k (leafSum U z - 3/5)

def active (y : Word m b) (u : Ω) (z : Fin m → Ω) :=
  outer t p y u z ∧ ¬inner t k y z

def guess (y : Word m b) (u : Ω) (z : Fin m → Ω) :=
  predict k (cut t (t.pick u) (p.slot y (t.pick u)) z)

def base (U : Ω → ℝ) (u : Ω) (z : Fin m → Ω) := U u + leafSum U z

def report (u : Ω) (z : Fin m → Ω) (w : Ω) : ℝ :=
  base U u z + ∑ y ∈ p.words, if active t p k y u z then
    guess t p k y u z + U w - base U u z else 0

theorem inner_outer {y : Word m b} {z : Fin m → Ω} (hB : inner t k y z) (u : Ω) :
    outer t p y u z := fun i _ => congrFun hB.1 i

theorem inner_guess {y : Word m b} (hy : y ∈ p.words) {z : Fin m → Ω}
    (hB : inner t k y z) (u : Ω) :
    guess t p k y u z = predict k (leafSum U z - 3/5) := by
  unfold guess predict
  apply congrArg (center k)
  symm
  apply round_eq_of_inside hB.2
  let i := p.slot y (t.pick u)
  have hlabel : t.label (z i) = some (t.pick u) := (congrFun hB.1 i).trans (p.hit y hy _)
  have he : leafSum U z - 3/5 - cut t (t.pick u) i z = U (z i) - t.mid (t.pick u) := by
    unfold cut
    ring
  rw [he]
  exact t.close _ _ hlabel

theorem active_unique {y y' : Word m b} (hy : y ∈ p.words) (hy' : y' ∈ p.words)
    {u : Ω} {z : Fin m → Ω} (ha : active t p k y u z) (ha' : active t p k y' u z) : y = y' :=
  p.sep y hy y' hy' (p.slot y (t.pick u)) (p.slot y' (t.pick u))
    fun i hi hi' => (ha.1 i hi).symm.trans (ha'.1 i hi')

theorem report_apply (g : ℝ → ℝ) (u : Ω) (z : Fin m → Ω) (w : Ω) :
    g (report t p k u z w) = g (base U u z) + ∑ y ∈ p.words,
      if active t p k y u z then g (guess t p k y u z + U w) - g (base U u z) else 0 := by
  unfold report
  by_cases hA : ∃ y ∈ p.words, active t p k y u z
  · obtain ⟨y, hy, ha⟩ := hA
    have hzero (y' : Word m b) (hy' : y' ∈ p.words) (hne : y' ≠ y) :
        ¬active t p k y' u z := fun ha' => hne (active_unique t p k hy' hy ha' ha)
    rw [sum_eq_single_of_mem y hy (fun y' hy' hne => ite_eq_right (hzero y' hy' hne)),
        sum_eq_single_of_mem y hy (fun y' hy' hne => ite_eq_right (hzero y' hy' hne))]
    simp only [ite_eq_left ha, add_sub_cancel]
  · have hzero (y : Word m b) (hy : y ∈ p.words) : ¬active t p k y u z :=
      fun ha => hA ⟨y, hy, ha⟩
    rw [sum_eq_zero (fun y hy => ite_eq_right (hzero y hy)),
        sum_eq_zero (fun y hy => ite_eq_right (hzero y hy)), add_zero, add_zero]

omit [Fintype Ω] in
theorem leafSum_erase (i : Fin m) (z : Fin m → Ω) :
    leafSum U z - U (z i) = ∑ l ∈ univ.erase i, U (z l) := by
  unfold leafSum
  rw [← sum_erase_add _ _ (mem_univ i), add_sub_cancel_right]

end CB
