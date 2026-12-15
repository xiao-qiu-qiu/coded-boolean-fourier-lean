import CBLow
import CBSlice

/-! The report uses at most `m + 1` scores in each term after testing by an arbitrary `g`. -/

open Finset
open scoped Classical

namespace CB

variable {I : Type} [Fintype I] {m b d : ℕ}

-- A function constant on the fibers of a tuple inherits the cost of that tuple.
private theorem low_of_scores {v : Cube I → ℝ} {r : Cube I → Fin m → ℝ}
    (hv : Cost d v) (hr : ∀ i, Cost d (fun x => r x i)) {f : Cube I → ℝ}
    (hf : ∀ x x', v x = v x' → (∀ i, r x i = r x' i) → f x = f x') :
    Low ((m + 1) * d) f := by
  let G : Option (Fin m) → Cube I → ℝ
    | none => v
    | some i => fun x => r x i
  have hG : ∀ j, Cost d (G j) := by
    rintro (_ | i)
    · exact hv
    · exact hr i
  have hfac : Function.FactorsThrough f (fun x j => G j x) :=
    fun x x' h => hf x x' (congrFun h none) (fun i => congrFun h (some i))
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff f).mp hfac
  rw [hg]
  simpa only [Fintype.card_option, Fintype.card_fin, Function.comp_def] using Cost.tuple G hG g

variable {Ω : Type} [Fintype Ω] {U : Ω → ℝ}
variable (t : Table U b) (p : Packing m b) (k : Fin M)

private theorem inner_congr_scores (y : Word m b) {z z' : Fin m → Ω}
    (h : ∀ i, U (z i) = U (z' i)) : inner t k y z ↔ inner t k y z' := by
  have hl : (fun i => t.label (z i)) = (fun i => t.label (z' i)) :=
    funext fun i => t.label_eq _ _ (h i)
  simp only [inner, allMatch, hl, leafSum, h]

private theorem outer_congr_scores (y : Word m b) {u u' : Ω} {z z' : Fin m → Ω}
    (hu : U u = U u') (hz : ∀ l, l ≠ p.slot y (t.pick u) → U (z l) = U (z' l)) :
    outer t p y u z ↔ outer t p y u' z' := by
  unfold outer partialMatch
  rw [← t.pick_eq _ _ hu]
  exact forall_congr' fun l => forall_congr' fun hl => by rw [t.label_eq _ _ (hz l hl)]

-- For a fixed slot, the discarded leaf can be replaced by the fresh score.
private theorem low_outer_guess (y : Word m b) (g : ℝ → ℝ)
    (u w : Cube I → Ω) (z : Cube I → Fin m → Ω)
    (hu : Cost d (fun x => U (u x))) (hw : Cost d (fun x => U (w x)))
    (hz : ∀ i, Cost d (fun x => U (z x i))) :
    Low ((m + 1) * d) (fun x =>
      if outer t p y (u x) (z x) then g (guess t p k y (u x) (z x) + U (w x)) else 0) := by
  let term (i : Fin m) (x : Cube I) :=
    if p.slot y (t.pick (u x)) = i then
      if outer t p y (u x) (z x) then g (guess t p k y (u x) (z x) + U (w x)) else 0
    else 0
  have hterm (i : Fin m) : Low ((m + 1) * d) (term i) := by
    let r (x : Cube I) (l : Fin m) := if l = i then U (w x) else U (z x l)
    have hr (l : Fin m) : Cost d (fun x => r x l) := by
      by_cases hl : l = i
      · simpa only [r, ite_eq_left hl] using hw
      · simpa only [r, ite_eq_right hl] using hz l
    refine low_of_scores (r := r) hu hr ?_
    intro x x' hu' hr'
    have hp := t.pick_eq _ _ hu'
    unfold term
    by_cases hi : p.slot y (t.pick (u x)) = i
    · have hw' : U (w x) = U (w x') := by simpa [r] using hr' i
      have hrest (l : Fin m) (hl : l ≠ i) : U (z x l) = U (z x' l) := by
        simpa [r, hl] using hr' l
      have ho : outer t p y (u x) (z x) ↔ outer t p y (u x') (z x') :=
        outer_congr_scores t p y hu' (by rw [hi]; exact hrest)
      have hsum : (∑ l ∈ univ.erase i, U (z x l)) = ∑ l ∈ univ.erase i, U (z x' l) :=
        sum_congr rfl fun l hl => hrest l (mem_erase.mp hl).1
      simp only [← hp, hi, ite_true, ho, guess, cut, leafSum_erase, hsum, hw']
    · simp only [← hp, ite_eq_right hi]
  apply (Low.sum univ term (fun i _ => hterm i)).congr
  intro x
  simp [term]

/-- Testing a report by any real function costs at most `m + 1` input scores. -/
theorem report_cost {I Ω : Type} [Fintype I] [Fintype Ω] {m b d : ℕ} {U : Ω → ℝ}
    (t : Table U b) (p : Packing m b) (k : Fin M)
    (u w : Cube I → Ω) (z : Cube I → Fin m → Ω)
    (hu : Cost d (fun x => U (u x))) (hw : Cost d (fun x => U (w x)))
    (hz : ∀ i, Cost d (fun x => U (z x i))) :
    Cost ((m + 1) * d) (fun x => report t p k (u x) (z x) (w x)) := by
  intro g
  have hbase : Low ((m + 1) * d) (fun x => g (base U (u x) (z x))) := by
    refine low_of_scores (r := fun x i => U (z x i)) hu hz ?_
    intro x x' he hr
    simp only [base, leafSum, he, hr]
  let correction (y : Word m b) (x : Cube I) :=
    if active t p k y (u x) (z x) then
      g (guess t p k y (u x) (z x) + U (w x)) - g (base U (u x) (z x)) else 0
  have hcorr (y : Word m b) (hy : y ∈ p.words) : Low ((m + 1) * d) (correction y) := by
    have hinner : Low ((m + 1) * d) (fun x => if inner t k y (z x) then
        g (predict k (leafSum U (z x) - 3/5) + U (w x)) else 0) := by
      refine low_of_scores (r := fun x i => U (z x i)) hw hz ?_
      intro x x' he hr
      simp only [inner_congr_scores t k y hr, leafSum, hr, he]
    have hremove : Low ((m + 1) * d) (fun x =>
        if active t p k y (u x) (z x) then g (base U (u x) (z x)) else 0) := by
      refine low_of_scores (r := fun x i => U (z x i)) hu hz ?_
      intro x x' he hr
      have ho := outer_congr_scores t p y he (z := z x) (z' := z x') (fun i _ => hr i)
      have ha : active t p k y (u x) (z x) ↔ active t p k y (u x') (z x') :=
        and_congr ho (not_congr (inner_congr_scores t k y hr))
      simp only [ha, base, leafSum, he, hr]
    apply (((low_outer_guess t p k y g u w z hu hw hz).sub hinner).sub hremove).congr
    intro x
    by_cases hi : inner t k y (z x)
    · simp [correction, active, hi, inner_outer t p k hi (u x), inner_guess t p k hy hi (u x)]
    · by_cases ho : outer t p y (u x) (z x) <;> simp [correction, active, hi, ho]
  apply (hbase.add (Low.sum p.words correction hcorr)).congr
  intro x
  exact (report_apply t p k g (u x) (z x) (w x)).symm

end CB
