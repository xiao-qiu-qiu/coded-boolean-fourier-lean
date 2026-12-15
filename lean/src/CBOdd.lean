import CBFourier
import CBMomentSum
import CBMomentAbs

open Finset
open scoped BigOperators

noncomputable section
namespace CB

variable {I : Type} {d : ℕ}

private def chooseBit (f g : Cube I → Bool) (x : Cube (Option I)) : Bool :=
  if x none then f (x ∘ some) else g (x ∘ some)

private theorem choose_cost {f g : Cube I → Bool} (hf : Cost d f) (hg : Cost d g) :
    Cost (d + 1) (chooseBit f g) := by
  have gate (b : Bool) : Low 1 (fun x : Cube (Option I) => if x none = b then (1:ℝ) else 0) := by
    refine .onSet {none} (by simp) _ ?_
    intro x y h
    rw [h none (by simp)]
  apply Cost.of_bit
  apply ((((hf bit).reindex some).mul (gate true)).add
    (((hg bit).reindex some).mul (gate false))).congr
  intro x
  cases hx : x none <;> simp [chooseBit, hx]

private def opposite (f : Cube I → Bool) (x : Cube I) := !(f (flip x))

private theorem opposite_cost {f : Cube I → Bool} (hf : Cost d f) : Cost d (opposite f) := by
  have pull {u : Cube I → ℝ} (hu : Low d u) : Low d (fun x => u (flip x)) := by
    induction hu with
    | add _ _ ha hb => exact ha.add hb
    | onSet s hs u hu =>
      exact .onSet s hs _ fun x y h => hu _ _ fun i hi => by simp [flip, h i hi]
  exact fun p => pull (hf (fun b => p (!b)))

private theorem choose_odd (f : Cube I → Bool) : Antipodal (chooseBit f (opposite f)) := by
  intro x
  have he : flip (flip x ∘ some) = x ∘ some := by funext i; simp [flip]
  have he' : flip x ∘ some = flip (x ∘ some) := rfl
  unfold chooseBit opposite
  rw [he, he', show flip x none = !(x none) from rfl]
  cases x none <;> simp

variable [Fintype I] [DecidableEq I]

private def splitBit (I : Type) : Cube (Option I) ≃ Bool × Cube I where
  toFun x := (x none, x ∘ some)
  invFun p := fun i => Option.elim i p.1 p.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv _ := rfl

private theorem choose_corr (f g : Cube I → Bool) :
    corr (chooseBit f g) =
      ((corr f + (𝔼 x, bit (f x))) + (corr g - (𝔼 x, bit (g x)))) / 2 := by
  let F (p : Bool × Cube I) :=
    bit (if p.1 then f p.2 else g p.2) * (bit p.1 + total p.2)
  have he : corr (chooseBit f g) = 𝔼 p, F p := by
    apply Fintype.expect_equiv (splitBit I)
    intro x
    dsimp [F, chooseBit, splitBit, total]
    rw [Fintype.sum_option]
    rfl
  rw [he, ← univ_product_univ, expect_product,
    Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
  simp only [F, Bool.false_eq_true, ite_true, ite_false, show bit true = 1 by rfl,
    show bit false = -1 by rfl, mul_add, mul_one, mul_neg, expect_add_distrib,
    expect_neg_distrib, Nat.cast_ofNat, corr]
  ring

private theorem opposite_corr (f : Cube I → Bool) : corr (opposite f) = corr f := by
  unfold corr
  rw [← expect_flip (fun x => bit (f x) * total x)]
  simp only [opposite, bit_not, total_flip, neg_mul, mul_neg]

private theorem odd_extension {f : Cube I → Bool} (hf : Cost d f) :
    ∃ g : Cube (Option I) → Bool, Antipodal g ∧ Cost (d + 1) g ∧ corr f ≤ corr g := by
  have ho := opposite_cost hf
  have hanti : Antipodal (chooseBit (opposite f) f) := by
    have he : opposite (opposite f) = f := by
      funext x
      simp [opposite, show flip (flip x) = x by funext i; simp [flip]]
    simpa only [he] using choose_odd (opposite f)
  rcases le_total (𝔼 x, bit (opposite f x)) (𝔼 x, bit (f x)) with h | h
  · refine ⟨_, choose_odd f, choose_cost hf ho, ?_⟩
    rw [choose_corr, opposite_corr]
    linarith
  · refine ⟨_, hanti, choose_cost ho hf, ?_⟩
    rw [choose_corr, opposite_corr]
    linarith

private theorem odd_fin {n : ℕ} {f : Cube I → Bool} (ha : Antipodal f) (hc : Cost d f)
    (hn : Fintype.card I = n) :
    ∃ g : Cube (Fin n) → Bool, Antipodal g ∧ Cost d g ∧ corr g = corr f := by
  let e := Fintype.equivFinOfCardEq hn
  exact ⟨_, fun x => ha (x ∘ e), hc.reindex e, corr_equiv e f⟩

/- Resample one block at a time, keeping the other observed values fixed. -/
private theorem readout_tower (X : Cube I → ℝ)
    (ht : ∀ g : ℝ → ℝ, (𝔼 x, g (X x) * X x) = 𝔼 x, g (X x) * total x)
    {K : ℕ} (g : (Fin K → ℝ) → ℝ) :
    (𝔼 w : Fin K → Cube I, g (X ∘ w) * (∑ i, X (w i))) =
      𝔼 w : Fin K → Cube I, g (X ∘ w) * (∑ i, total (w i)) := by
  simp only [mul_sum, expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  refine (resample i _).trans (Eq.trans ?_ (resample i _).symm)
  refine expect_congr rfl fun w _ => ?_
  simp only [Function.update_self, Function.comp_update]
  exact ht (fun a => g (Function.update (X ∘ w) i a))

private def signBit (s : ℝ) : Bool := decide (0 ≤ s)

private theorem signBit_mul (s : ℝ) : bit (signBit s) * s = |s| := by
  by_cases h : 0 ≤ s
  · simp [signBit, bit, h, abs_of_nonneg h]
  · simp [signBit, bit, h, abs_of_neg (lt_of_not_ge h)]

theorem odd_readout (X : Cube I → ℝ) (v : ℝ)
    (h1 : (𝔼 x, X x) = 0) (h2 : (𝔼 x, X x ^ 2) = v)
    (h4 : (𝔼 x, X x ^ 4) ≤ 4*v^2)
    (ht : ∀ g : ℝ → ℝ, (𝔼 x, g (X x) * X x) = 𝔼 x, g (X x) * total x)
    (hc : Cost d X) (K : ℕ) :
    ∃ g : Cube (Fin (K * Fintype.card I + 1)) → Bool,
      Antipodal g ∧ Cost (K*d + 1) g ∧ Real.sqrt (K*v)/2 ≤ corr g := by
  let S (w : Fin K → Cube I) := ∑ i, X (w i)
  let f (x : Cube (Fin K × I)) := signBit (S (Function.curry x))
  have hf : Cost (K*d) f := by
    let G (i : Fin K) (x : Cube (Fin K × I)) := X (fun j => x (i, j))
    have hG := Cost.tuple G (fun i => hc.reindex (Prod.mk i))
    rw [Fintype.card_fin] at hG
    exact hG.map (fun y => signBit (∑ i, y i))
  have hcorr : corr f = 𝔼 w, |S w| := by
    calc
      _ = 𝔼 w : Fin K → Cube I, bit (signBit (S w)) * (∑ i, total (w i)) := by
        apply Fintype.expect_equiv (Equiv.curry (Fin K) I Bool)
        intro x
        unfold total
        rw [Fintype.sum_prod_type]
        rfl
      _ = 𝔼 w, bit (signBit (S w)) * S w :=
        (readout_tower X ht (K := K) (fun y => bit (signBit (∑ i, y i)))).symm
      _ = _ := expect_congr rfl fun w _ => signBit_mul (S w)
  have habs : Real.sqrt (K*v)/2 ≤ 𝔼 w, |S w| := by
    simpa only [Fintype.card_fin] using expect_abs_ge (X := S)
      (iid_sum_second (I := Fin K) h1 h2) (iid_sum_fourth_le_four (I := Fin K) h1 h2 h4)
  obtain ⟨u, hu, hcost, hle⟩ := odd_extension hf
  obtain ⟨g, hg, hd, he⟩ := odd_fin hu hcost (n := K * Fintype.card I + 1) (by simp)
  exact ⟨g, hg, hd, habs.trans (hcorr.symm.le.trans (hle.trans he.ge))⟩

theorem pad_odd {n r s : ℕ} (g : Cube (Fin n) → Bool) (ha : Antipodal g)
    (hc : Cost r g) (hs : n ≤ s) :
    ∃ g' : Cube (Fin s) → Bool, Antipodal g' ∧ Cost r g' ∧ corr g' = corr g := by
  induction hs with
  | refl => exact ⟨g, ha, hc, rfl⟩
  | @step k _ ih =>
    obtain ⟨f, hf, hd, he⟩ := ih
    have hp : Antipodal (fun x : Cube (Option (Fin k)) => f (x ∘ some)) :=
      fun x => hf (x ∘ some)
    obtain ⟨u, hu, hcost, hcorr⟩ := odd_fin hp (hd.reindex some)
      (n := k+1) (by simp)
    refine ⟨u, hu, hcost, hcorr.trans ?_⟩
    have hsame : chooseBit f f = (fun x => f (x ∘ some)) := by
      funext x
      simp [chooseBit]
    rw [← hsame, choose_corr, he]
    ring

theorem dictator :
    ∃ g : Cube (Fin 1) → Bool, Antipodal g ∧ Cyclic g ∧ Cost 1 g ∧ corr g = 1 := by
  refine ⟨fun x => x 0, fun _ => rfl, fun x => congrArg x (Subsingleton.elim _ _), ?_, ?_⟩
  · intro p
    simpa only [Fintype.card_fin] using Low.full (fun x : Cube (Fin 1) => p (x 0))
  · simp [corr, total]

end CB
