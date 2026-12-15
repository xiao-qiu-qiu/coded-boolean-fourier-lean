import CBGain
import CBReportCost
import CBCode
import CBBins
import CBTail
import CBWindow
import CBGaussian

open Finset
open scoped BigOperators Classical
noncomputable section
namespace CB

abbrev Ports (m : ℕ) := Option (Option (Fin m))

theorem ports_card (m : ℕ) : Fintype.card (Ports m) = m + 2 := by
  simp [Ports]

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {m b : ℕ} {U : Ω → ℝ}

def leaves (x : Ports m → Ω) (i : Fin m) := x (some (some i))

def rule (t : Table U b) (p : Packing m b) (k : Fin M) (x : Ports m → Ω) :=
  report t p k (x none) (leaves x) (x (some none))

omit [Nonempty Ω] in
theorem rule_congr (t : Table U b) (p : Packing m b) (k : Fin M)
    (x y : Ports m → Ω) (e : ∀ i, U (x i) = U (y i)) : rule t p k x = rule t p k y := by
  have hs : leafSum U (leaves x) = leafSum U (leaves y) :=
    sum_congr rfl fun i _ => e (some (some i))
  have hl : ∀ i, t.label (leaves x i) = t.label (leaves y i) :=
    fun i => t.label_eq _ _ (e (some (some i)))
  have he : ∀ i, U (leaves x i) = U (leaves y i) := fun i => e (some (some i))
  have ha (z : Word m b) :
      active t p k z (x none) (leaves x) ↔ active t p k z (y none) (leaves y) := by
    simp only [active, inner, outer, allMatch, partialMatch, hs, hl, t.pick_eq _ _ (e none)]
  simp only [rule, report, base, hs, e]
  congr 1
  apply sum_congr rfl
  intro z _
  by_cases hz : active t p k z (x none) (leaves x)
  · rw [ite_eq_left hz, ite_eq_left ((ha z).mp hz)]
    simp only [guess, cut, hs, he, t.pick_eq _ _ (e none)]
  · rw [ite_eq_right hz, ite_eq_right (mt (ha z).mpr hz)]

omit [Nonempty Ω] in
theorem rule_cost (t : Table U b) (p : Packing m b) (k : Fin M)
    {I : Type} [Fintype I] {d : ℕ} (x : Cube I → Ports m → Ω)
    (h : ∀ i, Cost d (fun v => U (x v i))) :
    Cost ((m+1)*d) (fun v => rule t p k (x v)) :=
  report_cost t p k (fun v => x v none) (fun v => x v (some none))
    (fun v => leaves (x v)) (h none) (h (some none)) (fun i => h (some (some i)))

private def portsEquiv (m : ℕ) (Ω : Type) :
    (Ports m → Ω) ≃ Ω × (Fin m → Ω) × Ω where
  toFun x := (x none, leaves x, x (some none))
  invFun a := fun
    | none => a.1
    | some none => a.2.2
    | some (some i) => a.2.1 i
  left_inv x := by funext i; rcases i with _ | (_ | i) <;> rfl
  right_inv _ := rfl

omit [Nonempty Ω] in
theorem rule_mse (t : Table U b) (p : Packing m b) (k : Fin M) :
    (𝔼 x, ((∑ i, U (x i)) - rule t p k x)^2) =
      𝔼 u, 𝔼 z, 𝔼 w, (base U u z + U w - report t p k u z w)^2 := by
  let f (a : Ω × (Fin m → Ω) × Ω) :=
    (base U a.1 a.2.1 + U a.2.2 - report t p k a.1 a.2.1 a.2.2)^2
  calc
    _ = 𝔼 a, f a := by
      refine Fintype.expect_equiv (portsEquiv m Ω) _ _ fun x => ?_
      have hs : (∑ i, U (x i)) = base U (x none) (leaves x) + U (x (some none)) := by
        simp only [Ports, Fintype.sum_option, base, leafSum, leaves]
        ring
      rw [hs]
      rfl
    _ = _ := by
      simp only [← univ_product_univ, expect_product, f]

theorem table_of_stein (hs : SteinLaw U) (h2 : (𝔼 x, U x ^ 2) = 1) :
    Nonempty (Table U 2300) := by
  obtain ⟨c, hc, hg⟩ := stein_smooth U hs h2
  exact table_of_bounds U c hc (window_mass hc hg) window_mass_floor window_mass_zero
    (tail_bill U c hc hs hg)

theorem pack_exists (t : Table U b) (hm : m = 5000000000) (hb : b = 2300) :
    ∃ p : Packing m b, (3 : ℝ)/(4 * 4601 * 5000000029) ≤ ∑ y ∈ p.words, probWord t y := by
  obtain ⟨C, good, sep, hmass⟩ := code_exists m b hm hb t.label t.freq
  have : NeZero m := ⟨by omega⟩
  let slot (y : Word m b) (j : Fin b) := if h : y ∈ C then (good y h j).choose else (0 : Fin m)
  have hit (y : Word m b) (h : y ∈ C) (j : Fin b) : y (slot y j) = some j := by
    simp only [slot, dite_eq_left h]
    exact (good y h j).choose_spec
  refine ⟨⟨C, slot, hit, sep⟩, hmass.trans_eq ?_⟩
  apply sum_congr rfl
  intro y _
  unfold probWord allMatch
  apply expect_congr rfl
  intro z _
  split_ifs <;> rfl

theorem good_rule (hm : m = 5000000000) (hs : SteinLaw U)
    (h1 : (𝔼 x, U x) = 0) (h2 : (𝔼 x, U x ^ 2) = 1) :
    ∃ R : (Ports m → Ω) → ℝ,
      (∀ x y, (∀ i, U (x i) = U (y i)) → R x = R y) ∧
      (∀ {I : Type} [Fintype I] {d : ℕ} (x : Cube I → Ports m → Ω),
        (∀ i, Cost d (fun v => U (x v i))) → Cost ((m+1)*d) (fun v => R (x v))) ∧
      (𝔼 x, ((∑ i, U (x i)) - R x)^2) ≤ 1 - 8/10^16 := by
  obtain ⟨t⟩ := table_of_stein hs h2
  obtain ⟨p, hp⟩ := pack_exists t hm rfl
  obtain ⟨k, hk⟩ := report_error t p h1 h2 hp
  exact ⟨rule t p k, rule_congr t p k, rule_cost t p k, (rule_mse t p k).trans_le hk⟩

end CB
