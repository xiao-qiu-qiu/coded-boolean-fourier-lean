import CBScore

/-! Recover a score by conditioning the sum of independent scores on the report. -/
open Finset
open scoped BigOperators
noncomputable section
namespace CB

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {X : Cube I → ℝ} {a : ℝ}

def sourceSum (U : Cube I → ℝ) (x : Cube (J × I)) : ℝ := ∑ j, U (splitCube x j)

theorem next_tower (ha : 0 < a) (hx : Calibrated (fun x => a * X x))
    (R : (J → Cube I) → ℝ)
    (he : ∀ x y, (∀ j, X (x j) = X (y j)) → R x = R y) :
    let F := fun x => R (splitCube x)
    let H := fun x : Cube (J × I) => a * sourceSum X x
    Calibrated (fun x => condMean F H (F x)) := by
  intro F H g
  have hf : Function.FactorsThrough R (fun w j => a * X (w j)) :=
    fun x y h => he x y fun j => mul_left_cancel₀ ha.ne' (congrFun h j)
  obtain ⟨r, hr⟩ := (Function.factorsThrough_iff R).mp hf
  rw [condMean_tower F H (fun v => g (condMean F H v))]
  have ht := hx.blocks (J := J) (fun w => g (condMean F H (r w)))
  have hh (x : Cube (J × I)) : H x = ∑ j, a * X (splitCube x j) := mul_sum ..
  have hF (x : Cube (J × I)) : F x = r (fun j => a * X (splitCube x j)) :=
    congrFun hr (splitCube x)
  simp only [hh, hF]
  exact ht

theorem next_second (R : (J → Cube I) → ℝ)
    (h1 : (𝔼 x, X x) = 0) (h2 : (𝔼 x, X x ^ 2) = 1)
    (hr : (𝔼 w, ((∑ j, X (w j)) - R w)^2) ≤ 1 - 8/10^16) :
    let F := fun x => R (splitCube x)
    let H := fun x : Cube (J × I) => a * sourceSum X x
    a^2 * ((Fintype.card J : ℝ) - 1 + 8/10^16) ≤
      𝔼 x, (condMean F H (F x))^2 := by
  intro F H
  refine le_trans ?_ (condMean_variational F H (fun v => a * v))
  have he (x : Cube (J × I)) :
      2 * (a * F x) * H x - (a * F x)^2 =
        a^2 * ((sourceSum X x)^2 - (sourceSum X x - F x)^2) := by
    dsimp only [H]
    ring
  simp only [he, ← mul_expect, expect_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
  have hs : (𝔼 x : Cube (J × I), sourceSum X x ^ 2) = (Fintype.card J : ℝ) :=
    (avg_split (fun w : J → Cube I => (∑ j, X (w j)) ^ 2)).trans
      ((iid_sum_second h1 h2).trans (mul_one _))
  have hm : (𝔼 x, (sourceSum X x - F x)^2) ≤ 1 - 8/10^16 :=
    (avg_split (fun w => ((∑ j, X (w j)) - R w)^2)).trans_le hr
  linarith

theorem next_fourth (R : (J → Cube I) → ℝ)
    (h1 : (𝔼 x, X x) = 0) (h2 : (𝔼 x, X x ^ 2) = 1) (h4 : (𝔼 x, X x ^ 4) ≤ 4) :
    let F := fun x => R (splitCube x)
    let H := fun x : Cube (J × I) => a * sourceSum X x
    (𝔼 x, (condMean F H (F x))^4) ≤ a^4 * (3*(Fintype.card J : ℝ)^2 + Fintype.card J) := by
  intro F H
  refine (condMean_fourth_le F H).trans ?_
  simp only [H, mul_pow, ← mul_expect]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (avg_split (fun w : J → Cube I => (∑ j, X (w j)) ^ 4)).trans_le ?_
  simpa only [one_pow, mul_one] using iid_sum_fourth_le (I := J) h1 h2 (by simpa using h4)

theorem recover_score {d : ℕ} (hj : Fintype.card J = 5000000002)
    (ha : 0 < a) (hx : Calibrated (fun x => a * X x))
    (h1 : (𝔼 x, X x) = 0) (h2 : (𝔼 x, X x ^ 2) = 1) (h4 : (𝔼 x, X x ^ 4) ≤ 4)
    (R : (J → Cube I) → ℝ) (hc : Cost d (fun x => R (splitCube x)))
    (he : ∀ x y, (∀ j, X (x j) = X (y j)) → R x = R y)
    (hr : (𝔼 w, ((∑ j, X (w j)) - R w)^2) ≤ 1 - 8/10^16) :
    ∃ (X' : Cube (J × I) → ℝ) (v' : ℝ),
      Score X' d v' ∧ a^2 * (5000000001 + 8/10^16) ≤ v' := by
  let F (x : Cube (J × I)) := R (splitCube x)
  let H (x : Cube (J × I)) := a * sourceSum X x
  let Z (x : Cube (J × I)) := condMean F H (F x)
  let w := 𝔼 x, Z x ^ 2
  have hl : a^2 * (5000000001 + 8/10^16) ≤ w := by
    have h := next_second (a := a) R h1 h2 hr
    rw [hj] at h
    exact le_trans (by norm_num) h
  have hp : 0 < w := lt_of_lt_of_le (by positivity) hl
  refine ⟨Z, w, ⟨hc.map (condMean F H), next_tower ha hx R he, hp, rfl, ?_⟩, hl⟩
  have h := next_fourth (a := a) R h1 h2 h4
  rw [hj] at h
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hl 2) (by norm_num : (0:ℝ) ≤ 4)))
  rw [mul_pow, ← pow_mul, show 2*2 = 4 from rfl]
  nlinarith only [show (0:ℝ) ≤ a^4 by positivity]

end CB
