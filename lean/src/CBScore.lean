import CBFourier
import CBCond
import CBMomentSum
import CBStein
import CBLaw
import Mathlib.Analysis.Real.Sqrt

/-! A score is the conditional sign sum on its own fibers. -/
open Finset
open scoped BigOperators
noncomputable section
namespace CB

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def Calibrated (X : Cube I → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, (𝔼 x, g (X x) * X x) = 𝔼 x, g (X x) * total x

structure Score (X : Cube I → ℝ) (d : ℕ) (v : ℝ) : Prop where
  cost : Cost d X
  tower : Calibrated X
  pos : 0 < v
  second : (𝔼 x, X x ^ 2) = v
  fourth : (𝔼 x, X x ^ 4) ≤ 4*v^2

def splitCube (x : Cube (J × I)) (j : J) (i : I) := x (j, i)

theorem avg_split (g : (J → Cube I) → ℝ) :
    (𝔼 x, g (splitCube x)) = 𝔼 w, g w :=
  Fintype.expect_equiv (Equiv.curry J I Bool) _ _ (fun _ => rfl)

omit [DecidableEq I] [DecidableEq J] in
theorem total_split (x : Cube (J × I)) :
    total x = ∑ j, total (splitCube x j) := Fintype.sum_prod_type _

theorem Calibrated.mean {X : Cube I → ℝ} (hx : Calibrated X) : (𝔼 x, X x) = 0 := by
  have ht := expect_flip (total (I := I))
  simp only [total_flip, expect_neg_distrib] at ht
  have h := hx (fun _ => 1)
  simp only [one_mul] at h
  linarith

theorem Calibrated.blocks {X : Cube I → ℝ} (hx : Calibrated X) (g : (J → ℝ) → ℝ) :
    (𝔼 x : Cube (J × I), g (fun j => X (splitCube x j)) * (∑ j, X (splitCube x j))) =
    𝔼 x : Cube (J × I), g (fun j => X (splitCube x j)) * total x := by
  simp only [total_split]
  rw [avg_split (fun w : J → Cube I => g (fun j => X (w j)) * (∑ j, X (w j))),
      avg_split (fun w : J → Cube I => g (fun j => X (w j)) * (∑ j, total (w j)))]
  simp only [mul_sum, expect_sum_comm]
  refine sum_congr rfl fun j _ => ?_
  refine (resample j _).trans (Eq.trans ?_ (resample j _).symm)
  refine expect_congr rfl fun x _ => ?_
  have h (a : Cube I) : (fun i => X (Function.update x j a i)) =
      Function.update (X ∘ x) j (X a) := Function.comp_update X x j a
  simp only [Function.update_self, h]
  exact hx (fun a => g (Function.update (X ∘ x) j a))

omit [DecidableEq I] [DecidableEq J] in
theorem Cost.blocks {d : ℕ} {X : Cube I → ℝ} (hx : Cost d X) :
    Cost (Fintype.card J*d) (fun x : Cube (J × I) => fun j => X (splitCube x j)) :=
  Cost.tuple _ fun j => hx.reindex (fun i => (j,i))

def batch (X : Cube I → ℝ) (v : ℝ) (x : Cube (J × I)) :=
  (∑ j, X (splitCube x j) / Real.sqrt v) / (10:ℝ)^55

def scaleBatch (v : ℝ) := (10:ℝ)^55 * Real.sqrt v

theorem batch_law {X : Cube I → ℝ} {v : ℝ} {d : ℕ} (hx : Score X d v)
    (hn : Fintype.card J = 10^110) :
    let U := batch (J := J) X v
    SteinLaw U ∧ (𝔼 x, U x) = 0 ∧ (𝔼 x, U x ^ 2) = 1 ∧ (𝔼 x, U x ^ 4) ≤ 4 := by
  let Y (x : Cube I) := X x / Real.sqrt v
  have hv := hx.pos
  have h1 : (𝔼 x, Y x) = 0 := by
    simp only [Y, ← expect_div, hx.tower.mean, zero_div]
  have h2 : (𝔼 x, Y x ^ 2) = 1 := by
    simp only [Y, div_pow, Real.sq_sqrt hv.le, ← expect_div, hx.second, div_self hv.ne']
  have h4 : (𝔼 x, Y x ^ 4) ≤ 4 * (1:ℝ)^2 := by
    have he : Real.sqrt v ^ 4 = v ^ 2 := by rw [show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt hv.le]
    simp only [Y, div_pow, he, ← expect_div, one_pow, mul_one]
    exact (div_le_iff₀ (by positivity)).mpr hx.fourth
  let T (w : J → Cube I) := (∑ i, Y (w i)) / (10:ℝ)^55
  change SteinLaw (fun x => T (splitCube x)) ∧
    (𝔼 x, T (splitCube x)) = 0 ∧ (𝔼 x, T (splitCube x)^2) = 1 ∧
    (𝔼 x, T (splitCube x)^4) ≤ 4
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g L hL hd hl
    rw [avg_split (fun w => T w * f (T w) - g (T w))]
    exact stein_batch_general Y h1 h2 (by simpa using h4) hn f g L hL hd hl
  · rw [avg_split T]
    simp only [T, ← expect_div, iid_sum_mean h1, zero_div]
  · rw [avg_split (fun w => T w ^ 2)]
    simp only [T, div_pow, ← expect_div, iid_sum_second h1 h2, hn]
    norm_num
  · rw [avg_split (fun w => T w ^ 4)]
    simp only [T, div_pow, ← expect_div]
    have hh := iid_sum_fourth_le_four (I := J) h1 h2 h4
    rw [hn] at hh
    exact (div_le_iff₀ (by norm_num)).mpr (hh.trans_eq (by norm_num))

theorem batch_score {X : Cube I → ℝ} {v : ℝ} {d : ℕ} (hx : Score X d v)
    (hn : Fintype.card J = 10^110) :
    let U := batch (J := J) X v
    Cost (10^110*d) U ∧ Calibrated (fun x => scaleBatch v * U x) := by
  intro U
  constructor
  · rw [← hn]
    exact (hx.cost.blocks (J := J)).map (fun w => (∑ j, w j / Real.sqrt v) / (10:ℝ)^55)
  · have hv := Real.sqrt_pos.mpr hx.pos
    have he (x : Cube (J × I)) : scaleBatch v * U x = ∑ j, X (splitCube x j) := by
      dsimp [U, batch, scaleBatch]
      rw [← sum_div]
      field_simp
    intro g
    simp only [he]
    exact hx.tower.blocks (fun w => g (∑ j : J, w j))

end CB
