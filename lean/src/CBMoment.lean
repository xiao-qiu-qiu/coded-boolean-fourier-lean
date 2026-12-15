import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

open scoped BigOperators

namespace CB

variable {Ω I : Type} [Fintype Ω] [Nonempty Ω] [Fintype I] [DecidableEq I]

/-- Exchanging a coordinate with a fresh uniform sample preserves the average. -/
theorem resample (i : I) (f : (I → Ω) → ℝ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 w, f (Function.update x i w) := by
  let swap : (I → Ω) × Ω → (I → Ω) × Ω := fun p ↦ (Function.update p.1 i p.2, p.1 i)
  have hinv : Function.Involutive swap := by
    intro p
    simp [swap, Function.update_idem]
  calc
    (𝔼 x, f x) = 𝔼 x, 𝔼 _ : Ω, f x := by simp only [Fintype.expect_const]
    _ = _ := by
      rw [← Finset.expect_product', ← Finset.expect_product']
      exact Fintype.expect_bijective swap hinv.bijective (fun p ↦ f p.1)
        (fun p ↦ f (swap p).1) (fun p ↦ by rw [hinv])

omit [Nonempty Ω] in
/-- Uniform coordinates on a finite function space are independent. -/
theorem expect_prod_pi (f : I → Ω → ℝ) :
    (𝔼 x : I → Ω, ∏ i, f i (x i)) = ∏ i, 𝔼 w, f i w := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.prod_div_distrib, Fintype.prod_sum,
    Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow]

end CB
