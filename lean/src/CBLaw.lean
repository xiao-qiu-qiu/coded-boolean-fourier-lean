import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open scoped BigOperators

namespace CB

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

def SteinLaw (U : Ω → ℝ) : Prop :=
  ∀ (f g : ℝ → ℝ) (L : ℝ), 0 < L → (∀ x, HasDerivAt f (g x) x) →
    (∀ x y, |g x - g y| ≤ L * |x - y|) →
    |𝔼 x, (U x * f (U x) - g (U x))| ≤ 10 * L / 10 ^ 55

noncomputable def gaussInt (g : ℝ → ℝ) : ℝ :=
  ∫ x in (-6 : ℝ)..6, g x * Real.exp (-(x ^ 2) / 2)

def SmoothLaw (U : Ω → ℝ) (c : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, (∀ x, 6 ≤ |x| → g x = 0) → (∀ x, |g x| ≤ 10 ^ 10) →
    (∀ x y, |g x - g y| ≤ 10 ^ 22 * |x - y|) →
    |(𝔼 x, g (U x)) - c * gaussInt g| ≤ 1 / 10 ^ 20

end CB
