import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Basic.Real.Basic

/-! Finite interfaces for the translated bins and the missing-leaf rule. -/
open scoped BigOperators
noncomputable section
namespace CB

variable {Ω : Type} [Fintype Ω]

def mass {A : Type} [DecidableEq A] (Y : Ω → A) (a : A) : ℝ :=
  𝔼 x, if Y x = a then (1 : ℝ) else 0

def toll (x : ℝ) : ℝ :=
  (1001/1000) * x ^ 2 + (4/3 + 1/100) * (1/500)^2

structure Table (U : Ω → ℝ) (b : ℕ) where
  label : Ω → Option (Fin b)
  pick : Ω → Fin b
  mid : Fin b → ℝ
  close : ∀ x j, label x = some j → |U x - mid j| ≤ 1/500
  freq : ∀ j, (2:ℝ)/10^9 ≤ mass label (some j)
  bill : (𝔼 x, toll (U x + 3/5 - mid (pick x)) / mass label (some (pick x))) ≤ 15/100
  label_eq : ∀ x y, U x = U y → label x = label y
  pick_eq : ∀ x y, U x = U y → pick x = pick y

end CB
