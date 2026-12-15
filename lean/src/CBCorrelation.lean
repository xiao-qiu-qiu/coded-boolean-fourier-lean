import CBCorrelationAverage
import CBCorrelationMass

open Finset
open scoped BigOperators

namespace CB

variable {s b : ℕ} [NeZero s]

theorem cyclic_corr_quarter (hb : Odd b) (Y Z : Cube (Fin b) → Bool)
    (hY : ∀ x, Y (flip x) = Y x) (hbal : (𝔼 x, bit (Y x)) = 0)
    (sel : Cube (Fin s) → Option (Fin s))
    (hsel : (𝔼 y, if sel y = none then (1 : ℝ) else 0) ≤ 1 / 4)
    (g : Cube (Fin s) → Bool) (hg : 0 ≤ corr g) :
    ∃ (a : Fin s) (negate : Bool),
      Real.sqrt b / 4 * corr g ≤ corr (fun x ↦ rotateRead Y Z sel g a negate (block x)) := by
  have h := mul_le_mul_of_nonneg_right (selected_mass hbal sel hsel) hg
  rw [← rotateRead_average hb Y Z hY sel g] at h
  obtain ⟨a, _, ha⟩ := exists_le_of_le_expect univ_nonempty h
  obtain ⟨n, _, hn⟩ := exists_le_of_le_expect univ_nonempty ha
  exact ⟨a, n, hn⟩

theorem cyclic_corr (hb : Odd b) (Y Z : Cube (Fin b) → Bool)
    (hY : ∀ x, Y (flip x) = Y x) (hbal : (𝔼 x, bit (Y x)) = 0)
    (sel : Cube (Fin s) → Option (Fin s))
    (hsel : (𝔼 y, if sel y = none then (1 : ℝ) else 0) ≤ 1 / 4)
    (g : Cube (Fin s) → Bool) (hg : 0 ≤ corr g) :
    ∃ (a : Fin s) (negate : Bool),
      Real.sqrt b / 16 * corr g ≤ corr (fun x ↦ rotateRead Y Z sel g a negate (block x)) := by
  obtain ⟨a, n, h⟩ := cyclic_corr_quarter hb Y Z hY hbal sel hsel g hg
  exact ⟨a, n, (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg (b : ℝ)]) hg).trans h⟩

end CB
