import CBInterleave
import CBNecklace

/-! Iterated cyclic selectors obtained from the 35-bit necklace. -/

open Finset
open scoped BigOperators
noncomputable section
namespace CB

private theorem full_set_35 {s : Finset (Fin 35)} (hs : 34 < s.card) : s = univ := by
  apply s.eq_univ_of_card
  exact le_antisymm s.card_le_univ (by rw [Fintype.card_fin]; exact hs)

-- Multiplying by the full character exchanges the constant and top coefficients.
private theorem selector_base :
    ∃ Y Z : Cube (Fin 35) → Bool, Cyclic Y ∧ Cyclic Z ∧
      (∀ x, Y (flip x) = Y x) ∧ Antipodal Z ∧
      (𝔼 x, bit (Y x)) = 0 ∧ Cost 34 Y ∧ Cost 34 Z := by
  obtain ⟨Y, he, hc, hb⟩ := necklace_base
  have hY : ∀ x, Y (flip x) = Y x := he
  have hmean : (𝔼 x, bit (Y x)) = 0 := hb
  have sign (x : Cube (Fin 35)) : ∃ z, bit z = bit (Y x) * walsh univ x := by
    have hs : walsh univ x * walsh univ x = 1 := by
      simp only [walsh, ← prod_mul_distrib, bit_self, prod_const_one]
    rcases mul_self_eq_one_iff.mp hs with h | h
    · exact ⟨Y x, by rw [h, mul_one]⟩
    · exact ⟨!(Y x), by rw [h, bit_not, mul_neg, mul_one]⟩
  choose Z hZ using sign
  refine ⟨Y, Z, hc, ?_, hY, ?_, hmean, ?_, ?_⟩
  · intro x
    apply bit_inj
    rw [hZ, hZ, hc]
    exact congrArg (bit (Y x) * ·)
      (Equiv.prod_comp (Equiv.addRight (1 : Fin 35)) (fun i => bit (x i)))
  · intro x
    apply bit_inj
    have hw : walsh univ (flip x) = -walsh univ x := by
      simp only [walsh, flip, bit_not, prod_neg, card_univ, Fintype.card_fin,
        (show Odd (35 : ℕ) from ⟨17, rfl⟩).neg_one_pow, neg_one_mul]
    rw [bit_not, hZ, hZ, hY, hw, mul_neg]
  · apply Cost.of_bit
    apply low_of_hat
    intro s hs
    rw [full_set_35 hs]
    apply hat_even (fun x => congrArg bit (hY x))
    rw [card_univ, Fintype.card_fin]
    exact ⟨17, rfl⟩
  · apply Cost.of_bit
    simp_rw [hZ]
    apply low_of_hat
    intro s hs
    rw [hat_compl, full_set_35 hs]
    simpa only [compl_univ, hat, walsh, prod_empty, mul_one] using hmean

theorem Cost.block_comp {s b d e : ℕ} {f : Cube (Fin s) → Bool} {g : Cube (Fin b) → Bool}
    (hf : Cost d f) (hg : Cost e g) :
    Cost (d * e) (fun x => f (fun i => g (CB.block x i))) :=
  fun u => (hf u).comp (fun i x => g (CB.block x i)) (fun i => hg.block i)

/-- Cyclic even and odd selectors with multiplicative degree bounds. -/
theorem necklace (t : ℕ) (ht : 1 ≤ t) :
    ∃ Y Z : Cube (Fin (35 ^ t)) → Bool, Cyclic Y ∧ Cyclic Z ∧
      (∀ x, Y (flip x) = Y x) ∧ Antipodal Z ∧
      (𝔼 x, bit (Y x)) = 0 ∧ Cost (34 ^ t) Y ∧ Cost (34 ^ t) Z := by
  induction t, ht using Nat.le_induction with
  | base => exact selector_base
  | succ t _ ih =>
    obtain ⟨Y, Z, cy, cz, ey, az, meanY, dy, dz⟩ := selector_base
    obtain ⟨U, V, cu, cv, _, av, bu, du, dv⟩ := ih
    refine ⟨fun x => U (fun i => Y (block x i)), fun x => V (fun i => Z (block x i)),
      cu.block_comp cy, cv.block_comp cz, ?_, ?_, ?_, du.block_comp dy, dv.block_comp dz⟩
    · intro x
      exact congrArg U (funext fun i => ey (block x i))
    · intro x
      exact (congrArg V (funext fun i => az (block x i))).trans (av (fun i => Z (block x i)))
    · exact (expect_block (fun w => bit (U (fun i => Y (w i))))).trans
        ((expect_balanced_pi meanY (35 ^ t) (fun y => bit (U y))).trans bu)

end CB
