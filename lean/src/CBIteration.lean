import CBReport
import CBUpdate
import CBGrowth
import CBOdd

open scoped BigOperators
noncomputable section
namespace CB

theorem step {I : Type} [Fintype I] [DecidableEq I] {X : Cube I → ℝ} {v : ℝ} {d : ℕ}
    (hx : Score X d v) (m N : ℕ) (hm : m = 5000000000) (hn : N = 10^110) :
    ∃ (X' : Cube (Ports m × Fin N × I) → ℝ) (v' : ℝ),
      Score X' (D*d) v' ∧ V*v ≤ v' := by
  let U := batch (J := Fin N) X v
  have hN : Fintype.card (Fin N) = 10^110 := (Fintype.card_fin _).trans hn
  obtain ⟨hs, h1, h2, h4⟩ := batch_law hx hN
  obtain ⟨hc, ht⟩ := batch_score hx hN
  obtain ⟨R, he, hd, hr⟩ := good_rule hm hs h1 h2
  have hport : Fintype.card (Ports m) = 5000000002 := by rw [ports_card, hm]
  have ha : 0 < scaleBatch v := mul_pos (by norm_num) (Real.sqrt_pos.mpr hx.pos)
  have hcost : Cost (D*d) (fun x => R (splitCube x)) := by
    have hdec : D*d = (m+1)*(10^110*d) := by rw [D, hm, mul_assoc]
    rw [hdec]
    exact hd splitCube (fun i => hc.reindex (Prod.mk i))
  obtain ⟨Z, w, hz, hw⟩ := recover_score hport ha ht h1 h2 h4 R hcost he hr
  refine ⟨Z, w, hz, le_trans ?_ hw⟩
  unfold scaleBatch V
  rw [mul_pow, Real.sq_sqrt hx.pos.le]
  apply le_of_eq
  ring

theorem stages (t : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (X : Cube I → ℝ) (v : ℝ),
      Fintype.card I = B^t ∧ Score X (D^t) v ∧ V^t ≤ v := by
  induction t with
  | zero =>
    refine ⟨Fin 1, inferInstance, inferInstance, total, 1, by simp, ?_, by simp⟩
    refine ⟨fun g => ?_, fun _ => rfl, zero_lt_one, ?_, ?_⟩
    · simpa only [Fintype.card_fin, pow_zero] using
        (Low.full (fun x : Cube (Fin 1) => g (total x)))
    · simp [total, sq]
    · have hf (a : Bool) : bit a ^ 4 = 1 := by cases a <;> norm_num [bit]
      norm_num [total, hf]
  | succ t ih =>
    obtain ⟨I, inst, dec, X, v, hi, hx, hv⟩ := ih
    obtain ⟨Z, w, hz, hw⟩ := step hx 5000000000 (10^110) rfl rfl
    refine ⟨Ports 5000000000 × Fin (10^110) × I, inferInstance, inferInstance, Z, w,
      ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_prod, ports_card, Fintype.card_fin, hi,
        pow_succ' B t, B, mul_assoc]
    · rw [pow_succ' D t]
      exact hz
    · rw [pow_succ' V t]
      exact (mul_le_mul_of_nonneg_left hv V_pos.le).trans hw

theorem odd_budget (r : ℕ) (hr : 2 ≤ r) :
    ∃ (n : ℕ) (g : Cube (Fin n) → Bool),
      (n : ℝ) ≤ (r : ℝ) ^ (1 + (1 : ℝ) / 10^12) ∧ Antipodal g ∧ Cost r g ∧
      (r : ℝ) ^ (1/2 + (6 : ℝ) / (5 * 10^28)) / 8 ≤ corr g := by
  obtain ⟨t, K, _, hk, hdim, hgain⟩ := growth r hr
  obtain ⟨I, inst, dec, X, v, hi, hx, hv⟩ := stages t
  obtain ⟨g, hg, hc, hs⟩ :=
    odd_readout X v hx.tower.mean hx.second hx.fourth hx.tower hx.cost K
  refine ⟨_, g, by rw [hi]; exact hdim, hg, hc.mono hk, hgain.trans (le_trans ?_ hs)⟩
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg K))) (by norm_num)

end CB
