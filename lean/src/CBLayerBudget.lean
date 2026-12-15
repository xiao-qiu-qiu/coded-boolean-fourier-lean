import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CB

theorem layer_budget (d j : ℕ) (hj : 1 ≤ j) (hjd : j ≤ d) :
    let r := d / j
    1 ≤ r ∧ j*r ≤ d ∧
    (∀ n : ℕ, (n : ℝ) ≤ (r : ℝ)^(1+(1:ℝ)/10^12) →
      ((j*n : ℕ) : ℝ) ≤ (d : ℝ)^(1+(1:ℝ)/10^12)) ∧
    ((d : ℝ)/j)^(1/2+(1:ℝ)/10^28)/2048 ≤ (r : ℝ)^(1/2+(1:ℝ)/10^28)/1024 := by
  intro r
  have hr : 1 ≤ r := Nat.div_pos hjd hj
  have hmul : j*r ≤ d := Nat.mul_div_le _ _
  have hmul' : (j : ℝ)*r ≤ d := by exact_mod_cast hmul
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (hj.trans hjd)
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  refine ⟨hr, hmul, ?_, ?_⟩
  · intro n hn
    have hrd : (r : ℝ) ≤ d := by exact_mod_cast Nat.div_le_self d j
    rw [Real.rpow_add hr', Real.rpow_one] at hn
    rw [Nat.cast_mul, Real.rpow_add hd', Real.rpow_one]
    refine (mul_le_mul_of_nonneg_left hn hj'.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul hmul' (Real.rpow_le_rpow hr'.le hrd (by norm_num))
      (by positivity) hd'.le
  · let α := 1/2+(1:ℝ)/10^28
    have hd : d < (r+1)*j := Nat.div_lt_iff_lt_mul hj |>.mp (Nat.lt_succ_self r)
    have hd2 : (d : ℝ)/j ≤ 2*r := by
      rw [div_le_iff₀ hj']
      exact_mod_cast (hd.le.trans (Nat.mul_le_mul_right j (by omega : r+1 ≤ 2*r)))
    have h2 : (2 : ℝ)^α ≤ 2 := (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num [α] : α ≤ 1)).trans_eq (Real.rpow_one _)
    have hp : ((d : ℝ)/j)^α ≤ 2 * (r : ℝ)^α := by
      refine (Real.rpow_le_rpow (by positivity) hd2 (by norm_num [α] : 0 ≤ α)).trans ?_
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr'.le]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    change ((d : ℝ)/j)^α/2048 ≤ (r : ℝ)^α/1024
    linarith

end CB
