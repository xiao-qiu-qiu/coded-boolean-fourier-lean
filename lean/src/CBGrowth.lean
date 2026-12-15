import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CB

def D : ℕ := (5000000000 + 1) * 10 ^ 110
def B : ℕ := (5000000000 + 2) * 10 ^ 110
noncomputable def V : ℝ := ((5000000000 : ℝ) + 1 + 8 / 10 ^ 16) * 10 ^ 110

theorem V_eq : V = ((5000000000 : ℝ) + 1 + 8 / 10 ^ 16) * 10 ^ 110 := rfl

-- Avoid reducing the large real expression when elaborating uses of V_pos.
attribute [irreducible] V

theorem D_pos : 0 < D := by norm_num [D]
theorem B_pos : 0 < B := by norm_num [B]
theorem V_pos : 0 < V := by unfold V; positivity

private theorem D_real_pos : 0 < (D : ℝ) := by exact_mod_cast D_pos

private theorem log_D_bounds : 200 ≤ Real.log D ∧ Real.log D ≤ 500 := by
  constructor
  · rw [Real.le_log_iff_exp_le D_real_pos]
    calc
      _ = Real.exp 1 ^ 200 := by rw [Real.exp_one_pow]; norm_num
      _ ≤ (3 : ℝ) ^ 200 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
      _ ≤ D := by norm_num [D]
  · rw [Real.log_le_iff_le_exp D_real_pos]
    calc
      (D : ℝ) ≤ 2 ^ 500 := by rw [show 500 = 5 * 100 by rfl, pow_mul]; norm_num [D]
      _ ≤ Real.exp 1 ^ 500 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
      _ = _ := by rw [Real.exp_one_pow]; norm_num

private theorem input_step : (B : ℝ) ≤ D * (D : ℝ) ^ ((1 : ℝ) / 10 ^ 12) := by
  have hB : 0 < (B : ℝ) := by exact_mod_cast B_pos
  rw [mul_comm, ← div_le_iff₀ D_real_pos,
    Real.le_rpow_iff_log_le (div_pos hB D_real_pos) D_real_pos]
  calc
    _ ≤ (B : ℝ) / D - 1 := Real.log_le_sub_one_of_pos (div_pos hB D_real_pos)
    _ ≤ 1 / 10 ^ 12 * (200 : ℝ) := by norm_num [B, D]
    _ ≤ _ := mul_le_mul_of_nonneg_left log_D_bounds.1 (by norm_num)

-- Bounding log(D/V) from above avoids subtracting two large logarithm estimates.
private theorem ratio_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 - x / y ≤ Real.log (y / x) := by
  have hi := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [← inv_div, Real.log_inv, inv_div] at hi
  linarith only [hi]

private theorem variance_step {v : ℝ} (hv : 0 < v)
    (h : 500 * (2 * ((6 : ℝ) / (5 * 10 ^ 28))) ≤ 1 - (D : ℝ) / v) :
    (D : ℝ) ^ (2 * ((6 : ℝ) / (5 * 10 ^ 28))) ≤ v / D := by
  rw [Real.rpow_def_of_pos D_real_pos, ← Real.le_log_iff_exp_le (div_pos hv D_real_pos)]
  calc
    _ ≤ 500 * (2 * ((6 : ℝ) / (5 * 10 ^ 28))) :=
      mul_le_mul_of_nonneg_right log_D_bounds.2 (by norm_num)
    _ ≤ 1 - (D : ℝ) / v := h
    _ ≤ _ := ratio_lower D_real_pos hv

private theorem input_bound {r t K : ℕ} (hr : 1 ≤ r) (ht : D ^ t ≤ r)
    (hk : K * D ^ t + 1 ≤ r) :
    ((K * B ^ t + 1 : ℕ) : ℝ) ≤ (r : ℝ) ^ (1 + (1 : ℝ) / 10 ^ 12) := by
  let p := (1 : ℝ) / 10 ^ 12
  have hp : 0 ≤ p := by unfold p; norm_num
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have ht' : (D : ℝ) ^ t ≤ r := by exact_mod_cast ht
  have hk' : (K : ℝ) * (D : ℝ) ^ t + 1 ≤ r := by exact_mod_cast hk
  have hb : (B : ℝ) ^ t ≤ (D : ℝ) ^ t * (r : ℝ) ^ p := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg B) input_step t
    rw [mul_pow, Real.rpow_pow_comm D_real_pos.le] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) ht' hp) (by positivity))
  push_cast
  rw [Real.rpow_add (zero_lt_one.trans_le hr'), Real.rpow_one]
  calc
    _ ≤ (K : ℝ) * ((D : ℝ) ^ t * (r : ℝ) ^ p) + (r : ℝ) ^ p :=
      add_le_add (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) (Real.one_le_rpow hr' hp)
    _ = ((K : ℝ) * (D : ℝ) ^ t + 1) * (r : ℝ) ^ p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk' (by positivity)

private theorem score_bound {v : ℝ} (hv : 0 < v)
    (hstep : (D : ℝ) ^ (2 * ((6 : ℝ) / (5 * 10 ^ 28))) ≤ v / D)
    (hratio : v / D ≤ 2) {r t K : ℕ} (hr : 1 ≤ r) (ht : r ≤ D ^ (t + 1))
    (hk : r ≤ 2 * (K * D ^ t)) :
    (r : ℝ) ^ (1 / 2 + (6 : ℝ) / (5 * 10 ^ 28)) / 8 ≤ Real.sqrt (K * v ^ t) / 2 := by
  let δ := (6 : ℝ) / (5 * 10 ^ 28)
  have hδ : 0 < δ := by unfold δ; norm_num
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r from hr)
  have ht' : (r : ℝ) ≤ (D : ℝ) ^ (t + 1) := by exact_mod_cast ht
  have hk' : (r : ℝ) ≤ 2 * ((K : ℝ) * (D : ℝ) ^ t) := by exact_mod_cast hk
  have hd := D_real_pos
  have hpow : (r : ℝ) ^ (2 * δ) ≤ (v / D) ^ t * 2 := by
    have h := Real.rpow_le_rpow hr'.le ht' (show 0 ≤ 2 * δ by positivity)
    rw [← Real.rpow_pow_comm hd.le, pow_succ] at h
    exact h.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hstep t)
      (hstep.trans hratio) (by positivity) (by positivity))
  have hs : ((r : ℝ) ^ (1 / 2 + δ)) ^ 2 ≤ 4 * ((K : ℝ) * v ^ t) := by
    rw [← Real.rpow_mul_natCast hr'.le, show (1 / 2 + δ) * (↑(2 : ℕ) : ℝ) = 1 + 2 * δ by
      push_cast; ring, Real.rpow_add hr', Real.rpow_one]
    refine (mul_le_mul hk' hpow (by positivity) (by positivity)).trans ?_
    rw [div_pow]
    calc
      _ = 4 * K * ((D : ℝ) ^ t * (v ^ t / (D : ℝ) ^ t)) := by ring
      _ ≤ 4 * ((K : ℝ) * v ^ t) := by rw [mul_div_cancel₀ _ (pow_ne_zero t hd.ne'), mul_assoc]
  have hroot : (r : ℝ) ^ (1 / 2 + δ) / 4 ≤ Real.sqrt (K * v ^ t) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    linarith only [hs, show 0 ≤ (K : ℝ) * v ^ t by positivity]
  change (r : ℝ) ^ (1 / 2 + δ) / 8 ≤ _
  linarith only [hroot]

/-- Iteration depth and number of copies, reserving one input for odd readout. -/
theorem growth (r : ℕ) (hr : 2 ≤ r) :
    ∃ t K : ℕ, 1 ≤ K ∧ K * D ^ t + 1 ≤ r ∧
      ((K * B ^ t + 1 : ℕ) : ℝ) ≤ (r : ℝ) ^ (1 + (1 : ℝ) / 10 ^ 12) ∧
      (r : ℝ) ^ (1 / 2 + (6 : ℝ) / (5 * 10 ^ 28)) / 8 ≤ Real.sqrt (K * V ^ t) / 2 := by
  let t := Nat.log D (r - 1)
  let K := (r - 1) / D ^ t
  have ht : D ^ t ≤ r - 1 := Nat.pow_log_le_self D (by omega)
  have hu : r - 1 < D ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num [D]) _
  have hd : 0 < D ^ t := pow_pos D_pos _
  have hK : 1 ≤ K := Nat.div_pos ht hd
  have hc : K * D ^ t ≤ r - 1 := Nat.div_mul_le_self _ _
  have hl : r - 1 < K * D ^ t + D ^ t := Nat.lt_div_mul_add hd
  have hm : D ^ t ≤ K * D ^ t := Nat.le_mul_of_pos_left _ hK
  have hk : K * D ^ t + 1 ≤ r := by omega
  refine ⟨t, K, hK, hk, input_bound (by omega) (by omega) hk, ?_⟩
  exact score_bound V_pos (variance_step V_pos (by norm_num [D, V_eq]))
    (by norm_num [D, V_eq]) (by omega) (by omega) (by omega)

end CB
