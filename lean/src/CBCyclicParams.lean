import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer parameters and real-power estimates for the cyclic construction. -/

namespace CB

private theorem pow_two_scale (a : ℝ) :
    (4096 : ℝ) ^ a = (2 : ℝ) ^ (12 * a) := by
  rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
  norm_num

theorem small_bound (d : ℕ) (hd : 1 ≤ d) (hd' : d < 4096) :
    (d : ℝ) ^ (1/2 + (1 : ℝ)/10^28) / 1024 ≤ 1 := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (d : ℝ) ≤ 4096 := by exact_mod_cast hd'.le
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1024), one_mul]
  calc
    _ ≤ (d : ℝ) ^ (3/4 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ ≤ (4096 : ℝ) ^ (3/4 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    _ ≤ 1024 := by
      rw [pow_two_scale, show (12 : ℝ) * (3/4) = (9 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num

-- Use the first power strictly above the threshold, retaining the previous power
-- as an upper bound on the cost of the selector.
private theorem choose_depth {d : ℝ} (hd : 1 ≤ d) :
    ∃ t : ℕ, 1 ≤ t ∧ d ^ ((1 : ℝ)/10^12) * 34^t ≤ (35 : ℝ)^t ∧
      (35 : ℝ)^t ≤ 35 * d ^ (1/12 : ℝ) := by
  obtain ⟨k, hk, ht⟩ := exists_nat_pow_near
    (Real.one_le_rpow hd (by norm_num : (0 : ℝ) ≤ 1/10^12))
    (by norm_num : (1 : ℝ) < 35/34)
  refine ⟨k+1, Nat.succ_pos _, ?_, ?_⟩
  · rw [div_pow] at ht
    exact (le_div_iff₀ (by positivity)).mp ht.le
  · rw [pow_succ', mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 35)]
    calc
      (35 : ℝ)^k ≤ ((35/34 : ℝ)^124)^k :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = ((35/34 : ℝ)^k)^124 := pow_right_comm _ _ _
      _ ≤ (d ^ ((1 : ℝ)/10^12))^124 := pow_le_pow_left₀ (by positivity) hk _
      _ ≤ d ^ (1/12 : ℝ) := by
        rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ d)]
        exact Real.rpow_le_rpow_of_exponent_le hd (by norm_num)

private theorem block_fits {d b : ℝ} (hd : 4096 ≤ d)
    (hb : b ≤ 35 * d ^ (1/12 : ℝ)) : 9 * (4 * b) ≤ d := by
  have h : (1260 : ℝ) ≤ d ^ (11/12 : ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by norm_num) hd (by norm_num : (0 : ℝ) ≤ 11/12))
    rw [pow_two_scale, show (12 : ℝ) * (11/12) = (11 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hd0 : 0 < d := by linarith
  calc
    _ ≤ 1260 * d ^ (1/12 : ℝ) := by linarith
    _ ≤ d ^ (11/12 : ℝ) * d ^ (1/12 : ℝ) :=
      mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hd0 _).le
    _ = d := by rw [← Real.rpow_add hd0]; norm_num

private theorem choose_budget {d b : ℕ} (hb : 0 < b) (hfit : 9 * (4 * b) ≤ d) :
    ∃ r : ℕ, 9 ≤ r ∧ 4 * (r * b) ≤ d ∧ d ≤ 8 * (r * b) := by
  have hpos : 0 < 4 * b := by positivity
  let r := d / (4 * b)
  have hr : 9 ≤ r := (Nat.le_div_iff_mul_le hpos).mpr hfit
  refine ⟨r, hr, ?_, ?_⟩
  · rw [show 4 * (r * b) = r * (4 * b) by ring]
    exact Nat.div_mul_le_self _ _
  · have hd : d < r * (4 * b) + 4 * b := Nat.lt_div_mul_add hpos
    have hmul : 1 * b ≤ r * b := Nat.mul_le_mul_right b (by omega)
    nlinarith

-- The power 5/6 converts the exponent surplus of the odd function into the
-- desired surplus. The fixed factor 280 then costs at most a factor of two.
private theorem surplus_bound {d b r : ℝ} (hd : 1 ≤ d) (hr : 0 < r)
    (hb : b ≤ 35 * d ^ (1/12 : ℝ)) (hlo : d ≤ 8 * (r * b)) :
    d ^ ((1 : ℝ)/10^28) ≤ 2 * r ^ ((6 : ℝ)/(5*10^28)) := by
  have hd0 : 0 < d := by linarith
  have hr' : d ^ (5/6 : ℝ) ≤ 280 * r := by
    refine (Real.rpow_le_rpow_of_exponent_le hd (by norm_num :
      (5/6 : ℝ) ≤ 11/12)).trans ?_
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hd0 (1/12 : ℝ))).mp
    rw [← Real.rpow_add hd0, show (11/12 : ℝ) + 1/12 = 1 by norm_num, Real.rpow_one]
    exact hlo.trans (by linarith [mul_le_mul_of_nonneg_left hb hr.le])
  have hc : (280 : ℝ) ^ ((6 : ℝ)/(5*10^28)) ≤ 2 := by
    calc
      _ ≤ ((2 : ℝ)^9) ^ ((6 : ℝ)/(5*10^28)) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := by
        rw [← Real.rpow_natCast_mul (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  calc
    _ = (d ^ (5/6 : ℝ)) ^ ((6 : ℝ)/(5*10^28)) := by
      rw [← Real.rpow_mul hd0.le]
      norm_num
    _ ≤ (280 * r) ^ ((6 : ℝ)/(5*10^28)) :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos hd0 _).le hr' (by norm_num)
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 280) hr.le]
      exact mul_le_mul_of_nonneg_right hc (Real.rpow_pos_of_pos hr _).le

private theorem cyclic_correlation {d b r : ℝ} (hd : 1 ≤ d) (hr : 0 < r) (hb : 0 ≤ b)
    (hsize : b ≤ 35 * d ^ (1/12 : ℝ)) (hlo : d ≤ 8 * (r * b)) :
    d ^ (1/2 + (1 : ℝ)/10^28) / 1024 ≤
      (Real.sqrt b / 16) * (r ^ (1/2 + (6 : ℝ)/(5*10^28)) / 8) := by
  have hd0 : 0 < d := by linarith
  have hs : Real.sqrt d ≤ 4 * (Real.sqrt r * Real.sqrt b) := by
    rw [← Real.sqrt_mul hr.le, Real.sqrt_le_left (by positivity), mul_pow,
      Real.sq_sqrt (mul_nonneg hr.le hb)]
    linarith [mul_nonneg hr.le hb]
  have he := surplus_bound hd hr hsize hlo
  rw [Real.rpow_add hd0, Real.rpow_add hr, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  refine (div_le_div_of_nonneg_right (mul_le_mul hs he
    (Real.rpow_pos_of_pos hd0 _).le (by positivity)) (by norm_num : (0 : ℝ) ≤ 1024)).trans ?_
  exact le_of_eq (by ring)

private theorem pad_odd {n : ℕ} {x : ℝ} (hn : (n : ℝ) ≤ x) (hx : 9 ≤ x) :
    ∃ s : ℕ, n ≤ s ∧ 9 ≤ s ∧ Odd s ∧ (s : ℝ) ≤ 2 * x := by
  let m := max n 9
  have hm : (m : ℝ) ≤ x := by
    unfold m
    rw [Nat.cast_max, Nat.cast_ofNat]
    exact max_le hn hx
  refine ⟨2 * (m / 2) + 1, by omega, by omega, ⟨m / 2, rfl⟩, ?_⟩
  have h : ((2 * (m / 2) + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
    exact_mod_cast (show 2 * (m / 2) + 1 ≤ m + 1 by omega)
  linarith

-- Common budget inequality for both the dimension and the selector degree.
private theorem scaled_budget {d r b a s : ℝ} (hr : 0 < r) (hrd : r ≤ d)
    (ha : 0 ≤ a) (hs : s ≤ 2 * r ^ (1 + (1 : ℝ)/10^12))
    (h : d ^ ((1 : ℝ)/10^12) * a ≤ b) :
    s * a ≤ 2 * (r * b) := by
  have hpow := Real.rpow_le_rpow hr.le hrd (by norm_num : (0 : ℝ) ≤ 1/10^12)
  calc
    _ ≤ 2 * r ^ (1 + (1 : ℝ)/10^12) * a := mul_le_mul_of_nonneg_right hs ha
    _ = 2 * (r * (r ^ ((1 : ℝ)/10^12) * a)) := by
      rw [Real.rpow_add hr, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hpow ha).trans h) hr.le) (by norm_num)

theorem cyclic_params (d : ℕ) (hd : 4096 ≤ d) :
    ∃ t r : ℕ, 1 ≤ t ∧ 9 ≤ r ∧
      ((d : ℝ) ^ (1/2 + (1 : ℝ)/10^28) / 1024 ≤
        (Real.sqrt (35^t : ℕ) / 16) * ((r : ℝ) ^ (1/2 + (6 : ℝ)/(5*10^28)) / 8)) ∧
      ∀ n : ℕ, (n : ℝ) ≤ (r : ℝ) ^ (1 + (1 : ℝ)/10^12) →
        ∃ s : ℕ, n ≤ s ∧ 9 ≤ s ∧ Odd s ∧
          ((s * 35^t : ℕ) : ℝ) ≤ (d : ℝ) ^ (1 + (1 : ℝ)/10^12) ∧
          s * 34^t + max (r * 35^t) (s * 34^t) ≤ d := by
  have hdR : (4096 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith
  obtain ⟨t, ht, hsel, hsize⟩ := choose_depth hd1
  have hfit : 9 * (4 * 35^t) ≤ d := by exact_mod_cast block_fits hdR hsize
  obtain ⟨r, hr, hhi, hlo⟩ := choose_budget (by positivity) hfit
  have hrR : (9 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hrd : (r : ℝ) ≤ d := by
    have h : r * 1 ≤ r * 35^t :=
      Nat.mul_le_mul_left r (Nat.succ_le_of_lt (by positivity : 0 < (35 : ℕ)^t))
    exact_mod_cast (show r ≤ d by omega)
  refine ⟨t, r, ht, hr, ?_, ?_⟩
  · rw [Nat.cast_pow, Nat.cast_ofNat]
    exact cyclic_correlation hd1 hr0 (by positivity) hsize (by exact_mod_cast hlo)
  intro n hn
  have h9 : (9 : ℝ) ≤ (r : ℝ) ^ (1 + (1 : ℝ)/10^12) := by
    refine hrR.trans ?_
    exact (Real.rpow_one _).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  obtain ⟨s, hns, hs9, hodd, hs⟩ := pad_odd hn h9
  refine ⟨s, hns, hs9, hodd, ?_, ?_⟩
  · have hdim := scaled_budget hr0 hrd (by positivity : (0 : ℝ) ≤ 35^t) hs
      (le_refl ((d : ℝ) ^ ((1 : ℝ)/10^12) * 35^t))
    have hh : 2 * ((r : ℝ) * 35^t) ≤ d := by
      exact_mod_cast (show 2 * (r * 35^t) ≤ d by omega)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.rpow_add (by linarith : (0 : ℝ) < d), Real.rpow_one]
    refine hdim.trans ?_
    rw [show 2 * ((r : ℝ) * ((d : ℝ) ^ ((1 : ℝ)/10^12) * 35^t)) =
      2 * ((r : ℝ) * 35^t) * (d : ℝ) ^ ((1 : ℝ)/10^12) by ring]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  · have hdeg : s * 34^t ≤ 2 * (r * 35^t) := by
      exact_mod_cast scaled_budget hr0 hrd (by positivity) hs hsel
    omega

end CB
