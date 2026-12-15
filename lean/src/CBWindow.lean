import CBLaw
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators
open MeasureTheory

namespace CB

private lemma density_floor {a : ℝ} (ha : |a| ≤ 26/5) :
    1 / 750000 ≤ Real.exp (-(a^2)/2) := by
  have he : Real.exp 1 ≤ 2.719 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hb : Real.exp 13.52 ^ 2 ≤ (750000 : ℝ)^2 := by
    calc
      _ = Real.exp 1 ^ 27 * Real.exp 0.04 := by
        rw [sq, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
        norm_num
      _ ≤ (2.719 : ℝ)^27 * (1 / (1 - 0.04)) :=
        mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le he _)
          (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
          (Real.exp_pos _).le (by positivity)
      _ ≤ _ := by norm_num
  have hx : Real.exp (a^2 / 2) ≤ 750000 := by
    have hs := pow_le_pow_left₀ (abs_nonneg a) ha 2
    rw [sq_abs] at hs
    refine (Real.exp_le_exp.mpr (show a^2 / 2 ≤ 13.52 by linarith)).trans ?_
    nlinarith only [hb, Real.exp_pos 13.52]
  rw [neg_div, Real.exp_neg, ← one_div (Real.exp _)]
  exact one_div_le_one_div_of_le (Real.exp_pos _) hx

theorem window_mass_floor (a : ℝ) (ha : |a| ≤ 5.198) :
    2 / (10 : ℝ)^9 ≤ (38/100) * (0.00395 * Real.exp (-(a^2)/2)) := by
  linarith only [density_floor (a := a) (by linarith)]

theorem window_mass_zero :
    0.00394 ≤ 0.00395 * Real.exp (-((1/500)^2)/2) := by
  linarith only [Real.add_one_le_exp (-((1/500)^2)/2)]

/- Apply the tangent bound in both directions to control the density ratio. -/
private lemma density_near {a x : ℝ} (ha : |a| ≤ 26/5) (hx : |x - a| ≤ 0.0020001) :
    0.9895 * Real.exp (-(a^2)/2) ≤ Real.exp (-(x^2)/2) ∧
    Real.exp (-(x^2)/2) ≤ 1.011 * Real.exp (-(a^2)/2) := by
  have hs : |x + a| ≤ 10.4020001 := by
    rw [show x + a = (x - a) + a + a by ring]
    linarith only [abs_add_le (x - a) a, abs_add_le (x - a + a) a, hx, ha]
  have hd := mul_le_mul hx hs (abs_nonneg _) (by norm_num)
  rw [← abs_mul, show (x - a) * (x + a) = x^2 - a^2 by ring, abs_le] at hd
  have tangent (u v : ℝ) (h : -0.0105 ≤ u - v) :
      0.9895 * Real.exp v ≤ Real.exp u := by
    apply (le_div_iff₀ (Real.exp_pos v)).mp
    rw [← Real.exp_sub]
    linarith only [Real.add_one_le_exp (u - v), h]
  refine ⟨tangent _ _ (by linarith), ?_⟩
  have hu := tangent (-(a^2)/2) (-(x^2)/2) (by linarith)
  linarith only [hu, Real.exp_pos (-(a^2)/2)]

noncomputable section

/-- Radius `r` measures the outer support. The shoulder has width `10⁻⁷`. -/
private def window (a r x : ℝ) : ℝ :=
  max (min ((r - |x - a|) * 10000000) 1) 0

private lemma window_bounds (a r x : ℝ) : 0 ≤ window a r x ∧ window a r x ≤ 1 :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩

private lemma window_off {a r x : ℝ} (hx : r ≤ |x - a|) : window a r x = 0 := by
  apply max_eq_right
  exact (min_le_left _ _).trans (by linarith)

private lemma window_on {a r x : ℝ} (hx : |x - a| ≤ r - 0.0000001) :
    window a r x = 1 := by
  unfold window
  rw [min_eq_right (by linarith), max_eq_left zero_le_one]

private lemma window_lip (a r x y : ℝ) :
    |window a r x - window a r y| ≤ 10^22 * |x - y| := by
  unfold window
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [← sub_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10000000),
      sub_sub_sub_cancel_left]
    have h := abs_abs_sub_abs_le_abs_sub (y - a) (x - a)
    rw [sub_sub_sub_cancel_right, abs_sub_comm y x] at h
    linarith only [h, abs_nonneg (x - y)]
  · rw [sub_self, abs_zero]
    positivity

private lemma smooth_window {Ω : Type} [Fintype Ω] {U : Ω → ℝ} {c : ℝ}
    (hg : SmoothLaw U c) {a r : ℝ}
    (ha : |a| ≤ 26/5) (hr : r ≤ 0.0020001) :
    |(𝔼 x, window a r (U x)) - c * gaussInt (window a r)| ≤ 1 / 10^20 := by
  refine hg _ ?_ ?_ (window_lip a r)
  · intro x hx
    apply window_off
    linarith only [hx, ha, hr, abs_sub_abs_le_abs_sub x a]
  · intro x
    obtain ⟨hl, hu⟩ := window_bounds a r x
    rw [abs_of_nonneg hl]
    exact hu.trans (by norm_num)

private lemma window_integrable (a r l u : ℝ) :
    IntervalIntegrable (fun x ↦ window a r x * Real.exp (-(x^2)/2)) volume l u := by
  apply Continuous.intervalIntegrable
  unfold window
  fun_prop

private lemma integral_lower {a : ℝ} (ha : |a| ≤ 26/5) :
    0.003957 * Real.exp (-(a^2)/2) ≤ gaussInt (window a 0.002) := by
  obtain ⟨hal, har⟩ := abs_le.mp ha
  let l := a - 0.0019999
  let u := a + 0.0019999
  have hlu : l ≤ u := by unfold l u; linarith
  calc
    _ ≤ ∫ _ in l..u, 0.9895 * Real.exp (-(a^2)/2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      unfold l u
      linarith only [Real.exp_pos (-(a^2)/2)]
    _ ≤ ∫ x in l..u, window a 0.002 x * Real.exp (-(x^2)/2) := by
      apply intervalIntegral.integral_mono_on hlu intervalIntegrable_const
        (window_integrable _ _ _ _)
      intro x hx
      obtain ⟨hl, hu⟩ := hx
      unfold l at hl
      unfold u at hu
      have hd : |x - a| ≤ 0.002 - 0.0000001 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [window_on hd, one_mul]
      exact (density_near ha (hd.trans (by norm_num))).1
    _ ≤ _ := by
      unfold gaussInt
      apply intervalIntegral.integral_mono_interval (by unfold l; linarith) hlu
        (by unfold u; linarith) _ (window_integrable _ _ _ _)
      exact ae_of_all _ fun x ↦ mul_nonneg (window_bounds _ _ x).1 (Real.exp_pos _).le

private lemma integral_upper {a : ℝ} (ha : |a| ≤ 26/5) :
    gaussInt (window a 0.0020001) ≤ 0.004045 * Real.exp (-(a^2)/2) := by
  let l := a - 0.0020001
  let u := a + 0.0020001
  let f (x : ℝ) := window a 0.0020001 x * Real.exp (-(x^2)/2)
  have hs : Function.support f ⊆ Set.Ioc l u := by
    intro x hx
    have hd : |x - a| < 0.0020001 := by
      by_contra! h
      apply hx
      unfold f
      rw [window_off h, zero_mul]
    obtain ⟨hl, hu⟩ := abs_lt.mp hd
    exact ⟨by unfold l; linarith, by unfold u; linarith⟩
  have hs' : Function.support f ⊆ Set.Ioc (-6) 6 := by
    obtain ⟨hal, har⟩ := abs_le.mp ha
    exact hs.trans (Set.Ioc_subset_Ioc (by unfold l; linarith) (by unfold u; linarith))
  calc
    _ = ∫ x in l..u, f x := by
      change (∫ x in (-6 : ℝ)..6, f x) = _
      rw [intervalIntegral.integral_eq_integral_of_support_subset hs',
        intervalIntegral.integral_eq_integral_of_support_subset hs]
    _ ≤ ∫ _ in l..u, 1.011 * Real.exp (-(a^2)/2) := by
      have hlu : l ≤ u := by unfold l u; linarith
      apply intervalIntegral.integral_mono_on hlu (window_integrable _ _ _ _)
        intervalIntegrable_const
      intro x hx
      obtain ⟨hl, hu⟩ := hx
      unfold l at hl
      unfold u at hu
      have hd : |x - a| ≤ 0.0020001 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact (mul_le_of_le_one_left (Real.exp_pos _).le (window_bounds _ _ x).2).trans
        (density_near ha hd).2
    _ ≤ _ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      unfold l u
      linarith only [Real.exp_pos (-(a^2)/2)]

theorem window_mass {Ω : Type} [Fintype Ω] [Nonempty Ω] {U : Ω → ℝ} {c : ℝ}
    (hc : 38/100 ≤ c) (hg : SmoothLaw U c) (a : ℝ) (ha : |a| ≤ 26/5) :
    let p := 𝔼 x, if a - 1/500 ≤ U x ∧ U x < a + 1/500 then (1:ℝ) else 0
    c * (0.00395 * Real.exp (-(a^2)/2)) ≤ p ∧
      p ≤ c * (0.00405 * Real.exp (-(a^2)/2)) := by
  intro p
  have hc0 : 0 ≤ c := by linarith
  have hmass := mul_le_mul hc (density_floor ha) (by norm_num) hc0
  constructor
  · have hlo : (𝔼 x, window a 0.002 (U x)) ≤ p := by
      apply Finset.expect_le_expect
      intro x _
      split
      · exact (window_bounds _ _ _).2
      · rename_i hout
        have hd : 0.002 ≤ |U x - a| := by
          by_contra! h
          obtain ⟨hl, hu⟩ := abs_lt.mp h
          exact hout ⟨by linarith, by linarith⟩
        exact (window_off hd).le
    have hs := (abs_le.mp (smooth_window hg ha (by norm_num : (0.002 : ℝ) ≤ 0.0020001))).1
    linarith only [hlo, hs, mul_le_mul_of_nonneg_left (integral_lower ha) hc0, hmass]
  · have hhi : p ≤ 𝔼 x, window a 0.0020001 (U x) := by
      apply Finset.expect_le_expect
      intro x _
      split
      · rename_i hin
        exact (window_on (a := a) (x := U x) (r := 0.0020001)
          (abs_le.mpr ⟨by linarith [hin.1], by linarith [hin.2]⟩)).ge
      · exact (window_bounds _ _ _).1
    have hs := (abs_le.mp (smooth_window hg ha le_rfl)).2
    linarith only [hhi, hs, mul_le_mul_of_nonneg_left (integral_upper ha) hc0, hmass]

end

end CB
