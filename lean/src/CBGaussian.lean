import CBLaw
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped BigOperators
open MeasureTheory

namespace CB

noncomputable section

private def weight (x : ℝ) := Real.exp (-(x ^ 2) / 2)

private theorem weight_cont : Continuous weight := by unfold weight; fun_prop

private theorem weight_le (x : ℝ) : weight x ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])

private theorem weighted_bound {H : ℝ → ℝ} {B : ℝ} (hb : ∀ t, |H t| ≤ B) (x : ℝ) :
    |∫ t in (-6 : ℝ)..x, H t * weight t| ≤ B * |x - -6| := by
  rw [← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < weight t from Real.exp_pos _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (weight_le t)).trans (hb t)

-- Clipping the argument before squaring gives a global Lipschitz bound.
private def cutoff (x : ℝ) := 1 - (min |x| 6) ^ 2 / 36

private theorem clip_bounds (x : ℝ) : 0 ≤ min |x| 6 ∧ min |x| 6 ≤ 6 :=
  ⟨le_min (abs_nonneg x) (by norm_num), min_le_right _ _⟩

private theorem cutoff_zero (x : ℝ) (hx : 6 ≤ |x|) : cutoff x = 0 := by
  norm_num [cutoff, min_eq_right hx]

private theorem cutoff_bounds (x : ℝ) : 0 ≤ cutoff x ∧ cutoff x ≤ 1 := by
  obtain ⟨h, h'⟩ := clip_bounds x
  unfold cutoff
  constructor
  · nlinarith [pow_le_pow_left₀ h h' 2]
  · linarith [sq_nonneg (min |x| 6)]

private theorem cutoff_lower (x : ℝ) : 1 - x ^ 2 / 36 ≤ cutoff x := by
  have h := pow_le_pow_left₀ (clip_bounds x).1 (min_le_left |x| (6 : ℝ)) 2
  rw [sq_abs] at h
  unfold cutoff
  linarith

private theorem cutoff_lip (x y : ℝ) : |cutoff x - cutoff y| ≤ |x - y| := by
  let a := min |x| 6
  let b := min |y| 6
  have h : |b - a| ≤ |x - y| := by
    rw [abs_sub_comm]
    exact (abs_min_sub_min_le_max |x| 6 |y| 6).trans
      (max_le (abs_abs_sub_abs_le_abs_sub _ _) (by simp))
  have hs : |b + a| ≤ 12 := by
    obtain ⟨ha, ha'⟩ := clip_bounds x
    obtain ⟨hb, hb'⟩ := clip_bounds y
    dsimp only [a, b]
    rw [abs_of_nonneg (add_nonneg hb ha)]
    linarith
  rw [show cutoff x - cutoff y = (b - a) * (b + a) / 36 by unfold cutoff a b; ring,
    abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 36)]
  linarith only [mul_le_mul h hs (abs_nonneg _) (abs_nonneg _), abs_nonneg (x - y)]

private theorem cutoff_cont : Continuous cutoff := by unfold cutoff; fun_prop

private theorem cutoff_mass_lower : 1 / 10 ≤ gaussInt cutoff := by
  let F (x : ℝ) := cutoff x * weight x
  have hc : Continuous F := cutoff_cont.mul weight_cont
  calc
    (1 : ℝ) / 10 = ∫ _ in (0 : ℝ)..1, (1 : ℝ) / 10 := by norm_num
    _ ≤ ∫ t in (0 : ℝ)..1, F t := by
      apply intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (hc.intervalIntegrable _ _)
      intro t ht
      have ht2 := pow_le_pow_left₀ ht.1 ht.2 2
      have hr : 1 / 2 ≤ cutoff t := by linarith [cutoff_lower t]
      have hw : 1 / 2 ≤ weight t := by
        unfold weight
        linarith [Real.add_one_le_exp (-(t ^ 2) / 2)]
      exact le_trans (by norm_num : (1 : ℝ) / 10 ≤ 1 / 2 * (1 / 2))
        (mul_le_mul hr hw (by norm_num) (cutoff_bounds t).1)
    _ ≤ ∫ t in (-6 : ℝ)..6, F t :=
      intervalIntegral.integral_mono_interval (by norm_num) zero_le_one (by norm_num)
        (Filter.Eventually.of_forall fun t ↦ mul_nonneg (cutoff_bounds t).1 (Real.exp_pos _).le)
        (hc.intervalIntegrable _ _)

private theorem cutoff_mass_upper : gaussInt cutoff ≤ 255 / 100 := by
  have hab : (-6 : ℝ) ≤ 6 := by norm_num
  have hw : weight = fun x : ℝ ↦ Real.exp (-(1 / 2) * x ^ 2) := by
    funext x
    unfold weight
    congr 1
    ring
  calc
    gaussInt cutoff ≤ ∫ t in (-6 : ℝ)..6, weight t := by
      apply intervalIntegral.integral_mono_on hab
        ((cutoff_cont.mul weight_cont).intervalIntegrable _ _) (weight_cont.intervalIntegrable _ _)
      exact fun t _ ↦ mul_le_of_le_one_left (Real.exp_pos _).le (cutoff_bounds t).2
    _ ≤ ∫ t : ℝ, weight t := by
      rw [intervalIntegral.integral_of_le hab, hw]
      exact setIntegral_le_integral (integrable_exp_neg_mul_sq (by norm_num))
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    _ = Real.sqrt (Real.pi / (1 / 2)) := by rw [hw, integral_gaussian]
    _ ≤ _ := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_d2]⟩

private def solution (H : ℝ → ℝ) (x : ℝ) :=
  Real.exp (x ^ 2 / 2) * ∫ t in (-6 : ℝ)..x, H t * weight t

private theorem solution_deriv {H : ℝ → ℝ} (hc : Continuous H) (x : ℝ) :
    HasDerivAt (solution H) (x * solution H x + H x) x := by
  have hi : Continuous (fun t ↦ H t * weight t) := hc.mul weight_cont
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
    convert ((hasDerivAt_id' x).pow 2).div_const 2 using 1
    norm_num
  have hd := intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable (-6) x)
    (hi.stronglyMeasurableAtFilter _ _) hi.continuousAt
  have he : Real.exp (x ^ 2 / 2) * weight x = 1 := by
    rw [weight, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
  refine (hp.exp.mul hd).congr_deriv ?_
  unfold solution
  linear_combination H x * he

private theorem solution_zero {H : ℝ → ℝ} (hc : Continuous H)
    (hz : ∀ x, 6 ≤ |x| → H x = 0) (hm : gaussInt H = 0) (x : ℝ) (hx : 6 ≤ |x|) :
    solution H x = 0 := by
  have vanishes (a b : ℝ) (h : ∀ t ∈ Set.uIcc a b, 6 ≤ |t|) :
      (∫ t in a..b, H t * weight t) = 0 := by
    calc
      _ = ∫ _ in a..b, (0 : ℝ) := intervalIntegral.integral_congr fun t ht ↦ by
        rw [hz t (h t ht), zero_mul]
      _ = 0 := by simp
  unfold solution
  apply mul_eq_zero_of_right
  rcases le_abs.mp hx with hr | hl
  · have hi : Continuous (fun t ↦ H t * weight t) := hc.mul weight_cont
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (-6) 6)
      (hi.intervalIntegrable 6 x), vanishes 6 x, add_zero]
    · exact hm
    · rw [Set.uIcc_of_le hr]
      exact fun t ht ↦ ht.1.trans (le_abs_self t)
  · have hx' : x ≤ -6 := by linarith
    apply vanishes
    rw [Set.uIcc_of_ge hx']
    intro t ht
    linarith [ht.2, neg_le_abs t]

private theorem solution_bound {H : ℝ → ℝ} (hb : ∀ t, |H t| ≤ 10 ^ 13)
    (x : ℝ) (hx : |x| ≤ 6) : |solution H x| ≤ 10 ^ 24 := by
  have he : Real.exp (x ^ 2 / 2) ≤ 3 ^ 18 := by
    calc
      _ ≤ Real.exp ((18 : ℕ) * (1 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
        rw [sq_abs] at h
        norm_num
        linarith
      _ = Real.exp 1 ^ 18 := Real.exp_nat_mul 1 18
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hx' : |x - -6| ≤ 12 := by
    exact (abs_sub _ _).trans (by norm_num; linarith)
  rw [solution, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul he ((weighted_bound hb x).trans
    (mul_le_mul_of_nonneg_left hx' (by positivity))) (abs_nonneg _) (by positivity)).trans
    (by norm_num)

-- Bound the derivative of x * f(x) directly, including across both endpoints.
private theorem solution_lip {H : ℝ → ℝ} (hc : Continuous H)
    (hz : ∀ x, 6 ≤ |x| → H x = 0) (hm : gaussInt H = 0) (hb : ∀ t, |H t| ≤ 10 ^ 13)
    (x y : ℝ) : |x * solution H x - y * solution H y| ≤ 10 ^ 27 * |x - y| := by
  let F (t : ℝ) := t * solution H t
  let G (t : ℝ) := solution H t + t * (t * solution H t + H t)
  have hd (t : ℝ) : HasDerivAt F (G t) t := by
    exact ((hasDerivAt_id' t).mul (solution_deriv hc t)).congr_deriv (by rw [one_mul])
  have hg (t : ℝ) : ‖G t‖ ≤ 10 ^ 27 := by
    rw [Real.norm_eq_abs]
    rcases le_total 6 |t| with ht | ht
    · simp [G, solution_zero hc hz hm t ht, hz t ht]
    have hf := solution_bound hb t ht
    have hu : |t * solution H t + H t| ≤ 6 * 10 ^ 24 + 10 ^ 13 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ (hb t))
      rw [abs_mul]
      exact mul_le_mul ht hf (abs_nonneg _) (by norm_num)
    unfold G
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add hf (mul_le_mul ht hu (abs_nonneg _) (by norm_num))).trans (by norm_num)
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F) (f' := G) (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t _ ↦ hg t)
      (Set.mem_univ y) (Set.mem_univ x)

private theorem centered_mass {g : ℝ → ℝ} (hc : Continuous g) :
    gaussInt (fun x ↦ g x - (gaussInt g / gaussInt cutoff) * cutoff x) = 0 := by
  let a := gaussInt g / gaussInt cutoff
  have hi : Continuous (fun x ↦ g x * weight x) := hc.mul weight_cont
  have hj : Continuous (fun x ↦ a * (cutoff x * weight x)) :=
    continuous_const.mul (cutoff_cont.mul weight_cont)
  change (∫ x in (-6 : ℝ)..6, (g x - a * cutoff x) * weight x) = 0
  simp_rw [sub_mul, mul_assoc]
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  change gaussInt g - gaussInt g / gaussInt cutoff * gaussInt cutoff = 0
  rw [div_mul_cancel₀ _ (by linarith [cutoff_mass_lower] : gaussInt cutoff ≠ 0), sub_self]

variable {Ω : Type} [Fintype Ω]

private theorem centered_estimate (U : Ω → ℝ) (hs : SteinLaw U) (H : ℝ → ℝ)
    (hc : Continuous H) (hz : ∀ x, 6 ≤ |x| → H x = 0) (hm : gaussInt H = 0)
    (hb : ∀ x, |H x| ≤ 10 ^ 13) (hl : ∀ x y, |H x - H y| ≤ 10 ^ 23 * |x - y|) :
    |𝔼 x, H (U x)| ≤ 1 / 10 ^ 20 := by
  let G (x : ℝ) := x * solution H x + H x
  have hG (x y : ℝ) : |G x - G y| ≤ 10 ^ 33 * |x - y| := by
    unfold G
    rw [add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add (solution_lip hc hz hm hb x y) (hl x y)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  have h := hs (solution H) G (10 ^ 33) (by positivity) (solution_deriv hc) hG
  have he (x : ℝ) : x * solution H x - G x = -H x := by unfold G; ring
  simp only [he, Finset.expect_neg_distrib, abs_neg] at h
  exact h.trans (by norm_num)

variable [Nonempty Ω]

/-- Smooth comparison with a common normalization for all supported test functions. -/
theorem stein_smooth (U : Ω → ℝ) (hs : SteinLaw U) (h2 : (𝔼 x, (U x) ^ 2) = 1) :
    ∃ c : ℝ, 38 / 100 ≤ c ∧ SmoothLaw U c := by
  have hr : 0 < gaussInt cutoff := by linarith [cutoff_mass_lower]
  refine ⟨(𝔼 x, cutoff (U x)) / gaussInt cutoff, ?_, ?_⟩
  · rw [le_div_iff₀ hr]
    have hu : (𝔼 x, (1 - (U x) ^ 2 / 36)) ≤ 𝔼 x, cutoff (U x) :=
      Finset.expect_le_expect fun x _ ↦ cutoff_lower (U x)
    rw [Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.expect_div, h2] at hu
    linarith [cutoff_mass_upper]
  intro g gz gb gl
  have gc : Continuous g := by
    apply LipschitzWith.continuous (K := ⟨10 ^ 22, by positivity⟩)
    exact LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      exact gl x y
  let a := gaussInt g / gaussInt cutoff
  have ha : |a| ≤ 10 ^ 13 / 2 := by
    rw [show a = gaussInt g / gaussInt cutoff from rfl, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    have hi : |gaussInt g| ≤ 10 ^ 10 * |(6 : ℝ) - -6| := weighted_bound gb 6
    norm_num at hi
    linarith [cutoff_mass_lower]
  let H (x : ℝ) := g x - a * cutoff x
  have hc : Continuous H := gc.sub (continuous_const.mul cutoff_cont)
  have hz (x : ℝ) (hx : 6 ≤ |x|) : H x = 0 := by simp [H, gz x hx, cutoff_zero x hx]
  have hb (x : ℝ) : |H x| ≤ 10 ^ 13 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (cutoff_bounds x).1]
    exact (add_le_add (gb x) (mul_le_mul ha (cutoff_bounds x).2 (cutoff_bounds x).1
      (by norm_num))).trans (by norm_num)
  have hl (x y : ℝ) : |H x - H y| ≤ 10 ^ 23 * |x - y| := by
    unfold H
    rw [sub_sub_sub_comm, ← mul_sub]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (gl x y) (mul_le_mul ha (cutoff_lip x y) (abs_nonneg _)
      (by norm_num))).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  have he := centered_estimate U hs H hc hz (centered_mass gc) hb hl
  unfold H at he
  rw [Finset.expect_sub_distrib, ← Finset.mul_expect] at he
  unfold a at he
  rw [show (𝔼 x, cutoff (U x)) / gaussInt cutoff * gaussInt g =
      gaussInt g / gaussInt cutoff * (𝔼 x, cutoff (U x)) by ring]
  exact he

end

end CB
