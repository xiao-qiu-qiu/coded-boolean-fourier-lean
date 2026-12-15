import CBMoment
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace CB

-- Parametrizing the segment by [0,1] also covers negative and zero increments.
private theorem stein_slope {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x) (y h : ℝ) :
    ∃ c, f (y + h) - f y = g c * h ∧ |c - y| ≤ |h| := by
  have H (t : ℝ) : HasDerivAt (fun s ↦ f (y + s * h)) (g (y + t * h) * h) t := by
    have ht : HasDerivAt (fun s ↦ y + s * h) h t := by
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const h).const_add y
    exact (hd _).comp t ht
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun t _ ↦ (H t).continuousAt.continuousWithinAt) (fun t _ ↦ H t)
  refine ⟨y + t * h, by simpa using he.symm, ?_⟩
  rw [add_sub_cancel_left, abs_mul, abs_of_pos ht.1]
  exact mul_le_of_le_one_left (abs_nonneg _) ht.2.le

private theorem stein_remainder {f g : ℝ → ℝ} {L D : ℝ} (hL : 0 < L) (hD : 0 < D)
    (hd : ∀ x, HasDerivAt f (g x) x) (hl : ∀ x y, |g x - g y| ≤ L * |x - y|) (y z : ℝ) :
    |(z * (D * f (y + z / D)) - g (y + z / D)) -
      (z * (D * f y) + z ^ 2 * g y - g y)| ≤ (1 + z ^ 4) * (L / D) := by
  obtain ⟨c, hc, hc'⟩ := stein_slope hd y (z / D)
  have bound (a : ℝ) (ha : |a - y| ≤ |z / D|) : |g a - g y| ≤ L * (|z| / D) := by
    rw [abs_div, abs_of_pos hD] at ha
    exact (hl a y).trans (mul_le_mul_of_nonneg_left ha hL.le)
  have hpoly : (z ^ 2 + 1) * |z| ≤ 1 + z ^ 4 := by
    rw [← sq_abs z, ← (show Even 4 from ⟨2, rfl⟩).pow_abs z]
    linarith only [mul_nonneg (sq_nonneg (|z| - 1))
      (show 0 ≤ |z| ^ 2 + |z| + 1 by positivity)]
  calc
    _ = |z ^ 2 * (g c - g y) - (g (y + z / D) - g y)| := by
      rw [show f (y + z / D) = f y + g c * (z / D) by linarith only [hc]]
      congr 1
      field_simp
      ring
    _ ≤ |z ^ 2 * (g c - g y)| + |g (y + z / D) - g y| := abs_sub _ _
    _ ≤ z ^ 2 * (L * (|z| / D)) + L * (|z| / D) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg z)]
      exact add_le_add (mul_le_mul_of_nonneg_left (bound c hc') (sq_nonneg z))
        (bound _ (by rw [add_sub_cancel_left]))
    _ = (z ^ 2 + 1) * |z| * (L / D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpoly (div_pos hL hD).le

variable {Ω I : Type} [Fintype Ω] [Nonempty Ω]

-- The linear and quadratic terms cancel after averaging just the fresh sample.
private theorem stein_frozen (X : Ω → ℝ) (h1 : (𝔼 w, X w) = 0)
    (h2 : (𝔼 w, (X w) ^ 2) = 1) (h4 : (𝔼 w, (X w) ^ 4) ≤ 4)
    {f g : ℝ → ℝ} {L D : ℝ} (hL : 0 < L) (hD : 0 < D)
    (hd : ∀ x, HasDerivAt f (g x) x) (hl : ∀ x y, |g x - g y| ≤ L * |x - y|) (y : ℝ) :
    |𝔼 w, (X w * (D * f (y + X w / D)) - g (y + X w / D))| ≤ 5 * L / D := by
  let A (w : Ω) := X w * (D * f (y + X w / D)) - g (y + X w / D)
  let B (w : Ω) := X w * (D * f y) + (X w) ^ 2 * g y - g y
  have hB : (𝔼 w, B w) = 0 := by
    simp only [B, Finset.expect_sub_distrib, Finset.expect_add_distrib, ← Finset.expect_mul,
      Fintype.expect_const, h1, h2, zero_mul, zero_add, one_mul, sub_self]
  calc
    _ = |𝔼 w, (A w - B w)| := by rw [Finset.expect_sub_distrib _ A B, hB, sub_zero]
    _ ≤ 𝔼 w, |A w - B w| := Finset.abs_expect_le _ _
    _ ≤ 𝔼 w, (1 + (X w) ^ 4) * (L / D) :=
      Finset.expect_le_expect fun w _ ↦ stein_remainder hL hD hd hl y (X w)
    _ = (1 + 𝔼 w, (X w) ^ 4) * (L / D) := by
      rw [← Finset.expect_mul, Finset.expect_add_distrib, Fintype.expect_const]
    _ ≤ 5 * (L / D) := mul_le_mul_of_nonneg_right (by linarith only [h4]) (div_pos hL hD).le
    _ = _ := (mul_div_assoc _ _ _).symm

variable [Fintype I] [DecidableEq I]

private theorem stein_average (X : Ω → ℝ) (h1 : (𝔼 w, X w) = 0)
    (h2 : (𝔼 w, (X w) ^ 2) = 1) (h4 : (𝔼 w, (X w) ^ 4) ≤ 4)
    {D : ℝ} (hD : 0 < D) (hI : (Fintype.card I : ℝ) = D ^ 2)
    {f g : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hd : ∀ x, HasDerivAt f (g x) x) (hl : ∀ x y, |g x - g y| ≤ L * |x - y|) :
    let U := fun x : I → Ω ↦ (∑ i, X (x i)) / D
    |𝔼 x, (U x * f (U x) - g (U x))| ≤ 5 * L / D := by
  intro U
  have : Nonempty I := Fintype.card_pos_iff.mp (by
    exact_mod_cast (show (0 : ℝ) < Fintype.card I by rw [hI]; positivity))
  let A (i : I) (x : I → Ω) := X (x i) * (D * f (U x)) - g (U x)
  have havg (x : I → Ω) : U x * f (U x) - g (U x) = 𝔼 i, A i x := by
    dsimp only [A]
    rw [Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.expect_mul,
      Fintype.expect_eq_sum_div_card, hI]
    dsimp only [U]
    field_simp
  simp_rw [havg]
  rw [Finset.expect_comm]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro i _
  rw [resample i (A i)]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro x _
  let y := (∑ j ∈ Finset.univ.erase i, X (x j)) / D
  have hu (w : Ω) : U (Function.update x i w) = y + X w / D := by
    dsimp only [U, y]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self, add_div]
    congr 2
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  simp only [A, Function.update_self, hu]
  exact stein_frozen X h1 h2 h4 hL hD hd hl y

/-- Finite Stein estimate for any positive Lipschitz bound on the derivative. -/
theorem stein_batch_general (X : Ω → ℝ) (h1 : (𝔼 w, X w) = 0)
    (h2 : (𝔼 w, (X w) ^ 2) = 1) (h4 : (𝔼 w, (X w) ^ 4) ≤ 4)
    (hI : Fintype.card I = 10 ^ 110) (f g : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hd : ∀ x, HasDerivAt f (g x) x) (hl : ∀ x y, |g x - g y| ≤ L * |x - y|) :
    let U := fun x : I → Ω ↦ (∑ i, X (x i)) / (10 : ℝ) ^ 55
    |𝔼 x, (U x * f (U x) - g (U x))| ≤ 10 * L / 10 ^ 55 := by
  have hcard : (Fintype.card I : ℝ) = ((10 : ℝ) ^ 55) ^ 2 := by
    rw [hI, ← pow_mul]
    norm_num
  exact (stein_average X h1 h2 h4 (by positivity) hcard hL hd hl).trans
    (div_le_div_of_nonneg_right (by linarith only [hL]) (by positivity))

/-- The batch estimate at Lipschitz constant `10 ^ 44`. -/
theorem stein_batch (X : Ω → ℝ) (h1 : (𝔼 w, X w) = 0)
    (h2 : (𝔼 w, (X w) ^ 2) = 1) (h4 : (𝔼 w, (X w) ^ 4) ≤ 4)
    (hI : Fintype.card I = 10 ^ 110) (f g : ℝ → ℝ)
    (hd : ∀ x, HasDerivAt f (g x) x)
    (hl : ∀ x y, |g x - g y| ≤ (10 : ℝ) ^ 44 * |x - y|) :
    let U := fun x : I → Ω ↦ (∑ i, X (x i)) / (10 : ℝ) ^ 55
    |𝔼 x, (U x * f (U x) - g (U x))| ≤ (1 : ℝ) / 10 ^ 10 := by
  exact (stein_batch_general X h1 h2 h4 hI f g (10 ^ 44) (by positivity) hd hl).trans
    (by norm_num)

end CB
