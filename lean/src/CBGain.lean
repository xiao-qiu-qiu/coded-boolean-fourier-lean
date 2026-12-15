import CBSlice
import CBMoment
import Mathlib.Tactic.FieldSimp

open Finset
open scoped BigOperators Classical
noncomputable section
namespace CB

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {m b : ℕ} {U : Ω → ℝ}
variable (t : Table U b) (p : Packing m b)

def probWord (t : Table U b) (y : Word m b) :=
  𝔼 z, if allMatch t y z then (1 : ℝ) else 0

omit [Nonempty Ω] in
theorem probWord_nonneg (y : Word m b) : 0 ≤ probWord t y :=
  expect_nonneg fun _ _ => by split <;> norm_num

theorem partial_prob (y : Word m b) (hy : y ∈ p.words) (j : Fin b) :
    (𝔼 z, if partialMatch t y (p.slot y j) z then (1 : ℝ) else 0) =
    probWord t y / mass t.label (some j) := by
  let i := p.slot y j
  have hm : 0 < mass t.label (some j) := lt_of_lt_of_le (by norm_num) (t.freq j)
  apply (eq_div_iff hm.ne').mpr
  unfold probWord
  rw [resample i (fun z => if allMatch t y z then (1 : ℝ) else 0), expect_mul]
  apply expect_congr rfl
  intro z _
  have he (a : Ω) : allMatch t y (Function.update z i a) ↔
      partialMatch t y i z ∧ t.label a = some j := by
    constructor
    · intro hz
      refine ⟨fun l hl => ?_, ?_⟩
      · simpa [Function.update_of_ne hl] using congrFun hz l
      · simpa [i, p.hit y hy] using congrFun hz i
    · rintro ⟨hp, ha⟩
      funext l
      by_cases hli : l = i
      · subst l
        rw [Function.update_self, ha, show y i = some j from p.hit y hy _]
      · rw [Function.update_of_ne hli, hp l hli]
  by_cases hp : partialMatch t y i z
  · simp only [he, hp, true_and, one_mul, ite_true, mass, show p.slot y j = i from rfl]
  · simp only [he, hp, false_and, zero_mul, ite_false, expect_const_zero,
      show p.slot y j = i from rfl]

private theorem variance_shift (h1 : (𝔼 x, U x) = 0) (h2 : (𝔼 x, U x ^ 2) = 1) (a : ℝ) :
    (𝔼 x, (1 - (U x + a)^2)) = -(a^2) := by
  simp only [add_sq, expect_sub_distrib, expect_add_distrib, ← expect_mul,
    ← mul_expect, Fintype.expect_const, h1, h2]
  ring

def gain (k : Fin M) (y : Word m b) (u : Ω) (z : Fin m → Ω) :=
  if active t p k y u z then 1 - (base U u z - guess t p k y u z)^2 else 0

def lossP (k : Fin M) (y : Word m b) (u : Ω) (z : Fin m → Ω) :=
  if outer t p y u z then (base U u z - guess t p k y u z)^2 - 1 else 0

def saveB (k : Fin M) (y : Word m b) (u : Ω) (z : Fin m → Ω) :=
  if inner t k y z then (base U u z - predict k (leafSum U z - 3/5))^2 - 1 else 0

omit [Nonempty Ω] in
theorem gain_split (k : Fin M) (y : Word m b) (hy : y ∈ p.words) (u : Ω) (z : Fin m → Ω) :
    gain t p k y u z = saveB t k y u z - lossP t p k y u z := by
  by_cases hb : inner t k y z
  · simp [gain, saveB, lossP, active, hb, inner_outer t p k hb u, inner_guess t p k hy hb u]
  · by_cases ho : outer t p y u z <;> simp [gain, saveB, lossP, active, hb, ho]

theorem save_average (h1 : (𝔼 x, U x) = 0) (h2 : (𝔼 x, U x ^ 2) = 1)
    (y : Word m b) :
    0.179 * probWord t y ≤ 𝔼 k, 𝔼 u, 𝔼 z, saveB t k y u z := by
  have hz (k : Fin M) : (𝔼 u, 𝔼 z, saveB t k y u z) =
      𝔼 z, 𝔼 u, saveB t k y u z := expect_comm ..
  simp_rw [hz]
  unfold probWord
  rw [expect_comm, mul_expect]
  apply expect_le_expect
  intro z _
  by_cases hall : allMatch t y z
  · rw [ite_eq_left hall, mul_one]
    refine (phase_lower (leafSum U z - 3/5)).trans ?_
    apply expect_le_expect
    intro k _
    by_cases hs : inside k (leafSum U z - 3/5)
    · have he := variance_shift h1 h2 (leafSum U z - predict k (leafSum U z - 3/5))
      simp only [saveB, inner, hall, hs, and_self, ite_true, base, add_sub_assoc,
        sub_add_cancel, predict, expect_sub_distrib, Fintype.expect_const] at he ⊢
      linarith
    · simp [saveB, inner, hs]
  · simp [saveB, inner, hall]

theorem loss_resample (h1 : (𝔼 x, U x) = 0) (h2 : (𝔼 x, U x ^ 2) = 1)
    (y : Word m b) (u : Ω) (k : Fin M) :
    let i := p.slot y (t.pick u)
    (𝔼 z, lossP t p k y u z) = 𝔼 z, if outer t p y u z then
      (U u + (leafSum U z - U (z i)) - guess t p k y u z)^2 else 0 := by
  intro i
  rw [resample i (lossP t p k y u)]
  apply expect_congr rfl
  intro z _
  have hsum (a : Ω) :
      leafSum U (Function.update z i a) - U (Function.update z i a i) =
        leafSum U z - U (z i) := by
    rw [leafSum_erase, leafSum_erase]
    exact sum_congr rfl fun l hl => by rw [Function.update_of_ne (mem_erase.mp hl).1]
  have ho (a : Ω) : outer t p y u (Function.update z i a) ↔ outer t p y u z := by
    unfold outer partialMatch
    exact forall_congr' fun l => imp_congr_right fun hl => by rw [Function.update_of_ne hl]
  have hg (a : Ω) : guess t p k y u (Function.update z i a) = guess t p k y u z := by
    unfold guess cut
    rw [hsum]
  have hb (a : Ω) : base U u (Function.update z i a) =
      U a + (U u + (leafSum U z - U (z i))) := by
    have hh := hsum a
    rw [Function.update_self] at hh
    unfold base
    linarith
  by_cases h : outer t p y u z
  · simp only [lossP, ho, h, hg, hb, ite_true, add_sub_assoc]
    have he := variance_shift h1 h2 (U u + (leafSum U z - U (z i)) - guess t p k y u z)
    simp only [add_sub_assoc, expect_sub_distrib, Fintype.expect_const] at he ⊢
    linarith
  · simp [lossP, ho, h]

theorem loss_average (h1 : (𝔼 x, U x) = 0) (h2 : (𝔼 x, U x ^ 2) = 1)
    (y : Word m b) (hy : y ∈ p.words) :
    (𝔼 k, 𝔼 u, 𝔼 z, lossP t p k y u z) ≤ 0.15 * probWord t y := by
  have hb := mul_le_mul_of_nonneg_right t.bill (probWord_nonneg t y)
  refine le_trans ?_ (hb.trans_eq (by norm_num))
  rw [expect_comm, expect_mul]
  apply expect_le_expect
  intro u _
  let j := t.pick u
  let i := p.slot y j
  let a := U u + 3/5 - t.mid j
  rw [div_mul_eq_mul_div, mul_div_assoc, ← partial_prob t p y hy j, mul_expect]
  simp_rw [loss_resample t p h1 h2 y u]
  rw [expect_comm]
  apply expect_le_expect
  intro z _
  by_cases ho : outer t p y u z
  · change (𝔼 k, if outer t p y u z then _ else _) ≤ _ * (if outer t p y u z then _ else _)
    simp only [ho, ite_true, mul_one]
    have he : U u + (leafSum U z - U (z i)) = a + cut t j i z := by
      dsimp only [cut, a]
      ring
    rw [he]
    exact (phase_upper (cut t j i z) a).trans_eq (by unfold toll h; dsimp only [a, j]; ring)
  · change (𝔼 k, if outer t p y u z then _ else _) ≤ _ * (if outer t p y u z then _ else _)
    simp [ho]

theorem gain_average (h1 : (𝔼 x, U x) = 0) (h2 : (𝔼 x, U x ^ 2) = 1)
    (y : Word m b) (hy : y ∈ p.words) :
    0.029 * probWord t y ≤ 𝔼 k, 𝔼 u, 𝔼 z, gain t p k y u z := by
  simp only [gain_split t p _ y hy, expect_sub_distrib]
  linarith only [save_average t h1 h2 y, loss_average t p h1 h2 y hy]

theorem error_identity (h2 : (𝔼 x, U x ^ 2) = 1)
    (k : Fin M) (u : Ω) (z : Fin m → Ω) :
    (𝔼 w, (base U u z + U w - report t p k u z w)^2) =
      1 - ∑ y ∈ p.words, gain t p k y u z := by
  have h (w : Ω) := report_apply t p k (fun a => (base U u z + U w - a)^2) u z w
  simp only [add_sub_cancel_left, add_sub_add_right_eq_sub] at h
  simp_rw [h]
  rw [expect_add_distrib, h2, expect_sum_comm, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  by_cases ha : active t p k y u z
  · simp only [gain, ha, ite_true, expect_sub_distrib, Fintype.expect_const, h2]
    ring
  · simp [gain, ha]

theorem report_error (h1 : (𝔼 x, U x) = 0) (h2 : (𝔼 x, U x ^ 2) = 1)
    (hcode : (3 : ℝ)/(4 * 4601 * 5000000029) ≤ ∑ y ∈ p.words, probWord t y) :
    ∃ k : Fin M, (𝔼 u, 𝔼 z, 𝔼 w, (base U u z + U w - report t p k u z w)^2)
      ≤ 1 - 8/10^16 := by
  obtain ⟨k, _, hk⟩ := exists_le_of_expect_le (s := (univ : Finset (Fin M))) univ_nonempty
    (f := fun k => 𝔼 u, 𝔼 z, 𝔼 w, (base U u z + U w - report t p k u z w)^2)
    (a := (1 : ℝ) - 8/10^16) (by
      simp only [error_identity t p h2, expect_sub_distrib, Fintype.expect_const,
        expect_sum_comm]
      have hg := sum_le_sum (s := p.words) fun y hy => gain_average t p h1 h2 y hy
      rw [← mul_sum] at hg
      linarith only [hg, hcode])
  exact ⟨k, hk⟩

end CB
