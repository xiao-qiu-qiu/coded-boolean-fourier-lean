import CBLow
import Mathlib.Algebra.Group.Fin.Basic

open Finset
open scoped BigOperators
noncomputable section
namespace CB

variable {I J : Type}

def flip (x : Cube I) : Cube I := fun i => !(x i)

theorem expect_flip [Fintype I] [DecidableEq I] (f : Cube I → ℝ) :
    (𝔼 x, f (flip x)) = 𝔼 x, f x :=
  Fintype.expect_bijective flip (Function.Involutive.bijective (by
    intro x; funext i; simp [flip])) _ _ fun _ => rfl

theorem expect_precomp [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (f : Cube I → ℝ) :
    (𝔼 x : Cube J, f (x ∘ e)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ (fun _ => rfl)

def walsh (s : Finset I) (x : Cube I) := ∏ i ∈ s, bit (x i)

variable [Fintype I] [DecidableEq I]

def hat (f : Cube I → ℝ) (s : Finset I) : ℝ := 𝔼 x, f x * walsh s x

def total (x : Cube I) : ℝ := ∑ i, bit (x i)

def corr (f : Cube I → Bool) : ℝ := 𝔼 x, bit (f x) * total x

theorem corr_eq (f : Cube I → Bool) : corr f = ∑ i : I, hat (bit ∘ f) {i} := by
  simp only [corr, total, mul_sum, expect_sum_comm, hat, Function.comp_apply, walsh,
    prod_singleton]

omit [DecidableEq I] in
theorem total_flip (x : Cube I) : total (flip x) = -total x := by
  simp [total, flip]

omit [DecidableEq I] in
theorem total_equiv [Fintype J] (e : I ≃ J) (x : Cube J) : total (x ∘ e) = total x :=
  e.sum_comp (fun j => bit (x j))

theorem corr_equiv [Fintype J] [DecidableEq J] (e : I ≃ J) (f : Cube I → Bool) :
    corr (fun x => f (x ∘ e)) = corr f := by
  unfold corr
  rw [← expect_precomp e (fun x => bit (f x) * total x)]
  simp only [total_equiv]

theorem Low.zero_hat {d : ℕ} {f : Cube I → ℝ} (hf : Low d f)
    (s : Finset I) (hs : d < s.card) : hat f s = 0 := by
  classical
  induction hf with
  | add _ _ ha hb =>
    unfold hat at *
    simp only [add_mul, expect_add_distrib, ha, hb, add_zero]
  | onSet t ht f hf =>
    obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp (fun h : s ⊆ t =>
      (Nat.not_le_of_gt hs) ((card_le_card h).trans ht))
    let u : Cube I → Cube I := fun x j => if j = i then !(x j) else x j
    have hu : Function.Involutive u := by
      intro x; funext j; by_cases h : j = i <;> simp [u, h]
    have hneg : hat f s = 𝔼 x, -(f x * walsh s x) := by
      unfold hat
      refine Fintype.expect_bijective u hu.bijective (fun x => f x * walsh s x)
        (fun x => -(f x * walsh s x)) ?_
      intro x
      have he : f (u x) = f x := hf _ _ fun j hj => by
        simp [u, show j ≠ i from fun h => hi' (h ▸ hj)]
      have hw : walsh s (u x) = -walsh s x := by
        unfold walsh
        rw [← prod_erase_mul _ (fun j => bit (u x j)) hi, ← prod_erase_mul _ (fun j => bit (x j)) hi]
        have hprod : ∏ j ∈ s.erase i, bit (u x j) = ∏ j ∈ s.erase i, bit (x j) :=
          prod_congr rfl fun j hj => by simp [u, (mem_erase.mp hj).1]
        rw [hprod]
        simp [u]
      rw [he, hw, mul_neg, neg_neg]
    rw [expect_neg_distrib] at hneg
    unfold hat at *
    linarith

theorem walsh_kernel (x y : Cube I) :
    (∑ s : Finset I, walsh s x * walsh s y) =
      if x = y then (Fintype.card (Cube I) : ℝ) else 0 := by
  classical
  simp only [walsh, ← prod_mul_distrib]
  rw [← powerset_univ, ← prod_one_add]
  by_cases h : x = y
  · subst y
    simp [Cube, one_add_one_eq_two]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    apply prod_eq_zero (mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all [bit]

theorem inversion (f : Cube I → ℝ) (x : Cube I) :
    (∑ s, hat f s * walsh s x) = f x := by
  classical
  simp only [hat, expect_mul, mul_assoc, ← expect_sum_comm, ← mul_sum, walsh_kernel]
  rw [Fintype.expect_eq_sum_div_card]
  simp [mul_ite]

theorem low_of_hat {d : ℕ} {f : Cube I → ℝ}
    (h : ∀ s : Finset I, d < s.card → hat f s = 0) : Low d f := by
  apply (Low.sum univ (fun s x => hat f s * walsh s x) ?_).congr (inversion f)
  intro s _
  by_cases hs : s.card ≤ d
  · exact Low.scale (.onSet s hs (walsh s) fun _ _ he =>
      prod_congr rfl fun i hi => congrArg bit (he i hi)) _
  · simp only [h s (Nat.lt_of_not_le hs), zero_mul]
    exact .const _ _

theorem hat_even {f : Cube I → ℝ} (hf : ∀ x, f (flip x) = f x)
    {s : Finset I} (hs : Odd s.card) : hat f s = 0 := by
  have h := expect_flip (fun x => f x * walsh s x)
  simp only [hf] at h
  simp only [walsh, flip, bit_not, prod_neg, hs.neg_one_pow, neg_one_mul,
    mul_neg, expect_neg_distrib] at h
  unfold hat walsh
  linarith

theorem hat_compl (f : Cube I → ℝ) (s : Finset I) :
    hat (fun x => f x * walsh univ x) s = hat f sᶜ := by
  apply expect_congr rfl
  intro x _
  have hs : walsh s x * walsh s x = 1 := by
    simp only [walsh, ← prod_mul_distrib, bit_self, prod_const_one]
  have hc : walsh univ x = walsh s x * walsh sᶜ x := (prod_mul_prod_compl s _).symm
  dsimp only
  rw [hc, mul_assoc, mul_right_comm (walsh s x), hs, one_mul]

def Cyclic {n : ℕ} [NeZero n] (f : Cube (Fin n) → Bool) : Prop :=
  ∀ x, f (fun i => x (i + 1)) = f x

def Antipodal (f : Cube I → Bool) : Prop := ∀ x, f (flip x) = !(f x)

theorem Cyclic.shift {n : ℕ} [NeZero n] {f : Cube (Fin n) → Bool} (h : Cyclic f)
    (x : Cube (Fin n)) (a : Fin n) : f (fun i => x (i + a)) = f x := by
  cases n with
  | zero => exact Fin.elim0 a
  | succ n =>
    induction a using Fin.induction with
    | zero => simp
    | succ k ih =>
      have he : k.succ = k.castSucc + 1 := by
        apply Fin.ext
        exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ k.isLt)).symm.trans
          (Nat.add_mod_mod k.val 1 (n + 1)).symm
      rw [he]
      simpa only [add_assoc, add_comm (1 : Fin (n + 1))] using
        (h (fun i => x (i + k.castSucc))).trans ih

theorem Cyclic.equal {n : ℕ} [NeZero n] {f : Cube (Fin n) → Bool} (h : Cyclic f)
    (i j : Fin n) : hat (bit ∘ f) {i} = hat (bit ∘ f) {j} := by
  let e := Equiv.addRight (j - i)
  unfold hat
  rw [← expect_precomp e (fun x => (bit ∘ f) x * walsh {i} x)]
  apply expect_congr rfl
  intro x _
  change bit (f (fun l => x (l + (j - i)))) * walsh {i} (x ∘ e) = _
  rw [h.shift]
  simp [e, walsh, add_sub_cancel]

end CB
