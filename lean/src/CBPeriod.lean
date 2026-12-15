import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.PiLex

/-! Canonical rotations of Boolean words and a count of periodic words. -/

open scoped BigOperators

namespace CB

variable {s : ℕ} [NeZero s]

private def rot (y : Fin s → Bool) (k : Fin s) : Fin s → Bool := fun i => y (i + k)

private lemma rot_rot (y : Fin s → Bool) (k j : Fin s) :
    rot (rot y k) j = rot y (j + k) := by
  funext i
  exact congrArg y (add_assoc i j k)

private lemma rot_zero (y : Fin s → Bool) : rot y 0 = y := by
  funext i
  simp [rot]

private lemma least_rotation (y : Fin s → Bool) :
    ∃ j, ∀ i, toLex (rot y j) ≤ toLex (rot y i) := by
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image (fun i => toLex (rot y i))
    Finset.univ_nonempty
  exact ⟨j, fun i => hj i (Finset.mem_univ _)⟩

open Classical in
private noncomputable def selector (y : Fin s → Bool) : Option (Fin s) :=
  if Function.Injective (rot y) then some (least_rotation y).choose else none

private lemma selector_rot (y : Fin s → Bool) (k : Fin s) :
    selector (rot y k) = (selector y).map (fun j => j - k) := by
  classical
  have hinj : Function.Injective (rot (rot y k)) ↔ Function.Injective (rot y) := by
    constructor
    · intro h a b hab
      have he : rot (rot y k) (a - k) = rot (rot y k) (b - k) := by
        simpa only [rot_rot, sub_add_cancel] using hab
      simpa only [sub_add_cancel] using congrArg (· + k) (h he)
    · intro h a b hab
      rw [rot_rot, rot_rot] at hab
      exact add_right_cancel (h hab)
  by_cases hy : Function.Injective (rot y)
  · rw [selector, ite_eq_left (hinj.mpr hy), selector, ite_eq_left hy, Option.map_some]
    apply congrArg some
    apply eq_sub_iff_add_eq.mpr
    apply hy
    apply toLex.injective
    apply le_antisymm
    · simpa only [rot_rot, sub_add_cancel] using
        (least_rotation (rot y k)).choose_spec ((least_rotation y).choose - k)
    · exact (least_rotation y).choose_spec _
  · simp only [selector, ite_eq_right hy, ite_eq_right (mt hinj.mp hy), Option.map_none]

-- Either a nonzero shift fixing the word or its inverse has length at most s / 2.
private lemma short_period {y : Fin s → Bool} (hy : selector y = none) :
    ∃ p : Fin s, 0 < p.val ∧ p.val ≤ s / 2 ∧ rot y p = y := by
  classical
  have hbad : ¬Function.Injective (rot y) := by
    intro h
    simp [selector, h] at hy
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hbad
  have hfix : rot y (a - b) = y := by
    rw [sub_eq_add_neg, add_comm, ← rot_rot, hab, rot_rot, neg_add_cancel, rot_zero]
  let p := a - b
  have hp : p ≠ 0 := sub_ne_zero.mpr hne
  have hpval := Fin.val_ne_zero_iff.mpr hp
  by_cases h : p.val ≤ s / 2
  · exact ⟨p, Nat.pos_of_ne_zero hpval, h, hfix⟩
  · have hneg : (-p).val = s - p.val := by rw [Fin.val_neg, ite_eq_right hp]
    refine ⟨-p, by omega, by omega, ?_⟩
    change rot y p = y at hfix
    calc
      rot y (-p) = rot (rot y p) (-p) := by rw [hfix]
      _ = y := by rw [rot_rot, neg_add_cancel, rot_zero]

-- At every index past the prefix we can step back by p without wrapping around.
omit [NeZero s] in
private lemma period_ext {y z : Fin s → Bool} {p : Fin s}
    (hp : 0 < p.val) (hle : p.val ≤ s / 2) (hy : rot y p = y) (hz : rot z p = z)
    (hpre : ∀ i : Fin s, i.val < s / 2 → y i = z i) : y = z := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i.val < s / 2
    · exact hpre i hi
    let j : Fin s := ⟨i.val - p.val, by omega⟩
    have hj : j < i := by
      change i.val - p.val < i.val
      omega
    have hji : j + p = i := by
      have he : j.val + p.val = i.val := Nat.sub_add_cancel (by omega)
      exact Fin.ext ((Fin.val_add_eq_of_add_lt (he ▸ i.isLt)).trans he)
    calc
      y i = y j := by
        rw [← hji]
        exact congrFun hy j
      _ = z j := ih j hj
      _ = z i := by
        rw [← hji]
        exact (congrFun hz j).symm

private lemma periodic_card (s : ℕ) [NeZero s] :
    Fintype.card {y : Fin s → Bool // selector y = none} ≤ s / 2 * 2 ^ (s / 2) := by
  let Bad := {y : Fin s → Bool // selector y = none}
  let p (y : Bad) := (short_period y.property).choose
  have spec (y : Bad) : 0 < (p y).val ∧ (p y).val ≤ s / 2 ∧ rot y.val (p y) = y.val :=
    (short_period y.property).choose_spec
  have hindex (y : Bad) : (p y).val - 1 < s / 2 := by
    have := spec y
    omega
  let encode (y : Bad) : Fin (s / 2) × (Fin (s / 2) → Bool) :=
    (⟨(p y).val - 1, hindex y⟩, fun i => y.val (i.castLE (Nat.div_le_self s 2)))
  have hinj : Function.Injective encode := by
    intro y z h
    obtain ⟨hpos, hle, hy⟩ := spec y
    obtain ⟨hzpos, _, hz⟩ := spec z
    have hlen : (p y).val - 1 = (p z).val - 1 := congrArg (fun t => t.1.val) h
    have he : p y = p z := Fin.ext (by omega)
    rw [← he] at hz
    apply Subtype.ext
    apply period_ext hpos hle hy hz
    intro i hi
    exact congrFun (congrArg Prod.snd h) ⟨i.val, hi⟩
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    Fintype.card_le_of_injective encode hinj

private lemma four_mul_le_pow {m : ℕ} (hm : 4 ≤ m) : m * 4 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    omega

/-- Select the unique lexicographically least rotation on aperiodic words.
The short-period count works for either parity as soon as `s / 2 ≥ 4`. -/
theorem exists_period_selector (s : ℕ) [NeZero s] (hs : 9 ≤ s) (_hodd : Odd s) :
    ∃ sel : (Fin s → Bool) → Option (Fin s),
      (∀ y k, sel (fun i => y (i + k)) = (sel y).map (fun j => j - k)) ∧
      (𝔼 y, if sel y = none then (1 : ℝ) else 0) ≤ 1 / 4 := by
  refine ⟨selector, selector_rot, ?_⟩
  have hcount : Fintype.card {y : Fin s → Bool // selector y = none} * 4 ≤
      Fintype.card (Fin s → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc
      _ ≤ s / 2 * 2 ^ (s / 2) * 4 := Nat.mul_le_mul_right _ (periodic_card s)
      _ = s / 2 * 4 * 2 ^ (s / 2) := Nat.mul_right_comm _ _ _
      _ ≤ 2 ^ (s / 2) * 2 ^ (s / 2) :=
        Nat.mul_le_mul_right _ (four_mul_le_pow (by omega))
      _ ≤ 2 ^ s := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, ← Fintype.card_subtype,
    div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (by exact_mod_cast (by decide : 0 < 4)),
    one_mul]
  exact_mod_cast hcount

end CB
