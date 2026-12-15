import CBMoment
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.LinearCombination

/-! Distance-three packing by two checksums (§3). -/

open Finset
open scoped BigOperators

namespace CB

-- A Lucas certificate with base 2 for the modulus of the weighted checksum.
private theorem code_prime : Nat.Prime 5000000029 := by
  apply lucas_primality _ 2
  · change (2 : ZMod 5000000029) ^ 5000000028 = 1
    reduce_mod_char
  intro q hq hd
  change q ∣ 2 * 2 * 3 * 401 * 1039069 at hd
  have h401 : Nat.Prime 401 := by norm_num
  have hlarge : Nat.Prime 1039069 := by norm_num
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq Nat.prime_three, Nat.prime_dvd_prime_iff_eq hq h401,
    Nat.prime_dvd_prime_iff_eq hq hlarge, or_self] at hd
  rcases hd with ((rfl | rfl) | rfl) | rfl <;>
    norm_num only [Nat.reduceSub, Nat.reduceDiv] <;> reduce_mod_char <;> decide

private def digit {b : ℕ} : Option (Fin b) → ℕ
  | none => 0
  | some j => j.val + 1

private theorem digit_le {b : ℕ} (a : Option (Fin b)) : digit a ≤ b := by
  cases a with
  | none => exact Nat.zero_le _
  | some j => exact j.isLt

private theorem digit_inj {b : ℕ} : Function.Injective (digit (b := b)) := by
  intro a c
  cases a <;> cases c <;> simp [digit, Fin.ext_iff]

private theorem cast_inj_lt {n a c : ℕ} (ha : a < n) (hc : c < n)
    (h : (a : ZMod n) = c) : a = c := by
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hc] using congrArg ZMod.val h

-- Equality of the full sums restricts to any set containing the exceptional coordinates.
private theorem restrict_sum {I A : Type} [Fintype I] [AddCommGroup A]
    {f g : I → A} (s : Finset I) (hs : ∑ i, f i = ∑ i, g i)
    (h : ∀ i ∉ s, f i = g i) : ∑ i ∈ s, f i = ∑ i ∈ s, g i := by
  rw [← sub_eq_zero, ← sum_sub_distrib, sum_subset (subset_univ s)
    (fun i _ hi => sub_eq_zero.mpr (h i hi)), sum_sub_distrib, hs, sub_self]

private def checksum {m b : ℕ} (y : Fin m → Option (Fin b)) :
    ZMod 4601 × ZMod 5000000029 :=
  (∑ i, (digit (y i) : ZMod 4601), ∑ i, (i.val : ZMod 5000000029) * digit (y i))

private theorem checksum_distance {m b : ℕ} (hm : m = 5000000000) (hb : b = 2300)
    {y z : Fin m → Option (Fin b)} (hc : checksum y = checksum z)
    (i k : Fin m) (h : ∀ l, l ≠ i → l ≠ k → y l = z l) : y = z := by
  have hout (l : Fin m) (hl : l ∉ ({i, k} : Finset (Fin m))) : y l = z l := by
    simp only [mem_insert, mem_singleton, not_or] at hl
    exact h l hl.1 hl.2
  have hs := restrict_sum {i, k} (show ∑ l, (digit (y l) : ZMod 4601) =
      ∑ l, (digit (z l) : ZMod 4601) from congrArg Prod.fst hc) (by
    intro l hl
    rw [hout l hl])
  have hbound (a c : Option (Fin b)) : digit a + digit c < 4601 := by
    have := digit_le a
    have := digit_le c
    omega
  by_cases hik : i = k
  · subst k
    simp only [insert_eq_of_mem (mem_singleton_self i), sum_singleton] at hs
    have hi := digit_inj (cast_inj_lt ((digit_le (y i)).trans_lt (by omega))
      ((digit_le (z i)).trans_lt (by omega)) hs)
    funext l
    by_cases hl : l = i
    · exact hl ▸ hi
    · exact h l hl hl
  have hw := restrict_sum {i, k} (show ∑ l, (l.val : ZMod 5000000029) * digit (y l) =
      ∑ l, (l.val : ZMod 5000000029) * digit (z l) from congrArg Prod.snd hc) (by
    intro l hl
    rw [hout l hl])
  simp only [sum_pair hik] at hs hw
  rw [← Nat.cast_add, ← Nat.cast_add] at hs
  have he := cast_inj_lt (hbound _ _) (hbound _ _) hs
  have hp : (digit (y i) : ZMod 5000000029) + digit (y k) = digit (z i) + (digit (z k) :
      ZMod 5000000029) := by rw [← Nat.cast_add, ← Nat.cast_add, he]
  have hz : ((i.val : ZMod 5000000029) - k.val) * (digit (y i) - (digit (z i) :
      ZMod 5000000029)) = 0 := by
    linear_combination hw - (k.val : ZMod 5000000029) * hp
  let : Fact (Nat.Prime 5000000029) := ⟨code_prime⟩
  have hne : (i.val : ZMod 5000000029) ≠ k.val :=
    fun e => hik (Fin.ext (cast_inj_lt (by omega) (by omega) e))
  have hd := cast_inj_lt ((digit_le (y i)).trans_lt (by omega))
    ((digit_le (z i)).trans_lt (by omega))
    (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)))
  have hi : y i = z i := digit_inj hd
  have hk : y k = z k := digit_inj (by omega)
  funext l
  by_cases hli : l = i
  · exact hli ▸ hi
  by_cases hlk : l = k
  · exact hlk ▸ hk
  exact h l hli hlk

-- For a fixed symbol the miss probability is at most exp (-10).
private theorem miss_bound {m : ℕ} (hm : m = 5000000000) {p : ℝ}
    (hp : 0 ≤ p) (hu : p ≤ 1 - 2 / 10 ^ 9) : p ^ m ≤ 1 / 9200 := by
  calc
    p ^ m ≤ Real.exp (-(2 / 10 ^ 9)) ^ m := by
      exact pow_le_pow_left₀ hp (hu.trans (by
        rw [sub_eq_add_neg, add_comm]
        exact Real.add_one_le_exp _)) _
    _ = Real.exp (-1) ^ 10 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hm]
      norm_num
    _ ≤ (0.39 : ℝ) ^ 10 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_neg_one_lt_d9.le.trans (by norm_num)) _
    _ ≤ _ := by norm_num

private theorem miss_probability {Ω : Type} [Fintype Ω] [Nonempty Ω] {m b : ℕ}
    (hm : m = 5000000000) (label : Ω → Option (Fin b)) (j : Fin b)
    (hq : (2 : ℝ) / 10 ^ 9 ≤ 𝔼 x, if label x = some j then (1 : ℝ) else 0) :
    (𝔼 x : Fin m → Ω, if ∀ i, label (x i) ≠ some j then (1 : ℝ) else 0) ≤ 1 / 9200 := by
  let f (x : Ω) : ℝ := if label x ≠ some j then 1 else 0
  have hpi := expect_prod_pi (fun (_ : Fin m) => f)
  simp only [f, prod_boole, mem_univ, forall_const, prod_const, card_univ, Fintype.card_fin] at hpi
  rw [hpi]
  apply miss_bound hm
  · exact expect_nonneg fun _ _ => by split <;> norm_num
  · have he : (𝔼 x, f x) = 1 - 𝔼 x, if label x = some j then (1 : ℝ) else 0 := by
      calc
        _ = 𝔼 x, ((1 : ℝ) - (if label x = some j then 1 else 0)) := by
          apply expect_congr rfl
          intro x _
          by_cases hx : label x = some j <;> simp [f, hx]
        _ = _ := by rw [expect_sub_distrib, Fintype.expect_const]
    exact he.le.trans (sub_le_sub_left hq 1)

private noncomputable def goodWords (m b : ℕ) : Finset (Fin m → Option (Fin b)) :=
  univ.filter fun y => ∀ j, ∃ i, y i = some j

-- Pointwise union bound, counting the labels absent from a word.
private theorem cover_word {m b : ℕ} (w : Fin m → Option (Fin b)) :
    1 - (∑ j : Fin b, if ∀ i, w i ≠ some j then (1 : ℝ) else 0) ≤
      ∑ y ∈ goodWords m b, if w = y then (1 : ℝ) else 0 := by
  rw [sum_ite_eq]
  have hn (j : Fin b) (_ : j ∈ univ) : 0 ≤ if ∀ i, w i ≠ some j then (1 : ℝ) else 0 := by
    split <;> norm_num
  split
  · exact sub_le_self _ (sum_nonneg hn)
  · rename_i hw
    simp only [goodWords, mem_filter, mem_univ, true_and] at hw
    obtain ⟨j, hj⟩ := not_forall.mp hw
    have ha : ∀ i, w i ≠ some j := not_exists.mp hj
    exact sub_nonpos.mpr ((ite_eq_left ha).symm.le.trans (single_le_sum hn (mem_univ j)))

private theorem good_mass {Ω : Type} [Fintype Ω] [Nonempty Ω] {m b : ℕ}
    (hm : m = 5000000000) (hb : b = 2300) (label : Ω → Option (Fin b))
    (hq : ∀ j, (2 : ℝ) / 10 ^ 9 ≤ 𝔼 x, if label x = some j then (1 : ℝ) else 0) :
    (3 : ℝ) / 4 ≤ ∑ y ∈ goodWords m b, 𝔼 x : Fin m → Ω,
      if (fun i => label (x i)) = y then (1 : ℝ) else 0 := by
  have h := expect_le_expect (s := univ) fun (x : Fin m → Ω) _ =>
    cover_word (fun i => label (x i))
  rw [expect_sub_distrib, Fintype.expect_const, expect_sum_comm, expect_sum_comm] at h
  refine le_trans ?_ h
  have hu := sum_le_sum (s := univ) fun (j : Fin b) _ => miss_probability hm label j (hq j)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
  refine le_trans ?_ (sub_le_sub_left hu 1)
  norm_num [hb]

/-- A single checksum class of good words has distance at least three and carries
at least the average good-word mass over the `4601 * 5000000029` colors. -/
theorem code_exists {Ω : Type} [Fintype Ω] [Nonempty Ω] (m b : ℕ)
    (hm : m = 5000000000) (hb : b = 2300) (label : Ω → Option (Fin b))
    (hq : ∀ j, (2 : ℝ) / 10 ^ 9 ≤ 𝔼 x, if label x = some j then (1 : ℝ) else 0) :
    ∃ C : Finset (Fin m → Option (Fin b)),
      (∀ y ∈ C, ∀ j, ∃ i, y i = some j) ∧
      (∀ y ∈ C, ∀ z ∈ C, ∀ i k, (∀ l, l ≠ i → l ≠ k → y l = z l) → y = z) ∧
      (3 : ℝ) / (4 * 4601 * 5000000029) ≤
        ∑ y ∈ C, 𝔼 x : Fin m → Ω, if (fun i => label (x i)) = y then (1 : ℝ) else 0 := by
  have htotal := good_mass hm hb label hq
  have hcard : #(univ : Finset (ZMod 4601 × ZMod 5000000029)) •
      ((3 : ℝ) / (4 * 4601 * 5000000029)) ≤ 3 / 4 := by
    rw [card_univ, Fintype.card_prod, ZMod.card, ZMod.card, nsmul_eq_mul]
    norm_num
  obtain ⟨c, _, hc⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (f := checksum) (fun _ _ => mem_univ _) univ_nonempty (hcard.trans htotal)
  refine ⟨(goodWords m b).filter fun y => checksum y = c, ?_, ?_, hc⟩
  · intro y hy
    exact (mem_filter.mp (mem_filter.mp hy).1).2
  · intro y hy z hz
    exact checksum_distance hm hb ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)

end CB
