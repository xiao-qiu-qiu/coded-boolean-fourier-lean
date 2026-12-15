import CBConstruction
import CBLayer
import CBLayerBudget

/-! Public statements use only ordinary finite cubes, real arithmetic and finite averages.
    A true bit denotes +1 and a false bit denotes −1. -/
open scoped BigOperators
namespace CodedBoolean
open CB

/-- The full budget range, including the one-coordinate case. -/
theorem cyclic_boolean_fourier (d : ℕ) (hd : 1 ≤ d) :
    ∃ (n : ℕ) (hn : 0 < n) (f : (Fin n → Bool) → Bool),
      let coeff := fun S : Finset (Fin n) =>
        𝔼 x : Fin n → Bool, (if f x then (1:ℝ) else -1) *
          ∏ i ∈ S, (if x i then (1:ℝ) else -1)
      (n : ℝ) ≤ (d : ℝ) ^ (1 + (1 : ℝ)/10^12) ∧
      (∀ x, f (fun i => !(x i)) = !(f x)) ∧
      (∀ x, f (fun i => x ⟨(i.val+1) % n, Nat.mod_lt _ hn⟩) = f x) ∧
      (∀ S : Finset (Fin n), d < S.card → coeff S = 0) ∧
      (∀ i j : Fin n, coeff {i} = coeff {j}) ∧
      (∀ i : Fin n, 0 < coeff {i}) ∧
      (d : ℝ) ^ (1/2 + (1 : ℝ)/10^28) / 1024 ≤ ∑ i : Fin n, coeff {i} := by
  obtain ⟨n, hn, f, hdim, ha, hc, hcost, hgain⟩ := construction d hd
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpos : 0 < corr f := lt_of_lt_of_le (by positivity) hgain
  rw [corr_eq] at hgain
  refine ⟨n, NeZero.pos n, f, hdim, ha, ?_, (hcost bit).zero_hat, hc.equal,
    singleton_pos hc hpos, hgain⟩
  intro x
  refine Eq.trans (congrArg f (funext fun i => congrArg x (Fin.ext ?_))) (hc x)
  exact (Nat.add_mod_mod i.val 1 n).symm

/-- Products on interleaved blocks, for all levels between one and the budget. -/
theorem cyclic_boolean_layer (d j : ℕ) (hj : 1 ≤ j) (hjd : j ≤ d) :
    ∃ (n : ℕ) (hn : 0 < n) (f : (Fin n → Bool) → Bool),
      let coeff := fun S : Finset (Fin n) =>
        𝔼 x : Fin n → Bool, (if f x then (1:ℝ) else -1) *
          ∏ i ∈ S, (if x i then (1:ℝ) else -1)
      (n : ℝ) ≤ (d : ℝ) ^ (1 + (1 : ℝ)/10^12) ∧
      (∀ x, f (fun i => x ⟨(i.val+1) % n, Nat.mod_lt _ hn⟩) = f x) ∧
      (∀ S : Finset (Fin n), d < S.card → coeff S = 0) ∧
      (∀ S : Finset (Fin n), S.card < j → coeff S = 0) ∧
      (∃ a : ℝ, 0 < a ∧ ∀ S : Finset (Fin n), S.card = j → coeff S = 0 ∨ coeff S = a) ∧
      (((d : ℝ)/j) ^ (1/2 + (1 : ℝ)/10^28) / 2048) ^ j ≤
        ∑ S : Finset (Fin n) with S.card = j, coeff S := by
  obtain ⟨hr, hmul, hdim, hbound⟩ := layer_budget d j hj hjd
  obtain ⟨n, hn, g, hsize, ha, hc, hcost, hgain⟩ := construction _ hr
  have : NeZero j := ⟨by omega⟩
  have hr' : 0 < ((d/j : ℕ) : ℝ) := Nat.cast_pos.mpr hr
  have hpos : 0 < corr g := lt_of_lt_of_le (by positivity) hgain
  obtain ⟨f, hcy, hdeg, hlow, heq, hsum⟩ := layer_product (j := j) g ha hc hcost hpos
  refine ⟨j*n, NeZero.pos _, f, hdim n hsize, ?_, ((hdeg.mono hmul) bit).zero_hat,
    hlow, heq, (pow_le_pow_left₀ (by positivity) (hbound.trans hgain) j).trans_eq hsum.symm⟩
  intro x
  refine Eq.trans (congrArg f (funext fun i => congrArg x (Fin.ext ?_))) (hcy x)
  exact (Nat.add_mod_mod i.val 1 (j*n)).symm

end CodedBoolean
