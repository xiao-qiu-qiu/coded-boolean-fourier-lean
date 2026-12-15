import CBIteration
import CBCyclicParams
import CBPeriod
import CBSelector
import CBCorrelation
import CBCyclicCost

open scoped BigOperators
noncomputable section
namespace CB

theorem construction (d : ℕ) (hd : 1 ≤ d) :
    ∃ (n : ℕ) (_ : NeZero n) (f : Cube (Fin n) → Bool),
      (n : ℝ) ≤ (d : ℝ) ^ (1 + (1 : ℝ)/10^12) ∧
      Antipodal f ∧ Cyclic f ∧ Cost d f ∧
      (d : ℝ) ^ (1/2 + (1 : ℝ)/10^28) / 1024 ≤ corr f := by
  by_cases h : d < 4096
  · obtain ⟨g, ha, hc, hg, he⟩ := dictator
    refine ⟨1, inferInstance, g, ?_, ha, hc, hg.mono hd, (small_bound d hd h).trans_eq he.symm⟩
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
  obtain ⟨t, r, ht, hr, hgain, hbudget⟩ := cyclic_params d (by omega)
  obtain ⟨n, g, hn, ha, hc, he⟩ := odd_budget r (by omega)
  obtain ⟨s, hns, hs, hsodd, hdim, hdeg⟩ := hbudget n hn
  have : NeZero s := ⟨by omega⟩
  obtain ⟨g', ha', hc', he'⟩ := pad_odd g ha hc hns
  obtain ⟨Y, Z, cy, cz, ey, oz, bal, dy, dz⟩ := necklace t ht
  obtain ⟨sel, hsel, hbad⟩ := exists_period_selector s hs hsodd
  have hb : Odd (35^t : ℕ) := (by decide : Odd (35 : ℕ)).pow
  have hg : 0 ≤ corr g' := by rw [he']; exact le_trans (by positivity) he
  obtain ⟨a, neg, hcorr⟩ := cyclic_corr hb Y Z ey bal sel hbad g' hg
  obtain ⟨hf, hs', hd'⟩ := cyclic_structure hsodd hb Y Z cy cz ey oz dy dz sel hsel g' ha' hc' a neg
  refine ⟨s * 35^t, inferInstance, _, hdim, hf, hs', hd'.mono hdeg, hgain.trans ?_⟩
  rw [he'] at hcorr
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans hcorr

theorem singleton_pos {n : ℕ} [NeZero n] {f : Cube (Fin n) → Bool}
    (hf : Cyclic f) (hpos : 0 < corr f) (i : Fin n) : 0 < hat (bit ∘ f) {i} := by
  by_contra! h
  apply hpos.not_ge
  rw [corr_eq]
  exact Finset.sum_nonpos fun j _ => (hf.equal j i).le.trans h

end CB
