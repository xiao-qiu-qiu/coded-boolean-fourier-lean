import CBInterleave
import CBCyclicDef

/-! The first nonzero Fourier layer of an interleaved product. -/

open Finset
open scoped BigOperators
noncomputable section
namespace CB

variable {n j : ℕ}

private def layerIndex (j n : ℕ) : Fin j × Fin n ≃ Fin (j * n) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm n j)))

private def part (S : Finset (Fin (j * n))) (i : Fin j) : Finset (Fin n) :=
  univ.filter fun l => blockIndex i l ∈ S

private theorem walsh_blocks (S : Finset (Fin (j * n))) (x : Cube (Fin (j * n))) :
    walsh S x = ∏ i : Fin j, walsh (part S i) (block x i) := by
  let a (k : Fin (j * n)) := if k ∈ S then bit (x k) else 1
  calc
    walsh S x = ∏ k, a k := (prod_ite_mem_eq S (fun k => bit (x k))).symm
    _ = ∏ q : Fin j × Fin n, a (layerIndex j n q) := ((layerIndex j n).prod_comp a).symm
    _ = _ := by
      rw [Fintype.prod_prod_type]
      simp only [walsh, part, prod_filter]
      rfl

private def layerFun (j : ℕ) (g : Cube (Fin n) → Bool) (x : Cube (Fin (j * n))) :=
  parity (fun i : Fin j => g (block x i))

private theorem layer_hat (g : Cube (Fin n) → Bool) (S : Finset (Fin (j * n))) :
    hat (bit ∘ layerFun j g) S = ∏ i : Fin j, hat (bit ∘ g) (part S i) := by
  let a (i : Fin j) (w : Cube (Fin n)) := bit (g w) * walsh (part S i) w
  calc
    _ = 𝔼 x : Cube (Fin (j * n)), ∏ i, a i (block x i) := by
      refine expect_congr rfl fun x _ => ?_
      rw [Function.comp_apply, layerFun, bit_parity, walsh_blocks S]
      simp only [a, walsh, prod_mul_distrib]
    _ = 𝔼 w : Fin j → Cube (Fin n), ∏ i, a i (w i) := expect_block (fun w => ∏ i, a i (w i))
    _ = _ := expect_prod_pi a

private theorem hat_empty_zero {g : Cube (Fin n) → Bool} (hg : Antipodal g) :
    hat (bit ∘ g) ∅ = 0 := by
  have h := expect_flip (fun x => bit (g x))
  unfold Antipodal at hg
  simp only [hg, bit_not, expect_neg_distrib] at h
  simp only [hat, Function.comp_apply, walsh, prod_empty, mul_one]
  linarith

-- A transversal contains one index in each block, and its parts recover the choices.
private def transversal (v : Fin j → Fin n) : Finset (Fin (j * n)) :=
  univ.image (fun i => blockIndex i (v i))

private theorem blockIndex_inj {i i' : Fin j} {l l' : Fin n}
    (h : blockIndex i l = blockIndex i' l') : i = i' ∧ l = l' :=
  Prod.mk.inj ((layerIndex j n).injective (a₁ := (i, l)) (a₂ := (i', l')) h)

private theorem card_transversal (v : Fin j → Fin n) : (transversal v).card = j := by
  have hi : Function.Injective (fun i => blockIndex i (v i)) :=
    fun _ _ h => (blockIndex_inj h).1
  rw [transversal, card_image_of_injective _ hi, card_univ, Fintype.card_fin]

private theorem part_transversal (v : Fin j → Fin n) (i : Fin j) :
    part (transversal v) i = {v i} := by
  ext l
  simp only [part, mem_filter, mem_univ, true_and, transversal, mem_image, mem_singleton]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨rfl, he⟩ := blockIndex_inj hk
    exact he.symm
  · rintro rfl
    exact ⟨i, rfl⟩

private theorem transversal_inj : Function.Injective (transversal (j := j) (n := n)) := by
  intro v w h
  funext i
  have he := congrArg (fun S => part S i) h
  simpa only [part_transversal, singleton_inj] using he

private theorem hat_transversal (g : Cube (Fin n) → Bool) (v : Fin j → Fin n) :
    hat (bit ∘ layerFun j g) (transversal v) = ∏ i, hat (bit ∘ g) {v i} := by
  simp only [layer_hat, part_transversal]

private theorem contains_transversal {g : Cube (Fin n) → Bool} (hg : Antipodal g)
    {S : Finset (Fin (j * n))} (h : hat (bit ∘ layerFun j g) S ≠ 0) :
    ∃ v : Fin j → Fin n, transversal v ⊆ S := by
  have hit (i : Fin j) : (part S i).Nonempty := by
    by_contra hi
    apply h
    rw [layer_hat]
    apply prod_eq_zero (mem_univ i)
    rw [not_nonempty_iff_eq_empty.mp hi, hat_empty_zero hg]
  choose v hv using hit
  exact ⟨v, image_subset_iff.mpr fun i _ => (mem_filter.mp (hv i)).2⟩

private theorem eq_transversal {g : Cube (Fin n) → Bool} (hg : Antipodal g)
    {S : Finset (Fin (j * n))} (hs : S.card = j) (h : hat (bit ∘ layerFun j g) S ≠ 0) :
    ∃ v : Fin j → Fin n, transversal v = S := by
  obtain ⟨v, hv⟩ := contains_transversal hg h
  exact ⟨v, eq_of_subset_of_card_le hv (by rw [hs, card_transversal])⟩

private theorem layer_sum (j : ℕ) {g : Cube (Fin n) → Bool} (hg : Antipodal g) :
    (∑ S : Finset (Fin (j * n)) with S.card = j, hat (bit ∘ layerFun j g) S) = (corr g) ^ j := by
  let T := univ.image (transversal (j := j) (n := n))
  have hsub : T ⊆ univ.filter (fun S : Finset (Fin (j * n)) => S.card = j) :=
    image_subset_iff.mpr fun v _ => mem_filter.mpr ⟨mem_univ _, card_transversal v⟩
  calc
    _ = ∑ S ∈ T, hat (bit ∘ layerFun j g) S := by
      symm
      apply sum_subset hsub
      intro S hs hmiss
      by_contra hne
      obtain ⟨v, hv⟩ := eq_transversal hg (mem_filter.mp hs).2 hne
      exact hmiss (mem_image.mpr ⟨v, mem_univ _, hv⟩)
    _ = ∑ v : Fin j → Fin n, ∏ i, hat (bit ∘ g) {v i} := by
      rw [show T = univ.image (transversal (j := j) (n := n)) from rfl,
        sum_image transversal_inj.injOn]
      exact sum_congr rfl fun v _ => hat_transversal g v
    _ = ∏ _i : Fin j, ∑ l : Fin n, hat (bit ∘ g) {l} :=
      (Fintype.prod_sum (fun (_ : Fin j) (l : Fin n) => hat (bit ∘ g) {l})).symm
    _ = _ := by rw [← corr_eq, prod_const, card_univ, Fintype.card_fin]

private theorem parity_cyclic [NeZero j] : Cyclic (parity (I := Fin j)) := by
  intro x
  apply bit_inj
  rw [bit_parity, bit_parity]
  exact Equiv.prod_comp (Equiv.addRight (1 : Fin j)) (fun i => bit (x i))

/-- Interleaving `j` copies and multiplying their signs puts the first nonzero
Fourier coefficients on level `j`, with total mass `(corr g) ^ j`. -/
theorem layer_product {n j r : ℕ} [NeZero n] [NeZero j]
    (g : Cube (Fin n) → Bool) (hg : Antipodal g) (hc : Cyclic g)
    (hd : Cost r g) (hpos : 0 < corr g) :
    ∃ f : Cube (Fin (j * n)) → Bool, Cyclic f ∧ Cost (j * r) f ∧
      (∀ S : Finset (Fin (j * n)), S.card < j → hat (bit ∘ f) S = 0) ∧
      (∃ a : ℝ, 0 < a ∧ ∀ S : Finset (Fin (j * n)), S.card = j →
        hat (bit ∘ f) S = 0 ∨ hat (bit ∘ f) S = a) ∧
      (∑ S : Finset (Fin (j * n)) with S.card = j, hat (bit ∘ f) S) = (corr g) ^ j := by
  refine ⟨layerFun j g, parity_cyclic.block_comp hc, ?_, ?_, ?_, layer_sum j hg⟩
  · have ht := Cost.tuple (fun (i : Fin j) x => g (block x i)) (fun i => hd.block i)
    rw [Fintype.card_fin] at ht
    exact ht.map parity
  · intro S hs
    by_contra hne
    obtain ⟨v, hv⟩ := contains_transversal hg hne
    exact hs.not_ge ((card_transversal v).symm.le.trans (card_le_card hv))
  · let c := hat (bit ∘ g) {0}
    have he (i : Fin n) : hat (bit ∘ g) {i} = c := hc.equal i 0
    have hp : 0 < c := by
      by_contra! hn
      apply hpos.not_ge
      rw [corr_eq]
      exact sum_nonpos (fun i _ => (he i).le.trans hn)
    refine ⟨c ^ j, pow_pos hp _, ?_⟩
    intro S hs
    by_cases hz : hat (bit ∘ layerFun j g) S = 0
    · exact Or.inl hz
    obtain ⟨v, rfl⟩ := eq_transversal hg hs hz
    right
    rw [hat_transversal]
    simp only [he, prod_const, card_univ, Fintype.card_fin]

end CB
