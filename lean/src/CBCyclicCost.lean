import CBInterleave
import CBCyclicDef

/-! Symmetry and degree of a cyclic readout with a parity fallback. -/

open Finset
noncomputable section
namespace CB

-- Each summand pays for the selector event and just one branch.
private theorem branch_cost {I A : Type} [Fintype A] {d e : ℕ}
    {pick : Cube I → A} (hp : Cost d pick) (branch : A → Cube I → Bool)
    (h : ∀ a, Cost e (branch a)) :
    Cost (d + e) (fun x => branch (pick x) x) := by
  classical
  intro u
  let term (a : A) (x : Cube I) := (if pick x = a then (1 : ℝ) else 0) * u (branch a x)
  have ht (a : A) : Low (d + e) (term a) :=
    (hp (fun z => if z = a then 1 else 0)).mul (h a u)
  apply (Low.sum univ term (fun a _ => ht a)).congr
  intro x
  simp [term, ite_mul]

variable {s b e r : ℕ}

private theorem block_tuple_cost {f : Cube (Fin b) → Bool} (hf : Cost e f) :
    Cost (s * e) (fun x : Cube (Fin (s * b)) => fun i : Fin s => f (block x i)) := by
  simpa only [Fintype.card_fin] using
    Cost.tuple (fun (i : Fin s) x => f (block x i)) (fun i => hf.block i)

private theorem update_read [NeZero b] {f : Cube (Fin b) → Bool} (hf : Cyclic f)
    (w : Fin s → Cube (Fin b)) (i k : Fin s) :
    f (Function.update w i (fun j => w i (j + 1)) k) = f (w k) := by
  by_cases h : k = i
  · subst k
    rw [Function.update_self, hf (w i)]
  · rw [Function.update_of_ne h]

private theorem parity_odd (hs : Odd s) (x : Cube (Fin s)) :
    parity (flip x) = !(parity x) := by
  apply bit_inj
  rw [bit_not, bit_parity, bit_parity]
  simp only [walsh, flip, bit_not, prod_neg, card_univ, Fintype.card_fin, hs.neg_one_pow,
    neg_one_mul]

private theorem parity_shift [NeZero s] (x : Cube (Fin s)) :
    parity (fun i => x (i + 1)) = parity x := by
  apply bit_inj
  rw [bit_parity, bit_parity]
  exact Equiv.prod_comp (Equiv.addRight (1 : Fin s)) (fun i => bit (x i))

private theorem majority_cyclic [NeZero b] : Cyclic (maj (b := b)) := by
  intro x
  have h : total (fun i => x (i + 1)) = total x :=
    total_equiv (Equiv.addRight (1 : Fin b)) x
  simp only [maj, h]

private theorem read_cost [NeZero s] (Y Z : Cube (Fin b) → Bool)
    (dy : Cost e Y) (dz : Cost e Z) (sel : Cube (Fin s) → Option (Fin s))
    (g : Cube (Fin s) → Bool) (dg : Cost r g) (a : Fin s) (negate : Bool) :
    Cost (s * e + max (r * b) (s * e)) (fun x => rotateRead Y Z sel g a negate (block x)) := by
  let branch (p : Option (Fin s)) (x : Cube (Fin (s * b))) : Bool :=
    match p with
    | some j => g (fun i => maj (block x (i + (j + a))))
    | none => if negate then !(parity (fun i : Fin s => Z (block x i)))
              else parity (fun i : Fin s => Z (block x i))
  apply branch_cost ((block_tuple_cost (s := s) dy).map sel) branch
  intro p
  cases p with
  | none =>
    exact ((block_tuple_cost (s := s) dz).map
      (fun z => if negate then !(parity z) else parity z)).mono (le_max_right _ _)
  | some j =>
    have dm : Cost b (maj (b := b)) := by
      intro u
      simpa only [Fintype.card_fin] using Low.full (fun x : Cube (Fin b) => u (maj x))
    apply Cost.mono _ (le_max_left (r * b) (s * e))
    intro u
    exact (dg u).comp (fun i x => maj (block x (i + (j + a))))
      (fun i => dm.block (i + (j + a)))

/-- The interleaved readout is odd and cyclic, with the selector cost paid once. -/
theorem cyclic_structure {s b e r : ℕ} [NeZero s] [NeZero b] (hs : Odd s) (hb : Odd b)
    (Y Z : Cube (Fin b) → Bool) (cy : Cyclic Y) (cz : Cyclic Z)
    (ey : ∀ x, Y (flip x) = Y x) (oz : Antipodal Z) (dy : Cost e Y) (dz : Cost e Z)
    (sel : Cube (Fin s) → Option (Fin s))
    (hsel : ∀ y k, sel (fun i => y (i + k)) = (sel y).map (fun j => j - k))
    (g : Cube (Fin s) → Bool) (og : Antipodal g) (dg : Cost r g) (a : Fin s) (negate : Bool) :
    let f := fun x => rotateRead Y Z sel g a negate (block x)
    Antipodal f ∧ Cyclic f ∧ Cost (s * e + max (r * b) (s * e)) f := by
  refine ⟨?_, ?_, read_cost Y Z dy dz sel g dg a negate⟩
  · intro x
    change rotateRead Y Z sel g a negate (fun i => flip (block x i)) =
      !(rotateRead Y Z sel g a negate (block x))
    unfold rotateRead
    unfold Antipodal at oz
    simp_rw [ey, oz, maj_flip hb]
    cases sel (fun i => Y (block x i)) with
    | some j => exact og (fun i => maj (block x (i + (j + a))))
    | none =>
      have hp := parity_odd hs (fun i => Z (block x i))
      unfold flip at hp
      cases negate <;> simp [hp]
  · apply cyclic_block (rotateRead Y Z sel g a negate)
    · intro w i
      unfold rotateRead
      simp_rw [update_read cy w i, update_read cz w i, update_read majority_cyclic w i]
    · intro w
      unfold rotateRead
      rw [hsel (fun i => Y (w i)) 1]
      cases sel (fun i => Y (w i)) with
      | none => simp only [Option.map_none, parity_shift (fun i => Z (w i))]
      | some j =>
        have h (i : Fin s) : i + (j - 1 + a) + 1 = i + (j + a) := by
          rw [add_assoc, add_right_comm (j - 1) a 1, sub_add_cancel]
        simp only [Option.map_some, h]

end CB
