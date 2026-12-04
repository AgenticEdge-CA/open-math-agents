import OMAStatements.S_mo_258440
import Mathlib.Combinatorics.Enumerative.DoubleCounting

theorem OMA.solution : type_of% @OMA.S_mo_258440.main := by
  intro V _ _ blocks t k l hsize hindex
  let sets := (Finset.univ : Finset V).powersetCard t
  let inc := fun T B : Finset V => T ⊆ B
  have above (T) (hT : T ∈ sets) : (blocks.bipartiteAbove inc T).card = l :=
    hindex T (Finset.mem_powersetCard.mp hT).2
  have below (B) (hB : B ∈ blocks) : (sets.bipartiteBelow inc B).card = k.choose t := by
    have h : sets.bipartiteBelow inc B = B.powersetCard t := by
      ext T
      simp [Finset.bipartiteBelow, sets, inc, Finset.mem_powersetCard, and_comm]
    rw [h, Finset.card_powersetCard, hsize B hB]
  simpa [sets, Finset.card_powersetCard, Nat.mul_comm l] using
    Finset.card_mul_eq_card_mul inc above below
