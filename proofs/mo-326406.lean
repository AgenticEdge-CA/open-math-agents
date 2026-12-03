import OMAStatements.S_mo_326406
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace OMA.Mo326406

open DihedralGroup

private abbrev G := DihedralGroup 4 × Multiplicative (ZMod 2)

-- The two nonidentity rotations in the set are inverse to each other.
private def D : Finset G :=
  {(r 0, 1), (r 0, Multiplicative.ofAdd 1), (sr 0, 1),
    (r 1, 1), (sr 2, Multiplicative.ofAdd 1), (r 3, 1)}

private theorem counts :
    ∀ g : G, g ≠ 1 →
      ((D.product D).filter (fun p => p.1 * p.2⁻¹ = g)).card = 2 := by
  decide

private theorem inverse_closed : D.image (fun d => d⁻¹) = D := by
  decide

end OMA.Mo326406

open OMA.Mo326406 DihedralGroup in
theorem OMA.solution : type_of% @OMA.S_mo_326406.main := by
  refine ⟨G, inferInstance, inferInstance, inferInstance, D, 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · exact counts
  · exact inverse_closed
  · refine ⟨(r 1, 1), (sr 0, 1), ?_⟩
    decide
