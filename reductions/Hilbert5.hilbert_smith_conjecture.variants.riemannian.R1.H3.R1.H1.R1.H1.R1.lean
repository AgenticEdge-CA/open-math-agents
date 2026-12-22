import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_variants_riemannian_R1_H3_R1_H1_R1
import Mathlib

/-!
Reduction of the compact Lie approximation hypothesis
`Hilbert5.hilbert_smith_conjecture.variants.riemannian.R1.H3.R1.H1.R1.H1`.

A finite dimensional real matrix representation of a group `L` is recorded as a continuous
monoid homomorphism `ρ : L →* Matrix ι ι ℝ` for a finite index type `ι`. Because `L` is a
group, every `ρ g` is invertible with inverse `ρ g⁻¹`, so this is the same data as a
continuous homomorphism into the general linear group.

* `H1` (small kernels from point separation): if the finite dimensional representations of a
  compact Hausdorff group separate its points from the identity, then every open
  neighbourhood `V` of the identity contains the kernel of a single finite dimensional
  representation. The proof is a compactness argument on the complement of `V` together
  with block diagonal sums of representations.
* `H2` (Peter and Weyl point separation): finite dimensional representations of a compact
  Hausdorff group separate points from the identity.
* `H3` (von Neumann and Cartan theorem in quotient form): for a continuous finite
  dimensional representation `ρ` of a compact Hausdorff group, the quotient by `ρ.ker`,
  which is a compact linear group, carries a Lie group structure.

Inside `main` the kernel of the representation produced by `H1` is shown to be a closed,
hence compact, normal subgroup contained in `V`.
-/

namespace OMA.R_Hilbert5_hilbert_smith_conjecture_variants_riemannian_R1_H3_R1_H1_R1_H1_R1

/-- Small kernels from point separation: in a compact Hausdorff group whose finite
dimensional real matrix representations separate points from the identity, every open
neighbourhood of the identity contains the kernel of one such representation. -/
def H1 : Prop := ∀ (L : Type) [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [CompactSpace L] [T2Space L],
  (∀ g : L, g ≠ 1 → ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (ρ : L →* Matrix ι ι ℝ), Continuous ρ ∧ ρ g ≠ 1) →
  ∀ V : Set L, IsOpen V → (1 : L) ∈ V →
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ρ : L →* Matrix ι ι ℝ),
      Continuous ρ ∧ (ρ.ker : Set L) ⊆ V

/-- Peter and Weyl point separation: finite dimensional real matrix representations of a
compact Hausdorff group separate points from the identity. -/
def H2 : Prop := ∀ (L : Type) [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [CompactSpace L] [T2Space L],
  ∀ g : L, g ≠ 1 → ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (ρ : L →* Matrix ι ι ℝ), Continuous ρ ∧ ρ g ≠ 1

/-- Von Neumann and Cartan theorem for compact linear groups, in quotient form: for a
continuous finite dimensional representation `ρ` of a compact Hausdorff group, the quotient
by `ρ.ker` carries a Lie group structure. -/
def H3 : Prop := ∀ (L : Type) [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [CompactSpace L] [T2Space L],
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : L →* Matrix ι ι ℝ),
      Continuous ρ → AdmitsLieGroupStructure (L ⧸ ρ.ker)

theorem main : H1 → H2 → H3 →
    OMA.R_Hilbert5_hilbert_smith_conjecture_variants_riemannian_R1_H3_R1_H1_R1.H1 := by
  intro hsmall hpw hcartan L _ _ _ _ _ V hV h1V
  obtain ⟨ι, hF, hD, ρ, hρ, hker⟩ := hsmall L (hpw L) V hV h1V
  have hclosed : IsClosed (ρ.ker : Set L) := by
    have : T2Space (Matrix ι ι ℝ) := inferInstanceAs (T2Space (ι → ι → ℝ))
    have hset : (ρ.ker : Set L) = {g : L | ρ g = 1} := by
      ext g
      exact Iff.rfl
    rw [hset]
    exact isClosed_eq hρ continuous_const
  exact ⟨ρ.ker, inferInstance, hclosed.isCompact, hker, hcartan L ι ρ hρ⟩

end OMA.R_Hilbert5_hilbert_smith_conjecture_variants_riemannian_R1_H3_R1_H1_R1_H1_R1
