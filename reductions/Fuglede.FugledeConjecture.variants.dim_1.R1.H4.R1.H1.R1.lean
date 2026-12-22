import OMAReductions.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1

/-!
# Rational-spectrum factorization for Dutkay-Lai Theorem 1.3(ii)

Splits `OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H1` into:
- `H1`: rational common spectrum -> finite cyclic group `ZMod N` common spectrum
  with collision-free reduction on every `S in A` (pure clearing of denominators),
- `H2`: real common spectrum -> rational common spectrum (Dutkay-Lai Theorem 1.3(ii)).
-/

namespace OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H1_R1

/-- Clearing denominators sends any common rational spectrum of a finite family
of integer sets to a common spectrum modulo a positive integer `N` with no
collisions when reducing any set in the family. -/
def H1 : Prop :=
  ∀ (p : ℕ), 0 < p →
    ∀ (Γ : Finset ℚ) (𝒜 : Finset (Finset ℤ)),
      Γ.card = p →
      (∀ S ∈ 𝒜, S.card = p ∧
        ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ →
          ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I * ((γ₁ : ℝ) - (γ₂ : ℝ)) * (k : ℝ)) = 0) →
      ∃ (N : ℕ) (_ : NeZero N) (Λ : Finset (ZMod N)), Λ.card = p ∧
        ∀ S ∈ 𝒜, Set.InjOn (fun k : ℤ => (k : ZMod N)) (↑S : Set ℤ) ∧
          ∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ →
            ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I *
              (((ξ₁.val : ℝ) - (ξ₂.val : ℝ)) * ((k : ZMod N).val : ℝ) / (N : ℝ))) = 0

/-- Rational-spectrum reduction step for finite families of integer sets sharing a real
spectrum of equal cardinality, isolating the real-to-rational step used in the parent
reduction (following Dutkay and Lai, Math. Proc. Cambridge Philos. Soc. 156 (2014),
Some reductions of the spectral set conjecture to integers, Section 3 / Theorem 1.3(ii)). -/
def H2 : Prop :=
  ∀ (p : ℕ), 0 < p →
    ∀ (Γ : Finset ℝ) (𝒜 : Finset (Finset ℤ)),
      Γ.card = p →
      (∀ S ∈ 𝒜, S.card = p ∧
        ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ →
          ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I * (γ₁ - γ₂) * (k : ℝ)) = 0) →
      ∃ (Γq : Finset ℚ), Γq.card = p ∧
        ∀ S ∈ 𝒜, S.card = p ∧
          ∀ γ₁ ∈ Γq, ∀ γ₂ ∈ Γq, γ₁ ≠ γ₂ →
            ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I * ((γ₁ : ℝ) - (γ₂ : ℝ)) * (k : ℝ)) = 0

theorem main : H1 → H2 → OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1.H1 := by
  intro hclear hrat p hp Γ 𝒜 hΓ h𝒜
  obtain ⟨Γq, hΓq, h𝒜q⟩ := hrat p hp Γ 𝒜 hΓ h𝒜
  exact hclear p hp Γq 𝒜 hΓq h𝒜q

end OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H4_R1_H1_R1
