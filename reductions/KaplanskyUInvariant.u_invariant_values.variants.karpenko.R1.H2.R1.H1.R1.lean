import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R1
import Mathlib

/-!
# Generic diagonal seeds for odd u-invariants

Reduction of `KaplanskyUInvariant.u_invariant_values.variants.karpenko.R1.H2.R1.H1`
(countable maximal-index seeds) to two statements about the generic diagonal form
`<X_0, ..., X_k>` over a fraction field `K` of the polynomial ring
`MvPolynomial (Fin (k+1)) ℚ`.

* `H1` (elementary half): such a `K` is countable, has `2 ≠ 0`, the coefficients `X_i`
  are nonzero, and the generic diagonal form is anisotropic.
* `H2` (division half): for the dimensions of the parent statement, the even Clifford
  algebra of the generic diagonal form has no zero divisors. Classically it is a tensor
  product of generic quaternion algebras, hence a division algebra of index
  `2 ^ (k / 2)` (Lam, Introduction to Quadratic Forms over Fields, Ch. V; Karpenko,
  Fields of any u-invariant but a 2-power minus 1 or 3, Section 5).

Both hypotheses are stated for an arbitrary fraction field `K` of the polynomial ring,
so `main` applies them to the same instance `FractionRing (MvPolynomial (Fin (k+1)) ℚ)`.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R1_H1_R1

/-- The generic diagonal form over a fraction field of the rational polynomial ring is
anisotropic with nonzero coefficients, and the field is countable with `2 ≠ 0`. -/
def H1 : Prop :=
  ∀ (k : ℕ) (K : Type) [Field K] [Algebra (MvPolynomial (Fin (k+1)) ℚ) K]
    [IsFractionRing (MvPolynomial (Fin (k+1)) ℚ) K],
    Countable K ∧ NeZero (2 : K) ∧
    (∀ i : Fin (k+1),
      algebraMap (MvPolynomial (Fin (k+1)) ℚ) K (MvPolynomial.X i) ≠ 0) ∧
    (∀ x : Fin (k+1) → K,
      (∑ i, algebraMap (MvPolynomial (Fin (k+1)) ℚ) K (MvPolynomial.X i) * x i ^ 2) = 0 →
        x = 0)

/-- The even Clifford algebra of the generic diagonal form of the relevant odd dimension
has no zero divisors. -/
def H2 : Prop :=
  ∀ k : ℕ, Odd (k + 1) → 9 ≤ k + 1 →
    (∀ r, 2^r ≠ k + 2) → (∀ r, 2^r ≠ k + 4) →
    ∀ (K : Type) [Field K] [Algebra (MvPolynomial (Fin (k+1)) ℚ) K]
      [IsFractionRing (MvPolynomial (Fin (k+1)) ℚ) K],
      NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K
        (fun i : Fin (k+1) =>
          algebraMap (MvPolynomial (Fin (k+1)) ℚ) K (MvPolynomial.X i))))

theorem main : H1 → H2 →
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R1.H1 := by
  classical
  intro h1 h2 k hodd h9 hp1 hp3
  let A := MvPolynomial (Fin (k+1)) ℚ
  let B := FractionRing A
  obtain ⟨hc, hne, ha, han⟩ := h1 k B
  exact ⟨B, inferInstance, hne, hc,
    fun i : Fin (k+1) => algebraMap A B (MvPolynomial.X i),
    ha, han,
    h2 k hodd h9 hp1 hp3 B⟩

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R1_H1_R1
