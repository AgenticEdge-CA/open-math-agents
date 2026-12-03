import Mathlib

namespace OMA.S_mo_306041

variable {F : Type*} [Field F]

noncomputable def t : LaurentSeries F := HahnSeries.single (1 : ℤ) 1

noncomputable def fractionalLinear (a b c d : F) : LaurentSeries F :=
  (a • t + HahnSeries.C b) / (c • t + HahnSeries.C d)

/-- A single rational function, represented by p/q, yields the prescribed
Laurent series at the two arguments. At a constant argument the rational
function must be regular there, as witnessed by the choice of denominator. -/
def commonExpansion (A B x y : LaurentSeries F) : Prop :=
  ∃ p q : Polynomial F,
    let ev := fun (r : Polynomial F) (z : LaurentSeries F) =>
      r.eval₂ HahnSeries.C z
    ev q x ≠ 0 ∧ ev q y ≠ 0 ∧
      A = ev p x / ev q x ∧ B = ev p y / ev q y

abbrev Row (F : Type*) (n : ℕ) := Fin n ⊕ Fin n → F

/-- The entries are coefficients of the numerator basis and of the
denominator basis multiplied by the prescribed series. -/
noncomputable def relationRow (n : ℕ) (A x : LaurentSeries F) (k : ℤ) : Row F n :=
  Sum.elim (fun i : Fin n => (x ^ (i : ℕ)).coeff k)
    (fun i : Fin n => -((x ^ (i : ℕ) * A).coeff k))

noncomputable def denominatorRow (n : ℕ) (x : LaurentSeries F) (k : ℤ) : Row F n :=
  Sum.elim (fun _ => 0) (fun i : Fin n => (x ^ (i : ℕ)).coeff k)

/-- At bound n, adjoining some denominator row at each argument must
increase the rank of the relation rows. Only Laurent coefficients occur
in these rows, and the row space has at most 2n dimensions. -/
def coefficientCondition (n : ℕ) (A B x y : LaurentSeries F) : Prop :=
  let rows := Submodule.span F
    (Set.range (relationRow n A x) ∪ Set.range (relationRow n B y))
  (∃ k : ℤ, denominatorRow n x k ∉ rows) ∧
    (∃ k : ℤ, denominatorRow n y k ∉ rows)

/-- A translation and, more generally, a fractional-linear substitution
admit exactly the pairs passing a coefficient test at some degree bound.
The last hypothesis excludes an identically zero substitution denominator. -/
theorem main :
    (∀ (A B x y : LaurentSeries F) (n m : ℕ), n ≤ m →
      coefficientCondition n A B x y → coefficientCondition m A B x y) ∧
    (∀ (A B : LaurentSeries F) (c : F),
      commonExpansion A B t (t - HahnSeries.C c) ↔
        ∃ n : ℕ, coefficientCondition n A B t (t - HahnSeries.C c)) ∧
    (∀ (A B : LaurentSeries F) (a b c d : F), c ≠ 0 ∨ d ≠ 0 →
      (commonExpansion A B t (fractionalLinear a b c d) ↔
        ∃ n : ℕ, coefficientCondition n A B t (fractionalLinear a b c d))) := by sorry

end OMA.S_mo_306041
