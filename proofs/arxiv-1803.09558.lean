import OMAStatements.S_arxiv_1803_09558
import Mathlib.FieldTheory.KummerPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_09558.main := by
  intro k _ p _ hp f hf hsupport
  have : Fact (Irreducible (Polynomial.X ^ p - Polynomial.C f)) := by
    constructor
    apply X_pow_sub_C_irreducible_of_prime hp
    intro b hb
    apply hf
    apply HahnSeries.coeff_order_eq_zero.mp
    apply hsupport
    refine ⟨b.order, ?_⟩
    rw [← hb, HahnSeries.order_pow, nsmul_eq_mul]
  exact Field.toIsField _
