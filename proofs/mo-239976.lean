import OMAStatements.S_mo_239976

open scoped BigOperators

private theorem fullRowRank_iff {n d : ℕ} (C : Matrix (Fin n) (Fin d) ℚ) :
    LinearIndependent ℚ C.row ↔ C.rank = n := by
  rw [linearIndependent_iff_card_eq_finrank_span, C.rank_eq_finrank_span_row]
  simpa only [Fintype.card_fin, Set.finrank] using
    (eq_comm : n = Module.finrank ℚ (Submodule.span ℚ (Set.range C.row)) ↔
      Module.finrank ℚ (Submodule.span ℚ (Set.range C.row)) = n)

theorem OMA.solution : type_of% @OMA.S_mo_239976.main := by
  classical
  intro n p lo hi x h
  have hx (i : Fin n) : IsIntegral ℚ (x i) := by
    obtain ⟨hp, _, _, hr, _⟩ := h i
    exact isAlgebraic_iff_isIntegral.mp ⟨p i, hp.ne_zero, hr⟩
  let K := IntermediateField.adjoin ℚ (Set.range x)
  let : Finite (Set.range x) := (Set.finite_range x).to_subtype
  let : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun _ ⟨i, hi⟩ => hi ▸ hx i
  let y (i : Fin n) : K :=
    ⟨x i, IntermediateField.subset_adjoin ℚ (Set.range x) ⟨i, rfl⟩⟩
  let B := Field.powerBasisOfFiniteOfSeparable ℚ K
  let C : Matrix (Fin n) (Fin B.dim) ℚ := fun i => B.basis.equivFun (y i)
  refine ⟨(B.gen : ℝ), B.dim, C, K.isIntegral_iff.mp B.isIntegral_gen, ?_, ?_, ?_⟩
  · rw [← K.minpoly_eq]
    exact B.natDegree_minpoly
  · intro i
    have hsum := congrArg K.val (B.basis.sum_repr (y i))
    rw [map_sum] at hsum
    have hterm (j : Fin B.dim) :
        K.val (B.basis.repr (y i) j • B.basis j) = (C i j : ℝ) * (B.gen : ℝ) ^ j.val := by
      change K.val (B.basis.repr (y i) j • B.basis j) =
        algebraMap ℚ ℝ (B.basis.repr (y i) j) * K.val B.gen ^ j.val
      rw [B.basis_eq_pow, Algebra.smul_def, map_mul, map_pow]
      exact congrArg (· * K.val B.gen ^ j.val) (K.val.commutes (B.basis.repr (y i) j))
    simp_rw [hterm] at hsum
    exact hsum.symm
  · have hreal : LinearIndependent ℚ x ↔ LinearIndependent ℚ y :=
      K.val.toLinearMap.linearIndependent_iff_of_injOn (v := y) K.val.injective.injOn
    have hcoordinates : LinearIndependent ℚ C.row ↔ LinearIndependent ℚ y :=
      B.basis.equivFun.toLinearMap.linearIndependent_iff_of_injOn (v := y)
        B.basis.equivFun.injective.injOn
    exact hreal.trans (hcoordinates.symm.trans (fullRowRank_iff C))
