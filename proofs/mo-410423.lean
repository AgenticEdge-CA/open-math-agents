import OMAStatements.S_mo_410423

-- Credit: @AgenticEdge-CA
open OMA.S_mo_410423
open scoped Matrix.Norms.Frobenius

private lemma hermitian_finrank (n : ℕ) :
    Module.finrank ℝ (HermitianSpace n) = n ^ 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker (imaginaryPart (A := Square n))
  rw [LinearMap.range_eq_top.mpr imaginaryPart_surjective, finrank_top, ker_imaginaryPart] at h
  change Module.finrank ℝ (HermitianSpace n) + Module.finrank ℝ (HermitianSpace n) =
    Module.finrank ℝ (Matrix (Fin n) (Fin n) ℂ) at h
  simp only [Module.finrank_matrix, Fintype.card_fin, Complex.finrank_real_complex] at h
  rw [pow_two]
  omega

private noncomputable def entries (n : ℕ) : Square n →ₗ[ℝ] Coordinates n where
  toFun M := WithLp.toLp 2 fun k =>
    if k.1 then (M k.2.1 k.2.2).re else (M k.2.1 k.2.2).im
  map_add' M N := by
    ext ⟨b, i, j⟩
    cases b <;> simp [Matrix.add_apply]
  map_smul' r M := by
    ext ⟨b, i, j⟩
    cases b <;> simp [Matrix.smul_apply]

private lemma entries_norm_sq {n : ℕ} (M : Square n) :
    ‖entries n M‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp_rw [Real.rpow_two, Complex.sq_norm, Complex.normSq_apply]
  simp [entries, Fintype.sum_prod_type, pow_two, Finset.sum_add_distrib]

private def commutatorMap {n : ℕ} (B : Square n) : Square n →ₗ[ℝ] Square n where
  toFun X := X * B - B * X
  map_add' X Y := by simp [add_mul, mul_add]; abel
  map_smul' r X := by simp [smul_sub]

theorem OMA.solution : type_of% @OMA.S_mo_410423.main := by
  intro n A B α β hα hβ
  refine ⟨hermitian_finrank n, ?_⟩
  let incl := (selfAdjoint.submodule ℝ (Square n)).subtype
  let F := (entries n).comp incl
  let G := ((entries n).comp (commutatorMap (B : Square n))).comp incl
  let L := (WithLp.linearEquiv 2 ℝ (Coordinates n × Coordinates n)).symm.toLinearMap.comp
    ((Real.sqrt α • F).prod (Real.sqrt β • G))
  refine ⟨L, WithLp.toLp 2 (Real.sqrt α • F A, 0), ?_⟩
  intro X
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖Real.sqrt α • entries n (X : Square n) - Real.sqrt α • entries n (A : Square n)‖ ^ 2 +
    ‖Real.sqrt β • entries n ((X : Square n) * B - (B : Square n) * X) - 0‖ ^ 2 = _
  rw [← smul_sub, ← map_sub, sub_zero, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hα.le, Real.sq_sqrt hβ.le,
    entries_norm_sq, entries_norm_sq]
