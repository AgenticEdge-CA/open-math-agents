import OMAStatements.S_mo_358031

open scoped ContDiff

private theorem matrixExp_one_pos (A : Matrix (Fin 1) (Fin 1) ℝ) :
    0 < (NormedSpace.exp A).mulVec (1 : Fin 1 → ℝ) 0 := by
  have hA : Matrix.diagonal (fun _ : Fin 1 => A 0 0) = A := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [← hA, Matrix.exp_diagonal]
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.coe_exp, Real.exp_eq_exp_ℝ] using
    Real.exp_pos (A 0 0)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358031.main) := by
  intro h
  let φ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x => -x
  have hSmooth : ContDiff ℝ ∞ φ := contDiff_id.neg
  have hInv : Function.LeftInverse φ φ := by
    intro x
    exact neg_neg x
  have hZero : φ 0 = 0 := neg_zero
  obtain ⟨f, _, hf, hApprox⟩ :=
    h 1 φ φ hSmooth hSmooth hInv hInv hZero {1} isCompact_singleton 0 1 zero_lt_one
  have hPos : 0 < f 1 0 := by
    obtain ⟨n, a, b, _, hFormula⟩ := hf
    rw [hFormula]
    exact matrixExp_one_pos _
  have hSmall := hApprox 1 (Set.mem_singleton 1) 0 le_rfl
  let m : Fin 0 → (Fin 1 → ℝ) := 0
  have hEval : ‖(f 1 - φ 1 : Fin 1 → ℝ)‖ < 1 := by
    let D := iteratedFDeriv ℝ 0 f 1 - iteratedFDeriv ℝ 0 φ 1
    have hBound := D.le_opNorm m
    have hD : D m = f 1 - φ 1 := by
      simp [D, iteratedFDeriv_zero_apply]
    rw [hD] at hBound
    exact lt_of_le_of_lt (by simpa using hBound) hSmall
  have hCoord : ‖(f 1 - φ 1 : Fin 1 → ℝ) 0‖ ≤ ‖(f 1 - φ 1 : Fin 1 → ℝ)‖ :=
    norm_le_pi_norm _ _
  have hScalar : ‖f 1 0 + 1‖ < 1 := by
    simpa [φ, sub_neg_eq_add] using hCoord.trans_lt hEval
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at hScalar
  linarith
