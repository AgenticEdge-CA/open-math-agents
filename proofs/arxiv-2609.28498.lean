import OMAStatements.S_arxiv_2609_28498

open OMA.S_arxiv_2609_28498

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_28498.main := by
  intro x y r s ρ a t u hr hρ hx hy _ _ _ _
  let p : Coord := ![r, s, ρ, a]
  have hp (i : Fin 4) := hasFDerivAt_apply (𝕜 := ℝ) i p
  have hx' : HasDerivAt x t (p 1) := hx
  have hy' : HasDerivAt y u (p 3) := hy
  have hd := ((hp 0).smul (hx'.hasFDerivAt.comp p (hp 1))).sub
    ((hp 2).smul (hy'.hasFDerivAt.comp p (hp 3)))
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![x s, t, y a, u]
  let v : Coord := ![1, r, -1, -ρ]
  let F : Coord → Coord := fun z => z 0 • x (z 1) - z 2 • y (z 3)
  change HasFDerivAt F _ p at hd
  have hm : (fderiv ℝ F p).toLinearMap.toMatrix (Pi.basisFun ℝ (Fin 4))
      (Pi.basisFun ℝ (Fin 4)) = (Matrix.of (fun i j => v i * A i j)).transpose := by
    rw [hd.fderiv]
    apply Matrix.ext
    intro i j
    fin_cases j <;> simp [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.single_apply,
      Matrix.transpose_apply, A, v, p, Pi.smul_apply, smul_eq_mul]
  change |((fderiv ℝ F p).toLinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4))).det| = _
  rw [hm, Matrix.det_transpose, Matrix.det_mul_column]
  simp [v, Fin.prod_univ_four, abs_mul, abs_of_pos hr, abs_of_pos hρ, A]
