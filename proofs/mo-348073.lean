import OMAStatements.S_mo_348073

-- Problem: The log transform turns scalar multiplication into addition. Is there an analogous transformation for matrix-vector multiplication?
-- Upstream: formal-conjectures statements/mo-348073.lean:0 (declaration OMA.S_mo_348073.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_348073.main := by
  intro B _ ⟨f, hf, h⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
  have hdet : A.det ≠ 0 := by
    simp [A, Matrix.det_fin_two]
  obtain ⟨c, hc⟩ := h A hdet
  let x : Fin 2 → ℝ := ![1, 0]
  have hx0 : x ≠ 0 := by
    intro h0
    have := congr_fun h0 0
    simp [x] at this
  have hAx : A.mulVec x = x := by
    ext i
    fin_cases i <;> simp [A, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hc0 : c = 0 := by
    have h1 := hc x hx0
    rw [hAx] at h1
    simpa using h1.symm
  let y : Fin 2 → ℝ := ![0, 1]
  have hy0 : y ≠ 0 := by
    intro h0
    have := congr_fun h0 1
    simp [y] at this
  have hAy : A.mulVec y = ![0, 2] := by
    ext i
    fin_cases i <;> simp [A, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hfy : f (A.mulVec y) = f y := by
    simpa [hc0] using hc y hy0
  have heq : A.mulVec y = y := hf hfy
  rw [hAy] at heq
  have h21 := congr_fun heq 1
  norm_num [y] at h21
