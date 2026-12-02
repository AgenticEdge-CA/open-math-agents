import OMAStatements.S_mo_496887

-- Problem: Sufficient condition for a density matrix to be positive definite
-- Upstream: formal-conjectures statements/mo-496887.lean:0 (declaration OMA.S_mo_496887.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Refutation: for k = 1 the classically correlated state
--   rho = (1/2) |00><00| + (1/2) |11><11|
-- is positive semidefinite with trace 1, its marginal is (1/2) I (positive definite,
-- operator norm 1/2), all three Pauli expectations on the last qubit vanish, and yet
-- rho is singular (its (0,1),(0,1) diagonal entry is 0).

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace OMA.S_mo_496887

private noncomputable def dd : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = p.2 then 1 / 2 else 0

private noncomputable def rho : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.diagonal dd

private lemma half_pos : (0 : ℂ) < 1 / 2 := by
  rw [Complex.lt_def]
  norm_num

private lemma rho_psd : rho.PosSemidef := by
  rw [rho, Matrix.posSemidef_diagonal_iff]
  intro p
  unfold dd
  split_ifs
  · exact half_pos.le
  · exact le_refl 0

private lemma rho_tr : rho.trace = 1 := by
  norm_num [rho, dd, Matrix.trace, Fintype.sum_prod_type]

private lemma rho_not_pd : ¬ rho.PosDef := by
  rw [rho, Matrix.posDef_diagonal_iff]
  intro h
  have h01 := h (0, 1)
  simp [dd] at h01

private lemma marg_eq :
    (fun a a' : Fin 2 => ∑ b : Fin 2, rho (a, b) (a', b))
      = Matrix.diagonal (fun _ : Fin 2 => (1 / 2 : ℂ)) := by
  funext a a'
  fin_cases a <;> fin_cases a' <;> simp [rho, dd]

private lemma marg_pd :
    (Matrix.diagonal (fun _ : Fin 2 => (1 / 2 : ℂ))).PosDef := by
  rw [Matrix.posDef_diagonal_iff]
  intro _
  exact half_pos

private lemma marg_ne :
    Matrix.diagonal (fun _ : Fin 2 => (1 / 2 : ℂ)) ≠ 0 := by
  intro h0
  have h00 := congrFun (congrFun h0 0) 0
  simp at h00

private lemma exp_zero (i : Fin 3) :
    (rho * (of fun (a b : Fin 2 × Fin 2) =>
      if a.1 = b.1 then pauli i a.2 b.2 else 0)).trace = 0 := by
  fin_cases i <;>
    simp [rho, dd, pauli, Matrix.trace, Matrix.diagonal_mul, Fintype.sum_prod_type]

end OMA.S_mo_496887

open OMA.S_mo_496887 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496887.main) := by
  intro h
  have hmarg : @marginal 1 rho = Matrix.diagonal (fun _ : Fin 2 => (1 / 2 : ℂ)) := marg_eq
  have hexp : ∀ i : Fin 3, @expectation 1 rho i = 0 := fun i => exp_zero i
  refine rho_not_pd (h 1 rho rho_psd rho_tr ?_ ?_)
  · rw [hmarg]
    exact marg_pd
  · have hsum : (∑ i : Fin 3, ‖@expectation 1 rho i‖ ^ 2) = 0 := by
      simp [hexp]
    rw [hsum, Real.sqrt_zero, hmarg]
    exact norm_pos_iff.mpr marg_ne
