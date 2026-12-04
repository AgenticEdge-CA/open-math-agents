import OMAStatements.S_mo_272730

open OMA.S_mo_272730

private theorem cusp_coordinate (x : Fin 4 → ℝ) (i : Fin 4) :
    cusp x i = if i = 0 then |x 0| else 0 := by
  fin_cases i <;> simp [cusp]

theorem OMA.solution : type_of% @OMA.S_mo_272730.main := by
  refine ⟨continuous_pi ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0
    · simpa only [cusp_coordinate, if_pos hi] using
        (continuous_apply (0 : Fin 4) : Continuous (fun y : Fin 4 → ℝ => y 0)).abs
    · simpa only [cusp_coordinate, if_neg hi] using
        (continuous_const : Continuous (fun _ : Fin 4 → ℝ => (0 : ℝ)))
  · intro h
    have hcoord := differentiableAt_pi.mp h (0 : Fin 4)
    have hline : DifferentiableAt ℝ (fun t : ℝ => fun _ : Fin 4 => t) 0 :=
      differentiableAt_pi.mpr fun _ => differentiableAt_id
    have hcomp : DifferentiableAt ℝ (fun t : ℝ => cusp (fun _ => t) 0) 0 :=
      DifferentiableAt.comp (f := fun t : ℝ => fun _ : Fin 4 => t) (0 : ℝ) hcoord hline
    exact not_differentiableAt_abs_zero (by simpa [cusp_coordinate] using hcomp)
  · intro x hx
    have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) (x 0) := by
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · exact differentiableAt_abs_neg hneg
      · exact differentiableAt_abs_pos hpos
    have hcoords : ∀ i, DifferentiableAt ℝ (fun y => cusp y i) x := by
      intro i
      by_cases hi : i = 0
      · simp only [cusp_coordinate, if_pos hi]
        exact DifferentiableAt.comp (f := fun y : Fin 4 → ℝ => y 0) x
            habs (differentiableAt_apply (𝕜 := ℝ) 0 x)
      · simpa only [cusp_coordinate, if_neg hi] using
          (differentiableAt_const (c := (0 : ℝ)) : DifferentiableAt ℝ (fun _ => (0 : ℝ)) x)
    refine ⟨differentiableAt_pi.mpr hcoords, Matrix.det_eq_zero_of_row_eq_zero 1 ?_⟩
    intro j
    have hrow : (fun y => cusp y 1) = (fun _ => (0 : ℝ)) := by
      funext y
      rw [cusp_coordinate, if_neg (by decide)]
    rw [LinearMap.toMatrix_apply, fderiv_pi hcoords]
    simp [hrow]
