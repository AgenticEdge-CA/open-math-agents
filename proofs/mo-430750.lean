import OMAStatements.S_mo_430750

open OMA.S_mo_430750

theorem OMA.solution : type_of% @OMA.S_mo_430750.main := by
  constructor
  · intro W X Y _ _ f g h hh hclose
    obtain ⟨_, A, B, hA, _, lower⟩ := hh
    obtain ⟨C, hC⟩ := hclose
    refine ⟨A * C + B, ?_⟩
    intro w
    have hA0 : 0 ≤ A := by linarith
    have hdist : dist (h (f w)) (h (g w)) ≤ C := hC w
    exact (lower (f w) (g w)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hdist hA0) le_rfl)
  · have constant_coarse : CoarseLipschitz (fun _ : ℝ => (0 : ℝ)) := by
      refine ⟨1, 0, le_rfl, le_rfl, ?_⟩
      intro x y
      simp
    refine ⟨id, fun _ => 0, fun _ => 0, ?_, constant_coarse, constant_coarse, ?_, ?_⟩
    · exact ⟨1, 0, le_rfl, le_rfl, fun x y => by simp⟩
    · exact ⟨0, fun x => by simp⟩
    · rintro ⟨C, hC⟩
      have hbound : |C + 1| ≤ C := by
        simpa [Real.dist_eq] using hC (C + 1)
      linarith [le_abs_self (C + 1)]
