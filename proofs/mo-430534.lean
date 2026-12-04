import OMAStatements.S_mo_430534

open Matrix OMA.S_mo_430534

theorem OMA.solution : type_of% @OMA.S_mo_430534.main := by
  let I : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hdet : I.det ≠ 0 := by simp [I]
  have htri : ∀ i j : Fin 2, j < i → I i j = 0 ∧ I i j = 0 := by
    intro i j hij
    simp [I, ne_of_gt hij]
  have hpos : IsQZ I I I I I I := by
    refine ⟨?_, ?_, htri, ?_, ?_⟩ <;> simp [I]
  have hneg : IsQZ I I (-I) I I (-I) := by
    refine ⟨?_, ?_, htri, ?_, ?_⟩ <;> simp [I]
  have hvalues : objective (-I) I I (-I) ≠ objective I I I I := by
    norm_num [objective, I, Fin.sum_univ_two, Matrix.one_apply]
  refine ⟨I, I, hdet, hdet, ?_⟩
  intro f
  by_cases h : objective I I I I = f I I
  · exact ⟨-I, I, I, -I, hneg, h ▸ hvalues⟩
  · exact ⟨I, I, I, I, hpos, h⟩
