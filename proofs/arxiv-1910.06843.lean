import OMAStatements.S_arxiv_1910_06843

open OMA.S_arxiv_1910_06843

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_06843.main := by
  intro a d μ α _ _
  ext ⟨i, j⟩
  simp only [Set.mem_preimage, withRectangle, Set.mem_ofPred_eq,
    YoungDiagram.mem_transpose, Prod.swap]
  constructor
  · rintro (⟨hj, hi⟩ | hμ | hα)
    · exact Or.inl ⟨hi, hj⟩
    · exact Or.inr (Or.inr hμ)
    · exact Or.inr (Or.inl hα)
  · rintro (⟨hi, hj⟩ | hα | hμ)
    · exact Or.inl ⟨hj, hi⟩
    · exact Or.inr (Or.inr hα)
    · exact Or.inr (Or.inl hμ)
