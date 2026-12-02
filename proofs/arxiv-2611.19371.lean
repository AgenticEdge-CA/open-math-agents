import OMAStatements.S_arxiv_2611_19371

-- Problem: Bumpless pipe dreams for involutions and shifted plane partitions
-- Upstream: formal-conjectures statements/arxiv-2611.19371.lean:0 (declaration OMA.S_arxiv_2611_19371.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

private lemma lex_le_iff {α β : Type*} [LT α] [LE β] {a₁ a₂ : α} {b₁ b₂ : β} :
    toLex (a₁, b₁) ≤ toLex (a₂, b₂) ↔ a₁ < a₂ ∨ a₁ = a₂ ∧ b₁ ≤ b₂ := by
  constructor
  · intro h
    cases h
    · exact Or.inl ‹_›
    · exact Or.inr ⟨rfl, ‹_›⟩
  · rintro (hlt | ⟨rfl, hle⟩)
    · apply Prod.Lex.left
      exact hlt
    · apply Prod.Lex.right
      exact hle

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19371.main := by
  intro n w q p
  constructor
  · rintro ⟨⟨hp, hq⟩, hmax⟩
    dsimp only [ofLex_toLex] at hp hq
    refine ⟨⟨hq, by simpa using hp⟩, ?_⟩
    intro a ha
    rcases toLex.surjective a with ⟨⟨i, j⟩, rfl⟩
    rcases ha with ⟨ha1, ha2⟩
    dsimp only [ofLex_toLex] at ha1 ha2
    have hmem : toLex (i, w j) ∈ OMA.S_arxiv_2611_19371.rothe w :=
      ⟨ha2, by simpa using ha1⟩
    rcases lex_le_iff.mp (hmax hmem) with hlt | ⟨rfl, hle⟩
    · exact lex_le_iff.mpr (Or.inl hlt)
    · refine lex_le_iff.mpr (Or.inr ⟨rfl, ?_⟩)
      by_contra hgt
      have hlt : w.symm p < j := not_le.mp hgt
      have hne : w j ≠ p := by
        intro heq
        have hj : j = w.symm p := by rw [← heq]; simp
        exact ne_of_gt hlt hj
      have hwj : w j < p := lt_of_le_of_ne hle hne
      have hmem' : toLex (w.symm p, w j) ∈ OMA.S_arxiv_2611_19371.rothe w :=
        ⟨by simpa using hwj, by simpa using hlt⟩
      rcases lex_le_iff.mp (hmax hmem') with hlt' | ⟨heq', _⟩
      · exact lt_asymm hq hlt'
      · exact ne_of_gt hq heq'
  · rintro ⟨⟨hq, hp⟩, hmax⟩
    simp only [ofLex_toLex, Equiv.apply_symm_apply] at hq hp
    refine ⟨⟨hp, hq⟩, ?_⟩
    intro a ha
    rcases toLex.surjective a with ⟨⟨i, j⟩, rfl⟩
    rcases ha with ⟨ha1, ha2⟩
    dsimp only [ofLex_toLex] at ha1 ha2
    have hmem : toLex (i, w.symm j) ∈ OMA.S_arxiv_2611_19371.inversions w :=
      ⟨ha2, by simpa using ha1⟩
    rcases lex_le_iff.mp (hmax hmem) with hlt | ⟨rfl, hle⟩
    · exact lex_le_iff.mpr (Or.inl hlt)
    · refine lex_le_iff.mpr (Or.inr ⟨rfl, ?_⟩)
      by_contra hgt
      have hlt : p < j := not_le.mp hgt
      have hne : w.symm j ≠ w.symm p := fun heq => ne_of_gt hlt (w.symm.injective heq)
      have hwj : w.symm j < w.symm p := lt_of_le_of_ne hle hne
      have hmem' : toLex (w.symm j, w.symm p) ∈ OMA.S_arxiv_2611_19371.inversions w :=
        ⟨hwj, by simpa using hlt⟩
      rcases lex_le_iff.mp (hmax hmem') with hlt' | ⟨heq', _⟩
      · exact lt_asymm ha2 hlt'
      · exact ne_of_gt ha2 heq'
