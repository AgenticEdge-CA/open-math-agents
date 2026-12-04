import OMAStatements.S_mo_251971

open OMA.S_mo_251971

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251971.main) := by
  intro h
  let L : Fin 0 → Fin 0 → Fin 0 := fun i _ => Fin.elim0 i
  have hLatin : IsLatin L := ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
  have hPattern : FrobeniusPattern (tableDet L) := by
    refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · trans 1
      · exact Matrix.det_isEmpty
          (A := (fun i j => MvPolynomial.X (L i j) :
            Matrix (Fin 0) (Fin 0) (MvPolynomial (Fin 0) ℂ)))
      · simp only [Finset.univ_eq_empty, Finset.prod_empty]
  obtain ⟨_, G, _⟩ := h 0 L hLatin hPattern
  exact Fin.elim0 (@One.one (Fin 0) G.toOne)
