import OMAStatements.S_arxiv_2307_00416

open OMA.S_arxiv_2307_00416

private theorem thickness_le_iff {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (n : ℕ) : thickness I ≤ n ↔ I.radical ^ n ≤ I := by
  classical
  constructor
  · intro h
    exact (I.radical.pow_le_pow_right h).trans (Nat.find_spec (I.exists_radical_pow_le_of_fg I.radical.fg_of_isNoetherianRing))
  · exact Nat.find_min' (I.exists_radical_pow_le_of_fg I.radical.fg_of_isNoetherianRing)

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00416.main := by
  classical
  intro R _ _ I
  have local_bound (P : {P : Ideal R // P.IsMaximal}) : localThickness I P ≤ thickness I := by
    let : P.val.IsPrime := P.property.isPrime
    apply (thickness_le_iff _ _).2
    rw [← IsLocalization.map_radical P.val.primeCompl (Localization.AtPrime P.val),
      ← Ideal.map_pow]
    exact Ideal.map_mono ((thickness_le_iff I _).1 le_rfl)
  apply le_antisymm _ (ciSup_le' local_bound)
  apply (thickness_le_iff I _).2
  apply Ideal.le_of_localization_maximal
  intro P hP
  rw [Ideal.map_pow, IsLocalization.map_radical P.primeCompl (Localization.AtPrime P)]
  apply (thickness_le_iff _ _).1
  exact le_ciSup (f := localThickness I) ⟨thickness I, by
    rintro _ ⟨Q, rfl⟩
    exact local_bound Q⟩ ⟨P, hP⟩
