import OMAStatements.S_mo_391426

theorem OMA.solution : type_of% @OMA.S_mo_391426.main := by
  intro n k E
  constructor
  · intro S
    rw [OMA.S_mo_391426.enumerate, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hleft, hright⟩
      refine ⟨hsub, hcard, Finset.card_image_iff.mp ?_, Finset.card_image_iff.mp ?_⟩
      · exact hleft.trans hcard.symm
      · exact hright.trans hcard.symm
    · rintro ⟨hsub, hcard, hleft, hright⟩
      exact ⟨⟨hsub, hcard⟩, (Finset.card_image_iff.mpr hleft).trans hcard,
        (Finset.card_image_iff.mpr hright).trans hcard⟩
  · refine ⟨Finset.card_powersetCard k E, ?_⟩
    have hedge : E.card ≤ n * n := by
      simpa only [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ E
    calc
      (E.powersetCard k).card = E.card.choose k := Finset.card_powersetCard k E
      _ ≤ E.card ^ k := Nat.choose_le_pow _ _
      _ ≤ (n * n) ^ k := pow_le_pow_left' hedge k
      _ = n ^ (2 * k) := by rw [pow_mul, pow_two]
