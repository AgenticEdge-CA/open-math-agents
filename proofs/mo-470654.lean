import OMAStatements.S_mo_470654

open Matrix OMA.S_mo_470654

private lemma pencil_unit {I : Type} [Fintype I] [DecidableEq I]
    {D : Matrix I I ℂ} (hD : D.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (pencil z D) := by
  apply (spectrum.notMem_iff (R := ℂ) (r := z) (a := D)).mp
  rw [hD.spectrum_eq_image_range]
  rintro ⟨r, _, rfl⟩
  exact hz rfl

theorem OMA.solution : type_of% @OMA.S_mo_470654.main := by
  intro I _ _ D H E hD hH z hz A B C K P S
  have hK : IsUnit K := pencil_unit hD hz
  have hP : IsUnit P := by
    have hp : P = pencil z (fromBlocks H E E.conjTranspose D) := by
      ext i j
      cases i <;> cases j <;>
        simp [P, A, B, C, K, pencil, scalar_apply, diagonal_apply, fromBlocks]
    rw [hp]
    exact pencil_unit (hH.fromBlocks rfl hD) hz
  let := hK.invertible
  let := hP.invertible
  let := invertibleOfFromBlocks₂₂Invertible A B C K
  refine ⟨hK, ?_, ?_, ?_⟩
  · simpa only [invOf_eq_nonsing_inv] using
      (isUnit_of_invertible (A - B * ⅟K * C))
  · simpa only [invOf_eq_nonsing_inv] using det_fromBlocks₂₂ A B C K
  · simpa only [invOf_eq_nonsing_inv] using invOf_fromBlocks₂₂_eq A B C K
