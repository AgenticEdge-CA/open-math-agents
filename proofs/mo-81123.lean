import OMAStatements.S_mo_81123

theorem OMA.solution : type_of% @OMA.S_mo_81123.main := by
  intro G _ _
  classical
  let A := MonoidAlgebra ℂ G
  let : NeZero (Nat.card G : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
  refine ⟨n, d, e, fun i => Nat.pos_of_ne_zero (hd i).out, ?_⟩
  intro a
  rw [← not_iff_not, not_exists]
  change (Algebra.lmul ℂ A a).det ≠ 0 ↔ ∀ i, (e a i).det ≠ 0
  calc
    (Algebra.lmul ℂ A a).det ≠ 0 ↔ IsUnit (Algebra.lmul ℂ A a) :=
      isUnit_iff_ne_zero.symm.trans (LinearMap.isUnit_iff_isUnit_det _).symm
    _ ↔ IsUnit a := Algebra.lmul_isUnit_iff
    _ ↔ IsUnit (e a) := (isUnit_map_iff e a).symm
    _ ↔ ∀ i, IsUnit (e a i) := Pi.isUnit_iff
    _ ↔ ∀ i, (e a i).det ≠ 0 :=
      forall_congr' fun i => (Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero
