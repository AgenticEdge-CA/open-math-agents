import OMAStatements.S_mo_404537

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_404537.main := by
  intro n F _ _ hn
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let powers := (powMonoidHom n : Fˣ →* Fˣ).range
  let det := GeneralLinearGroup.det (n := Fin n) (R := F)
  let proj := ProjGenLinGroup.mk (n := Fin n) (R := F)
  let image := (ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := F)).range
  have hpreimage : image.comap proj = powers.comap det := by
    ext A
    change (∃ x, ProjectiveSpecialLinearGroup.toPGL x = proj A) ↔
      (∃ u : Fˣ, u ^ n = det A)
    constructor
    · rintro ⟨x, hx⟩
      induction x using QuotientGroup.induction_on with
      | H B =>
        change proj (SpecialLinearGroup.toGL B) = proj A at hx
        obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hx
        refine ⟨u, ?_⟩
        simpa [det] using congrArg det hu
    · rintro ⟨u, hu⟩
      let B := A * GeneralLinearGroup.scalar (Fin n) u⁻¹
      have hB : det B = 1 := by
        simp [B, det, hu]
      let S : SpecialLinearGroup (Fin n) F :=
        ⟨B.val, congrArg Units.val hB⟩
      have hS : SpecialLinearGroup.toGL S = B := Units.ext rfl
      refine ⟨QuotientGroup.mk S, ?_⟩
      change proj (SpecialLinearGroup.toGL S) = proj A
      rw [hS]
      simp [B, proj]
  change image.index = _
  rw [← image.index_comap_of_surjective ProjGenLinGroup.mk_surjective, hpreimage,
    powers.index_comap_of_surjective GeneralLinearGroup.det_surjective]
  change (powMonoidHom n : Fˣ →* Fˣ).range.index = _
  rw [IsCyclic.index_powMonoidHom_range, Nat.card_units, Nat.card_eq_fintype_card, Nat.gcd_comm]
