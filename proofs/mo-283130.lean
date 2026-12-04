import OMAStatements.S_mo_283130

theorem OMA.solution : type_of% @OMA.S_mo_283130.main := by
  constructor
  · intro K V W _ _ _ _ _ f n
    exact ⟨TensorProduct.map_tmul f f, exteriorPower.map_apply_ιMulti f⟩
  · intro K V W _ _ _ _ _ m n b c
    constructor
    · intro A
      let e := LinearMap.toMatrix b c
      refine ⟨e.symm A, e.apply_symm_apply A, ?_⟩
      intro f hf
      exact e.injective (hf.trans (e.apply_symm_apply A).symm)
    · intro f
      exact LinearMap.toMatrix_transpose f
