import OMAStatements.S_mo_348158

open OMA.S_mo_348158

theorem OMA.solution : type_of% @OMA.S_mo_348158.main := by
  classical
  intro n V _ G _
  constructor
  · rintro ⟨f, adj_iff⟩
    let color : EdgeColoring G n := fun {_ _} h => ((adj_iff _ _).mp h).choose
    have changes {u v : V} (h : G.Adj u v) : f u (color h) ≠ f v (color h) :=
      ((adj_iff u v).mp h).choose_spec.1
    have unique_color {u v : V} (h : G.Adj u v) {i : Fin n}
        (hi : f u i ≠ f v i) : i = color h :=
      ((adj_iff u v).mp h).choose_spec.2 i hi
    have same_coordinate (i : Fin n) {u v : V} (h : (deleteColor color i).r u v) :
        f u i = f v i := by
      change Relation.EqvGen (fun x y => ∃ e : G.Adj x y, color e ≠ i) u v at h
      induction h with
      | rel _ _ h =>
          obtain ⟨e, he⟩ := h
          exact Classical.byContradiction fun hne => he (unique_color e hne).symm
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    refine ⟨color, ?_, ?_, ?_⟩
    · intro u v h
      exact unique_color h (changes h.symm).symm
    · intro u v h
      exact f.injective (funext fun i => same_coordinate i (h i))
    · intro u v
      constructor
      · intro h
        refine ⟨color h, fun connected => changes h (same_coordinate _ connected), ?_⟩
        intro i separated
        by_contra hi
        exact separated (Relation.EqvGen.rel _ _ ⟨h, Ne.symm hi⟩)
      · rintro ⟨i, separated, unique⟩
        apply (adj_iff u v).mpr
        have different : u ≠ v := by
          rintro rfl
          exact separated (Relation.EqvGen.refl _)
        have some_change : ∃ j, f u j ≠ f v j := by
          by_contra none
          apply different
          apply f.injective
          funext j
          exact Classical.byContradiction fun hj => none ⟨j, hj⟩
        obtain ⟨j, hj⟩ := some_change
        have hji : j = i := unique j fun connected => hj (same_coordinate j connected)
        subst j
        exact ⟨i, hj, fun k hk => unique k fun connected => hk (same_coordinate k connected)⟩
  · rintro ⟨color, _, separates, adj_iff⟩
    let label (i : Fin n) (v : V) : ℕ :=
      (Finite.equivFin (Quotient (deleteColor color i)) (Quotient.mk _ v)).val
    have label_eq (i : Fin n) (u v : V) :
        label i u = label i v ↔ (deleteColor color i).r u v := by
      constructor
      · intro h
        exact Quotient.exact ((Finite.equivFin _).injective (Fin.ext h))
      · intro h
        exact congrArg (fun q => (Finite.equivFin (Quotient (deleteColor color i)) q).val)
          (Quotient.sound h)
    let f : V ↪ (Fin n → ℕ) :=
      ⟨fun v i => label i v, fun {u v} h =>
        separates u v fun i => (label_eq i u v).mp (congrFun h i)⟩
    refine ⟨f, fun u v => (adj_iff u v).trans ?_⟩
    constructor
    · rintro ⟨i, hi, unique⟩
      exact ⟨i, fun h => hi ((label_eq i u v).mp h),
        fun j hj => unique j fun h => hj ((label_eq j u v).mpr h)⟩
    · rintro ⟨i, hi, unique⟩
      exact ⟨i, fun h => hi ((label_eq i u v).mpr h),
        fun j hj => unique j fun h => hj ((label_eq j u v).mp h)⟩
