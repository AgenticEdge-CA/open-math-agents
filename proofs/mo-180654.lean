import OMAStatements.S_mo_180654

open TopologicalSpace OMA.S_mo_180654

theorem OMA.solution : type_of% @OMA.S_mo_180654.main := by
  classical
  intro X t τ
  have emb : Topology.IsEmbedding (membership (X := X)) := by
    refine ⟨⟨rfl⟩, ?_⟩
    intro s u h
    apply Closeds.ext
    ext x
    have hx := congrFun h x
    simpa [membership] using hx
  have coord (x : X) : Continuous (fun s : Closeds X => membership s x) :=
    (continuous_apply x).comp emb.continuous
  have combine (op : Bool × Bool → Bool) (x : X) :
      Continuous (fun p : Closeds X × Closeds X =>
        op (membership p.1 x, membership p.2 x)) :=
    (continuous_of_discreteTopology (f := op)).comp
      (((coord x).comp continuous_fst).prodMk ((coord x).comp continuous_snd))
  refine ⟨emb.t2Space, ?_, ?_, ?_⟩
  · apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    simpa [Function.comp_def, membership, Closeds.coe_inf] using
      combine (fun b => b.1 && b.2) x
  · apply continuous_induced_rng.mpr
    apply continuous_pi
    intro x
    simpa [Function.comp_def, membership, Closeds.coe_sup] using
      combine (fun b => b.1 || b.2) x
  · intro hT
    constructor
    · intro h
      apply discreteTopology_iff_isOpen_singleton.mpr
      intro x
      exact isClosed_compl_iff.mp (h ⟨{x}, isClosed_singleton⟩)
    · intro hd s
      exact isClosed_discrete _
