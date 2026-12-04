import OMAStatements.S_mo_358276

open Set OMA.S_mo_358276

private lemma uncut_unit_interval : uncutInterior 1 1 = openCube 1 1 := by
  ext x
  constructor
  · exact fun hx => hx.1
  · intro hx
    refine ⟨hx, ?_⟩
    intro p hp _ hspan
    have hrange : range p = {p 0} :=
      range_eq_singleton (fun i => congrArg p (Subsingleton.elim i 0))
    rw [hrange, AffineSubspace.mem_affineSpan_singleton] at hspan
    obtain ⟨a, ha, i, hi⟩ := hp 0
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst i
    have hx0 : x 0 ∈ Ioo (0 : ℝ) ((1 : ℕ) : ℝ) :=
      (mem_pi.mp hx) 0 (mem_univ _)
    rw [hspan, (ha 0).2] at hx0
    rcases hi with h | h
    · simpa [h] using hx0.1
    · simpa [h] using hx0.2

private lemma unit_interval_regions : regionCount 1 1 = 1 := by
  unfold regionCount
  rw [uncut_unit_interval]
  have hc : Convex ℝ (openCube 1 1) :=
    convex_pi (fun _ _ => convex_Ioo (𝕜 := ℝ) (0 : ℝ) ((1 : ℕ) : ℝ))
  have hn : (openCube 1 1).Nonempty := by
    refine ⟨fun _ => (1 / 2 : ℝ), mem_pi.mpr (fun _ _ => ?_)⟩
    norm_num
  let : ConnectedSpace (openCube 1 1) :=
    isConnected_iff_connectedSpace.mp (hc.isPathConnected hn).isConnected
  exact Nat.card_unique

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358276.main) := by
  intro h
  have hd := h 1 1 (by decide) (by decide)
  rw [unit_interval_regions] at hd
  exact (by decide : ¬ (2 ^ (1 : ℕ) ∣ (1 : ℕ))) hd
