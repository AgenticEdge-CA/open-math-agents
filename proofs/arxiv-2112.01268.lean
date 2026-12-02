import OMAStatements.S_arxiv_2112_01268

-- Problem: On Parabolic Subgroups of Symplectic Reflection Groups
-- Upstream: formal-conjectures statements/arxiv-2112.01268.lean:0 (declaration OMA.S_arxiv_2112_01268.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01268.main := by
  intro H V _ _ _ _ _ ρ ω h_alt h_nd h_inv U W
  have hc : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let P : V →ₗ[ℂ] V :=
    ((Fintype.card H : ℂ)⁻¹) • ∑ g : H, ρ g
  have hP_apply : ∀ x : V, P x = ((Fintype.card H : ℂ)⁻¹) • ∑ g : H, ρ g x := by
    intro x
    simp [P]
  have hmul : ∀ g k : H, ∀ x : V, ρ g (ρ k x) = ρ (g * k) x := by
    intro g k x
    rw [map_mul]
    rfl
  have hP_mem_U : ∀ x : V, P x ∈ U := by
    intro x g
    rw [hP_apply, map_smul, map_sum]
    congr 1
    calc
      ∑ k : H, ρ g (ρ k x) = ∑ k : H, ρ (g * k) x :=
        Finset.sum_congr rfl fun k _ => hmul g k x
      _ = ∑ k : H, ρ k x := Equiv.sum_comp (Equiv.mulLeft g) fun k => ρ k x
  have hP_U : ∀ u ∈ U, P u = u := by
    intro u hu
    rw [hP_apply]
    have hsum : ∑ g : H, ρ g u = (Fintype.card H : ℂ) • u := by
      calc
        ∑ g : H, ρ g u = ∑ _g : H, u := Finset.sum_congr rfl fun g _ => hu g
        _ = Fintype.card H • u := by simp
        _ = (Fintype.card H : ℂ) • u := by rw [Nat.cast_smul_eq_nsmul]
    rw [hsum, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h_skew : ∀ x y : V, ω x y = - ω y x := by
    intro x y
    have h := h_alt (x + y)
    simp only [map_add, LinearMap.add_apply, h_alt x, h_alt y, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hω_P : ∀ x y : V, ω (P x) y = ω x (P y) := by
    intro x y
    simp only [hP_apply, map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
    congr 1
    calc
      ∑ g : H, ω (ρ g x) y = ∑ g : H, ω (ρ g x) (ρ g (ρ g⁻¹ y)) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        have h1 : ρ g (ρ g⁻¹ y) = y := by
          rw [hmul, mul_inv_cancel, map_one]
          rfl
        rw [h1]
      _ = ∑ g : H, ω x (ρ g⁻¹ y) :=
        Finset.sum_congr rfl fun g _ => h_inv g x (ρ g⁻¹ y)
      _ = ∑ g : H, ω x (ρ g y) :=
        Equiv.sum_comp (Equiv.inv H) fun g => ω x (ρ g y)
  have hW_iff : ∀ x : V, x ∈ W ↔ ∀ u ∈ U, ω u x = 0 := by
    intro x
    exact LinearMap.BilinForm.mem_orthogonal_iff
  have hW_symm : ∀ x ∈ W, ∀ u ∈ U, ω x u = 0 := by
    intro x hx u hu
    rw [h_skew, (hW_iff x).mp hx u hu, neg_zero]
  have hW_ker : ∀ x : V, x ∈ W ↔ P x = 0 := by
    intro x
    constructor
    · intro hx
      apply h_nd.1
      intro y
      rw [hω_P]
      exact hW_symm x hx (P y) (hP_mem_U y)
    · intro hPx
      rw [hW_iff]
      intro u hu
      rw [← hP_U u hu, hω_P, hPx, map_zero]
  have hsub_W : ∀ y : V, y - P y ∈ W := by
    intro y
    rw [hW_ker, map_sub, hP_U (P y) (hP_mem_U y), sub_self]
  have hCompl : IsCompl U W := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hxU hxW
      rw [← hP_U x hxU, (hW_ker x).mp hxW]
    · rw [codisjoint_iff, eq_top_iff]
      intro y _
      rw [Submodule.mem_sup]
      exact ⟨P y, hP_mem_U y, y - P y, hsub_W y, add_sub_cancel _ _⟩
  have hnd_of_sepLeft : ∀ {S : Submodule ℂ V},
      (∀ x : S, (∀ y : S, ω (x : V) (y : V) = 0) → x = 0) →
      (ω.restrict S).Nondegenerate := by
    intro S hS
    refine ⟨?_, ?_⟩
    · intro x hx
      exact hS x fun y => hx y
    · intro x hx
      exact hS x fun y => by
        have hy : ω (y : V) (x : V) = 0 := hx y
        rw [h_skew, hy, neg_zero]
  have hndU : (ω.restrict U).Nondegenerate := by
    apply hnd_of_sepLeft
    intro u hu
    apply Subtype.ext
    apply h_nd.1
    intro y
    have h1 : ω (u : V) (P y) = 0 := hu ⟨P y, hP_mem_U y⟩
    rw [← hP_U (u : V) u.2, hω_P]
    exact h1
  have hndW : (ω.restrict W).Nondegenerate := by
    apply hnd_of_sepLeft
    intro w hw
    apply Subtype.ext
    apply h_nd.1
    intro y
    have hdecomp : y = P y + (y - P y) := (add_sub_cancel _ _).symm
    rw [hdecomp, map_add]
    have h1 : ω (w : V) (P y) = 0 := hW_symm (w : V) w.2 (P y) (hP_mem_U y)
    have h2 : ω (w : V) (y - P y) = 0 := hw ⟨y - P y, hsub_W y⟩
    rw [h1, h2, add_zero]
  have hW_inv : ∀ (g : H) (x : V), x ∈ W → ρ g x ∈ W := by
    intro g x hx
    rw [hW_iff]
    intro u hu
    calc
      ω u (ρ g x) = ω (ρ g u) (ρ g x) := by rw [hu g]
      _ = ω u x := h_inv g u x
      _ = 0 := (hW_iff x).mp hx u hu
  have hW_uniq : ∀ W' : Submodule ℂ V, IsCompl U W' →
      (∀ (g : H) (x : V), x ∈ W' → ρ g x ∈ W') → W' = W := by
    intro W' hC hW'_inv
    have hsub : W' ≤ W := by
      intro x hx
      rw [hW_ker]
      have hPx_W' : P x ∈ W' := by
        rw [hP_apply]
        exact W'.smul_mem _ (Submodule.sum_mem W' fun g _ => hW'_inv g x hx)
      exact Submodule.disjoint_def.mp hC.disjoint (P x) (hP_mem_U x) hPx_W'
    apply le_antisymm hsub
    intro w hw
    have hmem : w ∈ U ⊔ W' := by
      rw [codisjoint_iff.mp hC.codisjoint]
      trivial
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w', hw', rfl⟩
    have huW : u ∈ W := by
      have : u = (u + w') - w' := (add_sub_cancel_right u w').symm
      rw [this]
      exact W.sub_mem hw (hsub hw')
    have hu0 : u = 0 := Submodule.disjoint_def.mp hCompl.disjoint u hu huW
    simpa [hu0] using hw'
  exact ⟨hndU, hndW, hCompl, hW_inv, hW_uniq⟩
