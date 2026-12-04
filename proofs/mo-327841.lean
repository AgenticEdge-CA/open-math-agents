import OMAStatements.S_mo_327841

open scoped BigOperators MonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_327841.main := by
  intro G V _ _ _ _ _ ρ _ H r hr
  classical
  let := Fintype.ofFinite H
  let := Fintype.ofFinite (G ⧸ H)
  let : Invertible (Fintype.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let σ : Representation ℂ H V := ρ.comp H.subtype
  let P : Module.End ℂ V := σ.averageMap
  have hP : P = (Nat.card H : ℂ)⁻¹ • ∑ h : H, ρ h := by
    simp [P, σ, GroupAlgebra.average, MonoidAlgebra.of_apply, invOf_eq_inv,
      Nat.card_eq_fintype_card, map_sum]
  have hleft (h : H) : ρ h * P = P := by
    change σ h * σ.averageMap = σ.averageMap
    rw [Representation.averageMap, ← σ.asAlgebraHom_single_one h, ← map_mul,
      GroupAlgebra.mul_average_left]
  have hright (h : H) : P * ρ h = P := by
    change σ.averageMap * σ h = σ.averageMap
    rw [Representation.averageMap, ← σ.asAlgebraHom_single_one h, ← map_mul,
      GroupAlgebra.mul_average_right]
  let C (g : G) : Module.End ℂ V := ρ g * P * ρ g⁻¹
  have hcoset {a b : G} (hab : (a : G ⧸ H) = b) : C a = C b := by
    let h : H := ⟨a⁻¹ * b, QuotientGroup.eq.mp hab⟩
    have hb : a * (h : G) = b := by simp [h]
    symm
    rw [← hb]
    simp only [C, mul_inv_rev, map_mul]
    calc
      ρ a * ρ (h : G) * P * (ρ (↑h⁻¹ : G) * ρ a⁻¹) =
          ρ a * (ρ h * P) * ρ (↑h⁻¹ : G) * ρ a⁻¹ := by noncomm_ring
      _ = ρ a * P * ρ a⁻¹ := by rw [hleft, mul_assoc (ρ a) P, hright]
  let T : Module.End ℂ V := ∑ q : G ⧸ H, C (r q)
  have hT : ρ.asAlgebraHom (OMA.S_mo_327841.cosetAverage H r) = T := by
    simp only [OMA.S_mo_327841.cosetAverage, map_smul, map_sum,
      Representation.asAlgebraHom_single_one, T, C, hP, map_mul,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
      Finset.smul_sum]
  have hconj (g : G) : ρ g * T * ρ g⁻¹ = T := by
    simp only [T, Finset.mul_sum, Finset.sum_mul]
    calc
      (∑ q : G ⧸ H, ρ g * C (r q) * ρ g⁻¹) =
          ∑ q : G ⧸ H, C (r (g • q)) := by
        apply Finset.sum_congr rfl
        intro q _
        have he : ((g * r q : G) : G ⧸ H) = r (g • q) := by
          rw [hr, ← smul_eq_mul, ← MulAction.Quotient.smul_coe, hr]
        rw [← hcoset he]
        simp only [C, mul_inv_rev, map_mul]
        noncomm_ring
      _ = ∑ q : G ⧸ H, C (r q) :=
        (IsUnit.smul_bijective (β := G ⧸ H) (Group.isUnit g)).sum_comp (fun q => C (r q))
  have hcomm (g : G) : T * ρ g = ρ g * T := by
    calc
      T * ρ g = (ρ g * T * ρ g⁻¹) * ρ g := by rw [hconj]
      _ = ρ g * T := by rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  let f : Representation.IntertwiningMap ρ ρ := ⟨T, hcomm⟩
  obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 f
  have hscalar : T = c • (1 : Module.End ℂ V) := by
    rw [Algebra.algebraMap_eq_smul_one] at hc
    exact (congrArg Representation.IntertwiningMap.toLinearMap hc).symm
  have htrace (g : G) : LinearMap.trace ℂ V (C g) = LinearMap.trace ℂ V P := by
    dsimp [C]
    rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hptrace : LinearMap.trace ℂ V P =
      (Module.finrank ℂ σ.invariants : ℂ) := σ.isProj_averageMap.trace
  have httrace : LinearMap.trace ℂ V T =
      (H.index : ℂ) * (Module.finrank ℂ σ.invariants : ℂ) := by
    simp [T, map_sum, htrace, hptrace, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[G] ρ.asModule
  have : Nontrivial V := ρ.asModuleEquiv.injective.nontrivial
  have hdim : (Module.finrank ℂ V : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
  rw [hT, hscalar]
  congr 1
  apply (eq_div_iff hdim).2
  simpa [hscalar, LinearMap.trace_one] using httrace
