import OMAStatements.S_mo_348002

open MvPowerSeries MvPowerSeries.WithPiTopology

private theorem projection_subst {σ τ R : Type*} [Finite τ] [CommRing R]
    (e : σ ↪ τ) :
    ∃ _hp : HasSubst (fun j : τ => killCompl (R := R) e (X j)),
      ∀ q : MvPowerSeries τ R,
        killCompl e q = subst (fun j => killCompl (R := R) e (X j)) q := by
  classical
  let : UniformSpace R := ⊥
  have hp : HasSubst (fun j : τ => killCompl (R := R) e (X j)) := by
    apply hasSubst_of_constantCoeff_zero
    intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp
    · simp [killCompl_X_eq_zero hj]
  refine ⟨hp, fun q => ?_⟩
  have hc : Continuous (killCompl (R := R) e) := by
    apply continuous_pi_iff.mpr
    intro d
    exact continuous_coeff R (Finsupp.embDomain e d)
  have hu := aeval_unique hc
  rw [← coe_substAlgHom hp, substAlgHom_eq_aeval hp]
  exact (DFunLike.congr_fun hu q).symm

theorem OMA.solution : type_of% @OMA.S_mo_348002.main := by
  classical
  intro σ τ R _ _ e f g h n hf he
  let : Finite σ := Finite.of_injective e e.injective
  let r := fun i => killCompl e (f (e i))
  have hr : HasSubst r := by
    apply hasSubst_of_constantCoeff_zero
    intro i
    change coeff 0 (killCompl e (f (e i))) = 0
    simpa only [coeff_killCompl, Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply] using hf (e i)
  obtain ⟨hp, proj⟩ := projection_subst (R := R) e
  have comm (q : MvPowerSeries τ R) : killCompl e (subst f q) = subst r (killCompl e q) := by
    rw [proj (subst f q), proj q, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hf) hp,
      subst_comp_subst_apply hp hr]
    congr 1
    funext j
    rw [← proj]
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simp [subst_X hr, r]
    · rw [he j, map_mul, killCompl_X_eq_zero hj, zero_mul]
      exact (map_zero (substAlgHom (R := R) hr)).symm.trans
        (congrFun (coe_substAlgHom (R := R) hr) 0)
  constructor
  · intro i
    change killCompl e (f (e i)) = X i * subst r (killCompl e (g (e i)))
    calc
      _ = killCompl e (X (e i) * subst f (g (e i))) := congrArg _ (he (e i))
      _ = _ := by rw [map_mul, killCompl_X, comm]
  · exact congrArg (coeff n) (comm h)
