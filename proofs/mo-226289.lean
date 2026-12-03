import OMAStatements.S_mo_226289

open scoped Polynomial
open OMA.S_mo_226289

private lemma complement_eval {n : ℕ} (x : Fin (n + 1) → ℂ)
    (σ : Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    Polynomial.eval (x (σ 0)) (complementCoeffs x j) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (j.val + 1),
        ∏ i ∈ s, x (σ i.succ) := by
  classical
  let t := x (σ 0)
  let e : ℂ[X] →+* ℂ := Polynomial.evalRingHom t
  unfold complementCoeffs
  change e _ = _
  rw [← Polynomial.coeff_map, Polynomial.map_divByMonic e (Polynomial.monic_X_add_C _)]
  simp only [Polynomial.map_prod, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, e]
  have hperm : (∏ i : Fin (n + 1), (Polynomial.X + Polynomial.C (x (σ i)))) =
      ∏ i : Fin (n + 1), (Polynomial.X + Polynomial.C (x i)) :=
    Equiv.prod_comp σ (fun i => Polynomial.X + Polynomial.C (x i))
  rw [← hperm, Fin.prod_univ_succ]
  change ((Polynomial.X + Polynomial.C t) * _ /ₘ
    (Polynomial.X + Polynomial.C t)).coeff _ = _
  rw [Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_add_C t),
    Finset.prod_X_add_C_coeff]
  · rw [Finset.card_univ, Fintype.card_fin]
    have hj := j.isLt
    rw [show n - (n - (j.val + 1)) = j.val + 1 by omega]
  · simp

private lemma prod_linear_dvd_iff (s : Finset ℂ) (P : ℂ[X]) :
    (∏ z ∈ s, (Polynomial.X - Polynomial.C z)) ∣ P ↔
      ∀ z ∈ s, Polynomial.eval z P = 0 := by
  classical
  constructor
  · intro h z hz
    exact Polynomial.dvd_iff_isRoot.mp
      ((Finset.dvd_prod_of_mem (fun z => Polynomial.X - Polynomial.C z) hz).trans h)
  · induction s using Finset.induction_on generalizing P with
    | empty => simp
    | @insert a s ha ih =>
      intro h
      obtain ⟨Q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr (h a (Finset.mem_insert_self a s))
      rw [Finset.prod_insert ha]
      apply mul_dvd_mul_left
      apply ih
      intro z hz
      have hz' := h z (Finset.mem_insert_of_mem hz)
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hz'
      exact (mul_eq_zero.mp hz').resolve_left (sub_ne_zero.mpr (fun hza => ha (hza ▸ hz)))

theorem OMA.solution : type_of% @OMA.S_mo_226289.main := by
  classical
  intro n p hp
  obtain ⟨q, hq⟩ :=
    MvPolynomial.esymmAlgHom_surjective (σ := Fin n) (R := ℂ[X])
      (n := n) (by simp) ⟨p, hp⟩
  have hsub : MvPolynomial.aeval
      (fun j : Fin n => MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1)) q = p :=
    (MvPolynomial.esymmAlgHom_apply q).symm.trans (congrArg Subtype.val hq)
  refine ⟨q, fun x => ?_⟩
  have he (σ : Equiv.Perm (Fin (n + 1))) :
      Polynomial.eval (x (σ 0))
        (MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ))) p) =
      Polynomial.eval (x (σ 0)) (MvPolynomial.eval (complementCoeffs x) q) := by
    let f : MvPolynomial (Fin n) ℂ[X] →ₐ[ℂ[X]] ℂ[X] :=
      MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ)))
    let g : MvPolynomial (Fin n) ℂ[X] →ₐ[ℂ[X]] MvPolynomial (Fin n) ℂ[X] :=
      MvPolynomial.aeval (fun j : Fin n => MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1))
    have hcomp : f.comp g = MvPolynomial.aeval
        (fun j : Fin n => f (MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1))) := by
      ext j
      simp [g]
    have hp' : f p = MvPolynomial.aeval
        (fun j : Fin n => f (MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1))) q := by
      exact (congrArg f hsub).symm.trans (DFunLike.congr_fun hcomp q)
    change Polynomial.eval (x (σ 0)) (f p) = _
    rw [hp']
    simp only [MvPolynomial.aeval_def, Algebra.algebraMap_self,
      ← MvPolynomial.eval₂_id, MvPolynomial.polynomial_eval_eval₂]
    congr 1
    funext j
    rw [complement_eval x σ j]
    simp [f, MvPolynomial.esymm, map_sum, map_prod, Polynomial.eval_finsetSum,
      Polynomial.eval_prod]
  rw [prod_linear_dvd_iff]
  constructor
  · intro h z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    simpa only [Equiv.swap_apply_left] using
      (he (Equiv.swap 0 i)).symm.trans (h (Equiv.swap 0 i))
  · intro h σ
    rw [he σ]
    exact h _ (Finset.mem_image.mpr ⟨σ 0, Finset.mem_univ _, rfl⟩)
