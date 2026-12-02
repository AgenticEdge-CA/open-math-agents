import OMAStatements.S_mo_182129

open OMA.S_mo_182129
open scoped Topology ContDiff

private noncomputable def arcCoeff (x y : ℝ) : ℝ :=
  x * y ^ 2 / (x ^ 2 + y ^ 2)

private theorem arcCoeff_scale (r x y : ℝ) :
    arcCoeff (r * x) (r * y) = r * arcCoeff x y := by
  by_cases hr : r = 0
  · simp [hr, arcCoeff]
  have hpoly : (r * x) ^ 2 + (r * y) ^ 2 = r ^ 2 * (x ^ 2 + y ^ 2) := by ring
  unfold arcCoeff
  rw [hpoly, show r * x * (r * y) ^ 2 = r ^ 2 * (r * (x * y ^ 2)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ hr), mul_div_assoc]

private theorem commonFactor {u : ℝ → ℝ} {t : ℝ} {n : ℕ}
    (hu : AnalyticAt ℝ u t) (hn : (n : ℕ∞) ≤ analyticOrderAt u t) :
    ∃ a, AnalyticAt ℝ a t ∧
      (analyticOrderAt u t = n → a t ≠ 0) ∧
      ∀ᶠ z in 𝓝 t, u z = (z - t) ^ n * a z := by
  by_cases he : analyticOrderAt u t = n
  · obtain ⟨a, ha, ha0, hea⟩ := (hu.analyticOrderAt_eq_natCast).mp he
    exact ⟨a, ha, fun _ => ha0, by simpa [smul_eq_mul] using hea⟩
  · obtain ⟨a, ha, hea⟩ := (natCast_le_analyticOrderAt hu).mp hn
    exact ⟨a, ha, fun h => (he h).elim, by simpa [smul_eq_mul] using hea⟩

private theorem analyticAt_arcCoeff {u v : ℝ → ℝ} {t : ℝ}
    (hu : AnalyticAt ℝ u t) (hv : AnalyticAt ℝ v t) :
    AnalyticAt ℝ (fun z => arcCoeff (u z) (v z)) t := by
  let m := min (analyticOrderAt u t) (analyticOrderAt v t)
  by_cases hm : m = ⊤
  · have hu0 : analyticOrderAt u t = ⊤ :=
      top_unique (hm ▸ min_le_left (analyticOrderAt u t) (analyticOrderAt v t))
    refine (analyticAt_const (v := (0 : ℝ))).congr ?_
    filter_upwards [analyticOrderAt_eq_top.mp hu0] with z hz
    simp [arcCoeff, hz]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hm
  have hnu : (n : ℕ∞) ≤ analyticOrderAt u t := hn.le.trans (min_le_left _ _)
  have hnv : (n : ℕ∞) ≤ analyticOrderAt v t := hn.le.trans (min_le_right _ _)
  obtain ⟨a, ha, ha0, hea⟩ := commonFactor hu hnu
  obtain ⟨b, hb, hb0, heb⟩ := commonFactor hv hnv
  have hpos : 0 < a t ^ 2 + b t ^ 2 := by
    rcases le_total (analyticOrderAt u t) (analyticOrderAt v t) with huv | hvu
    · have hau : a t ≠ 0 := ha0 ((min_eq_left huv).symm.trans hn.symm)
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hau) (sq_nonneg _)
    · have hbv : b t ≠ 0 := hb0 ((min_eq_right hvu).symm.trans hn.symm)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hbv)
  have hg : AnalyticAt ℝ (fun z => (z - t) ^ n * arcCoeff (a z) (b z)) t := by
    have hq : AnalyticAt ℝ (fun z => arcCoeff (a z) (b z)) t :=
      (ha.mul (hb.pow 2)).div ((ha.pow 2).add (hb.pow 2)) hpos.ne'
    exact ((analyticAt_id.sub analyticAt_const).pow n).mul hq
  apply hg.congr
  filter_upwards [hea, heb] with z hza hzb
  rw [hza, hzb, arcCoeff_scale]

private noncomputable def scalarCoeff (q : Coord 2) : ℝ :=
  arcCoeff (q 0) (q 1)

private theorem scalarCoeff_not_differentiable :
    ¬ DifferentiableAt ℝ scalarCoeff (0 : Coord 2) := by
  intro h
  let D := fderiv ℝ scalarCoeff (0 : Coord 2)
  have hD (v : Coord 2) : D v = scalarCoeff v := by
    have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h0 : HasFDerivAt scalarCoeff D ((0 : ℝ) • v) := by
      simpa only [zero_smul] using h.hasFDerivAt
    have hd := h0.comp_hasDerivAt 0 hv
    have heq : (scalarCoeff ∘ fun t : ℝ => t • v) = fun t => t * scalarCoeff v := by
      funext t
      exact arcCoeff_scale t (v 0) (v 1)
    have hd' : HasDerivAt (fun t => t * scalarCoeff v) (D v) 0 := by
      simpa only [heq, id_eq, zero_smul, one_smul, D] using hd
    exact hd'.unique (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (scalarCoeff v))
  let e : Coord 2 := Pi.single 0 1
  let f : Coord 2 := Pi.single 1 1
  have he : D e = 0 := (hD e).trans (by norm_num [scalarCoeff, arcCoeff, e, Pi.single_apply])
  have hf : D f = 0 := (hD f).trans (by norm_num [scalarCoeff, arcCoeff, f, Pi.single_apply])
  have hef : scalarCoeff (e + f) = 1 / 2 := by
    norm_num [scalarCoeff, arcCoeff, e, f, Pi.single_apply]
  have hbad := (hD (e + f)).trans hef
  rw [map_add, he, hf] at hbad
  norm_num at hbad

private noncomputable def coordinateForm (n : ℕ) (i : Fin n) : Form n 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Coord n) ℝ (0 : Fin 1)
    (ContinuousLinearMap.proj i)

private noncomputable def counterForm (q : Coord 2) : Form 2 1 :=
  scalarCoeff q • coordinateForm 2 0

private theorem scalarCoeff_analyticOn_plot {U : Set (Coord 1)}
    (hU : IsOpen U) (f : Coord 1 → Coord 2) (hf : ContDiffOn ℝ ⊤ f U) :
    ContDiffOn ℝ ⊤ (scalarCoeff ∘ f) U := by
  let P : Coord 1 →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 1)
  let e : Coord 1 := fun _ => 1
  let J : ℝ →L[ℝ] Coord 1 := ContinuousLinearMap.toSpanSingleton ℝ e
  have hJP (p : Coord 1) : J (P p) = p := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change p 0 * 1 = p 0
    simp
  rw [hU.contDiffOn_iff]
  intro p hp
  have hfa : AnalyticAt ℝ f p := (hf.contDiffAt (hU.mem_nhds hp)).analyticAt
  have hfj : AnalyticAt ℝ (fun t => f (J t)) (P p) :=
    (show AnalyticAt ℝ f (J (P p)) by rwa [hJP]).comp (J.analyticAt _)
  let X : Coord 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let Y : Coord 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 2)
  have hX : AnalyticAt ℝ (fun t => f (J t) 0) (P p) := (X.analyticAt _).comp hfj
  have hY : AnalyticAt ℝ (fun t => f (J t) 1) (P p) := (Y.analyticAt _).comp hfj
  have ha := (analyticAt_arcCoeff hX hY).comp (P.analyticAt p)
  simpa only [scalarCoeff, Function.comp_def, hJP] using ha.contDiffAt (n := (⊤ : ℕ∞ω))

private theorem counterForm_pullback {U : Set (Coord 1)}
    (hU : IsOpen U) (f : Coord 1 → Coord 2) (hf : ContDiffOn ℝ ⊤ f U) :
    ContDiffOn ℝ ⊤
      (fun p => (counterForm (f p)).compContinuousLinearMap (fderivWithin ℝ f U p)) U := by
  let e : Coord 1 := fun _ => 1
  let X : Coord 2 →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  let A := X.comp (ContinuousLinearMap.apply ℝ (Coord 2) e)
  have hd : ContDiffOn ℝ ⊤ (fderivWithin ℝ f U) U :=
    hf.fderivWithin hU.uniqueDiffOn (by simp)
  have hA : ContDiffOn ℝ ⊤ (fun p => A (fderivWithin ℝ f U p)) U :=
    A.contDiff.comp_contDiffOn hd
  have hs := ((scalarCoeff_analyticOn_plot hU f hf).mul hA).smul
    (contDiff_const (c := coordinateForm 1 0)).contDiffOn
  apply hs.congr
  intro p hp
  ext v
  have hv : v 0 = (v 0 0) • e := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change v 0 0 = v 0 0 * 1
    simp
  change scalarCoeff (f p) * (fderivWithin ℝ f U p (v 0)) 0 =
    (scalarCoeff (f p) * (fderivWithin ℝ f U p e) 0) * v 0 0
  calc
    _ = scalarCoeff (f p) * (v 0 0 * (fderivWithin ℝ f U p e) 0) := by
      conv_lhs => rw [hv, map_smul]
      rfl
    _ = _ := by ring

private noncomputable def diagEval : Form 2 1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun a => a (fun _ => fun _ => 1)
      map_add' := by intro a b; rfl
      map_smul' := by intro r a; rfl }
    (∏ i : Fin 1, ‖(fun _ : Fin 2 => (1 : ℝ))‖) (fun a => by
      change ‖a (fun _ => fun _ => 1)‖ ≤ (∏ i : Fin 1, ‖(fun _ : Fin 2 => (1 : ℝ))‖) * ‖a‖
      rw [mul_comm]
      exact a.le_opNorm (fun _ => fun _ => 1))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182129.main) := by
  intro h
  have hbad : ContDiffOn ℝ ⊤ counterForm Set.univ := by
    apply h 2 1 le_rfl Set.univ isOpen_univ counterForm
    intro m hm U hU f hf _
    interval_cases m
    · have hzero (p : Coord 0) : fderivWithin ℝ f U p = 0 := by
        ext1 z
        have hz : z = 0 := Subsingleton.elim _ _
        rw [hz]
        exact map_zero _
      apply (contDiff_const (c := (0 : Form 0 1))).contDiffOn.congr
      intro p hp
      rw [hzero]
      ext v
      simp
    · exact counterForm_pullback hU f hf
  have hd := (diagEval.contDiff.comp (contDiffOn_univ.mp hbad)).differentiable
    (by simp) (0 : Coord 2)
  apply scalarCoeff_not_differentiable
  have heq : (⇑diagEval ∘ counterForm) = scalarCoeff := by
    funext q
    change scalarCoeff q * 1 = scalarCoeff q
    simp
  rwa [heq] at hd

