import OMAStatements.S_mo_455911

namespace OMA.Group47

open S_mo_455911

private theorem relator {H : Type*} [Group H] (f : G47 →* H)
    {r : FreeGroup (Fin 3)} (hr : r ∈ rels) :
    f (PresentedGroup.mk rels r) = 1 := by
  rw [PresentedGroup.one_of_mem hr, map_one]

private def generators {H : Type*} [Group H] (f : G47 →* H) (i : Fin 3) : H :=
  f (PresentedGroup.of i)

private theorem generator_relations {H : Type*} [Group H] (f : G47 →* H) :
    let A := generators f 0
    let B := generators f 1
    let C := generators f 2
    A ^ 2 = 1 ∧ B ^ 2 = 1 ∧ C ^ 2 = 1 ∧
      (A * B) ^ 4 = 1 ∧ (B * C) ^ 4 = 1 ∧ (C * A) ^ 4 = 1 ∧
      (A * C * B * C) ^ 7 = 1 ∧ (B * A * C * A) ^ 7 = 1 ∧
      (C * B * A * B) ^ 7 = 1 := by
  dsimp only [generators]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [PresentedGroup.of, ← map_mul, ← map_pow]
    apply relator
    simp [rels, a, b, c]

private theorem eq_one_of_pow_four_and_seven {H : Type*} [Group H]
    {x : H} (h4 : x ^ 4 = 1) (h7 : x ^ 7 = 1) : x = 1 := by
  have h8 : x ^ 8 = 1 := by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, h4, one_pow]
  simpa [pow_succ, h7] using h8

private theorem compare_pairs {H : Type*} [Group H] {A B C : H}
    (ha : A ^ 2 = 1) (hb : B ^ 2 = 1) (hc : C ^ 2 = 1)
    (hab : (A * B) ^ 4 = 1) (hbc : (B * C) ^ 4 = 1)
    (hacbc : (A * C * B * C) ^ 7 = 1) (hbaca : (B * A * C * A) ^ 7 = 1)
    (hcomm : Commute (A * B) (B * C)) : A = B ∧ B = C := by
  have ha' : A⁻¹ = A := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using ha)
  have hb' : B⁻¹ = B := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hb)
  have hc' : C⁻¹ = C := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hc)
  let x := A * B
  let y := B * C
  have hxy : x * y = A * C := by
    simp [x, y, mul_assoc, ← mul_assoc B B, ← pow_two, hb]
  have h₁ : (x * y ^ 2) ^ 7 = 1 := by
    simpa only [pow_two, ← mul_assoc, hxy, y] using hacbc
  have h₂ : (x⁻¹ * (x * y)⁻¹) ^ 7 = 1 := by
    simpa only [hxy, x, mul_inv_rev, ha', hb', hc', ← mul_assoc] using hbaca
  have hx4 : x ^ 4 = 1 := hab
  have hy4 : y ^ 4 = 1 := hbc
  have hcommxy : Commute x y := hcomm
  have h₃ : x * y ^ 2 = 1 := by
    apply eq_one_of_pow_four_and_seven _ h₁
    rw [(hcommxy.pow_right 2).mul_pow, hx4, pow_right_comm, hy4, one_pow, one_mul]
  have h₄ : x⁻¹ * (x * y)⁻¹ = 1 := by
    apply eq_one_of_pow_four_and_seven _ h₂
    have hh : Commute x⁻¹ (x * y)⁻¹ :=
      ((Commute.refl x).mul_right hcommxy).inv_left.inv_right
    rw [hh.mul_pow, inv_pow, hx4, inv_one, one_mul, inv_pow, hcommxy.mul_pow,
      hx4, hy4, one_mul, inv_one]
  have hx : x = y⁻¹ ^ 2 := by
    simpa [inv_pow] using eq_inv_of_mul_eq_one_left h₃
  have hy : y = 1 := by
    have hxy' : x * y = x⁻¹ := by
      simpa only [inv_inv] using (eq_inv_of_mul_eq_one_left h₄).symm
    have hxx : x * x = 1 := by
      rw [← pow_two, hx, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide, inv_pow, hy4, inv_one]
    calc
      y = (x * x) * y := by rw [hxx, one_mul]
      _ = x * (x * y) := mul_assoc _ _ _
      _ = 1 := by rw [hxy', mul_inv_cancel]
  have hx1 : x = 1 := by simp [hx, hy]
  exact ⟨by simpa [hb'] using eq_inv_of_mul_eq_one_left hx1,
    by simpa [hc'] using eq_inv_of_mul_eq_one_left hy⟩

theorem hom_generators_eq_of_pair_products_commute {H : Type*} [Group H]
    (f : G47 →* H) (h : Commute (f (PresentedGroup.of 0) * f (PresentedGroup.of 1))
      (f (PresentedGroup.of 1) * f (PresentedGroup.of 2))) :
    f (PresentedGroup.of 0) = f (PresentedGroup.of 1) ∧
      f (PresentedGroup.of 1) = f (PresentedGroup.of 2) := by
  obtain ⟨ha, hb, hc, hab, hbc, _, hacbc, hbaca, _⟩ := generator_relations f
  exact compare_pairs ha hb hc hab hbc hacbc hbaca h

theorem real_reflection_coefficients_impossible
    {ab ba bc cb ca ac v : ℝ}
    (hab : ab * ba = 2) (hbc : bc * cb = 2) (hca : ca * ac = 2)
    (hv : (ab - ac * cb) * (ba - bc * ca) = v)
    (hlo : 3 < v) (hhi : v < 4) : False := by
  let x := ab * bc * ca
  let y := ba * cb * ac
  have hmul : x * y = 8 := by
    calc
      x * y = (ab * ba) * (bc * cb) * (ca * ac) := by dsimp [x, y]; ring
      _ = 8 := by rw [hab, hbc, hca]; norm_num
  have hadd : x + y = 6 - v := by
    calc
      x + y = ab * ba + (bc * cb) * (ca * ac) -
          (ab - ac * cb) * (ba - bc * ca) := by dsimp [x, y]; ring
      _ = 6 - v := by rw [hab, hbc, hca, hv]; ring
  have hlarge : 32 ≤ (x + y) ^ 2 := by
    nlinarith [sq_nonneg (x - y)]
  have hsmall : (x + y) ^ 2 < 9 := by
    rw [hadd]
    nlinarith [mul_pos (show 0 < 3 - (6 - v) by linarith)
      (show 0 < 3 + (6 - v) by linarith)]
  linarith
open Matrix

private theorem outer_mul {K I : Type*} [CommRing K] [Fintype I]
    (u f v g : I → K) :
    vecMulVec u f * vecMulVec v g = (f ⬝ᵥ v) • vecMulVec u g := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem outer_sq {K I : Type*} [CommRing K] [Fintype I]
    (u f : I → K) (h : f ⬝ᵥ u = 2) :
    vecMulVec u f * vecMulVec u f = (2 : K) • vecMulVec u f := by
  rw [outer_mul, h]

private theorem reflection_sq {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]
    (u f : I → K) (h : f ⬝ᵥ u = 2) :
    (1 - vecMulVec u f : Matrix I I K) ^ 2 = 1 := by
  rw [pow_two, sub_mul, mul_sub, one_mul, mul_sub, mul_one, outer_sq _ _ h]
  rw [two_smul K]
  noncomm_ring

private theorem trace_pair {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]
    (u f v g : I → K) (hu : f ⬝ᵥ u = 2) (hv : g ⬝ᵥ v = 2) :
    trace ((1 - vecMulVec u f) * (1 - vecMulVec v g)) =
      (Fintype.card I : K) - 4 + (f ⬝ᵥ v) * (g ⬝ᵥ u) := by
  rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, outer_mul]
  simp only [trace_sub, trace_smul, trace_one, trace_vecMulVec, smul_eq_mul]
  rw [dotProduct_comm u f, dotProduct_comm v g, dotProduct_comm u g, hu, hv]
  ring

private theorem exists_large_pair_parameter :
    ∃ v : ℝ, 3 < v ∧ v < 4 ∧ v ^ 3 - 5 * v ^ 2 + 6 * v - 1 = 0 := by
  let p : ℝ → ℝ := fun x => x ^ 3 - 5 * x ^ 2 + 6 * x - 1
  have hp : Continuous p := by fun_prop
  have hthree : p 3 = -1 := by norm_num [p]
  have hfour : p 4 = 7 := by norm_num [p]
  have hzero : (0 : ℝ) ∈ Set.Icc (p 3) (p 4) := by
    rw [hthree, hfour]
    norm_num
  obtain ⟨v, hv, hpv⟩ :=
    intermediate_value_Icc (show (3 : ℝ) ≤ 4 by norm_num) hp.continuousOn hzero
  have h₁ : v ≠ 3 := by
    intro h
    rw [h, hthree] at hpv
    norm_num at hpv
  have h₂ : v ≠ 4 := by
    intro h
    rw [h, hfour] at hpv
    norm_num at hpv
  exact ⟨v, lt_of_le_of_ne hv.1 h₁.symm, lt_of_le_of_ne hv.2 h₂, hpv⟩
section PairAlgebra

variable {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]

private def pairCols (u v : I → K) : Matrix I (Fin 2) K :=
  Matrix.of fun i => ![u i, v i]

private def pairRows (f g : I → K) : Matrix (Fin 2) I K :=
  Matrix.of ![f, g]

private def pairGram (p q : K) : Matrix (Fin 2) (Fin 2) K :=
  !![2, p; q, 2]

private def pairUpdate (p : K) : Matrix (Fin 2) (Fin 2) K :=
  !![-1, p; 0, -1]

omit [DecidableEq I] in
private theorem pairRows_mul_pairCols (u f v g : I → K)
    (hu : f ⬝ᵥ u = 2) (hv : g ⬝ᵥ v = 2) :
    pairRows f g * pairCols u v = pairGram (f ⬝ᵥ v) (g ⬝ᵥ u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairRows, pairCols, pairGram, Matrix.mul_apply, dotProduct] <;> assumption

private theorem pair_update_formula (u f v g : I → K) :
    (1 - vecMulVec u f) * (1 - vecMulVec v g) =
      1 + pairCols u v * pairUpdate (f ⬝ᵥ v) * pairRows f g := by
  rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, outer_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    pairCols, pairRows, pairUpdate, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
  ring

private def pairDefect (p q : K) : ℕ → Matrix (Fin 2) (Fin 2) K
  | 0 => 0
  | n + 1 => pairDefect p q n + pairUpdate p +
      pairDefect p q n * pairGram p q * pairUpdate p

private theorem pair_pow_formula (u f v g : I → K)
    (hu : f ⬝ᵥ u = 2) (hv : g ⬝ᵥ v = 2) (m : ℕ) :
    ((1 - vecMulVec u f) * (1 - vecMulVec v g)) ^ m =
      1 + pairCols u v * pairDefect (f ⬝ᵥ v) (g ⬝ᵥ u) m * pairRows f g := by
  induction m with
  | zero => simp [pairDefect]
  | succ m ih =>
    rw [pow_succ, ih, pair_update_formula]
    simp only [pairDefect, Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (pairRows f g) (pairCols u v),
      pairRows_mul_pairCols _ _ _ _ hu hv]
    abel

private theorem pairDefect_four (p q : K) (h : p * q = 2) :
    pairDefect p q 4 = 0 := by
  have h00 : (-p * q * (p * q - 2) ^ 2 : K) = 0 := by rw [h]; ring
  have h01 : (p * (p * q - 2) * ((p * q) ^ 2 - 3 * (p * q) + 1) : K) = 0 := by
    rw [h]; ring
  have h10 : (q * (p * q - 2) * (p * q - 1) : K) = 0 := by rw [h]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairDefect, pairUpdate, pairGram]
  · linear_combination h00
  · linear_combination h01
  · linear_combination h10
  · linear_combination h00

set_option maxHeartbeats 1600000 in
private theorem pairDefect_seven (p q : K)
    (h : (p * q) ^ 3 - 5 * (p * q) ^ 2 + 6 * (p * q) - 1 = 0) :
    pairDefect p q 7 = 0 := by
  let x := p * q
  let d := x ^ 3 - 5 * x ^ 2 + 6 * x - 1
  have hd : d = 0 := h
  have h00 : -(d ^ 2) = 0 := by rw [hd]; ring
  have h01 : p * (x - 2) * (x ^ 2 - 4 * x + 2) * d = 0 := by rw [hd, mul_zero]
  have h10 : q * (x - 3) * (x - 1) * d = 0 := by rw [hd, mul_zero]
  dsimp [d, x] at h00 h01 h10
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairDefect, pairUpdate, pairGram]
  · linear_combination h00
  · linear_combination h01
  · linear_combination h10
  · linear_combination h00
end PairAlgebra
section ReflectionData

variable {K I : Type*} [CommRing K] [Fintype I] [DecidableEq I]

private structure ReflectionData (K I : Type*) [CommRing K] [Fintype I] where
  root : I → K
  row : I → K
  diagonal : row ⬝ᵥ root = 2

private def ReflectionData.mat (R : ReflectionData K I) : Matrix I I K :=
  1 - vecMulVec R.root R.row

private theorem ReflectionData.sq (R : ReflectionData K I) : R.mat ^ 2 = 1 :=
  reflection_sq R.root R.row R.diagonal

private def ReflectionData.param (R S : ReflectionData K I) : K :=
  (R.row ⬝ᵥ S.root) * (S.row ⬝ᵥ R.root)

private theorem ReflectionData.trace_mat (R : ReflectionData K I) :
    trace R.mat = (Fintype.card I : K) - 2 := by
  rw [ReflectionData.mat, trace_sub, trace_one, trace_vecMulVec,
    dotProduct_comm R.root R.row, R.diagonal]

private theorem ReflectionData.trace_mul (R S : ReflectionData K I) :
    trace (R.mat * S.mat) = (Fintype.card I : K) - 4 + R.param S :=
  trace_pair R.root R.row S.root S.row R.diagonal S.diagonal

private theorem ReflectionData.pow_four (R S : ReflectionData K I)
    (h : R.param S = 2) : (R.mat * S.mat) ^ 4 = 1 := by
  rw [ReflectionData.mat, ReflectionData.mat,
    pair_pow_formula _ _ _ _ R.diagonal S.diagonal,
    pairDefect_four _ _ h, Matrix.mul_zero, Matrix.zero_mul, add_zero]

private theorem ReflectionData.pow_seven (R S : ReflectionData K I)
    (h : (R.param S) ^ 3 - 5 * (R.param S) ^ 2 + 6 * R.param S - 1 = 0) :
    (R.mat * S.mat) ^ 7 = 1 := by
  rw [ReflectionData.mat, ReflectionData.mat,
    pair_pow_formula _ _ _ _ R.diagonal S.diagonal,
    pairDefect_seven _ _ h, Matrix.mul_zero, Matrix.zero_mul, add_zero]

private def ReflectionData.conj (S R : ReflectionData K I) : ReflectionData K I where
  root := S.mat *ᵥ R.root
  row := R.row ᵥ* S.mat
  diagonal := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← pow_two, S.sq,
      Matrix.vecMul_one, R.diagonal]

private theorem ReflectionData.conj_mat (S R : ReflectionData K I) :
    (S.conj R).mat = S.mat * R.mat * S.mat := by
  have hh : S.mat * S.mat = 1 := by simpa only [pow_two] using S.sq
  unfold ReflectionData.mat
  change 1 - vecMulVec (S.mat *ᵥ R.root) (R.row ᵥ* S.mat) =
    S.mat * (1 - vecMulVec R.root R.row) * S.mat
  rw [mul_sub S.mat 1 _, mul_one, sub_mul, hh, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]

private theorem ReflectionData.param_conj (R S T : ReflectionData K I) :
    R.param (T.conj S) =
      ((R.row ⬝ᵥ S.root) - (R.row ⬝ᵥ T.root) * (T.row ⬝ᵥ S.root)) *
      ((S.row ⬝ᵥ R.root) - (S.row ⬝ᵥ T.root) * (T.row ⬝ᵥ R.root)) := by
  have hh (r t : I → K) : r ⬝ᵥ (T.mat *ᵥ t) =
      (r ⬝ᵥ t) - (r ⬝ᵥ T.root) * (T.row ⬝ᵥ t) := by
    rw [ReflectionData.mat, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
      dotProduct_sub, dotProduct_smul]
    rfl
  change (R.row ⬝ᵥ (T.mat *ᵥ S.root)) * ((S.row ᵥ* T.mat) ⬝ᵥ R.root) = _
  rw [← Matrix.dotProduct_mulVec, hh, hh]

end ReflectionData

private def witnessGram (s w z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![2, s, w; s, 2, s; z, s, 2]

private noncomputable def complexDatum (s w z : ℂ) (i : Fin 3) :
    ReflectionData ℂ (Fin 3) where
  root := Pi.single i 1
  row := witnessGram s w z i
  diagonal := by
    rw [dotProduct_single_one]
    fin_cases i <;> rfl

private theorem complexDatum_cross (s w z : ℂ) (i j : Fin 3) :
    (complexDatum s w z i).row ⬝ᵥ (complexDatum s w z j).root =
      witnessGram s w z i j := by
  exact dotProduct_single_one _ _

private theorem exists_complex_coefficients :
    ∃ (v : ℝ) (s w z : ℂ), 3 < v ∧ v < 4 ∧
      s * s = 2 ∧ w * z = 2 ∧ w + z = (6 - (v : ℂ)) / 2 ∧
      ((v : ℂ) ^ 3 - 5 * (v : ℂ) ^ 2 + 6 * (v : ℂ) - 1 = 0) ∧
      star s = s ∧ star w = z := by
  obtain ⟨v, hlo, hhi, hv⟩ := exists_large_pair_parameter
  let x := (6 - v) / 4
  let y := Real.sqrt (2 - x ^ 2)
  have hx1 : 0 ≤ x := by dsimp [x]; linarith
  have hx2 : x ≤ 1 := by dsimp [x]; linarith
  have hy : y ^ 2 = 2 - x ^ 2 := by
    apply Real.sq_sqrt
    nlinarith [mul_nonneg hx1 (sub_nonneg.mpr hx2)]
  refine ⟨v, (Real.sqrt 2 : ℂ), ⟨x, y⟩, ⟨x, -y⟩, hlo, hhi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hh : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    exact_mod_cast hh
  · apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> nlinarith
  · have hh : (x : ℂ) + (x : ℂ) = (6 - (v : ℂ)) / 2 := by
      push_cast [x]
      ring
    convert hh using 1
    apply Complex.ext <;> simp
  · exact_mod_cast hv
  · simp
  · rfl

private theorem witness_params (v : ℝ) (s w z : ℂ)
    (hs : s * s = 2) (hw : w * z = 2) (hz : w + z = (6 - (v : ℂ)) / 2) :
    let A := complexDatum s w z 0
    let B := complexDatum s w z 1
    let C := complexDatum s w z 2
    A.param B = 2 ∧ B.param C = 2 ∧ C.param A = 2 ∧
      A.param (C.conj B) = v ∧ B.param (A.conj C) = v ∧ C.param (B.conj A) = v := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ReflectionData.param, complexDatum_cross, complexDatum_cross]
    exact hs
  · rw [ReflectionData.param, complexDatum_cross, complexDatum_cross]
    exact hs
  · rw [ReflectionData.param, complexDatum_cross, complexDatum_cross]
    exact (mul_comm z w).trans hw
  · simp only [ReflectionData.param_conj, complexDatum_cross]
    change (s - w * s) * (s - s * z) = _
    calc
      _ = (s * s) * (1 - (w + z) + w * z) := by ring
      _ = _ := by rw [hs, hz, hw]; ring
  · simp only [ReflectionData.param_conj, complexDatum_cross]
    change (s - s * w) * (s - z * s) = _
    calc
      _ = (s * s) * (1 - (w + z) + w * z) := by ring
      _ = _ := by rw [hs, hz, hw]; ring
  · simp only [ReflectionData.param_conj, complexDatum_cross]
    change (z - s * s) * (w - s * s) = _
    rw [hs]
    calc
      _ = w * z - 2 * (w + z) + 4 := by ring
      _ = _ := by rw [hw, hz]; ring

private theorem witness_det (s w z : ℂ) (i : Fin 3) :
    (complexDatum s w z i).mat.det = -1 := by
  fin_cases i <;>
    norm_num [ReflectionData.mat, complexDatum, witnessGram, Matrix.det_fin_three,
      Matrix.sub_apply, Pi.single_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      Fin.ext_iff, Matrix.cons_val_succ]
  change (1 : ℂ) - 2 = -1
  norm_num

private noncomputable def complexValue (s w z : ℂ) (i : Fin 3) :
    (Matrix (Fin 3) (Fin 3) ℂ)ˣ := by
  let R := complexDatum s w z i
  have hR : R.mat * R.mat = 1 := by simpa only [pow_two] using R.sq
  exact ⟨R.mat, R.mat, hR, hR⟩

private theorem complexValue_coe (s w z : ℂ) (i : Fin 3) :
    (complexValue s w z i : Matrix (Fin 3) (Fin 3) ℂ) = (complexDatum s w z i).mat :=
  rfl

private noncomputable def complexRep (v : ℝ) (s w z : ℂ)
    (hs : s * s = 2) (hw : w * z = 2) (hz : w + z = (6 - (v : ℂ)) / 2)
    (hv : (v : ℂ) ^ 3 - 5 * (v : ℂ) ^ 2 + 6 * (v : ℂ) - 1 = 0) :
    G47 →* (Matrix (Fin 3) (Fin 3) ℂ)ˣ :=
  PresentedGroup.toGroup (f := complexValue s w z) (by
    obtain ⟨hAB, hBC, hCA, hACBC, hBACA, hCBAB⟩ := witness_params v s w z hs hw hz
    intro r hr
    simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;>
      subst r <;>
      simp only [a, b, c, map_pow, map_mul, FreeGroup.lift_apply_of] <;>
      apply Units.ext <;>
      simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_one, complexValue_coe]
    · exact (complexDatum s w z 0).sq
    · exact (complexDatum s w z 1).sq
    · exact (complexDatum s w z 2).sq
    · exact ReflectionData.pow_four _ _ hAB
    · exact ReflectionData.pow_four _ _ hBC
    · exact ReflectionData.pow_four _ _ hCA
    · rw [mul_assoc (complexDatum s w z 0).mat, mul_assoc (complexDatum s w z 0).mat,
        ← ReflectionData.conj_mat]
      exact ReflectionData.pow_seven _ _ (by rw [hACBC]; exact hv)
    · rw [mul_assoc (complexDatum s w z 1).mat, mul_assoc (complexDatum s w z 1).mat,
        ← ReflectionData.conj_mat]
      exact ReflectionData.pow_seven _ _ (by rw [hBACA]; exact hv)
    · rw [mul_assoc (complexDatum s w z 2).mat, mul_assoc (complexDatum s w z 2).mat,
        ← ReflectionData.conj_mat]
      exact ReflectionData.pow_seven _ _ (by rw [hCBAB]; exact hv))
private theorem finite_order_cube_nilpotent {I : Type*} [Fintype I] [DecidableEq I]
    (N : Matrix I I ℂ) (hN : N ^ 3 = 0) {m : ℕ} (hm : m ≠ 0)
    (hpow : (1 + N) ^ m = 1) : N = 0 := by
  have expansion (n : ℕ) : ∃ k : ℕ,
      (1 + N) ^ n = 1 + n • N + k • N ^ 2 := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + n, ?_⟩
      rw [pow_succ, hk, add_mul, add_mul, mul_add, mul_add, mul_add,
        mul_one, mul_one, mul_one, one_mul, smul_mul_assoc, smul_mul_assoc,
        ← pow_two, ← pow_succ, hN, nsmul_zero, add_zero,
        succ_nsmul, add_nsmul]
      abel
  obtain ⟨k, hk⟩ := expansion m
  have heq : m • N + k • N ^ 2 = 0 := by
    rw [hpow] at hk
    apply add_left_cancel (a := (1 : Matrix I I ℂ))
    simpa [add_assoc] using hk.symm
  have h2 := congrArg (fun X : Matrix I I ℂ => X * N) heq
  simp only [add_mul, smul_mul_assoc, ← pow_two, ← pow_succ, hN, nsmul_zero,
    add_zero, zero_mul] at h2
  have cancel (X : Matrix I I ℂ) (hx : m • X = 0) : X = 0 := by
    ext i j
    have hi := congrArg (fun A : Matrix I I ℂ => A i j) hx
    change m • X i j = 0 at hi
    rw [nsmul_eq_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left (Nat.cast_ne_zero.mpr hm)
  have hn2 : N ^ 2 = 0 := cancel (N ^ 2) h2
  rw [hn2, nsmul_zero, add_zero] at heq
  exact cancel _ heq

private theorem ReflectionData.param_ne_four
    {I : Type*} [Fintype I] [DecidableEq I] (R S : ReflectionData ℂ I)
    {m : ℕ} (hm : m ≠ 0) (hpow : (R.mat * S.mat) ^ m = 1)
    (hne : R.mat ≠ S.mat) : R.param S ≠ 4 := by
  intro h
  let p := R.row ⬝ᵥ S.root
  let q := S.row ⬝ᵥ R.root
  have hpq : p * q = 4 := h
  let U := pairCols R.root S.root
  let F := pairRows R.row S.row
  let D := pairUpdate p
  let G := pairGram p q
  have hFU : F * U = G := pairRows_mul_pairCols _ _ _ _ R.diagonal S.diagonal
  have hD : (D * G) ^ 2 = 0 := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, G, pairUpdate, pairGram]
    · linear_combination (p * q - 1) * hpq
    · linear_combination p * hpq
    · linear_combination -q * hpq
    · linear_combination -hpq
  have hprod : R.mat * S.mat = 1 + U * D * F :=
    pair_update_formula _ _ _ _
  have hnil : (U * D * F) ^ 3 = 0 := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two]
    calc
      (U * D * F) * (U * D * F) * (U * D * F) =
          U * (D * (F * U)) ^ 2 * D * F := by simp only [pow_two, Matrix.mul_assoc]
      _ = 0 := by rw [hFU, hD, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  have hzero : U * D * F = 0 := finite_order_cube_nilpotent _ hnil hm (hprod ▸ hpow)
  rw [hzero, add_zero] at hprod
  apply hne
  have hss : S.mat * S.mat = 1 := by simpa only [pow_two] using S.sq
  calc
    R.mat = R.mat * (S.mat * S.mat) := by rw [hss, mul_one]
    _ = (R.mat * S.mat) * S.mat := (mul_assoc _ _ _).symm
    _ = S.mat := by rw [hprod, one_mul]
private theorem ReflectionData.defect_eq_zero
    {I : Type*} [Fintype I] [DecidableEq I] (R S : ReflectionData ℂ I)
    {m : ℕ} (hpow : (R.mat * S.mat) ^ m = 1) (hp : R.param S ≠ 4) :
    pairDefect (R.row ⬝ᵥ S.root) (S.row ⬝ᵥ R.root) m = 0 := by
  let p := R.row ⬝ᵥ S.root
  let q := S.row ⬝ᵥ R.root
  let U := pairCols R.root S.root
  let F := pairRows R.row S.row
  let G := pairGram p q
  let D := pairDefect p q m
  have hFU : F * U = G := pairRows_mul_pairCols _ _ _ _ R.diagonal S.diagonal
  have hUD : U * D * F = 0 := by
    have h := pair_pow_formula _ _ _ _ R.diagonal S.diagonal m
    change (R.mat * S.mat) ^ m = 1 + U * D * F at h
    rw [hpow] at h
    exact add_left_cancel (show 1 + U * D * F = 1 + 0 by simpa only [add_zero] using h.symm)
  have hG : IsUnit G := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    change (pairGram p q).det ≠ 0
    rw [Matrix.det_fin_two]
    change (2 : ℂ) * 2 - p * q ≠ 0
    intro heq
    exact hp ((sub_eq_zero.mp heq).symm.trans (by norm_num))
  have hGD : G * D * G = 0 := by
    rw [← hFU]
    calc
      (F * U) * D * (F * U) = F * (U * D * F) * U := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hUD, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨g, hg⟩ := hG
  rw [← hg] at hGD
  change D = 0
  calc
    D = g.inv * (g.val * D * g.val) * g.inv := by
      symm
      calc
        g.inv * (g.val * D * g.val) * g.inv =
            (g.inv * g.val) * D * (g.val * g.inv) := by simp only [Matrix.mul_assoc]
        _ = D := by rw [g.inv_val, g.val_inv, Matrix.one_mul, Matrix.mul_one]
    _ = 0 := by rw [hGD, Matrix.mul_zero, Matrix.zero_mul]
private def sumsOf (S : Set ℂ) : ℕ → Set ℂ
  | 0 => {0}
  | n + 1 => Set.image2 (· + ·) S (sumsOf S n)

private theorem sumsOf_finite {S : Set ℂ} (hS : S.Finite) (n : ℕ) :
    (sumsOf S n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton _
  | succ n ih => exact Set.Finite.image2 (· + ·) hS ih

private theorem multiset_sum_mem_sumsOf (S : Set ℂ) (m : Multiset ℂ)
    (hm : ∀ x ∈ m, x ∈ S) : m.sum ∈ sumsOf S m.card := by
  induction m using Multiset.induction_on with
  | empty => simp [sumsOf]
  | cons a m ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, sumsOf]
    exact ⟨a, hm a (by simp), m.sum, ih (fun x hx => hm x (by simp [hx])), rfl⟩

private theorem trace_mem_finite_order_sums {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (m : ℕ) (hA : A ^ m = 1) :
    A.trace ∈ sumsOf {z | z ^ m = 1} (Fintype.card I) := by
  have hcard : A.charpoly.roots.card = Fintype.card I := by
    rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim]
  rw [Matrix.trace_eq_sum_roots_charpoly, ← hcard]
  apply multiset_sum_mem_sumsOf
  intro y hy
  have he : Module.End.HasEigenvalue A.toLin' y := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    rw [Matrix.charpoly_toLin']
    exact Polynomial.isRoot_of_mem_roots hy
  have hep := he.pow m
  have hlin : A.toLin' ^ m = 1 := by
    rw [← Matrix.toLin'_pow, hA, Matrix.toLin'_one]; rfl
  rw [hlin] at hep
  obtain ⟨u, hu⟩ := hep.exists_hasEigenvector
  have hu0 := hu.2
  have hue := Module.End.mem_eigenspace_iff.mp hu.1
  have hzero : (y ^ m - 1) • u = 0 := by simp [sub_smul, ← hue]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hu0)

private theorem continuous_finite_order_trace_const
    {I : Type*} [Fintype I] [DecidableEq I]
    (A : ℝ → Matrix I I ℂ) {m : ℕ} (hm : m ≠ 0)
    (hA : ContinuousOn A (Set.Icc 0 1))
    (hpow : ∀ x ∈ Set.Icc (0 : ℝ) 1, A x ^ m = 1) :
    (A 0).trace = (A 1).trace := by
  have hroots : {z : ℂ | z ^ m = 1}.Finite := by
    let p : Polynomial ℂ := Polynomial.X ^ m - 1
    have hp : p ≠ 0 := by simpa [p] using Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hm) (1 : ℂ)
    apply (p.roots.toFinset.finite_toSet).subset
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    simpa [p, Polynomial.IsRoot, sub_eq_zero] using hz
  let t : ℝ → ℂ := fun x => (A x).trace
  have ht : ContinuousOn t (Set.Icc 0 1) := by
    unfold t
    simp only [Matrix.trace, Matrix.diag]
    fun_prop
  have hpre := isPreconnected_Icc.image t ht
  have hfin : (t '' Set.Icc 0 1).Finite :=
    (sumsOf_finite hroots _).subset (by
      rintro _ ⟨x, hx, rfl⟩
      exact trace_mem_finite_order_sums _ m (hpow x hx))
  have hs : (t '' Set.Icc 0 1).Subsingleton := by
    by_contra hn
    exact (hpre.infinite_of_nontrivial (Set.not_subsingleton_iff.mp hn)) hfin
  exact hs ⟨0, by norm_num, rfl⟩ ⟨1, by norm_num, rfl⟩
section InvolutionRank

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

private noncomputable def negativeProj (A : Matrix I I K) : Module.End K (I → K) :=
  Matrix.toLin' ((2 : K)⁻¹ • (1 - A))

private theorem negativeProj_idempotent (A : Matrix I I K) (hA : A ^ 2 = 1) :
    IsIdempotentElem (negativeProj A) := by
  change Matrix.toLinAlgEquiv' _ * Matrix.toLinAlgEquiv' _ = Matrix.toLinAlgEquiv' _
  rw [← map_mul]
  congr 1
  change ((2 : K)⁻¹ • (1 - A)) * ((2 : K)⁻¹ • (1 - A)) = _
  have hAA : A * A = 1 := by simpa only [pow_two] using hA
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, sub_mul, mul_sub, mul_sub,
    one_mul, one_mul, mul_one, hAA]
  have ht : (1 - A - (A - 1) : Matrix I I K) = (2 : K) • (1 - A) := by
    rw [two_smul K]
    abel
  rw [ht, smul_smul, mul_assoc, inv_mul_cancel₀ (show (2 : K) ≠ 0 by norm_num)]
  simp

private theorem negativeProj_trace (A : Matrix I I K) (hA : A ^ 2 = 1) :
    A.trace = (Fintype.card I : K) -
      2 * (Module.finrank K (negativeProj A).range : K) := by
  have htrace := (LinearMap.IsIdempotentElem.isProj_range _ (negativeProj_idempotent A hA)).trace
  rw [negativeProj, Matrix.trace_toLin'_eq, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_one, smul_eq_mul] at htrace
  unfold negativeProj
  have h₂ : (2 : K) * (2 : K)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
  linear_combination -2 * htrace + (Fintype.card I - A.trace) * h₂

private theorem datum_of_trace (A : Matrix I I K) (hA : A ^ 2 = 1)
    (htr : A.trace = (Fintype.card I : K) - 2) :
    ∃ R : ReflectionData K I, R.mat = A := by
  let E := negativeProj A
  have hcast : (Module.finrank K E.range : K) = 1 := by
    have h := negativeProj_trace A hA
    rw [htr] at h
    change (_ : K) - 2 = _ - 2 * (Module.finrank K E.range : K) at h
    linear_combination h / 2
  have hrank : Module.finrank K E.range = 1 := by exact_mod_cast hcast
  obtain ⟨u, _, hu⟩ := finrank_eq_one_iff'.mp hrank
  let v : I → K := u
  have hcol (j : I) : ∃ c : K, c • v = (1 - A).col j := by
    have hvec : E (Pi.single j 1) =
        (2 : K)⁻¹ • (1 - A).col j := by
      change ((2 : K)⁻¹ • (1 - A)).mulVec (Pi.single j 1) =
        (2 : K)⁻¹ • (1 - A).col j
      ext i
      rw [Matrix.mulVec, dotProduct_single_one]
      rfl
    obtain ⟨c, hc⟩ := hu ⟨E (Pi.single j 1), LinearMap.mem_range_self _ _⟩
    have hcc : c • v = E (Pi.single j 1) :=
      congrArg Subtype.val hc
    rw [hvec] at hcc
    refine ⟨2 * c, ?_⟩
    rw [← smul_smul, hcc, smul_smul, mul_inv_cancel₀ (show (2 : K) ≠ 0 by norm_num), one_smul]
  choose f hf using hcol
  have houter : vecMulVec v f = 1 - A := by
    ext i j
    have h := congrFun (hf j) i
    simpa [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Matrix.col_apply] using h
  have hn : f ⬝ᵥ v = 2 := by
    rw [dotProduct_comm]
    rw [← Matrix.trace_vecMulVec, houter, Matrix.trace_sub, Matrix.trace_one, htr]
    ring
  exact ⟨⟨v, f, hn⟩, by rw [ReflectionData.mat]; change 1 - vecMulVec v f = A; rw [houter]; abel⟩

end InvolutionRank
private theorem generator_inv (i : Fin 3) :
    (PresentedGroup.of i : G47)⁻¹ = PresentedGroup.of i := by
  obtain ⟨h0, h1, h2, _, _, _, _, _, _⟩ :=
    generator_relations (MonoidHom.id G47)
  apply inv_eq_of_mul_eq_one_right
  have hs : (PresentedGroup.of i : G47) ^ 2 = 1 := by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  simpa only [pow_two] using hs

private theorem submonoid_generators (H : Submonoid G47)
    (h : ∀ i : Fin 3, PresentedGroup.of i ∈ H) (g : G47) : g ∈ H := by
  let J : Subgroup G47 := {
    carrier := {g | g ∈ H ∧ g⁻¹ ∈ H}
    one_mem' := ⟨H.one_mem, by simp [H.one_mem]⟩
    mul_mem' := by
      rintro x y ⟨hx, hix⟩ ⟨hy, hiy⟩
      exact ⟨H.mul_mem hx hy, by simpa only [_root_.mul_inv_rev] using H.mul_mem hiy hix⟩
    inv_mem' := by
      rintro x ⟨hx, hix⟩
      exact ⟨hix, by simpa only [inv_inv] using hx⟩ }
  have hg := PresentedGroup.generated_by rels J (fun i => ⟨h i, by rw [generator_inv]; exact h i⟩) g
  exact hg.1

private theorem ReflectionData.transfer_pow
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (R S : ReflectionData ℂ I) (R' S' : ReflectionData ℂ J)
    {m : ℕ} (hm : m ≠ 0) (hpow : (R.mat * S.mat) ^ m = 1) (hrs : R.mat ≠ S.mat)
    (hp : R'.row ⬝ᵥ S'.root = R.row ⬝ᵥ S.root)
    (hq : S'.row ⬝ᵥ R'.root = S.row ⬝ᵥ R.root) : (R'.mat * S'.mat) ^ m = 1 := by
  have hd := R.defect_eq_zero S hpow (R.param_ne_four S hm hpow hrs)
  rw [ReflectionData.mat, ReflectionData.mat,
    pair_pow_formula _ _ _ _ R'.diagonal S'.diagonal, hp, hq, hd,
    Matrix.mul_zero, Matrix.zero_mul, add_zero]

private def extraDatum (R : ReflectionData ℂ (Fin 3)) (x : ℂ) :
    ReflectionData ℂ (Option (Fin 3)) where
  root := fun i => i.elim x R.root
  row := fun i => i.elim 0 R.row
  diagonal := by simpa [dotProduct, Fintype.sum_option] using R.diagonal

private theorem extra_cross (R S : ReflectionData ℂ (Fin 3)) (x y : ℂ) :
    (extraDatum R x).row ⬝ᵥ (extraDatum S y).root = R.row ⬝ᵥ S.root := by
  simp [extraDatum, dotProduct, Fintype.sum_option]

private theorem extra_fixes (R : ReflectionData ℂ (Fin 3)) :
    (Pi.single none 1 : Option (Fin 3) → ℂ) ᵥ* (extraDatum R 0).mat = Pi.single none 1 := by
  ext i
  rw [Matrix.vecMul, single_dotProduct, one_mul, ReflectionData.mat, Matrix.sub_apply]
  rw [Matrix.vecMulVec_apply]
  change (1 : Matrix (Option (Fin 3)) (Option (Fin 3)) ℂ) none i - 0 * _ = _
  rw [zero_mul, sub_zero, Matrix.one_apply, Pi.single_apply]
  cases i <;> simp

private theorem extra_moves (R : ReflectionData ℂ (Fin 3)) :
    (Pi.single none 1 : Option (Fin 3) → ℂ) ᵥ* (extraDatum R 1).mat ≠ Pi.single none 1 := by
  intro h
  have hz : R.row = 0 := by
    ext i
    have hi := congrFun h (some i)
    rw [Matrix.vecMul, single_dotProduct, one_mul, ReflectionData.mat,
      Matrix.sub_apply, Matrix.vecMulVec_apply] at hi
    simpa [extraDatum, Matrix.one_apply, Pi.single_apply] using hi
  have h := R.diagonal
  rw [hz, zero_dotProduct] at h
  norm_num at h

private theorem lifted_images_finite
    {B T : Type} (M : CoxeterMatrix B) (e : G47 ≃* M.Group)
    (lab : B → T) (hl : Function.Surjective lab)
    (D : T → ReflectionData ℂ (Fin 3))
    (hD : Function.Injective fun t => (D t).mat)
    (hrel : M.IsLiftable fun i => (D (lab i)).mat) : Finite T := by
  classical
  let cs := M.toCoxeterSystem
  have hw : ∀ i : Fin 3, ∃ w : List B, cs.wordProd w = e (PresentedGroup.of i) :=
    fun i => cs.wordProd_surjective _
  choose w hw' using hw
  let used : Finset T := Finset.univ.biUnion fun i : Fin 3 => ((w i).map lab).toFinset
  suffices hu : ∀ t : T, t ∈ used by
    exact Finite.of_injective (fun t => (⟨t, hu t⟩ : ↥used)) (fun _ _ h => congrArg Subtype.val h)
  intro t
  by_contra hm
  let E : T → ReflectionData ℂ (Option (Fin 3)) :=
    fun x => extraDatum (D x) (if x = t then 1 else 0)
  have hE : M.IsLiftable fun i => (E (lab i)).mat := by
    intro i j
    change ((E (lab i)).mat * (E (lab j)).mat) ^ M i j = 1
    by_cases hn : M i j = 0
    · simp [hn]
    by_cases hij : lab i = lab j
    · rw [hij, ← pow_two, (E (lab j)).sq, one_pow]
    exact ReflectionData.transfer_pow (D (lab i)) (D (lab j)) _ _ hn (hrel i j)
      (fun he => hij (hD he)) (extra_cross _ _ _ _) (extra_cross _ _ _ _)
  let R := cs.lift ⟨fun i => (E (lab i)).mat, hE⟩
  have hR i : R (cs.simple i) = (E (lab i)).mat := cs.lift_apply_simple _ _
  let row : Option (Fin 3) → ℂ := Pi.single none 1
  let H : Submonoid G47 := {
    carrier := {g | row ᵥ* R (e g) = row}
    one_mem' := by
      change row ᵥ* R (e 1) = row
      rw [map_one, map_one, Matrix.vecMul_one]
    mul_mem' := by
      intro a b ha hb
      change row ᵥ* R (e a) = row at ha
      change row ᵥ* R (e b) = row at hb
      change row ᵥ* R (e (a * b)) = row
      rw [map_mul, map_mul, ← Matrix.vecMul_vecMul, ha, hb] }
  have hword (ws : List B) (hws : ∀ i ∈ ws, lab i ≠ t) :
      row ᵥ* R (cs.wordProd ws) = row := by
    induction ws with
    | nil => simp [row, CoxeterSystem.wordProd]
    | cons i ws ih =>
      have hi : lab i ≠ t := hws i (List.mem_cons_self ..)
      have hfix : row ᵥ* R (cs.simple i) = row := by
        rw [hR]
        simpa [E, row, hi] using extra_fixes (D (lab i))
      rw [show cs.wordProd (i :: ws) = cs.simple i * cs.wordProd ws by rfl,
        map_mul, ← Matrix.vecMul_vecMul, hfix]
      exact ih (fun j hj => hws j (List.mem_cons_of_mem _ hj))
  have hh : ∀ i : Fin 3, PresentedGroup.of i ∈ H := by
    intro i
    change row ᵥ* R (e (PresentedGroup.of i)) = row
    rw [← hw' i]
    apply hword
    intro j hj he
    apply hm
    apply Finset.mem_biUnion.mpr
    exact ⟨i, Finset.mem_univ _, by exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, hj, he⟩)⟩
  obtain ⟨j, hj⟩ := hl t
  have hfix := submonoid_generators H hh (e.symm (cs.simple j))
  change row ᵥ* R (e (e.symm (cs.simple j))) = row at hfix
  rw [e.apply_symm_apply, hR, hj] at hfix
  exact extra_moves (D t) (by simpa [E, row] using hfix)
private theorem complex_involution_datum (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : A ^ 2 = 1) (hdet : A.det = -1) (hne : A ≠ -1) :
    ∃ D : ReflectionData ℂ (Fin 3), D.mat = A := by
  let E := negativeProj A
  let k := Module.finrank ℂ E.range
  have hId := negativeProj_idempotent A hA
  have hPr := LinearMap.IsIdempotentElem.isProj_range E hId
  let F := E.range.prodEquivOfIsCompl E.ker hPr.isCompl
  have hE : E = F.conj (LinearMap.prodMap LinearMap.id 0) := hPr.eq_conj_prodMap
  have hA' : A.toLin' = 1 - (2 : ℂ) • E := by
    change Matrix.toLinAlgEquiv' A =
      1 - (2 : ℂ) • Matrix.toLinAlgEquiv' ((2 : ℂ)⁻¹ • (1 - A))
    rw [← map_smul, smul_smul, mul_inv_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num),
      one_smul, map_sub, map_one]
    abel
  have hconj : A.toLin' = F.conj
      (LinearMap.prodMap (-(LinearMap.id : Module.End ℂ E.range))
        (LinearMap.id : Module.End ℂ E.ker)) := by
    rw [hA']
    calc
      1 - (2 : ℂ) • E = 1 - (2 : ℂ) • F.conj (LinearMap.prodMap LinearMap.id 0) :=
        congrArg (fun x : Module.End ℂ (Fin 3 → ℂ) => 1 - (2 : ℂ) • x) hE
      _ = _ := by
        have hOne : F.conj (1 : Module.End ℂ (E.range × E.ker)) = 1 := by
          apply LinearMap.ext
          intro x
          simp [Module.End.one_apply]
        rw [← hOne, ← map_smul (F.conj), ← map_sub (F.conj)]
        congr 1
        apply LinearMap.ext
        intro x
        ext <;> simp <;> ring
  have hd : (-1 : ℂ) ^ k = -1 := by
    calc
      (-1 : ℂ) ^ k =
          (LinearMap.prodMap (-(LinearMap.id : Module.End ℂ E.range))
            (LinearMap.id : Module.End ℂ E.ker)).det := by
        rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]
        symm
        calc
          (-(LinearMap.id : Module.End ℂ E.range)).det =
              (((-1 : ℂ) • LinearMap.id : Module.End ℂ E.range)).det := by
            exact congrArg LinearMap.det (neg_one_smul ℂ (LinearMap.id : Module.End ℂ E.range)).symm
          _ = _ := by rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
      _ = A.det := by
        have hc := hconj.trans (LinearEquiv.conj_apply F _)
        rw [LinearMap.comp_assoc] at hc
        rw [← LinearMap.det_toLin', hc, LinearMap.det_conj]
      _ = -1 := hdet
  have hk : k ≤ 3 := by
    simpa [k, Module.finrank_pi] using E.finrank_range_le
  have hk3 : k ≠ 3 := by
    intro hh
    have htop : E.range = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      simpa [Module.finrank_pi, k] using hh
    have hEone : E = 1 := by
      apply LinearMap.ext
      intro x
      have hx : x ∈ E.range := htop ▸ Submodule.mem_top
      exact hPr.2 x hx
    apply hne
    apply Matrix.toLinAlgEquiv'.injective
    change A.toLin' = Matrix.toLinAlgEquiv' (-1)
    rw [map_neg, map_one, hA', hEone, two_smul ℂ]
    abel
  have hk1 : k = 1 := by
    interval_cases k
    · norm_num at hd
    · rfl
    · norm_num at hd
    · contradiction
  apply datum_of_trace A hA
  rw [negativeProj_trace A hA, show Module.finrank ℂ (negativeProj A).range = 1 from hk1]
  norm_num

private theorem real_matrices_impossible {I : Type*} [Fintype I] [DecidableEq I]
    (A B C : Matrix I I ℝ) (v : ℝ) (hlo : 3 < v) (hhi : v < 4)
    (hA : A ^ 2 = 1) (hB : B ^ 2 = 1) (hC : C ^ 2 = 1)
    (htA : A.trace = (Fintype.card I : ℝ) - 2)
    (htB : B.trace = (Fintype.card I : ℝ) - 2)
    (htC : C.trace = (Fintype.card I : ℝ) - 2)
    (htAB : (A * B).trace = (Fintype.card I : ℝ) - 4 + 2)
    (htBC : (B * C).trace = (Fintype.card I : ℝ) - 4 + 2)
    (htCA : (C * A).trace = (Fintype.card I : ℝ) - 4 + 2)
    (htACBC : (A * C * B * C).trace = (Fintype.card I : ℝ) - 4 + v) :
    False := by
  obtain ⟨R, hr⟩ := datum_of_trace A hA htA
  obtain ⟨S, hs⟩ := datum_of_trace B hB htB
  obtain ⟨T, ht⟩ := datum_of_trace C hC htC
  rw [← hr, ← hs, ReflectionData.trace_mul] at htAB
  rw [← hs, ← ht, ReflectionData.trace_mul] at htBC
  rw [← ht, ← hr, ReflectionData.trace_mul] at htCA
  rw [← hr, ← hs, ← ht, mul_assoc R.mat, mul_assoc R.mat,
    ← ReflectionData.conj_mat, ReflectionData.trace_mul,
    ReflectionData.param_conj] at htACBC
  have hAB : (R.row ⬝ᵥ S.root) * (S.row ⬝ᵥ R.root) = 2 := by
    unfold ReflectionData.param at htAB
    linarith
  have hBC : (S.row ⬝ᵥ T.root) * (T.row ⬝ᵥ S.root) = 2 := by
    unfold ReflectionData.param at htBC
    linarith
  have hCA : (T.row ⬝ᵥ R.root) * (R.row ⬝ᵥ T.root) = 2 := by
    unfold ReflectionData.param at htCA
    linarith
  exact real_reflection_coefficients_impossible hAB hBC hCA (by linarith) hlo hhi
private noncomputable def phase (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-(t : ℂ) * (z.arg : ℂ) * Complex.I)

private theorem phase_ne_zero (z : ℂ) (t : ℝ) : phase z t ≠ 0 :=
  Complex.exp_ne_zero _

private theorem phase_zero (z : ℂ) : phase z 0 = 1 := by simp [phase]

private theorem phase_continuous (z : ℂ) : Continuous (phase z) := by
  unfold phase
  fun_prop

private theorem phase_real (z : ℂ) : z * phase z 1 = (‖z‖ : ℂ) := by
  calc
    z * phase z 1 = ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) * phase z 1 :=
      congrArg (· * phase z 1) (Complex.norm_mul_exp_arg_mul_I z).symm
    _ = _ := by
      simp only [phase, Complex.ofReal_one, neg_mul, one_mul, Complex.exp_neg]
      rw [mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]
section PhaseGrid

variable {T : Type*} [LinearOrder T]

private noncomputable def lowerPhase (P : T → T → ℂ) (i j : T) (t : ℝ) : ℂ :=
  if P i j = 0 then (phase (P j i) t)⁻¹ else phase (P i j) t

private noncomputable def gridPhase (P : T → T → ℂ) (i j : T) (t : ℝ) : ℂ :=
  if i < j then lowerPhase P i j t else if j < i then (lowerPhase P j i t)⁻¹ else 1

omit [LinearOrder T] in
private theorem lowerPhase_ne_zero (P : T → T → ℂ) (i j : T) (t : ℝ) :
    lowerPhase P i j t ≠ 0 := by
  unfold lowerPhase
  split <;> simp [phase_ne_zero]

private theorem gridPhase_ne_zero (P : T → T → ℂ) (i j : T) (t : ℝ) :
    gridPhase P i j t ≠ 0 := by
  unfold gridPhase
  split
  · exact lowerPhase_ne_zero _ _ _ _
  · split <;> simp [lowerPhase_ne_zero]

private theorem gridPhase_swap (P : T → T → ℂ) (i j : T) (t : ℝ) :
    gridPhase P j i t = (gridPhase P i j t)⁻¹ := by
  rcases lt_trichotomy i j with h | h | h
  · simp [gridPhase, h, not_lt_of_ge h.le]
  · simp [gridPhase, h]
  · simp [gridPhase, h, not_lt_of_ge h.le]

private theorem gridPhase_zero (P : T → T → ℂ) (i j : T) : gridPhase P i j 0 = 1 := by
  simp [gridPhase, lowerPhase, phase_zero]

private theorem gridPhase_continuous (P : T → T → ℂ) (i j : T) :
    Continuous (gridPhase P i j) := by
  have hl (a b : T) : Continuous (lowerPhase P a b) := by
    unfold lowerPhase
    split
    · exact (phase_continuous _).inv₀ (phase_ne_zero _)
    · exact phase_continuous _
  unfold gridPhase
  split
  · exact hl _ _
  · split
    · exact (hl _ _).inv₀ (lowerPhase_ne_zero _ _ _)
    · exact continuous_const

private noncomputable def gridEntry (P : T → T → ℂ) (t : ℝ) (i j : T) : ℂ :=
  P i j * gridPhase P i j t

private theorem lower_grid_real (P : T → T → ℂ) {i j : T} (h : i < j)
    (hP : star (P i j * P j i) = P i j * P j i) :
    star (gridEntry P 1 i j) = gridEntry P 1 i j ∧
      star (gridEntry P 1 j i) = gridEntry P 1 j i := by
  have ha : gridPhase P i j 1 = lowerPhase P i j 1 := by simp [gridPhase, h]
  have hb : gridPhase P j i 1 = (lowerPhase P i j 1)⁻¹ := by rw [gridPhase_swap, ha]
  by_cases hp : P i j = 0
  · refine ⟨by simp [gridEntry, hp], ?_⟩
    simp [gridEntry, hb, lowerPhase, hp, phase_real]
  · have hr : gridEntry P 1 i j = (‖P i j‖ : ℂ) := by
      simp [gridEntry, ha, lowerPhase, hp, phase_real]
    have hr0 : gridEntry P 1 i j ≠ 0 :=
      mul_ne_zero hp (gridPhase_ne_zero _ _ _ _)
    have hs : star (gridEntry P 1 i j) = gridEntry P 1 i j := by rw [hr]; simp
    have hmul : gridEntry P 1 i j * gridEntry P 1 j i = P i j * P j i := by
      unfold gridEntry
      rw [ha, hb]
      calc
        _ = P i j * P j i * (lowerPhase P i j 1 * (lowerPhase P i j 1)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (lowerPhase_ne_zero _ _ _ _), mul_one]
    refine ⟨hs, mul_left_cancel₀ hr0 ?_⟩
    calc
      gridEntry P 1 i j * star (gridEntry P 1 j i) = star (gridEntry P 1 i j * gridEntry P 1 j i) := by
        rw [star_mul, hs, mul_comm]
      _ = gridEntry P 1 i j * gridEntry P 1 j i := by rw [hmul, hP]

private theorem grid_real (P : T → T → ℂ) (hdiag : ∀ i, P i i = 2)
    (hP : ∀ i j, star (P i j * P j i) = P i j * P j i) (i j : T) :
    star (gridEntry P 1 i j) = gridEntry P 1 i j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (lower_grid_real P h (hP i j)).1
  · subst j
    simp [gridEntry, gridPhase, hdiag]
  · exact (lower_grid_real P h (hP j i)).2

end PhaseGrid
private theorem dot_scale {I : Type*} [Fintype I] (u v : I → ℂ) (q r : ℂ) :
    (q • u) ⬝ᵥ (r • v) = q * r * (u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private noncomputable def ReflectionData.rescale
    {I : Type*} [Fintype I] (R : ReflectionData ℂ I) (q : ℂ) (hq : q ≠ 0) :
    ReflectionData ℂ I :=
  ⟨q • R.root, q⁻¹ • R.row, by rw [dot_scale, inv_mul_cancel₀ hq, one_mul, R.diagonal]⟩

private theorem ReflectionData.rescale_mat
    {I : Type*} [Fintype I] [DecidableEq I]
    (R : ReflectionData ℂ I) (q : ℂ) (hq : q ≠ 0) :
    (R.rescale q hq).mat = R.mat := by
  unfold ReflectionData.mat ReflectionData.rescale
  rw [smul_vecMulVec, vecMulVec_smul, smul_smul, mul_inv_cancel₀ hq, one_smul]

section FiniteLift

variable {T : Type} [LinearOrder T] [Fintype T]

private noncomputable def gridDatum (P : T → T → ℂ)
    (hdiag : ∀ i, P i i = 2) (t : ℝ) (i : T) : ReflectionData ℂ T :=
  ⟨Pi.single i 1, gridEntry P t i, by rw [dotProduct_single_one]; simp [gridEntry, gridPhase, hdiag]⟩

private theorem gridDatum_cross (P : T → T → ℂ) (hdiag : ∀ i, P i i = 2)
    (t : ℝ) (i j : T) :
    (gridDatum P hdiag t i).row ⬝ᵥ (gridDatum P hdiag t j).root = gridEntry P t i j :=
  dotProduct_single_one _ _

private noncomputable abbrev cross (D : T → ReflectionData ℂ (Fin 3)) (i j : T) : ℂ :=
  (D i).row ⬝ᵥ (D j).root

private theorem grid_liftable {B : Type} (M : CoxeterMatrix B) (lab : B → T)
    (D : T → ReflectionData ℂ (Fin 3))
    (hD : Function.Injective fun t => (D t).mat)
    (hrel : M.IsLiftable fun i => (D (lab i)).mat)
    (t : ℝ) :
    M.IsLiftable fun i => (gridDatum (cross D) (fun j => (D j).diagonal) t (lab i)).mat := by
  let E := gridDatum (cross D) (fun j => (D j).diagonal) t
  intro i j
  change ((E (lab i)).mat * (E (lab j)).mat) ^ M i j = 1
  by_cases hm : M i j = 0
  · simp [hm]
  by_cases hij : lab i = lab j
  · rw [hij, ← pow_two, (E (lab j)).sq, one_pow]
  let q := gridPhase (cross D) (lab i) (lab j) t
  have hq : q ≠ 0 := gridPhase_ne_zero _ _ _ _
  rw [← ReflectionData.rescale_mat (E (lab i)) q hq]
  apply ReflectionData.transfer_pow (D (lab i)) (D (lab j)) _ _ hm (hrel i j)
    (fun h => hij (hD h))
  · change (q⁻¹ • (E (lab i)).row) ⬝ᵥ (E (lab j)).root = _
    rw [← one_smul ℂ (E (lab j)).root, dot_scale, mul_one]
    rw [gridDatum_cross]
    change q⁻¹ * (cross D (lab i) (lab j) * q) = _
    rw [mul_left_comm, inv_mul_cancel₀ hq, mul_one]
  · change (E (lab j)).row ⬝ᵥ (q • (E (lab i)).root) = _
    rw [← one_smul ℂ (E (lab j)).row, dot_scale, one_mul]
    rw [gridDatum_cross]
    change q * (cross D (lab j) (lab i) * gridPhase (cross D) (lab j) (lab i) t) = _
    rw [gridPhase_swap]
    change q * (cross D (lab j) (lab i) * q⁻¹) = _
    rw [mul_left_comm, mul_inv_cancel₀ hq, mul_one]

private theorem grid_simple_continuous (P : T → T → ℂ) (hdiag : ∀ i, P i i = 2) (i : T) :
    Continuous (fun t : ℝ => (gridDatum P hdiag t i).mat) := by
  apply continuous_matrix
  intro x y
  change Continuous (fun t : ℝ => (1 : Matrix T T ℂ) x y -
    (Pi.single i (1 : ℂ) : T → ℂ) x * (P i y * gridPhase P i y t))
  exact continuous_const.sub (continuous_const.mul (continuous_const.mul (gridPhase_continuous _ _ _)))

private theorem trace_initial_lift {B : Type} (M : CoxeterMatrix B) (lab : B → T)
    (D : T → ReflectionData ℂ (Fin 3))
    (ρ : M.Group →* Matrix (Fin 3) (Fin 3) ℂ)
    (hρ : ∀ i, ρ (M.simple i) = (D (lab i)).mat)
    (R : M.Group →* Matrix T T ℂ)
    (hR : ∀ i, R (M.simple i) = (gridDatum (cross D) (fun j => (D j).diagonal) 0 (lab i)).mat)
    (g : M.Group) :
    (R g).trace - (Fintype.card T : ℂ) = (ρ g).trace - 3 := by
  let Q : Matrix (Fin 3) T ℂ := Matrix.of fun x i => (D i).root x
  have single (i : B) :
      ∃ U : Matrix T (Fin 3) ℂ, R (M.simple i) = 1 + U * Q ∧
        ρ (M.simple i) = 1 + Q * U := by
    let u : T → ℂ := Pi.single (lab i) 1
    let f := (D (lab i)).row
    refine ⟨-vecMulVec u f, ?_, ?_⟩
    · rw [hR i, ReflectionData.mat, Matrix.neg_mul, ← sub_eq_add_neg, Matrix.vecMulVec_mul]
      congr 1
      ext x y
      simp [gridDatum, gridEntry, gridPhase_zero, cross, vecMulVec_apply,
        vecMul, dotProduct, Q, u, f]
    · rw [hρ i, ReflectionData.mat, Matrix.mul_neg, ← sub_eq_add_neg, Matrix.mul_vecMulVec]
      congr 1
      ext x y
      simp [vecMulVec_apply, Q, u, f]
  have all (x : M.Group) :
      ∃ U : Matrix T (Fin 3) ℂ, R x = 1 + U * Q ∧ ρ x = 1 + Q * U := by
    induction x using M.toCoxeterSystem.simple_induction_right with
    | one => exact ⟨0, by simp, by simp⟩
    | mul_simple_right x i ih =>
      obtain ⟨U, hU, hU'⟩ := ih
      obtain ⟨V, hV, hV'⟩ := single i
      refine ⟨U + V + U * Q * V, ?_, ?_⟩
      · change R (x * M.simple i) = _
        rw [map_mul, hU, hV]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        abel
      · change ρ (x * M.simple i) = _
        rw [map_mul, hU', hV']
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        abel
  obtain ⟨U, hU, hU'⟩ := all g
  rw [hU, hU', Matrix.trace_add, Matrix.trace_add, Matrix.trace_one, Matrix.trace_one,
    Matrix.trace_mul_comm U Q, Fintype.card_fin]
  norm_num

end FiniteLift
private theorem witnessGram_hermitian (s w z : ℂ) (hs : star s = s) (hw : star w = z) :
    (witnessGram s w z).conjTranspose = witnessGram s w z := by
  have hz : star z = w := by rw [← hw, star_star]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, witnessGram, hs, hw, hz]

private theorem witnessGram_isUnit (v : ℝ) (s w z : ℂ)
    (hlo : 3 < v) (hs : s * s = 2) (hw : w * z = 2) (hz : w + z = (6 - (v : ℂ)) / 2) :
    IsUnit (witnessGram s w z) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_three]
  change (2 : ℂ) * 2 * 2 - 2 * s * s - s * s * 2 + s * s * z +
      w * s * s - w * 2 * z ≠ 0
  have he : (2 : ℂ) * 2 * 2 - 2 * s * s - s * s * 2 + s * s * z +
      w * s * s - w * 2 * z = 2 - (v : ℂ) := by
    calc
      _ = 8 - 4 * (s * s) - 2 * (w * z) + (s * s) * (w + z) := by ring
      _ = _ := by rw [hs, hw, hz]; ring
  rw [he]
  intro h
  have hV : (2 : ℂ) = (v : ℂ) := sub_eq_zero.mp h
  have hr := congrArg Complex.re hV
  norm_num at hr
  linarith

private theorem witness_preserves (s w z : ℂ) (hs : star s = s) (hw : star w = z) (i : Fin 3) :
    (complexDatum s w z i).mat.conjTranspose * witnessGram s w z *
      (complexDatum s w z i).mat = witnessGram s w z := by
  let J := witnessGram s w z
  let D := complexDatum s w z i
  have hJ : J.conjTranspose = J := witnessGram_hermitian s w z hs hw
  have hD : D.mat * D.mat = 1 := by simpa only [pow_two] using D.sq
  have hRoot : (fun x => star (D.root x)) = D.root := by
    ext x
    change star ((Pi.single i (1 : ℂ) : Fin 3 → ℂ) x) = (Pi.single i (1 : ℂ) : Fin 3 → ℂ) x
    by_cases hx : x = i <;> simp [hx]
  have hcol : J *ᵥ D.root = fun x => star (D.row x) := by
    ext x
    change (J *ᵥ Pi.single i 1) x = star (J i x)
    rw [Matrix.mulVec, dotProduct_single_one]
    exact (congrFun₂ hJ x i).symm
  have hrow : (fun x => star (D.root x)) ᵥ* J = D.row := by
    rw [hRoot]
    ext x
    change (Pi.single i 1 ᵥ* J) x = J i x
    rw [Matrix.vecMul, single_dotProduct, one_mul]
  have hconj : (vecMulVec D.root D.row).conjTranspose =
      vecMulVec (fun x => star (D.row x)) (fun x => star (D.root x)) := by
    ext x y
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_mul]
  have hcomm : D.mat.conjTranspose * J = J * D.mat := by
    rw [ReflectionData.mat, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hconj,
      sub_mul, one_mul, mul_sub, mul_one, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, hrow, hcol]
  change D.mat.conjTranspose * J * D.mat = J
  rw [hcomm, Matrix.mul_assoc, hD, Matrix.mul_one]

private theorem rep_preserves (v : ℝ) (s w z : ℂ)
    (hs : s * s = 2) (hw : w * z = 2) (hz : w + z = (6 - (v : ℂ)) / 2)
    (hv : (v : ℂ) ^ 3 - 5 * (v : ℂ) ^ 2 + 6 * (v : ℂ) - 1 = 0)
    (hcs : star s = s) (hcw : star w = z) (g : G47) :
    let J := witnessGram s w z
    let A : Matrix (Fin 3) (Fin 3) ℂ := complexRep v s w z hs hw hz hv g
    A.conjTranspose * J * A = J := by
  let J := witnessGram s w z
  let ρ := (Units.coeHom _).comp (complexRep v s w z hs hw hz hv)
  let H : Submonoid G47 := {
    carrier := {g | (ρ g).conjTranspose * J * ρ g = J}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb
      change (ρ a).conjTranspose * J * ρ a = J at ha
      change (ρ b).conjTranspose * J * ρ b = J at hb
      change (ρ (a * b)).conjTranspose * J * ρ (a * b) = J
      rw [map_mul, Matrix.conjTranspose_mul]
      calc
        _ = (ρ b).conjTranspose * ((ρ a).conjTranspose * J * ρ a) * ρ b := by
          simp only [Matrix.mul_assoc]
        _ = J := by rw [ha, hb] }
  apply submonoid_generators H _ g
  intro i
  change (ρ (PresentedGroup.of i)).conjTranspose * J * ρ (PresentedGroup.of i) = J
  change ((complexRep v s w z hs hw hz hv (PresentedGroup.of i)).val).conjTranspose * J *
    (complexRep v s w z hs hw hz hv (PresentedGroup.of i)).val = J
  simp only [complexRep, PresentedGroup.toGroup.of, complexValue_coe]
  exact witness_preserves s w z hcs hcw i

private theorem pair_trace_real
    (J X Y : Matrix (Fin 3) (Fin 3) ℂ) (hJ : IsUnit J)
    (hx : X.conjTranspose * J * X = J) (hy : Y.conjTranspose * J * Y = J)
    (hsx : X ^ 2 = 1) (hsy : Y ^ 2 = 1) :
    star (X * Y).trace = (X * Y).trace := by
  have hx' : X.conjTranspose * J = J * X := by
    have h := congrArg (· * X) hx
    simpa only [Matrix.mul_assoc, ← pow_two X, hsx, Matrix.mul_one] using h
  have hy' : Y.conjTranspose * J = J * Y := by
    have h := congrArg (· * Y) hy
    simpa only [Matrix.mul_assoc, ← pow_two Y, hsy, Matrix.mul_one] using h
  have h : (X * Y).conjTranspose * J = J * (Y * X) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, hx', ← Matrix.mul_assoc, hy', Matrix.mul_assoc]
  obtain ⟨U, hU⟩ := hJ
  rw [← hU] at h
  have h' : (X * Y).conjTranspose = U.val * (Y * X) * U.inv := by
    have h₂ := congrArg (· * U.inv) h
    simpa only [Matrix.mul_assoc (X * Y).conjTranspose, U.val_inv, Matrix.mul_one] using h₂
  rw [← Matrix.trace_conjTranspose, h', Matrix.trace_mul_comm (U.val * (Y * X)) U.inv,
    ← Matrix.mul_assoc, U.inv_val, Matrix.one_mul, Matrix.trace_mul_comm]
private theorem unique_character (f g : G47 →* ℂˣ)
    (hf : ∃ x, f x ≠ 1) (hg : ∃ x, g x ≠ 1) : f = g := by
  have image (k : G47 →* ℂˣ) (hk : ∃ x, k x ≠ 1) (i : Fin 3) :
      k (PresentedGroup.of i) = -1 := by
    obtain ⟨h01, h12⟩ :=
      hom_generators_eq_of_pair_products_commute k (Commute.all _ _)
    have hh (j : Fin 3) : k (PresentedGroup.of j) = k (PresentedGroup.of 0) := by
      fin_cases j
      · rfl
      · exact h01.symm
      · exact h12.symm.trans h01.symm
    have hn : k (PresentedGroup.of (0 : Fin 3)) ≠ 1 := by
      intro h
      obtain ⟨x, hx⟩ := hk
      apply hx
      exact submonoid_generators (MonoidHom.mker k) (fun j => (hh j).trans h) x
    have hs := (generator_relations k).1
    change k (PresentedGroup.of (0 : Fin 3)) ^ 2 = 1 at hs
    have hs' : ((k (PresentedGroup.of (0 : Fin 3))) : ℂ) ^ 2 = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hs
    have hp := sq_eq_one_iff.mp hs'
    rcases hp with hp | hp
    · exact (hn (Units.ext hp)).elim
    · exact Units.ext (by rw [hh i]; exact hp)
  apply MonoidHom.ext
  intro x
  let H : Submonoid G47 := {
    carrier := {y | f y = g y}
    one_mem' := by simp
    mul_mem' := by
      intro a b ha hb
      change f a = g a at ha
      change f b = g b at hb
      change f (a * b) = g (a * b)
      simp only [map_mul, ha, hb] }
  exact submonoid_generators H (fun i => (image f hf i).trans (image g hg i).symm) x

private theorem even_when_minus_pair {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A ^ 2 = 1) (hneq : A ≠ -1)
    (n : ℕ) (hp : (-A) ^ n = 1) : Even n := by
  have hn : (-A) ^ 2 = 1 := by simpa [neg_sq] using hA
  rcases Nat.even_or_odd n with he | ho
  · exact he
  · obtain ⟨k, hk⟩ := ho
    rw [hk, pow_add, pow_mul, hn, one_pow, one_mul, pow_one] at hp
    exact (hneq (neg_eq_iff_eq_neg.mp hp)).elim

private theorem coxeter_simple_reflections {B : Type} (M : CoxeterMatrix B) (e : G47 ≃* M.Group)
    (ρ : G47 →* (Matrix (Fin 3) (Fin 3) ℂ)ˣ)
    (hdet : ∀ i : Fin 3, (ρ (PresentedGroup.of i)).val.det = -1)
    (htrace : (ρ (PresentedGroup.of (0 : Fin 3))).val.trace = 1) :
    ∀ i : B, ∃ D : ReflectionData ℂ (Fin 3), D.mat = (ρ (e.symm (M.simple i))).val := by
  classical
  let cs := M.toCoxeterSystem
  let Wρ := ρ.comp e.symm.toMonoidHom
  let V := (Units.coeHom _).comp Wρ
  let d := (Units.map Matrix.detMonoidHom).comp Wρ
  have hd : ∃ x, d (e x) ≠ 1 := by
    refine ⟨PresentedGroup.of (0 : Fin 3), ?_⟩
    intro h
    have hh := congrArg Units.val h
    change (ρ (e.symm (e (PresentedGroup.of (0 : Fin 3))))).val.det = (1 : ℂ) at hh
    rw [e.symm_apply_apply, hdet] at hh
    norm_num at hh
  have hB : Nonempty B := by
    by_contra! hb
    have hh : d = 1 := cs.ext_simple (fun i => (hb.false i).elim)
    obtain ⟨x, hx⟩ := hd
    exact hx (by simp [hh])
  let sign := cs.lift (G := ℂˣ) ⟨fun _ => -1, by
    intro i j
    simp⟩
  have hs_nz : ∃ x, (sign.comp e.toMonoidHom) x ≠ 1 := by
    obtain ⟨i⟩ := hB
    refine ⟨e.symm (cs.simple i), ?_⟩
    change sign (e (e.symm (cs.simple i))) ≠ 1
    rw [e.apply_symm_apply, show sign (cs.simple i) = -1 from cs.lift_apply_simple _ _]
    intro hf
    have hh := congrArg Units.val hf
    norm_num at hh
  have heq := unique_character (d.comp e.toMonoidHom) (sign.comp e.toMonoidHom) hd hs_nz
  have hdsimple (i : B) : (V (cs.simple i)).det = -1 := by
    have hh := congrArg (fun h : G47 →* ℂˣ => (h (e.symm (cs.simple i))).val) heq
    change (V (e (e.symm (cs.simple i)))).det =
      (sign (e (e.symm (cs.simple i)))).val at hh
    rw [e.apply_symm_apply] at hh
    rw [show sign (cs.simple i) = -1 from cs.lift_apply_simple _ _] at hh
    exact hh
  have h2 (i : B) : (V (cs.simple i)) ^ 2 = 1 := by
    rw [← map_pow, cs.simple_sq, map_one]
  have hnonscalar : ∃ i : B, V (cs.simple i) ≠ -1 := by
    by_contra! hall
    have hh (x : M.Group) : V x = 1 ∨ V x = -1 := by
      induction x using cs.simple_induction_right with
      | one => exact Or.inl (map_one _)
      | mul_simple_right x i ih =>
        rcases ih with h | h
        · exact Or.inr (by rw [map_mul, h, hall, one_mul])
        · exact Or.inl (by rw [map_mul, h, hall]; simp)
    rcases hh (e (PresentedGroup.of (0 : Fin 3))) with h | h
    all_goals
      have hv := congrArg Matrix.trace h
      change (ρ (e.symm (e (PresentedGroup.of (0 : Fin 3))))).val.trace = _ at hv
      rw [e.symm_apply_apply, htrace] at hv
      norm_num [Matrix.trace_one, Matrix.trace_neg] at hv
  let classify (i : B) : ℂˣ := if V (cs.simple i) = -1 then -1 else 1
  have hclass : M.IsLiftable classify := by
    intro i j
    have hh : ((V (cs.simple i)) * (V (cs.simple j))) ^ M i j = 1 := by
      rw [← map_mul, ← map_pow, cs.simple_mul_simple_pow, map_one]
    by_cases hi : V (cs.simple i) = -1 <;> by_cases hj : V (cs.simple j) = -1
    · simp [classify, hi, hj]
    · rw [hi, neg_mul, one_mul] at hh
      have he := even_when_minus_pair _ (h2 j) hj _ hh
      simp [classify, hi, hj, he.neg_one_pow]
    · rw [hj, mul_neg, mul_one] at hh
      have he := even_when_minus_pair _ (h2 i) hi _ hh
      simp [classify, hi, hj, he.neg_one_pow]
    · simp [classify, hi, hj]
  have hclass_not_scalar (i : B) : V (cs.simple i) ≠ -1 := by
    intro hi
    let g := cs.lift ⟨classify, hclass⟩
    have hgi : g (cs.simple i) = -1 := by
      rw [show g (cs.simple i) = classify i from cs.lift_apply_simple _ _]
      simp [classify, hi]
    have hg_nz : ∃ x, (g.comp e.toMonoidHom) x ≠ 1 := by
      refine ⟨e.symm (cs.simple i), ?_⟩
      change g (e (e.symm (cs.simple i))) ≠ 1
      rw [e.apply_symm_apply, hgi]
      intro he
      have hf := congrArg Units.val he
      norm_num at hf
    obtain ⟨j, hj⟩ := hnonscalar
    have hgj : g (cs.simple j) = 1 := by
      rw [show g (cs.simple j) = classify j from cs.lift_apply_simple _ _]
      simp [classify, hj]
    have h := unique_character (g.comp e.toMonoidHom) (sign.comp e.toMonoidHom) hg_nz hs_nz
    have hf := congrArg (fun k : G47 →* ℂˣ => (k (e.symm (cs.simple j))).val) h
    change (g (e (e.symm (cs.simple j)))).val =
      (sign (e (e.symm (cs.simple j)))).val at hf
    rw [e.apply_symm_apply, hgj,
      show sign (cs.simple j) = -1 from cs.lift_apply_simple _ _] at hf
    norm_num at hf
  intro i
  exact complex_involution_datum _ (h2 i) (hdsimple i) (hclass_not_scalar i)
private theorem real_endpoint {T : Type} [LinearOrder T] [Fintype T]
    {B : Type} (M : CoxeterMatrix B) (lab : B → T)
    (D : T → ReflectionData ℂ (Fin 3))
    (hphase : ∀ i j : T, star (cross D i j * cross D j i) = cross D i j * cross D j i)
    (R : M.Group →* Matrix T T ℂ)
    (hR : ∀ i, R (M.simple i) =
      (gridDatum (cross D) (fun j => (D j).diagonal) 1 (lab i)).mat) :
    ∃ S : M.Group →* Matrix T T ℝ, ∀ x, (S x).map Complex.ofReal = R x := by
  let cs := M.toCoxeterSystem
  have hs (x : M.Group) : (R x).map (starRingEnd ℂ) = R x := by
    induction x using cs.simple_induction_right with
    | one => simp
    | mul_simple_right x i ih =>
      rw [map_mul, Matrix.map_mul, ih]
      congr 1
      rw [show R (cs.simple i) = _ from hR i]
      ext u v
      have hp := grid_real (cross D) (fun j => (D j).diagonal) hphase (lab i) v
      simp only [ReflectionData.mat, Matrix.map_apply, Matrix.sub_apply, Matrix.vecMulVec_apply]
      change star ((1 : Matrix T T ℂ) u v - (Pi.single (lab i) (1 : ℂ) : T → ℂ) u * gridEntry (cross D) 1 (lab i) v) = _
      rw [star_sub, star_mul, hp]
      by_cases h₁ : u = v <;> by_cases h₂ : u = lab i <;>
        simp [gridDatum, Matrix.one_apply, Pi.single_apply, h₁, h₂]
  let F (x : M.Group) := (R x).map Complex.re
  have hF (x : M.Group) : (F x).map Complex.ofReal = R x := by
    ext i j
    have hh := congrFun₂ (hs x) i j
    change star (R x i j) = R x i j at hh
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp hh
    change ((R x i j).re : ℂ) = R x i j
    rw [hr, Complex.ofReal_re]
  have inj : Function.Injective (fun A : Matrix T T ℝ => A.map Complex.ofReal) := by
    intro A B h
    ext i j
    exact Complex.ofReal_injective (congrFun₂ h i j)
  let S : M.Group →* Matrix T T ℝ := {
    toFun := F
    map_one' := by
      apply inj
      change (F 1).map Complex.ofReal = (1 : Matrix T T ℝ).map Complex.ofReal
      rw [hF, map_one]
      symm
      exact Matrix.map_one Complex.ofReal (by simp) (by simp)
    map_mul' := by
      intro x y
      apply inj
      change (F (x * y)).map Complex.ofReal = (F x * F y).map Complex.ofReal
      rw [hF, map_mul, show (F x * F y).map Complex.ofReal =
        (F x).map Complex.ofReal * (F y).map Complex.ofReal from Matrix.map_mul (f := Complex.ofRealHom),
        hF, hF] }
  exact ⟨S, hF⟩

set_option maxHeartbeats 2000000 in
private theorem no_coxeter_equiv {B : Type} (M : CoxeterMatrix B) (e : G47 ≃* M.Group) : False := by
  classical
  obtain ⟨v, s, w, z, hlo, hhi, hs, hw, hz, hv, hcs, hcw⟩ := exists_complex_coefficients
  let ρ := complexRep v s w z hs hw hz hv
  let W := (Units.coeHom _).comp (ρ.comp e.symm.toMonoidHom)
  let cs := M.toCoxeterSystem
  let a0 (i : Fin 3) : G47 := PresentedGroup.of i
  have hgen (i : Fin 3) : (ρ (a0 i)).val = (complexDatum s w z i).mat := by
    simp only [ρ, a0, complexRep, PresentedGroup.toGroup.of, complexValue_coe]
  have hW (i : Fin 3) : W (e (a0 i)) = (complexDatum s w z i).mat := by
    change (ρ (e.symm (e (a0 i)))).val = _
    rw [e.symm_apply_apply, hgen]
  have hdet (i : Fin 3) : (ρ (a0 i)).val.det = -1 := by rw [hgen, witness_det]
  have htrace : (ρ (a0 0)).val.trace = 1 := by
    rw [hgen, ReflectionData.trace_mat]
    norm_num
  let T := Set.range (fun i => W (M.simple i))
  let lab (i : B) : T := ⟨W (M.simple i), ⟨i, rfl⟩⟩
  have hl : Function.Surjective lab := by
    rintro ⟨x, ⟨i, rfl⟩⟩
    exact ⟨i, rfl⟩
  have hD0 (t : T) : ∃ D : ReflectionData ℂ (Fin 3), D.mat = t.val := by
    obtain ⟨i, hi⟩ := hl t
    subst t
    exact coxeter_simple_reflections M e ρ hdet htrace i
  choose D hD using hD0
  have hinj : Function.Injective fun t => (D t).mat := by
    intro a b h
    exact Subtype.ext ((hD a).symm.trans (h.trans (hD b)))
  have hrel : M.IsLiftable fun i => (D (lab i)).mat := by
    intro i j
    change ((D (lab i)).mat * (D (lab j)).mat) ^ M i j = 1
    rw [hD, hD]
    change (W (cs.simple i) * W (cs.simple j)) ^ M i j = 1
    rw [← map_mul, ← map_pow, cs.simple_mul_simple_pow, map_one]
  let : Finite T := lifted_images_finite M e lab hl D hinj hrel
  let : Fintype T := Fintype.ofFinite T
  let orderT : LinearOrder T := LinearOrder.lift' (Fintype.equivFin T) (Fintype.equivFin T).injective
  let : DecidableEq T := orderT.toDecidableEq
  let J := witnessGram s w z
  have hJ : IsUnit J := witnessGram_isUnit v s w z hlo hs hw hz
  have hpres (i : T) : (D i).mat.conjTranspose * J * (D i).mat = J := by
    obtain ⟨j, hj⟩ := hl i
    rw [← hj, hD]
    exact rep_preserves v s w z hs hw hz hv hcs hcw (e.symm (M.simple j))
  have hphase (i j : T) : star (cross D i j * cross D j i) = cross D i j * cross D j i := by
    have hh := pair_trace_real J (D i).mat (D j).mat hJ (hpres i) (hpres j)
      (D i).sq (D j).sq
    rw [ReflectionData.trace_mul] at hh
    change star ((Fintype.card (Fin 3) : ℂ) - 4 + cross D i j * cross D j i) = _ at hh
    simp only [star_add, star_sub, star_natCast, star_ofNat] at hh
    exact add_left_cancel hh
  let R (t : ℝ) := cs.lift ⟨fun i =>
    (gridDatum (cross D) (fun j => (D j).diagonal) t (lab i)).mat,
    grid_liftable M lab D hinj hrel t⟩
  have hR (t : ℝ) (i : B) :
      R t (cs.simple i) = (gridDatum (cross D) (fun j => (D j).diagonal) t (lab i)).mat :=
    cs.lift_apply_simple _ _
  have hcont (x : M.Group) : Continuous (fun t : ℝ => R t x) := by
    induction x using cs.simple_induction_right with
    | one => simpa only [map_one] using (continuous_const : Continuous (fun _ : ℝ => (1 : Matrix T T ℂ)))
    | mul_simple_right x i ih =>
      convert ih.mul (grid_simple_continuous (cross D) (fun j => (D j).diagonal) (lab i)) using 1
      funext t
      change R t (x * cs.simple i) = R t x * _
      rw [map_mul, hR]
  obtain ⟨S, hS⟩ := real_endpoint M lab D hphase (R 1) (hR 1)
  let V := S.comp e.toMonoidHom
  have hT (g : G47) (m : ℕ) (hm : m ≠ 0) (hg : g ^ m = 1) :
      ((V g).trace : ℂ) = (Fintype.card T : ℂ) + (W (e g)).trace - 3 := by
    have ht := continuous_finite_order_trace_const (fun t => R t (e g)) hm
      (hcont _).continuousOn (fun t _ => by rw [← map_pow, ← map_pow, hg, map_one, map_one])
    have hi := trace_initial_lift M lab D W (fun i => (hD (lab i)).symm) (R 0) (hR 0) (e g)
    have hmap : ((V g).trace : ℂ) = (R 1 (e g)).trace := by
      change ((S (e g)).trace : ℂ) = _
      rw [← hS]
      exact AddMonoidHom.map_trace Complex.ofRealHom.toAddMonoidHom _
    rw [hmap, ← ht]
    linear_combination hi
  obtain ⟨ha, hb, hc, hab, hbc, hca, hacbc, _, _⟩ := generator_relations (MonoidHom.id G47)
  obtain ⟨pab, pbc, pca, pacbc, _, _⟩ := witness_params v s w z hs hw hz
  have hsquare (i : Fin 3) : (V (a0 i)) ^ 2 = 1 := by
    have hr : (a0 i) ^ 2 = 1 := by
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    rw [← map_pow, hr, map_one]
  have re2 : (2 : ℂ).re = (2 : ℝ) := rfl
  have re3 : (3 : ℂ).re = (3 : ℝ) := rfl
  have re4 : (4 : ℂ).re = (4 : ℝ) := rfl
  have n3 : ((3 : ℕ) : ℝ) = (3 : ℝ) := rfl
  have hsingle (i : Fin 3) : (V (a0 i)).trace = (Fintype.card T : ℝ) - 2 := by
    have hr : (a0 i) ^ 2 = 1 := by
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    have h := hT (a0 i) 2 (by decide) hr
    rw [hW, ReflectionData.trace_mat] at h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.natCast_re,
      re2, re3, Fintype.card_fin, n3] at h'
    linarith only [h']
  have hpair (i j : Fin 3) (hp : (a0 i * a0 j) ^ 4 = 1)
      (hpar : (complexDatum s w z i).param (complexDatum s w z j) = 2) :
      (V (a0 i) * V (a0 j)).trace = (Fintype.card T : ℝ) - 4 + 2 := by
    have h := hT (a0 i * a0 j) 4 (by decide) hp
    rw [map_mul V, map_mul e, map_mul W, hW, hW, ReflectionData.trace_mul, hpar] at h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.natCast_re,
      re2, re3, re4, Fintype.card_fin, n3] at h'
    linarith only [h']
  have hword :=
    hT (a0 0 * a0 2 * a0 1 * a0 2) 7 (by decide) hacbc
  simp only [map_mul, hW] at hword
  rw [mul_assoc (complexDatum s w z 0).mat, mul_assoc (complexDatum s w z 0).mat,
    ← ReflectionData.conj_mat, ReflectionData.trace_mul, pacbc] at hword
  have hword' : (V (a0 0) * V (a0 2) * V (a0 1) * V (a0 2)).trace =
      (Fintype.card T : ℝ) - 4 + v := by
    have h := congrArg Complex.re hword
    simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.natCast_re,
      re3, re4, Fintype.card_fin, n3] at h
    linarith only [h]
  exact real_matrices_impossible _ _ _ v hlo hhi
    (hsquare 0) (hsquare 1) (hsquare 2) (hsingle 0) (hsingle 1) (hsingle 2)
    (hpair 0 1 hab pab) (hpair 1 2 hbc pbc) (hpair 2 0 hca pca) hword'
end OMA.Group47

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455911.main) := by
  rintro ⟨B, M, ⟨e⟩⟩
  exact OMA.Group47.no_coxeter_equiv M e