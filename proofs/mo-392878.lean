import OMAStatements.S_mo_392878
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Problem: Hurwitz–Radon problem for Q^n
-- Upstream: formal-conjectures statements/mo-392878.lean:0 (declaration OMA.S_mo_392878.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

private def J6 : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 5) then -1
    else if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 2) ∨ (i = 5 ∧ j = 4) then 1
    else 0

private lemma J6_orth : J6.transpose * J6 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J6, Matrix.mul_apply]

private lemma J6_sq : J6 * J6 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J6, Matrix.mul_apply]

private lemma no_two_anticomm (X Y : Matrix (Fin 6) (Fin 6) ℚ)
    (hX : X * X = -1) (hY : Y * Y = -1) (hXY : X * Y + Y * X = 0) : False := by
  let Z : Matrix (Fin 6) (Fin 6) ℚ := X * Y
  have hYX : Y * X = -Z := eq_neg_of_add_eq_zero_right hXY
  have hZ2 : Z * Z = -1 := by
    calc Z * Z = X * (Y * X) * Y := by simp [Z, Matrix.mul_assoc]
      _ = X * (-(X * Y)) * Y := by rw [hYX]
      _ = -((X * X) * (Y * Y)) := by simp [Matrix.mul_assoc]
      _ = -((-1) * (-1)) := by rw [hX, hY]
      _ = -1 := by simp
  have hXZ : X * Z = -Y := by
    calc X * Z = (X * X) * Y := by simp [Z, Matrix.mul_assoc]
      _ = (-1) * Y := by rw [hX]
      _ = -Y := by simp
  have hZX : Z * X = Y := by
    calc Z * X = X * (Y * X) := by simp [Z, Matrix.mul_assoc]
      _ = X * (-(X * Y)) := by rw [hYX]
      _ = -((X * X) * Y) := by simp [Matrix.mul_assoc]
      _ = -((-1) * Y) := by rw [hX]
      _ = Y := by simp
  have hYZ : Y * Z = X := by
    calc Y * Z = (Y * X) * Y := by simp [Z, Matrix.mul_assoc]
      _ = (-(X * Y)) * Y := by rw [hYX]
      _ = -(X * (Y * Y)) := by simp [Matrix.mul_assoc]
      _ = -(X * (-1)) := by rw [hY]
      _ = X := by simp
  have hZY : Z * Y = -X := by
    calc Z * Y = X * (Y * Y) := by simp [Z, Matrix.mul_assoc]
      _ = X * (-1) := by rw [hY]
      _ = -X := by simp
  let Q : ℚ → ℚ → ℚ → ℚ → Matrix (Fin 6) (Fin 6) ℚ :=
    fun a b c d => a • (1 : Matrix (Fin 6) (Fin 6) ℚ) + b • X + c • Y + d • Z
  have hQmul : ∀ a1 b1 c1 d1 a2 b2 c2 d2 : ℚ,
      Q a1 b1 c1 d1 * Q a2 b2 c2 d2 =
        Q (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2)
          (a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2)
          (a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2)
          (a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2) := by
    intro a1 b1 c1 d1 a2 b2 c2 d2
    have hXY' : X * Y = Z := rfl
    simp only [Q, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, hX, hY, hZ2, hXY', hYX, hXZ, hZX, hYZ, hZY, smul_neg]
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  have hQconj : ∀ a b c d : ℚ,
      Q a (-b) (-c) (-d) * Q a b c d =
        (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • (1 : Matrix (Fin 6) (Fin 6) ℚ) := by
    intro a b c d
    rw [hQmul]
    ext p q
    simp only [Q, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  let v1 : Fin 6 → ℚ := Pi.single 0 1
  let f : Fin 4 → (Fin 6 → ℚ) := fun k =>
    match k with
    | ⟨0, _⟩ => v1
    | ⟨1, _⟩ => X.mulVec v1
    | ⟨2, _⟩ => Y.mulVec v1
    | ⟨3, _⟩ => Z.mulVec v1
  let W1 : Submodule ℚ (Fin 6 → ℚ) := Submodule.span ℚ (Set.range f)
  have hQ_mem : ∀ a b c d : ℚ, (Q a b c d).mulVec v1 ∈ W1 := by
    intro a b c d
    have h0 : v1 ∈ W1 := Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
    have h1 : X.mulVec v1 ∈ W1 := Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩
    have h2 : Y.mulVec v1 ∈ W1 := Submodule.subset_span ⟨⟨2, by omega⟩, rfl⟩
    have h3 : Z.mulVec v1 ∈ W1 := Submodule.subset_span ⟨⟨3, by omega⟩, rfl⟩
    have hEq : (Q a b c d).mulVec v1 =
        a • v1 + b • (X.mulVec v1) + c • (Y.mulVec v1) + d • (Z.mulVec v1) := by
      simp only [Q, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hEq]
    exact W1.add_mem (W1.add_mem (W1.add_mem (W1.smul_mem a h0) (W1.smul_mem b h1))
      (W1.smul_mem c h2)) (W1.smul_mem d h3)
  have hv2_exists : ∃ v2 : Fin 6 → ℚ, v2 ∉ W1 := by
    by_contra hAll
    push Not at hAll
    have hWtop : W1 = ⊤ := Submodule.eq_top_iff'.mpr hAll
    have hle : Module.finrank ℚ W1 ≤ (Set.range f).toFinset.card :=
      finrank_span_le_card (Set.range f)
    have hcard : (Set.range f).toFinset.card ≤ 4 := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    have hfr : Module.finrank ℚ W1 = 6 := by
      rw [hWtop]
      have htop : Module.finrank ℚ (⊤ : Submodule ℚ (Fin 6 → ℚ)) = Module.finrank ℚ (Fin 6 → ℚ) :=
        LinearEquiv.finrank_eq Submodule.topEquiv
      rw [htop, Module.finrank_pi, Fintype.card_fin]
    omega
  rcases hv2_exists with ⟨v2, hv2⟩
  let u : Fin 8 → (Fin 6 → ℚ) := fun k =>
    match k with
    | ⟨0, _⟩ => v1
    | ⟨1, _⟩ => X.mulVec v1
    | ⟨2, _⟩ => Y.mulVec v1
    | ⟨3, _⟩ => Z.mulVec v1
    | ⟨4, _⟩ => v2
    | ⟨5, _⟩ => X.mulVec v2
    | ⟨6, _⟩ => Y.mulVec v2
    | ⟨7, _⟩ => Z.mulVec v2
  have hu_lin : LinearIndependent ℚ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (Q (g 0) (g 1) (g 2) (g 3)).mulVec v1 +
        (Q (g 4) (g 5) (g 6) (g 7)).mulVec v2 = 0 := by
      have h8 : ∑ i : Fin 8, g i • u i =
          (g 0 • v1 + g 1 • X.mulVec v1 + g 2 • Y.mulVec v1 + g 3 • Z.mulVec v1) +
          (g 4 • v2 + g 5 • X.mulVec v2 + g 6 • Y.mulVec v2 + g 7 • Z.mulVec v2) := by
        simp only [Fin.sum_univ_eight, u]
        abel
      rw [← hg, h8]
      simp only [Q, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    set s2 : ℚ := g 4 ^ 2 + g 5 ^ 2 + g 6 ^ 2 + g 7 ^ 2
    by_cases hs2 : s2 = 0
    · have hs2' : g 4 ^ 2 + g 5 ^ 2 + g 6 ^ 2 + g 7 ^ 2 = 0 := hs2
      have hg4 : g 4 = 0 := by nlinarith [sq_nonneg (g 4), sq_nonneg (g 5), sq_nonneg (g 6), sq_nonneg (g 7)]
      have hg5 : g 5 = 0 := by nlinarith [sq_nonneg (g 4), sq_nonneg (g 5), sq_nonneg (g 6), sq_nonneg (g 7)]
      have hg6 : g 6 = 0 := by nlinarith [sq_nonneg (g 4), sq_nonneg (g 5), sq_nonneg (g 6), sq_nonneg (g 7)]
      have hg7 : g 7 = 0 := by nlinarith [sq_nonneg (g 4), sq_nonneg (g 5), sq_nonneg (g 6), sq_nonneg (g 7)]
      have hQ1 : (Q (g 0) (g 1) (g 2) (g 3)).mulVec v1 = 0 := by
        have hQ2zero : Q (g 4) (g 5) (g 6) (g 7) = 0 := by
          simp [Q, hg4, hg5, hg6, hg7]
        simpa [hQ2zero] using hsum
      have hmul := congrArg (Q (g 0) (-g 1) (-g 2) (-g 3)).mulVec hQ1
      rw [Matrix.mulVec_mulVec, hQconj, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      have h0 := congrFun hmul 0
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v1, Pi.single_eq_same, mul_one] at h0
      have hg0 : g 0 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2), sq_nonneg (g 3)]
      have hg1 : g 1 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2), sq_nonneg (g 3)]
      have hg2 : g 2 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2), sq_nonneg (g 3)]
      have hg3 : g 3 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2), sq_nonneg (g 3)]
      intro i
      fin_cases i <;> assumption
    · exfalso
      have hmul := congrArg (Q (g 4) (-g 5) (-g 6) (-g 7)).mulVec hsum
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hQmul, hQconj, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      set a' := g 4 * g 0 - -g 5 * g 1 - -g 6 * g 2 - -g 7 * g 3
      set b' := g 4 * g 1 + -g 5 * g 0 + -g 6 * g 3 - -g 7 * g 2
      set c' := g 4 * g 2 - -g 5 * g 3 + -g 6 * g 0 + -g 7 * g 1
      set d' := g 4 * g 3 + -g 5 * g 2 - -g 6 * g 1 + -g 7 * g 0
      have hv2eq : v2 = (-s2⁻¹) • ((Q a' b' c' d').mulVec v1) := by
        have h1 : s2 • v2 = -((Q a' b' c' d').mulVec v1) := eq_neg_of_add_eq_zero_right hmul
        have h2 := congrArg (s2⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hs2, one_smul, smul_neg, ← neg_smul] at h2
        exact h2
      have hv2mem : v2 ∈ W1 := by
        rw [hv2eq]
        exact W1.smul_mem (-s2⁻¹) (hQ_mem a' b' c' d')
      exact hv2 hv2mem
  have hle8 : Fintype.card (Fin 8) ≤ Module.finrank ℚ (Fin 6 → ℚ) :=
    hu_lin.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hle8
  omega

theorem OMA.solution : type_of% @OMA.S_mo_392878.main := by
  constructor
  · refine ⟨fun _ => J6, ?_, ?_, ?_⟩
    · intro _; exact J6_orth
    · intro _; exact J6_sq
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  · intro m hm
    by_contra hgt
    have hm2 : 2 ≤ m := by omega
    rcases hm with ⟨A, _, hsq, hanti⟩
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
      simp [Fin.ext_iff]
    exact no_two_anticomm (A ⟨0, by omega⟩) (A ⟨1, by omega⟩)
      (hsq ⟨0, by omega⟩) (hsq ⟨1, by omega⟩) (hanti ⟨0, by omega⟩ ⟨1, by omega⟩ h01)
