import OMAStatements.S_mo_486673

open Matrix
open scoped MatrixOrder

namespace OMA.S_mo_486673

private theorem laplacian_posSemidef {n : ℕ} {A : Mat n} (hA : Laplacian A) :
    A.PosSemidef := by
  obtain ⟨hs, _, hoff, hrow⟩ := hA
  have hsym (i j : Fin n) : A i j = A j i := by
    simpa only [transpose_apply] using congrFun (congrFun hs j) i
  apply PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hs)
  intro x
  -- Zero row sums and symmetry reduce the quadratic form to weighted squares.
  have hleft : (∑ i, ∑ j, A i j * x i ^ 2) = 0 := by
    simp_rw [← Finset.sum_mul, hrow, zero_mul, Finset.sum_const_zero]
  have hright : (∑ i, ∑ j, A i j * x j ^ 2) = 0 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, ∑ i, A j i * x j ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [hsym i j]
      _ = 0 := by simp_rw [← Finset.sum_mul, hrow, zero_mul, Finset.sum_const_zero]
  have hweighted : 0 ≤ ∑ i, ∑ j, -A i j * (x i - x j) ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    by_cases hij : i = j
    · subst j
      simp
    · exact mul_nonneg (neg_nonneg.mpr (hoff i j hij)) (sq_nonneg _)
  have hexpand : (∑ i, ∑ j, -A i j * (x i - x j) ^ 2) =
      2 * (∑ i, ∑ j, x i * (A i j * x j)) := by
    calc
      _ = ∑ i, ∑ j, (2 * (x i * (A i j * x j)) - A i j * x i ^ 2 -
          A i j * x j ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hleft, hright, sub_zero]
  rw [hexpand] at hweighted
  simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
  linarith

private theorem gram_regularization {m n : ℕ} (H : Mat n)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    let B := X.transpose * X
    let A := H.transpose * H
    let Y := (1 + B * A)⁻¹ * B
    IsUnit (1 + B * A) ∧ Y.PosSemidef ∧ (1 - H * Y * H.transpose).PosDef := by
  let B := X.transpose * X
  let A := H.transpose * H
  let Z := H * X.transpose
  let C := 1 + Z.transpose * Z
  let D := 1 + Z * Z.transpose
  have hZ : Z.transpose = X * H.transpose := by
    simp [Z, transpose_mul]
  have hC : C.PosDef := PosDef.one.add_posSemidef (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Z)
  have hD : D.PosDef := PosDef.one.add_posSemidef (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose Z)
  have hCt := (isUnit_iff_isUnit_det C).mp hC.isUnit
  have hDt := (isUnit_iff_isUnit_det D).mp hD.isUnit
  -- Transfer invertibility from the positive definite Gram perturbation.
  have hE : IsUnit (1 + B * A) := by
    apply (isUnit_iff_isUnit_det _).mpr
    rw [show B * A = (X.transpose : Matrix (Fin n) (Fin m) ℝ) * (Z.transpose * H) by
      simp only [B, A, hZ, Matrix.mul_assoc], det_one_add_mul_comm]
    simpa only [C, Z, ← Matrix.mul_assoc] using hCt
  have hEC : (1 + B * A) * X.transpose = X.transpose * C := by
    simp only [C, hZ, Z, B, A, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  let W := X.transpose * C⁻¹ * X
  have hW : (1 + B * A)⁻¹ * B = W := by
    have hEW : (1 + B * A) * W = B := by
      calc
        (1 + B * A) * W = (((1 + B * A) * X.transpose) * C⁻¹) * X := by
          simp only [W, Matrix.mul_assoc]
        _ = B := by
          rw [hEC, Matrix.mul_assoc X.transpose C C⁻¹, mul_nonsing_inv _ hCt, Matrix.mul_one]
    calc
      (1 + B * A)⁻¹ * B = (1 + B * A)⁻¹ * ((1 + B * A) * W) := by rw [hEW]
      _ = W := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hE), Matrix.one_mul]
  have hDZ : D * Z = Z * C := by
    simp only [D, C, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  -- The remaining positive definite matrix is the inverse of D.
  have hQ : 1 - H * W * H.transpose = D⁻¹ := by
    have hform : H * W * H.transpose = Z * C⁻¹ * Z.transpose := by
      simp only [W, hZ, Z, Matrix.mul_assoc]
    rw [hform]
    have hDZinv : D * (Z * C⁻¹ * Z.transpose) = Z * Z.transpose := by
      calc
        _ = ((D * Z) * C⁻¹) * Z.transpose := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hDZ, Matrix.mul_assoc Z C C⁻¹, mul_nonsing_inv _ hCt, Matrix.mul_one]
    have hprod : D * (1 - Z * C⁻¹ * Z.transpose) = 1 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hDZinv]
      simp [D]
    calc
      1 - Z * C⁻¹ * Z.transpose = D⁻¹ * (D * (1 - Z * C⁻¹ * Z.transpose)) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hDt, Matrix.one_mul]
      _ = D⁻¹ := by rw [hprod, Matrix.mul_one]
  dsimp only
  change IsUnit (1 + B * A) ∧ _ ∧ _
  rw [hW, hQ]
  exact ⟨hE, by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hC.inv.posSemidef.conjTranspose_mul_mul_same X, hD.inv⟩

private theorem generate_mul {n : ℕ} (H Y : Mat n)
    (h : (1 - H * Y * H.transpose).PosDef) :
    (1 + generate H Y * (H.transpose * H)) * Y = generate H Y := by
  let D := 1 - H * Y * H.transpose
  have hD : D⁻¹ * D = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det D).mp h.isUnit)
  apply sub_eq_zero.mp
  change (1 + generate H Y * (H.transpose * H)) * Y - generate H Y = 0
  calc
    _ = Y * H.transpose * (1 - D⁻¹ * D) * H * Y := by
      unfold generate
      dsimp only [D]
      noncomm_ring
    _ = 0 := by rw [hD, sub_self, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]

end OMA.S_mo_486673

open OMA.S_mo_486673

theorem OMA.solution : type_of% @OMA.S_mo_486673.main := by
  intro n A hA
  obtain ⟨H, hH⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (laplacian_posSemidef hA).nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hH
  refine ⟨H, hH.symm, ?_⟩
  subst A
  intro m X
  dsimp only
  let B := X.transpose * X
  let E := 1 + B * (H.transpose * H)
  let W := E⁻¹ * B
  change diagonalMax W ↔ ∃ Y : Mat n, Y.PosSemidef ∧
      (1 - H * Y * H.transpose).PosDef ∧ diagonalMax Y ∧ generate H Y = B
  obtain ⟨hE, hW, hP⟩ := gram_regularization H X
  have hEt : IsUnit E.det := (isUnit_iff_isUnit_det E).mp hE
  have unique (Y : Mat n) (hY : (1 - H * Y * H.transpose).PosDef)
      (hB : generate H Y = B) : Y = W := by
    have heq := generate_mul H Y hY
    rw [hB] at heq
    change E * Y = B at heq
    change Y = E⁻¹ * B
    rw [← heq, ← Matrix.mul_assoc, nonsing_inv_mul _ hEt, Matrix.one_mul]
  constructor
  · intro hd
    refine ⟨W, hW, hP, hd, ?_⟩
    let A := H.transpose * H
    let G := generate H W
    have hG : G * (1 - A * W) = W := by
      have he := generate_mul H W hP
      change (1 + G * A) * W = G at he
      calc
        G * (1 - A * W) = G - ((1 + G * A) * W - W) := by noncomm_ring
        _ = W := by rw [he]; abel
    have hWB : W * (1 + A * B) = B := by
      have hpush : B * (1 + A * B) = E * B := by dsimp only [E, A]; noncomm_ring
      change (E⁻¹ * B) * (1 + A * B) = B
      rw [Matrix.mul_assoc, hpush, ← Matrix.mul_assoc, nonsing_inv_mul _ hEt, Matrix.one_mul]
    have hinv : (1 - A * W) * (1 + A * B) = 1 := by
      calc
        _ = 1 + A * (B - W * (1 + A * B)) := by noncomm_ring
        _ = _ := by rw [hWB, sub_self, Matrix.mul_zero, add_zero]
    calc
      G = G * ((1 - A * W) * (1 + A * B)) := by rw [hinv, Matrix.mul_one]
      _ = B := by rw [← Matrix.mul_assoc, hG, hWB]
  · rintro ⟨Y, _, hY, hd, hB⟩
    rwa [unique Y hY hB] at hd
