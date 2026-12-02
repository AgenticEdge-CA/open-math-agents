import OMAStatements.S_mo_364731

open Matrix MeasureTheory
open scoped BigOperators

namespace OMA.FreyKernel

variable {n : ℕ}

private lemma quadratic (K : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    star c ⬝ᵥ (K *ᵥ c) = ∑ i, ∑ j, c i * c j * K i j := by
  simp [dotProduct, mulVec, Finset.mul_sum, mul_comm, mul_left_comm]

private lemma cauchy (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    (of fun i j ↦ (x i + x j)⁻¹).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun c ↦ ?_⟩
  · ext i j
    simp [add_comm]
  rw [quadratic]
  let f (i j : Fin n) (t : ℝ) := c i * c j * Real.exp (-(x i + x j) * t)
  have hn (i j) : -(x i + x j) < 0 := neg_lt_zero.mpr (add_pos (hx i) (hx j))
  have hi (i j) : IntegrableOn (f i j) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (hn i j) 0).const_mul _
  have he (i j) : ∫ t in Set.Ioi 0, f i j t = c i * c j * (x i + x j)⁻¹ := by
    dsimp only [f]
    rw [integral_const_mul, integral_exp_mul_Ioi (hn i j)]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  calc
    0 ≤ ∫ t in Set.Ioi 0, ∑ i, ∑ j, f i j t := by
      apply integral_nonneg
      intro t
      apply le_of_le_of_eq (sq_nonneg (∑ i, c i * Real.exp (-x i * t)))
      simp only [sq, Finset.sum_mul, Finset.mul_sum, f]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show -(x i + x j) * t = -x i * t + -x j * t by ring, Real.exp_add]
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j))]
      simp_rw [integral_finsetSum _ (fun j _ ↦ hi _ j), he, of_apply]

private lemma geom (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef)
    (h : ∀ i j, |K i j| < 1) :
    (of fun i j ↦ (1 - K i j)⁻¹).PosSemidef := by
  have hp (k : ℕ) : (of fun i j ↦ K i j ^ k).PosSemidef := by
    induction k with
    | zero =>
      simpa [vecMulVec] using posSemidef_vecMulVec_self_star (fun _ : Fin n ↦ (1 : ℝ))
    | succ k ih =>
      simpa only [Matrix.hadamard, of_apply, pow_succ] using ih.hadamard hK
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun c ↦ ?_⟩
  · ext i j
    have hs := hK.isHermitian.apply i j
    simpa using congrArg (fun z : ℝ ↦ (1 - z)⁻¹) hs
  rw [quadratic]
  have hs : HasSum (fun k : ℕ ↦ ∑ i, ∑ j, c i * c j * K i j ^ k)
      (∑ i, ∑ j, c i * c j * (1 - K i j)⁻¹) :=
    hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦
      (hasSum_geometric_of_abs_lt_one (h i j)).mul_left _
  apply hs.nonneg
  intro k
  simpa only [quadratic, of_apply] using (hp k).dotProduct_mulVec_nonneg c

end OMA.FreyKernel

open OMA.FreyKernel

theorem OMA.solution : type_of% @OMA.S_mo_364731.main := by
  intro n a c ha
  let x (i : Fin n) : ℝ := a i
  have hx (i) : 0 < x i := by
    dsimp [x]
    exact_mod_cast ha i
  let Q := of fun i j ↦ x i * x j / (x i + x j) ^ 2
  have hC := cauchy x hx
  have hQ : Q.PosSemidef := by
    let C := of fun i j ↦ (x i + x j)⁻¹
    have heq : Q = (vecMulVec x (star x)).hadamard (C.hadamard C) := by
      ext i j
      simp [Q, C, vecMulVec, div_eq_mul_inv, sq, mul_assoc]
    rw [heq]
    exact (posSemidef_vecMulVec_self_star x).hadamard (hC.hadamard hC)
  have hsmall (i j) : |Q i j| < 1 := by
    change |x i * x j / (x i + x j) ^ 2| < 1
    have hi := hx i
    have hj := hx j
    rw [abs_of_pos (by positivity), div_lt_one (by positivity)]
    nlinarith [mul_pos (hx i) (hx j), sq_nonneg (x i), sq_nonneg (x j)]
  have hG := geom Q hQ hsmall
  have hK := (hQ.hadamard hQ).hadamard ((hG.hadamard hG).hadamard hG)
  have hform := hK.dotProduct_mulVec_nonneg (fun i ↦ c i / 16)
  rw [quadratic] at hform
  apply le_of_le_of_eq hform
  symm
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hsum : 0 < x i + x j := add_pos (hx i) (hx j)
  have hi := hx i
  have hj := hx j
  have hden : 0 < x i ^ 2 + x i * x j + x j ^ 2 := by positivity
  change c i * c j * (x i ^ 2 * x j ^ 2 * (x i + x j) ^ 2 /
    (16 ^ 2 * (x i ^ 2 + x i * x j + x j ^ 2) ^ 3)) =
    c i / 16 * (c j / 16) * ((Q i j * Q i j) *
      (((1 - Q i j)⁻¹ * (1 - Q i j)⁻¹) * (1 - Q i j)⁻¹))
  have hid : (1 - Q i j)⁻¹ = (x i + x j) ^ 2 / (x i ^ 2 + x i * x j + x j ^ 2) := by
    change (1 - x i * x j / (x i + x j) ^ 2)⁻¹ = _
    rw [one_sub_div (pow_ne_zero _ hsum.ne'), inv_div]
    congr 1
    ring
  rw [hid]
  simp only [Q, of_apply]
  field_simp
