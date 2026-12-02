import OMAStatements.S_mo_335769

-- Problem: Can the corollary of the Ihara–Bass formula be extended to $ u^2 = 1 $?
-- Upstream: formal-conjectures statements/mo-335769.lean:0 (declaration OMA.S_mo_335769.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Matrix Polynomial
open OMA.S_mo_335769

/-! At `u = 1` or `u = -1` the factor `(1 - X^2)` has a simple root, so
    `(1 - X^2)^n` contributes exactly `n` to the root multiplicity at `u`. -/
private theorem rm_pow_one_minus_sq (n : ℕ) (u : ℝ) (hu : u = 1 ∨ u = -1)
    (f : ℝ[X]) (hf : f ≠ 0) :
    rootMultiplicity u ((1 - X ^ 2 : ℝ[X]) ^ n * f) = n + rootMultiplicity u f := by
  rcases hu with (rfl | rfl)
  · have hfac : (1 - X ^ 2 : ℝ[X]) = (1 + X) * -(X - C 1) := by rw [C_1]; ring
    have hneg : (-(X - C (1 : ℝ))) ^ n = (-1 : ℝ[X]) ^ n * (X - C 1) ^ n := by
      rw [neg_eq_neg_one_mul, mul_pow]
    have hunit : ¬IsRoot ((1 + X : ℝ[X]) ^ n * (-1 : ℝ[X]) ^ n) 1 := by
      simp [IsRoot, Polynomial.eval_mul, Polynomial.eval_pow]
    have hne1 : ((1 + X : ℝ[X]) ^ n * (-1 : ℝ[X]) ^ n) ≠ 0 := fun h0 => by
      apply hunit; simp [h0]
    have hne2 : (X - C (1 : ℝ)) ^ n * f ≠ 0 :=
      mul_ne_zero (pow_ne_zero n (X_sub_C_ne_zero 1)) hf
    have hrm0 : rootMultiplicity 1 ((1 + X : ℝ[X]) ^ n * (-1 : ℝ[X]) ^ n) = 0 :=
      rootMultiplicity_eq_zero hunit
    rw [hfac, mul_pow, hneg]
    have heq : (1 + X : ℝ[X]) ^ n * ((-1 : ℝ[X]) ^ n * (X - C 1) ^ n) * f =
        ((1 + X : ℝ[X]) ^ n * (-1 : ℝ[X]) ^ n) * ((X - C 1) ^ n * f) := by ring
    rw [heq, rootMultiplicity_mul (mul_ne_zero hne1 hne2), hrm0, zero_add,
        mul_comm ((X - C (1 : ℝ)) ^ n) f, rootMultiplicity_mul_X_sub_C_pow hf, add_comm]
  · have hfac : (1 - X ^ 2 : ℝ[X]) = (1 - X) * (X - C (-1)) := by
      rw [map_neg, C_1]; ring
    have hunit : ¬IsRoot ((1 - X : ℝ[X]) ^ n) (-1) := by
      simp [IsRoot, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow]
    have hne1 : (1 - X : ℝ[X]) ^ n ≠ 0 := fun h0 => by
      apply hunit; simp [h0]
    have hne2 : (X - C (-1 : ℝ)) ^ n * f ≠ 0 :=
      mul_ne_zero (pow_ne_zero n (X_sub_C_ne_zero (-1))) hf
    have hrm0 : rootMultiplicity (-1) ((1 - X : ℝ[X]) ^ n) = 0 :=
      rootMultiplicity_eq_zero hunit
    rw [hfac, mul_pow, mul_assoc,
        rootMultiplicity_mul (mul_ne_zero hne1 hne2), hrm0, zero_add,
        mul_comm ((X - C (-1 : ℝ)) ^ n) f, rootMultiplicity_mul_X_sub_C_pow hf, add_comm]

-- The constant term of `full B` is `det (1 : Matrix _ _ ℝ) = 1`, hence nonzero.
private theorem full_ne_zero {m : ℕ} (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    full B ≠ 0 := by
  intro h
  have h1 : (full B).eval 0 = 1 := by
    dsimp only [full]
    change (Polynomial.evalRingHom (0 : ℝ)) _ = 1
    rw [RingHom.map_det]
    have hm : (Polynomial.evalRingHom (0 : ℝ)).mapMatrix
        ((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ[X]) - (X : ℝ[X]) • B.map (C : ℝ →+* ℝ[X])) = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hm, Matrix.det_one]
  rw [h] at h1
  norm_num at h1

-- The constant term of `reduced A D` is `det (1 : Matrix _ _ ℝ) = 1`, hence nonzero.
private theorem reduced_ne_zero {n : ℕ} (A D : Matrix (Fin n) (Fin n) ℝ) :
    reduced A D ≠ 0 := by
  intro h
  have h1 : (reduced A D).eval 0 = 1 := by
    dsimp only [reduced]
    change (Polynomial.evalRingHom (0 : ℝ)) _ = 1
    rw [RingHom.map_det]
    have hm : (Polynomial.evalRingHom (0 : ℝ)).mapMatrix
        ((1 : Matrix (Fin n) (Fin n) ℝ[X]) - (X : ℝ[X]) • A.map (C : ℝ →+* ℝ[X]) +
          (X : ℝ[X]) ^ 2 • (D.map (C : ℝ →+* ℝ[X]) - 1)) = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [hm, Matrix.det_one]
  rw [h] at h1
  norm_num at h1

theorem OMA.solution : type_of% @OMA.S_mo_335769.main := by
  intro n m A D B h u hu
  have hf : full B ≠ 0 := full_ne_zero B
  have hg : reduced A D ≠ 0 := reduced_ne_zero A D
  have hl : rootMultiplicity u ((1 - X ^ 2 : ℝ[X]) ^ n * full B) =
      n + rootMultiplicity u (full B) :=
    rm_pow_one_minus_sq n u hu (full B) hf
  have hr : rootMultiplicity u ((1 - X ^ 2 : ℝ[X]) ^ m * reduced A D) =
      m + rootMultiplicity u (reduced A D) :=
    rm_pow_one_minus_sq m u hu (reduced A D) hg
  have hrm : rootMultiplicity u ((1 - X ^ 2 : ℝ[X]) ^ n * full B) =
      rootMultiplicity u ((1 - X ^ 2 : ℝ[X]) ^ m * reduced A D) := by
    rw [h]
  rw [hl, hr] at hrm
  exact hrm
