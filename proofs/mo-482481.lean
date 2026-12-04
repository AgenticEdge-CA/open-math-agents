import OMAStatements.S_mo_482481

-- Problem: Relationship between characteristic polynomials of a matrix and its adjoint representation
-- Upstream: formal-conjectures statements/mo-482481.lean:0 (declaration OMA.S_mo_482481.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial Matrix

namespace OMA.Aux482481

theorem stdBasis_repr {R : Type} [CommRing R] {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Y : Matrix m n R) (p : m × n) :
    (Matrix.stdBasis R m n).repr Y p = Y p.1 p.2 := by
  simp [Matrix.stdBasis]

theorem det_shift {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n]
    (N : Matrix n n K) (ev : n → K) (hN : N.charpoly = ∏ j, (X - C (ev j))) (e : K) :
    (Matrix.scalar n (X - C e : K[X]) + N.map C).det = ∏ j, (X - C (e - ev j)) := by
  have h1 : (Matrix.scalar n (X - C e : K[X]) + N.map C)
      = -((Polynomial.compRingHom (C e - X : K[X])).mapMatrix (charmatrix N)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [charmatrix_apply_eq]
      ring
    · simp [charmatrix_apply_ne _ _ _ h, h]
  have h2 : ((Polynomial.compRingHom (C e - X : K[X])).mapMatrix (charmatrix N)).det
      = (Polynomial.compRingHom (C e - X : K[X])) N.charpoly := by
    rw [Matrix.charpoly, RingHom.map_det]
  have h3 : ∀ j, (Polynomial.compRingHom (C e - X : K[X])) (X - C (ev j))
      = (-1) * (X - C (e - ev j)) := by
    intro j
    simp
    ring
  rw [h1, det_neg, h2, hN, map_prod]
  simp_rw [h3]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← mul_assoc, ← mul_pow]
  simp

theorem charpoly_adMat {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n]
    (B : Matrix n n K) (ev : n → K) (hB : B.charpoly = ∏ i, (X - C (ev i)))
    (N : Matrix (n × n) (n × n) K)
    (hN : ∀ i j k l, N (i, j) (k, l)
      = (if j = l then B i k else 0) - (if i = k then B l j else 0)) :
    N.charpoly = ∏ i, ∏ j, (X - C (ev i - ev j)) := by
  let Z : Matrix n n K[X] := Matrix.scalar n (X : K[X]) + Bᵀ.map C
  let f : K[X] →+* Matrix n n K[X] := (Polynomial.aeval Z : K[X] →ₐ[K] Matrix n n K[X]).toRingHom
  have hcomp : charmatrix N = ((charmatrix B).map f).comp n n n n K[X] := by
    ext ⟨i, j⟩ ⟨k, l⟩
    by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · subst hjl
        simp [charmatrix_apply, hN, f, Z, Matrix.algebraMap_matrix_apply]
        ring
      · simp [charmatrix_apply, hN, f, Z, Matrix.algebraMap_matrix_apply, hjl]
    · by_cases hjl : j = l
      · subst hjl
        simp [charmatrix_apply, hN, f, Z, Matrix.algebraMap_matrix_apply, hik]
      · simp [charmatrix_apply, hN, f, Z, Matrix.algebraMap_matrix_apply, hik, hjl]
  rw [Matrix.charpoly, hcomp, ← Matrix.det_det]
  let g : K[X] →* K[X] := (Matrix.detMonoidHom).comp f.toMonoidHom
  change g B.charpoly = _
  rw [hB, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hg : g (X - C (ev i)) = (Matrix.scalar n (X - C (ev i) : K[X]) + Bᵀ.map C).det := by
    change (f (X - C (ev i))).det = _
    congr 1
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [f, Z, Matrix.algebraMap_matrix_apply]
      ring
    · simp [f, Z, Matrix.algebraMap_matrix_apply, hab]
  rw [hg]
  exact det_shift Bᵀ ev (by rw [charpoly_transpose]; exact hB) (ev i)

end OMA.Aux482481

theorem OMA.solution : type_of% @OMA.S_mo_482481.main := by
  intro F K _ _ _ n A ev h
  rw [← LinearMap.charpoly_toMatrix _ (Matrix.stdBasis F (Fin n) (Fin n)), ← Matrix.charpoly_map]
  apply OMA.Aux482481.charpoly_adMat (A.map (algebraMap F K)) ev
  · rw [Matrix.charpoly_map]
    exact h
  · intro i j k l
    rw [Matrix.map_apply, LinearMap.toMatrix_apply, OMA.Aux482481.stdBasis_repr,
      Matrix.stdBasis_eq_single, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    by_cases hik : i = k
    · by_cases hjl : j = l
      · subst hik
        subst hjl
        simp [Matrix.single_apply, ite_and]
      · subst hik
        simp [Matrix.single_apply, ite_and, hjl, Ne.symm hjl]
    · by_cases hjl : j = l
      · subst hjl
        simp [Matrix.single_apply, ite_and, hik, Ne.symm hik]
      · simp [Matrix.single_apply, ite_and, hik, Ne.symm hik, hjl, Ne.symm hjl]
