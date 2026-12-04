import OMAStatements.S_mo_264074
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Matrix
open scoped BigOperators

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264074.main) := by
  classical
  intro H
  obtain ⟨c, hc, H⟩ := H 3 3 2 (by decide) (by decide) (by decide)
  let a := min c 1 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hac : a < c := by dsimp [a]; linarith [min_le_left c 1]
  have ha1 : a ≤ 1 := by dsimp [a]; linarith [min_le_right c 1]
  let b := Real.sqrt (1 - a ^ 2)
  have hb : b ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)])
  let V : Matrix (Fin 3) (Fin 3) ℝ := !![a,0,-b; 0,1,0; b,0,a]
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![a,0,b; 0,1,0; 0,0,0]
  let s : Fin 3 → ℝ := ![1,1,0]
  have hV : Vᵀ * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [V, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] <;> nlinarith
  have hA : A = (1 : Matrix (Fin 3) (Fin 3) ℝ) *
      (Matrix.of fun (r j : Fin 3) => if r.val = j.val then s j else 0) * Vᵀ := by
    rw [one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,V,s, Matrix.mul_apply, Fin.sum_univ_succ]
  let f := fun j : Fin 2 => A.col (Fin.castLE (by decide : 2 ≤ 3) j)
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h₀ := congrFun hg 0
    have h₁ := congrFun hg 1
    simp [Fin.sum_univ_succ, f,A, Matrix.col, Fin.castLE, ha.ne'] at h₀ h₁
    fin_cases j <;> assumption
  have hmem (j : Fin 2) : f j ∈ Submodule.span ℝ (Set.range f) :=
    Submodule.subset_span ⟨j,rfl⟩
  have hspan (j : Fin 3) : A.col j ∈ Submodule.span ℝ (Set.range f) := by
    fin_cases j
    · exact hmem 0
    · exact hmem 1
    · have he : A.col 2 = (b / a) • f 0 := by
        funext r
        fin_cases r
        · change b = b / a * a
          exact (div_mul_cancel₀ b ha.ne').symm
        · change 0 = b / a * 0
          simp
        · change 0 = b / a * 0
          simp
      change A.col 2 ∈ _
      rw [he]
      exact Submodule.smul_mem _ _ (hmem 0)
  obtain ⟨i, hi⟩ := H A 1 V s (by simp) hV
    (by intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [s] <;> revert hij <;> decide)
    (by intro j; fin_cases j <;> norm_num [s])
    (by intro j; fin_cases j <;> norm_num [s]) hA hli hspan
  have hf : (Finset.univ.filter (fun r : Fin 3 => 2 - 1 ≤ r.val)) = {1,2} := by decide
  fin_cases i
  · specialize hi (![0,1,0]) (by intro j hj; have hj0 : j = 0 := Fin.ext (by change j.val = 0; omega); subst j; rfl)
    norm_num [hf, V, Fin.sum_univ_succ, Equiv.swap_apply_def, Fin.castLE] at hi
    change c ^ 2 ≤ 0 ^ 2 at hi
    nlinarith [sq_pos_of_pos hc]
  · specialize hi (![0,0,1]) (by intro j hj; have hj0 : j = 0 := Fin.ext (by change j.val = 0; omega); subst j; rfl)
    norm_num [hf, V, Fin.sum_univ_succ, Equiv.swap_apply_def, Fin.castLE] at hi
    change c ^ 2 ≤ a ^ 2 at hi
    nlinarith [mul_pos (sub_pos.mpr hac) (add_pos hc ha)]
