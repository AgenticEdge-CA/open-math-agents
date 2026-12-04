import OMAStatements.S_mo_159999

open MvPolynomial OMA.S_mo_159999 Filter
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159999.main) := by
  intro h
  let F : Fin 2 → MvPolynomial (Fin 2) ℂ := fun i => X i.rev
  have hF : Nonreducible F := by
    intro i
    have hrev : i.rev ≠ i := by fin_cases i <;> decide
    refine ⟨fun _ => 0, fun j => if j = i then 0 else 1, by simp, ?_⟩
    simp [F, hrev]
  have degree (k : ℕ) (i : Fin 2) : totalDegree (coordinates F k i) = 1 := by
    induction k generalizing i with
    | zero => exact totalDegree_X i
    | succ k ih => simpa [coordinates, F] using ih i.rev
  have limit := h F hF
  simp only [degree, Nat.cast_one, Real.log_one, div_zero] at limit
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds limit)
