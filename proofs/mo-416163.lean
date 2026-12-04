import OMAStatements.S_mo_416163

open OMA.S_mo_416163

set_option maxHeartbeats 1000000 in
private theorem hyper_covariance (g : Mat) (a : Tensor) :
    hyper (act1 g a) = g.det ^ 2 * hyper a ∧
    hyper (act2 g a) = g.det ^ 2 * hyper a ∧
    hyper (act3 g a) = g.det ^ 2 * hyper a := by
  constructor
  · simp only [hyper, act1, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  constructor
  · simp only [hyper, act2, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  · simp only [hyper, act3, Fin.sum_univ_two, Matrix.det_fin_two]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_416163.main := by
  constructor
  · intro g a hg
    simpa only [hg, one_pow, one_mul] using hyper_covariance g a
  · refine ⟨fun i j k => if i = j ∧ j = k then 1 else 0, fun _ _ _ => 0, ?_⟩
    norm_num [hyper]
