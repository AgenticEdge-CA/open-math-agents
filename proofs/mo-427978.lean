import OMAStatements.S_mo_427978
import Mathlib.Topology.Order.IntermediateValue

theorem OMA.solution : type_of% @OMA.S_mo_427978.main := by
  intro k f c hf hm hc hlo hhi
  have roots (i : Fin k) : c i ∈ f '' Set.Icc 0 1 :=
    intermediate_value_Icc zero_le_one hf ⟨(hlo i).le, (hhi i).le⟩
  choose a ha hfa using roots
  refine ⟨a, fun i => ⟨ha i, hfa i⟩, ?_⟩
  intro i j hij
  apply lt_of_not_ge
  intro hji
  have hlevels := hm (ha j) (ha i) hji
  rw [hfa j, hfa i] at hlevels
  exact (not_le_of_gt (hc hij)) hlevels
