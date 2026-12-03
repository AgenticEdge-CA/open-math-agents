import OMAStatements.S_mo_83889
import Mathlib.Analysis.SpecificLimits.Normed

open OMA.S_mo_83889

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83889.main) := by
  intro h
  have hbad : HasSum (fun n => L n 0 * (0 : ℝ) ^ n) (-1) := by
    simpa using h 0 0 (by norm_num)
  have hgood : HasSum (fun n => L n 0 * (0 : ℝ) ^ n) 1 := by
    have hgeom : HasSum (fun n : ℕ => (0 : ℝ) ^ n) 1 := by
      simpa using (hasSum_geometric_of_abs_lt_one (r := 0) (by norm_num))
    have hterms : (fun n => L n 0 * (0 : ℝ) ^ n) = fun n : ℕ => (0 : ℝ) ^ n := by
      funext n
      cases n with
      | zero => simp [L]
      | succ n => simp
    rwa [hterms]
  have heq := hgood.unique hbad
  norm_num at heq
