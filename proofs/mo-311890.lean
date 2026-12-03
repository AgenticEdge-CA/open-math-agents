import OMAStatements.S_mo_311890
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open OMA.S_mo_311890 Real Filter Topology

private lemma deriv_Q : deriv Q = fun x => -sinh x / cosh x ^ 2 := by
  funext x
  exact ((hasDerivAt_cosh x).inv (cosh_pos x).ne').deriv

private lemma soliton_equation (x : ℝ) :
    deriv (deriv Q) x + 2 * Q x ^ 3 - Q x = 0 := by
  have hc := hasDerivAt_cosh x
  have hne := (cosh_pos x).ne'
  have hd := (hasDerivAt_sinh x).neg.div (hc.pow 2) (pow_ne_zero 2 hne)
  rw [deriv_Q]
  change deriv (-sinh / cosh ^ 2) x + 2 * Q x ^ 3 - Q x = 0
  rw [hd.deriv]
  simp only [Q, Pi.pow_apply, Pi.neg_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp [hne]
  grind [cosh_sq_sub_sinh_sq x]

private lemma cosh_grows : Tendsto cosh atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2 * b)] with x hx
  rw [cosh_eq]
  linarith [add_one_le_exp x, exp_pos (-x)]

theorem OMA.solution : type_of% @OMA.S_mo_311890.main := by
  refine ⟨contDiff_cosh.inv (fun x => (cosh_pos x).ne'), soliton_equation, ?_, ?_, ?_⟩
  · simp [deriv_Q]
  · exact fun x => inv_pos.mpr (cosh_pos x)
  · exact tendsto_inv_atTop_zero.comp cosh_grows
