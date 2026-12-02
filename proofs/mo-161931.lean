import OMAStatements.S_mo_161931
import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_161931.main := by
  intro q hprime hq
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    change ((2 : ℕ) : ZMod q).val = (0 : ZMod q).val at hv
    rw [ZMod.val_natCast_of_lt (by omega : 2 < q)] at hv
    simp at hv
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    change ((3 : ℕ) : ZMod q).val = (0 : ZMod q).val at hv
    rw [ZMod.val_natCast_of_lt (by omega : 3 < q)] at hv
    simp at hv
  let root : ZMod q := -(2 : ZMod q)⁻¹
  have hroot : (2 : ZMod q) * root = -1 := by
    simp [root, mul_inv_cancel₀ h2]
  have germainRoot (x : ZMod q) : 2 * x + 1 = 0 ↔ x = root := by
    have hfactor : 2 * (x - root) = 2 * x + 1 := by
      rw [mul_sub, hroot]
      ring
    rw [← hfactor, mul_eq_zero, or_iff_right h2, sub_eq_zero]
  have twinRoot (x : ZMod q) : x + 2 = 0 ↔ x = -2 := by
    rw [← sub_neg_eq_add, sub_eq_zero]
  have root_ne_zero : root ≠ 0 := by
    intro h
    have hz := (germainRoot 0).2 h.symm
    simp at hz
  have root_ne_twin : root ≠ -2 := by
    intro h
    have hz := (germainRoot (-2)).2 h.symm
    apply h3
    linear_combination -hz
  let base := Finset.univ.filter (fun x : ZMod q => x ≠ 0)
  let twins := base.filter (fun x => x + 2 ≠ 0)
  let germain := base.filter (fun x => 2 * x + 1 ≠ 0)
  let both := twins.filter (fun x => 2 * x + 1 ≠ 0)
  have base_erase : base = Finset.univ.erase 0 := Finset.filter_ne' _ _
  have twins_erase : twins = base.erase (-2) := by
    ext x
    simp [twins, twinRoot, and_comm]
  have germain_erase : germain = base.erase root := by
    ext x
    simp [germain, germainRoot, and_comm]
  have both_erase : both = twins.erase root := by
    ext x
    simp [both, germainRoot, and_comm]
  have base_card : (base.card : ℝ) = (q : ℝ) - 1 := by
    rw [base_erase, Finset.cast_card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  have twins_card : (twins.card : ℝ) = (q : ℝ) - 2 := by
    have hm : (-2 : ZMod q) ∈ base := by simp [base, h2]
    rw [twins_erase, Finset.cast_card_erase_of_mem hm, base_card]
    ring
  have germain_card : (germain.card : ℝ) = (q : ℝ) - 2 := by
    have hm : root ∈ base := by simp [base, root_ne_zero]
    rw [germain_erase, Finset.cast_card_erase_of_mem hm, base_card]
    ring
  have both_card : (both.card : ℝ) = (q : ℝ) - 3 := by
    have hm : root ∈ twins := by simp [twins_erase, base, root_ne_zero, root_ne_twin]
    rw [both_erase, Finset.cast_card_erase_of_mem hm, twins_card]
    ring
  change ((both.card : ℝ) / twins.card) / ((germain.card : ℝ) / base.card) =
      1 - 1 / ((q : ℝ) - 2) ^ 2 ∧
    (both.card : ℝ) / twins.card < (germain.card : ℝ) / base.card
  rw [base_card, twins_card, germain_card, both_card]
  have hqReal : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have pos1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have pos2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  constructor
  · field_simp [ne_of_gt pos1, ne_of_gt pos2]
    ring
  · apply (div_lt_div_iff₀ pos2 pos1).2
    nlinarith
