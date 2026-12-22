import OMAReductions.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1
import Mathlib

/-!
# Two-rail separation of ternary `0,1 < 2` stable sorting into `O(n)` Boolean sorting and binary compaction

In `OMA.S_opg_linear_size_circuits_for_stable_0_1_2_sorting`, each ternary symbol `a : Fin 3` is
encoded by two bits `encSym a = [decide (a = 2), decide (a = 1)]`. Thus on the stably partitioned
output `y = x.filter (fun a => decide (a ≠ 2)) ++ x.filter (fun a => decide (a = 2))`:
- the `n` high bits `y.map (fun a => decide (a = 2))` depend only on the Hamming weight of `2`s
  (Boolean `0-1` sorting into `0^k 1^(n-k)`), while
- the `n` low bits `y.map (fun a => decide (a = 1))` perform binary masked prefix compaction of the
  `1`-indicators across the non-`2` positions, padded with `false` on the trailing `2`-block.

We decompose `OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1.H3` into:
- `H1`: linear-size Boolean `0-1` sorting circuits computing the high-bit rail
  `(x.filter (≠ 2) ++ x.filter (= 2)).map (decide (· = 2))` for all `n`,
- `H2`: linear-size binary masked compaction circuits computing the low-bit rail
  `(x.filter (≠ 2) ++ x.filter (= 2)).map (decide (· = 1))` for `n > 6`.

In `main`, we prove unconditionally that wire-relabeled parallel composition of any two circuits
`C₁, C₂` on the shared `2n`-bit input `enc x`—guarded by an explicit constant-`false` wire so even
out-of-range output indices of `C₁` preserve their semantics—followed by two-rail wire interleaving
reconstructs `enc (x.filter (≠ 2) ++ x.filter (= 2))` with `O(n)` total gates.
-/

namespace OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1_H3_R1

open OMA.S_opg_linear_size_circuits_for_stable_0_1_2_sorting (Op Circuit step encSym enc)

private def shiftWire (m offset w : ℕ) : ℕ :=
  if w < m then w else w + offset

private def shiftGate (m offset : ℕ) (g : Op × ℕ × ℕ) : Op × ℕ × ℕ :=
  (g.1, shiftWire m offset g.2.1, shiftWire m offset g.2.2)

private def interleave : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => a :: b :: interleave as bs

private lemma map_interleave_eq_flatMap {α : Type*} (f : ℕ → Bool) ( g₁ g₂ : α → Bool)
    (ys : List α) (as bs : List ℕ)
    (ha : as.map f = ys.map g₁) (hb : bs.map f = ys.map g₂) :
    (interleave as bs).map f = ys.flatMap (fun y => [g₁ y, g₂ y]) := by
  induction ys generalizing as bs with
  | nil =>
    cases as with
    | nil => simp [interleave]
    | cons _ _ => simp at ha
  | cons y ys ih =>
    cases as with
    | nil => simp at ha
    | cons a as =>
      cases bs with
      | nil => simp at hb
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at ha hb
        simp only [interleave, List.map_cons, List.flatMap_cons, ha.1, hb.1]
        congr 2
        exact ih as bs ha.2 hb.2

private lemma getD_shift_append (inp mid tail : List Bool) (m offset w : ℕ)
    (hm : inp.length = m) (hoff : mid.length = offset) :
    ((inp ++ mid) ++ tail).getD (shiftWire m offset w) false = (inp ++ tail).getD w false := by
  unfold shiftWire
  by_cases hw : w < m
  · rw [if_pos hw]
    have hw1 : w < (inp ++ mid).length := by simp only [List.length_append, hm, hoff]; omega
    have hw2 : w < inp.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hw1, List.getElem?_append_left hw2, List.getElem?_append_left hw2]
  · rw [if_neg hw]
    have hge1 : (inp ++ mid).length ≤ w + offset := by simp only [List.length_append, hm, hoff]; omega
    have hge2 : inp.length ≤ w := by omega
    have hsub : w + offset - (inp ++ mid).length = w - inp.length := by
      simp only [List.length_append, hm, hoff]
      omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right hge1, List.getElem?_append_right hge2, hsub]

private lemma foldl_step_eq_append (vals : List Bool) (gs : List (Op × ℕ × ℕ)) :
    ∃ ext : List Bool, ext.length = gs.length ∧ gs.foldl step vals = vals ++ ext := by
  induction gs generalizing vals with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons g gs ih =>
    let bit : Bool :=
      let a := vals.getD g.2.1 false
      let b := vals.getD g.2.2 false
      match g.1 with
      | Op.and => a && b
      | Op.or => a || b
      | Op.not => !a
    have hstep : step vals g = vals ++ [bit] := by
      rcases g with ⟨op, u, v⟩
      cases op <;> rfl
    obtain ⟨ext, hext_len, hext⟩ := ih (vals ++ [bit])
    refine ⟨bit :: ext, by simp [hext_len], ?_⟩
    simp only [List.foldl_cons, hstep, hext, List.append_assoc, List.singleton_append]

private lemma foldl_shift_gates (inp mid tail : List Bool) (m offset : ℕ)
    (hm : inp.length = m) (hoff : mid.length = offset) (gs : List (Op × ℕ × ℕ)) :
    ∃ tail' : List Bool,
      (gs.map (shiftGate m offset)).foldl step ((inp ++ mid) ++ tail) = (inp ++ mid) ++ tail' ∧
      gs.foldl step (inp ++ tail) = inp ++ tail' := by
  induction gs generalizing tail with
  | nil => exact ⟨tail, rfl, rfl⟩
  | cons g gs ih =>
    have ha : ((inp ++ mid) ++ tail).getD (shiftWire m offset g.2.1) false =
        (inp ++ tail).getD g.2.1 false := getD_shift_append inp mid tail m offset g.2.1 hm hoff
    have hb : ((inp ++ mid) ++ tail).getD (shiftWire m offset g.2.2) false =
        (inp ++ tail).getD g.2.2 false := getD_shift_append inp mid tail m offset g.2.2 hm hoff
    let bit : Bool :=
      let a := (inp ++ tail).getD g.2.1 false
      let b := (inp ++ tail).getD g.2.2 false
      match g.1 with
      | Op.and => a && b
      | Op.or => a || b
      | Op.not => !a
    have hs1 : step ((inp ++ mid) ++ tail) (shiftGate m offset g) = (inp ++ mid) ++ (tail ++ [bit]) := by
      dsimp only [step, shiftGate, bit]
      rw [ha, hb, List.append_assoc]
      try rfl
    have hs2 : step (inp ++ tail) g = inp ++ (tail ++ [bit]) := by
      dsimp only [step, bit]
      rw [List.append_assoc]
      rfl
    obtain ⟨tail', ht1, ht2⟩ := ih (tail ++ [bit])
    refine ⟨tail', ?_, ?_⟩
    · simp only [List.map_cons, List.foldl_cons, hs1, ht1]
    · simp only [List.foldl_cons, hs2, ht2]

private lemma enc_length (x : List (Fin 3)) : (enc x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    simp only [enc, List.flatMap_cons, encSym, List.length_append, List.length_cons, List.length_nil]
    change 2 + (enc xs).length = 2 * (xs.length + 1)
    omega

/-- `H1`: Linear-size Boolean `0-1` sorting circuits compute the sorted `2`-indicator rail. -/
def H1 : Prop :=
  ∃ c₁ : ℕ, ∀ n : ℕ, ∃ C₁ : Circuit, C₁.gates.length ≤ c₁ * n + c₁ ∧
    ∀ x : List (Fin 3), x.length = n →
      C₁.eval (enc x) =
        (x.filter (fun a => decide (a ≠ 2)) ++ x.filter (fun a => decide (a = 2))).map
          (fun a => decide (a = 2))

/-- `H2`: Linear-size circuits compute the compacted `1`-indicator rail for `n > 6`. -/
def H2 : Prop :=
  ∃ c₂ : ℕ, ∀ n : ℕ, 6 < n → ∃ C₂ : Circuit, C₂.gates.length ≤ c₂ * n + c₂ ∧
    ∀ x : List (Fin 3), x.length = n →
      C₂.eval (enc x) =
        (x.filter (fun a => decide (a ≠ 2)) ++ x.filter (fun a => decide (a = 2))).map
          (fun a => decide (a = 1))

theorem main : H1 → H2 →
    OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1.H3 := by
  intro h1 h2
  obtain ⟨c₁, hc₁⟩ := h1
  obtain ⟨c₂, hc₂⟩ := h2
  refine ⟨c₁ + c₂ + 2, fun n hn => ?_⟩
  obtain ⟨C₁, hlen₁, heval₁⟩ := hc₁ n
  obtain ⟨C₂, hlen₂, heval₂⟩ := hc₂ n hn
  let m : ℕ := 2 * n
  let gNot : Op × ℕ × ℕ := (Op.not, 0, 0)
  let zFalseIdx : ℕ := m + C₁.gates.length + 1
  let gFalse : Op × ℕ × ℕ := (Op.and, 0, m + C₁.gates.length)
  let offset : ℕ := C₁.gates.length + 2
  let outs₁ : List ℕ := C₁.outs.map (fun k => if k < m + C₁.gates.length then k else zFalseIdx)
  let outs₂ : List ℕ := C₂.outs.map (shiftWire m offset)
  let C : Circuit := {
    gates := (C₁.gates ++ [gNot, gFalse]) ++ C₂.gates.map (shiftGate m offset)
    outs := interleave outs₁ outs₂
  }
  refine ⟨C, ?_, fun x hx => ?_⟩
  · simp only [C, List.length_append, List.length_cons, List.length_nil, List.length_map]
    rw [add_mul, add_mul]
    omega
  · have hm_def : m = 2 * n := rfl
    have hm : (enc x).length = m := by rw [enc_length, hx, hm_def]
    obtain ⟨ext₁, hext₁_len, hfold₁⟩ := foldl_step_eq_append (enc x) C₁.gates
    let v0 : Bool := (enc x ++ ext₁).getD 0 false
    have hstepNot : step (enc x ++ ext₁) gNot = (enc x ++ ext₁) ++ [!v0] := rfl
    have hidxNot : ((enc x ++ ext₁) ++ [!v0]).getD (m + C₁.gates.length) false = !v0 := by
      have hlen : (enc x ++ ext₁).length = m + C₁.gates.length := by
        simp only [List.length_append, hm, hext₁_len]
      have hle_not : (enc x ++ ext₁).length ≤ m + C₁.gates.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle_not]
      simp [hlen]
    have hidx0 : ((enc x ++ ext₁) ++ [!v0]).getD 0 false = v0 := by
      have hpos : 0 < (enc x ++ ext₁).length := by
        simp only [List.length_append, hm]
        omega
      dsimp only [v0]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hpos]
    have hfalseVal : (v0 && !v0) = false := by cases v0 <;> rfl
    have hstepFalse : step ((enc x ++ ext₁) ++ [!v0]) gFalse =
        (enc x ++ (ext₁ ++ [!v0, false])) := by
      dsimp only [step, gFalse]
      rw [hidx0, hidxNot, hfalseVal]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    let mid : List Bool := ext₁ ++ [!v0, false]
    have hmid_len : mid.length = offset := by simp [mid, offset, hext₁_len]
    obtain ⟨tail₂, hsh₁, hsh₂⟩ :=
      foldl_shift_gates (enc x) mid [] m offset hm hmid_len C₂.gates
    simp only [List.append_nil] at hsh₁ hsh₂
    have hfoldC : C.gates.foldl step (enc x) = (enc x ++ mid) ++ tail₂ := by
      simp only [C, List.foldl_append, hfold₁, List.foldl_cons, List.foldl_nil, hstepNot, hstepFalse]
      exact hsh₁
    let finalVals : List Bool := (enc x ++ mid) ++ tail₂
    let y : List (Fin 3) := x.filter (fun a => decide (a ≠ 2)) ++ x.filter (fun a => decide (a = 2))
    have hmap₁ : outs₁.map (fun k => finalVals.getD k false) =
        y.map (fun a => decide (a = 2)) := by
      rw [← heval₁ x hx]
      simp only [Circuit.eval, outs₁, List.map_map, hfold₁]
      refine List.map_congr_left (fun k _ => ?_)
      dsimp only [Function.comp_apply, finalVals, mid]
      by_cases hk : k < m + C₁.gates.length
      · rw [if_pos hk]
        have hk1 : k < (enc x ++ ext₁).length := by
          simp only [List.length_append, hm, hext₁_len]; omega
        have hk2 : k < (enc x ++ (ext₁ ++ [!v0, false])).length := by
          simp only [List.length_append, List.length_cons, List.length_nil, hm, hext₁_len]; omega
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hk2]
        have heq_assoc : enc x ++ (ext₁ ++ [!v0, false]) = (enc x ++ ext₁) ++ [!v0, false] := by
          simp [List.append_assoc]
        rw [heq_assoc, List.getElem?_append_left hk1]
      · rw [if_neg hk]
        have hge : (enc x ++ ext₁).length ≤ k := by
          simp only [List.length_append, hm, hext₁_len]; omega
        have hrhs : (enc x ++ ext₁).getD k false = false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
          rfl
        rw [hrhs]
        have hz_lt : zFalseIdx < (enc x ++ (ext₁ ++ [!v0, false])).length := by
          simp only [zFalseIdx, List.length_append, List.length_cons, List.length_nil, hm, hext₁_len]
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hz_lt]
        have heq_assoc : enc x ++ (ext₁ ++ [!v0, false]) = ((enc x ++ ext₁) ++ [!v0]) ++ [false] := by
          simp [List.append_assoc]
        have hlen_pre : ((enc x ++ ext₁) ++ [!v0]).length = zFalseIdx := by
          simp only [zFalseIdx, List.length_append, List.length_cons, List.length_nil, hm, hext₁_len]
        have hle_pre : ((enc x ++ ext₁) ++ [!v0]).length ≤ zFalseIdx := by omega
        rw [heq_assoc, List.getElem?_append_right hle_pre, hlen_pre, Nat.sub_self]
        rfl
    have hmap₂ : outs₂.map (fun k => finalVals.getD k false) =
        y.map (fun a => decide (a = 1)) := by
      rw [← heval₂ x hx]
      simp only [Circuit.eval, outs₂, List.map_map, hsh₂]
      refine List.map_congr_left (fun w _ => ?_)
      dsimp only [Function.comp_apply, finalVals]
      exact getD_shift_append (enc x) mid tail₂ m offset w hm hmid_len
    simp only [Circuit.eval, C, hfoldC]
    change (interleave outs₁ outs₂).map (fun k => finalVals.getD k false) = enc y
    rw [map_interleave_eq_flatMap (fun k => finalVals.getD k false)
      (fun a => decide (a = 2)) (fun a => decide (a = 1)) y outs₁ outs₂ hmap₁ hmap₂]
    rfl

end OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1_H3_R1
