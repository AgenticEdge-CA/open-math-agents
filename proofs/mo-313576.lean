import OMAStatements.S_mo_313576
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable

-- Problem: Is specializing to a birational morphism a generic property?
-- Upstream: formal-conjectures statements/mo-313576.lean:0 (declaration OMA.S_mo_313576.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_313576.main := by
  intro d hd
  refine ⟨?_, ?_⟩
  · have h_id : (fun x : ℂ => (0 : ℂ) * x ^ d + x) = id := by
      ext x
      simp
    rw [h_id]
    exact Function.bijective_id
  · intro z hz
    refine ⟨?_, ?_⟩
    · intro y
      let p : Polynomial ℂ := Polynomial.C z * Polynomial.X ^ d + (Polynomial.X - Polynomial.C y)
      have hdeg_lead : (Polynomial.C z * Polynomial.X ^ d).natDegree = d :=
        Polynomial.natDegree_C_mul_X_pow d z hz
      have hdeg_tail : (Polynomial.X - Polynomial.C y : Polynomial ℂ).natDegree ≤ 1 :=
        Polynomial.natDegree_X_sub_C_le y
      have hdeg_lt :
          (Polynomial.X - Polynomial.C y : Polynomial ℂ).natDegree <
            (Polynomial.C z * Polynomial.X ^ d).natDegree := by
        omega
      have hdeg_p : p.natDegree = d := by
        dsimp [p]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt, hdeg_lead]
      have hp_ne : p ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hdeg_p
        omega
      have hset : {x : ℂ | z * x ^ d + x = y} = (p.roots.toFinset : Set ℂ) := by
        ext x
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots', hp_ne, true_and, ne_eq, not_false_eq_true]
        simp only [Polynomial.IsRoot.def, p, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub]
        constructor
        · intro h
          linear_combination h
        · intro h
          linear_combination h
      rw [hset, Set.ncard_coe_finset]
      calc
        p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le p.roots
        _ ≤ p.natDegree := Polynomial.card_roots' p
        _ = d := hdeg_p
    · let m : ℕ := d - 1
      have hm_pos : 1 ≤ m := by omega
      have hd_eq : d = m + 1 := by omega
      have hm_ne : (m : ℂ) ≠ 0 := by
        exact_mod_cast (by omega : m ≠ 0)
      let a : ℂ := -z⁻¹
      have ha_ne : a ≠ 0 := by
        simp [a, hz]
      let q : Polynomial ℂ := Polynomial.X ^ m - Polynomial.C a
      have hdeg_q : q.natDegree = m := Polynomial.natDegree_X_pow_sub_C
      have hq_ne : q ≠ 0 := by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at hdeg_q
        omega
      have hq_sep : q.Separable := Polynomial.separable_X_pow_sub_C a hm_ne ha_ne
      have hq_nodup : q.roots.Nodup := Polynomial.nodup_roots hq_sep
      have h0_not_mem : (0 : ℂ) ∉ (q.roots.toFinset : Set ℂ) := by
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots', hq_ne,
          true_and, ne_eq, not_false_eq_true, Polynomial.IsRoot.def, q, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        have h0m : (0 : ℂ) ^ m = 0 := zero_pow (by omega : m ≠ 0)
        rw [h0m, zero_sub]
        exact neg_ne_zero.mpr ha_ne
      have hset0 : {x : ℂ | z * x ^ d + x = 0} = insert 0 (q.roots.toFinset : Set ℂ) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots', hq_ne, true_and, ne_eq, not_false_eq_true,
          Polynomial.IsRoot.def, q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C]
        have hfac : z * x ^ d + x = x * (z * x ^ m + 1) := by
          rw [hd_eq, pow_succ']
          ring
        rw [hfac, mul_eq_zero]
        refine or_congr_right ?_
        constructor
        · intro h
          have h1 : x ^ m = a := by
            calc
              x ^ m = z⁻¹ * (z * x ^ m) := by field_simp [hz]
              _ = z⁻¹ * (-1) := by rw [eq_neg_of_add_eq_zero_left h]
              _ = a := by simp [a]
          rw [h1, sub_self]
        · intro h
          have h1 : x ^ m = a := sub_eq_zero.mp h
          rw [h1]
          simp only [a]
          field_simp [hz]
          ring
      rw [hset0, Set.ncard_insert_of_notMem h0_not_mem (q.roots.toFinset).finite_toSet,
        Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup hq_nodup,
        IsAlgClosed.card_roots_eq_natDegree, hdeg_q]
      exact hd_eq.symm
