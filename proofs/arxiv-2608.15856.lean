import OMAStatements.S_arxiv_2608_15856
import Mathlib.RingTheory.Finiteness.Subalgebra

open scoped Pointwise
open DirectSum

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15856.main := by
  classical
  intro k A _ _ _ G _ _ hzero
  let positive : Set A := {x | ∃ d : ℕ, 0 < d ∧ x ∈ G d}
  obtain ⟨s, hs, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := A) positive).mp
      (IsNoetherian.noetherian _)
  let t := insert (1 : A) s
  let V := Submodule.span k (t : Set A)
  have hV : V.FG := ⟨t, rfl⟩
  have hunit : 1 ≤ V := Submodule.one_le.mpr (Submodule.subset_span (by simp [t]))
  have hgen {y : A} (hy : y ∈ s) : y ∈ V :=
    Submodule.subset_span (Finset.mem_insert_of_mem hy)
  have bound : ∀ n : ℕ, G n ≤ V ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx
      by_cases hn : n = 0
      · subst n
        rw [pow_zero, Submodule.mem_one]
        change x ∈ Set.range (algebraMap k A)
        rwa [← hzero]
      have hxspan : x ∈ Submodule.span A (s : Set A) := by
        rw [← hspan]
        exact Submodule.subset_span (show x ∈ positive from ⟨n, Nat.pos_of_ne_zero hn, hx⟩)
      obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hxspan
      have heq := congrArg (GradedRing.proj G n) hc
      rw [map_sum, GradedRing.proj_apply, decompose_of_mem_same G hx] at heq
      rw [← heq]
      apply Submodule.sum_mem
      intro y hy
      obtain ⟨d, hd, hyd⟩ := hs hy
      rw [smul_eq_mul, GradedRing.proj_apply, coe_decompose_mul_of_right_mem G n hyd]
      split_ifs with hdn
      · have hm := ih (n - d) (by omega) (decompose G (c y) (n - d)).property
        have hp := Submodule.mul_mem_mul hm (hgen hy)
        rw [← pow_succ] at hp
        exact (pow_right_monotone hunit (show n - d + 1 ≤ n by omega)) hp
      · exact Submodule.zero_mem _
  constructor
  · let B := Algebra.adjoin k (t : Set A)
    have hVB : V ≤ B.toSubmodule := Submodule.span_le.mpr Algebra.subset_adjoin
    have hpB : ∀ n : ℕ, V ^ n ≤ B.toSubmodule := by
      intro n
      induction n with
      | zero => simpa using (Submodule.one_le.mpr B.one_mem : 1 ≤ B.toSubmodule)
      | succ n ih =>
        rw [pow_succ]
        exact Submodule.mul_le.mpr fun _ ha _ hb => B.mul_mem (ih ha) (hVB hb)
    refine ⟨t, top_unique ?_⟩
    intro x _
    change x ∈ B
    exact Decomposition.inductionOn G B.zero_mem
      (fun {i} y => hpB i (bound i y.property))
      (fun _ _ => B.add_mem) x
  · intro n
    exact Module.Finite.of_fg ((hV.pow n).of_le (bound n))
