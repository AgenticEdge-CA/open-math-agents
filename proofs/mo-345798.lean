import OMAStatements.S_mo_345798
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.Mo345798

open Set
open scoped TensorProduct
noncomputable section

private abbrev Seq := ℕ → ℝ → ℝ

private abbrev Bounded (f : Seq) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n t, t ∈ Icc (0 : ℝ) 1 → |f n t| ≤ C

-- The interval endpoints are identified on each component.
private def loops : Subring Seq where
  carrier := {f | (∀ n, Continuous (f n)) ∧ (∀ n, f n 0 = f n 1) ∧ Bounded f}
  zero_mem' := ⟨fun _ => continuous_const, fun _ => rfl, 0, le_rfl, by simp⟩
  one_mem' := ⟨fun _ => continuous_const, fun _ => rfl, 1, zero_le_one, by simp⟩
  add_mem' := by
    rintro f g ⟨hf, ef, C, hC, bC⟩ ⟨hg, eg, D, hD, bD⟩
    refine ⟨fun n => (hf n).add (hg n), ?_, C + D, add_nonneg hC hD, ?_⟩
    · intro n
      change f n 0 + g n 0 = f n 1 + g n 1
      rw [ef, eg]
    · intro n t ht
      exact (abs_add_le _ _).trans (add_le_add (bC n t ht) (bD n t ht))
  neg_mem' := by
    rintro f ⟨hf, ef, C, hC, bC⟩
    refine ⟨fun n => (hf n).neg, fun n => congrArg Neg.neg (ef n), C, hC, ?_⟩
    intro n t ht
    change |-f n t| ≤ C
    simpa using bC n t ht
  mul_mem' := by
    rintro f g ⟨hf, ef, C, hC, bC⟩ ⟨hg, eg, D, hD, bD⟩
    refine ⟨fun n => (hf n).mul (hg n), ?_, C * D, mul_nonneg hC hD, ?_⟩
    · intro n
      change f n 0 * g n 0 = f n 1 * g n 1
      rw [ef, eg]
    · intro n t ht
      change |f n t * g n t| ≤ C * D
      rw [abs_mul]
      exact mul_le_mul (bC n t ht) (bD n t ht) (abs_nonneg _) hC

private abbrev A := ↥loops

private abbrev val (f : A) : Seq := f.val

private abbrev Small (f : A) :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) 1, |val f n t| ≤ ε

private def vanish : Ideal A where
  carrier := {f | Small f}
  zero_mem' := by
    intro ε h
    exact ⟨0, fun n hn t ht => by change |(0 : ℝ)| ≤ ε; simpa using h.le⟩
  add_mem' := by
    intro f g hf hg ε hε
    obtain ⟨N, hN⟩ := hf (ε / 2) (by positivity)
    obtain ⟨M, hM⟩ := hg (ε / 2) (by positivity)
    refine ⟨max N M, fun n hn t ht => ?_⟩
    change |val f n t + val g n t| ≤ ε
    calc
      _ ≤ |val f n t| + |val g n t| := abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 :=
        add_le_add (hN n ((le_max_left _ _).trans hn) t ht)
          (hM n ((le_max_right _ _).trans hn) t ht)
      _ = ε := by ring
  smul_mem' := by
    intro f g hg
    rcases f.property.2.2 with ⟨C, hC, hbound⟩
    intro ε hε
    have hc : 0 < C + 1 := by linarith
    obtain ⟨N, hN⟩ := hg (ε / (C + 1)) (div_pos hε hc)
    refine ⟨N, fun n hn t ht => ?_⟩
    change |val f n t * val g n t| ≤ ε
    rw [abs_mul]
    calc
      _ ≤ (C + 1) * (ε / (C + 1)) :=
        mul_le_mul ((hbound n t ht).trans (by linarith)) (hN n hn t ht)
          (abs_nonneg _) hc.le
      _ = ε := by field_simp

private abbrev R := A ⧸ vanish
private abbrev q : A →+* R := Ideal.Quotient.mk vanish

private theorem qeq {f g : A} : q f = q g ↔ Small (f - g) :=
  Ideal.Quotient.mk_eq_mk_iff_sub_mem f g

private def δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem δpos (n : ℕ) : 0 < δ n := by
  unfold δ
  positivity

private theorem δle (n : ℕ) : δ n ≤ 1 := by
  unfold δ
  rw [div_le_iff₀ (by positivity)]
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private theorem δsmall (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, δ n ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  unfold δ
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private def radius (f g : A) (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (val f n t ^ 2 + val g n t ^ 2 + δ n ^ 2)

private theorem radius_sq (f g : A) (n : ℕ) (t : ℝ) :
    radius f g n t ^ 2 = val f n t ^ 2 + val g n t ^ 2 + δ n ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem radius_nonneg (f g : A) (n : ℕ) (t : ℝ) :
    0 ≤ radius f g n t := Real.sqrt_nonneg _

private theorem radius_ge (f g : A) (n : ℕ) (t : ℝ) :
    δ n ≤ radius f g n t ∧ |val f n t| ≤ radius f g n t ∧
      |val g n t| ≤ radius f g n t := by
  have hr := radius_nonneg f g n t
  have he := radius_sq f g n t
  have hd := (δpos n).le
  have hf := sq_abs (val f n t)
  have hg := sq_abs (val g n t)
  constructor
  · nlinarith [sq_nonneg (val f n t), sq_nonneg (val g n t)]
  constructor
  · nlinarith [abs_nonneg (val f n t), sq_nonneg (val g n t), sq_nonneg (δ n)]
  · nlinarith [abs_nonneg (val g n t), sq_nonneg (val f n t), sq_nonneg (δ n)]

private theorem radius_pos (f g : A) (n : ℕ) (t : ℝ) : 0 < radius f g n t :=
  (δpos n).trans_le (radius_ge f g n t).1

private theorem radius_cont (f g : A) (n : ℕ) : Continuous (radius f g n) :=
  (((f.property.1 n).pow 2).add ((g.property.1 n).pow 2) |>.add continuous_const).sqrt

private theorem radius_end (f g : A) (n : ℕ) : radius f g n 0 = radius f g n 1 := by
  unfold radius
  rw [show val f n 0 = val f n 1 from f.property.2.1 n,
    show val g n 0 = val g n 1 from g.property.2.1 n]

private def rootLoop (f g : A) : A := by
  refine ⟨radius f g, radius_cont f g, radius_end f g, ?_⟩
  rcases f.property.2.2 with ⟨C, hC, bC⟩
  rcases g.property.2.2 with ⟨D, hD, bD⟩
  refine ⟨C + D + 1, by positivity, fun n t ht => ?_⟩
  have hf := bC n t ht
  have hg := bD n t ht
  have hf' : val f n t ^ 2 ≤ C ^ 2 := by
    nlinarith [sq_abs (val f n t), abs_nonneg (val f n t)]
  have hg' : val g n t ^ 2 ≤ D ^ 2 := by
    nlinarith [sq_abs (val g n t), abs_nonneg (val g n t)]
  have hd' : δ n ^ 2 ≤ 1 := by nlinarith [δle n, (δpos n).le]
  change |radius f g n t| ≤ C + D + 1
  rw [abs_of_nonneg (radius_nonneg f g n t)]
  nlinarith [radius_sq f g n t, radius_nonneg f g n t, mul_nonneg hC hD]

private def factorLoop (f g : A) (u : A)
    (hu : ∀ n t, |val u n t| ≤ radius f g n t) : A := by
  refine ⟨fun n t => val u n t / radius f g n t, ?_, ?_, 1, zero_le_one, ?_⟩
  · intro n
    exact (u.property.1 n).div (radius_cont f g n) (fun t => (radius_pos f g n t).ne')
  · intro n
    change val u n 0 / radius f g n 0 = val u n 1 / radius f g n 1
    rw [show val u n 0 = val u n 1 from u.property.2.1 n, radius_end]
  · intro n t _
    rw [abs_div, abs_of_pos (radius_pos f g n t), div_le_iff₀ (radius_pos f g n t),
      one_mul]
    exact hu n t

private theorem pairSpan (x y : R) :
    ∃ d : R, Ideal.span ({x, y} : Set R) = Ideal.span {d} := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  let d := rootLoop f g
  let a := factorLoop f g f (fun n t => (radius_ge f g n t).2.1)
  let b := factorLoop f g g (fun n t => (radius_ge f g n t).2.2)
  have ha : a * d = f := by
    apply Subtype.ext
    funext n t
    change val f n t / radius f g n t * radius f g n t = val f n t
    exact div_mul_cancel₀ _ (radius_pos f g n t).ne'
  have hb : b * d = g := by
    apply Subtype.ext
    funext n t
    change val g n t / radius f g n t * radius f g n t = val g n t
    exact div_mul_cancel₀ _ (radius_pos f g n t).ne'
  have hsum : q d = q (a * f + b * g) := by
    apply qeq.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := δsmall ε hε
    refine ⟨N, fun n hn t _ => ?_⟩
    change |radius f g n t -
      (val f n t / radius f g n t * val f n t +
       val g n t / radius f g n t * val g n t)| ≤ ε
    have hp := radius_pos f g n t
    have he := radius_sq f g n t
    have herr : radius f g n t -
      (val f n t / radius f g n t * val f n t +
       val g n t / radius f g n t * val g n t) = δ n ^ 2 / radius f g n t := by
      apply (eq_div_iff hp.ne').mpr
      field_simp [hp.ne']
      linear_combination he
    rw [herr, abs_of_nonneg (by positivity), div_le_iff₀ hp]
    have hδ := (radius_ge f g n t).1
    have h := mul_le_mul (hN n hn) hδ (δpos n).le hε.le
    simpa [pow_two] using h
  refine ⟨q d, le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)⟩
  · intro z hz
    rcases hz with rfl | hz
    · rw [← ha, map_mul, mul_comm]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    have hz' : z = q g := hz
    rw [hz', ← hb, map_mul, mul_comm]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  · intro z hz
    have hz' : z = q d := hz
    rw [hz', hsum, map_add, map_mul, map_mul]
    exact Ideal.mem_span_pair.mpr ⟨q a, q b, rfl⟩

private theorem finiteSpan (T : Finset R) :
    ∃ d : R, Ideal.span (T : Set R) = Ideal.span {d} := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x T hx ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨b, hb⟩ := pairSpan x d
    refine ⟨b, ?_⟩
    rw [Finset.coe_insert, Ideal.span_insert, hd, ← Ideal.span_insert, hb]

private theorem bezout : IsBezout R := by
  constructor
  intro I hI
  obtain ⟨T, rfl⟩ := hI
  obtain ⟨d, hd⟩ := finiteSpan T
  exact ⟨d, hd⟩

-- Products of two functions with the endpoint sign change are loops.
private def c (t : ℝ) : ℝ := Real.cos (Real.pi * t)
private def s (t : ℝ) : ℝ := Real.sin (Real.pi * t)

private theorem ccont : Continuous c :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

private theorem scont : Continuous s :=
  Real.continuous_sin.comp (continuous_const.mul continuous_id)

private theorem cend : c 1 = -c 0 := by simp [c, Real.cos_pi]
private theorem send : s 1 = -s 0 := by simp [s, Real.sin_pi]

private def entry (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
    (eu : u 1 = -u 0) (ev : v 1 = -v 0)
    (bu : ∀ t, |u t| ≤ 1) (bv : ∀ t, |v t| ≤ 1) : A := by
  refine ⟨fun _ t => u t * v t, fun _ => hu.mul hv, ?_, 1, zero_le_one, ?_⟩
  · intro n
    change u 0 * v 0 = u 1 * v 1
    rw [eu, ev, neg_mul_neg]
  · intro n t _
    change |u t * v t| ≤ 1
    rw [abs_mul]
    simpa using mul_le_mul (bu t) (bv t) (abs_nonneg (v t)) (zero_le_one : (0 : ℝ) ≤ 1)

private abbrev cc := entry c c ccont ccont cend cend
  (fun _ => Real.abs_cos_le_one _) (fun _ => Real.abs_cos_le_one _)
private abbrev cs := entry c s ccont scont cend send
  (fun _ => Real.abs_cos_le_one _) (fun _ => Real.abs_sin_le_one _)
private abbrev ss := entry s s scont scont send send
  (fun _ => Real.abs_sin_le_one _) (fun _ => Real.abs_sin_le_one _)

private abbrev p₁ := q cc
private abbrev p₂ := q ss
private abbrev k := q cs

private theorem trace_one : p₁ + p₂ = 1 := by
  have h : cc + ss = 1 := by
    apply Subtype.ext
    funext n t
    change c t * c t + s t * s t = 1
    simpa [c, s, pow_two, add_comm] using Real.sin_sq_add_cos_sq (Real.pi * t)
  simpa only [map_add, map_one] using congrArg q h

private theorem det_zero : p₁ * p₂ = k * k := by
  have h : cc * ss = cs * cs := by
    apply Subtype.ext
    funext n t
    change (c t * c t) * (s t * s t) = (c t * s t) * (c t * s t)
    ring
  simpa only [map_mul] using congrArg q h

private def proj (x : R × R) : R × R :=
  (p₁ * x.1 + k * x.2, k * x.1 + p₂ * x.2)

private theorem proj_idem (x : R × R) : proj (proj x) = proj x := by
  apply Prod.ext
  · change p₁ * (p₁ * x.1 + k * x.2) + k * (k * x.1 + p₂ * x.2) =
      p₁ * x.1 + k * x.2
    linear_combination (p₁ * x.1 + k * x.2) * trace_one - x.1 * det_zero
  · change k * (p₁ * x.1 + k * x.2) + p₂ * (k * x.1 + p₂ * x.2) =
      k * x.1 + p₂ * x.2
    linear_combination (k * x.1 + p₂ * x.2) * trace_one - x.2 * det_zero

private theorem proj_add (x y : R × R) : proj (x + y) = proj x + proj y := by
  apply Prod.ext
  · change p₁ * (x.1 + y.1) + k * (x.2 + y.2) =
      (p₁ * x.1 + k * x.2) + (p₁ * y.1 + k * y.2)
    ring
  · change k * (x.1 + y.1) + p₂ * (x.2 + y.2) =
      (k * x.1 + p₂ * x.2) + (k * y.1 + p₂ * y.2)
    ring

private theorem proj_smul (r : R) (x : R × R) : proj (r • x) = r • proj x := by
  apply Prod.ext
  · change p₁ * (r * x.1) + k * (r * x.2) = r * (p₁ * x.1 + k * x.2)
    ring
  · change k * (r * x.1) + p₂ * (r * x.2) = r * (k * x.1 + p₂ * x.2)
    ring

private def projection : (R × R) →ₗ[R] (R × R) :=
  ⟨⟨proj, proj_add⟩, proj_smul⟩

private def line : Submodule R (R × R) := LinearMap.ker (projection - LinearMap.id)

private theorem mem_line (x : R × R) : x ∈ line ↔ proj x = x := by
  change proj x - x = 0 ↔ proj x = x
  exact sub_eq_zero

private abbrev M := ↥line
private abbrev fst (x : M) : R := x.val.1
private abbrev snd (x : M) : R := x.val.2

private theorem fixed (x : M) : proj x.val = x.val := (mem_line x.val).mp x.property

private def e₁ : M := ⟨(p₁, k), by
  apply (mem_line _).mpr
  simpa [proj] using proj_idem (1, 0)⟩

private def e₂ : M := ⟨(k, p₂), by
  apply (mem_line _).mpr
  simpa [proj] using proj_idem (0, 1)⟩

private theorem expansion (x : M) : fst x • e₁ + snd x • e₂ = x := by
  apply Subtype.ext
  apply Prod.ext
  · change fst x * p₁ + snd x * k = fst x
    simpa [proj, mul_comm] using congrArg Prod.fst (fixed x)
  · change fst x * k + snd x * p₂ = snd x
    simpa [proj, mul_comm] using congrArg Prod.snd (fixed x)

private theorem fixed₁ (x : M) : p₁ * fst x + k * snd x = fst x :=
  congrArg Prod.fst (fixed x)

private theorem fixed₂ (x : M) : k * fst x + p₂ * snd x = snd x :=
  congrArg Prod.snd (fixed x)

private theorem skew₁ (x : M) : p₁ * snd x = k * fst x := by
  linear_combination snd x * trace_one - fixed₂ x

private theorem skew₂ (x : M) : p₂ * fst x = k * snd x := by
  linear_combination fst x * trace_one - fixed₁ x

private def dot : M →ₗ[R] M →ₗ[R] R where
  toFun x :=
    { toFun := fun y => fst x * fst y + snd x * snd y
      map_add' := by
        intro y z
        change fst x * (fst y + fst z) + snd x * (snd y + snd z) =
          (fst x * fst y + snd x * snd y) + (fst x * fst z + snd x * snd z)
        ring
      map_smul' := by
        intro r y
        change fst x * (r * fst y) + snd x * (r * snd y) =
          r * (fst x * fst y + snd x * snd y)
        ring }
  map_add' := by
    intro x y
    ext z
    change (fst x + fst y) * fst z + (snd x + snd y) * snd z =
      (fst x * fst z + snd x * snd z) + (fst y * fst z + snd y * snd z)
    ring
  map_smul' := by
    intro r x
    ext y
    change (r * fst x) * fst y + (r * snd x) * snd y =
      r * (fst x * fst y + snd x * snd y)
    ring

private theorem dot_e₁ (x y : M) : dot x y • e₁ = fst x • y := by
  apply Subtype.ext
  apply Prod.ext
  · change (fst x * fst y + snd x * snd y) * p₁ = fst x * fst y
    linear_combination fst x * fixed₁ y + snd y * skew₁ x
  · change (fst x * fst y + snd x * snd y) * k = fst x * snd y
    linear_combination fst x * fixed₂ y - snd y * skew₂ x

private theorem dot_e₂ (x y : M) : dot x y • e₂ = snd x • y := by
  apply Subtype.ext
  apply Prod.ext
  · change (fst x * fst y + snd x * snd y) * k = snd x * fst y
    linear_combination snd x * fixed₁ y - fst y * skew₁ x
  · change (fst x * fst y + snd x * snd y) * p₂ = snd x * snd y
    linear_combination snd x * fixed₂ y + fst y * skew₂ x

private def invTensor : M ⊗[R] M := e₁ ⊗ₜ[R] e₁ + e₂ ⊗ₜ[R] e₂

private def contract : M ⊗[R] M →ₗ[R] R := TensorProduct.lift dot

private def expandTensor : R →ₗ[R] M ⊗[R] M where
  toFun r := r • invTensor
  map_add' _ _ := add_smul _ _ _
  map_smul' _ _ := by simp [mul_smul]

private theorem expand_contract (z : M ⊗[R] M) : expandTensor (contract z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [contract, TensorProduct.lift.tmul]
    change dot x y • (e₁ ⊗ₜ[R] e₁ + e₂ ⊗ₜ[R] e₂) = x ⊗ₜ[R] y
    calc
      _ = e₁ ⊗ₜ[R] (dot x y • e₁) + e₂ ⊗ₜ[R] (dot x y • e₂) := by
        simp only [smul_add, TensorProduct.tmul_smul]
      _ = (fst x • e₁ + snd x • e₂) ⊗ₜ[R] y := by
        rw [dot_e₁, dot_e₂, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
          ← TensorProduct.add_tmul]
      _ = _ := by rw [expansion]
  | add z w hz hw => simp [hz, hw]

private theorem contract_expand (r : R) : contract (expandTensor r) = r := by
  have he : contract invTensor = 1 := by
    simp only [contract, invTensor, map_add, TensorProduct.lift.tmul]
    change (p₁ * p₁ + k * k) + (k * k + p₂ * p₂) = 1
    calc
      _ = (p₁ + p₂) * (p₁ + p₂) := by linear_combination -2 * det_zero
      _ = 1 := by rw [trace_one, mul_one]
  change contract (r • invTensor) = r
  rw [map_smul, he, smul_eq_mul, mul_one]

private def squareTrivial : M ⊗[R] M ≃ₗ[R] R :=
  { contract with
    invFun := expandTensor
    left_inv := expand_contract
    right_inv := contract_expand }

-- The lift of a projected vector has a scalar coefficient that changes sign.
private theorem twist_zero (u v : A) (n : ℕ) :
    ∃ t ∈ Icc (0 : ℝ) 1, c t * val u n t + s t * val v n t = 0 := by
  let F : ℝ → ℝ := fun t => c t * val u n t + s t * val v n t
  have hF : Continuous F := (ccont.mul (u.property.1 n)).add (scont.mul (v.property.1 n))
  have hend : F 1 = -F 0 := by
    change c 1 * val u n 1 + s 1 * val v n 1 = -(c 0 * val u n 0 + s 0 * val v n 0)
    rw [cend, send, ← (show val u n 0 = val u n 1 from u.property.2.1 n),
      ← (show val v n 0 = val v n 1 from v.property.2.1 n)]
    ring
  change ∃ t ∈ Icc (0 : ℝ) 1, F t = 0
  rcases le_total (F 0) 0 with h | h
  · have hz : (0 : ℝ) ∈ Icc (F 0) (F 1) := ⟨h, by rw [hend]; linarith⟩
    exact intermediate_value_Icc zero_le_one hF.continuousOn hz
  · have hz : (0 : ℝ) ∈ Icc (F 1) (F 0) := ⟨by rw [hend]; linarith, h⟩
    exact intermediate_value_Icc' zero_le_one hF.continuousOn hz

private theorem module_nonfree : ¬ Nonempty (M ≃ₗ[R] R) := by
  rintro ⟨e⟩
  let m := e.symm 1
  have gen (z : M) : e z • m = z := by
    apply e.injective
    simp [m, smul_eq_mul]
  have h₁ : e e₁ * fst m = p₁ := congrArg (fun z : M => fst z) (gen e₁)
  have h₂ : e e₂ * snd m = p₂ := congrArg (fun z : M => snd z) (gen e₂)
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (fst m)
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (snd m)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e e₁)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (e e₂)
  let z := a * (cc * u + cs * v) + b * (cs * u + ss * v)
  have hq : q z = q 1 := by
    simp only [z, map_add, map_mul, map_one, hu, hv, ha, hb]
    rw [fixed₁ m, fixed₂ m, h₁, h₂, trace_one]
  have hsmall := qeq.mp hq
  obtain ⟨N, hN⟩ := hsmall (1 / 2) (by norm_num)
  obtain ⟨t, ht, hz⟩ := twist_zero u v N
  have hz' : val z N t = 0 := by
    change val a N t * ((c t * c t) * val u N t + (c t * s t) * val v N t) +
      val b N t * ((c t * s t) * val u N t + (s t * s t) * val v N t) = 0
    linear_combination (val a N t * c t + val b N t * s t) * hz
  have h := hN N le_rfl t ht
  change |val z N t - 1| ≤ 1 / 2 at h
  rw [hz'] at h
  norm_num at h

end
end OMA.Mo345798

theorem OMA.solution : type_of% @OMA.S_mo_345798.main := by
  open OMA.Mo345798 in
  exact ⟨R, inferInstance, bezout, M, inferInstance, inferInstance,
    M, inferInstance, inferInstance, ⟨squareTrivial⟩, module_nonfree⟩
