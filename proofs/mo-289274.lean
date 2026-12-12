import OMAStatements.S_mo_289274

-- Problem: Is the equational theory of the variety of ternary self-distributive algebras decidable?
-- Upstream: formal-conjectures statements/mo-289274.lean:0 (declaration OMA.S_mo_289274.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

namespace OMA.Mo289274

open FirstOrder OMA.S_mo_289274


/-- The ternary term former. -/
def T (a b c : TernLang.Term ℕ) : TernLang.Term ℕ :=
  Language.Term.func (L := TernLang) (⟨rfl⟩ : TernLang.Functions 3) ![a, b, c]

/-- Equational derivability from the ternary self-distributive law. -/
inductive Deriv : TernLang.Term ℕ → TernLang.Term ℕ → Prop
  | refl (s) : Deriv s s
  | symm {s r} : Deriv s r → Deriv r s
  | trans {s r q} : Deriv s r → Deriv r q → Deriv s q
  | congr {n} (f : TernLang.Functions n) (ts ts' : Fin n → TernLang.Term ℕ) :
      (∀ i, Deriv (ts i) (ts' i)) → Deriv (.func f ts) (.func f ts')
  | ax (u v x y z) : Deriv (T u v (T x y z)) (T (T u v x) (T u v y) (T u v z))

theorem realize_T {A : Type} (t : A → A → A → A) (ν : ℕ → A) (a b c : TernLang.Term ℕ) :
    letI : TernLang.Structure A := ternStructure t
    (T a b c).realize ν = t (a.realize ν) (b.realize ν) (c.realize ν) := by
  rfl

theorem deriv_sound {s r : TernLang.Term ℕ} (h : Deriv s r) : HoldsInVariety s r := by
  intro A t ht ν
  letI : TernLang.Structure A := ternStructure t
  induction h with
  | refl s => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr f ts ts' _ ih =>
    simp only [Language.Term.realize]
    congr 1
    funext i
    exact ih i
  | ax u v x y z =>
    simp only [realize_T]
    exact ht _ _ _ _ _

instance derivSetoid : Setoid (TernLang.Term ℕ) where
  r := Deriv
  iseqv := ⟨Deriv.refl, Deriv.symm, Deriv.trans⟩

abbrev Free := Quotient derivSetoid

def tF : Free → Free → Free → Free :=
  fun a b c => Quotient.liftOn₂ a b (fun a b => Quotient.liftOn c (fun c => (⟦T a b c⟧ : Free))
      (fun c c' hc => Quotient.sound (by
        refine Deriv.congr _ _ _ (fun i => ?_)
        fin_cases i
        · exact Deriv.refl _
        · exact Deriv.refl _
        · exact hc)))
    (fun a b a' b' ha hb => by
      induction c using Quotient.inductionOn
      exact Quotient.sound (by
        refine Deriv.congr _ _ _ (fun i => ?_)
        fin_cases i
        · exact ha
        · exact hb
        · exact Deriv.refl _))

theorem tF_mk (a b c : TernLang.Term ℕ) : tF ⟦a⟧ ⟦b⟧ ⟦c⟧ = ⟦T a b c⟧ := rfl

theorem tF_sd : IsTernarySD tF := by
  intro u v x y z
  induction u using Quotient.inductionOn
  induction v using Quotient.inductionOn
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  induction z using Quotient.inductionOn
  simp only [tF_mk]
  exact Quotient.sound (Deriv.ax _ _ _ _ _)

theorem realize_free (s : TernLang.Term ℕ) :
    letI : TernLang.Structure Free := ternStructure tF
    s.realize (fun i => (⟦Language.Term.var i⟧ : Free)) = ⟦s⟧ := by
  letI : TernLang.Structure Free := ternStructure tF
  induction s with
  | var i => rfl
  | func f ts ih =>
    obtain ⟨rfl⟩ := f
    simp only [Language.Term.realize]
    show tF (Language.Term.realize _ (ts 0)) (Language.Term.realize _ (ts 1))
      (Language.Term.realize _ (ts 2)) = _
    rw [ih 0, ih 1, ih 2, tF_mk]
    apply Quotient.sound
    refine Deriv.congr _ _ _ (fun i => ?_)
    fin_cases i <;> exact Deriv.refl _

theorem deriv_complete {s r : TernLang.Term ℕ} (h : HoldsInVariety s r) : Deriv s r := by
  have := h Free tF tF_sd (fun i => ⟦Language.Term.var i⟧)
  simp only [realize_free] at this
  exact Quotient.exact this

theorem holds_iff_deriv (s r : TernLang.Term ℕ) : HoldsInVariety s r ↔ Deriv s r :=
  ⟨deriv_complete, deriv_sound⟩


def tok (t : TernLang.Term ℕ) : List ℕ := t.listEncode.map Encodable.encode

theorem tok_var (i : ℕ) : tok (Language.Term.var i) = [2 * i] := by
  simp [tok, Language.Term.listEncode, Encodable.encode, Encodable.encodeSum]

theorem tok_func (f : TernLang.Functions 3) (ts : Fin 3 → TernLang.Term ℕ) :
    tok (Language.Term.func f ts) = 1 :: (tok (ts 0) ++ tok (ts 1) ++ tok (ts 2)) := by
  simp [tok, Language.Term.listEncode, List.finRange_succ]
  rfl

theorem encode_list_nat {β : Type} [Encodable β] (l : List β) :
    Encodable.encode l = Encodable.encode (l.map Encodable.encode) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Encodable.encode_list_cons, ih]

theorem encode_term (t : TernLang.Term ℕ) : Encodable.encode t = Encodable.encode (tok t) := by
  unfold tok
  rw [← encode_list_nat]
  rfl

theorem tok_injective : Function.Injective tok := by
  intro a b h
  apply Language.Term.listEncode_injective
  exact List.map_injective_iff.mpr Encodable.encode_injective h


abbrev Line := List ℕ × List ℕ

def look (ls : List Line) (j : ℕ) : Line := ls.getD (ls.length - 1 - j) ([0], [0])

def opT (a b c : List ℕ) : List ℕ := 1 :: (a ++ b ++ c)

def stepAx (ls : List Line) (a : ℕ) : Line :=
  let u := (look ls a.unpair.1).1
  let v := (look ls a.unpair.2.unpair.1).1
  let x := (look ls a.unpair.2.unpair.2.unpair.1).1
  let y := (look ls a.unpair.2.unpair.2.unpair.2.unpair.1).1
  let z := (look ls a.unpair.2.unpair.2.unpair.2.unpair.2).1
  (opT u v (opT x y z), opT (opT u v x) (opT u v y) (opT u v z))

def stepCongr (ls : List Line) (a : ℕ) : Line :=
  let p := look ls a.unpair.1
  let q := look ls a.unpair.2.unpair.1
  let w := look ls a.unpair.2.unpair.2
  (opT p.1 q.1 w.1, opT p.2 q.2 w.2)

def stepTrans (ls : List Line) (a : ℕ) : Line :=
  if (look ls a.unpair.1).2 = (look ls a.unpair.2).1 then
    ((look ls a.unpair.1).1, (look ls a.unpair.2).2) else look ls a.unpair.1

def step (ls : List Line) (c : ℕ) : Line :=
  if c % 5 = 0 then ([2 * (c / 5)], [2 * (c / 5)])
  else if c % 5 = 1 then ((look ls (c / 5)).2, (look ls (c / 5)).1)
  else if c % 5 = 2 then stepTrans ls (c / 5)
  else if c % 5 = 3 then stepCongr ls (c / 5)
  else stepAx ls (c / 5)

def runFrom (P : List Line) (L : List ℕ) : List Line := L.foldl (fun ls c => ls ++ [step ls c]) P

def out (k : ℕ) : ℕ :=
  let p := look (runFrom [] (Denumerable.ofNat (List ℕ) k)) 0
  Nat.pair (Encodable.encode p.1) (Encodable.encode p.2) + 1

theorem look_prim : Primrec₂ look := by
  unfold look
  refine (Primrec.list_getD _).comp Primrec.fst ?_
  exact Primrec.nat_sub.comp (Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.fst)
    (Primrec.const 1)) Primrec.snd

theorem opT_prim : Primrec fun p : List ℕ × List ℕ × List ℕ => opT p.1 p.2.1 p.2.2 := by
  unfold opT
  exact Primrec.list_cons.comp (Primrec.const 1)
    (Primrec.list_append.comp (Primrec.list_append.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

theorem opT_prim' {α : Type} [Primcodable α] {f g h : α → List ℕ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec h) : Primrec fun a => opT (f a) (g a) (h a) :=
  opT_prim.comp (hf.pair (hg.pair hh))

theorem look_prim' {f : List Line × ℕ → ℕ} (hf : Primrec f) :
    Primrec fun p : List Line × ℕ => look p.1 (f p) :=
  look_prim.comp Primrec.fst hf

theorem u1 : Primrec fun p : List Line × ℕ => p.2.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
theorem u2 : Primrec fun p : List Line × ℕ => p.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
theorem u21 : Primrec fun p : List Line × ℕ => p.2.unpair.2.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp u2)
theorem u22 : Primrec fun p : List Line × ℕ => p.2.unpair.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp u2)
theorem u221 : Primrec fun p : List Line × ℕ => p.2.unpair.2.unpair.2.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp u22)
theorem u222 : Primrec fun p : List Line × ℕ => p.2.unpair.2.unpair.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp u22)
theorem u2221 : Primrec fun p : List Line × ℕ => p.2.unpair.2.unpair.2.unpair.2.unpair.1 := Primrec.fst.comp (Primrec.unpair.comp u222)
theorem u2222 : Primrec fun p : List Line × ℕ => p.2.unpair.2.unpair.2.unpair.2.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp u222)

theorem stepAx_prim : Primrec₂ stepAx := by
  have hu := Primrec.fst.comp (look_prim' u1)
  have hv := Primrec.fst.comp (look_prim' u21)
  have hx := Primrec.fst.comp (look_prim' u221)
  have hy := Primrec.fst.comp (look_prim' u2221)
  have hz := Primrec.fst.comp (look_prim' u2222)
  exact (opT_prim' hu hv (opT_prim' hx hy hz)).pair
    (opT_prim' (opT_prim' hu hv hx) (opT_prim' hu hv hy) (opT_prim' hu hv hz))

theorem stepCongr_prim : Primrec₂ stepCongr := by
  have hp := look_prim' u1
  have hq := look_prim' u21
  have hw := look_prim' u22
  exact (opT_prim' (Primrec.fst.comp hp) (Primrec.fst.comp hq) (Primrec.fst.comp hw)).pair
    (opT_prim' (Primrec.snd.comp hp) (Primrec.snd.comp hq) (Primrec.snd.comp hw))

theorem stepTrans_prim : Primrec₂ stepTrans := by
  have hp := look_prim' u1
  have hq := look_prim' u2
  exact Primrec.ite (Primrec.eq.comp (Primrec.snd.comp hp) (Primrec.fst.comp hq))
    ((Primrec.fst.comp hp).pair (Primrec.snd.comp hq)) hp

theorem step_prim : Primrec₂ step := by
  have hm : Primrec fun p : List Line × ℕ => p.2 % 5 := Primrec.nat_mod.comp Primrec.snd (Primrec.const 5)
  have hd : Primrec fun p : List Line × ℕ => p.2 / 5 := Primrec.nat_div.comp Primrec.snd (Primrec.const 5)
  have hl := look_prim' hd
  have hz : Primrec fun p : List Line × ℕ => [2 * (p.2 / 5)] :=
    Primrec.list_cons.comp (Primrec.nat_mul.comp (Primrec.const 2) hd) (Primrec.const [])
  refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 0)) (hz.pair hz) ?_
  refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 1))
    ((Primrec.snd.comp hl).pair (Primrec.fst.comp hl)) ?_
  refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 2)) (stepTrans_prim.comp Primrec.fst hd) ?_
  exact Primrec.ite (Primrec.eq.comp hm (Primrec.const 3)) (stepCongr_prim.comp Primrec.fst hd)
    (stepAx_prim.comp Primrec.fst hd)

theorem out_comp : Computable out := by
  have hrun : Primrec fun k : ℕ => runFrom [] (Denumerable.ofNat (List ℕ) k) := by
    unfold runFrom
    exact Primrec.list_foldl (Primrec.ofNat (List ℕ)) (Primrec.const [])
      (h := fun _ p => p.1 ++ [step p.1 p.2]) (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (step_prim.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd)) (Primrec.const [])))
  have hl := look_prim.comp hrun (Primrec.const 0)
  unfold out
  exact (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.fst.comp hl))
    (Primrec.encode.comp (Primrec.snd.comp hl)))).to_comp


theorem tok_T (a b c : TernLang.Term ℕ) : tok (T a b c) = opT (tok a) (tok b) (tok c) := by
  exact tok_func _ _

def Good (p : Line) : Prop := ∃ s r : TernLang.Term ℕ, tok s = p.1 ∧ tok r = p.2 ∧ Deriv s r

theorem good_default : Good ([0], [0]) :=
  ⟨Language.Term.var 0, Language.Term.var 0, by simp [tok_var], by simp [tok_var], Deriv.refl _⟩

theorem look_good {ls : List Line} (h : ∀ q ∈ ls, Good q) (j : ℕ) : Good (look ls j) := by
  unfold look
  rw [List.getD_eq_getElem?_getD]
  cases hq : ls[ls.length - 1 - j]? with
  | none => exact good_default
  | some q => exact h q (List.mem_of_getElem? hq)

theorem step_good {ls : List Line} (h : ∀ q ∈ ls, Good q) (c : ℕ) : Good (step ls c) := by
  unfold step
  split_ifs
  · exact ⟨Language.Term.var (c / 5), Language.Term.var (c / 5), by simp [tok_var],
      by simp [tok_var], Deriv.refl _⟩
  · obtain ⟨s, r, h1, h2, hd⟩ := look_good h (c / 5)
    exact ⟨r, s, h2, h1, hd.symm⟩
  · unfold stepTrans
    split_ifs with he
    · obtain ⟨s, r, h1, h2, hd⟩ := look_good h (c / 5).unpair.1
      obtain ⟨s', r', h1', h2', hd'⟩ := look_good h (c / 5).unpair.2
      have : r = s' := tok_injective (by rw [h2, h1', he])
      subst this
      exact ⟨s, r', h1, h2', hd.trans hd'⟩
    · exact look_good h _
  · unfold stepCongr
    obtain ⟨s1, r1, a1, b1, d1⟩ := look_good h (c / 5).unpair.1
    obtain ⟨s2, r2, a2, b2, d2⟩ := look_good h (c / 5).unpair.2.unpair.1
    obtain ⟨s3, r3, a3, b3, d3⟩ := look_good h (c / 5).unpair.2.unpair.2
    refine ⟨T s1 s2 s3, T r1 r2 r3, by rw [tok_T, a1, a2, a3], by rw [tok_T, b1, b2, b3], ?_⟩
    refine Deriv.congr _ _ _ (fun i => ?_)
    fin_cases i
    · exact d1
    · exact d2
    · exact d3
  · unfold stepAx
    obtain ⟨u, -, hu, -⟩ := look_good h (c / 5).unpair.1
    obtain ⟨v, -, hv, -⟩ := look_good h (c / 5).unpair.2.unpair.1
    obtain ⟨x, -, hx, -⟩ := look_good h (c / 5).unpair.2.unpair.2.unpair.1
    obtain ⟨y, -, hy, -⟩ := look_good h (c / 5).unpair.2.unpair.2.unpair.2.unpair.1
    obtain ⟨z, -, hz, -⟩ := look_good h (c / 5).unpair.2.unpair.2.unpair.2.unpair.2
    refine ⟨_, _, ?_, ?_, Deriv.ax u v x y z⟩
    · simp only [tok_T, hu, hv, hx, hy, hz]
    · simp only [tok_T, hu, hv, hx, hy, hz]

theorem runFrom_good (L : List ℕ) : ∀ P : List Line, (∀ q ∈ P, Good q) →
    ∀ q ∈ runFrom P L, Good q := by
  induction L with
  | nil => intro P h; exact h
  | cons c L ih =>
    intro P h
    apply ih
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact h q hq
    · rw [List.mem_singleton] at hq
      subst hq
      exact step_good h c

def Ext (P Q : List Line) : Prop := ∃ L, runFrom P L = Q

theorem ext_refl (P : List Line) : Ext P P := ⟨[], rfl⟩

theorem ext_trans {P Q R : List Line} (h1 : Ext P Q) (h2 : Ext Q R) : Ext P R := by
  obtain ⟨L1, rfl⟩ := h1
  obtain ⟨L2, rfl⟩ := h2
  exact ⟨L1 ++ L2, by simp [runFrom, List.foldl_append]⟩

theorem ext_step (P : List Line) (c : ℕ) : Ext P (P ++ [step P c]) := ⟨[c], rfl⟩

theorem ext_prefix {P Q : List Line} (h : Ext P Q) : ∃ W, Q = P ++ W := by
  obtain ⟨L, rfl⟩ := h
  induction L generalizing P with
  | nil => exact ⟨[], by simp [runFrom]⟩
  | cons c L ih =>
    obtain ⟨W, hW⟩ := ih (P := P ++ [step P c])
    exact ⟨[step P c] ++ W, by simpa [runFrom] using hW⟩

theorem look_append {Q : List Line} (W : List Line) {i : ℕ} (hi : i < Q.length) :
    look (Q ++ W) (i + W.length) = look Q i := by
  unfold look
  rw [List.length_append]
  have : Q.length + W.length - 1 - (i + W.length) = Q.length - 1 - i := by omega
  rw [this, List.getD_append _ _ _ _ (by omega)]

theorem look_shift {Q Q' : List Line} (h : Ext Q Q') {i : ℕ} (hi : i < Q.length) :
    look Q' (i + (Q'.length - Q.length)) = look Q i ∧ i + (Q'.length - Q.length) < Q'.length := by
  obtain ⟨W, rfl⟩ := ext_prefix h
  simp only [List.length_append, Nat.add_sub_cancel_left]
  exact ⟨look_append W hi, by omega⟩

def Reach (P : List Line) (a : Line) : Prop := ∃ Q, Ext P Q ∧ look Q 0 = a ∧ 0 < Q.length

theorem reach_step {P Q : List Line} (h : Ext P Q) (c : ℕ) : Reach P (step Q c) := by
  refine ⟨Q ++ [step Q c], ext_trans h (ext_step Q c), ?_, by simp⟩
  unfold look
  simp

/-- Run two reachable lines one after the other. -/
theorem reach2 {a b : Line} (ha : ∀ P, Reach P a) (hb : ∀ P, Reach P b) (P : List Line) :
    ∃ Q i j, Ext P Q ∧ look Q i = a ∧ look Q j = b ∧ i < Q.length ∧ j < Q.length := by
  obtain ⟨Q1, e1, l1, p1⟩ := ha P
  obtain ⟨Q2, e2, l2, p2⟩ := hb Q1
  obtain ⟨s1, t1⟩ := look_shift e2 p1
  exact ⟨Q2, _, 0, ext_trans e1 e2, by rw [s1, l1], l2, t1, p2⟩

theorem reach_more {P Q : List Line} {b : Line} (hb : ∀ P, Reach P b) (e : Ext P Q) :
    ∃ Q', Ext P Q' ∧ Ext Q Q' ∧ look Q' 0 = b ∧ 0 < Q'.length := by
  obtain ⟨Q', e', l', p'⟩ := hb Q
  exact ⟨Q', ext_trans e e', e', l', p'⟩

theorem step1 (ls : List Line) (j : ℕ) : step ls (5 * j + 1) = ((look ls j).2, (look ls j).1) := by
  have h1 : (5 * j + 1) % 5 = 1 := by omega
  have h2 : (5 * j + 1) / 5 = j := by omega
  simp [step, h1, h2]

theorem step0 (ls : List Line) (j : ℕ) : step ls (5 * j) = ([2 * j], [2 * j]) := by
  have h1 : (5 * j) % 5 = 0 := by omega
  have h2 : (5 * j) / 5 = j := by omega
  simp [step, h1, h2]

theorem step2 (ls : List Line) (j : ℕ) : step ls (5 * j + 2) = stepTrans ls j := by
  have h1 : (5 * j + 2) % 5 = 2 := by omega
  have h2 : (5 * j + 2) / 5 = j := by omega
  simp [step, h1, h2]

theorem step3 (ls : List Line) (j : ℕ) : step ls (5 * j + 3) = stepCongr ls j := by
  have h1 : (5 * j + 3) % 5 = 3 := by omega
  have h2 : (5 * j + 3) / 5 = j := by omega
  simp [step, h1, h2]

theorem step4 (ls : List Line) (j : ℕ) : step ls (5 * j + 4) = stepAx ls j := by
  have h1 : (5 * j + 4) % 5 = 4 := by omega
  have h2 : (5 * j + 4) / 5 = j := by omega
  simp [step, h1, h2]

/-- One more reachable line, keeping a previously located line. -/
theorem keep {Q Q' : List Line} (e : Ext Q Q') {a : Line}
    (h : ∃ i, look Q i = a ∧ i < Q.length) : ∃ i, look Q' i = a ∧ i < Q'.length := by
  obtain ⟨i, hi, hl⟩ := h
  obtain ⟨s, t⟩ := look_shift e hl
  exact ⟨_, by rw [s, hi], t⟩

theorem congr3 {s1 r1 s2 r2 s3 r3 : List ℕ} (ha : ∀ P, Reach P (s1, r1))
    (hb : ∀ P, Reach P (s2, r2)) (hc : ∀ P, Reach P (s3, r3)) :
    ∀ P, Reach P (opT s1 s2 s3, opT r1 r2 r3) := by
  intro P
  obtain ⟨Q1, e1, l1, p1⟩ := ha P
  obtain ⟨Q2, e2, l2, p2⟩ := hb Q1
  obtain ⟨Q3, e3, l3, p3⟩ := hc Q2
  obtain ⟨i, hi, -⟩ := keep e3 (keep e2 ⟨0, l1, p1⟩)
  obtain ⟨j, hj, -⟩ := keep e3 ⟨0, l2, p2⟩
  have h := reach_step (ext_trans e1 (ext_trans e2 e3)) (5 * Nat.pair i (Nat.pair j 0) + 3)
  rw [step3] at h
  unfold stepCongr at h
  simp only [Nat.unpair_pair, hi, hj, l3] at h
  exact h

theorem refl_reach (s : TernLang.Term ℕ) : ∀ P, Reach P (tok s, tok s) := by
  induction s with
  | var i =>
    intro P
    have h := reach_step (ext_refl P) (5 * i)
    rw [step0] at h
    simpa [tok_var] using h
  | @func n f ts ih =>
    obtain rfl : n = 3 := f.down
    rw [tok_func]
    exact congr3 (ih 0) (ih 1) (ih 2)

theorem deriv_reach {s r : TernLang.Term ℕ} (h : Deriv s r) : ∀ P, Reach P (tok s, tok r) := by
  induction h with
  | refl s => exact refl_reach s
  | symm _ ih =>
    intro P
    obtain ⟨Q, e, l, -⟩ := ih P
    have h := reach_step e (5 * 0 + 1)
    rw [step1, l] at h
    exact h
  | trans _ _ ih1 ih2 =>
    intro P
    obtain ⟨Q1, e1, l1, p1⟩ := ih1 P
    obtain ⟨Q2, e2, l2, p2⟩ := ih2 Q1
    obtain ⟨i, hi, -⟩ := keep e2 ⟨0, l1, p1⟩
    have h := reach_step (ext_trans e1 e2) (5 * Nat.pair i 0 + 2)
    rw [step2] at h
    unfold stepTrans at h
    simp only [Nat.unpair_pair, hi, l2, if_true] at h
    exact h
  | @congr n f ts ts' _ ih =>
    obtain rfl : n = 3 := f.down
    rw [tok_func, tok_func]
    exact congr3 (ih 0) (ih 1) (ih 2)
  | ax u v x y z =>
    intro P
    rw [tok_T, tok_T, tok_T, tok_T, tok_T, tok_T]
    obtain ⟨Q1, e1, l1, p1⟩ := refl_reach u P
    obtain ⟨Q2, e2, l2, p2⟩ := refl_reach v Q1
    obtain ⟨Q3, e3, l3, p3⟩ := refl_reach x Q2
    obtain ⟨Q4, e4, l4, p4⟩ := refl_reach y Q3
    obtain ⟨Q5, e5, l5, p5⟩ := refl_reach z Q4
    obtain ⟨i1, h1, -⟩ := keep e5 (keep e4 (keep e3 (keep e2 ⟨0, l1, p1⟩)))
    obtain ⟨i2, h2, -⟩ := keep e5 (keep e4 (keep e3 ⟨0, l2, p2⟩))
    obtain ⟨i3, h3, -⟩ := keep e5 (keep e4 ⟨0, l3, p3⟩)
    obtain ⟨i4, h4, -⟩ := keep e5 ⟨0, l4, p4⟩
    have h := reach_step (ext_trans e1 (ext_trans e2 (ext_trans e3 (ext_trans e4 e5))))
      (5 * Nat.pair i1 (Nat.pair i2 (Nat.pair i3 (Nat.pair i4 0))) + 4)
    rw [step4] at h
    unfold stepAx at h
    simp only [Nat.unpair_pair, h1, h2, h3, h4, l5] at h
    exact h


def scanStep (tk : ℕ) (acc : Option ℕ) : Option ℕ :=
  acc.bind fun d => if tk = 1 then (if 3 ≤ d then some (d - 2) else none)
    else if tk % 2 = 0 then some (d + 1) else none

def scan (l : List ℕ) : Option ℕ := l.foldr scanStep (some 0)

def parseStep (tk : ℕ) (acc : Option (List (TernLang.Term ℕ))) : Option (List (TernLang.Term ℕ)) :=
  acc.bind fun st => if tk = 1 then
      (match st with
        | a :: b :: c :: rest => some (T a b c :: rest)
        | _ => none)
    else if tk % 2 = 0 then some (Language.Term.var (tk / 2) :: st) else none

def parse (l : List ℕ) : Option (List (TernLang.Term ℕ)) := l.foldr parseStep (some [])

theorem scanStep_map (tk : ℕ) (acc : Option (List (TernLang.Term ℕ))) :
    scanStep tk (acc.map List.length) = (parseStep tk acc).map List.length := by
  cases acc with
  | none => rfl
  | some st =>
    simp only [scanStep, parseStep, Option.map_some, Option.bind_some]
    by_cases h1 : tk = 1
    · simp only [h1, if_true]
      match st with
      | a :: b :: c :: rest =>
        simp only [List.length_cons, Option.map_some]
        rw [if_pos (by omega)]
        congr 1
      | [] => rfl
      | [_] => rfl
      | [_, _] => rfl
    · simp only [h1, if_false]
      by_cases h2 : tk % 2 = 0
      · simp [h2]
      · simp [h2]

theorem scan_eq (l : List ℕ) : scan l = (parse l).map List.length := by
  induction l with
  | nil => rfl
  | cons tk l ih =>
    change scanStep tk (scan l) = (parseStep tk (parse l)).map List.length
    rw [ih, scanStep_map]

theorem parse_tok_append (s : TernLang.Term ℕ) : ∀ rest : List ℕ,
    parse (tok s ++ rest) = (parse rest).map (s :: ·) := by
  induction s with
  | var i =>
    intro rest
    simp only [tok_var, List.singleton_append, parse, List.foldr_cons]
    cases List.foldr parseStep (some []) rest with
    | none => rfl
    | some st =>
      have h : 2 * i ≠ 1 := by omega
      have h2 : 2 * i % 2 = 0 := by omega
      have h3 : 2 * i / 2 = i := by omega
      simp [parseStep, h, h2, h3]
  | @func n f ts ih =>
    intro rest
    obtain rfl : n = 3 := f.down
    rw [tok_func]
    simp only [List.cons_append, List.append_assoc]
    have e : parse (1 :: (tok (ts 0) ++ (tok (ts 1) ++ (tok (ts 2) ++ rest)))) =
        parseStep 1 (parse (tok (ts 0) ++ (tok (ts 1) ++ (tok (ts 2) ++ rest)))) := rfl
    rw [e, ih 0, ih 1, ih 2]
    cases parse rest with
    | none => rfl
    | some st =>
      simp only [Option.map_some, parseStep, Option.bind_some, if_true]
      congr 2
      unfold T
      congr 1
      funext i
      fin_cases i <;> rfl

theorem parse_sound (l : List ℕ) : ∀ st, parse l = some st → l = (st.map tok).flatten := by
  induction l with
  | nil =>
    intro st h
    simp only [parse, List.foldr_nil, Option.some.injEq] at h
    subst h
    rfl
  | cons tk l ih =>
    intro st h
    simp only [parse, List.foldr_cons] at h
    change parseStep tk (parse l) = some st at h
    cases hp : parse l with
    | none => rw [hp] at h; simp [parseStep] at h
    | some st0 =>
      rw [hp] at h
      have := ih st0 hp
      simp only [parseStep, Option.bind_some] at h
      split_ifs at h with h1 h2
      · match st0, h with
        | a :: b :: c :: rest, h =>
          simp only [Option.some.injEq] at h
          subst h h1
          rw [this]
          simp [tok_T, opT]
      · simp only [Option.some.injEq] at h
        subst h
        rw [this]
        have : tk = 2 * (tk / 2) := by omega
        simp [tok_var, ← this]

def IsTok (l : List ℕ) : Prop := ∃ s, tok s = l

theorem isTok_iff (l : List ℕ) : IsTok l ↔ scan l = some 1 := by
  rw [scan_eq]
  constructor
  · rintro ⟨s, rfl⟩
    have := parse_tok_append s []
    simp only [List.append_nil] at this
    rw [this]
    rfl
  · intro h
    cases hp : parse l with
    | none => rw [hp] at h; simp at h
    | some st =>
      rw [hp] at h
      simp only [Option.map_some, Option.some.injEq] at h
      match st, h, hp with
      | [s], _, hp => exact ⟨s, by simpa using (parse_sound l [s] hp).symm⟩

theorem scan_prim : Primrec scan := by
  unfold scan
  have hs : Primrec₂ scanStep := by
    unfold scanStep
    refine Primrec.option_bind Primrec.snd ?_
    refine Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1)) ?_ ?_
    · exact Primrec.ite (Primrec.nat_le.comp (Primrec.const 3) Primrec.snd)
        (Primrec.option_some.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 2)))
        (Primrec.const none)
    · exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.const 2)) (Primrec.const 0))
        (Primrec.option_some.comp (Primrec.succ.comp Primrec.snd)) (Primrec.const none)
  exact Primrec.list_foldr Primrec.id (Primrec.const (some 0)) (h := fun _ p => scanStep p.1 p.2)
    (hs.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

/-- The equational theory, read on Gödel numbers of pairs of terms (non-codes are rejected). -/
def EqThy (n : ℕ) : Prop :=
  match Encodable.decode₂ (TernLang.Term ℕ × TernLang.Term ℕ) n with
  | some p => HoldsInVariety p.1 p.2
  | none => False

/-- Derivability, read on Gödel numbers of pairs of terms. -/
def DerivCode (n : ℕ) : Prop :=
  match Encodable.decode₂ (TernLang.Term ℕ × TernLang.Term ℕ) n with
  | some p => Deriv p.1 p.2
  | none => False

/-- The range of a computable enumerator (with `0` meaning no output) is r.e. -/
theorem re_of_enum {e : ℕ → ℕ} (he : Computable e) {P : ℕ → Prop}
    (hP : ∀ n, P n ↔ ∃ k, e k = n + 1) : REPred P := by
  have hg : Computable₂ fun n k : ℕ => decide (e k = n + 1) :=
    (Primrec.eq (α := ℕ)).decide.to_comp.comp (he.comp Computable.snd) (Computable.succ.comp Computable.fst)
  have hr : Partrec fun n : ℕ => Nat.rfind fun k => Part.some (decide (e k = n + 1)) :=
    Partrec.rfind (hg.partrec₂)
  have : Partrec fun n : ℕ => (Nat.rfind fun k => Part.some (decide (e k = n + 1))).map
      (fun _ => ()) := hr.map (Computable.const ()).to₂
  refine this.of_eq (fun n => ?_)
  apply Part.ext'
  · simp only [Part.map_Dom, Part.assert, hP]
    constructor
    · intro h
      obtain ⟨k, hk, -⟩ := Nat.rfind_dom'.mp h
      exact ⟨⟨k, by simpa using hk⟩, trivial⟩
    · rintro ⟨⟨k, hk⟩, -⟩
      exact Nat.rfind_dom'.mpr ⟨k, by simpa using hk, fun _ => trivial⟩
  · intros
    rfl

/-- The replay machine enumerates exactly the codes of derivable pairs. -/
theorem derivCode_enum : ∃ e : ℕ → ℕ, Computable e ∧ ∀ n, DerivCode n ↔ ∃ k, e k = n + 1 := by
  refine ⟨out, out_comp, fun n => ?_⟩
  unfold DerivCode
  constructor
  · intro h
    match hd : Encodable.decode₂ (TernLang.Term ℕ × TernLang.Term ℕ) n, h with
    | some p, h =>
      have hn : Encodable.encode p = n := Encodable.mem_decode₂.mp hd
      obtain ⟨Q, ⟨L, hL⟩, l, -⟩ := deriv_reach h []
      refine ⟨Encodable.encode L, ?_⟩
      simp only [out, Denumerable.ofNat_encode, hL, l]
      rw [← hn, ← encode_term, ← encode_term]
      rfl
    | none, h => exact h.elim
  · rintro ⟨k, hk⟩
    obtain ⟨s, r, h1, h2, hd⟩ :=
      look_good (runFrom_good (Denumerable.ofNat (List ℕ) k) [] (by simp)) 0
    simp only [out] at hk
    rw [← h1, ← h2, ← encode_term, ← encode_term] at hk
    have hn : n = Encodable.encode (s, r) := by
      have : Encodable.encode (s, r) = Nat.pair (Encodable.encode s) (Encodable.encode r) := rfl
      omega
    rw [hn, Encodable.encodek₂]
    exact hd

theorem derivCode_re : REPred DerivCode := by
  obtain ⟨e, he, hP⟩ := derivCode_enum
  exact re_of_enum he hP

/-- Positive half: the equational theory is recursively enumerable
(Birkhoff completeness plus enumeration of derivations, both proved above). -/
theorem eqThy_re : REPred EqThy := by
  refine derivCode_re.of_eq (fun n => ?_)
  unfold DerivCode EqThy
  cases Encodable.decode₂ (TernLang.Term ℕ × TernLang.Term ℕ) n with
  | none => exact Iff.rfl
  | some p => exact (holds_iff_deriv p.1 p.2).symm

/-- Numbers that are not Gödel numbers of a pair of terms. -/
def NonCode (n : ℕ) : Prop := Encodable.decode₂ (TernLang.Term ℕ × TernLang.Term ℕ) n = none

/-- Gödel numbers of pairs of terms whose identity fails in some ternary SD algebra. -/
def Fails (n : ℕ) : Prop :=
  ∃ p, Encodable.decode₂ (TernLang.Term ℕ × TernLang.Term ℕ) n = some p ∧ ¬ HoldsInVariety p.1 p.2

/-- Interleave two computable enumerators. -/
theorem enum_or {P Q : ℕ → Prop}
    (hP : ∃ e : ℕ → ℕ, Computable e ∧ ∀ n, P n ↔ ∃ k, e k = n + 1)
    (hQ : ∃ e : ℕ → ℕ, Computable e ∧ ∀ n, Q n ↔ ∃ k, e k = n + 1) :
    ∃ e : ℕ → ℕ, Computable e ∧ ∀ n, (P n ∨ Q n) ↔ ∃ k, e k = n + 1 := by
  obtain ⟨e1, h1, p1⟩ := hP
  obtain ⟨e2, h2, p2⟩ := hQ
  refine ⟨fun k => cond (decide (k % 2 = 0)) (e1 (k / 2)) (e2 (k / 2)), ?_, fun n => ?_⟩
  · have hd : Computable fun k : ℕ => k / 2 :=
      (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp
    exact Computable.cond
      ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 0)).decide.to_comp)
      (h1.comp hd) (h2.comp hd)
  · rw [p1, p2]
    constructor
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · refine ⟨2 * k, ?_⟩
        have a : (2 * k) % 2 = 0 := by omega
        have b : (2 * k) / 2 = k := by omega
        simp [a, b, hk]
      · refine ⟨2 * k + 1, ?_⟩
        have a : (2 * k + 1) % 2 = 1 := by omega
        have b : (2 * k + 1) / 2 = k := by omega
        simp [a, b, hk]
    · rintro ⟨k, hk⟩
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · left
        exact ⟨k / 2, by simpa [h] using hk⟩
      · right
        exact ⟨k / 2, by simpa [h] using hk⟩

def isCode (n : ℕ) : Bool :=
  decide (scan (Denumerable.ofNat (List ℕ) n.unpair.1) = some 1) &&
    decide (scan (Denumerable.ofNat (List ℕ) n.unpair.2) = some 1)

theorem isCode_prim : Primrec isCode := by
  unfold isCode
  have h1 : Primrec fun n : ℕ => scan (Denumerable.ofNat (List ℕ) n.unpair.1) :=
    scan_prim.comp ((Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair))
  have h2 : Primrec fun n : ℕ => scan (Denumerable.ofNat (List ℕ) n.unpair.2) :=
    scan_prim.comp ((Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair))
  exact Primrec.and.comp (Primrec.eq.comp h1 (Primrec.const (some 1))).decide
    (Primrec.eq.comp h2 (Primrec.const (some 1))).decide

theorem code_iff (n : ℕ) :
    (∃ p : TernLang.Term ℕ × TernLang.Term ℕ, Encodable.encode p = n) ↔ isCode n = true := by
  unfold isCode
  simp only [Bool.and_eq_true, decide_eq_true_eq, ← isTok_iff]
  constructor
  · rintro ⟨⟨s, r⟩, rfl⟩
    have e : Encodable.encode (s, r) = Nat.pair (Encodable.encode (tok s)) (Encodable.encode (tok r)) := by
      rw [← encode_term, ← encode_term]; rfl
    rw [e, Nat.unpair_pair]
    simp only [Denumerable.ofNat_encode]
    exact ⟨⟨s, rfl⟩, ⟨r, rfl⟩⟩
  · rintro ⟨⟨s, hs⟩, ⟨r, hr⟩⟩
    refine ⟨(s, r), ?_⟩
    have e : Encodable.encode (s, r) = Nat.pair (Encodable.encode (tok s)) (Encodable.encode (tok r)) := by
      rw [← encode_term, ← encode_term]; rfl
    rw [e, hs, hr, Denumerable.encode_ofNat, Denumerable.encode_ofNat, Nat.pair_unpair]

theorem nonCode_iff (n : ℕ) : NonCode n ↔ isCode n = false := by
  rw [← Bool.not_eq_true, ← code_iff]
  unfold NonCode
  constructor
  · rintro h ⟨p, rfl⟩
    rw [Encodable.encodek₂] at h
    exact Option.some_ne_none _ h
  · intro h
    cases hd : Encodable.decode₂ (TernLang.Term ℕ × TernLang.Term ℕ) n with
    | none => rfl
    | some p => exact (h ⟨p, Encodable.mem_decode₂.mp hd⟩).elim


/-- Non-codes can be enumerated: deciding whether a number codes a pair of terms is Polish-notation
well-formedness of two token lists (the depth scan above). -/
theorem nonCode_enum : ∃ e : ℕ → ℕ, Computable e ∧ ∀ n, NonCode n ↔ ∃ k, e k = n + 1 := by
  refine ⟨fun k => cond (isCode k) 0 (k + 1), ?_, fun n => ?_⟩
  · exact (Primrec.cond isCode_prim (Primrec.const 0) Primrec.succ).to_comp
  · rw [nonCode_iff]
    constructor
    · intro h
      exact ⟨n, by simp [h]⟩
    · rintro ⟨k, hk⟩
      cases hc : isCode k with
      | true => simp [hc] at hk
      | false =>
        simp only [hc, cond_false, Nat.add_right_cancel_iff] at hk
        subst hk
        exact hc

abbrev Tr := TernLang.Term ℕ

theorem tri_ind {P : Tr → Prop} (v : ∀ i, P (.var i))
    (t : ∀ a b c, P a → P b → P c → P (T a b c)) (s : Tr) : P s := by
  induction s with
  | var i => exact v i
  | func f ts ih =>
    obtain ⟨rfl⟩ := f
    have h : Language.Term.func (L := TernLang) ⟨rfl⟩ ts = T (ts 0) (ts 1) (ts 2) := by
      unfold T
      congr 1
      funext i
      fin_cases i <;> rfl
    rw [h]
    exact t _ _ _ (ih 0) (ih 1) (ih 2)

def foldTri {A : Type} (f : A → A → A → A) (ν : ℕ → A) (s : Tr) : A :=
  letI : TernLang.Structure A := ternStructure f
  s.realize ν

theorem foldTri_T {A : Type} (f : A → A → A → A) (ν : ℕ → A) (a b c : Tr) :
    foldTri f ν (T a b c) = f (foldTri f ν a) (foldTri f ν b) (foldTri f ν c) := rfl

inductive Exp : Tr → Tr → Prop
  | refl (s) : Exp s s
  | trans {s r q} : Exp s r → Exp r q → Exp s q
  | node {a a' b b' c c'} : Exp a a' → Exp b b' → Exp c c' → Exp (T a b c) (T a' b' c')
  | grow (a b x y z) : Exp (T a b (T x y z)) (T (T a b x) (T a b y) (T a b z))

theorem Exp.deriv {s r} (h : Exp s r) : Deriv s r := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ha hb => exact ha.trans hb
  | grow => exact .ax _ _ _ _ _
  | node _ _ _ ha hb hc =>
    refine .congr _ _ _ (fun i => ?_)
    fin_cases i
    · exact ha
    · exact hb
    · exact hc

/-- Distribute a single translation all the way down to the leaves. -/
def push (a b : Tr) : Tr → Tr := foldTri T (fun i => T a b (.var i))

theorem push_T (a b x y z) :
    push a b (T x y z) = T (push a b x) (push a b y) (push a b z) := rfl

theorem to_push (a b c) : Exp (T a b c) (push a b c) := by
  induction c using tri_ind with
  | v => exact .refl _
  | t x y z hx hy hz => exact (Exp.grow a b x y z).trans (.node hx hy hz)

theorem push_left {a b a' b'} (ha : Exp a a') (hb : Exp b b') (c) :
    Exp (push a b c) (push a' b' c) := by
  induction c using tri_ind with
  | v => exact .node ha hb (.refl _)
  | t x y z hx hy hz => exact .node hx hy hz

theorem push_right (a b) {s r} (h : Exp s r) : Exp (push a b s) (push a b r) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ h k => exact h.trans k
  | node _ _ _ h k l => exact .node h k l
  | grow => exact .grow _ _ _ _ _

theorem push_mono {a b c a' b' c'} (ha : Exp a a') (hb : Exp b b') (hc : Exp c c') :
    Exp (push a b c) (push a' b' c') :=
  (push_left ha hb c).trans (push_right a' b' hc)

theorem push_push (a b x y z) :
    Exp (push a b (push x y z)) (push (push a b x) (push a b y) (push a b z)) := by
  induction z using tri_ind with
  | v i => exact to_push (push a b x) (push a b y) (push a b (.var i))
  | t u v w h k l => exact .node h k l

def develop : Tr → Tr := foldTri push Language.Term.var

theorem develop_T (a b c) :
    develop (T a b c) = push (develop a) (develop b) (develop c) := rfl

theorem develops (s) : Exp s (develop s) := by
  induction s using tri_ind with
  | v => exact .refl _
  | t a b c ha hb hc => exact (Exp.node ha hb hc).trans (to_push _ _ _)

theorem Exp.developsTo {s r} (h : Exp s r) : Exp (develop s) (develop r) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ h k => exact h.trans k
  | node _ _ _ h k l => exact push_mono h k l
  | grow => exact push_push _ _ _ _ _

theorem Exp.iter {s r} (h : Exp s r) (n : ℕ) : Exp (develop^[n] s) (develop^[n] r) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.developsTo

theorem iter_node (a b c : Tr) (n : ℕ) :
    Exp (T (develop^[n] a) (develop^[n] b) (develop^[n] c)) (develop^[n] (T a b c)) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact (to_push _ _ _).trans ih.developsTo

theorem iter_more (s : Tr) {n m : ℕ} (h : n ≤ m) : Exp (develop^[n] s) (develop^[m] s) := by
  induction h with
  | refl => exact .refl _
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (develops _)

/-- An expansion can be overtaken by repeated complete developments. -/
theorem Exp.cofinal {s r} (h : Exp s r) : ∃ n : ℕ, Exp r (develop^[n] s) := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | trans _ _ ih jk =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, hn⟩ := jk
    exact ⟨n + m, by rw [Function.iterate_add_apply]; exact hn.trans (hm.iter n)⟩
  | node _ _ _ ih jk kl =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, hn⟩ := jk
    obtain ⟨p, hp⟩ := kl
    refine ⟨m+n+p, (Exp.node (hm.trans (iter_more _ ?_)) (hn.trans (iter_more _ ?_))
      (hp.trans (iter_more _ ?_))).trans (iter_node _ _ _ (m+n+p))⟩ <;> omega
  | grow a b x y z =>
    refine ⟨1, ?_⟩
    change Exp _ (push (develop a) (develop b) (push (develop x) (develop y) (develop z)))
    refine (Exp.node (develops (T a b x)) (develops (T a b y)) (develops (T a b z))).trans ?_
    exact push_right _ _ (to_push _ _ _)

theorem Exp.join {s r q} (h : Exp s r) (k : Exp s q) :
    ∃ w, Exp r w ∧ Exp q w := by
  obtain ⟨n, hn⟩ := h.cofinal
  exact ⟨_, hn.trans (k.iter n), iter_more q (n := 0) (Nat.zero_le n)⟩

theorem common_expansion {s r} (h : Deriv s r) : ∃ w, Exp s w ∧ Exp r w := by
  induction h with
  | refl s => exact ⟨s, .refl _, .refl _⟩
  | symm _ ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    exact ⟨w, hw', hw⟩
  | trans _ _ ih jk =>
    obtain ⟨u, hu, hu'⟩ := ih
    obtain ⟨v, hv, hv'⟩ := jk
    obtain ⟨w, hw, hw'⟩ := hu'.join hv
    exact ⟨w, hu.trans hw, hv'.trans hw'⟩
  | ax => exact ⟨_, .grow _ _ _ _ _, .refl _⟩
  | congr f ts ts' _ ih =>
    obtain ⟨rfl⟩ := f
    have hT (u : Fin 3 → Tr) : Language.Term.func (L := TernLang) ⟨rfl⟩ u =
        T (u 0) (u 1) (u 2) := by
      unfold T
      congr 1
      funext i
      fin_cases i <;> rfl
    obtain ⟨x, hx, hx'⟩ := ih 0
    obtain ⟨y, hy, hy'⟩ := ih 1
    obtain ⟨z, hz, hz'⟩ := ih 2
    rw [hT ts, hT ts']
    exact ⟨T x y z, .node hx hy hz, .node hx' hy' hz'⟩


/- We use a shifted conjugation model of binary left distributivity to
exclude cycles of first arguments. The crossing acts on a stream of
involutions. -/
namespace Cross

abbrev W := List ℕ
abbrev Mirror := {f : W → W // Function.Involutive f}
abbrev Seq := ℕ → Mirror
abbrev B := Equiv.Perm Seq

def act (a b : Mirror) : Mirror :=
  ⟨fun w => a.val (b.val (a.val w)), by
    intro w
    simp only [a.property _, b.property _]⟩

theorem undo (a b : Mirror) : act a (act a b) = b := by
  apply Subtype.ext
  funext w
  simp only [act, a.property _]

theorem act_ld (a b c : Mirror) : act a (act b c) = act (act a b) (act a c) := by
  apply Subtype.ext
  funext w
  simp only [act, a.property _]

def add (a : Mirror) (s : Seq) : Seq
  | 0 => a
  | n+1 => s n

def rest (s : Seq) : Seq := fun n => s (n+1)

theorem eta (s : Seq) : add (s 0) (rest s) = s := by
  funext n
  cases n <;> rfl

theorem splitSeq {P : Seq → Prop} (h : ∀ a s, P (add a s)) (s : Seq) : P s :=
  (eta s) ▸ h (s 0) (rest s)

def shift : B →* B where
  toFun f :=
    { toFun := fun s => add (s 0) (f (rest s))
      invFun := fun s => add (s 0) (f.symm (rest s))
      left_inv := by intro s; exact (congrArg (add (s 0)) (f.symm_apply_apply (rest s))).trans (eta s)
      right_inv := by intro s; exact (congrArg (add (s 0)) (f.apply_symm_apply (rest s))).trans (eta s) }
  map_one' := by apply Equiv.ext; exact eta
  map_mul' := by intros; apply Equiv.ext; intro; rfl

def R : B where
  toFun s := add (act (s 0) (s 1)) (add (s 0) (rest (rest s)))
  invFun s := add (s 1) (add (act (s 1) (s 0)) (rest (rest s)))
  left_inv := by
    apply splitSeq
    intro a
    apply splitSeq
    intro b s
    exact congrArg (fun x => add a (add x s)) (undo a b)
  right_inv := by
    apply splitSeq
    intro a
    apply splitSeq
    intro b s
    exact congrArg (fun x => add x (add b s)) (undo b a)

theorem braid : R * shift R * R = shift R * R * shift R := by
  apply Equiv.ext
  apply splitSeq
  intro a
  apply splitSeq
  intro b
  apply splitSeq
  intro c s
  exact congrArg (fun x => add x (add (act a b) (add a s))) (act_ld a b c).symm

theorem distant (f : B) : R * shift (shift f) = shift (shift f) * R := by
  apply Equiv.ext
  intro
  rfl

def op (a b : B) : B := a * shift b * R * (shift a)⁻¹

theorem ld (x y z : B) : op x (op y z) = op (op x y) (op x z) := by
  unfold op
  simp only [map_mul, map_inv]
  have h (f : B) : (shift (shift f))⁻¹ * R = R * (shift (shift f))⁻¹ := by
    simpa only [map_inv] using (distant f⁻¹).symm
  simp only [mul_inv_rev, inv_inv]
  group
  simp only [mul_assoc]
  have move (f g : B) : (shift (shift f))⁻¹ * (R * g) = R * ((shift (shift f))⁻¹ * g) := by
    rw [← mul_assoc, h, mul_assoc]
  simp only [zpow_neg_one]
  rw [move y, move x, inv_mul_cancel_left, ← mul_assoc R (shift (shift z)), distant z]
  have slide (g : B) : R * (shift R * (R * g)) = shift R * (R * (shift R * g)) := by
    simpa only [mul_assoc] using congrArg (· * g) braid
  rw [mul_assoc (shift (shift z)), slide, mul_inv_cancel_left]

end Cross

namespace Cross

/-- A frame assigns disjoint regions to the mirrors, avoiding the empty word
and a reserved region U. -/
def Zone (a : Mirror) (A : Set W) : Prop :=
  [] ∉ A ∧ ∀ w, w ∉ A → a.val w ∈ A

def Frame (U : Set W) (s : Seq) : Prop :=
  ∃ D : ℕ → Set W, (∀ n, Zone (s n) (D n)) ∧
    (∀ n w, w ∈ D n → w ∉ U) ∧ (∀ n m, n ≠ m → ∀ w, w ∈ D n → w ∉ D m)

theorem frame_add (U : Set W) (a : Mirror) (s : Seq) :
    Frame U (add a s) ↔ ∃ A, Zone a A ∧ (∀ w, w ∈ A → w ∉ U) ∧ Frame (U ∪ A) s := by
  constructor
  · rintro ⟨D, hz, hu, hd⟩
    refine ⟨D 0, hz 0, hu 0, fun n => D (n+1), fun n => hz (n+1), ?_,
      fun n m h => hd (n+1) (m+1) (by omega)⟩
    intro n w hw
    exact fun hx => hx.elim (hu _ w hw) (hd (n+1) 0 (by omega) w hw)
  · rintro ⟨A, ha, hau, D, hz, hu, hd⟩
    refine ⟨fun n => Nat.casesOn n A D, ?_, ?_, ?_⟩
    · rintro (_|n)
      · exact ha
      · exact hz n
    · rintro (_|n)
      · exact hau
      · exact fun w hw u => hu n w hw (.inl u)
    · rintro (_|n) (_|m) h
      · exact (h rfl).elim
      · exact fun w hw hm => hu m w hm (.inr hw)
      · exact fun w hw hm => hu n w hw (.inr hm)
      · exact hd n m (by omega)

def turn (a : Mirror) (B' : Set W) : Set W := {w | a.val w ∈ B'}

theorem exchange {a b : Mirror} {A C : Set W} (ha : Zone a A) (hc : Zone b C)
    (hd : ∀ w, w ∈ C → w ∉ A) :
    turn a C ⊆ A ∧ a.val [] ∉ turn a C ∧ Zone (act a b) (turn a C) ∧
    Zone a ((A \ turn a C) ∪ C) ∧ turn a C ∪ ((A \ turn a C) ∪ C) = A ∪ C := by
  have sub : turn a C ⊆ A := by
    intro w h
    by_contra hn
    exact hd _ h (ha.2 w hn)
  refine ⟨sub, ?_, ⟨fun h => ha.1 (sub h), ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · change a.val (a.val []) ∉ C
    rw [a.property _]
    exact hc.1
  · intro w hw
    change a.val (a.val (b.val (a.val w))) ∈ C
    rw [a.property _]
    exact hc.2 _ hw
  · exact fun h => h.elim (fun k => ha.1 k.1) hc.1
  · intro w hw
    by_cases h : w ∈ turn a C
    · exact .inr h
    · refine .inl ⟨ha.2 w (fun k => hw (.inl ⟨k,h⟩)), ?_⟩
      change a.val (a.val w) ∉ C
      rw [a.property _]
      exact fun k => hw (.inr k)
  · exact Set.Subset.antisymm (by intro w h; rcases h with h|(h|h)
                                  · exact .inl (sub h)
                                  · exact .inl h.1
                                  · exact .inr h)
      (by intro w h; by_cases hw : w ∈ turn a C
          · exact .inl hw
          · exact .inr (h.imp_left fun ha' => ⟨ha',hw⟩))

end Cross

namespace Cross

def Keeps (f : B) : Prop := ∀ U s, Frame U s → Frame U (f s)
def Valid (f : B) : Prop := Keeps f ∧ Keeps f⁻¹

theorem swap_frame (U : Set W) (a b : Mirror) (s : Seq) :
    Frame U (add a (add b s)) → Frame U (add b (add a s)) := by
  simp only [frame_add, Set.mem_union]
  rintro ⟨A,ha,hu,C,hc,hv,k⟩
  refine ⟨C,hc,fun w hw h => hv w hw (.inl h),A,ha,?_,?_⟩
  · exact fun w hw h => h.elim (hu w hw) (fun hh => hv w hh (.inr hw))
  · rwa [Set.union_right_comm]

theorem split_turn {U A : Set W} {a b : Mirror} {s : Seq}
    (ha : Zone a A) (hu : ∀ w, w ∈ A → w ∉ U) (h : Frame (U ∪ A) (add b s)) :
    ∃ D, D ⊆ A ∧ a.val [] ∉ D ∧ Zone (act a b) D ∧ Frame (U ∪ D) (add a s) := by
  obtain ⟨C,hc,hv,k⟩ := (frame_add _ _ _).mp h
  obtain ⟨sub,miss,hd,he,eq⟩ := exchange ha hc (fun w hw h' => hv w hw (.inr h'))
  refine ⟨_,sub,miss,hd,(frame_add _ _ _).mpr ⟨_,he,?_,?_⟩⟩
  · intro w hw
    rcases hw with hw|hw
    · exact fun h => h.elim (hu _ hw.1) hw.2
    · exact fun h => hv w hw (h.imp_right fun hg => sub hg)
  · rwa [Set.union_assoc, eq, ← Set.union_assoc]

theorem frame_R : Keeps R := by
  intro U
  apply splitSeq
  intro a
  apply splitSeq
  intro b s h
  obtain ⟨A,ha,hu,h'⟩ := (frame_add _ _ _).mp h
  obtain ⟨D,sub,_,hd,k⟩ := split_turn ha hu h'
  exact (frame_add U (act a b) (add a s)).mpr ⟨D,hd,fun w hw => hu w (sub hw),k⟩

theorem valid_R : Valid R := by
  refine ⟨frame_R, ?_⟩
  intro U
  apply splitSeq
  intro a
  apply splitSeq
  intro b s h
  exact swap_frame U (act b a) b s (frame_R _ _ (swap_frame U a b s h))

theorem keeps_shift {f : B} (h : Keeps f) : Keeps (shift f) := by
  intro U
  apply splitSeq
  intro a s hs
  obtain ⟨A,ha,hu,k⟩ := (frame_add _ _ _).mp hs
  exact (frame_add U a (f s)).mpr ⟨A,ha,hu,h _ _ k⟩

theorem Valid.up {f : B} (h : Valid f) : Valid (shift f) :=
  ⟨keeps_shift h.1, by rw [← map_inv]; exact keeps_shift h.2⟩

theorem Valid.inv {f : B} (h : Valid f) : Valid f⁻¹ :=
  ⟨h.2, by rw [inv_inv]; exact h.1⟩

theorem Valid.mul {f g : B} (h : Valid f) (k : Valid g) : Valid (f * g) := by
  refine ⟨fun U s hs => h.1 _ _ (k.1 U s hs), ?_⟩
  rw [mul_inv_rev]
  exact fun U s hs => k.2 _ _ (h.2 U s hs)

def value : Tr → B := foldTri (fun a _ c => op a c) (fun _ => 1)

theorem value_eq {s t} (h : Deriv s t) : value s = value t :=
  deriv_sound h B (fun a _ c => op a c) (fun a _ b _ c => ld a b c) (fun _ => 1)

theorem valid (s : Tr) : Valid (value s) := by
  induction s using tri_ind with
  | v => exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  | t a b c ha _ hc => exact ((ha.mul hc.up).mul valid_R).mul ha.up.inv

end Cross

namespace Cross

def Starts (s : Seq) (A : Set W) : Prop := Zone (s 0) A ∧ Frame A (rest s)

theorem starts_shift {f : B} (hf : Keeps f) {s A} (h : Starts s A) : Starts (shift f s) A :=
  ⟨h.1, hf _ _ h.2⟩

theorem starts_R {s A} (h : Starts s A) :
    ∃ D, D ⊆ A ∧ (s 0).val [] ∉ D ∧ Starts (R s) D := by
  have k : Frame (∅ ∪ A) (add (s 1) (rest (rest s))) := by
    rw [Set.empty_union]
    exact (eta (rest s)).symm ▸ h.2
  obtain ⟨D,sub,miss,hd,hf⟩ := split_turn h.1 (by simp) k
  rw [Set.empty_union] at hf
  exact ⟨D,sub,miss,hd,hf⟩

def oddHead (n : ℕ) : W → Bool
  | [] => false
  | i :: w => if n = i then !(oddHead n w) else false

def toggle (n : ℕ) (w : W) := if oddHead n w then w.tail else n :: w

theorem toggle_zone (n : ℕ) (w : W) (h : oddHead n w ≠ true) :
    oddHead n (toggle n w) = true := by
  simp [toggle,h,oddHead]

def initial (n : ℕ) : Mirror :=
  ⟨toggle n, by
    intro w
    by_cases hw : oddHead n w = true
    · cases w with
      | nil => contradiction
      | cons i w =>
        unfold toggle
        rw [if_pos hw]
        simp [oddHead] at hw
        simp [← hw.1, hw.2]
    · have k := toggle_zone n w hw
      unfold toggle at k ⊢
      rw [if_pos k, if_neg hw]
      rfl⟩

theorem initial_starts : Starts initial {w | oddHead 0 w = true} := by
  have zone (n) : Zone (initial n) {w | oddHead n w = true} :=
    ⟨by simp [oddHead], toggle_zone n⟩
  have disj (n m : ℕ) (h : n ≠ m) (w : W) (hw : oddHead n w = true) :
      oddHead m w ≠ true := by
    cases w with
    | nil => contradiction
    | cons i w =>
      simp [oddHead] at hw
      simp [oddHead, ← hw.1, Ne.symm h]
  exact ⟨zone 0, fun n => {w | oddHead (n+1) w = true}, fun n => zone (n+1),
    fun n => disj (n+1) 0 (by omega), fun n m h => disj (n+1) (m+1) (by omega)⟩

def Below (x y : B) : Prop :=
  ∀ s A, Starts s A → ∃ D, D ⊆ A ∧ (s 0).val [] ∉ D ∧ Starts (x.symm (y s)) D

theorem Below.trans {x y z} (h : Below x y) (k : Below y z) : Below x z := by
  intro s A hs
  obtain ⟨C,sub,miss,hc⟩ := k s A hs
  obtain ⟨D,sub',_,hd⟩ := h _ _ hc
  rw [Equiv.apply_symm_apply] at hd
  exact ⟨D,sub'.trans sub,fun hw => miss (sub' hw),hd⟩

theorem Below.ne {x y} (h : Below x y) : x ≠ y := by
  rintro rfl
  obtain ⟨D,_,miss,k⟩ := h _ _ initial_starts
  rw [Equiv.symm_apply_apply] at k
  exact miss (k.1.2 [] k.1.1)

theorem below_op {x y : B} (hx : Valid x) (hy : Valid y) : Below x (op x y) := by
  intro s A hs
  obtain ⟨D,sub,miss,hd⟩ := starts_R (starts_shift hx.inv.1 hs)
  refine ⟨D,sub,miss,?_⟩
  change Starts (x.symm (x (shift y (R (shift x⁻¹ s))))) D
  rw [Equiv.symm_apply_apply]
  exact starts_shift hy.1 hd

theorem below_T (x y z) : Below (value x) (value (T x y z)) := below_op (valid x) (valid z)

end Cross

open OMA.Mo289274.Cross hiding R

theorem T_inj {a b c x y z} (h : T a b c = T x y z) : a = x ∧ b = y ∧ c = z := by
  unfold T at h
  injection h with _ _ k
  exact ⟨congrFun k 0, congrFun k 1, congrFun k 2⟩

/-- A cut records the two inputs at a node on the first-argument path. -/
inductive Cut (a b : Tr) : Tr → Prop
  | here {x y z} : Deriv a x → Deriv b y → Cut a b (T x y z)
  | up {x y z} : Cut a b x → Cut a b (T x y z)

theorem cut_T {a b x y z} (h : Cut a b (T x y z)) :
    (Deriv a x ∧ Deriv b y) ∨ Cut a b x := by
  generalize he : T x y z = s at h
  cases h with
  | here ha hb =>
    obtain ⟨rfl,rfl,rfl⟩ := T_inj he
    exact .inl ⟨ha,hb⟩
  | up hc =>
    obtain ⟨rfl,rfl,rfl⟩ := T_inj he
    exact .inr hc

theorem Cut.persist {a b s r} (h : Cut a b s) (k : Exp s r) : Cut a b r := by
  induction k with
  | refl => exact h
  | trans _ _ ih jk => exact jk (ih h)
  | node hx hy _ ih _ _ =>
    rcases cut_T h with ⟨ha,hb⟩|ha
    · exact .here (ha.trans hx.deriv) (hb.trans hy.deriv)
    · exact .up (ih ha)
  | grow =>
    rcases cut_T h with ⟨ha,hb⟩|ha
    · exact .up (.here ha hb)
    · exact .up (.up ha)

theorem Cut.lower {a b s} (h : Cut a b s) : Below (value a) (value s) := by
  induction h with
  | here ha _ => rw [value_eq ha]; exact below_T _ _ _
  | up _ ih => exact ih.trans (below_T _ _ _)

theorem Cut.unique {a b p q s} (h : Cut a b s) (k : Cut p q s)
    (e : value a = value p) : Deriv a p ∧ Deriv b q := by
  induction h with
  | here ha hb =>
    rcases cut_T k with ⟨hp,hq⟩|hp
    · exact ⟨ha.trans hp.symm, hb.trans hq.symm⟩
    · exact (hp.lower.ne (e.symm.trans (value_eq ha))).elim
  | up h ih =>
    rcases cut_T k with ⟨hp,_⟩|hp
    · exact (h.lower.ne (e.trans (value_eq hp))).elim
    · exact ih hp

/-- Equal projected first inputs force both inputs to agree in the free algebra. -/
theorem recover_pair {a b c x y z} (h : Deriv (T a b c) (T x y z))
    (e : value a = value x) : Deriv a x ∧ Deriv b y := by
  obtain ⟨w, hw, hw'⟩ := common_expansion h
  have f : Cut a b (T a b c) := .here (.refl _) (.refl _)
  have g : Cut x y (T x y z) := .here (.refl _) (.refl _)
  exact (f.persist hw).unique (g.persist hw') e

namespace Ribbon

inductive Shape
  | tip
  | fork (s t : Shape)

open Shape

inductive Port (A B : Type)
  | L (a : A)
  | R (b : B)
  | F (a a' : A) (b : B)

namespace Port
variable {A B C D A' B' C' : Type}

def map (f : A → A') (g : B → B') : Port A B → Port A' B'
  | L a => L (f a)
  | R b => R (g b)
  | F a a' b => F (f a) (f a') (g b)

def rot : Port A (Port B C) → Port (Port A B) (Port A C)
  | L x => L (L x)
  | R (L y) => L (R y)
  | R (R z) => R (R z)
  | R (F y y' z) => F (R y) (R y') (R z)
  | F x x' (L y) => L (F x x' y)
  | F x x' (R z) => R (F x x' z)
  | F x x' (F y y' z) => F (F x x' y) (F x x' y') (F x x' z)

theorem map_id : (map id id : Port A B → Port A B) = id := by
  funext x; cases x <;> rfl

theorem map_comp {A'' B'' : Type} (f : A → A') (g : B → B') (h : A' → A'') (k : B' → B'') :
    map h k ∘ map f g = map (h ∘ f) (k ∘ g) := by
  funext x; cases x <;> rfl

theorem natural (f : A → A') (g : B → B') (h : C → C') :
    map (map f g) (map f h) ∘ rot = rot ∘ map f (map g h) := by
  funext x
  rcases x with a|(_|_|⟨_,_,_⟩)|⟨_,_,(_|_|⟨_,_,_⟩)⟩ <;> rfl

theorem pentagon :
    (rot ∘ map id rot ∘ rot : Port A (Port B (Port C D)) → _) =
      map rot rot ∘ rot ∘ map id rot := by
  funext x
  cases x with
  | L => rfl
  | R p => cases p with
    | L => rfl
    | R p => cases p <;> rfl
    | F _ _ p => cases p <;> rfl
  | F _ _ p => cases p with
    | L => rfl
    | R p => cases p <;> rfl
    | F _ _ p => cases p <;> rfl
end Port

def P : Shape → Type
  | tip => ℕ
  | fork a b => Port (P a) (P b)

open Port
inductive Path : (a b : Shape) → (P a → P b) → Prop
  | stay (a) : Path a a id
  | next {a b c f g} : Path a b f → Path b c g → Path a c (g ∘ f)
  | pair {a b c d f g} : Path a c f → Path b d g → Path (fork a b) (fork c d) (map f g)
  | step (a b c) : Path (fork a (fork b c)) (fork (fork a b) (fork a c)) rot

def distribute (a : Shape) : Shape → Shape
  | tip => fork a tip
  | fork b c => fork (distribute a b) (distribute a c)

def spread (a : Shape) : (b : Shape) → Port (P a) (P b) → P (distribute a b)
  | tip => id
  | fork b c => map (spread a b) (spread a c) ∘ rot

theorem spreading (a b) : Path (fork a b) (distribute a b) (spread a b) := by
  induction b with
  | tip => exact .stay _
  | fork b c h k => exact (Path.step _ _ _).next (.pair h k)

end Ribbon

namespace Ribbon
open Shape Port

theorem combine {A B C A' B' C' X Y X' Y' : Type}
    {f : A → A'} {g : B → B'} {h : C → C'} {p : X → X'} {q : Y → Y'}
    {u : Port A B → X} {v : Port A C → Y}
    {u' : Port A' B' → X'} {v' : Port A' C' → Y'}
    (ep : p ∘ u = u' ∘ map f g) (eq : q ∘ v = v' ∘ map f h) :
    map p q ∘ (map u v ∘ rot) = (map u' v' ∘ rot) ∘ map f (map g h) := by
  rw [← Function.comp_assoc,map_comp,ep,eq,← map_comp,Function.comp_assoc,natural,
    ← Function.comp_assoc]

theorem stretch {a b x y f g} (hf : Path a b f) (hg : Path x y g) :
    ∃ k, Path (distribute a x) (distribute b y) k ∧
      k ∘ spread a x = spread b y ∘ map f g := by
  have basic (z) : ∃ k, Path (distribute a z) (distribute b z) k ∧
      k ∘ spread a z = spread b z ∘ map f id := by
    induction z with
    | tip => exact ⟨_, .pair hf (.stay _), rfl⟩
    | fork u v ih jk =>
      obtain ⟨p,hp,ep⟩ := ih
      obtain ⟨q,hq,eq⟩ := jk
      refine ⟨_, .pair hp hq, ?_⟩
      have k := combine ep eq
      rw [map_id] at k
      exact k
  have right {u v j} (h : Path u v j) : ∃ k, Path (distribute b u) (distribute b v) k ∧
      k ∘ spread b u = spread b v ∘ map id j := by
    induction h with
    | stay z => exact ⟨_, .stay _, by rw [map_id]; rfl⟩
    | next _ _ ih jk =>
      obtain ⟨p,hp,ep⟩ := ih
      obtain ⟨q,hq,eq⟩ := jk
      refine ⟨_, hp.next hq, ?_⟩
      rw [Function.comp_assoc, ep, ← Function.comp_assoc, eq, Function.comp_assoc, map_comp]
      rfl
    | pair _ _ ih jk =>
      obtain ⟨p,hp,ep⟩ := ih
      obtain ⟨q,hq,eq⟩ := jk
      refine ⟨_, .pair hp hq, ?_⟩
      exact combine ep eq
    | step u v w =>
      refine ⟨_, .step _ _ _, ?_⟩
      funext z
      rcases z with a|(_|(_|_|⟨_,_,_⟩)|⟨_,_,(_|_|⟨_,_,_⟩)⟩)|⟨_,_,(_|(_|_|⟨_,_,_⟩)|⟨_,_,(_|_|⟨_,_,_⟩)⟩)⟩ <;> rfl
  obtain ⟨p,hp,ep⟩ := basic x
  obtain ⟨q,hq,eq⟩ := right hg
  refine ⟨_, hp.next hq, ?_⟩
  rw [Function.comp_assoc, ep, ← Function.comp_assoc, eq, Function.comp_assoc, map_comp]
  rfl

end Ribbon

namespace Ribbon
open Shape Port

def dev : Shape → Shape
  | tip => tip
  | fork a b => distribute (dev a) (dev b)

def delta : (s : Shape) → P s → P (dev s)
  | tip => id
  | fork a b => spread _ _ ∘ map (delta a) (delta b)

theorem full (s) : Path s (dev s) (delta s) := by
  induction s with
  | tip => exact .stay _
  | fork _ _ h k => exact (Path.pair h k).next (spreading _ _)

theorem fuse (a b c) : ∃ k, Path (distribute a (distribute b c))
    (distribute (distribute a b) (distribute a c)) k ∧
    k ∘ spread a (distribute b c) ∘ map id (spread b c) =
      spread (distribute a b) (distribute a c) ∘ map (spread a b) (spread a c) ∘ rot := by
  induction c with
  | tip =>
    refine ⟨_,spreading (distribute a b) (fork a tip),?_⟩
    funext z
    rcases z with x|(_|_|⟨_,_,_⟩)|⟨_,_,(_|_|⟨_,_,_⟩)⟩ <;> rfl
  | fork c d ih jk =>
    obtain ⟨p,hp,ep⟩ := ih
    obtain ⟨q,hq,eq⟩ := jk
    refine ⟨_,.pair hp hq,?_⟩
    funext z
    have h₁ := congrFun ep
    have h₂ := congrFun eq
    have tri {X Y : Type} {x x' y y' : X} {u u' : Y} (h : x = x') (j : y = y') (k : u = u') :
        F x y u = F x' y' u' := by rw [h,j,k]
    rcases z with x|(y|(c|d|⟨c,e,d⟩)|⟨y,w,(c|d|⟨c,e,d⟩)⟩)|⟨x,t,(y|(c|d|⟨c,e,d⟩)|⟨y,w,(c|d|⟨c,e,d⟩)⟩)⟩
    · exact congrArg L (h₁ (L x))
    · exact congrArg L (h₁ (R (L y)))
    · exact congrArg L (h₁ (R (R c)))
    · exact congrArg R (h₂ (R (R d)))
    · exact tri (h₁ (R (R c))) (h₁ (R (R e))) (h₂ (R (R d)))
    · exact congrArg L (h₁ (R (F y w c)))
    · exact congrArg R (h₂ (R (F y w d)))
    · exact tri (h₁ (R (F y w c))) (h₁ (R (F y w e))) (h₂ (R (F y w d)))
    · exact congrArg L (h₁ (F x t (L y)))
    · exact congrArg L (h₁ (F x t (R c)))
    · exact congrArg R (h₂ (F x t (R d)))
    · exact tri (h₁ (F x t (R c))) (h₁ (F x t (R e))) (h₂ (F x t (R d)))
    · exact congrArg L (h₁ (F x t (F y w c)))
    · exact congrArg R (h₂ (F x t (F y w d)))
    · exact tri (h₁ (F x t (F y w c))) (h₁ (F x t (F y w e))) (h₂ (F x t (F y w d)))


theorem Path.square {s t f} (h : Path s t f) :
    ∃ g, Path (dev s) (dev t) g ∧ g ∘ delta s = delta t ∘ f := by
  induction h with
  | stay a => exact ⟨_,.stay _,rfl⟩
  | next _ _ ih jk =>
    obtain ⟨_,hp,ep⟩ := ih
    obtain ⟨_,hq,eq⟩ := jk
    exact ⟨_,hp.next hq,by rw [Function.comp_assoc,ep,← Function.comp_assoc,eq,Function.comp_assoc]⟩
  | @pair a b c d f g _ _ ih jk =>
    obtain ⟨p,hp,ep⟩ := ih
    obtain ⟨q,hq,eq⟩ := jk
    obtain ⟨k,hk,ek⟩ := stretch hp hq
    refine ⟨_,hk,?_⟩
    change k ∘ (spread (dev a) (dev b) ∘ map (delta a) (delta b)) =
      (spread (dev c) (dev d) ∘ map (delta c) (delta d)) ∘ map f g
    rw [← Function.comp_assoc,ek,Function.comp_assoc,Function.comp_assoc,map_comp,map_comp,ep,eq]
  | step a b c =>
    obtain ⟨k,hk,ek⟩ := fuse (dev a) (dev b) (dev c)
    refine ⟨_,hk,?_⟩
    funext z
    have el := congrFun ek (map (delta a) (map (delta b) (delta c)) z)
    refine Eq.trans ?_ (el.trans ?_) <;>
      rcases z with x|(_|_|⟨_,_,_⟩)|⟨_,_,(_|_|⟨_,_,_⟩)⟩ <;> rfl


def Small {s t} (f : P s → P t) : Prop :=
  ∃ g, Path t (dev s) g ∧ g ∘ f = delta s

theorem Small.pair {s t a b f g} (h : @Small s t f) (k : @Small a b g) :
    @Small (fork s a) (fork t b) (map f g) := by
  obtain ⟨_,hp,ep⟩ := h
  obtain ⟨_,hq,eq⟩ := k
  refine ⟨_,(Path.pair hp hq).next (spreading _ _),?_⟩
  erw [Function.comp_assoc,map_comp,ep,eq]
  rfl


theorem little (a) : @Small a a id := ⟨_,full a,rfl⟩

theorem small_step (a b c) : @Small (fork a (fork b c)) (fork (fork a b) (fork a c)) rot := by
  obtain ⟨k,hk,ek⟩ := stretch (.stay (dev a)) (spreading (dev b) (dev c))
  refine ⟨_,(Path.pair (full _) (full _)).next hk,?_⟩
  funext z
  have el := congrFun ek (map (delta a) (map (delta b) (delta c)) z)
  refine Eq.trans ?_ (el.trans ?_) <;> rcases z with x|(_|_|⟨_,_,_⟩)|⟨_,_,(_|_|⟨_,_,_⟩)⟩ <;> rfl

inductive Chain : (a b : Shape) → (P a → P b) → Prop
  | one {a b f} : @Small a b f → Chain a b f
  | more {a b c f g} : Chain a b f → Chain b c g → Chain a c (g ∘ f)

theorem Path.chain {a b f} (h : Path a b f) : Chain a b f := by
  induction h with
  | stay => exact .one (little _)
  | next _ _ h k => exact h.more k
  | step => exact .one (small_step _ _ _)
  | @pair a b c d f g hf hg h k =>
    clear hf hg
    have l : Chain (fork a b) (fork c b) (map f id) := by
      clear k
      induction h with
      | one hf => exact .one (hf.pair (little _))
      | more _ _ ih jk =>
        have e := ih.more jk
        erw [map_comp] at e
        exact e
    have r : Chain (fork c b) (fork c d) (map id g) := by
      clear h l
      induction k with
      | one hg => exact .one ((little _).pair hg)
      | more _ _ ih jk =>
        have e := ih.more jk
        erw [map_comp] at e
        exact e
    have e := l.more r
    erw [map_comp] at e
    exact e

theorem Path.join {a b c f g} (h : Path a b f) (k : Path a c g) :
    ∃ d p q, Path b d p ∧ Path c d q ∧ p ∘ f = q ∘ g := by
  have ch := h.chain
  clear h
  induction ch generalizing c with
  | one hf =>
    obtain ⟨_,hp,ep⟩ := hf
    obtain ⟨_,hq,eq⟩ := k.square
    exact ⟨_,_,_,hp.next hq,full _,by rw [Function.comp_assoc,ep,eq]⟩
  | more _ _ ih jk =>
    obtain ⟨_,_,_,hp,hq,ep⟩ := ih k
    obtain ⟨_,_,_,hu,hv,eu⟩ := jk hp
    exact ⟨_,_,_,hu,hq.next hv,by rw [← Function.comp_assoc,eu,Function.comp_assoc,ep,Function.comp_assoc]⟩

end Ribbon

namespace Ribbon
open Shape Port

def Lab : Shape → Type
  | tip => ℕ
  | fork a b => Lab a × Lab b

def raw : (s : Shape) → Lab s → Tr
  | tip, i => .var i
  | fork a b, (x,y) => T (raw a x) (raw a x) (raw b y)

def readP : (s : Shape) → Lab s → P s → Tr
  | tip, i, v => .var (Nat.pair i v)
  | fork a _, (x,_), L p => readP a x p
  | fork _ b, (_,y), R p => readP b y p
  | fork a b, (x,y), F p q r => T (readP a x p) (readP a x q) (readP b y r)

theorem triC {a b c x y z} (ha : Deriv a x) (hb : Deriv b y) (hc : Deriv c z) :
    Deriv (T a b c) (T x y z) := by
  refine .congr _ _ _ (fun i => ?_)
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem Path.track {s t f} (h : Path s t f) (l : Lab s) :
    ∃ m : Lab t, Deriv (raw s l) (raw t m) ∧
      ∀ p, Deriv (readP s l p) (readP t m (f p)) := by
  induction h with
  | stay => exact ⟨l,.refl _,fun _ => .refl _⟩
  | next _ _ ih jk =>
    obtain ⟨m,hm,em⟩ := ih l
    obtain ⟨n,hn,en⟩ := jk m
    exact ⟨n,hm.trans hn,fun p => (em p).trans (en _)⟩
  | @pair a b c d f g _ _ ih jk =>
    change Lab a × Lab b at l
    obtain ⟨m,hm,em⟩ := ih l.1
    obtain ⟨n,hn,en⟩ := jk l.2
    refine ⟨(m,n),triC hm hm hn,?_⟩
    rintro (p|r|⟨p,q,r⟩)
    · exact em p
    · exact en r
    · exact triC (em p) (em q) (en r)
  | step a b c =>
    change Lab a × Lab b × Lab c at l
    refine ⟨((l.1,l.2.1),(l.1,l.2.2)),.ax _ _ _ _ _,?_⟩
    rintro (x|(_|_|⟨_,_,_⟩)|⟨_,_,(_|_|⟨_,_,_⟩)⟩) <;> first | exact .refl _ | exact .ax _ _ _ _ _

def lastV : Tr → ℕ := foldTri (fun _ _ n => n) id

theorem last_eq {a b} (h : Deriv a b) : lastV a = lastV b :=
  deriv_sound h ℕ (fun _ _ n => n) (by intro _ _ _ _ _; rfl) id

theorem raw_val (s) (l m : Lab s) : value (raw s l) = value (raw s m) := by
  induction s with
  | tip => rfl
  | fork a b ih jk =>
    change Lab a × Lab b at l m
    exact congrArg₂ op (ih l.1 m.1) (jk l.2 m.2)

theorem raw_inj (s) (l m : Lab s) (C : Tr → Tr)
    (hd : ∀ {x y}, Deriv x y → Deriv (C x) (C y))
    (hc : ∀ a b c, Deriv (C (T a b c)) (T (C a) (C b) (C c)))
    (hv : ∀ a b, value a = value b → value (C a) = value (C b))
    (hl : ∀ a, lastV (C a) = lastV a)
    (h : Deriv (C (raw s l)) (C (raw s m))) : l = m := by
  induction s generalizing C with
  | tip =>
    have k := last_eq h
    rw [hl,hl] at k
    exact k
  | fork a b ih jk =>
    change Lab a × Lab b at l m
    have e := (hc (raw a l.1) (raw a l.1) (raw b l.2)).symm.trans
      (h.trans (hc (raw a m.1) (raw a m.1) (raw b m.2)))
    have i := ih l.1 m.1 C hd hc hv hl (recover_pair e (hv _ _ (raw_val _ _ _))).1
    obtain ⟨u,v⟩ := l
    obtain ⟨u',v'⟩ := m
    change u = u' at i
    subst u'
    have j := jk v v' (fun z => C (T (raw a u) (raw a u) z))
      (fun k => hd (triC (.refl _) (.refl _) k))
      (fun x y z => (hd (.ax _ _ _ _ _)).trans (hc _ _ _))
      (fun x y k => hv _ _ (congrArg (op (value (raw a u))) k))
      (fun x => hl _) h
    rw [j]

end Ribbon

namespace Ribbon
open Shape Port

def tags (g : ℕ → ℕ) : (s : Shape) → Lab s → Lab s
  | tip,i => g i
  | fork a b,(x,y) => (tags g a x,tags g b y)

def gate (d : ℕ) (a b c : ℕ × Tr) : ℕ × Tr :=
  (c.1, if a.1 = d then T a.2 b.2 c.2 else c.2)

def run (d : ℕ) : Tr → ℕ × Tr := foldTri (gate d) fun i =>
  (i.unpair.1 % 2,.var (Nat.pair (i.unpair.1 / 2) i.unpair.2))

theorem run_eq (d) {s t} (h : Deriv s t) :
    (run d s).1 = (run d t).1 ∧ Deriv (run d s).2 (run d t).2 := by
  induction h with
  | refl => exact ⟨rfl,.refl _⟩
  | symm _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | trans _ _ ih jk => exact ⟨ih.1.trans jk.1,ih.2.trans jk.2⟩
  | congr f ts us _ ih =>
    obtain ⟨rfl⟩ := f
    let g (t : Fin 3 → Tr) := gate d (run d (t 0)) (run d (t 1)) (run d (t 2))
    refine ⟨(ih 2).1,?_⟩
    change Deriv (g ts).2 (g us).2
    simp only [g,gate,(ih 0).1]
    split
    · exact triC (ih 0).2 (ih 1).2 (ih 2).2
    · exact (ih 2).2
  | ax a b x y z =>
    have e (u v w) : run d (T u v w) = gate d (run d u) (run d v) (run d w) := rfl
    simp only [e,gate]
    split_ifs <;> first | exact ⟨trivial,.refl _⟩ | exact ⟨trivial,.ax _ _ _ _ _⟩

def tailVar (s : Shape) (l : Lab s) (p : P s) : Tr := .var (lastV (readP s l p))

theorem run_tags (d i : ℕ) (hi : i < 2) (s : Shape) (l : Lab s) (p : P s) :
    run d (readP s (tags (fun n => 2*n+i) s l) p) =
      (i,if i = d then readP s l p else tailVar s l p) := by
  induction s with
  | tip =>
    change ℕ at l p
    change ((Nat.pair (2*l+i) p).unpair.1 % 2,
      (Language.Term.var (L := TernLang) (Nat.pair ((Nat.pair (2*l+i) p).unpair.1 / 2)
        (Nat.pair (2*l+i) p).unpair.2))) = (i, if i = d then readP tip l p else readP tip l p)
    simp only [Nat.unpair_pair,ite_self,show (2*l+i)%2=i by omega,show (2*l+i)/2=l by omega]
    rfl
  | fork a b ih jk =>
    change Lab a × Lab b at l
    change Port (P a) (P b) at p
    cases p with
    | L p => exact ih _ _
    | R p => exact jk _ _
    | F p q r =>
      have e (x y z) : run d (T x y z) = gate d (run d x) (run d y) (run d z) := rfl
      obtain ⟨u,v⟩ := l
      simp only [tags,readP,e,ih,jk,gate]
      split <;> rfl

theorem var_ne {a b c i} (h : Deriv (T a b c) (.var i)) : False := by
  obtain ⟨w,k,j⟩ := common_expansion h
  have hv : ∀ {u v}, Exp u v → u = .var i → v = .var i := by
    intro u v e
    induction e with
    | refl => exact id
    | trans _ _ p q => exact fun k => q (p k)
    | node | grow => intro k; cases k
  have e : Cut a b w := (Cut.here (.refl _) (.refl _)).persist k
  rw [hv j rfl] at e
  cases e

theorem bare {a b x y i j} (h : Deriv (T a b (.var i)) (T x y (.var j))) :
    Deriv a x ∧ Deriv b y := by
  have fixed {u v} (k : Exp u v) : ∀ {a b i}, u = T a b (.var i) →
      ∃ p q, v = T p q (.var i) ∧ Deriv a p ∧ Deriv b q := by
    induction k with
    | refl => exact fun h => ⟨_,_,h,.refl _,.refl _⟩
    | trans _ _ ih jk =>
      intro a b i h
      obtain ⟨_,_,e,ea,eb⟩ := ih h
      obtain ⟨_,_,e',ec,ed⟩ := jk e
      exact ⟨_,_,e',ea.trans ec,eb.trans ed⟩
    | node hu hv hw _ _ _ =>
      intro a b i h
      obtain ⟨rfl,rfl,rfl⟩ := T_inj h
      have he : ∀ {u v}, Exp u v → u = .var i → v = .var i := by
        intro u v e
        induction e with
        | refl => exact id
        | trans _ _ p q => exact fun k => q (p k)
        | node | grow => intro k; cases k
      rw [he hw rfl]
      exact ⟨_,_,rfl,hu.deriv,hv.deriv⟩
    | grow => intro _ _ _ h; cases (T_inj h).2.2
  obtain ⟨_,k,j⟩ := common_expansion h
  obtain ⟨_,_,e,ea,eb⟩ := fixed k rfl
  obtain ⟨_,_,e',ec,ed⟩ := fixed j rfl
  obtain ⟨rfl,rfl,_⟩ := T_inj (e.symm.trans e')
  exact ⟨ea.trans ec.symm,eb.trans ed.symm⟩

end Ribbon

namespace Ribbon
open Shape Port

theorem rigid (s : Shape) (p q : P s)
    (h : ∀ l, Deriv (readP s l p) (readP s l q)) : p = q := by
  induction s with
  | tip =>
    have e := last_eq (h (0 : ℕ))
    change ℕ at p q
    change Nat.pair 0 p = Nat.pair 0 q at e
    have k := congrArg Nat.unpair e
    rw [Nat.unpair_pair,Nat.unpair_pair] at k
    exact (Prod.mk.inj k).2
  | fork a b ih jk =>
    have e (d) (x : Lab a) (y : Lab b) :=
      run_eq d (h (tags (fun n => 2*n+0) a x,tags (fun n => 2*n+1) b y))
    have ex (s : Shape) : Nonempty (Lab s) := by
      induction s with
      | tip => exact ⟨(0:ℕ)⟩
      | fork a b i j => exact ⟨(Classical.choice i, Classical.choice j)⟩
    let x₀ := Classical.choice (ex a)
    let y₀ := Classical.choice (ex b)
    have g (d u v w) : run d (T u v w) = gate d (run d u) (run d v) (run d w) := rfl
    change Port (P a) (P b) at p q
    cases p <;> cases q <;>
      simp only [readP,g,gate,run_tags _ 0 (by decide),run_tags _ 1 (by decide)] at e
    · exact congrArg L (ih _ _ fun x => by simpa using (e 0 x y₀).2)
    · exact absurd (e 0 x₀ y₀).1 (by decide)
    · exact absurd (e 0 x₀ y₀).1 (by decide)
    · exact absurd (e 0 x₀ y₀).1 (by decide)
    · exact congrArg R (jk _ _ fun y => by simpa using (e 1 x₀ y).2)
    · have k := (e 0 x₀ y₀).2.symm
      simp only [if_true, if_false, Nat.one_ne_zero] at k
      exact (var_ne k).elim
    · exact absurd (e 0 x₀ y₀).1 (by decide)
    · have k := (e 0 x₀ y₀).2
      simp only [if_true, if_false, Nat.one_ne_zero] at k
      exact (var_ne k).elim
    · congr 1
      · apply ih; intro x
        have k := (e 0 x y₀).2
        simp only [if_true, if_false, Nat.one_ne_zero] at k
        exact (bare k).1
      · apply ih; intro x
        have k := (e 0 x y₀).2
        simp only [if_true, if_false, Nat.one_ne_zero] at k
        exact (bare k).2
      · exact jk _ _ fun y => by simpa using (e 1 x₀ y).2

theorem separate {s t f g} (hf : Path s t f) (hg : Path s t g)
    {p q : P s} (e : f p = g q) : p = q := by
  apply rigid
  intro l
  obtain ⟨m,hm,em⟩ := hf.track l
  obtain ⟨n,hn,en⟩ := hg.track l
  have : m = n := raw_inj t m n id (fun k => k) (fun _ _ _ => .refl _)
    (fun _ _ k => k) (fun _ => rfl) (hm.symm.trans hn)
  subst n
  exact (em p).trans (by rw [e]; exact (en q).symm)

end Ribbon

namespace Ribbon
open Shape Port

abbrev Item := Σ s, P s

def make (x y z : Item) : Item :=
  ⟨fork (fork x.1 y.1) z.1,F (L x.2) (R y.2) z.2⟩
def mark : Tr → Item := foldTri make (fun i => ⟨tip,i⟩)

def Goes (x y : Item) := ∃ f, Path x.1 y.1 f ∧ f x.2 = y.2

theorem forward (x : Item) : Goes x x := ⟨_,.stay _,rfl⟩

theorem Goes.trans {x y z} (h : Goes x y) (k : Goes y z) : Goes x z := by
  obtain ⟨_,hp,e⟩ := h
  obtain ⟨_,hq,j⟩ := k
  exact ⟨_,hp.next hq,by rw [Function.comp_apply,e,j]⟩

theorem Goes.pair {a b c d u v} (h : Goes a b) (k : Goes c d) (l : Goes u v) :
    Goes (make a c u) (make b d v) := by
  obtain ⟨f,hp,e⟩ := h
  obtain ⟨g,hq,j⟩ := k
  obtain ⟨r,hr,i⟩ := l
  exact ⟨_,.pair (.pair hp hq) hr,by
    change F (L (f a.2)) (R (g c.2)) (r u.2) = F (L b.2) (R d.2) v.2
    rw [e,j,i]⟩

theorem Goes.join {x y z} (h : Goes x y) (k : Goes x z) :
    ∃ w, Goes y w ∧ Goes z w := by
  obtain ⟨_,hp,e⟩ := h
  obtain ⟨_,hq,j⟩ := k
  obtain ⟨s,p,q,h₁,h₂,eq⟩ := hp.join hq
  exact ⟨⟨s,p y.2⟩,⟨_,h₁,rfl⟩,⟨_,h₂,by
    change q z.2 = p y.2
    rw [← j,← e]; exact congrFun eq.symm _⟩⟩

theorem meeting {s t} (h : Deriv s t) : ∃ w, Goes (mark s) w ∧ Goes (mark t) w := by
  induction h with
  | refl => exact ⟨_,forward _,forward _⟩
  | symm _ ih => obtain ⟨w,h,k⟩ := ih; exact ⟨w,k,h⟩
  | trans _ _ ih jk =>
    obtain ⟨_,h,k⟩ := ih
    obtain ⟨_,i,j⟩ := jk
    obtain ⟨_,u,v⟩ := k.join i
    exact ⟨_,h.trans u,j.trans v⟩
  | congr f _ _ _ ih =>
    obtain ⟨rfl⟩ := f
    obtain ⟨_,ha,ka⟩ := ih 0
    obtain ⟨_,hb,kb⟩ := ih 1
    obtain ⟨_,hc,kc⟩ := ih 2
    exact ⟨_,ha.pair hb hc,ka.pair kb kc⟩
  | ax a b x y z =>
    let u := fork (mark a).1 (mark b).1
    exact ⟨_,⟨_,(Path.step u (fork (mark x).1 (mark y).1) (mark z).1).next
      (.pair (.step _ _ _) (.stay _)),rfl⟩,forward _⟩

def zeroLab : (s : Shape) → Lab s
  | tip => (0 : ℕ)
  | fork a b => (zeroLab a,zeroLab b)

def erase : Tr → Tr := foldTri T fun i => .var i.unpair.2

theorem drop_eq {s t} (h : Deriv s t) : Deriv (erase s) (erase t) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jk => exact ih.trans jk
  | congr f _ _ _ ih => obtain ⟨rfl⟩ := f; exact triC (ih 0) (ih 1) (ih 2)
  | ax => exact .ax _ _ _ _ _

def unmark (x : Item) := erase (readP x.1 (zeroLab x.1) x.2)

theorem unmark_eq (s) : unmark (mark s) = s := by
  induction s using tri_ind with
  | v i =>
    change Language.Term.var (L := TernLang) (Nat.pair 0 i).unpair.2 = _
    rw [Nat.unpair_pair]
  | t a b c ha hb hc =>
    exact (congrArg₂ (fun x y => T x y (unmark (mark c))) ha hb).trans
      (congrArg (T a b) hc)

theorem read_erase (s) (l : Lab s) (p : P s) :
    erase (readP s l p) = unmark ⟨s,p⟩ := by
  induction s with
  | tip =>
    change ℕ at p l
    change Language.Term.var (L := TernLang) (Nat.pair l p).unpair.2 =
      Language.Term.var (L := TernLang) (Nat.pair 0 p).unpair.2
    rw [Nat.unpair_pair,Nat.unpair_pair]
  | fork a b ih jk =>
    change Lab a × Lab b at l
    change Port (P a) (P b) at p
    cases p with
    | L => exact ih _ _
    | R => exact jk _ _
    | F u v w =>
      exact (congrArg₂ (fun x y => T x y (erase (readP b l.2 w))) (ih l.1 u) (ih l.1 v)).trans
        (congrArg (T _ _) (jk l.2 w))

theorem Goes.sound {x y} (h : Goes x y) : Deriv (unmark x) (unmark y) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨m,_,k⟩ := hf.track (zeroLab _)
  have u := drop_eq (k x.2)
  rw [e,read_erase y.1 m] at u
  exact u

theorem clash {s t a p q} (h : Goes (mark s) ⟨a,p⟩) (k : Goes (mark t) ⟨a,q⟩) :
    Deriv s t ↔ p = q := by
  constructor
  · intro d
    obtain ⟨_,u,v⟩ := meeting d
    obtain ⟨_,l,r⟩ := h.join u
    obtain ⟨_,j,i⟩ := k.join v
    obtain ⟨_,m,n⟩ := r.join i
    obtain ⟨_,hf,ef⟩ := l.trans m
    obtain ⟨_,hg,eg⟩ := j.trans n
    exact separate hf hg (ef.trans eg.symm)
  · rintro rfl
    have e := h.sound.trans k.sound.symm
    rwa [unmark_eq,unmark_eq] at e

end Ribbon

namespace Ribbon
open Shape Port

def Grow (a b : Shape) := ∃ f, Path a b f
def Alike (a b : Shape) := ∃ c, Grow a c ∧ Grow b c
theorem gr (a) : Grow a a := ⟨_,.stay _⟩
theorem Grow.trans {a b c} (h : Grow a b) (k : Grow b c) : Grow a c := by
  obtain ⟨_,i⟩ := h
  obtain ⟨_,j⟩ := k
  exact ⟨_,i.next j⟩
theorem Grow.pair {a b c d} (h : Grow a b) (k : Grow c d) :
    Grow (fork a c) (fork b d) := by
  obtain ⟨_,i⟩ := h
  obtain ⟨_,j⟩ := k
  exact ⟨_,i.pair j⟩
theorem Grow.join {a b c} (h : Grow a b) (k : Grow a c) :
    ∃ d, Grow b d ∧ Grow c d := by
  obtain ⟨_,i⟩ := h
  obtain ⟨_,j⟩ := k
  obtain ⟨_,_,_,m,n,_⟩ := i.join j
  exact ⟨_,⟨_,m⟩,⟨_,n⟩⟩
theorem Alike.symm {a b} (h : Alike a b) : Alike b a := by
  obtain ⟨_,i,j⟩ := h; exact ⟨_,j,i⟩
theorem Alike.trans {a b c} (h : Alike a b) (k : Alike b c) : Alike a c := by
  obtain ⟨_,i,j⟩ := h
  obtain ⟨_,m,n⟩ := k
  obtain ⟨_,p,q⟩ := j.join m
  exact ⟨_,i.trans p,n.trans q⟩
theorem Alike.pair {a b c d} (h : Alike a b) (k : Alike c d) :
    Alike (fork a c) (fork b d) := by
  obtain ⟨_,i,j⟩ := h
  obtain ⟨_,m,n⟩ := k
  exact ⟨_,i.pair m,j.pair n⟩
theorem same (a) : Alike a a := ⟨_,gr _,gr _⟩

def power : ℕ → Shape
  | 0 => tip
  | n+1 => fork tip (power n)

theorem absorb (a) : ∃ n : ℕ, ∀ m ≥ n, Alike (fork a (power m)) (power (m+1)) := by
  induction a with
  | tip => exact ⟨0,fun _ _ => same _⟩
  | fork a b ih jk =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨m,k⟩ := jk
    refine ⟨n+m+1,?_⟩
    rintro (_|u) hu
    · omega
    have ax : Alike (fork (fork a b) (fork a (power u))) (fork a (fork b (power u))) :=
      ⟨_,gr _,⟨_,.step _ _ _⟩⟩
    exact ((same _).pair (h u (by omega)).symm).trans
      (ax.trans (((same _).pair (k u (by omega))).trans (h _ (by omega))))

inductive Before (s : Shape) : Shape → Prop
  | first (t) : Before s (fork s t)
  | more {a b} : Before s a → Before s (fork a b)

theorem Before.pushAlong {s a b} (h : Before s a) (k : Grow a b) :
    ∃ u, Grow s u ∧ Before u b := by
  obtain ⟨f,hf⟩ := k
  induction hf generalizing s with
  | stay => exact ⟨_,gr _,h⟩
  | next _ _ ih jk =>
    obtain ⟨_,p,q⟩ := ih h
    obtain ⟨_,m,n⟩ := jk q
    exact ⟨_,p.trans m,n⟩
  | pair f _ ih _ =>
    cases h with
    | first => exact ⟨_,⟨_,f⟩,.first _⟩
    | more i =>
      obtain ⟨_,p,q⟩ := ih i
      exact ⟨_,p,.more q⟩
  | step =>
    cases h with
    | first => exact ⟨_,gr _,.more (.first _)⟩
    | more i => exact ⟨_,gr _,.more (.more i)⟩

theorem Before.compare {a b c} (h : Before a c) (k : Before b c) :
    a = b ∨ Before a b ∨ Before b a := by
  induction h with
  | first => cases k with
    | first => exact .inl rfl
    | more p => exact .inr (.inr p)
  | more h ih => cases k with
    | first => exact .inr (.inl h)
    | more p => exact ih p

theorem compareShape (a b) : ∃ u v, Grow a u ∧ Grow b v ∧ (u = v ∨ Before u v ∨ Before v u) := by
  obtain ⟨n,h⟩ := absorb a
  obtain ⟨m,k⟩ := absorb b
  obtain ⟨_,p,q⟩ := (h (n+m) (by omega)).trans (k (n+m) (by omega)).symm
  obtain ⟨_,i,j⟩ := (Before.first _).pushAlong p
  obtain ⟨_,l,r⟩ := (Before.first _).pushAlong q
  exact ⟨_,_,i,l,j.compare r⟩

def measure (a) := value (raw a (zeroLab a))
theorem Grow.eq {a b} (h : Grow a b) : measure a = measure b := by
  obtain ⟨_,f⟩ := h
  obtain ⟨_,i,_⟩ := f.track (zeroLab _)
  exact (value_eq i).trans (raw_val _ _ _)

theorem Before.lt {a b} (h : Before a b) : Below (measure a) (measure b) := by
  induction h with
  | first b => exact below_T (raw a (zeroLab a)) _ (raw b (zeroLab b))
  | @more c d _ ih => exact ih.trans (below_T (raw c (zeroLab c)) _ (raw d (zeroLab d)))

end Ribbon

namespace Ribbon
open Shape Port

open Nat (pair unpair)
def lo (n : ℕ) := n.unpair.1
def hi (n : ℕ) := n.unpair.2
def cl (x : ℕ) := pair 0 x
def cr (x : ℕ) := pair 1 x
def cf (x y z : ℕ) := pair 2 (pair x (pair y z))
def cv (n : ℕ) := pair 3 n
def ca (n : ℕ) := lo (hi n)
def cb (n : ℕ) := lo (hi (hi n))
def cc (n : ℕ) := hi (hi (hi n))

def code : (a : Shape) → P a → ℕ
  | tip,n => cv n
  | fork a _,L p => cl (code a p)
  | fork _ b,R r => cr (code b r)
  | fork a b,F p q r => cf (code a p) (code a q) (code b r)

def sizeC : Shape → ℕ
  | tip => cv 0
  | fork a b => cf (sizeC a) (sizeC a) (sizeC b)

theorem size_inj : Function.Injective sizeC := by
  intro a
  induction a with
  | tip => rintro (_|⟨b,c⟩) h; rfl; simp [sizeC,cf,cv,Nat.pair_eq_pair] at h
  | fork a b ih jk =>
    rintro (_|⟨c,d⟩) h <;> simp [sizeC,cf,cv,Nat.pair_eq_pair] at h
    exact congrArg₂ fork (ih h.1) (jk h.2)

theorem code_inj (a) : Function.Injective (code a) := by
  induction a with
  | tip =>
    intro x y h
    change ℕ at x y
    exact (Nat.pair_eq_pair.mp h).2
  | fork a b ih jk =>
    intro p q
    change Port (P a) (P b) at p q
    cases p <;> cases q <;> simp [code,cl,cr,cf,Nat.pair_eq_pair,ih.eq_iff,jk.eq_iff] <;> grind

def rr (x : ℕ) :=
  if lo x = 0 then cl (cr (hi x))
  else if lo x = 1 then cr (cr (hi x))
  else cf (cr (ca x)) (cr (cb x)) (cr (cc x))

def ff (u v x : ℕ) :=
  if lo x = 0 then cl (cf u v (hi x))
  else if lo x = 1 then cr (cf u v (hi x))
  else if lo x = 2 then cf (cf u v (ca x)) (cf u v (cb x)) (cf u v (cc x))
  else cf u v x

def turnC (x : ℕ) :=
  if lo x = 0 then cl (cl (hi x))
  else if lo x = 1 then rr (hi x)
  else if lo x = 2 then ff (ca x) (cb x) (cc x)
  else x

theorem turn_ok (a b c) (p : P (fork a (fork b c))) :
    turnC (code _ p) = code (fork (fork a b) (fork a c)) (rot p) := by
  rcases p with x|(_|_|⟨_,_,_⟩)|⟨_,_,(_|_|⟨_,_,_⟩)⟩ <;>
    simp [code,rot,turnC,ff,rr,lo,hi,ca,cb,cc,cl,cr,cf]

def table (g : ℕ → List ℕ → ℕ) (n : ℕ) :=
  (List.range n).foldl (fun l i => l ++ [g i l]) []

def engine (g : ℕ → List ℕ → ℕ) (n) := g n (table g n)

theorem table_eq (g : ℕ → List ℕ → ℕ) {j n} (h : j < n) :
    (table g n).getD j 0 = engine g j := by
  have h1 (m) : table g (m+1) = table g m ++ [engine g m] := by
    simp [table,engine,List.range_succ]
  have h2 (m) : (table g m).length = m := by
    induction m with
    | zero => rfl
    | succ m ih => simp [h1,ih]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [h1]
    by_cases k : j = n
    · subst j
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [h2])]
      simp [h2]
    · rw [List.getD_append _ _ _ _ (by rw [h2]; omega)]
      exact ih (by omega)

theorem engine_pr {g : ℕ → List ℕ → ℕ} (h : Primrec₂ g) : Primrec (engine g) := by
  have ht : Primrec (table g) := by
    exact Primrec.list_foldl Primrec.list_range (Primrec.const [])
      (h := fun _ p => p.1 ++ [g p.2 p.1]) (Primrec.list_append.comp
        (Primrec.fst.comp Primrec.snd) (Primrec.list_cons.comp (h.comp
          (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)) (Primrec.const [])))
  exact h.comp Primrec.id ht

def descend (a x : ℕ) (l : List ℕ) := l.getD (pair ((a-1)/2) x) 0
def leftC (a x : ℕ) (l : List ℕ) :=
  if lo x = 0 then cl (descend a (hi x) l)
  else if lo x = 2 then cf (descend a (ca x) l) (descend a (cb x) l) (cc x)
  else x
def rightC (a x : ℕ) (l : List ℕ) :=
  if lo x = 1 then cr (descend a (hi x) l)
  else if lo x = 2 then cf (ca x) (cb x) (descend a (cc x) l)
  else x

def tick (n : ℕ) (l : List ℕ) :=
  if lo n = 0 then turnC (hi n)
  else if lo n % 2 = 1 then leftC (lo n) (hi n) l else rightC (lo n) (hi n) l

def moveC (a x) := engine tick (pair a x)

theorem move_zero (x) : moveC 0 x = turnC x := by
  unfold moveC engine
  simp only [tick,lo,hi,Nat.unpair_pair,if_true]

theorem dive {a b x y : ℕ} (h : (a-1)/2 = b) (k : b < a) (e : y ≤ x) :
    descend a y (table tick (pair a x)) = moveC b y := by
  unfold descend
  rw [h]
  apply table_eq
  apply lt_of_lt_of_le (Nat.pair_lt_pair_left y k)
  rcases e.eq_or_lt with rfl|j
  · exact le_rfl
  · exact (Nat.pair_lt_pair_right _ j).le

end Ribbon

namespace Ribbon
open Shape Port

open Nat (pair left_le_pair right_le_pair)

theorem left_eq (a x) : moveC (2*a+1) x = leftC (2*a+1) x (table tick (pair (2*a+1) x)) := by
  unfold moveC engine
  simp only [tick,lo,hi,Nat.unpair_pair,show 2*a+1 ≠ 0 by omega,show (2*a+1)%2=1 by omega,
    if_false,if_true]

theorem right_eq (a x) : moveC (2*a+2) x = rightC (2*a+2) x (table tick (pair (2*a+2) x)) := by
  unfold moveC engine
  simp only [tick,lo,hi,Nat.unpair_pair,show 2*a+2 ≠ 0 by omega,show (2*a+2)%2≠1 by omega,
    if_false]

theorem ml (a x) : moveC (2*a+1) (cl x) = cl (moveC a x) := by
  rw [left_eq]
  simp [leftC,cl,lo,hi]
  exact dive (by omega) (by omega) (right_le_pair _ _)

theorem mr (a x) : moveC (2*a+2) (cr x) = cr (moveC a x) := by
  rw [right_eq]
  simp [rightC,cr,lo,hi]
  exact dive (by omega) (by omega) (right_le_pair _ _)

theorem mlf (a x y z) :
    moveC (2*a+1) (cf x y z) = cf (moveC a x) (moveC a y) z := by
  rw [left_eq]
  simp only [leftC,cf,ca,cb,cc,lo,hi,Nat.unpair_pair,if_true,show (2:ℕ) ≠ 0 by decide,if_false]
  have h := right_le_pair 2 (pair x (pair y z))
  rw [dive (b := a) (by omega) (by omega) ((left_le_pair _ _).trans h),
      dive (b := a) (by omega) (by omega) ((left_le_pair _ _).trans ((right_le_pair _ _).trans h))]

theorem mrf (a x y z) :
    moveC (2*a+2) (cf x y z) = cf x y (moveC a z) := by
  rw [right_eq]
  simp only [rightC,cf,ca,cb,cc,lo,hi,Nat.unpair_pair,if_true,show (2:ℕ) ≠ 1 by decide,if_false]
  have h := right_le_pair 2 (pair x (pair y z))
  rw [dive (b := a) (by omega) (by omega) ((right_le_pair _ _).trans ((right_le_pair _ _).trans h))]

theorem fork_ne {a b c d} (h : a ≠ c ∨ b ≠ d) : fork a b ≠ fork c d := by
  intro k; cases k; simp at h

def Acts (a : ℕ) (s t : Shape) (f : P s → P t) := Path s t f ∧ s ≠ t ∧
  moveC a (sizeC s) = sizeC t ∧ ∀ p, moveC a (code s p) = code t (f p)

theorem Acts.left {a s t f} (h : Acts a s t f) (b : Shape) :
    Acts (2*a+1) (fork s b) (fork t b) (map f id) := by
  refine ⟨h.1.pair (.stay _),fork_ne (.inl h.2.1),by rw [sizeC,mlf,h.2.2.1];rfl,?_⟩
  rintro (p|r|⟨p,q,r⟩)
  · simp only [code,map,ml,h.2.2.2]
  · rw [code,left_eq]; simp [leftC,lo,cr,map,code]
  · simp only [code,map,mlf,h.2.2.2,id_eq]

theorem Acts.right {a s t f} (h : Acts a s t f) (b : Shape) :
    Acts (2*a+2) (fork b s) (fork b t) (map id f) := by
  refine ⟨(Path.stay _).pair h.1,fork_ne (.inr h.2.1),by rw [sizeC,mrf,h.2.2.1];rfl,?_⟩
  rintro (p|r|⟨p,q,r⟩)
  · rw [code,right_eq]; simp [rightC,lo,cl,map,code]
  · simp only [code,map,mr,h.2.2.2]
  · simp only [code,map,mrf,h.2.2.2,id_eq]

theorem act0 (a b c) : Acts 0 (fork a (fork b c)) (fork (fork a b) (fork a c)) rot := by
  refine ⟨.step _ _ _,fork_ne (.inl ?_),?_,fun p => (move_zero _).trans (turn_ok _ _ _ p)⟩
  · intro h
    have k := congrArg sizeOf h
    simp at k
    omega
  · simp [move_zero,turnC,ff,sizeC,cf,lo,hi,ca,cb,cc]

theorem acts_or (s : Shape) (a : ℕ) :
    moveC a (sizeC s) = sizeC s ∨ ∃ t f, Acts a s t f := by
  induction s generalizing a with
  | tip =>
    left
    unfold moveC engine
    simp [sizeC,tick,leftC,rightC,turnC,cv,hi,lo]
  | fork s t ih jk =>
    rcases a with _|a
    · cases t with
      | tip => left; simp [move_zero,turnC,ff,sizeC,cf,cv,lo,hi,ca,cb,cc]
      | fork => exact .inr ⟨_,_,act0 _ _ _⟩
    · let n := a / 2
      have e : a+1 = 2*n+1 ∨ a+1 = 2*n+2 := by unfold n;omega
      rcases e with e|e <;> rw [e]
      · rcases ih n with k|⟨_,_,h⟩
        · left; rw [sizeC,mlf,k]
        · exact .inr ⟨_,_,h.left _⟩
      · rcases jk n with k|⟨_,_,h⟩
        · left; rw [sizeC,mrf,k]
        · exact .inr ⟨_,_,h.right _⟩

inductive Route : (a b : Shape) → (P a → P b) → Prop
  | stop (a) : Route a a id
  | single {a s t f} : Acts a s t f → Route s t f
  | comp {a b c f g} : Route a b f → Route b c g → Route a c (g ∘ f)

theorem Path.route {s t f} (h : Path s t f) : Route s t f := by
  induction h with
  | stay => exact .stop _
  | step => exact .single (act0 _ _ _)
  | next _ _ ih jk => exact ih.comp jk
  | @pair a b c d f g hf hg h k =>
    clear hf hg
    have l : Route (fork a b) (fork c b) (map f id) := by
      clear k
      induction h with
      | stop => erw [map_id]; exact .stop _
      | single hf => exact .single (hf.left _)
      | comp _ _ ih jk =>
        have e := ih.comp jk
        erw [map_comp] at e
        exact e
    have r : Route (fork c b) (fork c d) (map id g) := by
      clear h l
      induction k with
      | stop => erw [map_id]; exact .stop _
      | single hg => exact .single (hg.right _)
      | comp _ _ ih jk =>
        have e := ih.comp jk
        erw [map_comp] at e
        exact e
    have e := l.comp r
    erw [map_comp] at e
    exact e

end Ribbon

namespace Ribbon
open Shape Port

open Nat (pair)

section Primitive
variable {α : Type} [Primcodable α] {f g u v : α → ℕ}

theorem pLo (h : Primrec f) : Primrec fun x => lo (f x) :=
  Primrec.fst.comp (Primrec.unpair.comp h)
theorem pHi (h : Primrec f) : Primrec fun x => hi (f x) :=
  Primrec.snd.comp (Primrec.unpair.comp h)
theorem pPair (h : Primrec f) (k : Primrec g) : Primrec fun x => pair (f x) (g x) :=
  Primrec₂.natPair.comp h k
theorem pIf (i : Primrec f) (j : Primrec g) (k : Primrec u) (l : Primrec v) :
    Primrec fun x => if f x = g x then u x else v x :=
  Primrec.ite (Primrec.eq.comp i j) k l
theorem pGet {l : α → List ℕ} (h : Primrec l) (k : Primrec f) :
    Primrec fun x => (l x).getD (f x) 0 := (Primrec.list_getD _).comp h k
theorem pMod (h : Primrec f) (k : Primrec g) : Primrec fun x => f x % g x :=
  Primrec.nat_mod.comp h k
theorem pSub (h : Primrec f) (k : Primrec g) : Primrec fun x => f x - g x :=
  Primrec.nat_sub.comp h k
theorem pDiv (h : Primrec f) (k : Primrec g) : Primrec fun x => f x / g x :=
  Primrec.nat_div.comp h k

theorem pcl (h : Primrec f) : Primrec fun x => cl (f x) := pPair (Primrec.const 0) h
theorem pcr (h : Primrec f) : Primrec fun x => cr (f x) := pPair (Primrec.const 1) h
theorem pcf (h : Primrec f) (k : Primrec g) (l : Primrec u) :
    Primrec fun x => cf (f x) (g x) (u x) := pPair (Primrec.const 2) (pPair h (pPair k l))
theorem pca (h : Primrec f) : Primrec fun x => ca (f x) := pLo (pHi h)
theorem pcb (h : Primrec f) : Primrec fun x => cb (f x) := pLo (pHi (pHi h))
theorem pcc (h : Primrec f) : Primrec fun x => cc (f x) := pHi (pHi (pHi h))

theorem prr (h : Primrec f) : Primrec fun x => rr (f x) :=
  pIf (pLo h) (Primrec.const 0) (pcl (pcr (pHi h)))
    (pIf (pLo h) (Primrec.const 1) (pcr (pcr (pHi h)))
      (pcf (pcr (pca h)) (pcr (pcb h)) (pcr (pcc h))))

theorem pff (i : Primrec f) (j : Primrec g) (h : Primrec u) :
    Primrec fun x => ff (f x) (g x) (u x) :=
  pIf (pLo h) (Primrec.const 0) (pcl (pcf i j (pHi h)))
    (pIf (pLo h) (Primrec.const 1) (pcr (pcf i j (pHi h)))
      (pIf (pLo h) (Primrec.const 2) (pcf (pcf i j (pca h)) (pcf i j (pcb h))
        (pcf i j (pcc h))) (pcf i j h)))

theorem pTurn (h : Primrec f) : Primrec fun x => turnC (f x) :=
  pIf (pLo h) (Primrec.const 0) (pcl (pcl (pHi h)))
    (pIf (pLo h) (Primrec.const 1) (prr (pHi h))
      (pIf (pLo h) (Primrec.const 2) (pff (pca h) (pcb h) (pcc h)) h))

theorem pDesc {l : α → List ℕ} (i : Primrec f) (j : Primrec g) (k : Primrec l) :
    Primrec fun x => descend (f x) (g x) (l x) :=
  pGet k (pPair (pDiv (pSub i (Primrec.const 1)) (Primrec.const 2)) j)

theorem pTick : Primrec₂ tick := by
  have a : Primrec fun p : ℕ × List ℕ => lo p.1 := pLo Primrec.fst
  have x : Primrec fun p : ℕ × List ℕ => hi p.1 := pHi Primrec.fst
  have l : Primrec fun p : ℕ × List ℕ => leftC (lo p.1) (hi p.1) p.2 :=
    pIf (pLo x) (Primrec.const 0) (pcl (pDesc a (pHi x) Primrec.snd))
      (pIf (pLo x) (Primrec.const 2) (pcf (pDesc a (pca x) Primrec.snd)
        (pDesc a (pcb x) Primrec.snd) (pcc x)) x)
  have r : Primrec fun p : ℕ × List ℕ => rightC (lo p.1) (hi p.1) p.2 :=
    pIf (pLo x) (Primrec.const 1) (pcr (pDesc a (pHi x) Primrec.snd))
      (pIf (pLo x) (Primrec.const 2) (pcf (pca x) (pcb x)
        (pDesc a (pcc x) Primrec.snd)) x)
  exact pIf a (Primrec.const 0) (pTurn x)
    (pIf (pMod a (Primrec.const 2)) (Primrec.const 1) l r)


theorem pMove (h : Primrec f) (k : Primrec g) : Primrec fun x => moveC (f x) (g x) :=
  (engine_pr pTick).comp (pPair h k)

end Primitive

def key (s : Shape) (p : P s) := pair (sizeC s) (code s p)

def march (x a : ℕ) :=
  if moveC a (lo x) = lo x then x else pair (moveC a (lo x)) (moveC a (hi x))

def travel (x : ℕ) (l : List ℕ) := l.foldl march x

theorem pMarch : Primrec₂ march := by
  change Primrec fun p : ℕ × ℕ => march p.1 p.2
  exact pIf (pMove Primrec.snd (pLo Primrec.fst)) (pLo Primrec.fst) Primrec.fst
    (pPair (pMove Primrec.snd (pLo Primrec.fst)) (pMove Primrec.snd (pHi Primrec.fst)))

theorem pTravel : Primrec₂ travel := by
  exact Primrec.list_foldl Primrec.snd Primrec.fst (h := fun _ p => march p.1 p.2)
    (pMarch.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem march_act {a s t f} (h : Acts a s t f) (p) :
    march (key s p) a = key t (f p) := by
  have he : sizeC t ≠ sizeC s := fun k => h.2.1 (size_inj k.symm)
  simp [march,key,lo,hi,h.2.2.1,h.2.2.2,he]

theorem travel_ok (s) (p : P s) (l : List ℕ) :
    ∃ t f, Path s t f ∧ travel (key s p) l = key t (f p) := by
  induction l generalizing s with
  | nil => exact ⟨_,_,.stay _,rfl⟩
  | cons a l ih =>
    change ∃ t f, Path s t f ∧ travel (march (key s p) a) l = key t (f p)
    rcases acts_or s a with k|⟨_,_,h⟩
    · have e : march (key s p) a = key s p := by simp [march,key,lo,k]
      rw [e]; exact ih s p
    · rw [march_act h]
      obtain ⟨_,_,j,e⟩ := ih _ _
      exact ⟨_,_,h.1.next j,e⟩

theorem travel_all {s t f} (h : Path s t f) (p : P s) :
    ∃ l, travel (key s p) l = key t (f p) := by
  have k := h.route
  clear h
  induction k with
  | stop => exact ⟨[],rfl⟩
  | @single a _ _ _ hf =>
    refine ⟨[a],?_⟩
    rw [travel,List.foldl_cons,List.foldl_nil,march_act hf]
  | @comp a b c f g _ _ ih jk =>
    obtain ⟨l,hl⟩ := ih p
    obtain ⟨m,hm⟩ := jk (f p)
    exact ⟨l++m,by unfold travel at *; rw [List.foldl_append,hl]; exact hm⟩

end Ribbon

namespace Ribbon
open Shape Port

open Nat (pair)

def assemble (a b c : ℕ) : ℕ :=
  let d := cf (lo a) (lo a) (lo b)
  pair (cf d d (lo c)) (cf (cl (hi a)) (cr (hi b)) (hi c))

def pack (s : Tr) := key (mark s).1 (mark s).2

theorem pack_T (a b c) : pack (T a b c) = assemble (pack a) (pack b) (pack c) := by
  have h (x y z : Item) : key (make x y z).1 (make x y z).2 =
      assemble (key x.1 x.2) (key y.1 y.2) (key z.1 z.2) := by
    simp only [make,key,assemble,code,sizeC,lo,hi,Nat.unpair_pair]
  exact h (mark a) (mark b) (mark c)

def ingest (i st : ℕ) : ℕ :=
  if i = 1 then pair (assemble (lo st) (ca st) (cb st)) (cc st)
  else pair (pair (cv 0) (cv (i/2))) st

def start (n : ℕ) := lo ((Denumerable.ofNat (List ℕ) n).foldr ingest 0)

theorem ingest_tok (s) (st) : (tok s).foldr ingest st = pair (pack s) st := by
  induction s using tri_ind generalizing st with
  | v i =>
    rw [tok_var,List.foldr_cons,List.foldr_nil,ingest,if_neg (by omega),
      show 2*i/2=i by omega]
    rfl
  | t a b c ih jk lm =>
    rw [tok_T,pack_T]
    simp only [opT,List.foldr_cons,List.foldr_append,ih,jk,lm]
    simp only [ingest,if_true,ca,cb,cc,lo,hi,Nat.unpair_pair]

theorem start_eq (s : Tr) : start (Encodable.encode s) = pack s := by
  rw [start,encode_term,Denumerable.ofNat_encode,ingest_tok,lo,Nat.unpair_pair]

theorem pAsm {α : Type} [Primcodable α] {f g h : α → ℕ} (a : Primrec f) (b : Primrec g)
    (c : Primrec h) : Primrec fun x => assemble (f x) (g x) (h x) := by
  have d := pcf (pLo a) (pLo a) (pLo b)
  exact pPair (pcf d d (pLo c)) (pcf (pcl (pHi a)) (pcr (pHi b)) (pHi c))

theorem pIngest : Primrec₂ ingest := by
  have h : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  exact pIf Primrec.fst (Primrec.const 1)
    (pPair (pAsm (pLo h) (pca h) (pcb h)) (pcc h))
    (pPair (pPair (Primrec.const (cv 0)) (pPair (Primrec.const 3)
      (pDiv Primrec.fst (Primrec.const 2)))) h)

theorem pStart : Primrec start :=
  pLo (Primrec.list_foldr (Primrec.ofNat (List ℕ)) (Primrec.const 0)
    (h := fun _ p => ingest p.1 p.2)
    (pIngest.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

def down (x n : ℕ) := (List.range n).foldr (fun _ z => ca z) x
theorem down_eq (x n) : down x (n+1) = down (ca x) n := by
  simp [down,List.range_succ]
theorem pDown : Primrec₂ down :=
  Primrec.list_foldr (Primrec.list_range.comp Primrec.snd) Primrec.fst
    (h := fun _ p => ca p.2) (pca (Primrec.snd.comp Primrec.snd))

theorem ca_fork (a b) : ca (sizeC (fork a b)) = sizeC a := by
  simp [sizeC,ca,lo,hi,cf]
theorem size_pos (a) : 0 < sizeC a := by
  cases a with
  | tip => rw [sizeC,cv]; exact lt_of_lt_of_le (by decide : 0 < 3) (Nat.left_le_pair 3 0)
  | fork => rw [sizeC,cf]; exact lt_of_lt_of_le (by decide : 0 < 2) (Nat.left_le_pair _ _)

theorem walk_iff (a b) : Before a b ↔ ∃ n, down (sizeC b) (n+1) = sizeC a := by
  constructor
  · intro h
    induction h with
    | first => exact ⟨0,by rw [down_eq,ca_fork];rfl⟩
    | more _ ih =>
      obtain ⟨n,k⟩ := ih
      exact ⟨n+1,by rw [down_eq,ca_fork];exact k⟩
  · rintro ⟨n,h⟩
    induction b generalizing n with
    | tip =>
      have hz (m) : down 0 m = 0 := by
        induction m with
        | zero => rfl
        | succ m ih => rw [down_eq]; exact ih
      rw [down_eq,show ca (sizeC tip) = 0 by simp [sizeC,ca,lo,hi,cv],hz] at h
      exact ((size_pos a).ne h).elim
    | fork b c ih _ =>
      rw [down_eq,ca_fork] at h
      cases n with
      | zero =>
        have e := size_inj (show sizeC b = sizeC a from h)
        subst b
        exact .first _
      | succ n => exact .more (ih n h)

def reject (x y n : ℕ) : ℕ :=
  if lo x = lo y then (if hi x = hi y then 0 else 1)
  else if down (lo x) (n+1) = lo y then 1
  else if down (lo y) (n+1) = lo x then 1 else 0

theorem pReject {α : Type} [Primcodable α] {f g h : α → ℕ} (a : Primrec f) (b : Primrec g)
    (c : Primrec h) : Primrec fun x => reject (f x) (g x) (h x) :=
  pIf (pLo a) (pLo b) (pIf (pHi a) (pHi b) (Primrec.const 0) (Primrec.const 1))
    (pIf (pDown.comp (pLo a) (Primrec.succ.comp c)) (pLo b) (Primrec.const 1)
      (pIf (pDown.comp (pLo b) (Primrec.succ.comp c)) (pLo a) (Primrec.const 1) (Primrec.const 0)))

theorem reject_key {a b} {p : P a} {q : P b} (n) :
    reject (key a p) (key b q) n = 1 ↔
    (if sizeC a = sizeC b then code a p ≠ code b q
    else down (sizeC a) (n+1) = sizeC b ∨ down (sizeC b) (n+1) = sizeC a) := by
  simp only [reject,key,lo,hi,Nat.unpair_pair]
  split_ifs <;> simp_all

theorem detected (s t : Tr) : ¬ Deriv s t ↔
    ∃ l r n, reject (travel (pack s) l) (travel (pack t) r) n = 1 := by
  constructor
  · intro h
    obtain ⟨a,b,⟨f,hf⟩,⟨g,hg⟩,k⟩ := compareShape (mark s).1 (mark t).1
    obtain ⟨l,hl⟩ := travel_all hf (mark s).2
    obtain ⟨r,hr⟩ := travel_all hg (mark t).2
    unfold pack
    refine ⟨l,r,?_⟩
    rw [hl,hr]
    by_cases e : a = b
    · subst b
      refine ⟨0,(reject_key _).mpr ?_⟩
      rw [if_pos rfl]
      exact fun j => h ((clash ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩).mpr (code_inj _ j))
    · have v := mt (@size_inj a b) e
      rcases k with k|k|k
      · contradiction
      · obtain ⟨n,hn⟩ := (walk_iff _ _).mp k
        exact ⟨n,(reject_key _).mpr (by rw [if_neg v];exact .inr hn)⟩
      · obtain ⟨n,hn⟩ := (walk_iff _ _).mp k
        exact ⟨n,(reject_key _).mpr (by rw [if_neg v];exact .inl hn)⟩
  · rintro ⟨l,r,n,k⟩ h
    obtain ⟨a,f,hf,ef⟩ := travel_ok _ (mark s).2 l
    obtain ⟨b,g,hg,eg⟩ := travel_ok _ (mark t).2 r
    unfold pack at k
    rw [ef,eg,reject_key] at k
    obtain ⟨w,⟨_,i,_⟩,⟨_,j,_⟩⟩ := meeting h
    have h₁ : Grow (mark s).1 a := ⟨_,hf⟩
    have h₂ : Grow (mark t).1 b := ⟨_,hg⟩
    have e : measure a = measure b := h₁.eq.symm.trans
      ((Grow.eq ⟨_,i⟩).trans ((Grow.eq ⟨_,j⟩).symm.trans h₂.eq))
    split at k
    next he =>
      have v := size_inj he
      subst b
      exact k (congrArg (code a) ((clash (s := s) (t := t) ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩).mp h))
    next =>
      rcases k with k|k
      · exact ((walk_iff b a).mpr ⟨n,k⟩).lt.ne e.symm
      · exact ((walk_iff a b).mpr ⟨n,k⟩).lt.ne e

end Ribbon

namespace Ribbon

def trial (n w : ℕ) : ℕ :=
  reject (travel (start (lo n)) (Denumerable.ofNat (List ℕ) (lo w)))
    (travel (start (hi n)) (Denumerable.ofNat (List ℕ) (ca w))) (hi (hi w))

theorem trial_iff (s t : Tr) :
    (∃ w, trial (Encodable.encode (s,t)) w = 1) ↔ ¬ Deriv s t := by
  have e : Encodable.encode (s,t) = Nat.pair (Encodable.encode s) (Encodable.encode t) := rfl
  rw [detected,e]
  simp only [trial,ca,lo,hi,Nat.unpair_pair,start_eq]
  constructor
  · rintro ⟨w,k⟩
    exact ⟨_,_,_,k⟩
  · rintro ⟨l,r,n,k⟩
    exact ⟨Nat.pair (Encodable.encode l) (Nat.pair (Encodable.encode r) n),by
      simp only [Nat.unpair_pair,Denumerable.ofNat_encode,k]⟩

def emit (z : ℕ) : ℕ :=
  cond (isCode (lo z)) (if trial (lo z) (hi z) = 1 then lo z + 1 else 0) 0

theorem emit_pr : Primrec emit := by
  have n : Primrec lo := pLo Primrec.id
  have w : Primrec hi := pHi Primrec.id
  have h : Primrec fun z => trial (lo z) (hi z) :=
    pReject (pTravel.comp (pStart.comp (pLo n)) ((Primrec.ofNat (List ℕ)).comp (pLo w)))
      (pTravel.comp (pStart.comp (pHi n)) ((Primrec.ofNat (List ℕ)).comp (pca w)))
      (pHi (pHi w))
  exact Primrec.cond (isCode_prim.comp n)
    (pIf h (Primrec.const 1) (Primrec.succ.comp n) (Primrec.const 0)) (Primrec.const 0)

end Ribbon

/-- Enumerate pairs separated by two finite expansion sequences. On equal
shapes a disagreement of the markings suffices. On different shapes a
proper prefix is certified by its depth along the first branch. -/
theorem fails_enum : ∃ e : ℕ → ℕ, Computable e ∧ ∀ n, Fails n ↔ ∃ k, e k = n + 1 := by
  refine ⟨Ribbon.emit,Ribbon.emit_pr.to_comp,fun n => ?_⟩
  constructor
  · rintro ⟨⟨s,t⟩,hd,h⟩
    have hn : Encodable.encode (s,t) = n := Encodable.mem_decode₂.mp hd
    subst n
    have hc := (code_iff _).mp ⟨(s,t),rfl⟩
    obtain ⟨w,hw⟩ := (Ribbon.trial_iff s t).mpr (fun d => h (deriv_sound d))
    refine ⟨Nat.pair (Encodable.encode (s,t)) w,?_⟩
    simp only [Ribbon.emit,Ribbon.lo,Ribbon.hi,Nat.unpair_pair,hc,hw,if_true,cond_true]
  · rintro ⟨z,hz⟩
    unfold Ribbon.emit at hz
    cases hc : isCode (Ribbon.lo z) with
    | false => simp [hc] at hz
    | true =>
      rw [hc,cond_true] at hz
      split at hz
      next h =>
        have hn : Ribbon.lo z = n := Nat.succ.inj hz
        obtain ⟨⟨s,t⟩,e⟩ := (code_iff _).mpr hc
        rw [← hn,← e]
        refine ⟨(s,t),Encodable.encodek₂ _,fun k => ?_⟩
        exact (Ribbon.trial_iff s t).mp ⟨Ribbon.hi z,by rw [e];exact h⟩ (deriv_complete k)
      next => omega


theorem not_eqThy_iff (n : ℕ) : ¬ EqThy n ↔ NonCode n ∨ Fails n := by
  unfold EqThy NonCode Fails
  cases Encodable.decode₂ (TernLang.Term ℕ × TernLang.Term ℕ) n with
  | none => simp
  | some p => simp

/-- Negative half, from the two enumerators. -/
theorem eqThy_compl_re : REPred fun n => ¬ EqThy n := by
  obtain ⟨e, he, hP⟩ := enum_or nonCode_enum fails_enum
  exact re_of_enum he (fun n => (not_eqThy_iff n).trans (hP n))

theorem eqThy_computable : ComputablePred EqThy :=
  ComputablePred.computable_iff_re_compl_re'.mpr ⟨eqThy_re, eqThy_compl_re⟩

/-- Transfer a computable predicate on Gödel numbers to the target statement. -/
theorem main_of_computablePred (h : ComputablePred EqThy) :
    ∃ f : ℕ → Bool, Computable f ∧
      ∀ p : TernLang.Term ℕ × TernLang.Term ℕ,
        f (Encodable.encode p) = true ↔ HoldsInVariety p.1 p.2 := by
  obtain ⟨g, hg, hgp⟩ := ComputablePred.computable_iff.mp h
  refine ⟨g, hg, fun p => ?_⟩
  have := congrFun hgp (Encodable.encode p)
  simp only [EqThy, Encodable.encodek₂] at this
  rw [← this]

end OMA.Mo289274

theorem OMA.solution : type_of% @OMA.S_mo_289274.main :=
  OMA.Mo289274.main_of_computablePred OMA.Mo289274.eqThy_computable
