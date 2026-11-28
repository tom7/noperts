module

public import Minimality.Type24OffOB1DW4

/-!
# Type24ViewGen: a generic off-`OB1` view lemma (job VIEWGEN, nopert229 notes/GENREV-OFFOB1.md, refactors 1, 2)

Layer A (type-free rim certificate):
* `robUniLex_of_cnf`: `RobUniLex z` for any cycle length `k` from strict lex pairs `z i < z j` given in CNF
  (clauses of position pairs, `ℕ × ℕ`), checked by `cnfRU` (product of clause choices, Warshall closure, every
  alternating quadruple has an even position below an odd one).  Closed by `decide`.

Layer B (type 24 facets, `S0xFac 9 s0x_S24 x`):
* `Lev`: a symbolic view level (`pair a b` = `x a - x b`, `nrm t p` = `±N t`, `free` = a supplied vector).
* `lexAny_of_view`: levels + cycle + `U`/`Dn` + fact lists (`ff` facet signs, `rf` level comparisons of rim
  vertices in CNF, `lf` whole-facet lex letters, `lr` lex rim comparisons in CNF) and one Bool check `viewOK`
  give `Gen.LexAny F`.  Facet signs `⟪N t, x a - x b⟫` and `⟪N t, ±N t⟫`, and rim signs `⟪x v - x w, ±N t⟫`,
  `⟪x a - x b, x a - x b⟫`, are derived from `s0x_S24` membership; everything else is a fact.
* `lexAny_of_view_R`: the same with the rim `RobUniLex` supplied (for conditions such as `BsViewOK`).

Re-derivations at the end: `robUniLex_five_bs1'`, `robUniLex_five_dwA'`, `robUniLex_six_dw'`, `lexAny_of_bsView'`,
`lexAny_of_horizA'`, `dw5_viewB'`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.LexCell

namespace Minimality.T24.ViewGen

/-! ## Lists of facts -/

/-- `P` holds on every element (`[a] ↦ P a`, so `⟨h₁, …, hₙ⟩` proves it; `[] ↦ True`). -/
def AllP {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | [a] => P a
  | a :: l => P a ∧ AllP P l

/-- `P` holds on some element (`[a] ↦ P a`, `a :: l ↦ P a ∨ …`). -/
def AnyP {α : Type} (P : α → Prop) : List α → Prop
  | [] => False
  | [a] => P a
  | a :: l => P a ∨ AnyP P l

/-- CNF: every clause has an atom satisfying `P`. -/
def CnfP {α : Type} (P : α → Prop) (cls : List (List α)) : Prop := AllP (AnyP P) cls

theorem AllP.mem {α : Type} {P : α → Prop} : ∀ {l : List α}, AllP P l → ∀ a ∈ l, P a
  | [], _, a, ha => by simp at ha
  | [b], h, a, ha => by
    rw [List.mem_singleton] at ha
    subst ha
    exact h
  | b :: c :: l, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact AllP.mem (l := c :: l) h.2 a ha

theorem AnyP.exists {α : Type} {P : α → Prop} : ∀ {l : List α}, AnyP P l → ∃ a ∈ l, P a
  | [], h => h.elim
  | [b], h => ⟨b, List.mem_singleton_self b, h⟩
  | b :: c :: l, h => by
    rcases h with h | h
    · exact ⟨b, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, hp⟩ := AnyP.exists (l := c :: l) h
      exact ⟨a, List.mem_cons_of_mem _ ha, hp⟩

theorem CnfP.forall {α : Type} {P : α → Prop} {cls : List (List α)} (h : CnfP P cls) :
    ∀ cl ∈ cls, ∃ a ∈ cl, P a :=
  fun cl hcl => AnyP.exists (AllP.mem h cl hcl)

/-- All ways of choosing one atom per clause. -/
def choices {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | cl :: cls => cl.flatMap fun p => (choices cls).map (p :: ·)

theorem exists_choice {α : Type} {P : α → Prop} :
    ∀ {cls : List (List α)}, (∀ cl ∈ cls, ∃ a ∈ cl, P a) → ∃ ch ∈ choices cls, ∀ a ∈ ch, P a
  | [], _ => ⟨[], by simp [choices], by simp⟩
  | cl :: cls, h => by
    obtain ⟨a, ha, hpa⟩ := h cl List.mem_cons_self
    obtain ⟨ch, hch, hall⟩ := exists_choice (cls := cls) (fun c hc => h c (List.mem_cons_of_mem _ hc))
    refine ⟨a :: ch, ?_, ?_⟩
    · simp only [choices, List.mem_flatMap, List.mem_map]
      exact ⟨a, ha, ch, hch, rfl⟩
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      exacts [hpa, hall b hb]

/-! ## Layer A: rim certificates for any cycle length -/

theorem lexLt3_trans {p q r : ℝ × ℝ × ℝ} (h1 : LexLt3 p q) (h2 : LexLt3 q r) : LexLt3 p r := by
  unfold LexLt3 LexPos3 at *
  rcases h1 with h1 | ⟨h1, h1' | ⟨h1', h1''⟩⟩ <;> rcases h2 with h2 | ⟨h2, h2' | ⟨h2', h2''⟩⟩
  all_goals first
    | (left; linarith)
    | (right; exact ⟨by linarith, Or.inl (by linarith)⟩)
    | (right; exact ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩)

theorem lexLt3_irrefl (p : ℝ × ℝ × ℝ) : ¬ LexLt3 p p := by
  unfold LexLt3 LexPos3
  simp only [sub_self, lt_self_iff_false, true_and, false_or, not_false_eq_true]

/-- A strict level-1 comparison is a strict lex comparison. -/
theorem lexLt3_of_lt {p q : ℝ × ℝ × ℝ} (h : p.1 < q.1) : LexLt3 p q := Or.inl (by linarith)

/-- One Warshall step at pivot `p`. -/
def wStep (R : List (ℕ × ℕ)) (p : ℕ) : List (ℕ × ℕ) :=
  R ++ (R.filter fun a => a.2 == p).flatMap fun a => (R.filter fun b => b.1 == p).map fun b => (a.1, b.2)

/-- Transitive closure of a pair list on positions `0 … k-1` (Warshall). -/
def closeW (k : ℕ) (R : List (ℕ × ℕ)) : List (ℕ × ℕ) := (List.range k).foldl wStep R

theorem wStep_sound {P : ℕ → ℕ → Prop} (htr : ∀ a b c, P a b → P b c → P a c) {R : List (ℕ × ℕ)}
    (h : ∀ q ∈ R, P q.1 q.2) (p : ℕ) : ∀ q ∈ wStep R p, P q.1 q.2 := by
  intro q hq
  simp only [wStep, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map, beq_iff_eq] at hq
  rcases hq with hq | ⟨a, ⟨ha, ha2⟩, b, ⟨hb, hb1⟩, rfl⟩
  · exact h q hq
  · have h1 := h a ha
    have h2 := h b hb
    rw [ha2] at h1
    rw [hb1] at h2
    exact htr _ _ _ h1 h2

theorem foldl_wStep_sound {P : ℕ → ℕ → Prop} (htr : ∀ a b c, P a b → P b c → P a c) :
    ∀ (l : List ℕ) (R : List (ℕ × ℕ)), (∀ q ∈ R, P q.1 q.2) → ∀ q ∈ l.foldl wStep R, P q.1 q.2
  | [], _, h => h
  | p :: l, R, h => foldl_wStep_sound htr l (wStep R p) (wStep_sound htr h p)

/-- The four comparisons of the alternating quadruple `(B, B+b, B+c, B+d)` (positions mod `k`). -/
def quadOK (k : ℕ) (R : List (ℕ × ℕ)) (B b c d : ℕ) : Bool :=
  decide ((B, (B + b) % k) ∈ R) || decide (((B + c) % k, (B + b) % k) ∈ R) ||
    decide ((B, (B + d) % k) ∈ R) || decide (((B + c) % k, (B + d) % k) ∈ R)

/-- Every alternating quadruple passes with the strict pairs `R`. -/
def quadsOK (k : ℕ) (R : List (ℕ × ℕ)) : Bool :=
  (List.range k).all fun B => (List.range' 1 (k - 1)).all fun b =>
    (List.range' (b + 1) (k - 1 - b)).all fun c => (List.range' (c + 1) (k - 1 - c)).all fun d =>
      quadOK k R B b c d

/-- Pair certificate: `(i, j) ∈ prs` means `z i < z j` (lex, strict); closure, then the closure is
inconsistent (some `z i < z i`: the choice is impossible) or every quadruple passes. -/
def pairsRU (k : ℕ) (prs : List (ℕ × ℕ)) : Bool :=
  (closeW k prs).any (fun p => p.1 == p.2) || quadsOK k (closeW k prs)

/-- CNF certificate: every choice of one pair per clause passes `pairsRU`. -/
def cnfRU (k : ℕ) (cls : List (List (ℕ × ℕ))) : Bool := (choices cls).all (pairsRU k)

theorem robUniLex_of_pairs {k : ℕ} [NeZero k] (z : ZMod k → ℝ × ℝ × ℝ) (prs : List (ℕ × ℕ))
    (h : ∀ p ∈ prs, LexLt3 (z p.1) (z p.2)) (hok : pairsRU k prs = true) : RobUniLex z := by
  have hR := foldl_wStep_sound (P := fun a b => LexLt3 (z a) (z b)) (fun _ _ _ => lexLt3_trans)
    (List.range k) prs h
  rw [pairsRU, Bool.or_eq_true] at hok
  rcases hok with hok | hok
  · obtain ⟨p, hp, hpp⟩ := List.any_eq_true.1 hok
    have := hR p hp
    rw [beq_iff_eq.1 hpp] at this
    exact absurd this (lexLt3_irrefl _)
  intro B b c d hb hbc hcd hd
  simp only [quadsOK, List.all_eq_true, List.mem_range, List.mem_range'_1] at hok
  have hq := hok B.val (ZMod.val_lt B) b (by omega) c (by omega) d (by omega)
  have cB : ((B.val : ℕ) : ZMod k) = B := ZMod.natCast_zmod_val B
  have cS : ∀ e : ℕ, (((B.val + e) % k : ℕ) : ZMod k) = B + e := fun e => by
    rw [ZMod.natCast_mod, Nat.cast_add, cB]
  simp only [quadOK, Bool.or_eq_true, decide_eq_true_eq] at hq
  rcases hq with ((h1 | h1) | h1) | h1
  · have := hR _ h1; simp only [cB, cS] at this; exact Or.inl this
  · have := hR _ h1; simp only [cS] at this; exact Or.inr (Or.inl this)
  · have := hR _ h1; simp only [cB, cS] at this; exact Or.inr (Or.inr (Or.inl this))
  · have := hR _ h1; simp only [cS] at this; exact Or.inr (Or.inr (Or.inr this))

theorem robUniLex_of_cnf' {k : ℕ} [NeZero k] (z : ZMod k → ℝ × ℝ × ℝ) (cls : List (List (ℕ × ℕ)))
    (h : ∀ cl ∈ cls, ∃ p ∈ cl, LexLt3 (z p.1) (z p.2)) (hok : cnfRU k cls = true) : RobUniLex z := by
  obtain ⟨ch, hch, hall⟩ := exists_choice h
  exact robUniLex_of_pairs z ch hall (List.all_eq_true.1 hok ch hch)

/-- **Rim certificate for any cycle length**: clauses of strict lex pairs `(i, j)` (`z i < z j`), one of each
clause true, and `cnfRU k cls = true` (by `decide`) give `RobUniLex z`.  Singletons are plain facts; transitive
pairs need not be listed. -/
theorem robUniLex_of_cnf {k : ℕ} [NeZero k] (z : ZMod k → ℝ × ℝ × ℝ) (cls : List (List (ℕ × ℕ)))
    (h : CnfP (fun p : ℕ × ℕ => LexLt3 (z p.1) (z p.2)) cls) (hok : cnfRU k cls = true) : RobUniLex z :=
  robUniLex_of_cnf' z cls h.forall hok

/-! ## Layer B: symbolic view levels for type 24 -/

variable {x : Fin 7 → ℝ³}

/-- A symbolic view level: `pair a b` = `x a - x b`, `nrm t p` = `N t` (`p`) or `-N t`, `free` = a supplied
vector (every sign it gives is a fact). -/
inductive Lev
  | pair (a b : Fin 7)
  | nrm (t : Fin 9) (pos : Bool)
  | free

/-- The vector of a level (`fr` is used by `free` only). -/
noncomputable def Lev.vec (F : S0xFac 9 s0x_S24 x) (fr : ℝ³) : Lev → ℝ³
  | .pair a b => x a - x b
  | .nrm t p => cond p (F.N t) (-F.N t)
  | .free => fr

/-- `SgnRel s r`: `r` has sign `s`. -/
def SgnRel (s : SignType) (r : ℝ) : Prop :=
  match s with
  | .pos => 0 < r
  | .zero => r = 0
  | .neg => r < 0

/-- `CmpRel s a b`: `a - b` has sign `s` (`.neg`: `a < b`). -/
def CmpRel (s : SignType) (a b : ℝ) : Prop :=
  match s with
  | .pos => b < a
  | .zero => a = b
  | .neg => a < b

theorem SgnRel.neg {s : SignType} {r : ℝ} (h : SgnRel s r) : SgnRel (-s) (-r) := by
  cases s
  · change -r = 0; change r = 0 at h; rw [h, neg_zero]
  · change 0 < -r; change r < 0 at h; linarith
  · change -r < 0; change 0 < r at h; linarith

theorem CmpRel.sgn {s : SignType} {a b : ℝ} (h : CmpRel s a b) : SgnRel s (a - b) := by
  cases s <;> simp only [CmpRel, SgnRel] at h ⊢ <;> linarith

theorem CmpRel.sgn_swap {s : SignType} {a b : ℝ} (h : CmpRel s b a) : SgnRel (-s) (a - b) := by
  have := h.sgn.neg
  rwa [neg_sub] at this

/-- Membership in a facet. -/
def memS (t : Fin 9) (v : Fin 7) : Bool := decide (v ∈ s0x_S24 t)

/-- Sign of `f t (x a) - f t (x b)` from membership (`none` when both are off `t`). -/
def pairSgn (t : Fin 9) (a b : Fin 7) : Option SignType :=
  match memS t a, memS t b with
  | true, true => some .zero
  | true, false => some .pos
  | false, true => some .neg
  | false, false => none

theorem pairSgn_sound (F : S0xFac 9 s0x_S24 x) {t : Fin 9} {a b : Fin 7} {s : SignType}
    (h : pairSgn t a b = some s) : SgnRel s (F.f t (x a) - F.f t (x b)) := by
  unfold pairSgn memS at h
  by_cases ha : a ∈ s0x_S24 t <;> by_cases hb : b ∈ s0x_S24 t <;>
    simp only [ha, hb, decide_true, decide_false, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · simp only [SgnRel, F.zero t a ha, F.zero t b hb, sub_self]
  · simp only [SgnRel, F.zero t a ha]; linarith [F.neg t b hb]
  · simp only [SgnRel, F.zero t b hb]; linarith [F.neg t a ha]

theorem s24_sep : ∀ a b : Fin 7, a ≠ b → ∃ t : Fin 9, a ∈ s0x_S24 t ∧ b ∉ s0x_S24 t := by decide

theorem N_ne_zero (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : F.N t ≠ 0 := by
  obtain ⟨j, i, hj, hi⟩ := s24_off t
  intro h0
  have e := F.inner_sub t j i
  rw [h0, inner_zero_left, F.zero t j hj] at e
  linarith [F.neg t i hi]

theorem sub_ne_zero_of_ne (F : S0xFac 9 s0x_S24 x) {a b : Fin 7} (hab : a ≠ b) : x a - x b ≠ 0 := by
  obtain ⟨t, ha, hb⟩ := s24_sep a b hab
  intro h0
  have e := F.inner_sub t a b
  rw [h0, inner_zero_right, F.zero t a ha] at e
  linarith [F.neg t b hb]

/-- Combinatorial sign of `⟪N t, level⟫`. -/
def Lev.facSgn (t : Fin 9) : Lev → Option SignType
  | .pair a b => pairSgn t a b
  | .nrm u p => if u = t then some (cond p .pos .neg) else none
  | .free => none

/-- Combinatorial sign of `⟪x v, level⟫ - ⟪x w, level⟫`. -/
def Lev.rimSgn (v w : Fin 7) : Lev → Option SignType
  | .pair a b =>
    if v = a ∧ w = b ∧ a ≠ b then some .pos else if v = b ∧ w = a ∧ a ≠ b then some .neg else none
  | .nrm t p => cond p (pairSgn t v w) ((pairSgn t v w).map Neg.neg)
  | .free => none

theorem Lev.facSgn_sound (F : S0xFac 9 s0x_S24 x) (fr : ℝ³) {lv : Lev} {t : Fin 9} {s : SignType}
    (h : lv.facSgn t = some s) : SgnRel s ⟪F.N t, lv.vec F fr⟫ := by
  cases lv with
  | pair a b =>
    simp only [Lev.facSgn] at h
    simp only [Lev.vec, F.inner_sub]
    exact pairSgn_sound F h
  | nrm u p =>
    simp only [Lev.facSgn] at h
    split_ifs at h with hu
    subst hu
    have hN : 0 < ⟪F.N u, F.N u⟫ := real_inner_self_pos.2 (N_ne_zero F u)
    cases p <;> simp only [cond, Option.some.injEq] at h <;> subst h <;> simp only [Lev.vec, cond, SgnRel]
    · rw [inner_neg_right]; linarith
    · exact hN
  | free => simp [Lev.facSgn] at h

theorem Lev.rimSgn_sound (F : S0xFac 9 s0x_S24 x) (fr : ℝ³) {lv : Lev} {v w : Fin 7} {s : SignType}
    (h : lv.rimSgn v w = some s) : SgnRel s (⟪x v, lv.vec F fr⟫ - ⟪x w, lv.vec F fr⟫) := by
  rw [← inner_sub_left]
  cases lv with
  | pair a b =>
    simp only [Lev.rimSgn] at h
    split_ifs at h with h1 h2 <;> simp only [Option.some.injEq] at h <;> subst h
    · obtain ⟨hv, hw, hab⟩ := h1
      rw [hv, hw]
      exact real_inner_self_pos.2 (sub_ne_zero_of_ne F hab)
    · obtain ⟨hv, hw, hab⟩ := h2
      rw [hv, hw]
      have := real_inner_self_pos.2 (sub_ne_zero_of_ne F hab)
      change ⟪x b - x a, x a - x b⟫ < 0
      rw [← neg_sub (x a) (x b), inner_neg_left]; linarith
  | nrm t p =>
    simp only [Lev.rimSgn] at h
    have e : ⟪x v - x w, F.N t⟫ = F.f t (x v) - F.f t (x w) := by rw [real_inner_comm, F.inner_sub]
    cases p
    · simp only [cond, Option.map_eq_some_iff] at h
      obtain ⟨s0, h0, rfl⟩ := h
      simp only [Lev.vec, cond, inner_neg_right, e]
      exact (pairSgn_sound F h0).neg
    · simp only [cond] at h
      simp only [Lev.vec, cond, e]
      exact pairSgn_sound F h
  | free => simp [Lev.rimSgn] at h

/-! ### Fact lists -/

/-- A facet fact `(t, l, s)`: `⟪N t, level l⟫` has sign `s`. -/
abbrev FacFact := Fin 9 × Fin 3 × SignType
/-- A rim fact `(v, w, l, s)`: `⟪x v, level l⟫ - ⟪x w, level l⟫` has sign `s` (`.neg`: `v` below `w`). -/
abbrev RimAtom := Fin 7 × Fin 7 × Fin 3 × SignType

/-- The three level vectors. -/
noncomputable def lvec (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³) (l : Fin 3) : ℝ³ :=
  (L l).vec F (fr l)

/-- Lex depth triple of a vertex. -/
noncomputable def lexZ (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³) (v : Fin 7) :
    ℝ × ℝ × ℝ :=
  (⟪x v, (L 0).vec F (fr 0)⟫, ⟪x v, (L 1).vec F (fr 1)⟫, ⟪x v, (L 2).vec F (fr 2)⟫)

def FacFacts (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³) (ff : List FacFact) : Prop :=
  AllP (fun p : FacFact => SgnRel p.2.2 ⟪F.N p.1, (L p.2.1).vec F (fr p.2.1)⟫) ff

def RimFacts (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³) (rf : List (List RimAtom)) : Prop :=
  CnfP (fun p : RimAtom => CmpRel p.2.2.2 ⟪x p.1, (L p.2.2.1).vec F (fr p.2.2.1)⟫
    ⟪x p.2.1, (L p.2.2.1).vec F (fr p.2.2.1)⟫) rf

/-- Whole-facet lex letter: facet `t` lex-up (`true`) or lex-down (`false`) in the view. -/
def FacLex (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³) (t : Fin 9) (up : Bool) : Prop :=
  cond up (LexPos3 ⟪F.N t, (L 0).vec F (fr 0)⟫ ⟪F.N t, (L 1).vec F (fr 1)⟫ ⟪F.N t, (L 2).vec F (fr 2)⟫)
    (LexPos3 (-⟪F.N t, (L 0).vec F (fr 0)⟫) (-⟪F.N t, (L 1).vec F (fr 1)⟫) (-⟪F.N t, (L 2).vec F (fr 2)⟫))

def LexFacFacts (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³) (lf : List (Fin 9 × Bool)) :
    Prop :=
  AllP (fun p : Fin 9 × Bool => FacLex F L fr p.1 p.2) lf

/-- Lex rim facts in CNF: atom `(v, w)` = `v` strictly below `w` (`LexLt3`). -/
def LexRimFacts (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³)
    (lr : List (List (Fin 7 × Fin 7))) : Prop :=
  CnfP (fun p : Fin 7 × Fin 7 => LexLt3 (lexZ F L fr p.1) (lexZ F L fr p.2)) lr

/-- Known sign of `⟪N t, level l⟫`: a fact, else membership. -/
def facSgnK (L : Fin 3 → Lev) (ff : List FacFact) (t : Fin 9) (l : Fin 3) : Option SignType :=
  match ff.find? (fun p => decide (p.1 = t ∧ p.2.1 = l)) with
  | some p => some p.2.2
  | none => (L l).facSgn t

/-- Known sign of `⟪x v, level l⟫ - ⟪x w, level l⟫`: a fact (either orientation), else membership. -/
def rimSgnK (L : Fin 3 → Lev) (rf : List RimAtom) (v w : Fin 7) (l : Fin 3) : Option SignType :=
  match rf.find? (fun p => decide (p.1 = v ∧ p.2.1 = w ∧ p.2.2.1 = l)) with
  | some p => some p.2.2.2
  | none =>
    match rf.find? (fun p => decide (p.1 = w ∧ p.2.1 = v ∧ p.2.2.1 = l)) with
    | some p => some (-p.2.2.2)
    | none => (L l).rimSgn v w

theorem facSgnK_sound (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³) {ff : List FacFact}
    (hff : FacFacts F L fr ff) (t : Fin 9) (l : Fin 3) (s : SignType) (h : facSgnK L ff t l = some s) :
    SgnRel s ⟪F.N t, (L l).vec F (fr l)⟫ := by
  unfold facSgnK at h
  split at h
  · rename_i p hp
    simp only [Option.some.injEq] at h
    subst h
    have hm := List.mem_of_find?_eq_some hp
    have hpr := List.find?_some hp
    simp only [decide_eq_true_eq] at hpr
    obtain ⟨h1, h2⟩ := hpr
    have := AllP.mem hff p hm
    rw [h1, h2] at this
    exact this
  · exact Lev.facSgn_sound F (fr l) h

theorem rimSgnK_sound (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³) {rf : List RimAtom}
    (hrf : ∀ p ∈ rf, CmpRel p.2.2.2 ⟪x p.1, (L p.2.2.1).vec F (fr p.2.2.1)⟫
      ⟪x p.2.1, (L p.2.2.1).vec F (fr p.2.2.1)⟫)
    (v w : Fin 7) (l : Fin 3) (s : SignType) (h : rimSgnK L rf v w l = some s) :
    SgnRel s (⟪x v, (L l).vec F (fr l)⟫ - ⟪x w, (L l).vec F (fr l)⟫) := by
  unfold rimSgnK at h
  rcases h1 : rf.find? (fun p => decide (p.1 = v ∧ p.2.1 = w ∧ p.2.2.1 = l)) with _ | p
  · rw [h1] at h
    simp only at h
    rcases h2 : rf.find? (fun p => decide (p.1 = w ∧ p.2.1 = v ∧ p.2.2.1 = l)) with _ | p
    · rw [h2] at h
      exact Lev.rimSgn_sound F (fr l) h
    · rw [h2] at h
      simp only [Option.some.injEq] at h
      subst h
      have hpr := List.find?_some h2
      simp only [decide_eq_true_eq] at hpr
      obtain ⟨e1, e2, e3⟩ := hpr
      have := hrf p (List.mem_of_find?_eq_some h2)
      rw [e1, e2, e3] at this
      exact this.sgn_swap
  · rw [h1] at h
    simp only [Option.some.injEq] at h
    subst h
    have hpr := List.find?_some h1
    simp only [decide_eq_true_eq] at hpr
    obtain ⟨e1, e2, e3⟩ := hpr
    have := hrf p (List.mem_of_find?_eq_some h1)
    rw [e1, e2, e3] at this
    exact this.sgn

/-! ### Lex decisions -/

/-- Lex-positive from three (partially) known signs. -/
def lexB : Option SignType → Option SignType → Option SignType → Bool
  | some .pos, _, _ => true
  | some .zero, some .pos, _ => true
  | some .zero, some .zero, some .pos => true
  | _, _, _ => false

/-- Negated known sign. -/
def negO (o : Option SignType) : Option SignType := o.map Neg.neg

theorem lexB_sound {o0 o1 o2 : Option SignType} {a b c : ℝ} (h : lexB o0 o1 o2 = true)
    (h0 : ∀ s, o0 = some s → SgnRel s a) (h1 : ∀ s, o1 = some s → SgnRel s b)
    (h2 : ∀ s, o2 = some s → SgnRel s c) : LexPos3 a b c := by
  unfold lexB at h
  split at h
  · exact Or.inl (h0 _ rfl)
  · exact Or.inr ⟨h0 _ rfl, Or.inl (h1 _ rfl)⟩
  · exact Or.inr ⟨h0 _ rfl, Or.inr ⟨h1 _ rfl, h2 _ rfl⟩⟩
  · exact absurd h Bool.false_ne_true

theorem negO_sound {o : Option SignType} {a : ℝ} (h : ∀ s, o = some s → SgnRel s a) :
    ∀ s, negO o = some s → SgnRel s (-a) := by
  intro s hs
  simp only [negO, Option.map_eq_some_iff] at hs
  obtain ⟨s0, h0, rfl⟩ := hs
  exact (h s0 h0).neg

/-! ### The checks -/

/-- Cycle check: `k ≥ 4`, `c` injective, `c` an up/down silhouette of `U`, `Dn`. -/
def cycOK {k : ℕ} [NeZero k] (c : ZMod k → Fin 7) (U Dn : Finset (Fin 9)) : Bool :=
  decide (4 ≤ k) && decide (Function.Injective c) && decide (S0xCycUD s0x_S24 c U Dn)

/-- Facet check: every `U` facet lex-up and every `Dn` facet lex-down, from `facSgnK` or a whole-facet letter. -/
def facOK (L : Fin 3 → Lev) (U Dn : Finset (Fin 9)) (ff : List FacFact) (lf : List (Fin 9 × Bool)) : Bool :=
  (List.finRange 9).all fun t =>
    (!decide (t ∈ U) || decide ((t, true) ∈ lf) ||
      lexB (facSgnK L ff t 0) (facSgnK L ff t 1) (facSgnK L ff t 2)) &&
    (!decide (t ∈ Dn) || decide ((t, false) ∈ lf) ||
      lexB (negO (facSgnK L ff t 0)) (negO (facSgnK L ff t 1)) (negO (facSgnK L ff t 2)))

/-- Cell part of the view check (no rim). -/
def cellOK (L : Fin 3 → Lev) {k : ℕ} [NeZero k] (c : ZMod k → Fin 7) (U Dn : Finset (Fin 9))
    (ff : List FacFact) (lf : List (Fin 9 × Bool)) : Bool :=
  cycOK c U Dn && facOK L U Dn ff lf

/-- Position of `v` on the cycle. -/
def posOf {k : ℕ} (c : ZMod k → Fin 7) (v : Fin 7) : Option ℕ :=
  (List.range k).find? fun (i : ℕ) => decide (c (i : ZMod k) = v)

/-- Positions of a vertex pair. -/
def atomPos {k : ℕ} (c : ZMod k → Fin 7) (p : Fin 7 × Fin 7) : Option (ℕ × ℕ) :=
  match posOf c p.1, posOf c p.2 with
  | some i, some j => some (i, j)
  | _, _ => none

/-- Positions of a lex clause (`none` if some atom is off the rim: the clause is then dropped). -/
def clausePos {k : ℕ} (c : ZMod k → Fin 7) : List (Fin 7 × Fin 7) → Option (List (ℕ × ℕ))
  | [] => some []
  | p :: l =>
    match atomPos c p, clausePos c l with
    | some q, some r => some (q :: r)
    | _, _ => none

/-- Strict lex pairs of rim positions decided by `rimSgnK` (with the chosen rim facts `ch`). -/
def derivedPairs (L : Fin 3 → Lev) (ch : List RimAtom) {k : ℕ} (c : ZMod k → Fin 7) : List (List (ℕ × ℕ)) :=
  (List.range k).flatMap fun (i : ℕ) => (List.range k).filterMap fun (j : ℕ) =>
    if lexB (rimSgnK L ch (c j) (c i) 0) (rimSgnK L ch (c j) (c i) 1) (rimSgnK L ch (c j) (c i) 2)
    then some [(i, j)] else none

/-- Rim check: for every choice of rim facts, the derived pairs and the lex clauses pass `cnfRU`. -/
def rimOK (L : Fin 3 → Lev) {k : ℕ} (c : ZMod k → Fin 7) (rf : List (List RimAtom))
    (lr : List (List (Fin 7 × Fin 7))) : Bool :=
  (choices rf).all fun ch => cnfRU k (derivedPairs L ch c ++ lr.filterMap (clausePos c))

/-- **The view check**: cycle, facets, rim. -/
def viewOK (L : Fin 3 → Lev) {k : ℕ} [NeZero k] (c : ZMod k → Fin 7) (U Dn : Finset (Fin 9))
    (ff : List FacFact) (rf : List (List RimAtom)) (lf : List (Fin 9 × Bool)) (lr : List (List (Fin 7 × Fin 7))) :
    Bool :=
  cellOK L c U Dn ff lf && rimOK L c rf lr

/-! ### Soundness -/

theorem posOf_sound {k : ℕ} {c : ZMod k → Fin 7} {v : Fin 7} {i : ℕ} (h : posOf c v = some i) :
    c (i : ZMod k) = v := by
  have := List.find?_some h
  simpa using this

theorem clausePos_sound (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³) {k : ℕ}
    (c : ZMod k → Fin 7) : ∀ (cl : List (Fin 7 × Fin 7)) (cl' : List (ℕ × ℕ)), clausePos c cl = some cl' →
      (∃ p ∈ cl, LexLt3 (lexZ F L fr p.1) (lexZ F L fr p.2)) →
      ∃ q ∈ cl', LexLt3 (lexZ F L fr (c (q.1 : ZMod k))) (lexZ F L fr (c (q.2 : ZMod k)))
  | [], _, _, ⟨p, hp, _⟩ => absurd hp List.not_mem_nil
  | p :: l, cl', h, ⟨a, ha, hlt⟩ => by
    unfold clausePos at h
    split at h
    · rename_i q r hq hr
      simp only [Option.some.injEq] at h
      subst h
      rcases List.mem_cons.1 ha with rfl | ha
      · refine ⟨q, List.mem_cons_self, ?_⟩
        unfold atomPos at hq
        split at hq
        · rename_i i j hi hj
          simp only [Option.some.injEq] at hq
          subst hq
          rw [posOf_sound hi, posOf_sound hj]
          exact hlt
        · exact absurd hq (by simp)
      · obtain ⟨q', hq', h'⟩ := clausePos_sound F L fr c l r hr ⟨a, ha, hlt⟩
        exact ⟨q', List.mem_cons_of_mem _ hq', h'⟩
    · exact absurd h (by simp)

theorem facOK_sound (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³) {U Dn : Finset (Fin 9)}
    {ff : List FacFact} (hff : FacFacts F L fr ff) {lf : List (Fin 9 × Bool)} (hlf : LexFacFacts F L fr lf)
    (hok : facOK L U Dn ff lf = true) :
    (∀ t ∈ U, LexPos3 ⟪F.N t, (L 0).vec F (fr 0)⟫ ⟪F.N t, (L 1).vec F (fr 1)⟫ ⟪F.N t, (L 2).vec F (fr 2)⟫) ∧
    (∀ t ∈ Dn, LexPos3 (-⟪F.N t, (L 0).vec F (fr 0)⟫) (-⟪F.N t, (L 1).vec F (fr 1)⟫)
      (-⟪F.N t, (L 2).vec F (fr 2)⟫)) := by
  have hs := facSgnK_sound F L fr hff
  have hl := AllP.mem hlf
  constructor
  · intro t ht
    have h := List.all_eq_true.1 hok t (List.mem_finRange t)
    rw [Bool.and_eq_true] at h
    have h1 := h.1
    simp only [decide_eq_true ht, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with h1 | h1
    · exact hl _ h1
    · exact lexB_sound h1 (hs t 0) (hs t 1) (hs t 2)
  · intro t ht
    have h := List.all_eq_true.1 hok t (List.mem_finRange t)
    rw [Bool.and_eq_true] at h
    have h1 := h.2
    simp only [decide_eq_true ht, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with h1 | h1
    · exact hl _ h1
    · exact lexB_sound h1 (negO_sound (hs t 0)) (negO_sound (hs t 1)) (negO_sound (hs t 2))

theorem rimOK_sound (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³) {k : ℕ} [NeZero k]
    (c : ZMod k → Fin 7) {rf : List (List RimAtom)} (hrf : RimFacts F L fr rf)
    {lr : List (List (Fin 7 × Fin 7))} (hlr : LexRimFacts F L fr lr) (hok : rimOK L c rf lr = true) :
    RobUniLex fun i => lexZ F L fr (c i) := by
  obtain ⟨ch, hch, hall⟩ := exists_choice hrf.forall
  have hc := List.all_eq_true.1 hok ch hch
  refine robUniLex_of_cnf' _ _ ?_ hc
  intro cl hcl
  rcases List.mem_append.1 hcl with hcl | hcl
  · simp only [derivedPairs, List.mem_flatMap, List.mem_range, List.mem_filterMap] at hcl
    obtain ⟨i, -, j, -, hij⟩ := hcl
    split_ifs at hij with hb
    simp only [Option.some.injEq] at hij
    subst hij
    refine ⟨(i, j), List.mem_singleton_self _, ?_⟩
    have hs := rimSgnK_sound F L fr hall (c ((j : ℕ) : ZMod k)) (c ((i : ℕ) : ZMod k))
    exact lexB_sound hb (hs 0) (hs 1) (hs 2)
  · rw [List.mem_filterMap] at hcl
    obtain ⟨cl0, hcl0, hpos⟩ := hcl
    exact clausePos_sound F L fr c cl0 cl hpos (AnyP.exists (AllP.mem hlr cl0 hcl0))

/-- **Generic view lemma, rim supplied**: levels `L` (vectors `(L l).vec F (fr l)`), cycle `c`, facets `U`/`Dn`,
facet facts `ff`, whole-facet letters `lf`, `cellOK … = true` (by `decide`) and the rim `RobUniLex`. -/
theorem lexAny_of_view_R (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³) {k : ℕ} [NeZero k]
    (c : ZMod k → Fin 7) (U Dn : Finset (Fin 9)) (ff : List FacFact) (hff : FacFacts F L fr ff)
    (lf : List (Fin 9 × Bool)) (hlf : LexFacFacts F L fr lf) (hok : cellOK L c U Dn ff lf = true)
    (hR : RobUniLex fun i => lexZ F L fr (c i)) : Gen.LexAny F := by
  simp only [cellOK, cycOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hk, hinj⟩, hcyc⟩, hfac⟩ := hok
  obtain ⟨hU, hD⟩ := facOK_sound F L fr hff hlf hfac
  exact ⟨k, inferInstance, c, U, Dn, (L 0).vec F (fr 0), (L 1).vec F (fr 1), (L 2).vec F (fr 2), hk, hinj, hcyc,
    hU, hD, hR⟩

/-- **Generic view lemma**: as `lexAny_of_view_R`, with the rim certified by `viewOK` from the combinatorial rim
signs, the level comparisons `rf` (CNF) and the lex comparisons `lr` (CNF). -/
theorem lexAny_of_view (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³) {k : ℕ} [NeZero k]
    (c : ZMod k → Fin 7) (U Dn : Finset (Fin 9)) (ff : List FacFact) (hff : FacFacts F L fr ff)
    (rf : List (List RimAtom)) (hrf : RimFacts F L fr rf) (lf : List (Fin 9 × Bool))
    (hlf : LexFacFacts F L fr lf) (lr : List (List (Fin 7 × Fin 7))) (hlr : LexRimFacts F L fr lr)
    (hok : viewOK L c U Dn ff rf lf lr = true) : Gen.LexAny F := by
  rw [viewOK, Bool.and_eq_true] at hok
  exact lexAny_of_view_R F L fr c U Dn ff hff lf hlf hok.1 (rimOK_sound F L fr c hrf hlr hok.2)

/-! ### Negative controls: the rim checker rejects insufficient certificates -/

example : cnfRU 5 [[(2, 1)], [(3, 2)]] = false := by decide
example : cnfRU 5 [[(2, 1)], [(3, 2)], [(4, 0), (0, 4)]] = false := by decide

end Minimality.T24.ViewGen

/-! ## Re-derivations of existing lemmas -/

namespace Minimality.T24.OSpec

open Minimality.FaceChord Minimality.T24.Stmt Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19
open Minimality.T24.ViewGen

variable {x : Fin 7 → ℝ³}

/-- `robUniLex_five_bs1` (Type24OffOB1S1) through `robUniLex_of_cnf`. -/
theorem robUniLex_five_bs1' (z : ZMod 5 → ℝ × ℝ × ℝ) (h21 : LexLt3 (z 2) (z 1)) (h32 : LexLt3 (z 3) (z 2))
    (h40 : LexLt3 (z 4) (z 0)) : RobUniLex z :=
  robUniLex_of_cnf z [[(2, 1)], [(3, 2)], [(4, 0)]] ⟨h21, h32, h40⟩ (by decide)

/-- `robUniLex_five_dwA` (Type24OffOB1DW) through `robUniLex_of_cnf`. -/
theorem robUniLex_five_dwA' (z : ZMod 5 → ℝ × ℝ × ℝ) (h10 : (z 1).1 < (z 0).1) (h34 : (z 3).1 < (z 4).1)
    (hV : (z 2).1 < (z 1).1 ∨ (z 2).1 < (z 3).1) : RobUniLex z :=
  robUniLex_of_cnf z [[(1, 0)], [(3, 4)], [(2, 1), (2, 3)]]
    ⟨lexLt3_of_lt h10, lexLt3_of_lt h34, hV.imp lexLt3_of_lt lexLt3_of_lt⟩ (by decide)

/-- `robUniLex_six_dw` (Type24OffOB1Bs) through `robUniLex_of_cnf` (36 choices). -/
theorem robUniLex_six_dw' (z : ZMod 6 → ℝ × ℝ × ℝ)
    (hV : LexLt3 (z 3) (z 2) ∨ LexLt3 (z 3) (z 4)) (hL : LexLt3 (z 5) (z 0) ∨ LexLt3 (z 1) (z 0))
    (c1 : LexLt3 (z 4) (z 5) ∨ LexLt3 (z 4) (z 3) ∨ LexLt3 (z 0) (z 5))
    (c2 : LexLt3 (z 2) (z 1) ∨ LexLt3 (z 2) (z 3) ∨ LexLt3 (z 0) (z 1)) : RobUniLex z :=
  robUniLex_of_cnf z [[(3, 2), (3, 4)], [(5, 0), (1, 0)], [(4, 5), (4, 3), (0, 5)], [(2, 1), (2, 3), (0, 1)]]
    ⟨hV, hL, c1, c2⟩ (by decide)

/-- `lexAny_of_bsView` (Type24OffOB1Bs) through `lexAny_of_view_R`: `012 016 025` up, `0345 046 346` down are
derived from membership; `126`, `235`, `236` are the letters of `BsViewOK`. -/
theorem lexAny_of_bsView' (F : S0xFac 9 s0x_S24 x) (h : BsViewOK F) : Gen.LexAny F := by
  obtain ⟨h5, h7, ⟨h6, hR⟩ | ⟨h6, hR⟩⟩ := h
  · exact lexAny_of_view_R F ![.pair 0 4, .pair 5 0, .nrm 3 false] 0 rimBA UBA DnBA [] trivial
      [(5, true), (6, false), (7, false)] ⟨h5, h6, h7⟩ (by decide) hR
  · exact lexAny_of_view_R F ![.pair 0 4, .pair 5 0, .nrm 3 false] 0 rimBB UBB DnBB [] trivial
      [(5, true), (6, true), (7, false)] ⟨h5, h6, h7⟩ (by decide) hR

/-- `lexAny_of_horizA` (Type24OffOB1DW) through `lexAny_of_view`: levels `(m, N3, N3)`, ten facet facts (the
existing `dw_n*` lemmas), three rim clauses (the junctions and `dw_vA`); no `robUniLex_five_dwA`. -/
theorem lexAny_of_horizA' (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) {s t α β : ℝ}
    (hs0 : 0 < s) (ht0 : 0 < t) (hs1 : s < 1) (ht1 : t < 1) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hα : 0 < α) (hβ : 0 < β)
    (j6 : 0 < ⟪x 6 - x 4, dwM x α β⟫) (j2 : 0 < ⟪x 2 - x 5, dwM x α β⟫) : Gen.LexAny F := by
  rw [inner_sub_left, sub_pos] at j6 j2
  exact lexAny_of_view F ![.free, .nrm 3 true, .nrm 3 true] ![dwM x α β, 0, 0] rimHA UHA DnHA
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (4, 0, .neg), (3, 0, .zero), (5, 0, .zero), (5, 1, .neg),
      (6, 0, .pos), (7, 0, .pos), (8, 0, .pos)]
    ⟨dw_n_of_mem0 F hα hβ 0 (by decide) (by decide) (by decide),
      dw_n_of_mem0 F hα hβ 1 (by decide) (by decide) (by decide), dw_n2 F hα, dw_n4 F hβ, dw_n3 F α β,
      dw_n5 F hw4 hw5 α β, bs_n53_neg F hw4 hw5, dw_n6 F hs0 ht1 hα hβ hdec,
      dw_n7 F hs0 ht0 hs1 ht1 hst hα hβ hdec, dw_n8 F hs1 ht0 hα hβ hdec⟩
    [[(5, 2, 0, .neg)], [(4, 6, 0, .neg)], [(0, 5, 0, .neg), (0, 4, 0, .neg)]] ⟨j2, j6, dw_vA F hα hβ⟩
    [] trivial [] trivial (by decide)

/-- Negative control: without the `346` fact `(8, 0, .pos)` the horizontal view A check fails. -/
example : viewOK ![.free, .nrm 3 true, .nrm 3 true] rimHA UHA DnHA
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (4, 0, .neg), (3, 0, .zero), (5, 0, .zero), (5, 1, .neg),
      (6, 0, .pos), (7, 0, .pos)]
    [[(5, 2, 0, .neg)], [(4, 6, 0, .neg)], [(0, 5, 0, .neg), (0, 4, 0, .neg)]] [] [] = false := by decide

/-- Negative control: without the clause `dw_vA` the rim of horizontal view A is not certified. -/
example : viewOK ![.free, .nrm 3 true, .nrm 3 true] rimHA UHA DnHA
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (4, 0, .neg), (3, 0, .zero), (5, 0, .zero), (5, 1, .neg),
      (6, 0, .pos), (7, 0, .pos), (8, 0, .pos)]
    [[(5, 2, 0, .neg)], [(4, 6, 0, .neg)]] [] [] = false := by decide

set_option maxHeartbeats 1000000 in
/-- `dw5_viewB` (Type24OffOB1DW4) through `lexAny_of_view`: the mathematical part is unchanged; the facet
`rcases` and `robUniLex_six_dw` become seven facet facts and four rim facts.  Levels `(x 1 - x 6, w, N3)`. -/
theorem dw5_viewB' (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (hw5 : oblX0 x 5 = 1) {s t : ℝ} (hs : 0 < s)
    (hst : 1 < s + t) (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) (hb35 : oblX2 x 3 < oblX2 x 5)
    (ha6 : 0 < ⟪x 1 - x 6, x 2 - x 6⟫) (hG : 0 < ⟪x 2 - x 1, x 6 - x 1⟫)
    (hR : 0 < ⟪x 2 - x 5, x 1 - x 6⟫) : Gen.LexAny F := by
  have T := M4.type24OfFac F
  have hw3 : oblX0 x 3 = 1 := by rw [obl3_a F hd, hw4, hw5]; ring
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hc54 : oblX6 x 5 < oblX6 x 4 := by rw [hw4, hw5] at b4; linarith
  have hc3 := dw5_c3 F hd
  have hq : 0 < oblX6 x 3 - oblX6 x 5 := by
    rw [hc3]; nlinarith [mul_pos hs (sub_pos.2 hc54), mul_pos (sub_pos.2 hst) hc5]
  have hN3 : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.mpr (n3_ne_zero F)
  have h53 := bs_n53_neg F hw4 hw5
  obtain ⟨f32, f36⟩ := dw5_f3 F hw4 hw5 b3 b4
  have hG6 : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (dw5_g6_ne F)
  -- the facet `235`: `(c3 - c5) K6 = (b5 - b3) K1`, `K1 = -f6(x 1)`, `K6 = f6(x 6) - f6(x 1)`
  have e3 := M4.fac_eval F 6 3
  have e5 := M4.fac_eval F 6 5
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide), hw3] at e3
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide), hw5] at e5
  have f61 := F.neg 6 1 (by decide)
  have f66 := F.neg 6 6 (by decide)
  have kk : (oblX6 x 3 - oblX6 x 5) * (F.f 6 (x 6) - F.f 6 (x 1)) =
      (oblX2 x 5 - oblX2 x 3) * (-F.f 6 (x 1)) := by linear_combination e5 - e3
  have hK6 : 0 < F.f 6 (x 6) - F.f 6 (x 1) := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos (sub_pos.2 hb35) (neg_pos.2 f61), mul_nonneg hq.le (neg_nonneg.2 hc)]
  have hqb : oblX2 x 5 - oblX2 x 3 < oblX6 x 3 - oblX6 x 5 := by
    by_contra hc; push Not at hc
    nlinarith [mul_le_mul_of_nonneg_right hc (neg_pos.2 f61).le, mul_pos hq (by linarith : (0:ℝ) < -F.f 6 (x 6))]
  -- level-1 facts along `u = x 1 - x 6`
  have g66 : ⟪x 1 - x 6, x 2 - x 6⟫ = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [show x 1 - x 6 = -(x 6 - x 1) by abel, show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, inner_neg_left,
      inner_sub_right, real_inner_comm (x 2 - x 1) (x 6 - x 1)]; ring
  have neg6 : ∀ v : Fin 7, ⟪x v - x 0, x 1 - x 6⟫ = -⟪x v - x 0, x 6 - x 1⟫ := by
    intro v; rw [show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_right]
  have t4 := dw5_top F hw4 (x 6 - x 1)
  have t3 := dw5_top F hw3 (x 6 - x 1)
  have t5 := dw5_top F hw5 (x 6 - x 1)
  have l40 : ⟪x 4, x 1 - x 6⟫ < ⟪x 0, x 1 - x 6⟫ := by
    have := neg6 4
    rw [t4, inner_sub_left] at this
    nlinarith [mul_pos hb4 hG, mul_pos hc4 hG6]
  have l35 : ⟪x 3, x 1 - x 6⟫ < ⟪x 5, x 1 - x 6⟫ := by
    have h3 := neg6 3
    have h5 := neg6 5
    rw [t3, inner_sub_left] at h3
    rw [t5, inner_sub_left] at h5
    have P1 := mul_pos hq (by linarith : (0:ℝ) < ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫)
    have P2 := mul_pos (sub_pos.2 hqb) hG
    have key : ⟪x 5, x 1 - x 6⟫ - ⟪x 3, x 1 - x 6⟫ =
        (oblX6 x 3 - oblX6 x 5) * (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫) +
          (oblX6 x 3 - oblX6 x 5 - (oblX2 x 5 - oblX2 x 3)) * ⟪x 2 - x 1, x 6 - x 1⟫ := by
      linear_combination h5 - h3
    linarith
  have l52 : ⟪x 5, x 1 - x 6⟫ < ⟪x 2, x 1 - x 6⟫ := by rw [inner_sub_left] at hR; linarith
  have l21 : ⟪x 2, x 1 - x 6⟫ < ⟪x 1, x 1 - x 6⟫ := by
    have e : ⟪x 1 - x 2, x 1 - x 6⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := by
      rw [show x 1 - x 2 = -(x 2 - x 1) by abel, show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_neg]
    rw [inner_sub_left] at e; linarith
  have f2 : 0 < ⟪F.N 2, x 1 - x 6⟫ := by
    have e := M4.fac_eval F 2 5
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide), hw5] at e
    have f21 := F.neg 2 1 (by decide)
    have k : oblX6 x 5 * (F.f 2 (x 6) - F.f 2 (x 1)) = oblX2 x 5 * F.f 2 (x 1) := by
      linear_combination (-1 : ℝ) * e
    have hn : oblX6 x 5 * (F.f 2 (x 6) - F.f 2 (x 1)) < 0 := by rw [k]; exact mul_neg_of_pos_of_neg hb5 f21
    have := neg_of_mul_neg_right hn hc5.le
    rw [F.inner_sub 2 1 6]; linarith
  have f1 : ⟪F.N 1, dwW x⟫ < 0 := by
    rw [dwW_n, F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
    have := mul_neg_of_pos_of_neg hG6 (F.neg 1 2 (by decide))
    simp only [sub_zero, sub_self, mul_zero]; linarith
  have f3a : ⟪F.N 3, x 1 - x 6⟫ = 0 := by rw [F.inner_sub 3 1 6, f36]; ring
  have f3b : ⟪F.N 3, dwW x⟫ = 0 := by rw [dwW_n, f32, f36]; ring
  have f5 : ⟪F.N 5, dwW x⟫ = 0 := by
    rw [dwW_n, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]; ring
  have f6 : ⟪F.N 6, x 1 - x 6⟫ < 0 := by rw [F.inner_sub 6 1 6]; linarith
  exact lexAny_of_view F ![.pair 1 6, .free, .nrm 3 true] ![0, dwW x, 0] rimC0152 UC0152 DnC0152
    [(2, 0, .pos), (3, 0, .zero), (3, 1, .zero), (1, 1, .neg), (5, 1, .zero), (5, 2, .neg), (6, 0, .neg)]
    ⟨f2, f3a, f3b, f1, f5, h53, f6⟩
    [[(4, 0, 0, .neg)], [(3, 5, 0, .neg)], [(5, 2, 0, .neg)], [(2, 1, 0, .neg)]] ⟨l40, l35, l52, l21⟩
    [] trivial [] trivial (by decide)

end Minimality.T24.OSpec
