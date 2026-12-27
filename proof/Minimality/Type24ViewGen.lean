module

public import MathlibSubset
public import Minimality.Type24HoleStatement
public import Minimality.Type24BeltCell
public import Minimality.SplitEdgePlane
public import Minimality.FaceChordEdge
public import Minimality.Type24ROff
public import Minimality.RimOrder
public import Minimality.MonoCorner
public import Minimality.Q4Lex

/-!
# Robust unimodality from comparisons of depths

`robUniLex_of_cnf`: `RobUniLex z` for a cycle of any length `k` from strict comparisons `z i < z j` given in CNF (clauses of position pairs), checked by
`cnfRU`: for every choice from the clauses the transitive closure of the comparisons has, in every alternating quadruple, an even position below an odd one.
`decide` evaluates it.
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

private theorem AnyP.exists {α : Type} {P : α → Prop} : ∀ {l : List α}, AnyP P l → ∃ a ∈ l, P a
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

private theorem lexLt3_irrefl (p : ℝ × ℝ × ℝ) : ¬ LexLt3 p p := by
  unfold LexLt3 LexPos3
  simp only [sub_self, lt_self_iff_false, true_and, false_or, not_false_eq_true]

/-- One Warshall step at pivot `p`. -/
def wStep (R : List (ℕ × ℕ)) (p : ℕ) : List (ℕ × ℕ) :=
  R ++ (R.filter fun a => a.2 == p).flatMap fun a => (R.filter fun b => b.1 == p).map fun b => (a.1, b.2)

/-- Transitive closure of a pair list on positions `0 … k-1` (Warshall). -/
def closeW (k : ℕ) (R : List (ℕ × ℕ)) : List (ℕ × ℕ) := (List.range k).foldl wStep R

private theorem wStep_sound {P : ℕ → ℕ → Prop} (htr : ∀ a b c, P a b → P b c → P a c) {R : List (ℕ × ℕ)}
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

private theorem robUniLex_of_cnf' {k : ℕ} [NeZero k] (z : ZMod k → ℝ × ℝ × ℝ) (cls : List (List (ℕ × ℕ)))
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

theorem s24_sep : ∀ a b : Fin 7, a ≠ b → ∃ t : Fin 9, a ∈ s0x_S24 t ∧ b ∉ s0x_S24 t := by decide

theorem sub_ne_zero_of_ne (F : S0xFac 9 s0x_S24 x) {a b : Fin 7} (hab : a ≠ b) : x a - x b ≠ 0 := by
  obtain ⟨t, ha, hb⟩ := s24_sep a b hab
  intro h0
  have e := F.inner_sub t a b
  rw [h0, inner_zero_right, F.zero t a ha] at e
  linarith [F.neg t b hb]

/-! ### Negative controls: the rim checker rejects insufficient certificates -/

example : cnfRU 5 [[(2, 1)], [(3, 2)]] = false := by decide
example : cnfRU 5 [[(2, 1)], [(3, 2)], [(4, 0), (0, 4)]] = false := by decide

end Minimality.T24.ViewGen
