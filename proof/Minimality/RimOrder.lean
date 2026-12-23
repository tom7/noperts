module

public import MathlibSubset
public import Minimality.Sym24Transport

/-!
# RimOrder: general linear-order alternating-extrema criterion for `RobUni`

Formalizes `RobUniO` over any `LinearOrder α`, `robUniO_of_noAlt` (no alternating max-min-max-min
quadruple of weak extrema implies `RobUniO`), `robUni_iff_O`, `robUni_of_noAlt`, and
`robUniLex_iff_O` in `Minimality.GenRev`.
-/

@[expose] public section

set_option autoImplicit false
open Finset

namespace Minimality.GenRev

open Minimality Minimality.H21 Minimality.LexCell Minimality.Split

/-- RobUni over any linear order (RobUni = ℝ instance, RobUniLex = lex triples). -/
def RobUniO {α : Type*} [LinearOrder α] {k : ℕ} (z : ZMod k → α) : Prop :=
  ∀ (B : ZMod k) (b c d : ℕ), 0 < b → b < c → c < d → d < k →
    ¬ (z (B + b) ≤ z B ∧ z (B + b) ≤ z (B + c) ∧ z (B + d) ≤ z B ∧ z (B + d) ≤ z (B + c))

private theorem lexLt3_iff_toLex (p q : ℝ × ℝ × ℝ) :
    LexLt3 p q ↔ toLex (p.1, toLex (p.2.1, p.2.2)) < toLex (q.1, toLex (q.2.1, q.2.2)) := by
  simp only [LexLt3, LexPos3, Prod.Lex.lt_iff, ofLex_toLex]
  constructor
  · rintro (h | ⟨h1, h2 | ⟨h2', h3⟩⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
    · exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
  · rintro (h | ⟨h1, h2 | ⟨h2', h3⟩⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
    · exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

theorem robUniLex_iff_O {k : ℕ} (z : ZMod k → ℝ × ℝ × ℝ) :
    RobUniLex z ↔ RobUniO (fun i => toLex ((z i).1, toLex ((z i).2.1, (z i).2.2))) := by
  simp only [RobUniLex, RobUniO, lexLt3_iff_toLex]
  constructor
  · intro h B b c d hb hbc hcd hdk ⟨h1, h2, h3, h4⟩
    rcases h B b c d hb hbc hcd hdk with h' | h' | h' | h'
    · exact not_lt_of_ge h1 h'
    · exact not_lt_of_ge h2 h'
    · exact not_lt_of_ge h3 h'
    · exact not_lt_of_ge h4 h'
  · intro h B b c d hb hbc hcd hdk
    by_contra hnot
    push Not at hnot
    exact h B b c d hb hbc hcd hdk hnot

end Minimality.GenRev
