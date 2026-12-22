module
public import Minimality.GenericLeaves
public import Minimality.RimCellClosed
public import Minimality.SlideDS
public import Minimality.Type24SAT.Facets24
public import Minimality.Sym24Transport

/-! Item 1 of GENREV24-HOLE: the Q4, edge-cone and closed-cell leaves all give `Gen.LexAny`.
`Q4Any` and `EdgeAny` therefore imply `LexAny`, so the negated conjuncts `¬ Q4Any`, `¬ EdgeAny` of `Hole24` are
redundant (they do not shrink the hole). -/

set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Filter

@[expose] public section

namespace Minimality.GenRev
open Minimality Minimality.H21 Minimality.LexCell

variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

/-- Item 1a: a closed-cell RobUni view is a `LexAny` witness (body of `isRupert_of_closedCell_via_lex`). -/
theorem lexAny_of_closedCell {k : ℕ} [NeZero k] (hk : 4 ≤ k) (F : S0xFac m S x)
    {c : ZMod k → Fin n} (hc : Function.Injective c)
    {U Dn : Finset (Fin m)} (hcyc : S0xCycUD S c U Dn) {a u₀ : ℝ³} (ha : CellAt F U Dn a)
    (hu : CellLe F U Dn u₀) (hR : RobUni (fun i => ⟪x (c i), u₀⟫)) :
    Gen.LexAny F := by
  refine ⟨k, inferInstance, c, U, Dn, u₀, a - u₀, 0, hk, hc, hcyc, ?_, ?_, ?_⟩
  · intro t ht
    rcases (hu.1 t ht).lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h.symm, Or.inl ?_⟩
      rw [inner_sub_right, ← h]; simpa using ha.1 t ht
  · intro t ht
    rcases (hu.2 t ht).lt_or_eq with h | h
    · exact Or.inl (by linarith)
    · refine Or.inr ⟨by rw [h]; simp, Or.inl ?_⟩
      rw [inner_sub_right, h]; have := ha.2 t ht; simp; linarith
  · intro B b c d h1 h2 h3 h4
    have := hR B b c d h1 h2 h3 h4
    by_contra hn
    push Not at hn
    have key : ∀ p q : ℝ³, ¬ LexLt3 (⟪p, u₀⟫, ⟪p, a - u₀⟫, ⟪p, (0 : ℝ³)⟫)
        (⟪q, u₀⟫, ⟪q, a - u₀⟫, ⟪q, (0 : ℝ³)⟫) → ⟪q, u₀⟫ ≤ ⟪p, u₀⟫ := by
      intro p q h
      by_contra h'
      exact h (Or.inl (by simp only; linarith [not_le.1 h']))
    exact this ⟨key _ _ hn.1, key _ _ hn.2.1, key _ _ hn.2.2.1, key _ _ hn.2.2.2⟩

end Minimality.GenRev
