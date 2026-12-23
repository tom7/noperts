module

public import Minimality.RimCellClosed
public import Minimality.GenericLeaves

@[expose] public section

/-!
# Lemma Q4 on a closed cell gives a lex cell (job OSPEC2, nopert229 notes/OPENSPECIAL-STRATEGY.md)

`H21.isRupert_of_closedCell_q4` (RimCellClosed.lean) finds a view in the OPEN cell where the 4-rim is robustly
unimodal and concludes `IsRupert` through `isRupert_of_closedCell`.  That view is itself a lex cell (`d1 = d2 = 0`),
so the same hypotheses give `Gen.LexAny F`.  Consequence: every leaf built on `isRupert_of_closedCell_q4` (the Q45
corner cells `q45_B1_cell` .. `q45_C2_cell`, BandTwo, Cell0234, OrthoView2, ...) is excluded by `¬ LexAny`, i.e. by
`HoleLeaf`.

`exists_mixed_cellAt` is the mixed-view step of `isRupert_of_closedCell_q4` (copied; dedup candidate: that proof
could call this lemma).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality.H21

variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

/-- **A strict cell view with a robustly unimodal rim is a lex cell** (`d1 = d2 = 0`). -/
theorem lexAny_of_cellAt_robUni {k : ℕ} [NeZero k] (hk : 4 ≤ k) (F : S0xFac m S x)
    {c : ZMod k → Fin n} (hc : Function.Injective c) {U Dn : Finset (Fin m)}
    (hcyc : S0xCycUD S c U Dn) {u : ℝ³} (hu : CellAt F U Dn u)
    (hR : RobUni (fun i => ⟪x (c i), u⟫)) : Gen.LexAny F := by
  refine ⟨k, inferInstance, c, U, Dn, u, 0, 0, hk, hc, hcyc, fun t ht => Or.inl (hu.1 t ht),
    fun t ht => Or.inl (neg_pos.2 (hu.2 t ht)), ?_⟩
  simp only [inner_zero_right]
  intro B b c' d hb hbc hcd hd
  have := hR B b c' d hb hbc hcd hd
  simp only [LexCell.LexLt3, LexCell.LexPos3, sub_pos]
  by_contra hn
  simp only [not_or] at hn
  exact this ⟨not_lt.mp hn.1.1, not_lt.mp hn.2.1.1, not_lt.mp hn.2.2.1.1, not_lt.mp hn.2.2.2.1⟩

open Minimality.RimCell in
/-- **Lemma Q4 on a closed cell, lex form**: the hypotheses of `isRupert_of_closedCell_q4` give `Gen.LexAny F`. -/
theorem lexAny_of_closedCell_q4 (F : S0xFac m S x) (hx : Function.Injective x)
    {c : ZMod 4 → Fin n} (hc : Function.Injective c) {U Dn : Finset (Fin m)}
    (hcyc : S0xCycUD S c U Dn) {a g g' : ℝ³} (ha : CellAt F U Dn a)
    (hg : CellLe F U Dn g) (hg' : CellLe F U Dn g')
    (hn : ∃ p ∈ diagPairs, ⟪x (c p.1) - x (c p.2), g⟫ < 0)
    (hp : ∃ p ∈ diagPairs, 0 < ⟪x (c p.1) - x (c p.2), g'⟫) : Gen.LexAny F := by
  obtain ⟨u, hu, ⟨pn, hpn, hpnv⟩, ⟨pp, hpp, hppv⟩⟩ := exists_mixed_cellAt F hx hc hcyc ha hg hg' hn hp
  refine lexAny_of_cellAt_robUni le_rfl F hc hcyc hu (robUni_four_of_mixed ?_ ?_)
  · exact ⟨pn, hpn, by rw [← inner_sub_left]; exact hpnv⟩
  · exact ⟨pp, hpp, by rw [← inner_sub_left]; exact hppv⟩

end Minimality.H21
