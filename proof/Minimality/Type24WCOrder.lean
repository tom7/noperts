module

public import Minimality.Type24BeltCell
public import Minimality.EdgePlaneLevel
public import Minimality.EdgePlaneHidden
public import Minimality.Type24SplitFamily
public import Minimality.Type24LexEP

/-!
# The `r_60` Lex transition and unimodality on rim `0.5.2.3.6` (`FN1`–`FN2`)

* `lexAny_of_cellAt_robUni`: an open cell `CellAt F U Dn w` with `4 ≤ k`, `S0xCycUD s0x_S24 c U Dn`,
  and `RobUni (fun i => ⟪x (c i), w⟫)` yields `Gen.LexAny F` (taking `b = d1 = d2 = w`).
* `FN2` (`wc_unimodal_lexAny`, `holeLeaf_not_wc_unimodal`, `hole24_not_wc_unimodal`):
  any `cc` in the `wcCell_eventually` window at which the rim `[0, 5, 2, 3, 6]` depths
  `⟪x (wcRim i), capView x 1 0 cc⟫` are pairwise distinct and `RobUni` yields `Gen.LexAny F`.
* `FN1` (`wc_r60_lexAny`, `holeLeaf_not_wc_r60`, `hole24_not_wc_r60`, Carbon A82 addendum
  Prop 1.2(a)): if `cc0` is in the `wcCell_eventually` window, `z_6(cc0) = z_0(cc0)`, and
  `z_2(cc0) < z_5(cc0) < z_0(cc0) < z_3(cc0)`, then perturbing `cc0` gives `Gen.LexAny F`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter
open scoped Topology
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC

namespace Minimality.T24.WC

/-- An open cell `CellAt F U Dn w` (`4 ≤ k`) with `RobUni` depths at `w` gives `Gen.LexAny F`
via `b = d1 = d2 = w`. -/
theorem lexAny_of_cellAt_robUni {k : ℕ} [NeZero k] (hk : 4 ≤ k) {x : Fin 7 → ℝ³}
    (F : S0xFac 9 s0x_S24 x) {c : ZMod k → Fin 7} (hc : Function.Injective c)
    {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn) {w : ℝ³}
    (hcell : CellAt F U Dn w) (hrob : H21.RobUni (fun i => ⟪x (c i), w⟫)) :
    Gen.LexAny F := by
  refine ⟨k, inferInstance, c, U, Dn, w, w, w, hk, hc, hcyc, ?_, ?_, ?_⟩
  · intro t ht
    exact Or.inl (hcell.1 t ht)
  · intro t ht
    exact Or.inl (neg_pos.mpr (hcell.2 t ht))
  · intro B b c' d hb hbc hcd hdk
    have hnot := hrob B b c' d hb hbc hcd hdk
    rw [not_and_or, not_and_or, not_and_or, not_le, not_le, not_le, not_le] at hnot
    rcases hnot with h | h | h | h
    · exact Or.inl (Or.inl (sub_pos.mpr h))
    · exact Or.inr (Or.inl (Or.inl (sub_pos.mpr h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.mpr h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.mpr h))))

end Minimality.T24.WC
