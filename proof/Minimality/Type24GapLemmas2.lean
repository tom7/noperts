module

public import Minimality.Type24RayCT

/-!
# GAPT2OC: the `236` face of the `T_2` cell `A2` and a closed-face `B2` leaf on the `012` edge

The type-24 lemma-gap point `w6_15_0` (nopert229 `data/hard/holekit/lemmagap_new.lines`, found by the LRADV3
adversary; no earlier Lean region lemma holds on either side) carries strict apex certificates only on two
walls of the `T_2` cone (nopert229 FACENORM24.md "== GAPT2OC =="):

* side `x`: the face of cell `A2` (rim `cA2 = 0.5.3.6.1`) where facet `236` is edge-on, the views
  `t2e236 x s = x₃ - x₂ + s (x₆ - x₂)`, `s > 0` (base `5-3` apex `6`, order `1 < 5 < 0 < 6 < 3`, between the
  ties `z₀ = z₆` and `z₃ = z₆`; or base `6-1` apex `3`).  This is the face family `T2Edge236` that the WALLGEN
  design review (nopert229 notes/WALL-GENERALIZATION.md, item 1) proposed and predicted for this point.
* twin side: the `012` edge of `B2` (`t2e012`, as `T2Edge012B2`) with an apex certificate (base `0-5` apex `4`)
  instead of three monotone corners: `T2Edge012B2C` (RobUni or ApexCert; contains `T2Edge012B2`).

Generic step added here: `lexAny_of_wall_robUni` (any cell, any closed-face view carrying `RobUni`), the Lex twin of
`splitAny_of_wall_apexCert`; `robUni_eventually_add` is the persistence of `RobUni` under a small view change.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt
  Minimality.T24.M4

namespace Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-! ## Generic: `RobUni` at a closed-face view -/

/-! ## `T2Edge236`: the `236` face of `A2` -/

/-! ## `T2Edge012B2C`: any certificate on the `012` edge of `B2` -/

/-! ## Four cells outside `cells24` (the GAPT2OC pocket residue)

At `t1_1e-2_nb548_k0_e1e-02` (nopert229 `data/hard/holekit/gapt2oc_resid.lines`, a crit=0 neighbour of `w6_15_0`
at scale `1e-2`) no cell of `cells24` (nor a `π_24` twin or an antipode) carries a strict `RobUni` or `ApexCert`
view, and no Lean region lemma holds; genleaves finds Lex and Split views only in the four cells below (side `x`),
on their walls (nopert229 FACENORM24.md "== GAPT2OC ==").  The leaves are the generic `lexAny_of_cellRob` /
`splitAny_of_cellApex` (or `leaf_of_wall_cert` at a wall view). -/

/-- Rim of `cell0164`. -/
def r0164 : ZMod 4 → Fin 7 := ![0, 1, 6, 4]

/-- Cell `0.1.6.4` (up facets `016, 046`; vertices `2, 3, 5` hidden). -/
def cell0164 : Cell24 where
  k := 4
  hk := le_rfl
  r := r0164
  U := {1, 4}
  inj := by cell24_rim_inj
  cyc := by decide

/-- Rim of `cell01634`. -/
def r01634 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 4]

/-- Cell `0.1.6.3.4` (up facets `016, 046, 346`; vertices `2, 5` hidden). -/
def cell01634 : Cell24 where
  k := 5
  hk := by norm_num
  r := r01634
  U := {1, 4, 8}
  inj := by cell24_rim_inj
  cyc := by decide

/-- Rim of `cell05326`. -/
def r05326 : ZMod 5 → Fin 7 := ![0, 5, 3, 2, 6]

/-- Cell `0.5.3.2.6` (up facets `0345, 046, 236, 346`; vertices `1, 4` hidden). -/
def cell05326 : Cell24 where
  k := 5
  hk := by norm_num
  r := r05326
  U := {3, 4, 7, 8}
  inj := by cell24_rim_inj
  cyc := by decide

/-- Rim of `cell046125`. -/
def r046125 : ZMod 6 → Fin 7 := ![0, 4, 6, 1, 2, 5]

/-- Cell `0.4.6.1.2.5` (up facets `0345, 126, 235, 236, 346`; vertex `3` hidden). -/
def cell046125 : Cell24 where
  k := 6
  hk := by norm_num
  r := r046125
  U := {3, 5, 6, 7, 8}
  inj := by cell24_rim_inj
  cyc := by decide

end Minimality.T24.Cell
