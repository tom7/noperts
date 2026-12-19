module

public import Minimality.Type29StageGOneLeafB
public import Minimality.Type29SlabT1
public import Minimality.Type29TurnBridge

/-!
# The Stage G open statement for type 29

`StageGCells N` collects the closed cells.  `StageGOpen29R` is the root's open obligation: the old residue minus
all cells.  `StageGClean29` is the target: the same conclusion on the simple domain (normal form, class K1a, `OB6`
off `Z`), without any of the upstream residual hypotheses.  It is stronger, and implies the root version.
-/

@[expose] public section

set_option autoImplicit false
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

open StageG in
/-- **Cell V**: the domain of `W2.l1_cell'` (leaves seg15 and seg13). -/
def CellV (N : NF29 x) : Prop :=
  N.s < 1 ∧ N.t < 1 ∧ 0 < g5 N ∧ N.a2 + N.h2 < 1

/-- The union of the closed Stage G cells. -/
def StageGCells (N : NF29 x) : Prop :=
  CellI N ∨ CellII N ∨ CellIII N ∨ CellIV N ∨ CellV N ∨ CellT0 N ∨ CellT1 N ∨ CellT2 N ∨ CellT3 N ∨
    (CellT1Slab N ∧ ¬ ResidueT1 N)

/-- The domain of Stage G: class K1a, obtuse corner `OB6`, off the stratum `Z`. -/
structure StageGDomain (N : NF29 x) : Prop where
  ha2 : N.a2 < 0
  hb0 : 0 < N.b0
  hV : N.V < 0
  hOB : OB6 x
  hZ : ¬ Z29 x

theorem not_cellV_of_genResid (N : NF29 x) (hD : StageGDomain N) (hres : H29GenResid N.facets) :
    ¬ CellV N := fun hC =>
  hD.hZ (W2.l1_cell' N ((W2.v29_eq N).trans_le hD.hV.le)
    ⟨sub_pos.mpr N.hst, hC.1, hC.2.1, hD.hb0, hC.2.2.1, hC.2.2.2⟩ hres hD.hOB)

/-- On the domain, no Nopert with the generic residual lies in a closed cell. -/
theorem not_stageGCells_of_genResid (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (hres : H29GenResid N.facets) : ¬ StageGCells N := by
  obtain ⟨h1, h2⟩ := not_cells_of_genResid N hD.ha2 hD.hb0 hD.hOB hres
  rintro (h | h | h | h | h | h | h | h | h | h)
  exacts [h1 h, h2 h, not_cellIII_of_genResid N hD.hOB hres h, not_cellIV_of_genResid N hD.hOB hres h,
    not_cellV_of_genResid N hD hres h, not_cellT0_of_genResid N hD.hOB hres h,
    not_cellT1_of_genResid N hD.hb0 hD.hOB hres h, not_cellT2_of_genResid N hD.hOB hres h,
    not_cellT3_of_genResid N hD.hb0 hD.hOB hres h,
    h.2 (residueT1_of_cellT1Slab N hN hD.hb0 hD.hOB h.1)]

theorem Chamber29Remaining.stageGDomain {N : NF29 x} (h : Chamber29Remaining N) : StageGDomain N where
  ha2 := h.1.1
  hb0 := h.1.2.1
  hV := h.1.2.2
  hOB := h.ob6
  hZ := by
    have h23 : Hole29R23 x N := h.2.1.1.1.1.1.1
    exact (hole29_of_hole29R7 h23.1.1.1.1.1.1.1.1.1.1.1.1.1).2.1

/-- **The target**: no Nopert on the simple domain outside the cells.  The stronger form "some generic leaf
applies" (`¬ H29GenResid`) is false: on a small open set of shapes there are metrics for which every generic
leaf fails although interior views are Rupert (nopert229 t29R2, 12-19, exact C++ leaf screen, not in Lean). -/
def StageGClean29 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → StageGDomain N → ¬ StageGCells N → False

/-- **The root's open obligation** for type 29: the old residue minus the cells. -/
def StageGOpen29R : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → False

theorem stageGOpen29R_of_clean (h : StageGClean29) : StageGOpen29R :=
  fun hN hS _ _ hC => h hN hS.1.1.stageGDomain hC

/-- The root's `type29_remaining_false` from `StageGOpen29R`. -/
theorem type29_remaining_false_of_stageGR (hG : StageGOpen29R) {N : NF29 x}
    (hN : IsNopert (univ.image x)) (h : CapSandwichHole29 N) (hArc : ForwardArcResidual29 N)
    (hWall : WallAdjacentResidual29 N) : False :=
  hG hN h hArc hWall (not_stageGCells_of_genResid N hN h.1.1.stageGDomain h.1.1.genResid)

end Minimality.H29
