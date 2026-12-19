module

public import Minimality.Type29EdgeTies
public import Minimality.Type29SlabH2

/-!
# The Stage G open statement with the edge-view cells, exact ties included

`EdgeTieResid N` collects what `Type29EdgeTies.lean` leaves of the K1a edge-view cells: a shape with the facings of such a
cell is on one explicit metric stratum, most pairs of cells exclude each other, and the slab `1 < h0` and the cell `W` are closed.  `StageGOpen29T` is the open statement with these facts as hypotheses.
-/

@[expose] public section

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
open Minimality.H21 Minimality.EdgeTie Minimality.H29.StageG

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- What the edge-view cells leave open. -/
structure EdgeTieResid (N : NF29 x) : Prop where
  e01 : LiveE01 N → Stratum x 0 1 2 5 3
  e24 : LiveE24 N → Stratum x 2 4 1 3 0
  e02a : LiveE02a N → Stratum x 0 2 1 3 4
  e24a2 : LiveE24a2 N → Stratum x 2 4 1 3 5
  e15a2 : LiveE15a2 N → Stratum x 1 5 0 6 3
  e15a : LiveE15a N → Stratum x 5 1 0 4 2
  /-- The slab `1 < h0` (exactly the facings of `E03a`) is closed. -/
  h0 : N.h0 ≤ 1
  /-- The slab `h2 ≤ h0`: only `1 ≤ s` with `0 < g5` is left (for `1 < s` this is the cell E15a2), or `h0 = h2 = 1`. -/
  h20 : N.h2 ≤ N.h0 → (0 < g5 N ∧ 1 ≤ N.s) ∨ (N.h0 = 1 ∧ N.h2 = 1)
  /-- Cell W. -/
  cellW : ¬ (0 < g5 N ∧ N.a2 + N.h2 < 1 ∧ N.s < 1)
  /-- Cell E15a3. -/
  e15a3 : ¬ (0 < ⟪(s0x_fac29 N.facets).N 2, x 1 - x 5⟫ ∧ 0 < ⟪(s0x_fac29 N.facets).N 6, x 1 - x 5⟫ ∧
    ⟪(s0x_fac29 N.facets).N 7, x 1 - x 5⟫ < 0)
  pairs : (LiveE01 N → ¬ LiveE24 N ∧ ¬ LiveE15a2 N ∧ ¬ LiveE02a N ∧ ¬ LiveE15a N ∧ ¬ LiveE24a2 N) ∧
    (LiveE24 N → ¬ LiveE15a2 N ∧ ¬ LiveE15a N) ∧
    (LiveE15a N → ¬ LiveE02a N ∧ ¬ LiveE24a2 N)

theorem edgeTieResid (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) : EdgeTieResid N := by
  have hn : ¬ LexAny29 (s0x_fac29 N.facets) := fun h => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj h)
  exact
    { e01 := fun h => e01_stratum N hn hD.ha2 h.1 h.2
      e24 := fun h => e24_stratum N hn hD.hb0 h.1 h.2
      e02a := fun h => e02a_stratum N hn hD.hb0 h.1 h.2
      e24a2 := fun h => e24a2_stratum N hn hD.ha2 h.1 h.2.1 h.2.2
      e15a2 := fun h => e15a2_stratum N hn hD.hb0 h.1 h.2
      e15a := fun h => e15a_stratum N hn hD.hV h.1 h.2.1 h.2.2.1 h.2.2.2
      h0 := Minimality.SlabH0.h0_le_one N hN hD
      h20 := Minimality.SlabH2.slab_h2 N hN hD
      cellW := fun h => cellW_closed N hD.hOB hn hD.hb0 h.1 h.2.1 h.2.2
      e15a3 := fun h => e15a3_closed N hD.hOB hn hD.hb0 h.1 h.2.1 h.2.2
      pairs := have h := live_pairs N hD.ha2 hD.hb0 hD.hV hn; ⟨h.1, h.2.2⟩ }

/-- **The root's open obligation** for type 29: the old residue minus the cells, with the edge-view facts. -/
def StageGOpen29T : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → False

theorem stageGOpen29R_of_ties (h : StageGOpen29T) : StageGOpen29R :=
  fun {_ N} hN hS hA hW hC => h hN hS hA hW hC (edgeTieResid N hN hS.1.1.stageGDomain)

theorem stageGOpen29T_of_clean (h : StageGClean29) : StageGOpen29T :=
  fun hN hS _ _ hC _ => h hN hS.1.1.stageGDomain hC

end Minimality.H29
