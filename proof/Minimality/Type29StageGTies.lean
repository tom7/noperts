module

public import Minimality.Type29EdgeTies
public import Minimality.Type29SlabH2
public import Minimality.Type29EdgeStrata
public import Minimality.Type29SlabAH

/-!
# The Stage G open statement without the edge-view cells

`EdgeTieResid N` collects what the K1a edge-view cells prove, exact ties included: no such cell is live (its facings
fail), cell W and the slab `1 < h0` are closed, and the slabs `h2 ≤ h0` and `1 ≤ a2 + h2` are reduced to boundaries.  `StageGOpen29T` is the
open statement with these facts as hypotheses.
-/

@[expose] public section

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
open Minimality.H21 Minimality.EdgeTie Minimality.H29.StageG

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- What the edge-view cells prove for a Nopert on the Stage G domain. -/
structure EdgeTieResid (N : NF29 x) : Prop where
  /-- No edge-view cell is live: at each of these edges one of the facings fails. -/
  live : ¬ LiveE01 N ∧ ¬ LiveE03a N ∧ ¬ LiveE24 N ∧ ¬ LiveE15a2 N ∧ ¬ LiveE02a N ∧ ¬ LiveE24a2 N ∧ ¬ LiveE15a N
  /-- The slab `1 < h0` (exactly the facings of `E03a`) is closed. -/
  h0 : N.h0 ≤ 1
  /-- The cells W and E15a2 together. -/
  g5s : 0 < g5 N → N.a2 + N.h2 < 1 → N.s = 1
  /-- Cell E15a2. -/
  g5s' : 0 < g5 N → N.s ≤ 1
  /-- The slab `h2 ≤ h0`: only the boundary `s = 1` with `0 < g5`, or `h0 = h2 = 1`, is left. -/
  h20 : N.h2 ≤ N.h0 → (0 < g5 N ∧ N.s = 1) ∨ (N.h0 = 1 ∧ N.h2 = 1)
  /-- The slab `1 < a2 + h2` is closed for `t < 1`. -/
  ah : N.t < 1 → N.a2 + N.h2 ≤ 1
  /-- The boundary `a2 + h2 = 1`: `a ≤ h`, or `0, 2, 4` are equally deep along `x 5 - x 1`. -/
  ah1 : N.a2 + N.h2 = 1 → -N.a0 ≤ N.h0 ∨
    (⟪x 0, x 5 - x 1⟫ = ⟪x 4, x 5 - x 1⟫ ∧ ⟪x 2, x 5 - x 1⟫ = ⟪x 4, x 5 - x 1⟫)
  /-- Cell E15a3. -/
  e15a3 : ¬ (0 < ⟪(s0x_fac29 N.facets).N 2, x 1 - x 5⟫ ∧ 0 < ⟪(s0x_fac29 N.facets).N 6, x 1 - x 5⟫ ∧
    ⟪(s0x_fac29 N.facets).N 7, x 1 - x 5⟫ < 0)

theorem edgeTieResid (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) : EdgeTieResid N := by
  have hn : ¬ LexAny29 (s0x_fac29 N.facets) := fun h => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj h)
  have hs : 0 < g5 N → N.s ≤ 1 := fun hg => not_lt.1 fun h =>
    Minimality.EdgeStrata.not_liveE15a2 N hD.ha2 hD.hb0 hD.hV hn ((liveE15a2_iff N).2 ⟨hg, h⟩)
  exact
    { live := ⟨Minimality.EdgeStrata.not_liveE01 N hD.ha2 hn, Minimality.EdgeStrata.not_liveE03a N hD.ha2 hn,
        Minimality.EdgeStrata.not_liveE24 N hD.hb0 hn, Minimality.EdgeStrata.not_liveE15a2 N hD.ha2 hD.hb0 hD.hV hn,
        Minimality.EdgeStrata.not_liveE02a N hD.hb0 hn, Minimality.EdgeStrata.not_liveE24a2 N hD.ha2 hD.hV hn,
        Minimality.EdgeStrata.not_liveE15a N hD.hV hn⟩
      h0 := Minimality.SlabH0.h0_le_one N hN hD
      g5s := fun hg hH => le_antisymm (hs hg) (not_lt.1 fun h => cellW_closed N hD.hOB hn hD.hb0 hg hH h)
      g5s' := hs
      h20 := fun h => (Minimality.SlabH2.slab_h2 N hN hD h).imp_left fun h' => ⟨h'.1, le_antisymm (hs h'.1) h'.2⟩
      ah := Minimality.SlabAH.a2_add_h2_le_one N hN hD
      ah1 := Minimality.SlabAH.slab_ah_boundary N hD hn
      e15a3 := fun h => e15a3_closed N hD.hOB hn hD.hb0 h.1 h.2.1 h.2.2 }

/-- **The root's open obligation** for type 29: the old residue minus the cells, with the edge-view facts. -/
def StageGOpen29T : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → False

theorem stageGOpen29R_of_ties (h : StageGOpen29T) : StageGOpen29R :=
  fun {_ N} hN hS hA hW hC => h hN hS hA hW hC (edgeTieResid N hN hS.1.1.stageGDomain)

theorem stageGOpen29T_of_clean (h : StageGClean29) : StageGOpen29T :=
  fun hN hS _ _ hC _ => h hN hS.1.1.stageGDomain hC

end Minimality.H29
