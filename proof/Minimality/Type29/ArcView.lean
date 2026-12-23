module

public import Minimality.Type29.Hole
public import Minimality.HeadAltitude
public import Minimality.RimCellClosed

/-!
# A view on an edge-on facet arc, from conditions at its two ends

`arc_lexAny`: facet `e` is edge-on at `p` and `q`, the other facing signs agree at both ends, and along the
5-rim `c` the depths satisfy `z0 ≤ z1 ≤ z3` at both ends.  If `z2` is not above `z3` at both ends and not below `z1`
at both ends, some view between `p` and `q` has `z0 < z1 < z2 < z3`, and `LexAny` holds there.  The hypotheses are
linear in the metric.  `arc015_lexAny` is the type-29 case: facet 015 edge-on, rim 4-1-5-3-2, vertex 5 sliding.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Filter Topology
open Minimality Minimality.H21 Minimality.LexCell Minimality.Gen Minimality.H29

namespace Minimality.ArcView

/-! ### Real-variable core -/

/-! ### Generic leaf -/

/-- A facet normal is nonzero when some vertex is on the facet and another off it. -/
theorem facetN_ne_zero_av {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x) (e : Fin m) (i j : Fin n) (hi : i ∈ S e) (hj : j ∉ S e) : F.N e ≠ 0 := by
  intro h
  have := F.inner_sub e i j
  rw [h, F.zero e i hi] at this
  have hn := F.neg e j hj
  simp at this
  linarith

/-! ### Type 29 instance: facet 015 edge-on -/

def c29 : ZMod 5 → Fin 7 := ![4, 1, 5, 3, 2]

theorem c29_inj : Function.Injective c29 := by decide

theorem c29_cyc : S0xCycUD s0x_S29 c29 ({1, 2, 3, 4} : Finset (Fin 9)) ({5, 6, 8} : Finset (Fin 9)) := by
  decide

end Minimality.ArcView
