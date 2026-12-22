module

public import Minimality.Type24EPQuad

/-!
# A strict 4-rim with a level edge is an Edge-Plane view (up to perturbation)

Job L4LEV (Carbon A76 Theorem 1.1, level-edge case of the `k = 4` Empty-Arc Theorem).  A strict quadrilateral rim
`lab : ZMod 4 → Fin n` of a view `w₀` with `⟪E_a, w₀⟫ = 0` (rim edge `a` level) gives `Gen.EdgePlaneAny x`.

Proof.  Write `E_a`, `E_{a+1}` for consecutive edges; they span `w₀^⊥`.  Choose `v` with `ε⟪E_a, v⟫ > 0`,
`ε⟪E_{a+1}, v⟫ > 0`, `ε = ±1` the sign of `⟪E_{a+1}, w₀⟫` (`ε = 1` if it is `≥ 0`), generic with respect to finitely
many planes (`exists_avoid_kernels`).  For `w = w₀ + s v`, small `s > 0`, the consecutive depth steps
`⟪E_a, w⟫ = s⟪E_a, v⟫` and `⟪E_{a+1}, w⟫` have the same sign, so the 4-cycle of depths is not alternating
(`pat_exists`), and `sr4_exists` gives `SplitRows`; the generic planes make all depths distinct, the determinants
`T_r` nonzero, `hnd` true, and (hypothesis `hdiag`) every non-rim point lies strictly inside one of the four
triangles of rim vertices.  Then `Split.EV.epRows_of_splitRows`.

Extra hypotheses (both unavoidable): `hnp` (no two opposite rim edges parallel; with parallel opposite edges the
heights over the edge tie and `SplitRows` of this shape does not exist) and `hdiag` (no non-rim point lies on both
diagonal lines of the rim; otherwise the statement is false, see `edgePlaneAny_of_strictRim4_level`).
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality.Split.Rim4

variable {n : ℕ}

/-- The rim edge `a → a+1`. -/
noncomputable def ev (x : Fin n → ℝ³) (lab : ZMod 4 → Fin n) (a : ZMod 4) : ℝ³ :=
  x (lab (a + 1)) - x (lab a)

/-- The component of `x (lab c) - x (lab a)` orthogonal to the edge `ev a`. -/
noncomputable def rv (x : Fin n → ℝ³) (lab : ZMod 4 → Fin n) (a c : ZMod 4) : ℝ³ :=
  (x (lab c) - x (lab a)) -
    (⟪x (lab c) - x (lab a), ev x lab a⟫ / ⟪ev x lab a, ev x lab a⟫) • ev x lab a

end Minimality.Split.Rim4
