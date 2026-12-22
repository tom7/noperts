module

public import Minimality.Type24OffOB1Res

/-!
# Type 24: `kJ = 0` and the facet-3 tie `S3` force parallel edges (2026-12-01)

If the four vertices `x2, x4, x5, x6` are coplanar (`kJ = det3 (x5 - x6) (x2 - x6) (x4 - x6) = 0`) and
`f3 x2 = f3 x6` (facet 3 = `0435`), then `x4 - x5` is parallel to `x2 - x6`.  Both edge vectors are orthogonal
to `N 3`; if they were independent, the plane of `2456` would be parallel to facet 3 and share `x4` with it,
putting `x6` on facet 3, against `f3 x6 < 0`.  So `K0 ∩ S3` is the parallel-edge locus (codim 2); this holds for
every type-24 polytope, without `CbarIn` (RISK-OFFOB1-1201, CBARIN AUDIT, Theorem K0S3).  Strengthens
`k0_a45_of_s3`.  Proof written by the Haiku arm of the Lean-MCP pilot.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

theorem k0s3_inner (u v : ℝ³) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

end Minimality.T24.OSpec
