module

public import Minimality.Type24ViewCell
public import Minimality.Type24OffOB1K0W

/-!
# Type24OffOB1K0Pencil

K0 corner-pencil letters (RISK-OFFOB1-1201 K0 G1 PENCIL FAMILY): k0g1_A16 (pencil A, u = eB/B + (mu/C) eC at the tie breakpoint z1 = z6, tails +eC, +eA) and k0g1_Cf7 (pencil C at the facet-7 breakpoint, tails +eB, +eC); both on the cell up {0,2,5,6,7} / down {1,3,4,8}, rim 0 1 6 3 5, via lexAny_of_cells with a free level-0 view; _gen forms drop unused hypotheses.  Helpers pl_expand, pl_cmp.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.ViewCell

namespace Minimality.T24.OSpec
open Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

theorem pl_expand (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (u : ℝ³) (k : Fin 9) :
    ⟪F.N k, u⟫ = (⟪u, x 0 - x 4⟫ / vmA x) * (F.f k (x 0) - F.f k (x 4)) +
      (⟪u, x 3 - x 4⟫ / vmB x) * (F.f k (x 3) - F.f k (x 4)) +
      (⟪u, x 6 - x 4⟫ / vmC x) * (F.f k (x 6) - F.f k (x 4)) := by
  have e := congrArg (fun w => ⟪F.N k, w⟫) (vm_span F hc hRA hdec u)
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [F.inner_sub, F.inner_sub, F.inner_sub] at e
  exact e

theorem pl_cmp (a b : Fin 7) (u : ℝ³) (h : ⟪u, x a - x b⟫ < 0) : ⟪x a, u⟫ < ⟪x b, u⟫ := by
  rw [inner_sub_right, real_inner_comm (x a) u, real_inner_comm (x b) u] at h; linarith

theorem pl_cmp' (a b : Fin 7) (u : ℝ³) (h : ⟪u, x a - x b⟫ = 0) : ⟪x a, u⟫ = ⟪x b, u⟫ := by
  rw [inner_sub_right, real_inner_comm (x a) u, real_inner_comm (x b) u] at h; linarith

section A16
variable (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (u : ℝ³)
include hc hRA hdec

end A16

section Cf7
variable (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (u : ℝ³)
include hc hRA hdec

end Cf7

end Minimality.T24.OSpec
