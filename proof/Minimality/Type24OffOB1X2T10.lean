module

public import MathlibSubset
public import Minimality.Type24OffOB1DW9

/-!
# Type24OffOB1X2T10

B1T X2 tie closer X10: x2_t10 (view 5:023:+++; nopert229 notes/RISK-OFFOB1-1201.md X2 TIES SPEC). Case split on a5 = 1 (facet 5 zero, lemma x10_n5z) versus a5 > 1 (facet 5 positive, x10_n5), with the same view 5:023:+++ (cycle 0,2,6,4) and lexAny_of_view. Facets 7 and 8 come from b1tx2_f50 and x10_f8 (N8 applied to hd). Rim facts: x10_rim1/2 from sp4_c_pos and the tie; x10_rim3 from the tie; x10_rim4 is the tie-specific kappa < 0 (x10_kappa), via (b5+c5) kappa = -c5 n from inner_rep at level 5, using hT and e5 = 0, and a1t_pos for b5, c5 > 0. (workflow x2-ties-v3: haiku:PROVED).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

open Minimality.T24.ViewGen

/-- Facet 5 at the apex level: `f5 x5 = a5 f5 x0` (facet 5 vanishes on x1, x2, x6). -/
theorem x10_f5 (F : S0xFac 9 s0x_S24 x) : F.f 5 (x 5) = oblX0 x 5 * F.f 5 (x 0) := by
  have c : ∀ a b : Fin 7, ⟪x a - x b, F.N 5⟫ = F.f 5 (x a) - F.f 5 (x b) := by
    intro a b
    rw [real_inner_comm, F.inner_sub]
  have r := M4.inner_rep F 5 (F.N 5)
  rw [c 5 1, c 0 1, c 2 1, c 6 1] at r
  have z1 := F.zero 5 1 (by decide)
  have z2 := F.zero 5 2 (by decide)
  have z6 := F.zero 5 6 (by decide)
  linear_combination r + (1 - oblX0 x 5 - oblX2 x 5 - oblX6 x 5) * z1 + oblX2 x 5 * z2 + oblX6 x 5 * z6

theorem x10_n5 (F : S0xFac 9 s0x_S24 x) (ha : 1 < oblX0 x 5) : 0 < ⟪F.N 5, x 0 - x 5⟫ := by
  rw [F.inner_sub, x10_f5 F]
  have a0 := F.neg 5 0 (by decide)
  nlinarith [mul_pos (sub_pos.2 ha) (neg_pos.2 a0)]

end Minimality.T24.OSpec
