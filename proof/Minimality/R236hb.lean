module

public import Minimality.A46b
public import Minimality.K3Common

@[expose] public section

set_option autoImplicit false

/-!
# R236hb: pieces of the two open inputs `hB`, `hK3` of `A46b.res236W_of`
* `hB`: `N7.(x_v - x0) = kappa * (b + c + w (1 - a))` exactly; the convex-combination identity
  `s N7.(x4-x0) + t N7.(x5-x0) = N7.(x3-x0) > 0` (so at least one of the two is positive);
  the exact residual gap is stated in the report, not proved here.
* `hK3`: the K3-holds branch composed from `K3Common.k3_cell1` with the residual sign guards named.
-/

namespace Minimality.R236hb

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym

variable {x : Fin 7 → ℝ³}

/-- `N7 . (x_v - x0) = kappa (b + c + w (1 - a))` in the cap coordinates `(a,b,c) = (X0,X2,X6)` of `x_v`. -/
theorem n7_sub_x0 (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    ⟪F.N 7, x v - x 0⟫ = (-F.f 7 (x 1)) *
      (omega3 x * (1 - oblX0 x v) + oblX2 x v + oblX6 x v) := by
  have hcm : x v - x 0 = capView x (oblX0 x v - 1) (oblX2 x v) (oblX6 x v) := by
    have h := Res236K.hrep' F v
    simp only [capView] at h ⊢
    linear_combination (norm := module) h
  rw [hcm, Res236K.inner_cap7]; ring

/-- Convex combination: `s N7.(x4-x0) + t N7.(x5-x0) = N7.(x3-x0) = -f7(x0) > 0`. -/
theorem n7_comb (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    s * ⟪F.N 7, x 4 - x 0⟫ + t * ⟪F.N 7, x 5 - x 0⟫ = -F.f 7 (x 0) := by
  have h := congrArg (fun v : ℝ³ => ⟪F.N 7, v⟫) hx3
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [← h, F.inner_sub, F.zero 7 3 (by decide)]; ring

/-- At least one of the two `hB` conclusions holds (`s, t > 0`). -/
theorem hB_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < ⟪F.N 7, x 4 - x 0⟫ ∨ 0 < ⟪F.N 7, x 5 - x 0⟫ := by
  have h := n7_comb F hx3
  have h0 : 0 < -F.f 7 (x 0) := by linarith [F.neg 7 0 (by decide)]
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hs.le (neg_nonneg.2 hc.1), mul_nonneg ht.le (neg_nonneg.2 hc.2)]

/-- `hB` for one vertex is equivalent to the coordinate inequality `b + c + w (1 - a) > 0`. -/
theorem hB_iff (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    0 < ⟪F.N 7, x v - x 0⟫ ↔ 0 < omega3 x * (1 - oblX0 x v) + oblX2 x v + oblX6 x v := by
  have hκ : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
  rw [n7_sub_x0]; exact mul_pos_iff_of_pos_left hκ

/-- **The K3-holds branch, composed.**  On the Cell-1 residue (`Alt236`) the existing `K3Common.k3_cell1`
closes `N5.Z < 0` once the sign guards at `Z` are known: `N6.Z > 0`, `N2.Z < 0` or (`N2.Z > 0 , N3.Z > 0`),
and `N3.Z, N4.Z, N8.Z != 0`.  These guards are the residual links (see the report). -/
theorem hK3_of_signs (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : U36g.Residue236 F) (Z : ℝ³)
    (hZ0 : ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5) (hZ2 : ⟪x 2 - x 1, Z⟫ = 1)
    (hZ6 : ⟪x 6 - x 1, Z⟫ = 1) (n5 : ⟪F.N 5, Z⟫ < 0) (n6 : 0 < ⟪F.N 6, Z⟫)
    (n2 : ⟪F.N 2, Z⟫ < 0 ∨ (0 < ⟪F.N 2, Z⟫ ∧ 0 < ⟪F.N 3, Z⟫))
    (n3 : ⟪F.N 3, Z⟫ ≠ 0) (n4 : ⟪F.N 4, Z⟫ ≠ 0) (n8 : ⟪F.N 8, Z⟫ ≠ 0) : False :=
  hCR.2.1.1.2.2.2.1 (K3Common.k3_cell1 F hCR.1 (ChainTails3.cbarIn_of_coreRestDomain hCR)
    hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 hR.2.2 Z hZ0 hZ2 hZ6 n5 n6 n2 n3 n4 n8)

end Minimality.R236hb
