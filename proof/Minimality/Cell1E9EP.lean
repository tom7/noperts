import Minimality.Cell1Wire
import Minimality.Cell1E5T

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T

namespace Minimality.Cell1E9EP

variable {x : Fin 7 → ℝ³}

/-- coordinate determinant `det [u; v; w]`. -/
def cd3 (u0 u1 u2 v0 v1 v2 w0 w1 w2 : ℝ) : ℝ :=
  (u1 * v2 - u2 * v1) * w0 + (u2 * v0 - u0 * v2) * w1 + (u0 * v1 - u1 * v0) * w2

/-- frame coordinates of the seven vertices (rel. `x1`): x0,x1,x2,x3,x4,x5,x6 -/
def xi0 (p a d : ℝ) : Fin 7 → ℝ := ![1, 0, 0, p, a, d, 0]
def xi1 (q b e : ℝ) : Fin 7 → ℝ := ![0, 0, 1, q, b, e, 0]
def xi2 (r c f : ℝ) : Fin 7 → ℝ := ![0, 0, 0, r, c, f, 1]

def crimF (X0 X1 X2 : Fin 7 → ℝ) (w0 w1 w2 : ℝ) (A B m : Fin 7) : ℝ :=
  cd3 (X0 B - X0 A) (X1 B - X1 A) (X2 B - X2 A) (X0 m - X0 A) (X1 m - X1 A) (X2 m - X2 A) w0 w1 w2

/-- the view `(1, o3 - Z, Z)`; crim at the standard vertices. -/
def cr (p q r a b c d e f w0 w1 w2 : ℝ) (A B m : Fin 7) : ℝ :=
  crimF (xi0 p a d) (xi1 q b e) (xi2 r c f) w0 w1 w2 A B m

-- explicit values at w = (1, o3 - Z, Z)
section vals
variable (p q r a b c d e f o3 Z : ℝ)

end vals

theorem cr_Z (p q r a b c d e f o3 Z : ℝ) (A B m : Fin 7) :
    cr p q r a b c d e f 1 (o3 - Z) Z A B m =
      cr p q r a b c d e f 1 o3 0 A B m + Z * cr p q r a b c d e f 0 (-1) 1 A B m := by
  simp only [cr, crimF, cd3]; ring

theorem det3_frame (e0 e1 e2 : ℝ³) (u0 u1 u2 v0 v1 v2 w0 w1 w2 : ℝ) :
    Split.det3 (u0 • e0 + u1 • e1 + u2 • e2) (v0 • e0 + v1 • e1 + v2 • e2)
        (w0 • e0 + w1 • e1 + w2 • e2) =
      Split.det3 e0 e1 e2 * cd3 u0 u1 u2 v0 v1 v2 w0 w1 w2 := by
  simp only [Split.det3, cd3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem det24_eq (x : Fin 7 → ℝ³) : Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := by
  simp only [Split.det3, det24, vol3]; ring

theorem det_edge (F : S0xFac 9 s0x_S24 x) (A B m : Fin 7) (w0 w1 w2 : ℝ) :
    Split.det3 (x B - x A) (x m - x A) (capView x w0 w1 w2) =
      det24 x * crimF (oblX0 x) (oblX2 x) (oblX6 x) w0 w1 w2 A B m := by
  have T := T24.M4.type24OfFac F
  have e1 : x B - x A = (oblX0 x B - oblX0 x A) • (x 0 - x 1) +
      (oblX2 x B - oblX2 x A) • (x 2 - x 1) + (oblX6 x B - oblX6 x A) • (x 6 - x 1) := by
    rw [T.rep B, T.rep A]; module
  have e2 : x m - x A = (oblX0 x m - oblX0 x A) • (x 0 - x 1) +
      (oblX2 x m - oblX2 x A) • (x 2 - x 1) + (oblX6 x m - oblX6 x A) • (x 6 - x 1) := by
    rw [T.rep m, T.rep A]; module
  rw [e1, e2, capView, det3_frame, det24_eq]
  rfl

/-- F1a, the denominator, and the six candidate failure rows -/
noncomputable def F1a (x : Fin 7 → ℝ³) : ℝ := -G00 x + omega3 x * G11 x + (omega3 x - 1) * h01 x
noncomputable def Dd (x : Fin 7 → ℝ³) : ℝ := G11 x + h01 x - h02 x + h12 x

/-- row of the rim test `(A→B, m)` at `Z = F1a / Dd`, cleared of the denominator -/
noncomputable def crow (x : Fin 7 → ℝ³) (A B m : Fin 7) : ℝ :=
  cr (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
    (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) 1 (omega3 x) 0 A B m * Dd x +
  cr (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
    (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) 0 (-1) 1 A B m * F1a x

theorem row_pos {x : Fin 7 → ℝ³} (hD : 0 < Dd x) (A B m : Fin 7) (hr : 0 < crow x A B m) :
    0 < cr (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
      (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) 1 (omega3 x - F1a x / Dd x) (F1a x / Dd x) A B m := by
  rw [cr_Z]
  have : crow x A B m = (cr (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
      (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) 1 (omega3 x) 0 A B m + F1a x / Dd x *
      cr (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
        (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) 0 (-1) 1 A B m) * Dd x := by
    unfold crow; field_simp
  rw [this] at hr
  exact pos_of_mul_pos_left hr hD.le |> fun h => by simpa using h

/-- the view family, and its determinant tests -/
noncomputable def cW (X0 X1 X2 : Fin 7 → ℝ) (o3 Z κ ε : ℝ) (A B m : Fin 7) : ℝ :=
  crimF X0 X1 X2 (1 + ε * 0) ((o3 - Z) + ε * (1 - κ)) (Z + ε * κ) A B m

end Minimality.Cell1E9EP
