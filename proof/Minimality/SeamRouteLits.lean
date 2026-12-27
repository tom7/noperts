module
public import Minimality.SeamInstances
public import Minimality.MidG0SeamS

@[expose] public section

set_option autoImplicit false

namespace Minimality.SeamRoute2

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly

  Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.EdgeTieBridge
  Minimality.EdgeTieBridge.SeamInst

/-- Orientation of the corner frame: `det E = det3 (x0-x1) (x2-x1) (x6-x1)`. -/
noncomputable def Delta (x : Fin 7 → ℝ³) : ℝ := det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)

/-! ### Algebra -/

theorem det3_comb (e0 e1 e2 : ℝ³) (u v w : Fin 3 → ℝ) :
    det3 (u 0 • e0 + u 1 • e1 + u 2 • e2) (v 0 • e0 + v 1 • e1 + v 2 • e2)
        (w 0 • e0 + w 1 • e1 + w 2 • e2) =
      det3 e0 e1 e2 * (u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0)
        + u 2 * (v 0 * w 1 - v 1 * w 0)) := by
  simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem det3_frame {x : Fin 7 → ℝ³} (cv : Fin 7 → Fin 3 → ℝ)
    (hc : ∀ i, x i - x 1 = cv i 0 • (x 0 - x 1) + cv i 1 • (x 2 - x 1) + cv i 2 • (x 6 - x 1))
    (i j k l m n : Fin 7) :
    det3 (x i - x j) (x k - x l) (x m - x n) = Delta x *
      ((cv i 0 - cv j 0) * ((cv k 1 - cv l 1) * (cv m 2 - cv n 2) - (cv k 2 - cv l 2) * (cv m 1 - cv n 1))
      - (cv i 1 - cv j 1) * ((cv k 0 - cv l 0) * (cv m 2 - cv n 2) - (cv k 2 - cv l 2) * (cv m 0 - cv n 0))
      + (cv i 2 - cv j 2) * ((cv k 0 - cv l 0) * (cv m 1 - cv n 1) - (cv k 1 - cv l 1) * (cv m 0 - cv n 0))) := by
  have hd : ∀ i j : Fin 7, x i - x j = (cv i - cv j) 0 • (x 0 - x 1) + (cv i - cv j) 1 • (x 2 - x 1)
      + (cv i - cv j) 2 • (x 6 - x 1) := by
    intro i j
    have : x i - x j = (x i - x 1) - (x j - x 1) := by abel
    rw [this, hc i, hc j]
    simp only [Pi.sub_apply, sub_smul]; abel
  rw [hd i j, hd k l, hd m n, det3_comb]
  simp only [Delta, Pi.sub_apply]

structure FD (x : Fin 7 → ℝ³) (s t a b c d e f : ℝ) : Prop where
  hb : 0 < b
  hc : 0 < c
  he : 0 < e
  hf : 0 < f
  K2 : a * f + b * f - c * d - c * e + c - f < 0
  c6 : 0 < d + e + f - 1
  abc : 1 < a + b + c
  pa0 : det3 (x 2 - x 6) (x 5 - x 6) (x 4 - x 3) = Delta x *
    (-(a*e*s) + a*e - a*f*s + a*f + a*s - a + b*d*s - b*d + c*d*s - c*d + d*t + e*s + e*t - e
      + f*s + f*t - f - s - t + 1)
  pa1 : det3 (x 2 - x 6) (x 0 - x 5) (x 4 - x 3) = Delta x *
    ((s - 1) * (a*e + a*f - b*d + b - c*d + c - e - f))
  pa2 : det3 (x 2 - x 6) (x 4 - x 5) (x 4 - x 3) = Delta x *
    ((s + t - 1) * (a*e + a*f - b*d + b - c*d + c - e - f))
  pb0 : det3 (x 0 - x 5) (x 2 - x 5) (x 4 - x 3) = Delta x *
    (-((s - 1) * (a*f + b*f - c*d - c*e + c - f)))
  pb1 : det3 (x 0 - x 5) (x 4 - x 2) (x 4 - x 3) = Delta x *
    ((s - 1) * (a*f + b*f - c*d - c*e + c - f))
  pb2 : det3 (x 0 - x 5) (x 6 - x 2) (x 4 - x 3) = Delta x *
    ((s - 1) * (a*e + a*f - b*d + b - c*d + c - e - f))
  pc0 : det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) = Delta x *
    (a*e*s + a*f*s - a*s - b*d*s - c*d*s - d*t + d - e*s - e*t + e - f*s - f*t + f + s + t - 1)
  pc1 : det3 (x 3 - x 2) (x 1 - x 6) (x 3 - x 5) = Delta x *
    (-(a*e*s) + a*s + b*d*s + d*t - d + e*s + e*t - e - s - t + 1)
  pc2 : det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5) = Delta x *
    (-(a*e*s) + a*f*t - a*f + a*s + b*d*s + b*f*s + b*f*t - b*f - c*d*t + c*d - c*e*s - c*e*t
      + c*e + c*s + c*t - c + d*t - d + e*s + e*t - e - s - t + 1)

end Minimality.SeamRoute2
