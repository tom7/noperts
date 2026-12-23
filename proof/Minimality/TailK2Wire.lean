module

public import MathlibSubset
public import Minimality.TailK2Close2
public import Minimality.TailRow12346
public import Minimality.TailSplit

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Minimality.TailK2Wire

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.TailK2Facts Minimality.TailK2Close Minimality.TailK2Close2 Minimality.TailSplit
  Minimality.TailWire Minimality.T24.TailCerts Minimality.TailFlipFacet Minimality.TailRowsC
  Minimality.MidAssembly Minimality.T24.M4

/-! ### Frame determinants and the two cells -/

/-- Class-C sign: `D = det (Y2 - Y1, Y4 - Y6, Y3 - Y6)` (frame determinant). -/
noncomputable def Dcls (x : Fin 7 → ℝ³) : ℝ :=
  (Matrix.of ![Yf x 2 - Yf x 1, Yf x 4 - Yf x 6, Yf x 3 - Yf x 6]).det

/-- Cell-K2 sign `A = det (Y2 - Y1, Y3 - Y1, Y4 - Y1)`. -/
noncomputable def Acell (x : Fin 7 → ℝ³) : ℝ :=
  (Matrix.of ![Yf x 2 - Yf x 1, Yf x 3 - Yf x 1, Yf x 4 - Yf x 1]).det

/-- Cell-K2 sign `C1 = f6 - f0 = det (Y3 - Y2, Y5 - Y2, Y0 - Y6)`. -/
noncomputable def C1cell (x : Fin 7 → ℝ³) : ℝ :=
  (Matrix.of ![Yf x 3 - Yf x 2, Yf x 5 - Yf x 2, Yf x 0 - Yf x 6]).det

/-- **Cell K2** (w430): `A > 0` and `f6 > f0` (`C1 > 0`). -/
structure CellK2 (x : Fin 7 → ℝ³) : Prop where
  hA : 0 < Acell x
  hC1 : 0 < C1cell x

theorem Dcls_eq {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t) :
    Dcls x = Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
  simp only [Dcls, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY2, H.hY6]
  simp; ring

theorem Acell_eq {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t) :
    Acell x = Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2 := by
  simp only [Acell, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY2]
  simp; ring

/-- Frame algebra: `f` affine, vanishing at `Y2, Y3, Y5`: `(a0 - a6) * Delta1 = g1 * C1`. -/
private theorem f6_aux (p q r p5 q5 r5 g1 a0 a6 : ℝ)
    (E3 : g1 + p * a0 + q * (-g1) + r * a6 = 0) (E5 : g1 + p5 * a0 + q5 * (-g1) + r5 * a6 = 0) :
    (a0 - a6) * (p * r5 - r * p5) =
      g1 * (-(p * (q5 - 1)) + (q - 1) * (p5 + r5) - r * (q5 - 1)) := by
  linear_combination (p5 + r5) * E3 - (p + r) * E5

/-- `<N6, x0 - x6> > 0` from `f6 > f0` (`C1 > 0`): `hf6_of_K2`. -/
theorem hf6_of_K2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hK : CellK2 x) : 0 < ⟪F.N 6, x 0 - x 6⟫ := by
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := facts_of_fac F hs ht hx3
  have h3 := frameY_eq_obl hE 3
  have h5 := frameY_eq_obl hE 5
  have e3 := fac_eval F 6 3
  have e5 := fac_eval F 6 5
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e3
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at e5
  have hg1 : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
  have hD1 : (Matrix.of ![Yf x 3 - Yf x 2, Yf x 5 - Yf x 2, Yf x 1 - Yf x 2]).det < 0 := by
    have := H.f1; linarith
  have hp : Yf x 3 0 = oblX0 x 3 := by simp [h3]
  have hq : Yf x 3 1 = oblX2 x 3 := by simp [h3]
  have hr : Yf x 3 2 = oblX6 x 3 := by simp [h3]
  have hp5 : Yf x 5 0 = oblX0 x 5 := by simp [h5]
  have hq5 : Yf x 5 1 = oblX2 x 5 := by simp [h5]
  have hr5 : Yf x 5 2 = oblX6 x 5 := by simp [h5]
  have key := f6_aux (Yf x 3 0) (Yf x 3 1) (Yf x 3 2) (Yf x 5 0) (Yf x 5 1) (Yf x 5 2)
    (F.f 6 (x 1)) (F.f 6 (x 0) - F.f 6 (x 1)) (F.f 6 (x 6) - F.f 6 (x 1))
    (by rw [hp, hq, hr]; linarith) (by rw [hp5, hq5, hr5]; linarith)
  have eD : (Matrix.of ![Yf x 3 - Yf x 2, Yf x 5 - Yf x 2, Yf x 1 - Yf x 2]).det =
      Yf x 3 0 * Yf x 5 2 - Yf x 3 2 * Yf x 5 0 := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY2]
    simp; ring
  have eC : C1cell x = -(Yf x 3 0 * (Yf x 5 1 - 1)) + (Yf x 3 1 - 1) * (Yf x 5 0 + Yf x 5 2) -
      Yf x 3 2 * (Yf x 5 1 - 1) := by
    simp only [C1cell, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
    simp; ring
  rw [← eD] at key
  rw [← eC] at key
  have hC1 := hK.hC1
  have hprod : (F.f 6 (x 0) - F.f 6 (x 1) - (F.f 6 (x 6) - F.f 6 (x 1))) * 
      (Matrix.of ![Yf x 3 - Yf x 2, Yf x 5 - Yf x 2, Yf x 1 - Yf x 2]).det < 0 := by
    rw [key]; nlinarith only [hg1, hC1]
  rw [F.inner_sub]
  by_contra hle
  push Not at hle
  nlinarith only [hprod, hD1, hle]

theorem Gm_eq (x : Fin 7 → ℝ³) : Gm x = (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 := by
  ext i j; simp [Gm, frameGram_eq]

theorem hd5_eq {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    dD Y 0 - dD Y 4 + eD Y 0 = Y 4 1 * (1 - Y 3 2) + (Y 3 0 + Y 3 1 + Y 3 2 - 1) * Y 4 2 +
      (1 - Y 3 2) * (Y 4 0 + Y 4 2 - 1) := by
  simp only [dD, eD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
  simp; ring

end Minimality.TailK2Wire
