module

public import Minimality.TailK2Close2
public import Minimality.TailRow12346
public import Minimality.TailRowsC
public import Minimality.TailLamPos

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

/-- **Class C** (w430): facet 0 faces up at the view `u = x3 - x6` (this is `r < 1`, `facA_iff`)
and `D > 0`.  The other facing letters of the class are automatic and not needed. -/
structure ClassC (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop where
  facing0 : 0 < ⟪F.N 0, x 3 - x 6⟫
  hD : 0 < Dcls x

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

/-- `r < 1` from class C (facet 0 facing, copy of `facB_iff`). -/
theorem r_lt_one_of_classC {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : ClassC x F) :
    Yf x 3 2 < 1 := (facA_iff F).1 h.facing0

/-- Frame algebra: `f` affine, vanishing at `Y2, Y3, Y5`: `(a0 - a6) * Delta1 = g1 * C1`. -/
theorem f6_aux (p q r p5 q5 r5 g1 a0 a6 : ℝ)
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
    rw [key]; nlinarith
  rw [F.inner_sub]
  by_contra hle
  push Not at hle
  nlinarith


/-- `TailCtx.hg` (`gdet x < 0`) is the frame determinant `hgdet` of `isRupert_tailK2'`. -/
theorem hgdet_iff (x : Fin 7 → ℝ³) :
    gdet x < 0 ↔
      (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det < 0 := Iff.rfl

theorem Gm_eq (x : Fin 7 → ℝ³) : Gm x = (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 := by
  ext i j; simp [Gm, frameGram_eq]

theorem hd5_eq {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    dD Y 0 - dD Y 4 + eD Y 0 = Y 4 1 * (1 - Y 3 2) + (Y 3 0 + Y 3 1 + Y 3 2 - 1) * Y 4 2 +
      (1 - Y 3 2) * (Y 4 0 + Y 4 2 - 1) := by
  simp only [dD, eD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
  simp; ring

/-- **K2 closer wired to the tail context.**  Undischarged literals: `hbq` (`b < q`, a tie
`b = q` is not covered), `hN` (validity of row `R5A01`), `hQq` (validity of row `R4Q`). -/
theorem tailK2_rupert {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC x F) (hK : CellK2 x)
    (hbq : Yf x 4 1 < Yf x 3 1)
    (hN : 0 ≤ (Yf x 3 1 - 1) * (Yf x 4 2 - Yf x 3 2) - Yf x 3 2 * (Yf x 4 1 - Yf x 3 1))
    (hQq : 0 < (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) -
      t * ((Yf x 4 0 - 1) * (Yf x 5 1 + Yf x 5 2) - (Yf x 5 0 - 1) * (Yf x 4 1 + Yf x 4 2))) :
    IsRupert (Finset.univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := C.facts
  have hr1 := r_lt_one_of_classC hC
  have hD : 0 < Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
    have := hC.hD; rwa [Dcls_eq H] at this
  have hA : 0 < Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2 := by
    have := hK.hA; rwa [Acell_eq H] at this
  have hA4 : 0 < Yf x 4 0 + Yf x 4 2 - 1 := by linarith [C.hA4]
  have hf6 := hf6_of_K2 F C.hs C.ht C.hx3 hK
  have hgdet : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det < 0 := C.hg
  have hpa : Yf x 3 0 ≤ Yf x 4 0 := (tailK2_pa _ _ _ _ hD hA).le
  have hb3 : 0 < Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) := by
    have := H.b3
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6] at this
    simp at this; nlinarith
  have hg' : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 - 1) < 0 := by
    have e : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det =
        Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 - 1) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
      simp; ring
    linarith [hgdet]
  have hS3 := tailK2_S3 _ _ _ _ _ _ H.p30 H.p41 hA4 hA hD hg' hb3
  have hd5 : 0 < dD (Yf x) 0 - dD (Yf x) 4 + eD (Yf x) 0 := by
    rw [hd5_eq H]
    have hP : 0 < Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p30, C.hq1, H.p32]
    have h1 : 0 < Yf x 4 1 * (1 - Yf x 3 2) := mul_pos H.p41 (by linarith)
    have h2 : 0 < (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) * Yf x 4 2 := mul_pos hP H.p42
    have h3 : 0 < (1 - Yf x 3 2) * (Yf x 4 0 + Yf x 4 2 - 1) := mul_pos (by linarith) hA4
    linarith
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32, C.hq1]
  by_contra hnot
  obtain ⟨E, hEp, hG, hnotE⟩ : ∃ E : Matrix (Fin 3) (Fin 3) ℝ, 0 < E.det ∧
      Eᵀ * E = (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 ∧
      ¬ IsRupert ((Finset.univ.image (Yf x)).image (emb E)) := by
    by_contra hcon
    push Not at hcon
    exact hnot (isRupert_of_frame x 1 0 2 6 hE hcon)
  have r5 := Minimality.TailRowsC.row5A_x01_of_not_rupert H hr1 hd5 hN E hEp hnotE
  have r4 := Minimality.TailLamPos.r4_of_not_rupert_of_Q H hW hgdet hQq E hEp hnotE
  have rT := Minimality.TailRow12346.t12346_of_not_rupert H hgdet hA4 hK.hC1 hpa
    (by linarith) (by linarith) E hEp hnotE
  rw [hG, ← Gm_eq] at r5 r4 rT
  exact hnot (isRupert_tailK2' F C.hs C.ht C.hx3 hf6 C.hGo C.hq1 hr1 hbq hA4 hgdet hD hA r5 r4 rT)

end Minimality.TailK2Wire
