module

public import Minimality.K02General
public import Minimality.LamZeroRows
public import Minimality.TailK1cTies
public import Minimality.TailK2Facts
public import Minimality.TailK2Wire
public import Minimality.RowC01234N
public import Minimality.TailLamPos
public import Minimality.TailRowsC
public import Minimality.TailK1aClose
public import Minimality.TailK1cFinal

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Minimality.TailClassA

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.TailK1Facts Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.TailK2Facts Minimality.TailK2Close Minimality.TailK2Close2 Minimality.TailSplit
  Minimality.TailWire Minimality.T24.TailCerts Minimality.TailFlipFacet Minimality.TailRowsC
  Minimality.MidAssembly Minimality.TailK2Wire
  Minimality.TailK1cClose Minimality.T24.M4 Minimality.K02General Minimality.EdgeTieBridge
  Minimality.SeamRowK02 Minimality.TailK1aClose

/-- the vector `wB = (p, 0, W)` of the P36 row -/
noncomputable def wBv (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]

/-- `X = f (p + q) + (1 - r) D5` -/
noncomputable def Xc (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  Y 5 2 * (Y 3 0 + Y 3 1) + (1 - Y 3 2) * (Y 5 0 + Y 5 1 - 1)

theorem z02_id {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hGs : Gᵀ = G) :
    Y 3 0 * Y 3 1 * WDG Y * ((G *ᵥ (Y 2 - Y 0)) ⬝ᵥ (Y 3 - Y 6)) =
      Y 3 0 * Y 3 1 ^ 2 * ((G *ᵥ (Y 2 - Y 0)) ⬝ᵥ rhoG Y)
      + (Y 3 1 + Y 3 2 - 1) * Xc Y * ((G *ᵥ (Y 3 - Y 6)) ⬝ᵥ wBv Y)
      + (1 - Y 3 2) * Xc Y * ((G *ᵥ wBv Y) ⬝ᵥ wBv Y)
      + Y 3 0 * Y 3 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)) * Xc Y * (-(G 0 1))
      + Y 3 1 * (Y 3 1 + Y 3 2 - 1) * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)) * Xc Y * (-(G 1 2)) := by
  have h10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hGs 0) 1
  have h20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hGs 0) 2
  have h21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hGs 1) 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rhoG, wBv, Xc, WDG,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6]
  simp only [h10, h20, h21]
  simp
  ring

/-! ### Positivity: `z0 < z2` from the identity and the rows -/

theorem Xc_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hq1 : 1 < Y 3 1)
    (hr1 : Y 3 2 < 1) (hWDG : 0 < WDG Y) : 0 < Xc Y := by
  have hW : 0 < Y 3 1 + Y 3 2 - 1 := by linarith [H.p32]
  have hD5 : 0 < Y 5 0 + Y 5 1 - 1 := by
    unfold WDG at hWDG
    by_contra hn; push Not at hn
    nlinarith [mul_pos H.p30 H.p52, mul_nonneg hW.le (neg_nonneg.2 hn)]
  unfold Xc
  nlinarith [mul_pos H.p52 (add_pos H.p30 (lt_trans zero_lt_one hq1)), mul_pos (sub_pos.2 hr1) hD5]

theorem z02_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hGs : Gᵀ = G) (hq1 : 1 < Y 3 1) (hr1 : Y 3 2 < 1) (hWDG : 0 < WDG Y)
    (hK : 0 ≤ (G *ᵥ (Y 2 - Y 0)) ⬝ᵥ rhoG Y) (hP : 0 ≤ (G *ᵥ (Y 3 - Y 6)) ⬝ᵥ wBv Y)
    (hpd : 0 < (G *ᵥ wBv Y) ⬝ᵥ wBv Y) (o01 : G 0 1 ≤ 0) (o12 : G 1 2 ≤ 0) :
    0 < (G *ᵥ (Y 2 - Y 0)) ⬝ᵥ (Y 3 - Y 6) := by
  have hq : 0 < Y 3 1 := lt_trans zero_lt_one hq1
  have hW : 0 < Y 3 1 + Y 3 2 - 1 := by linarith [H.p32]
  have hX := Xc_pos H hq1 hr1 hWDG
  have hp := H.p30
  have id := z02_id H G hGs
  have h : 0 < Y 3 0 * Y 3 1 * WDG Y * ((G *ᵥ (Y 2 - Y 0)) ⬝ᵥ (Y 3 - Y 6)) := by
    rw [id]
    have t1 : 0 ≤ Y 3 0 * Y 3 1 ^ 2 * ((G *ᵥ (Y 2 - Y 0)) ⬝ᵥ rhoG Y) :=
      mul_nonneg (by positivity) hK
    have t2 : 0 ≤ (Y 3 1 + Y 3 2 - 1) * Xc Y * ((G *ᵥ (Y 3 - Y 6)) ⬝ᵥ wBv Y) :=
      mul_nonneg (mul_pos hW hX).le hP
    have t3 : 0 < (1 - Y 3 2) * Xc Y * ((G *ᵥ wBv Y) ⬝ᵥ wBv Y) :=
      mul_pos (mul_pos (sub_pos.2 hr1) hX) hpd
    have t4 : 0 ≤ Y 3 0 * Y 3 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)) * Xc Y * (-(G 0 1)) :=
      mul_nonneg (mul_pos (mul_pos (mul_pos hp hq) (by linarith)) hX).le (by linarith)
    have t5 : 0 ≤ Y 3 1 * (Y 3 1 + Y 3 2 - 1) * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)) * Xc Y * (-(G 1 2)) :=
      mul_nonneg (mul_pos (mul_pos (mul_pos hq hW) (by linarith)) hX).le (by linarith)
    linarith
  exact pos_of_mul_pos_right h (mul_pos (mul_pos hp hq) hWDG).le

/-- `z3 > z2`: `q (z3 - z2) = P36 + (q - 1) |u|^2`. -/
theorem z23_id {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    Y 3 1 * ((G *ᵥ (Y 3 - Y 6)) ⬝ᵥ (Y 3 - Y 2)) =
      (G *ᵥ (Y 3 - Y 6)) ⬝ᵥ wBv Y + (Y 3 1 - 1) * ((G *ᵥ (Y 3 - Y 6)) ⬝ᵥ (Y 3 - Y 6)) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, wBv, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, H.hY2, H.hY6]
  simp
  ring

theorem z23_pos {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hq1 : 1 < Y 3 1) (hP : 0 ≤ (G *ᵥ (Y 3 - Y 6)) ⬝ᵥ wBv Y)
    (hu : 0 < (G *ᵥ (Y 3 - Y 6)) ⬝ᵥ (Y 3 - Y 6)) :
    0 < (G *ᵥ (Y 3 - Y 6)) ⬝ᵥ (Y 3 - Y 2) := by
  have h := z23_id H G
  have hq : 0 < Y 3 1 := lt_trans zero_lt_one hq1
  have h2 : 0 < Y 3 1 * ((G *ᵥ (Y 3 - Y 6)) ⬝ᵥ (Y 3 - Y 2)) := by
    rw [h]; nlinarith [mul_pos (sub_pos.2 hq1) hu]
  exact pos_of_mul_pos_right h2 hq.le

/-! ### The cover: facts `z0 < z2`, `z1 < z2`, `z2 < z3` give `{TailK1cClose.mkJ 3 2, TailK1cClose.mkJ 4 2}` -/

theorem shapeI9 : InstShape (TailK1cClose.mkJ 3 2) 2 ({0, 1, 4} : Finset (Fin 7)) ({3} : Finset (Fin 7)) := by
  have hv : ((TailK1cClose.mkJ 3 2).a - (TailK1cClose.mkJ 3 2).b).val = 1 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s; decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem lf322 (z : Fin 7 → ℝ) (h0 : z 0 < z 2) (h1 : z 1 < z 2) (h2 : z 2 < z 3) (h3 : z 4 < z 2) :
    DepthSepZ (fun i => z (cI60 i)) (3 : ZMod 5) 2 :=
  depthSepZ_of_shape (TailK1cClose.mkJ 3 2) shapeI9 z
    (fun i hi => by simp at hi; rcases hi with rfl | rfl | rfl <;> linarith)
    (fun i hi => by simp at hi; rcases hi with rfl; linarith)

theorem core_A (z : Fin 7 → ℝ) (h02 : z 0 < z 2) (h12 : z 1 < z 2) (h23 : z 2 < z 3)
    (hne : ∀ i j : Fin 7, i ≠ j → z i ≠ z j) :
    ∃ I ∈ ({TailK1cClose.mkJ 3 2, TailK1cClose.mkJ 4 2} : Set (EdgeInst 9 7 s0x_S24)),
      DepthSepZ (fun i => z (I.c i)) I.a I.b := by
  rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with h24 | h24
  · exact ⟨TailK1cClose.mkJ 4 2, by simp, lf420 z h02 h12 h23 h24⟩
  · exact ⟨TailK1cClose.mkJ 3 2, by simp, lf322 z h02 h12 h23 h24⟩

theorem hcov_of_core3 {x : Fin 7 → ℝ³} (u : ℝ³) (T : Set (EdgeInst 9 7 s0x_S24))
    (core : ∀ z : Fin 7 → ℝ, z 0 < z 2 → z 1 < z 2 → z 2 < z 3 →
      (∀ i j : Fin 7, i ≠ j → z i ≠ z j) → ∃ I ∈ T, DepthSepZ (fun i => z (I.c i)) I.a I.b)
    (f02 : 0 < ⟪x 2 - x 0, u⟫) (f12 : 0 < ⟪x 2 - x 1, u⟫) (f23 : 0 < ⟪x 3 - x 2, u⟫) :
    ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g : ∀ a b, 0 < ⟪x b - x a, u⟫ → ⟪x a, w⟫ < ⟪x b, w⟫ := fun a b h => by
    have := hw a b h; rw [inner_sub_left] at this; linarith
  exact core (fun v => ⟪x v, w⟫) (g _ _ f02) (g _ _ f12) (g _ _ f23)
    (fun i j hij h => hne i j hij (by
      have h' : ⟪x i, w⟫ = ⟪x j, w⟫ := h
      rw [inner_sub_left, h']; simp))

/-! ### Class A and its shape literals -/

/-- **Class A**: facet 0 faces up at `x3 - x6` (`r < 1`) and `D < 0`. -/
structure ClassA (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop where
  facing0 : 0 < ⟪F.N 0, x 3 - x 6⟫
  hD : Dcls x < 0

/-- The shape literals of the class A closer (frame polynomials; `v = Y3 - Y6`,
`cr36 v e y = e0 (y1 v2 - y2 v1) - e1 (y0 v2 - y2 v0) + e2 (y0 v1 - y1 v0)`). -/
structure ClassALits (Y : Fin 7 → Fin 3 → ℝ) : Prop where
  -- P36 row validity (Xi = WDG, Lam, Om1)
  hXi : 0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det
  hLam : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det
  hOm1 : 0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det
  -- K02G row validity
  hDel : 0 < DelG Y
  h4 : dD Y 4 ≤ dD Y 0
  h5 : dD Y 5 < dD Y 0
  hc : cK Y 6 < cK Y 3
  -- R5A01 row validity
  hN : 0 ≤ (Y 3 1 - 1) * (Y 4 2 - Y 3 2) - Y 3 2 * (Y 4 1 - Y 3 1)
  -- ParPairAt of TailK1cClose.mkJ 3 2 (a = 3, b = 2): d0 and j = 0 (j = 1 is the class sign D < 0; j = 3, 4 follow from d0)
  pA0 : 0 < cr36 (Y 3 - Y 6) (Y 4 - Y 3) (Y 2 - Y 3)
  pAj0 : cr36 (Y 3 - Y 6) (Y 4 - Y 3) (Y 0 - Y 2) < 0
  -- ParPairAt of TailK1cClose.mkJ 4 2 (a = 4, b = 2): d0, j = 1, j = 3 (j = 0, 4 follow from d0)
  pB0 : 0 < cr36 (Y 3 - Y 6) (Y 0 - Y 4) (Y 2 - Y 4)
  pBj1 : cr36 (Y 3 - Y 6) (Y 0 - Y 4) (Y 1 - Y 2) < 0
  pBj3 : cr36 (Y 3 - Y 6) (Y 0 - Y 4) (Y 3 - Y 2) < 0

theorem hf2_of_r {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) : 0 < ⟪F.N 2, x 3 - x 6⟫ := by
  have H : Facts (Yf x) s t := C.facts
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32, C.hq1]
  have e3 := fac_eval F 2 3
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e3
  obtain ⟨a3, b3, c3⟩ := yf_obl F 3
  have n1 := F.neg 2 1 (by decide)
  have n6 := F.neg 2 6 (by decide)
  rw [F.inner_sub, e3, ← a3, ← b3, ← c3]
  nlinarith [mul_pos (neg_pos.2 n1) (add_pos H.p30 hW), mul_pos (neg_pos.2 n6) (sub_pos.2 hr1)]

theorem hd5_of {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hr1 : Yf x 3 2 < 1) : 0 < dD (Yf x) 0 - dD (Yf x) 4 + eD (Yf x) 0 := by
  have H : Facts (Yf x) s t := C.facts
  have hA4 : 0 < Yf x 4 0 + Yf x 4 2 - 1 := by linarith [C.hA4]
  rw [hd5_eq H]
  have hP : 0 < Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p30, C.hq1, H.p32]
  have h1 : 0 < Yf x 4 1 * (1 - Yf x 3 2) := mul_pos H.p41 (by linarith)
  have h2 : 0 < (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) * Yf x 4 2 := mul_pos hP H.p42
  have h3 : 0 < (1 - Yf x 3 2) * (Yf x 4 0 + Yf x 4 2 - 1) := mul_pos (by linarith) hA4
  linarith

theorem hWDG_of {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (L : ClassALits Y) :
    0 < WDG Y := by
  have h := L.hXi
  have e : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det = WDG Y := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, WDG]
    simp; ring
  rwa [e] at h

/-- **Class A closer** at the edge view `u = x3 - x6` (rim `0 1 2 3 4`, instances `TailK1cClose.mkJ 3 2`, `TailK1cClose.mkJ 4 2`). -/
theorem isRupert_tailA {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hA : ClassA x F) (L : ClassALits (Yf x)) :
    IsRupert (Finset.univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := C.facts
  have hx := EdgeViewLink.inj_of_fac24 F
  have hr1 : Yf x 3 2 < 1 := (facA_iff F).1 hA.facing0
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32, C.hq1]
  have hD : Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) < 0 := by
    have := hA.hD; rwa [Dcls_eq H] at this
  have hWDG := hWDG_of H L
  have hd5 := hd5_of C hr1
  have hc2 := hf2_of_r C hr1
  have hwB : wBv (Yf x) ≠ 0 := fun h => by
    have := congrFun h 0
    simp [wBv] at this; linarith [H.p30]
  have hu0 : Yf x 3 - Yf x 6 ≠ 0 := fun h => by
    have := congrFun h 0
    simp [H.hY6] at this; linarith [H.p30]
  by_contra hnot
  obtain ⟨E, hEp, hG, hnotE⟩ : ∃ E : Matrix (Fin 3) (Fin 3) ℝ, 0 < E.det ∧
      Eᵀ * E = (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 ∧
      ¬ IsRupert ((Finset.univ.image (Yf x)).image (emb E)) := by
    by_contra hcon
    push Not at hcon
    exact hnot (isRupert_of_frame x 1 0 2 6 hE hcon)
  have rK := k02_gen_of_not_rupert H L.hDel hWDG hW L.h4 L.h5 L.hc E hEp hnotE
  have rP := Minimality.LamZeroRows.pstar36_ge_of_not_rupert H hW C.hq1 L.hXi L.hLam L.hOm1 E hEp hnotE
  have r5 := Minimality.TailRowsC.row5A_x01_of_not_rupert H hr1 hd5 L.hN E hEp hnotE
  rw [hG, ← Gm_eq] at rK rP r5
  have hGs := Gm_symm x
  have o01 : Gm x 0 1 ≤ 0 := C.hGo 0 1 (by decide)
  have o12 : Gm x 1 2 ≤ 0 := C.hGo 1 2 (by decide)
  have hpd : 0 < ((Gm x) *ᵥ wBv (Yf x)) ⬝ᵥ wBv (Yf x) := Gm_pd hE _ hwB
  have hu : 0 < ((Gm x) *ᵥ (Yf x 3 - Yf x 6)) ⬝ᵥ (Yf x 3 - Yf x 6) := Gm_pd hE _ hu0
  have T02 := z02_pos H (Gm x) hGs C.hq1 hr1 hWDG rK rP hpd o01 o12
  have T23 := z23_pos H (Gm x) C.hq1 rP hu
  have f02 : 0 < ⟪x 2 - x 0, x 3 - x 6⟫ := by
    rw [inner_u hE, dot_symm (Gm x) hGs]; exact T02
  have f01 : 0 ≤ ⟪x 0 - x 1, x 3 - x 6⟫ := by
    rw [inner_u hE, dot_symm (Gm x) hGs]; exact r5
  have f12 : 0 < ⟪x 2 - x 1, x 3 - x 6⟫ := by
    have : x 2 - x 1 = (x 2 - x 0) + (x 0 - x 1) := by abel
    rw [this, inner_add_left]; linarith
  have f23 : 0 < ⟪x 3 - x 2, x 3 - x 6⟫ := by
    rw [inner_u hE]; exact T23
  have hv := Dcls_eq H
  have y1 := hD
  refine hnot (close36 F hx hA.facing0 hc2 ({TailK1cClose.mkJ 3 2, TailK1cClose.mkJ 4 2} : Set (EdgeInst 9 7 s0x_S24))
    (Set.toFinite _) ?_ ?_ (hcov_of_core3 (x := x) (x 3 - x 6) _ core_A f02 f12 f23))
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl <;> exact ⟨_, _, rfl⟩
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    have pA0 := L.pA0
    have pAj0 := L.pAj0
    have pB0 := L.pB0
    have pBj1 := L.pBj1
    have pBj3 := L.pBj3
    rcases hI with rfl | rfl
    · refine pp36_gen hE 3 2 ?_ ?_
      · show 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 2 - Yf x 3)
        exact pA0
      · intro j hj
        rcases zc5_36 j with rfl | rfl | rfl | rfl | rfl
        · show cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 2) < 0
          exact pAj0
        · show cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 1 - Yf x 2) < 0
          simp only [cr36, Pi.sub_apply, H.hY1, H.hY2, H.hY6] at y1 ⊢
          simp at ⊢
          linarith
        · exact absurd rfl hj
        · show cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 3 - Yf x 2) < 0
          simp only [cr36, Pi.sub_apply] at pA0 ⊢
          linarith
        · show cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 2) < 0
          simp only [cr36, Pi.sub_apply] at pA0 ⊢
          linarith
    · refine pp36_gen hE 4 2 ?_ ?_
      · show 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 2 - Yf x 4)
        exact pB0
      · intro j hj
        rcases zc5_36 j with rfl | rfl | rfl | rfl | rfl
        · show cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 0 - Yf x 2) < 0
          simp only [cr36, Pi.sub_apply] at pB0 ⊢
          linarith
        · exact pBj1
        · exact absurd rfl hj
        · exact pBj3
        · show cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 4 - Yf x 2) < 0
          simp only [cr36, Pi.sub_apply] at pB0 ⊢
          linarith

end Minimality.TailClassA
