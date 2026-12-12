module

public import Minimality.TailLam2Split
public import Minimality.TailClassALits
public import Minimality.TailK1cTies

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-!
# s580: R0 (`TailResidueRZeroCoreOpen`) at the edge view `u0 = x3 - x6` (Carbon A289 part 2)

On R0 (`Dcls = 0`, i.e. edge 1-2 parallel to facet 8 = (3,4,6)) the class-A closer of `TailClassA`
loses its instance `mkJ 3 2` (vertex 1 ties vertex 2 against edge 3-4, and every wedge tilt moves 1
farther).  Replacing it by the tie-tolerant instances `mkJ 3 1` (edge 3-4 vs vertex 1) and `mkJ 1 4`
(edge 1-2 vs vertex 4; vertices 3, 4 tie against edge 1-2 at `u0`), both with first-order tilt
`x1 - x6` (`close36'`, `p < a` gives the tie-breaking sign), plus `mkJ 4 2`, closes every refinement
with `z0 < z4`.  What is left is the closed wedge `z1 <= z0`, `z4 <= z0`, `z0 < z2 < z3` at `u0`
(`R0Wedge`).
-/

namespace Minimality.TailR0Wedge

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.TailK1Facts Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.TailK2Facts Minimality.TailK2Close Minimality.TailK2Close2 Minimality.TailSplit
  Minimality.TailWire Minimality.T24.TailCerts Minimality.TailFlipFacet Minimality.TailRowsC
  Minimality.MidAssembly Minimality.TailK2Wire
  Minimality.TailK1cClose Minimality.T24.M4 Minimality.K02General Minimality.EdgeTieBridge
  Minimality.SeamRowK02 Minimality.TailClassA Minimality.TailClassALits
  Minimality.TailK1cTies Minimality.SeamT1Pos Minimality.TailLam2Split Minimality.T24.Corner

/-! ### 1. A289 identities (kill rule: each is a `ring` / `linear_combination` check) -/

section ident
variable (a b c p q r : ℝ)

/-- (R0-3) `Acell = a r - p c = a - p` on `Dcls = a (1 - r) - p (1 - c) = 0`. -/
theorem a289_acell (hD : a * (1 - r) - p * (1 - c) = 0) : r * a - p * c = a - p := by
  linear_combination (-1 : ℝ) * hD

/-- (R0-4) `p * be8 = (1 - r) * e1`, `be8 = q (1 - c) - b (1 - r)`, `e1 = a q - b p`. -/
theorem a289_be8 (hD : a * (1 - r) - p * (1 - c) = 0) :
    p * (q * (1 - c) - b * (1 - r)) = (1 - r) * (a * q - b * p) := by
  linear_combination (-q) * hD

/-- (R0-6) `hAW = W (a + c - 1) - b p = -g + r (a + b + c - 1)`, `g = b (p + r) - (a + c - 1)(q - 1)`. -/
theorem a289_hAW :
    (q + r - 1) * (a + c - 1) - b * p = -(b * (p + r) - (a + c - 1) * (q - 1)) + r * (a + b + c - 1) := by
  ring

/-- (2C ii) `Y4 - Y6 = (a/p) v + b e1` with `v = (p, 0, r - 1)`: third coordinate. -/
theorem a289_v3 (hD : a * (1 - r) - p * (1 - c) = 0) : p * (c - 1) = a * (r - 1) := by
  linear_combination hD

end ident

/-- (2C ii) `q (z4 - z6) - b (z3 - z6) = (e1 / p) |v|^2` at `v = (p, 0, r - 1)` for every symmetric
`G` (depths `z_i = <Y_i, v>_G`). -/
theorem a289_vrow {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (G : Matrix (Fin 3) (Fin 3) ℝ)
    (hD : Y 4 0 * (1 - Y 3 2) - Y 3 0 * (1 - Y 4 2) = 0) :
    Y 3 0 * (Y 3 1 * ((G *ᵥ (Y 4 - Y 6)) ⬝ᵥ ![Y 3 0, 0, Y 3 2 - 1])
      - Y 4 1 * ((G *ᵥ (Y 3 - Y 6)) ⬝ᵥ ![Y 3 0, 0, Y 3 2 - 1])) =
      (Y 4 0 * Y 3 1 - Y 4 1 * Y 3 0) *
        ((G *ᵥ ![Y 3 0, 0, Y 3 2 - 1]) ⬝ᵥ ![Y 3 0, 0, Y 3 2 - 1]) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.sub_apply, H.hY6,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (Y 3 1 * (G 0 2 * Y 3 0 + G 2 2 * (Y 3 2 - 1))) * hD

/-! ### 2. Frame literals on `Dcls <= 0` / `Dcls = 0` -/

section lits
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

theorem pAj0_le (H : Facts Y s t) (hr1 : Y 3 2 < 1)
    (hnD : Y 4 0 * (1 - Y 3 2) - Y 3 0 * (1 - Y 4 2) ≤ 0) :
    cr36 (Y 3 - Y 6) (Y 4 - Y 3) (Y 0 - Y 2) < 0 := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  have d0 : 0 < dD Y 0 := H.d0
  have d1 : 0 < dD Y 1 := H.d1
  have d4 : 0 < dD Y 4 := H.d4
  have key : dD Y 1 * (-cr36 (Y 3 - Y 6) (Y 4 - Y 3) (Y 0 - Y 2)) =
      dD Y 0 * (-(Y 4 0 * (1 - Y 3 2) - Y 3 0 * (1 - Y 4 2))) + dD Y 4 * (1 - Y 3 2) := by
    simp only [aD, dD, cK, eD, cr36, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      H.hY0, H.hY1, H.hY2, H.hY6, e30, e31, e32]
    ring
  have : 0 < dD Y 1 * (-cr36 (Y 3 - Y 6) (Y 4 - Y 3) (Y 0 - Y 2)) := by
    rw [key]; nlinarith [mul_nonneg d0.le (neg_nonneg.2 hnD), mul_pos d4 (sub_pos.2 hr1)]
  have := pos_of_mul_pos_right this d1.le
  linarith

theorem pBj1_le (H : Facts Y s t) (hA4 : 1 < Y 4 0 + Y 4 2)
    (hr1 : Y 3 2 < 1) (hnD : Y 4 0 * (1 - Y 3 2) - Y 3 0 * (1 - Y 4 2) ≤ 0) :
    cr36 (Y 3 - Y 6) (Y 0 - Y 4) (Y 1 - Y 2) < 0 := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  have d1 : 0 < dD Y 1 := H.d1
  have key : Y 4 0 * (-cr36 (Y 3 - Y 6) (Y 0 - Y 4) (Y 1 - Y 2)) =
      Y 4 2 * (-(Y 4 0 * (1 - Y 3 2) - Y 3 0 * (1 - Y 4 2)))
      + Y 4 0 * (Y 4 0 + Y 4 2 - 1) * (1 - Y 3 2) + (Y 4 0 + Y 4 2 - 1) * Y 4 2 * dD Y 1 := by
    simp only [aD, dD, cK, eD, cr36, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      H.hY0, H.hY1, H.hY2, H.hY6, e30, e31, e32]
    ring
  have hac : 0 < Y 4 0 + Y 4 2 - 1 := by linarith
  have : 0 < Y 4 0 * (-cr36 (Y 3 - Y 6) (Y 0 - Y 4) (Y 1 - Y 2)) := by
    rw [key]
    nlinarith [mul_nonneg H.p42.le (neg_nonneg.2 hnD), mul_pos (mul_pos H.p40 hac) (sub_pos.2 hr1),
      mul_pos (mul_pos hac H.p42) d1]
  have := pos_of_mul_pos_right this H.p40.le
  linarith

/-- linear pieces of `cr36` in the frame (`Y0 = e0`, `Y1 = 0`, `Y2 = e1`, `Y6 = e2`). -/
theorem cr_Dcls (H : Facts Y s t) :
    cr36 (Y 3 - Y 6) (Y 4 - Y 3) (Y 1 - Y 2) = Y 4 0 * (1 - Y 3 2) - Y 3 0 * (1 - Y 4 2) := by
  simp only [cr36, Pi.sub_apply, H.hY1, H.hY2, H.hY6, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- the tilt term of `mkJ 3 1`, `j = 2`: `cr36 (Y1 - Y6) (Y4 - Y3) (Y2 - Y1) = -(a - p)`. -/
theorem cr_tilt31 (H : Facts Y s t) :
    cr36 (Y 1 - Y 6) (Y 4 - Y 3) (Y 2 - Y 1) = -(Y 4 0 - Y 3 0) := by
  simp only [cr36, Pi.sub_apply, H.hY1, H.hY2, H.hY6, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- `mkJ 1 4`, `d0`: `cr36 (Y3 - Y6) (Y2 - Y1) (Y4 - Y1) = a (1 - r) + c p`. -/
theorem cr_14d0 (H : Facts Y s t) :
    cr36 (Y 3 - Y 6) (Y 2 - Y 1) (Y 4 - Y 1) = Y 4 0 * (1 - Y 3 2) + Y 4 2 * Y 3 0 := by
  simp only [cr36, Pi.sub_apply, H.hY1, H.hY2, H.hY6, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- `mkJ 1 4`, `j = 0`: `cr36 (Y3 - Y6) (Y2 - Y1) (Y0 - Y4) = (1 - a)(1 - r) - c p`. -/
theorem cr_14j0 (H : Facts Y s t) :
    cr36 (Y 3 - Y 6) (Y 2 - Y 1) (Y 0 - Y 4) = (1 - Y 4 0) * (1 - Y 3 2) - Y 4 2 * Y 3 0 := by
  simp only [cr36, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- `mkJ 1 4`, `j = 3` at `u0`: `cr36 (Y3 - Y6) (Y2 - Y1) (Y3 - Y4) = -Dcls`. -/
theorem cr_14j3 (H : Facts Y s t) :
    cr36 (Y 3 - Y 6) (Y 2 - Y 1) (Y 3 - Y 4) = -(Y 4 0 * (1 - Y 3 2) - Y 3 0 * (1 - Y 4 2)) := by
  simp only [cr36, Pi.sub_apply, H.hY1, H.hY2, H.hY6, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- `mkJ 1 4`, `j = 3` tilt term: `cr36 (Y1 - Y6) (Y2 - Y1) (Y3 - Y4) = p - a`. -/
theorem cr_tilt14 (H : Facts Y s t) :
    cr36 (Y 1 - Y 6) (Y 2 - Y 1) (Y 3 - Y 4) = Y 3 0 - Y 4 0 := by
  simp only [cr36, Pi.sub_apply, H.hY1, H.hY2, H.hY6, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

end lits

/-- `ClassALits` with `Dcls <= 0` in place of `Dcls < 0`. -/
theorem classALits_le {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (h0 : 0 < ⟪F.N 0, x 3 - x 6⟫) (hD : Dcls x ≤ 0)
    (hL : 0 ≤ LamD (Yf x)) : ClassALits (Yf x) := by
  have H : Facts (Yf x) s t := C.facts
  have hr1 : Yf x 3 2 < 1 := (facA_iff F).1 h0
  have hnD : Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) ≤ 0 := by
    rwa [Dcls_eq H] at hD
  have hg : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 - 1) < 0 := by
    have := C.hg; rwa [Minimality.SeamRoute3.gdet_eq F C.hs C.ht C.hx3] at this
  have hq1 := C.hq1
  have k4 := k4_pos H hq1 hL
  have k5 := h5_pos H hq1 hr1
  have kc := hc_pos H hq1 hr1
  exact
    { hXi := hXi_of H hq1
      hLam := hLam_of H hL
      hOm1 := hOm1_of H hq1 hL
      hDel := hDel_of H hq1 hr1 hg
      h4 := by linarith
      h5 := by linarith
      hc := by linarith
      hN := hN_of H hg
      pA0 := pA0_of H
      pAj0 := pAj0_le H hr1 hnD
      pB0 := pB0_of H
      pBj1 := pBj1_le H C.hA4 hr1 hnD
      pBj3 := pBj3_of H hq1 hL }

/-! ### 3. The depth facts of `u0 = x3 - x6` forced by `¬ IsRupert` (class-A rows, `Dcls <= 0`) -/

theorem depths_of_not_rupert {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (h0 : 0 < ⟪F.N 0, x 3 - x 6⟫) (hD : Dcls x ≤ 0)
    (hL : 0 ≤ LamD (Yf x)) (hnot : ¬ IsRupert (Finset.univ.image x)) :
    0 < ⟪x 2 - x 0, x 3 - x 6⟫ ∧ 0 ≤ ⟪x 0 - x 1, x 3 - x 6⟫ ∧ 0 < ⟪x 3 - x 2, x 3 - x 6⟫ := by
  have L := classALits_le C h0 hD hL
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := C.facts
  have hr1 : Yf x 3 2 < 1 := (facA_iff F).1 h0
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32, C.hq1]
  have hWDG := hWDG_of H L
  have hd5 := hd5_of C hr1
  have hwB : wBv (Yf x) ≠ 0 := fun h => by
    have := congrFun h 0
    simp [wBv] at this; linarith [H.p30]
  have hu0 : Yf x 3 - Yf x 6 ≠ 0 := fun h => by
    have := congrFun h 0
    simp [H.hY6] at this; linarith [H.p30]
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
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_u hE, dot_symm (Gm x) hGs]; exact T02
  · rw [inner_u hE, dot_symm (Gm x) hGs]; exact r5
  · rw [inner_u hE]; exact T23

/-! ### 4. The cover `{mkJ 4 2, mkJ 1 4, mkJ 3 1}` on `z0 < z2`, `z1 < z2`, `z2 < z3`, `z0 < z4` -/

/-- `mkJ 3 1` on `cI60 = (0,1,2,3,4)`: corner 1, `{0, 4}` below, `{2, 3}` above. -/
theorem shape31 : InstShape (TailK1cClose.mkJ 3 1) 1 ({0, 4} : Finset (Fin 7)) ({2, 3} : Finset (Fin 7)) := by
  have hv : ((TailK1cClose.mkJ 3 1).a - (TailK1cClose.mkJ 3 1).b).val = 2 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem lf31 (z : Fin 7 → ℝ) (h0 : z 0 < z 1) (h4 : z 4 < z 1) (h2 : z 1 < z 2) (h3 : z 1 < z 3) :
    DepthSepZ (fun i => z (cI60 i)) (3 : ZMod 5) 1 :=
  depthSepZ_of_shape (TailK1cClose.mkJ 3 1) shape31 z
    (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> linarith)
    (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> linarith)

theorem lf14 (z : Fin 7 → ℝ) (h0 : z 0 < z 4) (h1 : z 1 < z 4) (h2 : z 4 < z 2) (h3 : z 4 < z 3) :
    DepthSepZ (fun i => z (cI60 i)) (1 : ZMod 5) 4 :=
  depthSepZ_of_shape (TailK1cClose.mkJ 1 4) shapeI4 z
    (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> linarith)
    (fun i hi => by simp at hi; rcases hi with rfl | rfl <;> linarith)

theorem core_R0 (z : Fin 7 → ℝ) (h02 : z 0 < z 2) (h12 : z 1 < z 2) (h23 : z 2 < z 3)
    (h04 : z 0 < z 4) (hne : ∀ i j : Fin 7, i ≠ j → z i ≠ z j) :
    ∃ I ∈ ({TailK1cClose.mkJ 4 2, TailK1cClose.mkJ 1 4, TailK1cClose.mkJ 3 1} :
      Set (EdgeInst 9 7 s0x_S24)), DepthSepZ (fun i => z (I.c i)) I.a I.b := by
  rcases lt_or_gt_of_ne (hne 2 4 (by decide)) with h24 | h24
  · exact ⟨TailK1cClose.mkJ 4 2, by simp, lf420 z h02 h12 h23 h24⟩
  rcases lt_or_gt_of_ne (hne 1 4 (by decide)) with h14 | h14
  · exact ⟨TailK1cClose.mkJ 1 4, by simp, lf14 z h04 h14 h24 (by linarith)⟩
  · exact ⟨TailK1cClose.mkJ 3 1, by simp, lf31 z (by linarith) h14 h12 (by linarith)⟩

theorem hcov_R0 {x : Fin 7 → ℝ³} (u : ℝ³)
    (f02 : 0 < ⟪x 2 - x 0, u⟫) (f12 : 0 < ⟪x 2 - x 1, u⟫) (f23 : 0 < ⟪x 3 - x 2, u⟫)
    (f04 : 0 < ⟪x 4 - x 0, u⟫) :
    ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ ({TailK1cClose.mkJ 4 2, TailK1cClose.mkJ 1 4, TailK1cClose.mkJ 3 1} :
        Set (EdgeInst 9 7 s0x_S24)), DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g : ∀ a b, 0 < ⟪x b - x a, u⟫ → ⟪x a, w⟫ < ⟪x b, w⟫ := fun a b h => by
    have := hw a b h; rw [inner_sub_left] at this; linarith
  exact core_R0 (fun v => ⟪x v, w⟫) (g _ _ f02) (g _ _ f12) (g _ _ f23) (g _ _ f04)
    (fun i j hij h => hne i j hij (by
      have h' : ⟪x i, w⟫ = ⟪x j, w⟫ := h
      rw [inner_sub_left, h']; simp))

/-! ### 5. The R0 closer off the wedge (`z0 < z4` at `u0`) -/

/-- **R0 closer** at the edge view `u0 = x3 - x6`: on `Dcls = 0`, `p < a`, given the depth facts
`z0 < z2`, `z1 < z2`, `z2 < z3` (forced by not Rupert, `depths_of_not_rupert`) and `z0 < z4`.
Instance: R0 shape `s1_2490124` (w545, `Dcls = 0` exactly, `p = 0.683 < a = 1.074`) at `G = I`:
`z4 - z0 = 0.129`, `z2 - z0 = 0.601`, `z3 - z2 = 0.770`, `z1 - z0 = -0.683`. -/
theorem isRupert_R0_close {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (h0 : 0 < ⟪F.N 0, x 3 - x 6⟫) (hD : Dcls x = 0)
    (hL : 0 ≤ LamD (Yf x)) (hp : Yf x 3 0 < Yf x 4 0)
    (f02 : 0 < ⟪x 2 - x 0, x 3 - x 6⟫) (f12 : 0 < ⟪x 2 - x 1, x 3 - x 6⟫)
    (f23 : 0 < ⟪x 3 - x 2, x 3 - x 6⟫) (f04 : 0 < ⟪x 4 - x 0, x 3 - x 6⟫) :
    IsRupert (Finset.univ.image x) := by
  have L := classALits_le C h0 hD.le hL
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := C.facts
  have hx := EdgeViewLink.inj_of_fac24 F
  have hr1 : Yf x 3 2 < 1 := (facA_iff F).1 h0
  have hc2 := hf2_of_r C hr1
  have hD0 : Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) = 0 := by
    rwa [Dcls_eq H] at hD
  have hA4 : 0 < Yf x 4 0 + Yf x 4 2 - 1 := by linarith [C.hA4]
  -- literals
  have pA0 := L.pA0
  have pAj0 := L.pAj0
  have cD := cr_Dcls H
  have cT31 := cr_tilt31 H
  have c14 := cr_14d0 H
  have c14j0 := cr_14j0 H
  have c14j3 := cr_14j3 H
  have cT14 := cr_tilt14 H
  have d14 : 0 < Yf x 4 0 * (1 - Yf x 3 2) + Yf x 4 2 * Yf x 3 0 := by
    nlinarith [mul_pos H.p40 (sub_pos.2 hr1), mul_pos H.p42 H.p30]
  have j14 : (1 - Yf x 4 0) * (1 - Yf x 3 2) - Yf x 4 2 * Yf x 3 0 < 0 := by
    have k : Yf x 4 0 * ((1 - Yf x 4 0) * (1 - Yf x 3 2) - Yf x 4 2 * Yf x 3 0) =
        Yf x 3 0 * (1 - (Yf x 4 0 + Yf x 4 2)) + (1 - Yf x 4 0) * (Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2)) := by
      ring
    rw [hD0, mul_zero, add_zero] at k
    have : Yf x 4 0 * ((1 - Yf x 4 0) * (1 - Yf x 3 2) - Yf x 4 2 * Yf x 3 0) < 0 := by
      rw [k]; nlinarith [mul_pos H.p30 hA4]
    exact neg_of_mul_neg_right this H.p40.le
  refine close36' F hx h0 hc2
    ({TailK1cClose.mkJ 4 2, TailK1cClose.mkJ 1 4, TailK1cClose.mkJ 3 1} : Set (EdgeInst 9 7 s0x_S24))
    (Set.toFinite _) ?_ ?_ (hcov_R0 (x := x) (x 3 - x 6) f02 f12 f23 f04)
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · -- mkJ 4 2: strict at u0 (as in class A)
      refine parPairFO_of_parPairAt (pp36_gen hE 4 2 ?_ ?_) _
      · show 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 2 - Yf x 4)
        exact L.pB0
      · have pB0 := L.pB0
        intro j hj
        rcases zc5_36 j with rfl | rfl | rfl | rfl | rfl
        · show cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 0 - Yf x 2) < 0
          simp only [cr36, Pi.sub_apply] at pB0 ⊢
          linarith
        · exact L.pBj1
        · exact absurd rfl hj
        · exact L.pBj3
        · show cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 4 - Yf x 2) < 0
          simp only [cr36, Pi.sub_apply] at pB0 ⊢
          linarith
    · -- mkJ 1 4: edge 1-2 vs vertex 4; vertex 3 ties at u0, broken by the tilt (p < a)
      refine pp36_fo hE 1 4 ?_ ?_
      · show 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 4 - Yf x 1)
        rw [c14]; exact d14
      · intro j hj
        rcases zc5_36 j with rfl | rfl | rfl | rfl | rfl
        · left
          show cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 0 - Yf x 4) < 0
          rw [c14j0]; exact j14
        · left
          show cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 1 - Yf x 4) < 0
          simp only [cr36, Pi.sub_apply] at c14 ⊢
          linarith
        · left
          show cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 2 - Yf x 4) < 0
          simp only [cr36, Pi.sub_apply] at c14 ⊢
          linarith
        · right
          show cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 3 - Yf x 4) = 0 ∧
            cr36 (Yf x 1 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 3 - Yf x 4) *
              cr36 (Yf x 3 - Yf x 6) (Yf x 2 - Yf x 1) (Yf x 4 - Yf x 1) < 0
          refine ⟨by rw [c14j3, hD0]; ring, ?_⟩
          rw [cT14, c14]
          exact mul_neg_of_neg_of_pos (by linarith) d14
        · exact absurd rfl hj
    · -- mkJ 3 1: edge 3-4 vs vertex 1; vertex 2 ties at u0, broken by the tilt (p < a)
      have d31 : 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 1 - Yf x 3) := by
        simp only [cr36, Pi.sub_apply] at pA0 cD ⊢
        linarith
      refine pp36_fo hE 3 1 ?_ ?_
      · exact d31
      · intro j hj
        rcases zc5_36 j with rfl | rfl | rfl | rfl | rfl
        · left
          show cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 1) < 0
          simp only [cr36, Pi.sub_apply] at pAj0 cD ⊢
          linarith
        · exact absurd rfl hj
        · right
          show cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 2 - Yf x 1) = 0 ∧
            cr36 (Yf x 1 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 2 - Yf x 1) *
              cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 1 - Yf x 3) < 0
          refine ⟨?_, ?_⟩
          · simp only [cr36, Pi.sub_apply] at cD ⊢
            linarith
          · rw [cT31]
            exact mul_neg_of_neg_of_pos (by linarith) d31
        · left
          show cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 3 - Yf x 1) < 0
          simp only [cr36, Pi.sub_apply] at d31 ⊢
          linarith
        · left
          show cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 1) < 0
          simp only [cr36, Pi.sub_apply] at d31 ⊢
          linarith

/-! ### 6. The named wedge and the reduction of R0 to it -/

/-- **R0 wedge** (open): the R0 hypotheses, not Rupert, and the closed depth wedge
`z1 <= z0`, `z4 <= z0`, `z0 < z2 < z3` at `u0 = x3 - x6` are contradictory.
Satisfiability (coordinate and Gram part; `¬ IsRupert` itself is not certified): R0 shape
`s1_2882770` of w545 (exact rationals, `Dcls = 0` exactly, `p = 0.4904 < a = 1.0276`, `r = 0.878 < 1`) at
`G = I`: `z4 - z0 = -0.0048`, `z1 - z0 = -0.490`, `z2 - z0 = 0.783`, `z3 - z2 = 0.482`.  The s572
pool-survivor OB1 Grams of all four open R0 shapes (`s1_2882770`, `s1_595473`, `s1_2490124`,
`s1_2078718`) lie in this wedge (`z4 - z0 = -0.013, 0, -0.009, -0.002`). -/
def R0Wedge : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → 0 < ⟪F.N 0, x 3 - x 6⟫ → Dcls x = 0 →
      ¬ CellK2 x → 0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → 0 ≤ Lam2 x →
      ¬ IsRupert (univ.image x) →
      0 ≤ ⟪x 0 - x 1, x 3 - x 6⟫ → 0 ≤ ⟪x 0 - x 4, x 3 - x 6⟫ →
      0 < ⟪x 2 - x 0, x 3 - x 6⟫ → 0 < ⟪x 3 - x 2, x 3 - x 6⟫ → False

theorem tailResidueRZero_of_wedge (h : R0Wedge) : TailResidueRZeroCoreOpen := by
  intro x F s t hdom hT h0 hD hK hL hp hL2
  have C := tailCtx_of hdom hT
  by_contra hnot
  obtain ⟨f02, f01, f23⟩ := depths_of_not_rupert C h0 hD.le hL hnot
  have f12 : 0 < ⟪x 2 - x 1, x 3 - x 6⟫ := by
    have : x 2 - x 1 = (x 2 - x 0) + (x 0 - x 1) := by abel
    rw [this, inner_add_left]; linarith
  by_cases h04 : 0 < ⟪x 4 - x 0, x 3 - x 6⟫
  · exact hnot (isRupert_R0_close C h0 hD hL hp f02 f12 f23 h04)
  · have h40 : 0 ≤ ⟪x 0 - x 4, x 3 - x 6⟫ := by
      have e : x 0 - x 4 = -(x 4 - x 0) := by abel
      rw [e, inner_neg_left]; linarith
    exact h x F s t hdom hT h0 hD hK hL hp hL2 hnot f01 h40 f02 f23

end Minimality.TailR0Wedge
