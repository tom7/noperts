module

public import Minimality.WallEdges
public import Minimality.A47
public import Minimality.GenericCovector
public import Minimality.GenericOrthoFrame
public import Minimality.O38SubC

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.T24.Kenobi Minimality.B17 Minimality.LCCell Minimality.TailK2Close Minimality.T24.Corner
open Minimality.H24K.SAT (OB1)
open Minimality.WallEdges Minimality.A47

namespace Minimality.A54

/-! # Astra A47 + A54 on the N2 wall: glue, the Cover11 rim closers, the wrapper

(1) glue: the `WallEdges` wall data (`Wv`, `lam`, `mm`, `hh`, `F5`, `L5`, `F4`, `K4`, `L4`, `dlt`, `chi`)
are A47's abstract `W, λ, m, h, F5, L5, F4, K4, L4, δ, χ`; `θ = χ/D`, `J0 = A2 - θE`, `T(y) = W - y J0`.
(2) `cover11_or`: on the wall, `LexAny ∨ FacetCellF ∨ Cover11` (A54 sec. 1a closers at generic `y`, sec. 1b
passage to the exact Cover11).
(4) `wallN2Edges_of`: the residues (a) `y* < p` and (b) `Residue12` (with the full Cover11) imply
`WallN2Edges`. -/

/-! ## (1) glue -/

noncomputable def DD (x : Fin 7 → ℝ³) : ℝ := ⟪x 6 - x 2, x 6 - x 2⟫
noncomputable def th (x : Fin 7 → ℝ³) : ℝ := chi x / DD x
noncomputable def Jv (x : Fin 7 → ℝ³) : ℝ³ := sJ (x 0 - x 2) (x 6 - x 2) (th x)
noncomputable def PP (x : Fin 7 → ℝ³) : ℝ := ⟪Jv x, Jv x⟫
noncomputable def QQ (x : Fin 7 → ℝ³) : ℝ := ⟪WallEdges.Wv x, WallEdges.Wv x⟫
/-- the sweep `T(y) = W - y J0` -/
noncomputable def Tv (x : Fin 7 → ℝ³) (y : ℝ) : ℝ³ := sT (WallEdges.Wv x) (x 0 - x 2) (x 6 - x 2) (th x) y
noncomputable def D5 (x : Fin 7 → ℝ³) : ℝ := L5 x / F5 x
noncomputable def D4 (x : Fin 7 → ℝ³) : ℝ := L4 x / F4 x
noncomputable def e5 (x : Fin 7 → ℝ³) : ℝ := th x - lam x / D5 x
noncomputable def e4 (x : Fin 7 → ℝ³) : ℝ := (1 - th x) - ((1 - lam x) + K4 x / F4 x) / D4 x
noncomputable def C5 (x : Fin 7 → ℝ³) (y : ℝ) : ℝ := lam x - y * e5 x
noncomputable def C4 (x : Fin 7 → ℝ³) (y : ℝ) : ℝ := (1 - lam x) - y * e4 x
noncomputable def G5 (x : Fin 7 → ℝ³) (y : ℝ) : ℝ := (QQ x - D5 x * dlt x) - y * (D5 x * PP x - dlt x)
noncomputable def G4 (x : Fin 7 → ℝ³) (y : ℝ) : ℝ := (QQ x - D4 x * dlt x) - y * (D4 x * PP x - dlt x)
/-- side 5 bad at `y` (A47 `Bad`): `C5 > 0`, `G5 < 0` -/
def B5 (x : Fin 7 → ℝ³) (y : ℝ) : Prop :=
  Bad (lam x) (e5 x) (QQ x - D5 x * dlt x) (D5 x * PP x - dlt x) y
/-- side 4 bad at `y`: `C4 > 0`, `G4 < 0` -/
def B4 (x : Fin 7 → ℝ³) (y : ℝ) : Prop :=
  Bad (1 - lam x) (e4 x) (QQ x - D4 x * dlt x) (D4 x * PP x - dlt x) y
/-- `p` (the coordinate of `x3` on `A = x0 - x1`; facet 5 changes sign at `y = p`) -/
noncomputable def pp (x : Fin 7 → ℝ³) : ℝ := oblX0 x 3

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}

noncomputable def s3 (F : S0xFac 9 s0x_S24 x) : ℝ := ⟪F.N 3, Jv x⟫
/-- `y* = n3(W) / n3(J0)` -/
noncomputable def ys (F : S0xFac 9 s0x_S24 x) : ℝ := ⟪F.N 3, WallEdges.Wv x⟫ / s3 F

theorem gram (F : S0xFac 9 s0x_S24 x) :
    Gram (WallEdges.Wv x) (x 6 - x 2) (x 0 - x 2) (QQ x) (DD x) (dlt x) (chi x) (th x) where
  hW := rfl
  hE := rfl
  hWE := hWE F
  hAW := haW x
  hAE := by unfold chi; exact real_inner_comm _ _
  hθ := by unfold th; exact div_mul_cancel₀ _ (D_pos F).ne'

/-- The wall data used by the sweep (all on the `WallN2Edges` leaf; `hψ` is A47's `ψ > 0`). -/
structure WD (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop where
  H : WallH x F
  hδ : 0 ≤ dlt x
  hχ : 0 < chi x
  hψ : chi x < DD x
  g5 : ⟪x 5, Tie236.Vv x⟫ < ⟪x 2, Tie236.Vv x⟫
  g4 : ⟪x 4, Tie236.Vv x⟫ < ⟪x 2, Tie236.Vv x⟫
  hst : ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)

theorem th_pos (W : WD x F) : 0 < th x := div_pos W.hχ (D_pos F)
theorem th_lt (W : WD x F) : th x < 1 := (div_lt_one (D_pos F)).2 W.hψ

theorem nT (t : Fin 9) (y : ℝ) : ⟪F.N t, Tv x y⟫ =
    ⟪F.N t, WallEdges.Wv x⟫ - y * (⟪F.N t, x 0 - x 2⟫ - th x * ⟪F.N t, x 6 - x 2⟫) := sT_inner _ _

/-! ### facet values along the sweep (A54 (4)) -/

theorem f0 (W : WD x F) {y : ℝ} (hy : 0 < y) : ⟪F.N 0, Tv x y⟫ < 0 := by
  rw [nT, F.inner_sub 0 0 2, F.zero 0 0 (by decide), F.zero 0 2 (by decide)]
  have := nW0 F W.H.hS
  nlinarith [mul_pos hy (mul_pos (th_pos W) (neg_pos.2 (nE0 F)))]

theorem f1 (W : WD x F) {y : ℝ} (hy : 0 < y) : ⟪F.N 1, Tv x y⟫ < 0 := by
  rw [nT, F.inner_sub 1 0 2, F.inner_sub 1 6 2, F.zero 1 0 (by decide), F.zero 1 6 (by decide)]
  have := nW1 F W.H.hS
  nlinarith [mul_pos hy (mul_pos (sub_pos.2 (th_lt W)) (neg_pos.2 (F.neg 1 2 (by decide))))]

theorem f2 (W : WD x F) {y : ℝ} (hy : 0 < y) : ⟪F.N 2, Tv x y⟫ < 0 := by
  rw [nT, nW2 F W.H.h2, n2_a2 F]
  nlinarith [mul_pos hy (mul_pos (th_pos W) (neg_pos.2 (Tie236.n2_E F)))]

theorem f4 (W : WD x F) {y : ℝ} (hy : 0 < y) : ⟪F.N 4, Tv x y⟫ < 0 := by
  rw [nT, F.inner_sub 4 0 2, F.inner_sub 4 6 2, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
  have := nW4_le F W.H.h4
  nlinarith [mul_pos hy (mul_pos (sub_pos.2 (th_lt W)) (neg_pos.2 (F.neg 4 2 (by decide))))]

theorem f7 {y : ℝ} (hy : 0 < y) : 0 < ⟪F.N 7, Tv x y⟫ := by
  rw [nT, nW7 F, Tie236.n7_E F, F.inner_sub 7 0 2, F.zero 7 2 (by decide)]
  nlinarith [mul_pos hy (neg_pos.2 (F.neg 7 0 (by decide)))]

theorem f5 (F : S0xFac 9 s0x_S24 x) (y : ℝ) : ⟪F.N 5, Tv x y⟫ = (pp x - y) * F.f 5 (x 0) := by
  have hW : ⟪F.N 5, WallEdges.Wv x⟫ = oblX0 x 3 * F.f 5 (x 0) := by
    rw [Wv_rep F]
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub, F.zero 5 1 (by decide),
      F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
    ring
  rw [nT, hW, F.inner_sub 5 0 2, F.zero 5 2 (by decide), nE5 F]; unfold pp; ring

theorem s3_pos (W : WD x F) : 0 < s3 F := by
  unfold s3 Jv sJ
  rw [inner_sub_right, real_inner_smul_right, F.inner_sub 3 0 2, F.inner_sub 3 6 2, F.zero 3 0 (by decide)]
  have a := F.neg 3 2 (by decide)
  have b := F.neg 3 6 (by decide)
  nlinarith [mul_pos (sub_pos.2 (th_lt W)) (neg_pos.2 a), mul_pos (th_pos W) (neg_pos.2 b)]

theorem ys_pos (W : WD x F) : 0 < ys F := div_pos (nW3 F W.H.hS) (s3_pos W)

theorem f3 (W : WD x F) (y : ℝ) : ⟪F.N 3, Tv x y⟫ = s3 F * (ys F - y) := by
  have hs := (s3_pos W).ne'
  have e : ⟪F.N 3, Tv x y⟫ = ⟪F.N 3, WallEdges.Wv x⟫ - y * s3 F := by
    unfold Tv sT s3 Jv; rw [inner_sub_right, real_inner_smul_right]
  rw [e]; unfold ys; field_simp

theorem f6 (W : WD x F) (y : ℝ) : ⟪F.N 6, Tv x y⟫ = (-⟪F.N 6, x 6 - x 2⟫) * C5 x y := by
  have hhp := W.H.hhp
  have h5 : ⟪F.N 6, F5 x • WallEdges.Wv x + L5 x • (x 0 - x 2)⟫ = 0 := by
    rw [← id3 F hhp W.H.hwall, F.inner_sub 6 5 2, F.zero 6 5 (by decide), F.zero 6 2 (by decide)]; ring
  have hW : ⟪F.N 6, WallEdges.Wv x⟫ = lam x * (1 - (1 + ⟪F.N 6, x 6 - x 2⟫)) := by
    rw [nW_eq F 6, nU6 F]; ring
  have hE : ⟪F.N 6, x 6 - x 2⟫ = -(1 - (1 + ⟪F.N 6, x 6 - x 2⟫)) := by ring
  have := n6_T (W := WallEdges.Wv x) (E := x 6 - x 2) (A2 := x 0 - x 2) (θ := th x) (F.N 6)
    (L5_pos F hhp W.H.hwall).ne' h5 hW hE y
  unfold Tv; rw [this]; unfold C5 e5 D5; ring

theorem f8 (W : WD x F) (y : ℝ) : ⟪F.N 8, Tv x y⟫ = ⟪F.N 8, x 6 - x 2⟫ * C4 x y := by
  have hO := W.H.hO
  have hR := W.H.hR
  have h4 : ⟪F.N 8, F4 x • WallEdges.Wv x + K4 x • (x 6 - x 2) + L4 x • ((x 0 - x 2) - (x 6 - x 2))⟫ = 0 := by
    rw [show (x 0 - x 2) - (x 6 - x 2) = x 0 - x 6 by abel, ← id4 F hO hR, F.inner_sub 8 4 6,
      F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring
  have hW : ⟪F.N 8, WallEdges.Wv x⟫ = (1 - lam x) * (1 - (1 - ⟪F.N 8, x 6 - x 2⟫)) := by
    rw [nW_eq F 8, F.inner_sub 8 3 2, F.inner_sub 8 6 2, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]
    ring
  have hE : ⟪F.N 8, x 6 - x 2⟫ = 1 - (1 - ⟪F.N 8, x 6 - x 2⟫) := by ring
  have := n8_T (W := WallEdges.Wv x) (E := x 6 - x 2) (A2 := x 0 - x 2) (θ := th x) (F.N 8)
    (F4_pos F hO hR W.H.hC).ne' (L4_pos F hO hR).ne' h4 hW hE y
  unfold Tv; rw [this]; unfold C4 e4 D4; ring

private theorem n3p (W : WD x F) {y : ℝ} (h : y < ys F) : 0 < ⟪F.N 3, Tv x y⟫ := by
  rw [f3 W]; exact mul_pos (s3_pos W) (by linarith)
private theorem n3m (W : WD x F) {y : ℝ} (h : ys F < y) : ⟪F.N 3, Tv x y⟫ < 0 := by
  rw [f3 W]; exact mul_neg_of_pos_of_neg (s3_pos W) (by linarith)
private theorem n5m {y : ℝ} (h : y < pp x) : ⟪F.N 5, Tv x y⟫ < 0 := by
  rw [f5]; exact mul_neg_of_pos_of_neg (by linarith) (F.neg 5 0 (by decide))
private theorem n5p {y : ℝ} (h : pp x < y) : 0 < ⟪F.N 5, Tv x y⟫ := by
  rw [f5]; exact mul_pos_of_neg_of_neg (by linarith) (F.neg 5 0 (by decide))
private theorem n6p (W : WD x F) {y : ℝ} (h : 0 < C5 x y) : 0 < ⟪F.N 6, Tv x y⟫ := by
  rw [f6 W]; exact mul_pos (neg_pos.2 (nE6 F)) h
private theorem n6m (W : WD x F) {y : ℝ} (h : C5 x y < 0) : ⟪F.N 6, Tv x y⟫ < 0 := by
  rw [f6 W]; exact mul_neg_of_pos_of_neg (neg_pos.2 (nE6 F)) h
private theorem n8p (W : WD x F) {y : ℝ} (h : 0 < C4 x y) : 0 < ⟪F.N 8, Tv x y⟫ := by
  rw [f8 W]; exact mul_pos (nE8 F) h
private theorem n8m (W : WD x F) {y : ℝ} (h : C4 x y < 0) : ⟪F.N 8, Tv x y⟫ < 0 := by
  rw [f8 W]; exact mul_neg_of_pos_of_neg (nE8 F) h

/-! ### depths along the sweep -/

private theorem d26 (F : S0xFac 9 s0x_S24 x) (y : ℝ) : ⟪x 2, Tv x y⟫ = ⟪x 6, Tv x y⟫ := by
  have h : ⟪x 6 - x 2, Tv x y⟫ = 0 := by rw [real_inner_comm]; exact (gram F).T_E y
  rw [inner_sub_left] at h; linarith

private theorem d02 (F : S0xFac 9 s0x_S24 x) (y : ℝ) : ⟪x 2, Tv x y⟫ - ⟪x 0, Tv x y⟫ = dlt x + y * PP x := by
  have := (gram F).A_T y
  rw [inner_sub_left] at this; unfold PP Jv Tv; linarith

private theorem d23 (F : S0xFac 9 s0x_S24 x) (y : ℝ) : ⟪x 3, Tv x y⟫ - ⟪x 2, Tv x y⟫ = QQ x + y * dlt x := by
  have h2 : ⟪x 6 - x 2, Tv x y⟫ = 0 := by rw [real_inner_comm]; exact (gram F).T_E y
  have e : x 3 - x 2 = WallEdges.Wv x + lam x • (x 6 - x 2) := by unfold WallEdges.Wv; module
  rw [← inner_sub_left, e, inner_add_left, real_inner_smul_left, h2, mul_zero, add_zero]
  exact (gram F).W_T y

private theorem d25 (W : WD x F) (y : ℝ) : ⟪x 5, Tv x y⟫ - ⟪x 2, Tv x y⟫ = F5 x * G5 x y := by
  rw [← inner_sub_left, id3 F W.H.hhp W.H.hwall]
  have := (gram F).z5 (F5_pos F W.H.hhp).ne' (L := L5 x) y
  unfold Tv; rw [this]; unfold G5 D5 PP Jv; ring

private theorem d64 (W : WD x F) (y : ℝ) : ⟪x 4, Tv x y⟫ - ⟪x 6, Tv x y⟫ = F4 x * G4 x y := by
  rw [← inner_sub_left, id4 F W.H.hO W.H.hR, show x 0 - x 6 = (x 0 - x 2) - (x 6 - x 2) by abel]
  have := (gram F).z4 (F4_pos F W.H.hO W.H.hR W.H.hC).ne' (K := K4 x) (L := L4 x) y
  unfold Tv; rw [this]; unfold G4 D4 PP Jv; ring

theorem PP_nonneg : 0 ≤ PP x := real_inner_self_nonneg

private theorem lt05 (W : WD x F) {y : ℝ} (hy : 0 ≤ y) : ⟪x 0, Tv x y⟫ < ⟪x 5, Tv x y⟫ := by
  have a := d25 W y
  have b := d02 F y
  have hF := F5_pos F W.H.hhp
  have hB := B5_pos F W.H.hS W.H.hhp W.H.hwall
  have hQ := W.H.Qp
  have e : F5 x * G5 x y = F5 x * QQ x + y * F5 x * dlt x - L5 x * (dlt x + y * PP x) := by
    unfold G5 D5; field_simp; ring
  unfold QQ at e
  nlinarith [mul_pos hF hQ, mul_nonneg (mul_nonneg hy hF.le) W.hδ,
    mul_nonneg hB.le (add_nonneg W.hδ (mul_nonneg hy (PP_nonneg (x := x))))]

private theorem le02 (W : WD x F) {y : ℝ} (hy : 0 ≤ y) : ⟪x 0, Tv x y⟫ ≤ ⟪x 2, Tv x y⟫ := by
  have := d02 F y
  nlinarith [W.hδ, mul_nonneg hy (PP_nonneg (x := x))]

private theorem lt23 (W : WD x F) {y : ℝ} (hy : 0 ≤ y) : ⟪x 2, Tv x y⟫ < ⟪x 3, Tv x y⟫ := by
  have := d23 F y
  have := W.H.Qp
  unfold QQ at *
  nlinarith [mul_nonneg hy W.hδ]

private theorem lt63 (W : WD x F) {y : ℝ} (hy : 0 ≤ y) : ⟪x 6, Tv x y⟫ < ⟪x 3, Tv x y⟫ := by
  rw [← d26 F]; exact lt23 W hy

private theorem lt52 (W : WD x F) {y : ℝ} (h : G5 x y < 0) : ⟪x 5, Tv x y⟫ < ⟪x 2, Tv x y⟫ := by
  have := d25 W y; nlinarith [mul_neg_of_pos_of_neg (F5_pos F W.H.hhp) h]
private theorem lt25 (W : WD x F) {y : ℝ} (h : 0 < G5 x y) : ⟪x 2, Tv x y⟫ < ⟪x 5, Tv x y⟫ := by
  have := d25 W y; nlinarith [mul_pos (F5_pos F W.H.hhp) h]
private theorem lt46 (W : WD x F) {y : ℝ} (h : G4 x y < 0) : ⟪x 4, Tv x y⟫ < ⟪x 6, Tv x y⟫ := by
  have := d64 W y; nlinarith [mul_neg_of_pos_of_neg (F4_pos F W.H.hO W.H.hR W.H.hC) h]
private theorem lt64 (W : WD x F) {y : ℝ} (h : 0 < G4 x y) : ⟪x 6, Tv x y⟫ < ⟪x 4, Tv x y⟫ := by
  have := d64 W y; nlinarith [mul_pos (F4_pos F W.H.hO W.H.hR W.H.hC) h]

/-- OB1 + Cauchy-Schwarz: `D (B·A2) - χ (B·E) <= 0` (A54: `-B·J0 > 0`, here `>= 0` suffices). -/
private theorem bj_le (A B C : ℝ³) (ha : ⟪A, B⟫ ≤ 0) (hb : ⟪A, C⟫ ≤ 0) (hc : ⟪B, C⟫ ≤ 0) :
    ⟪C - B, C - B⟫ * ⟪B, A - B⟫ - ⟪C - B, A - B⟫ * ⟪B, C - B⟫ ≤ 0 := by
  have h1 : ⟪B, A⟫ = ⟪A, B⟫ := real_inner_comm _ _
  have h2 : ⟪C, A⟫ = ⟪A, C⟫ := real_inner_comm _ _
  have h3 : ⟪C, B⟫ = ⟪B, C⟫ := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right, h1, h2, h3]
  have cs := real_inner_mul_inner_self_le B C
  have hY : 0 ≤ ⟪C, C⟫ := real_inner_self_nonneg
  have hX : 0 ≤ ⟪B, B⟫ := real_inner_self_nonneg
  nlinarith [mul_nonneg (neg_nonneg.2 ha) (sub_nonneg.2 (hc.trans hY)),
    mul_nonneg (neg_nonneg.2 hb) (sub_nonneg.2 (hc.trans hX))]

theorem lt12 (W : WD x F) {y : ℝ} (hy : 0 ≤ y) : ⟪x 1, Tv x y⟫ < ⟪x 2, Tv x y⟫ := by
  have hp : 0 < oblX0 x 3 := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hm := mm_pos F W.H.hO W.H.hR
  have hhh := W.H.hhp
  have hBW : ⟪x 2 - x 1, WallEdges.Wv x⟫ * (oblX0 x 3 + mm x + hh x) = QQ x + oblX0 x 3 * dlt x := by
    have e1 : QQ x = ⟪oblX0 x 3 • (x 0 - x 1) + mm x • (x 2 - x 1) + hh x • (x 6 - x 1), WallEdges.Wv x⟫ := by
      rw [← Wv_rep F]; rfl
    rw [e1, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, show x 0 - x 1 = (x 0 - x 2) + (x 2 - x 1) by abel,
      show x 6 - x 1 = (x 6 - x 2) + (x 2 - x 1) by abel, inner_add_left, inner_add_left, haW x, hWE' F]
    ring
  have hBW' : 0 < ⟪x 2 - x 1, WallEdges.Wv x⟫ := by
    by_contra hc; push Not at hc
    have := W.H.Qp
    unfold QQ at hBW
    nlinarith [mul_le_mul_of_nonneg_right hc (show (0:ℝ) ≤ oblX0 x 3 + mm x + hh x by linarith),
      mul_nonneg hp.le W.hδ]
  have hBJ : ⟪x 2 - x 1, Jv x⟫ ≤ 0 := by
    have key := bj_le (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) W.H.hO.1 W.H.hO.2.1 W.H.hO.2.2
    rw [show (x 6 - x 1) - (x 2 - x 1) = x 6 - x 2 by abel,
      show (x 0 - x 1) - (x 2 - x 1) = x 0 - x 2 by abel] at key
    have hD := D_pos F
    have e : ⟪x 2 - x 1, Jv x⟫ = ⟪x 2 - x 1, x 0 - x 2⟫ - th x * ⟪x 2 - x 1, x 6 - x 2⟫ := by
      unfold Jv sJ; rw [inner_sub_right, real_inner_smul_right]
    have e2 : DD x * ⟪x 2 - x 1, Jv x⟫ = DD x * ⟪x 2 - x 1, x 0 - x 2⟫ - chi x * ⟪x 2 - x 1, x 6 - x 2⟫ := by
      rw [e, ← (gram F).hθ]; ring
    unfold DD chi at e2
    by_contra hc; push Not at hc
    nlinarith [mul_pos hD hc]
  have e : ⟪x 2, Tv x y⟫ - ⟪x 1, Tv x y⟫ = ⟪x 2 - x 1, WallEdges.Wv x⟫ - y * ⟪x 2 - x 1, Jv x⟫ := by
    rw [← inner_sub_left]; unfold Tv sT Jv; rw [inner_sub_right, real_inner_smul_right]
  nlinarith [mul_nonneg hy (neg_nonneg.2 hBJ)]

private theorem lt16 (W : WD x F) {y : ℝ} (hy : 0 ≤ y) : ⟪x 1, Tv x y⟫ < ⟪x 6, Tv x y⟫ := by
  rw [← d26 F]; exact lt12 W hy

/-- the quad identity `z3 - z0 = s (z4 - z0) + t (z5 - z0)`, `s + t > 1`: 3 is above the lower of 4, 5. -/
private theorem quad (W : WD x F) (y : ℝ) (h4 : ⟪x 0, Tv x y⟫ < ⟪x 4, Tv x y⟫) (h5 : ⟪x 0, Tv x y⟫ < ⟪x 5, Tv x y⟫) :
    (⟪x 4, Tv x y⟫ ≤ ⟪x 5, Tv x y⟫ → ⟪x 4, Tv x y⟫ < ⟪x 3, Tv x y⟫) ∧
    (⟪x 5, Tv x y⟫ ≤ ⟪x 4, Tv x y⟫ → ⟪x 5, Tv x y⟫ < ⟪x 3, Tv x y⟫) := by
  obtain ⟨s, t, hs, ht, hx3⟩ := W.hst
  have hst := Minimality.T24.TailHinge.s_add_t_gt_one F hx3
  have e : ⟪x 3, Tv x y⟫ - ⟪x 0, Tv x y⟫ =
      s * (⟪x 4, Tv x y⟫ - ⟪x 0, Tv x y⟫) + t * (⟪x 5, Tv x y⟫ - ⟪x 0, Tv x y⟫) := by
    rw [← inner_sub_left, hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left,
      inner_sub_left]
  constructor
  · intro h
    nlinarith [mul_le_mul_of_nonneg_left h ht.le, mul_pos hst (sub_pos.2 h4)]
  · intro h
    nlinarith [mul_le_mul_of_nonneg_left h hs.le, mul_pos hst (sub_pos.2 h5)]

private theorem ll26 (F : S0xFac 9 s0x_S24 x) (y : ℝ) (e : ℝ³) : LL x (Tv x y) (x 6 - x 2) e 2 6 := by
  refine ll_of_eq_lt (d26 F y) ?_
  have := D_pos F; rw [inner_sub_left] at this; linarith

private theorem ll62 (F : S0xFac 9 s0x_S24 x) (y : ℝ) (e : ℝ³) : LL x (Tv x y) (x 2 - x 6) e 6 2 := by
  refine ll_of_eq_lt (d26 F y).symm ?_
  have := D_pos F
  have h' : ⟪x 2 - x 6, x 2 - x 6⟫ = ⟪x 6 - x 2, x 6 - x 2⟫ := by
    rw [show x 2 - x 6 = -(x 6 - x 2) by abel, inner_neg_left, inner_neg_right, neg_neg]
  rw [← h', inner_sub_left] at this; linarith

/-! ## (2a) the rim closers of A54 sec. 1a at a generic `y` -/

def cI5m : ZMod 6 → Fin 7 := ![0, 5, 2, 6, 3, 4]
def cI4m : ZMod 6 → Fin 7 := ![0, 4, 6, 2, 3, 5]
def cII4 : ZMod 4 → Fin 7 := ![2, 6, 4, 3]
def cIII0 : ZMod 4 → Fin 7 := ![2, 1, 6, 3]
def cIII4 : ZMod 5 → Fin 7 := ![2, 1, 6, 4, 3]
def cIII5 : ZMod 5 → Fin 7 := ![2, 1, 6, 3, 5]
def cIII45 : ZMod 6 → Fin 7 := ![2, 1, 6, 4, 3, 5]
private theorem cI5m_inj : Function.Injective cI5m := by decide
private theorem cI4m_inj : Function.Injective cI4m := by decide
private theorem cII4_inj : Function.Injective cII4 := by decide
private theorem cIII0_inj : Function.Injective cIII0 := by decide
private theorem cIII4_inj : Function.Injective cIII4 := by decide
private theorem cIII5_inj : Function.Injective cIII5 := by decide
private theorem cIII45_inj : Function.Injective cIII45 := by decide
private theorem cI5m_cyc : S0xCycUD s0x_S24 cI5m {3, 6, 7} {0, 1, 2, 4, 5, 8} := by decide +kernel
private theorem cI4m_cyc : S0xCycUD s0x_S24 cI4m {3, 7, 8} {0, 1, 2, 4, 5, 6} := by decide +kernel
private theorem cII4_cyc : S0xCycUD s0x_S24 cII4 {7, 8} {3, 4, 5, 6} := by decide +kernel
private theorem cIII0_cyc : S0xCycUD s0x_S24 cIII0 {5, 7} {0, 1, 6, 8} := by decide +kernel
private theorem cIII4_cyc : S0xCycUD s0x_S24 cIII4 {5, 7, 8} {0, 1, 3, 4, 6} := by decide +kernel
private theorem cIII5_cyc : S0xCycUD s0x_S24 cIII5 {5, 6, 7} {0, 1, 2, 3, 8} := by decide +kernel
private theorem cIII45_cyc : S0xCycUD s0x_S24 cIII45 {5, 6, 7, 8} {0, 1, 2, 3, 4} := by decide +kernel

section closers
variable (W : WD x F) {y : ℝ}
include W

/-- Regime I, side 5 bad, `C4 > 0`: rim `0-5-2-6-4`, tilt `+E`, `0 < 5 < 2 < 6`. -/
private theorem clI5p (hy : 0 < y) (hp : y < pp x) (h3 : y < ys F) (hc5 : 0 < C5 x y) (hg5 : G5 x y < 0)
    (hc4 : 0 < C4 x y) : Gen.LexAny F := by
  refine gen_closer F Tie236.c5 (by norm_num) Tie236.c5_inj _ _ hcycW (Tv x y) (x 6 - x 2) (x 6 - x 2)
    ?_ ?_ [(3, 4), (4, 0), (0, 1)] ?_ (by decide)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_pos (n3p W h3)
    · exact lp_pos (n6p W hc5)
    · exact lp_pos (f7 hy)
    · exact lp_pos (n8p W hc4)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg (f0 W hy)
    · exact lp_neg (f1 W hy)
    · exact lp_neg (f2 W hy)
    · exact lp_neg (f4 W hy)
    · exact lp_neg (n5m hp)
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ll_of_lt (lt05 W hy.le)
    · exact ll_of_lt (lt52 W hg5)
    · exact ll26 F y _

/-- Regime I, side 5 bad, `C4 < 0`: rim `0-5-2-6-3-4`, tilt `+E`, `0 < 5 < 2 < 6 < 3`. -/
private theorem clI5m (hy : 0 < y) (hp : y < pp x) (h3 : y < ys F) (hc5 : 0 < C5 x y) (hg5 : G5 x y < 0)
    (hc4 : C4 x y < 0) : Gen.LexAny F := by
  refine gen_closer F cI5m (by norm_num) cI5m_inj _ _ cI5m_cyc (Tv x y) (x 6 - x 2) (x 6 - x 2)
    ?_ ?_ [(0, 1), (1, 2), (2, 3), (3, 4)] ?_ (by decide)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact lp_pos (n3p W h3)
    · exact lp_pos (n6p W hc5)
    · exact lp_pos (f7 hy)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lp_neg (f0 W hy)
    · exact lp_neg (f1 W hy)
    · exact lp_neg (f2 W hy)
    · exact lp_neg (f4 W hy)
    · exact lp_neg (n5m hp)
    · exact lp_neg (n8m W hc4)
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ll_of_lt (lt05 W hy.le)
    · exact ll_of_lt (lt52 W hg5)
    · exact ll26 F y _
    · exact ll_of_lt (lt63 W hy.le)

/-- Regime I, side 4 bad, `C5 > 0`: rim `0-4-6-2-5`, tilt `-E`, `4 < 6 < 2`, `0 < 5`. -/
private theorem clI4p (hy : 0 < y) (hp : y < pp x) (h3 : y < ys F) (hc4 : 0 < C4 x y) (hg4 : G4 x y < 0)
    (hc5 : 0 < C5 x y) : Gen.LexAny F := by
  refine gen_closer F Tie236.c5 (by norm_num) Tie236.c5_inj _ _ hcycW (Tv x y) (x 2 - x 6) (x 6 - x 2)
    ?_ ?_ [(2, 1), (1, 0), (3, 4)] ?_ (by decide)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_pos (n3p W h3)
    · exact lp_pos (n6p W hc5)
    · exact lp_pos (f7 hy)
    · exact lp_pos (n8p W hc4)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg (f0 W hy)
    · exact lp_neg (f1 W hy)
    · exact lp_neg (f2 W hy)
    · exact lp_neg (f4 W hy)
    · exact lp_neg (n5m hp)
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ll_of_lt (lt46 W hg4)
    · exact ll62 F y _
    · exact ll_of_lt (lt05 W hy.le)

/-- Regime I, side 4 bad, `C5 < 0`: rim `0-4-6-2-3-5`, tilt `-E`, `4 < 6 < 2 < 3`, `0 < 5`. -/
private theorem clI4m (hy : 0 < y) (hp : y < pp x) (h3 : y < ys F) (hc4 : 0 < C4 x y) (hg4 : G4 x y < 0)
    (hc5 : C5 x y < 0) : Gen.LexAny F := by
  refine gen_closer F cI4m (by norm_num) cI4m_inj _ _ cI4m_cyc (Tv x y) (x 2 - x 6) (x 6 - x 2)
    ?_ ?_ [(1, 2), (2, 3), (3, 4), (0, 5)] ?_ (by decide)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact lp_pos (n3p W h3)
    · exact lp_pos (f7 hy)
    · exact lp_pos (n8p W hc4)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lp_neg (f0 W hy)
    · exact lp_neg (f1 W hy)
    · exact lp_neg (f2 W hy)
    · exact lp_neg (f4 W hy)
    · exact lp_neg (n5m hp)
    · exact lp_neg (n6m W hc5)
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ll_of_lt (lt46 W hg4)
    · exact ll62 F y _
    · exact ll_of_lt (lt23 W hy.le)
    · exact ll_of_lt (lt05 W hy.le)

/-- Regime II, `C4 < 0`, `C5 < 0`: facet 7 is isolated (`FacetCellF`). -/
private theorem clII00 (hy : 0 < y) (hp : y < pp x) (hc5 : C5 x y < 0) (hc4 : C4 x y < 0) :
    Minimality.T24.Z0.FacetCellF F := by
  refine ⟨7, Tv x y, f7 hy, ?_⟩
  intro s hs
  have e : Minimality.T24.Z0.nb 7 = {6, 8, 5} := rfl
  rw [e] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact n6m W hc5
  · exact n8m W hc4
  · exact n5m hp

/-- Regime II, `C4 > 0 > C5`, `G4 < 0`: rim `2-6-4-3`, tilt `-E`, `4 < 6 < 2 < 3`. -/
private theorem clII4m (hy : 0 < y) (hp : y < pp x) (h3 : ys F < y) (hc5 : C5 x y < 0) (hc4 : 0 < C4 x y)
    (hg4 : G4 x y < 0) : Gen.LexAny F := by
  refine gen_closer F cII4 (by norm_num) cII4_inj _ _ cII4_cyc (Tv x y) (x 2 - x 6) (x 6 - x 2)
    ?_ ?_ [(2, 1), (1, 0), (0, 3)] ?_ (by decide)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact lp_pos (f7 hy)
    · exact lp_pos (n8p W hc4)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_neg (n3m W h3)
    · exact lp_neg (f4 W hy)
    · exact lp_neg (n5m hp)
    · exact lp_neg (n6m W hc5)
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ll_of_lt (lt46 W hg4)
    · exact ll62 F y _
    · exact ll_of_lt (lt23 W hy.le)

/-- Regime II, `C4 > 0 > C5`, `G4 > 0`: rim `2-6-4-3`, tilt `+E`, `2 < 6 < 4`, `2 < 3`. -/
private theorem clII4p (hy : 0 < y) (hp : y < pp x) (h3 : ys F < y) (hc5 : C5 x y < 0) (hc4 : 0 < C4 x y)
    (hg4 : 0 < G4 x y) : Gen.LexAny F := by
  refine gen_closer F cII4 (by norm_num) cII4_inj _ _ cII4_cyc (Tv x y) (x 6 - x 2) (x 6 - x 2)
    ?_ ?_ [(0, 1), (1, 2), (0, 3)] ?_ (by decide)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact lp_pos (f7 hy)
    · exact lp_pos (n8p W hc4)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_neg (n3m W h3)
    · exact lp_neg (f4 W hy)
    · exact lp_neg (n5m hp)
    · exact lp_neg (n6m W hc5)
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ll26 F y _
    · exact ll_of_lt (lt64 W hg4)
    · exact ll_of_lt (lt23 W hy.le)

/-- Regime II, `C5 > 0 > C4`, `G5 < 0`: rim `2-5-3-6` (`mmShort`), tilt `+E`, `5 < 2 < 6 < 3`. -/
private theorem clII5m (hy : 0 < y) (hp : y < pp x) (h3 : ys F < y) (hc5 : 0 < C5 x y) (hc4 : C4 x y < 0)
    (hg5 : G5 x y < 0) : Gen.LexAny F := by
  refine gen_closer F mmShort (by norm_num) mmShort_inj _ _ mmShort_cyc (Tv x y) (x 6 - x 2) (x 6 - x 2)
    ?_ ?_ [(1, 0), (0, 3), (3, 2)] ?_ (by decide)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact lp_pos (n6p W hc5)
    · exact lp_pos (f7 hy)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_neg (f2 W hy)
    · exact lp_neg (n3m W h3)
    · exact lp_neg (n5m hp)
    · exact lp_neg (n8m W hc4)
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ll_of_lt (lt52 W hg5)
    · exact ll26 F y _
    · exact ll_of_lt (lt63 W hy.le)

/-- Regime II, `C5 > 0 > C4`, `G5 > 0`: rim `2-5-3-6`, tilt `+E`, `2 < 6 < 3`, `2 < 5`. -/
private theorem clII5p (hy : 0 < y) (hp : y < pp x) (h3 : ys F < y) (hc5 : 0 < C5 x y) (hc4 : C4 x y < 0)
    (hg5 : 0 < G5 x y) : Gen.LexAny F := by
  refine gen_closer F mmShort (by norm_num) mmShort_inj _ _ mmShort_cyc (Tv x y) (x 6 - x 2) (x 6 - x 2)
    ?_ ?_ [(0, 1), (0, 3), (3, 2)] ?_ (by decide)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact lp_pos (n6p W hc5)
    · exact lp_pos (f7 hy)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_neg (f2 W hy)
    · exact lp_neg (n3m W h3)
    · exact lp_neg (n5m hp)
    · exact lp_neg (n8m W hc4)
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ll_of_lt (lt25 W hg5)
    · exact ll26 F y _
    · exact ll_of_lt (lt63 W hy.le)

/-- Regime II, both retained, `G5 < 0 < G4`: rim `2-5-3-4-6` (`mmLong`), tilt `+E`, `5 < 2 < 6 < 4`. -/
private theorem clIIa (hy : 0 < y) (hp : y < pp x) (h3 : ys F < y) (hc5 : 0 < C5 x y) (hc4 : 0 < C4 x y)
    (hg5 : G5 x y < 0) (hg4 : 0 < G4 x y) : Gen.LexAny F := by
  refine gen_closer F mmLong (by norm_num) mmLong_inj _ _ mmLong_cyc (Tv x y) (x 6 - x 2) (x 6 - x 2)
    ?_ ?_ [(1, 0), (0, 4), (4, 3)] ?_ (by decide)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact lp_pos (n6p W hc5)
    · exact lp_pos (f7 hy)
    · exact lp_pos (n8p W hc4)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_neg (f2 W hy)
    · exact lp_neg (n3m W h3)
    · exact lp_neg (f4 W hy)
    · exact lp_neg (n5m hp)
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ll_of_lt (lt52 W hg5)
    · exact ll26 F y _
    · exact ll_of_lt (lt64 W hg4)

/-- Regime II, both retained, `G4 < 0 < G5`: rim `mmLong`, tilt `-E`, `4 < 6 < 2 < 5`. -/
private theorem clIIb (hy : 0 < y) (hp : y < pp x) (h3 : ys F < y) (hc5 : 0 < C5 x y) (hc4 : 0 < C4 x y)
    (hg5 : 0 < G5 x y) (hg4 : G4 x y < 0) : Gen.LexAny F := by
  refine gen_closer F mmLong (by norm_num) mmLong_inj _ _ mmLong_cyc (Tv x y) (x 2 - x 6) (x 6 - x 2)
    ?_ ?_ [(3, 4), (4, 0), (0, 1)] ?_ (by decide)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact lp_pos (n6p W hc5)
    · exact lp_pos (f7 hy)
    · exact lp_pos (n8p W hc4)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_neg (f2 W hy)
    · exact lp_neg (n3m W h3)
    · exact lp_neg (f4 W hy)
    · exact lp_neg (n5m hp)
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ll_of_lt (lt46 W hg4)
    · exact ll62 F y _
    · exact ll_of_lt (lt25 W hg5)

/-- Regime II, both retained and good: rim `mmLong`, tilt `+E`, `2 < 6 < 4`, `2 < 5`, `3 > min(4, 5)`. -/
private theorem clIIc (hy : 0 < y) (hp : y < pp x) (h3 : ys F < y) (hc5 : 0 < C5 x y) (hc4 : 0 < C4 x y)
    (hg5 : 0 < G5 x y) (hg4 : 0 < G4 x y) : Gen.LexAny F := by
  have h04 : ⟪x 0, Tv x y⟫ < ⟪x 4, Tv x y⟫ := by
    linarith [le02 W hy.le, d26 F y, lt64 W hg4]
  obtain ⟨q4, q5⟩ := quad W y h04 (lt05 W hy.le)
  have hU : ∀ t ∈ ({6, 7, 8} : Finset (Fin 9)), LexPos3 ⟪F.N t, Tv x y⟫ ⟪F.N t, x 6 - x 2⟫ ⟪F.N t, x 6 - x 2⟫ := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact lp_pos (n6p W hc5)
    · exact lp_pos (f7 hy)
    · exact lp_pos (n8p W hc4)
  have hD : ∀ t ∈ ({2, 3, 4, 5} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, Tv x y⟫) (-⟪F.N t, x 6 - x 2⟫) (-⟪F.N t, x 6 - x 2⟫) := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_neg (f2 W hy)
    · exact lp_neg (n3m W h3)
    · exact lp_neg (f4 W hy)
    · exact lp_neg (n5m hp)
  rcases le_total ⟪x 4, Tv x y⟫ ⟪x 5, Tv x y⟫ with h45 | h54
  · refine gen_closer F mmLong (by norm_num) mmLong_inj _ _ mmLong_cyc (Tv x y) (x 6 - x 2) (x 6 - x 2)
      hU hD [(0, 4), (4, 3), (0, 1), (3, 2)] ?_ (by decide)
    intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ll26 F y _
    · exact ll_of_lt (lt64 W hg4)
    · exact ll_of_lt (lt25 W hg5)
    · exact ll_of_lt (q4 h45)
  · refine gen_closer F mmLong (by norm_num) mmLong_inj _ _ mmLong_cyc (Tv x y) (x 6 - x 2) (x 6 - x 2)
      hU hD [(0, 4), (4, 3), (0, 1), (1, 2)] ?_ (by decide)
    intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ll26 F y _
    · exact ll_of_lt (lt64 W hg4)
    · exact ll_of_lt (lt25 W hg5)
    · exact ll_of_lt (q5 h54)

/-- Regime III, `C4, C5 < 0`: rim `2-1-6-3`, `1 < 2 < 6 < 3`, `1 < 6`. -/
private theorem clIII00 (hy : 0 < y) (hp : pp x < y) (hc5 : C5 x y < 0) (hc4 : C4 x y < 0) :
    Gen.LexAny F := by
  refine gen_closer F cIII0 (by norm_num) cIII0_inj _ _ cIII0_cyc (Tv x y) (x 6 - x 2) (x 6 - x 2)
    ?_ ?_ [(1, 0), (1, 2), (0, 2), (2, 3)] ?_ (by decide)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact lp_pos (n5p hp)
    · exact lp_pos (f7 hy)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_neg (f0 W hy)
    · exact lp_neg (f1 W hy)
    · exact lp_neg (n6m W hc5)
    · exact lp_neg (n8m W hc4)
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ll_of_lt (lt12 W hy.le)
    · exact ll_of_lt (lt16 W hy.le)
    · exact ll26 F y _
    · exact ll_of_lt (lt63 W hy.le)

/-- Regime III, `C4 > 0 > C5` (side 4 good): rim `2-1-6-4-3`. -/
private theorem clIII4 (hy : 0 < y) (hp : pp x < y) (h3 : ys F < y) (hc5 : C5 x y < 0) (hc4 : 0 < C4 x y)
    (hg4 : 0 < G4 x y) : Gen.LexAny F := by
  refine gen_closer F cIII4 (by norm_num) cIII4_inj _ _ cIII4_cyc (Tv x y) (x 6 - x 2) (x 6 - x 2)
    ?_ ?_ [(1, 0), (1, 2), (0, 2), (2, 3), (0, 4)] ?_ (by decide)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact lp_pos (n5p hp)
    · exact lp_pos (f7 hy)
    · exact lp_pos (n8p W hc4)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg (f0 W hy)
    · exact lp_neg (f1 W hy)
    · exact lp_neg (n3m W h3)
    · exact lp_neg (f4 W hy)
    · exact lp_neg (n6m W hc5)
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ll_of_lt (lt12 W hy.le)
    · exact ll_of_lt (lt16 W hy.le)
    · exact ll26 F y _
    · exact ll_of_lt (lt64 W hg4)
    · exact ll_of_lt (lt23 W hy.le)

/-- Regime III, `C5 > 0 > C4` (side 5 good): rim `2-1-6-3-5`. -/
private theorem clIII5 (hy : 0 < y) (hp : pp x < y) (h3 : ys F < y) (hc5 : 0 < C5 x y) (hc4 : C4 x y < 0)
    (hg5 : 0 < G5 x y) : Gen.LexAny F := by
  refine gen_closer F cIII5 (by norm_num) cIII5_inj _ _ cIII5_cyc (Tv x y) (x 6 - x 2) (x 6 - x 2)
    ?_ ?_ [(1, 0), (1, 2), (0, 2), (2, 3), (0, 4)] ?_ (by decide)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact lp_pos (n5p hp)
    · exact lp_pos (n6p W hc5)
    · exact lp_pos (f7 hy)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg (f0 W hy)
    · exact lp_neg (f1 W hy)
    · exact lp_neg (f2 W hy)
    · exact lp_neg (n3m W h3)
    · exact lp_neg (n8m W hc4)
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ll_of_lt (lt12 W hy.le)
    · exact ll_of_lt (lt16 W hy.le)
    · exact ll26 F y _
    · exact ll_of_lt (lt63 W hy.le)
    · exact ll_of_lt (lt25 W hg5)

/-- Regime III, both retained and good: rim `2-1-6-4-3-5`, `3 > min(4, 5)` by the quad identity. -/
private theorem clIII45 (hy : 0 < y) (hp : pp x < y) (h3 : ys F < y) (hc5 : 0 < C5 x y) (hc4 : 0 < C4 x y)
    (hg5 : 0 < G5 x y) (hg4 : 0 < G4 x y) : Gen.LexAny F := by
  have h04 : ⟪x 0, Tv x y⟫ < ⟪x 4, Tv x y⟫ := by
    linarith [le02 W hy.le, d26 F y, lt64 W hg4]
  obtain ⟨q4, q5⟩ := quad W y h04 (lt05 W hy.le)
  have hU : ∀ t ∈ ({5, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N t, Tv x y⟫ ⟪F.N t, x 6 - x 2⟫ ⟪F.N t, x 6 - x 2⟫ := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_pos (n5p hp)
    · exact lp_pos (n6p W hc5)
    · exact lp_pos (f7 hy)
    · exact lp_pos (n8p W hc4)
  have hD : ∀ t ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, Tv x y⟫) (-⟪F.N t, x 6 - x 2⟫) (-⟪F.N t, x 6 - x 2⟫) := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg (f0 W hy)
    · exact lp_neg (f1 W hy)
    · exact lp_neg (f2 W hy)
    · exact lp_neg (n3m W h3)
    · exact lp_neg (f4 W hy)
  rcases le_total ⟪x 4, Tv x y⟫ ⟪x 5, Tv x y⟫ with h45 | h54
  · refine gen_closer F cIII45 (by norm_num) cIII45_inj _ _ cIII45_cyc (Tv x y) (x 6 - x 2) (x 6 - x 2)
      hU hD [(1, 0), (1, 2), (0, 2), (2, 3), (0, 5), (3, 4)] ?_ (by decide)
    intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ll_of_lt (lt12 W hy.le)
    · exact ll_of_lt (lt16 W hy.le)
    · exact ll26 F y _
    · exact ll_of_lt (lt64 W hg4)
    · exact ll_of_lt (lt25 W hg5)
    · exact ll_of_lt (q4 h45)
  · refine gen_closer F cIII45 (by norm_num) cIII45_inj _ _ cIII45_cyc (Tv x y) (x 6 - x 2) (x 6 - x 2)
      hU hD [(1, 0), (1, 2), (0, 2), (2, 3), (0, 5), (5, 4)] ?_ (by decide)
    intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ll_of_lt (lt12 W hy.le)
    · exact ll_of_lt (lt16 W hy.le)
    · exact ll26 F y _
    · exact ll_of_lt (lt64 W hg4)
    · exact ll_of_lt (lt25 W hg5)
    · exact ll_of_lt (q5 h54)

end closers

/-! ## (2b) dispatch at generic `y` and the passage to the exact Cover11 (A54 sec. 1b) -/

/-- a sweep parameter off the zeros of `C5, C4, G5, G4` and off `p, y*` -/
def Gen6 (F : S0xFac 9 s0x_S24 x) (y : ℝ) : Prop :=
  C5 x y ≠ 0 ∧ C4 x y ≠ 0 ∧ G5 x y ≠ 0 ∧ G4 x y ≠ 0 ∧ y ≠ pp x ∧ y ≠ ys F

/-- the leaves closing a sweep cell -/
def Closes (F : S0xFac 9 s0x_S24 x) : Prop := Gen.LexAny F ∨ Minimality.T24.Z0.FacetCellF F

private theorem genI (W : WD x F) {y : ℝ} (hy : 0 < y) (hp : y < pp x) (h3 : y < ys F) (hg : Gen6 F y)
    (hb : B5 x y ∨ B4 x y) : Closes F := by
  obtain ⟨g1, g2, -, -, -, -⟩ := hg
  rcases hb with ⟨hc5, hg5⟩ | ⟨hc4, hg4⟩
  · rcases lt_or_gt_of_ne g2 with h | h
    · exact Or.inl (clI5m W hy hp h3 hc5 hg5 h)
    · exact Or.inl (clI5p W hy hp h3 hc5 hg5 h)
  · rcases lt_or_gt_of_ne g1 with h | h
    · exact Or.inl (clI4m W hy hp h3 hc4 hg4 h)
    · exact Or.inl (clI4p W hy hp h3 hc4 hg4 h)

private theorem genII (W : WD x F) {y : ℝ} (h3 : ys F < y) (hp : y < pp x) (hg : Gen6 F y)
    (hnb : ¬ (B5 x y ∧ B4 x y)) : Closes F := by
  have hy : 0 < y := lt_trans (ys_pos W) h3
  obtain ⟨g1, g2, g3, g4, -, -⟩ := hg
  rcases lt_or_gt_of_ne g1 with c5 | c5 <;> rcases lt_or_gt_of_ne g2 with c4 | c4
  · exact Or.inr (clII00 W hy hp c5 c4)
  · rcases lt_or_gt_of_ne g4 with h | h
    · exact Or.inl (clII4m W hy hp h3 c5 c4 h)
    · exact Or.inl (clII4p W hy hp h3 c5 c4 h)
  · rcases lt_or_gt_of_ne g3 with h | h
    · exact Or.inl (clII5m W hy hp h3 c5 c4 h)
    · exact Or.inl (clII5p W hy hp h3 c5 c4 h)
  · rcases lt_or_gt_of_ne g3 with h5 | h5 <;> rcases lt_or_gt_of_ne g4 with h4 | h4
    · exact absurd ⟨⟨c5, h5⟩, ⟨c4, h4⟩⟩ hnb
    · exact Or.inl (clIIa W hy hp h3 c5 c4 h5 h4)
    · exact Or.inl (clIIb W hy hp h3 c5 c4 h5 h4)
    · exact Or.inl (clIIc W hy hp h3 c5 c4 h5 h4)

private theorem genIII (W : WD x F) {y : ℝ} (hp : pp x < y) (h3 : ys F < y) (hg : Gen6 F y)
    (h5 : ¬ B5 x y) (h4 : ¬ B4 x y) : Closes F := by
  have hy : 0 < y := lt_trans (ys_pos W) h3
  obtain ⟨g1, g2, g3, g4, -, -⟩ := hg
  rcases lt_or_gt_of_ne g1 with c5 | c5 <;> rcases lt_or_gt_of_ne g2 with c4 | c4
  · exact Or.inl (clIII00 W hy hp c5 c4)
  · have : 0 < G4 x y := (lt_or_gt_of_ne g4).resolve_left (fun h => h4 ⟨c4, h⟩)
    exact Or.inl (clIII4 W hy hp h3 c5 c4 this)
  · have : 0 < G5 x y := (lt_or_gt_of_ne g3).resolve_left (fun h => h5 ⟨c5, h⟩)
    exact Or.inl (clIII5 W hy hp h3 c5 c4 this)
  · have a : 0 < G5 x y := (lt_or_gt_of_ne g3).resolve_left (fun h => h5 ⟨c5, h⟩)
    have b : 0 < G4 x y := (lt_or_gt_of_ne g4).resolve_left (fun h => h4 ⟨c4, h⟩)
    exact Or.inl (clIII45 W hy hp h3 c5 c4 a b)

private theorem aff_root {c e y : ℝ} (hc : c ≠ 0) (h : c - y * e = 0) : y = c / e := by
  have he : e ≠ 0 := by rintro rfl; simp at h; exact hc h
  field_simp; linarith

theorem q5_pos (W : WD x F) : 0 < QQ x - D5 x * dlt x := by
  have hF := F5_pos F W.H.hhp
  have e : ⟪x 5 - x 2, WallEdges.Wv x⟫ = F5 x * (QQ x - D5 x * dlt x) := by
    rw [id3 F W.H.hhp W.H.hwall, inner_add_left, real_inner_smul_left, real_inner_smul_left, haW x]
    unfold QQ D5; field_simp; ring
  have : 0 < ⟪x 5 - x 2, WallEdges.Wv x⟫ := by rw [inner_sub_left, zW, zW]; linarith [W.g5]
  rw [e] at this; exact pos_of_mul_pos_right this hF.le

theorem q4_pos (W : WD x F) : 0 < QQ x - D4 x * dlt x := by
  have hF := F4_pos F W.H.hO W.H.hR W.H.hC
  have e : ⟪x 4 - x 6, WallEdges.Wv x⟫ = F4 x * (QQ x - D4 x * dlt x) := by
    rw [id4 F W.H.hO W.H.hR, show x 0 - x 6 = (x 0 - x 2) - (x 6 - x 2) by abel]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, haW x, hWE' F]
    unfold QQ D4; field_simp; ring
  have h26 : ⟪x 6 - x 2, WallEdges.Wv x⟫ = 0 := hWE' F
  have : 0 < ⟪x 4 - x 6, WallEdges.Wv x⟫ := by
    rw [inner_sub_left] at h26 ⊢; rw [zW, zW] at *; linarith [W.g4]
  rw [e] at this; exact pos_of_mul_pos_right this hF.le

private theorem exists_gen (W : WD x F) {a b : ℝ} (hab : a < b) : ∃ y, a < y ∧ y < b ∧ Gen6 F y := by
  classical
  obtain ⟨y, hy, hyS⟩ := (Set.Ioo_infinite hab).exists_notMem_finset
    ({lam x / e5 x, (1 - lam x) / e4 x, (QQ x - D5 x * dlt x) / (D5 x * PP x - dlt x),
      (QQ x - D4 x * dlt x) / (D4 x * PP x - dlt x), pp x, ys F} : Finset ℝ)
  refine ⟨y, hy.1, hy.2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> apply hyS <;>
    simp only [Finset.mem_insert, Finset.mem_singleton]
  · exact Or.inl (aff_root W.H.lamp.ne' h)
  · exact Or.inr (Or.inl (aff_root (by linarith [W.H.lam1]) h))
  · exact Or.inr (Or.inr (Or.inl (aff_root (q5_pos W).ne' h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (aff_root (q4_pos W).ne' h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

private theorem near_pos {c e y : ℝ} (h : 0 < c - y * e) :
    ∃ r : ℝ, 0 < r ∧ ∀ y', y ≤ y' → y' < y + r → 0 < c - y' * e := by
  have ha : 0 ≤ |e| := abs_nonneg e
  refine ⟨(c - y * e) / (|e| + 1), by positivity, fun y' h1 h2 => ?_⟩
  have hr : (c - y * e) / (|e| + 1) * (|e| + 1) = c - y * e := div_mul_cancel₀ _ (by positivity)
  have hr0 : 0 < (c - y * e) / (|e| + 1) := by positivity
  have a1 : (y' - y) * e ≤ (y' - y) * |e| := mul_le_mul_of_nonneg_left (le_abs_self e) (by linarith)
  have a2 : (y' - y) * |e| ≤ (c - y * e) / (|e| + 1) * |e| :=
    mul_le_mul_of_nonneg_right (by linarith) ha
  nlinarith

private theorem near_neg {c e y : ℝ} (h : c - y * e < 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ y', y ≤ y' → y' < y + r → c - y' * e < 0 := by
  obtain ⟨r, hr, H⟩ := near_pos (c := -c) (e := -e) (y := y) (by linarith)
  exact ⟨r, hr, fun y' a b => by have := H y' a b; linarith⟩

private theorem bad_mid {c e q s y1 y y2 : ℝ} (h1 : Bad c e q s y1) (h2 : Bad c e q s y2) (a : y1 < y) (b : y < y2) :
    Bad c e q s y := by
  have k1 : (c - y * e) * (y2 - y1) = (c - y1 * e) * (y2 - y) + (c - y2 * e) * (y - y1) := by ring
  have k2 : (q - y * s) * (y2 - y1) = (q - y1 * s) * (y2 - y) + (q - y2 * s) * (y - y1) := by ring
  have hd : 0 < y2 - y1 := by linarith
  constructor
  · by_contra hc; push Not at hc
    nlinarith [mul_le_mul_of_nonneg_right hc hd.le, mul_pos h1.1 (sub_pos.2 b), mul_pos h2.1 (sub_pos.2 a)]
  · by_contra hc; push Not at hc
    nlinarith [mul_le_mul_of_nonneg_right hc hd.le, mul_neg_of_neg_of_pos h1.2 (sub_pos.2 b),
      mul_neg_of_neg_of_pos h2.2 (sub_pos.2 a)]

/-- **(2) Cover11 on the wall** (A54 sec. 1): unless a sweep cell closes, the three requirements hold. -/
private theorem cover11 (W : WD x F) (hcl : ¬ Closes F) : Cover11 (B5 x) (B4 x) (pp x) (ys F) where
  avoid := by
    intro y hy hyp hys
    have key : ∀ c e q s : ℝ, Bad c e q s y → (∀ y', Bad c e q s y' → 0 < y' → y' < pp x → y' < ys F →
        Gen6 F y' → False) → False := by
      intro c e q s hb hf
      obtain ⟨r1, hr1, h1⟩ := near_pos hb.1
      obtain ⟨r2, hr2, h2⟩ := near_neg hb.2
      have hr : 0 < min (min r1 r2) (min (pp x - y) (ys F - y)) :=
        lt_min (lt_min hr1 hr2) (lt_min (by linarith) (by linarith))
      obtain ⟨y', a, b, g⟩ := exists_gen W (show y < y + min (min r1 r2) (min (pp x - y) (ys F - y)) by linarith)
      have m1 := min_le_left (min r1 r2) (min (pp x - y) (ys F - y))
      have m2 := min_le_right (min r1 r2) (min (pp x - y) (ys F - y))
      have m3 := min_le_left r1 r2
      have m4 := min_le_right r1 r2
      have m5 := min_le_left (pp x - y) (ys F - y)
      have m6 := min_le_right (pp x - y) (ys F - y)
      exact hf y' ⟨h1 y' a.le (by linarith), h2 y' a.le (by linarith)⟩ (by linarith) (by linarith)
        (by linarith) g
    exact ⟨fun hb => key _ _ _ _ hb (fun y' hb' a b c g => hcl (genI W a b c g (Or.inl hb'))),
      fun hb => key _ _ _ _ hb (fun y' hb' a b c g => hcl (genI W a b c g (Or.inr hb')))⟩
  mid := by
    intro hlt y h1 h2
    obtain ⟨y1, a1, b1, g1⟩ := exists_gen W h1
    obtain ⟨y2, a2, b2, g2⟩ := exists_gen W h2
    have hb1 : B5 x y1 ∧ B4 x y1 := by
      by_contra hn; exact hcl (genII W a1 (by linarith) g1 hn)
    have hb2 : B5 x y2 ∧ B4 x y2 := by
      by_contra hn; exact hcl (genII W (by linarith) b2 g2 hn)
    exact ⟨bad_mid hb1.1 hb2.1 b1 a2, bad_mid hb1.2 hb2.2 b1 a2⟩
  dense := by
    intro y0 hy0 ε hε
    obtain ⟨y, a, b, g⟩ := exists_gen W (show y0 < y0 + ε by linarith)
    refine ⟨y, a, b, ?_⟩
    by_contra hn; push Not at hn
    exact hcl (genIII W (by linarith [le_max_left (pp x) (ys F)]) (by linarith [le_max_right (pp x) (ys F)])
      g hn.1 hn.2)

/-! ## (4) the wrapper -/

/-- the `WallN2Edges` hypotheses, as a predicate -/
def N2Hyp (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  CoreRestDomain x F s t ∧ Yf x 3 1 ≤ 1 ∧ Yf x 3 2 ≤ 1 ∧ ¬ U36g.Residue236 F ∧
    ⟪F.N 2, Tie236.Vv x⟫ = 0 ∧ 0 ≤ ⟪F.N 4, Tie236.Vv x⟫ ∧
    ¬ (LL x (Tie236.Vv x) (x 6 - x 2) (-F.N 7) 0 2 ∨ LL x (Tie236.Vv x) (x 6 - x 2) (-F.N 7) 6 4 ∨
      LL x (Tie236.Vv x) (x 6 - x 2) (-F.N 7) 0 4) ∧
    ¬ (⟪x 2, Tie236.Vv x⟫ < ⟪x 0, Tie236.Vv x⟫ ∧ ⟪x 6 - x 2, x 0 - x 2⟫ < 0) ∧ EdgeHyp x F

/-- `ψ > 0` on the leaf (A47 sec. 1b, from the two A8 cap packages; not bridged here). -/
def PsiPos : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), N2Hyp x F s t → chi x < DD x

/-- residue (a): `y* < p` (A54 sec. 2; not formalized here) -/
def ResA : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), N2Hyp x F s t →
  ys F < pp x → Cover11 (B5 x) (B4 x) (pp x) (ys F) → False

/-- residue (b): `y* >= p`, A47's `Residue12`, keeping the full Cover11 (A54 sec. 3d) -/
def ResB : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), N2Hyp x F s t →
  Cover11 (B5 x) (B4 x) (pp x) (ys F) →
  Residue12 (QQ x) (dlt x) (PP x) (pp x) (ys F) (D5 x) (lam x) (e5 x) (D4 x) (1 - lam x) (e4 x) → False

theorem wd_of (hψ : PsiPos) {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : N2Hyp x F s t) :
    WD x F := by
  have hpsi := hψ x F s t h
  obtain ⟨hCR, hq, hr, -, h2, h4, hh, -, hE⟩ := h
  have hO : OB1 x := hCR.1
  have hHR := Wire60.holeRows_of_qr hCR hq hr
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have hC : CbarIn x := ChainTails3.cbarIn_of_coreRestDomain hCR
  have nO : ¬(⟪x 0, Tie236.Vv x⟫ < ⟪x 2, Tie236.Vv x⟫) := fun h => hh (Or.inl (ll_of_lt h))
  refine ⟨⟨hO, hHR, hC, hq', hr', h2, h4⟩, ?_, hE.2.2.2.1, hpsi, hE.2.2.1, hE.2.1,
    ⟨s, t, hCR.2.2.2.2.1, hCR.2.2.2.2.2.1, hCR.2.2.2.2.2.2.1⟩⟩
  rw [dlt_V x]; linarith [not_lt.1 nO]

/-- **(4) N2**: `ψ > 0`, residue (a) and residue (b) give `WallN2Edges`. -/
private theorem wallN2Edges_of (hψ : PsiPos) (hA : ResA) (hB : ResB) : WallN2Edges := by
  intro x F s t hCR hq hr hR h2 h4 hh hc hE
  have h : N2Hyp x F s t := ⟨hCR, hq, hr, hR, h2, h4, hh, hc, hE⟩
  have W := wd_of hψ h
  have hcl : ¬ Closes F := by
    rintro (hL | hF)
    · exact hCR.2.1.1.2.2.2.1 hL
    · exact hCR.2.1.1.2.1 hF
  have hC := cover11 W hcl
  rcases lt_or_ge (ys F) (pp x) with hlt | hge
  · exact hA x F s t h hlt hC
  · have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
    exact hB x F s t h hC (residue12_of_cover (q5_pos W) (q4_pos W) W.H.lamp (by linarith [W.H.lam1]) hp0
      hge hC)

/-! ## (1') `ψ > 0` from the two A8 cap packages (A47 sec. 1b) -/

/-- strict Cauchy-Schwarz from a facet functional vanishing on `A` but not on `B` -/
theorem cs_strict {A B N : ℝ³} (hNA : ⟪N, A⟫ = 0) (hNB : ⟪N, B⟫ ≠ 0) (hA : 0 < ⟪A, A⟫) :
    ⟪A, B⟫ ^ 2 < ⟪A, A⟫ * ⟪B, B⟫ := by
  have hv : ⟪A, A⟫ • B - ⟪A, B⟫ • A ≠ 0 := by
    intro h0
    have := congrArg (fun v => ⟪N, v⟫) h0
    simp only [inner_sub_right, real_inner_smul_right, hNA, inner_zero_right] at this
    exact hNB (by nlinarith [mul_pos hA hA])
  have hp := real_inner_self_pos.2 hv
  have hBA : ⟪B, A⟫ = ⟪A, B⟫ := real_inner_comm _ _
  have e : ⟪⟪A, A⟫ • B - ⟪A, B⟫ • A, ⟪A, A⟫ • B - ⟪A, B⟫ • A⟫ =
      ⟪A, A⟫ * (⟪A, A⟫ * ⟪B, B⟫ - ⟪A, B⟫ ^ 2) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hBA]; ring
  rw [e] at hp
  have := pos_of_mul_pos_right hp hA.le
  linarith

private theorem mu_id {μ a b c d e : ℝ} (h : μ = ((b - c) * (-d) + (a - c) * (-e)) / (a * b - c ^ 2))
    (hM : a * b - c ^ 2 ≠ 0) : μ * (a * b - (-c) ^ 2) = (b + -c) * (-d) + (a + -c) * (-e) := by
  rw [h, neg_sq, div_mul_cancel₀ _ hM]; ring

open Minimality.FootView012 in
private theorem psi_pos {s t : ℝ} (hCR : CoreRestDomain x F s t) (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) :
    chi x < DD x := by
  have hO : OB1 x := hCR.1
  have hHR := Wire60.holeRows_of_qr hCR hq hr
  have hC : CbarIn x := ChainTails3.cbarIn_of_coreRestDomain hCR
  obtain ⟨-, -, h3, -⟩ := Minimality.A8.pkg2 hCR hr
  have hCR' := Minimality.G13Assembly2.coreRest_mirror hCR (Minimality.G10DUWire.notRupert_of_coreRest hCR)
  have hr' : Yf (x ∘ Minimality.T24.Sym.pi24) 3 2 ≤ 1 := by
    rw [Wire60.yr (Minimality.T24.Sym.sym24 F), Minimality.A20Mirror.oblX6_pi24_3, ← Wire60.yq F]; exact hq
  obtain ⟨-, -, h3', -⟩ := Minimality.A8.pkg2 hCR' hr'
  -- Gram entries
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g22 : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have m00 : Gm (x ∘ Minimality.T24.Sym.pi24) 0 0 = Gm x 0 0 := rfl
  have m11 : Gm (x ∘ Minimality.T24.Sym.pi24) 1 1 = Gm x 2 2 := rfl
  have m01 := Minimality.Axis24.gm_pi24_01 x
  have m02 := Minimality.Axis24.gm_pi24_02 x
  have m12 := Minimality.Axis24.gm_pi24_12 x
  -- positivity / strict Cauchy-Schwarz
  have nA1 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by rw [F.inner_sub 1 0 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide)]; ring
  have nB1 : ⟪F.N 1, x 2 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 1 2 1, F.zero 1 1 (by decide)]; linarith [F.neg 1 2 (by decide)]
  have nA0 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by rw [F.inner_sub 0 0 1, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; ring
  have nC0 : ⟪F.N 0, x 6 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 0 6 1, F.zero 0 1 (by decide)]; linarith [F.neg 0 6 (by decide)]
  have nA5 : ⟪F.N 5, x 0 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 5 0 1, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nA5 (by rw [h0, inner_zero_right]))
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nB1 (by rw [h0, inner_zero_right]))
  have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nC0 (by rw [h0, inner_zero_right]))
  have cAB := cs_strict nA1 nB1 hg
  have cAC := cs_strict nA0 nC0 hg
  -- heights `h012(3) > 1`, both orientations
  have hM : M22_012 x ≠ 0 := by
    rw [M22_012_eq, g00, g11, g01]; exact (sub_pos.2 cAB).ne'
  have hM' : M22_012 (x ∘ Minimality.T24.Sym.pi24) ≠ 0 := by
    rw [M22_012_eq, m00, m11, m01, g00, g22, g02]; exact (sub_pos.2 cAC).ne'
  rw [h012_eq F hM 3] at h3
  rw [h012_eq (Minimality.T24.Sym.sym24 F) hM' 3] at h3'
  obtain ⟨y0, y1, y2⟩ := TailK1aClose.yf_obl F 3
  obtain ⟨y0', y1', y2'⟩ := TailK1aClose.yf_obl (Minimality.T24.Sym.sym24 F) 3
  rw [Minimality.T24.Sym.oblX0_comp_pi24] at y0'
  rw [Minimality.A20Mirror.oblX2_pi24_3] at y1'
  rw [Minimality.A20Mirror.oblX6_pi24_3] at y2'
  rw [y0, y1, y2] at h3
  rw [y0', y1', y2'] at h3'
  have p3 : Minimality.T24.Sym.pi24 3 = 3 := by decide
  rw [p3] at h3'
  have hμ := mu012_eq x
  have hμ' := mu012_eq (x ∘ Minimality.T24.Sym.pi24)
  rw [m00, m11, m01, m02, m12] at hμ'
  have hp : 0 < oblX0 x 3 := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  have hr'' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have key := chi_psi_pos (g := Gm x 0 0) (X := Gm x 1 1) (Y := Gm x 2 2) (i := -Gm x 0 1) (j := -Gm x 0 2)
    (k := -Gm x 1 2) (p := oblX0 x 3) (q := oblX2 x 3) (r := oblX6 x 3) (w := omega3 x) (μ := mu012 x)
    (μ' := mu012 (x ∘ Minimality.T24.Sym.pi24))
    (by rw [g00]; exact hg) (by rw [g11]; exact hX) (by rw [g22]; exact hY)
    (by rw [g00, g11, g01, neg_sq]; exact cAB) (by rw [g00, g22, g02, neg_sq]; exact cAC)
    (by rw [g01]; linarith [hO.1]) (by rw [g02]; linarith [hO.2.1]) (by rw [g12]; linarith [hO.2.2])
    hp hC.1
    (mu_id hμ (by rw [M22_012_eq] at hM; exact hM))
    (mu_id hμ' (by rw [M22_012_eq, m00, m11, m01] at hM'; exact hM'))
    (hw3 F) hq' hr'' (by linarith) (by linarith)
    (by linarith [hHR.1]) (by linarith [hHR.2.2.1])
  have e : DD x - chi x = Gm x 2 2 + -Gm x 1 2 + -Gm x 0 2 - -Gm x 0 1 := by
    rw [g22, g12, g02, g01]; unfold DD chi
    simp only [inner_sub_left, inner_sub_right]
    linarith [real_inner_comm (x 1) (x 6), real_inner_comm (x 2) (x 1), real_inner_comm (x 0) (x 6),
      real_inner_comm (x 2) (x 0), real_inner_comm (x 6) (x 2), real_inner_comm (x 0) (x 1)]
  linarith [key.2]

theorem psiPos : PsiPos := fun _ _ _ _ h => psi_pos h.1 h.2.1 h.2.2.1

/-- **(4) N2, final form**: residues (a) and (b) give `WallN2Edges`. -/
private theorem wallN2Edges_of_res (hA : ResA) (hB : ResB) : WallN2Edges := wallN2Edges_of psiPos hA hB

/-- **(4) N4 via the mirror** `pi24`: `WallN2Edges` implies `WallN4Edges`. -/
theorem wallN4Edges_of_N2 (h : WallN2Edges) : WallN4Edges := by
  intro x F s t hCR hq hr hR h4 h2 hh hc hE
  have hx := Minimality.H24.SAT.inj_of_fac F
  have e26 : ⟪x 2, Tie236.Vv x⟫ = ⟪x 6, Tie236.Vv x⟫ := footVec_tie (hx.ne (by decide))
  have hV : Tie236.Vv (x ∘ Minimality.T24.Sym.pi24) = Tie236.Vv x :=
    Minimality.A20Mirror.footVec_swap (x 2) (x 6) (x 3) (hx.ne (by decide))
  have hCR' := Minimality.G13Assembly2.coreRest_mirror hCR (Minimality.G10DUWire.notRupert_of_coreRest hCR)
  refine h (x ∘ Minimality.T24.Sym.pi24) (Minimality.T24.Sym.sym24 F) t s hCR' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Wire60.yq (Minimality.T24.Sym.sym24 F), Minimality.A20Mirror.oblX2_pi24_3, ← Wire60.yr F]; exact hr
  · rw [Wire60.yr (Minimality.T24.Sym.sym24 F), Minimality.A20Mirror.oblX6_pi24_3, ← Wire60.yq F]; exact hq
  · rwa [Minimality.A20Mirror.residue236_iff_pi24]
  · rw [hV, Minimality.T24.Sym.sym24_N, show Minimality.T24.Sym.sig24 2 = 4 by decide]; exact h4
  · rw [hV, Minimality.T24.Sym.sym24_N, show Minimality.T24.Sym.sig24 4 = 2 by decide]; exact h2
  · intro h'
    rw [hV] at h'
    apply hh
    rcases h' with h' | h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')
  · rintro ⟨a, b⟩
    rw [hV] at a
    exact hc ⟨by rw [e26]; exact a, b⟩
  · rw [EdgeHyp, hV]; exact hE

/-- **(4) N4, final form**. -/
private theorem wallN4Edges_of_res (hA : ResA) (hB : ResB) : WallN4Edges :=
  wallN4Edges_of_N2 (wallN2Edges_of_res hA hB)

/-! ## (3) residue (a): `y* < p` (A54 sec. 2), the case `α ≠ β` -/

/-- the data at `T* = T(y*)` when `y* < p` (A54 sec. 2: `C4, C5 > 0`, `G4 = G5 = 0`) -/
structure TS (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop where
  W : WD x F
  hlt : ys F < pp x
  g5 : G5 x (ys F) = 0
  g4 : G4 x (ys F) = 0
  c5 : 0 < C5 x (ys F)
  c4 : 0 < C4 x (ys F)

private theorem c_pos {c e ys p : ℝ} (hc : 0 < c) (hys : 0 < ys) (hlt : ys < p) (h : e ≤ 0 ∨ p ≤ c / e) :
    0 < c - ys * e := by
  rcases le_or_gt e 0 with he | he
  · nlinarith [mul_nonneg hys.le (neg_nonneg.2 he)]
  · rcases h with h | h
    · linarith
    · have := (le_div_iff₀ he).1 h
      nlinarith [mul_lt_mul_of_pos_right hlt he]

private theorem ts_of (W : WD x F) (hlt : ys F < pp x) (hC : Cover11 (B5 x) (B4 x) (pp x) (ys F)) : TS x F := by
  have hys := ys_pos W
  obtain ⟨a5, b5⟩ := star_lt (q5_pos W) W.H.lamp hys hlt
    (fun y hy hyl => (hC.avoid y hy (hyl.trans hlt) hyl).1) (fun y a b => (hC.mid hlt y a b).1)
  obtain ⟨a4, b4⟩ := star_lt (q4_pos W) (by linarith [W.H.lam1] : 0 < 1 - lam x) hys hlt
    (fun y hy hyl => (hC.avoid y hy (hyl.trans hlt) hyl).2) (fun y a b => (hC.mid hlt y a b).2)
  refine ⟨W, hlt, ?_, ?_, c_pos W.H.lamp hys hlt b5, c_pos (by linarith [W.H.lam1]) hys hlt b4⟩
  · unfold G5; linarith
  · unfold G4; linarith

section TSsec
variable (T : TS x F)
include T

private theorem ts_B0 : 0 < dlt x + ys F * PP x := by
  have hys := ys_pos T.W
  have h0 : 0 ≤ dlt x + ys F * PP x := add_nonneg T.W.hδ (mul_nonneg hys.le PP_nonneg)
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso
    have g := T.g5
    have hQ := T.W.H.Qp
    unfold G5 QQ at g
    have hd : dlt x = 0 := by nlinarith [mul_nonneg hys.le (PP_nonneg (x := x)), T.W.hδ]
    have hp : ys F * PP x = 0 := by linarith
    have : ⟪WallEdges.Wv x, WallEdges.Wv x⟫ = 0 := by
      linear_combination g + D5 x * hp + (D5 x - ys F) * hd
    linarith

private theorem ts_d0 : L4 x * F5 x = L5 x * F4 x := by
  have h := ts_B0 T
  have g5 := T.g5
  have g4 := T.g4
  unfold G5 at g5; unfold G4 at g4
  have e : D5 x = D4 x := by
    have : (D5 x - D4 x) * (dlt x + ys F * PP x) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  have hF5 := (F5_pos F T.W.H.hhp).ne'
  have hF4 := (F4_pos F T.W.H.hO T.W.H.hR T.W.H.hC).ne'
  unfold D5 D4 at e
  field_simp at e
  linarith

private theorem ts_z52 : ⟪x 5, Tv x (ys F)⟫ = ⟪x 2, Tv x (ys F)⟫ := by
  have := d25 T.W (ys F); rw [T.g5, mul_zero] at this; linarith
private theorem ts_z46 : ⟪x 4, Tv x (ys F)⟫ = ⟪x 6, Tv x (ys F)⟫ := by
  have := d64 T.W (ys F); rw [T.g4, mul_zero] at this; linarith
private theorem ts_z02 : ⟪x 0, Tv x (ys F)⟫ < ⟪x 2, Tv x (ys F)⟫ := by
  have := d02 F (ys F); linarith [ts_B0 T]
private theorem ts_n3 : ⟪F.N 3, Tv x (ys F)⟫ = 0 := by rw [f3 T.W]; ring

end TSsec

theorem li_of {a b n m : ℝ³} (hna : ⟪n, a⟫ ≠ 0) (hnb : ⟪n, b⟫ = 0) (hmb : ⟪m, b⟫ ≠ 0)
    (hma : ⟪m, a⟫ = 0) : LinearIndependent ℝ ![a, b] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg (fun v => ⟪n, v⟫) h
  have h2 := congrArg (fun v => ⟪m, v⟫) h
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right, hnb, hma] at h1 h2
  have hs : s = 0 := by
    rcases mul_eq_zero.1 (by linarith : s * ⟪n, a⟫ = 0) with h | h
    · exact h
    · exact absurd h hna
  have ht : t = 0 := by
    rcases mul_eq_zero.1 (by linarith : t * ⟪m, b⟫ = 0) with h | h
    · exact h
    · exact absurd h hmb
  exact ⟨hs, ht⟩

/-- Binet-Cauchy for a split row in the frame `(N3, N2, T)` (`N3, N2` vanish on the base `N`, `T ⟂ N3`). -/
theorem splitRow {dep e N T Y d2 N3 N2 : ℝ³} (s : ℝ)
    (hdep : LexPos3 (s * ⟪dep, T⟫) (s * ⟪dep, Y⟫) (s * ⟪dep, d2⟫))
    (hN3 : ⟪N, N3⟫ = 0) (hN2 : ⟪N, N2⟫ = 0) (hT3 : ⟪T, N3⟫ = 0)
    (hrow : 0 < s * ⟪N, T⟫ * ⟪e, N3⟫ * ⟪T, N2⟫ ∨
      (⟪e, N3⟫ = 0 ∧ 0 < -(s * ⟪N, T⟫ * ⟪e, N2⟫ * ⟪Y, N3⟫))) :
    ∃ s' : ℝ, LexPos3 (s' * ⟪dep, T⟫) (s' * ⟪dep, Y⟫) (s' * ⟪dep, d2⟫) ∧
      LexPos3 (-Minimality.det3 N3 N2 T * s' * Minimality.det3 e N T)
        (-Minimality.det3 N3 N2 T * s' * Minimality.det3 e N Y)
        (-Minimality.det3 N3 N2 T * s' * Minimality.det3 e N d2) := by
  have k : ∀ w : ℝ³, -Minimality.det3 N3 N2 T * s * Minimality.det3 e N w =
      -(s * (⟪N, T⟫ * (⟪e, N2⟫ * ⟪w, N3⟫ - ⟪e, N3⟫ * ⟪w, N2⟫))) := by
    intro w
    have := Gen.det3_mul_det3_ortho e N w N3 N2 T
    rw [hN3, hN2] at this
    linear_combination (-s) * this
  refine ⟨s, hdep, ?_⟩
  rw [k T, k Y, k d2, hT3]
  rcases hrow with h | ⟨h0, h1⟩
  · exact Or.inl (by nlinarith)
  · refine Or.inr ⟨by rw [h0]; ring, Or.inl ?_⟩
    rw [h0]; nlinarith

def cSP : ZMod 5 → Fin 7 := ![0, 5, 2, 6, 4]
def cSN : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
def patS : Fin 9 → Bool := fun t => decide (t = 3 ∨ t = 6 ∨ t = 7 ∨ t = 8)
private theorem cSP_inj : Function.Injective cSP := by decide
private theorem cSN_inj : Function.Injective cSN := by decide
private theorem cSP_ok : S0xCycOK s0x_S24 cSP patS := by unfold S0xCycOK; decide
private theorem cSN_ok : S0xCycOK s0x_S24 cSN patS := by unfold S0xCycOK; decide

private theorem rowsF : ∀ i j : Fin 5, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 2 →
    (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := by decide
private theorem rowsZ : ∀ i j : ZMod 5, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 2 →
    (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := rowsF

/-- facet pattern `{3, 6, 7, 8}` up at the lex view `(T*, Y, d2)`, `n3(Y) > 0` -/
private theorem facS (T : TS x F) {Y d2 : ℝ³} (h3 : 0 < ⟪F.N 3, Y⟫) :
    ∀ t : Fin 9, LexPos3 (if patS t then ⟪F.N t, Tv x (ys F)⟫ else -⟪F.N t, Tv x (ys F)⟫)
      (if patS t then ⟪F.N t, Y⟫ else -⟪F.N t, Y⟫)
      (if patS t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫) := by
  have hys := ys_pos T.W
  have s0 := f0 T.W hys
  have s1 := f1 T.W hys
  have s2 := f2 T.W hys
  have s4 := f4 T.W hys
  have s5 := n5m (F := F) T.hlt
  have s6 := n6p T.W T.c5
  have s7 := f7 (F := F) hys
  have s8 := n8p T.W T.c4
  have s3 := ts_n3 T
  intro t
  fin_cases t
  · exact Or.inl (by simp [patS]; linarith)
  · exact Or.inl (by simp [patS]; linarith)
  · exact Or.inl (by simp [patS]; linarith)
  · exact Or.inr ⟨by simpa [patS] using s3, Or.inl (by simpa [patS] using h3)⟩
  · exact Or.inl (by simp [patS]; linarith)
  · exact Or.inl (by simp [patS]; linarith)
  · exact Or.inl (by simp [patS]; linarith)
  · exact Or.inl (by simp [patS]; linarith)
  · exact Or.inl (by simp [patS]; linarith)

/-- the lex view `(T*, Y, -N3)` with `n3(Y) <= 0`: rim `2-5-3-4-6` (`mmLong`), up `{6, 7, 8}`. -/
private theorem lexS (T : TS x F) {Y : ℝ³} (h3 : ⟪F.N 3, Y⟫ ≤ 0) (h33 : 0 < ⟪F.N 3, F.N 3⟫) (prs : List (ℕ × ℕ))
    (h : ∀ p ∈ prs, LL x (Tv x (ys F)) Y (-F.N 3) (mmLong (p.1 : ℕ)) (mmLong (p.2 : ℕ)))
    (hok : pairsRU 5 prs = true) : Gen.LexAny F := by
  have hys := ys_pos T.W
  refine gen_closer F mmLong (by norm_num) mmLong_inj _ _ mmLong_cyc (Tv x (ys F)) Y (-F.N 3) ?_ ?_ prs h hok
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact lp_pos (n6p T.W T.c5)
    · exact lp_pos (f7 hys)
    · exact lp_pos (n8p T.W T.c4)
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_neg (f2 T.W hys)
    · refine lp_tie_le (by rw [ts_n3 T]; ring) (by linarith) (fun _ => ?_)
      rw [inner_neg_right, neg_neg]; exact h33
    · exact lp_neg (f4 T.W hys)
    · exact lp_neg (n5m T.hlt)

private theorem ll_tieY {T Y e : ℝ³} {v w : Fin 7} (h0 : ⟪x v, T⟫ = ⟪x w, T⟫) (h1 : 0 < ⟪x w - x v, Y⟫) :
    LL x T Y e v w := ll_of_eq_lt h0 (by rw [inner_sub_left] at h1; linarith)

set_option maxHeartbeats 1000000 in
/-- **(3) case `α > β`** (`n3(x6 - x2) > 0`): split at base `05`, corner `2`, or a lex view. -/
private theorem resA_P (T : TS x F) (hP : 0 < ⟪F.N 3, x 6 - x 2⟫) : Gen.LexAny F ∨ Gen.SplitAny F := by
  have W := T.W
  have hys := ys_pos W
  have hF5 := F5_pos F W.H.hhp
  have hF4 := F4_pos F W.H.hO W.H.hR W.H.hC
  have hB4 := B4K4_pos F W.H.hO W.H.hR W.H.h2
  have hd0 := ts_d0 T
  have li : LinearIndependent ℝ ![x 6 - x 2, x 5 - x 2] := by
    refine li_of (n := F.N 6) (m := F.N 5) ?_ ?_ ?_ ?_
    · rw [F.inner_sub 6 6 2, F.zero 6 2 (by decide)]; linarith [F.neg 6 6 (by decide)]
    · rw [F.inner_sub 6 5 2, F.zero 6 5 (by decide), F.zero 6 2 (by decide)]; ring
    · rw [F.inner_sub 5 5 2, F.zero 5 2 (by decide)]; linarith [F.neg 5 5 (by decide)]
    · rw [F.inner_sub 5 6 2, F.zero 5 6 (by decide), F.zero 5 2 (by decide)]; ring
  obtain ⟨Y, hEY, h5Y⟩ := O38SubC.tilt_exists_dot (x 6 - x 2) (x 5 - x 2) li (-1)
    (F5 x * (1 - L4 x + K4 x) / (2 * F4 x))
  have hτ : 0 < F5 x * (1 - L4 x + K4 x) / (2 * F4 x) := by positivity
  have e5 : ⟪x 5 - x 2, Y⟫ = F5 x * ⟪WallEdges.Wv x, Y⟫ + L5 x * ⟪x 0 - x 2, Y⟫ := by
    rw [id3 F W.H.hhp W.H.hwall, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e4 : ⟪x 4 - x 6, Y⟫ = F4 x * ⟪WallEdges.Wv x, Y⟫ + K4 x * ⟪x 6 - x 2, Y⟫ + L4 x * ⟪x 0 - x 6, Y⟫ := by
    rw [id4 F W.H.hO W.H.hR, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
  have e06 : ⟪x 0 - x 6, Y⟫ = ⟪x 0 - x 2, Y⟫ - ⟪x 6 - x 2, Y⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have e42 : ⟪x 4 - x 2, Y⟫ = ⟪x 4 - x 6, Y⟫ + ⟪x 6 - x 2, Y⟫ := by
    rw [← inner_add_left]; congr 1; abel
  have key : F5 x * ⟪x 4 - x 2, Y⟫ = F4 x * ⟪x 5 - x 2, Y⟫ - F5 x * (1 - L4 x + K4 x) := by
    rw [e42, e4, e06, hEY, e5]; linear_combination ⟪x 0 - x 2, Y⟫ * hd0
  have h4Y : ⟪x 4 - x 2, Y⟫ < 0 := by
    rw [h5Y] at key
    have : F4 x * (F5 x * (1 - L4 x + K4 x) / (2 * F4 x)) = F5 x * (1 - L4 x + K4 x) / 2 := by
      field_simp
    apply neg_of_mul_neg_right (a := F5 x) _ hF5.le
    linarith only [key, this, mul_pos hF5 hB4]
  have z52 := ts_z52 T
  have z46 := ts_z46 T
  have z26 := d26 F (ys F)
  have z02 := ts_z02 T
  have z23 := lt23 W hys.le
  have z05 := lt05 W hys.le
  have h33 : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.2 (fun h0 => by rw [h0, inner_zero_left] at hP; exact lt_irrefl _ hP)
  rcases le_or_gt ⟪F.N 3, Y⟫ 0 with hY | hY
  · left
    refine lexS T hY h33 [(4, 0), (0, 1), (1, 2), (3, 2), (3, 0)] ?_ (by decide)
    intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ll_tieY (v := 6) (w := 2) z26.symm (by rw [show x 2 - x 6 = -(x 6 - x 2) by abel, inner_neg_left, hEY]; norm_num)
    · exact ll_tieY (v := 2) (w := 5) z52.symm (by rw [h5Y]; exact hτ)
    · exact ll_of_lt (v := 5) (w := 3) (by rw [z52]; exact z23)
    · exact ll_of_lt (v := 4) (w := 3) (by rw [z46, ← z26]; exact z23)
    · exact ll_tieY (v := 4) (w := 2) (by rw [z46, z26]) (by rw [show x 2 - x 4 = -(x 4 - x 2) by abel, inner_neg_left]; linarith)
  · right
    have ν : 0 < ⟪x 5 - x 0, Tv x (ys F)⟫ := by rw [inner_sub_left]; linarith
    have n2T := f2 W hys
    have hN3 : ⟪x 5 - x 0, F.N 3⟫ = 0 := by
      rw [real_inner_comm, F.inner_sub 3 5 0, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
    have hN2 : ⟪x 5 - x 0, F.N 2⟫ = 0 := by
      rw [real_inner_comm, F.inner_sub 2 5 0, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
    have hT3 : ⟪Tv x (ys F), F.N 3⟫ = 0 := by rw [real_inner_comm]; exact ts_n3 T
    have hT2 : ⟪Tv x (ys F), F.N 2⟫ < 0 := by rw [real_inner_comm]; exact n2T
    have r25 : ⟪x 2 - x 5, F.N 3⟫ < 0 := by
      rw [real_inner_comm, F.inner_sub 3 2 5, F.zero 3 5 (by decide)]; linarith [F.neg 3 2 (by decide)]
    have r62 : 0 < ⟪x 6 - x 2, F.N 3⟫ := by rw [real_inner_comm]; exact hP
    have r46 : 0 < ⟪x 4 - x 6, F.N 3⟫ := by
      rw [real_inner_comm, F.inner_sub 3 4 6, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
    have r04 : ⟪x 0 - x 4, F.N 3⟫ = 0 := by
      rw [real_inner_comm, F.inner_sub 3 0 4, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]; ring
    have r04' : 0 < ⟪x 0 - x 4, F.N 2⟫ := by
      rw [real_inner_comm, F.inner_sub 2 0 4, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
    have hY' : 0 < ⟪Y, F.N 3⟫ := by rw [real_inner_comm]; exact hY
    refine Gen.splitAny_of_lex3 F (by norm_num) cSP cSP_inj patS cSP_ok (Tv x (ys F)) Y (F.N 3)
      (facS T hY) 0 2 (by decide) (by decide) (-Minimality.det3 (F.N 3) (F.N 2) (Tv x (ys F))) ?_
    intro i hi j hj hjc
    rcases rowsZ i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · refine splitRow (dep := x 5 - x 2) (e := x 2 - x 5) (N := x 5 - x 0) 1 ?_ hN3 hN2 hT3
        (Or.inl (by linarith only [mul_pos ν (mul_pos (neg_pos.2 r25) (neg_pos.2 hT2))]))
      refine Or.inr ⟨by rw [inner_sub_left, z52]; ring, Or.inl (by rw [h5Y]; linarith)⟩
    · refine splitRow (dep := x 6 - x 2) (e := x 6 - x 2) (N := x 5 - x 0) (-1) ?_ hN3 hN2 hT3
        (Or.inl (by linarith only [mul_pos ν (mul_pos r62 (neg_pos.2 hT2))]))
      refine Or.inr ⟨by rw [inner_sub_left, z26]; ring, Or.inl (by rw [hEY]; norm_num)⟩
    · refine splitRow (dep := x 6 - x 2) (e := x 4 - x 6) (N := x 5 - x 0) (-1) ?_ hN3 hN2 hT3
        (Or.inl (by linarith only [mul_pos ν (mul_pos r46 (neg_pos.2 hT2))]))
      refine Or.inr ⟨by rw [inner_sub_left, z26]; ring, Or.inl (by rw [hEY]; norm_num)⟩
    · refine splitRow (dep := x 4 - x 2) (e := x 4 - x 6) (N := x 5 - x 0) (-1) ?_ hN3 hN2 hT3
        (Or.inl (by linarith only [mul_pos ν (mul_pos r46 (neg_pos.2 hT2))]))
      refine Or.inr ⟨by rw [inner_sub_left, z46, z26]; ring, Or.inl (by linarith)⟩
    · refine splitRow (dep := x 4 - x 2) (e := x 0 - x 4) (N := x 5 - x 0) (-1) ?_ hN3 hN2 hT3
        (Or.inr ⟨r04, by linarith only [mul_pos ν (mul_pos r04' hY')]⟩)
      refine Or.inr ⟨by rw [inner_sub_left, z46, z26]; ring, Or.inl (by linarith)⟩
    · refine splitRow (dep := x 0 - x 2) (e := x 0 - x 4) (N := x 5 - x 0) (-1) ?_ hN3 hN2 hT3
        (Or.inr ⟨r04, by linarith only [mul_pos ν (mul_pos r04' hY')]⟩)
      exact Or.inl (by rw [inner_sub_left]; linarith)

set_option maxHeartbeats 1000000 in
/-- **(3) case `β > α`** (`n3(x6 - x2) < 0`): split at base `04`, corner `6`, or a lex view. -/
private theorem resA_N (T : TS x F) (hN : ⟪F.N 3, x 6 - x 2⟫ < 0) : Gen.LexAny F ∨ Gen.SplitAny F := by
  have W := T.W
  have hys := ys_pos W
  have hF5 := F5_pos F W.H.hhp
  have hF4 := F4_pos F W.H.hO W.H.hR W.H.hC
  have hB5 := B5_pos F W.H.hS W.H.hhp W.H.hwall
  have hK4 := K4_nonneg F W.H.hO W.H.hR W.H.hC W.H.h4
  have hd0 := ts_d0 T
  have hc : 0 < F5 x * K4 x + F4 x * (1 - L5 x) := by exact add_pos_of_nonneg_of_pos (mul_nonneg hF5.le hK4) (mul_pos hF4 hB5)
  have li : LinearIndependent ℝ ![x 6 - x 2, x 4 - x 6] := by
    refine li_of (n := F.N 8) (m := F.N 5) ?_ ?_ ?_ ?_
    · rw [F.inner_sub 8 6 2, F.zero 8 6 (by decide)]; linarith [F.neg 8 2 (by decide)]
    · rw [F.inner_sub 8 4 6, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring
    · rw [F.inner_sub 5 4 6, F.zero 5 6 (by decide)]; linarith [F.neg 5 4 (by decide)]
    · rw [F.inner_sub 5 6 2, F.zero 5 6 (by decide), F.zero 5 2 (by decide)]; ring
  obtain ⟨Y, hEY, h4Y⟩ := O38SubC.tilt_exists_dot (x 6 - x 2) (x 4 - x 6) li 1
    ((F5 x * K4 x + F4 x * (1 - L5 x)) / (2 * F5 x))
  have hτ : 0 < (F5 x * K4 x + F4 x * (1 - L5 x)) / (2 * F5 x) := by positivity
  have e5 : ⟪x 5 - x 2, Y⟫ = F5 x * ⟪WallEdges.Wv x, Y⟫ + L5 x * ⟪x 0 - x 2, Y⟫ := by
    rw [id3 F W.H.hhp W.H.hwall, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e4 : ⟪x 4 - x 6, Y⟫ = F4 x * ⟪WallEdges.Wv x, Y⟫ + K4 x * ⟪x 6 - x 2, Y⟫ + L4 x * ⟪x 0 - x 6, Y⟫ := by
    rw [id4 F W.H.hO W.H.hR, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left]
  have e06 : ⟪x 0 - x 6, Y⟫ = ⟪x 0 - x 2, Y⟫ - ⟪x 6 - x 2, Y⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have e56 : ⟪x 5 - x 6, Y⟫ = ⟪x 5 - x 2, Y⟫ - ⟪x 6 - x 2, Y⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have key : F4 x * ⟪x 5 - x 6, Y⟫ = F5 x * ⟪x 4 - x 6, Y⟫ - (F5 x * K4 x + F4 x * (1 - L5 x)) := by
    rw [e56, e5, e4, e06, hEY]; linear_combination (1 - ⟪x 0 - x 2, Y⟫) * hd0
  have h5Y : ⟪x 5 - x 6, Y⟫ < 0 := by
    rw [h4Y] at key
    have : F5 x * ((F5 x * K4 x + F4 x * (1 - L5 x)) / (2 * F5 x)) = (F5 x * K4 x + F4 x * (1 - L5 x)) / 2 := by
      field_simp
    apply neg_of_mul_neg_right (a := F4 x) _ hF4.le
    linarith only [key, this, hc]
  have z52 := ts_z52 T
  have z46 := ts_z46 T
  have z26 := d26 F (ys F)
  have z02 := ts_z02 T
  have z23 := lt23 W hys.le
  have h33 : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.2 (fun h0 => by rw [h0, inner_zero_left] at hN; exact lt_irrefl _ hN)
  rcases le_or_gt ⟪F.N 3, Y⟫ 0 with hY | hY
  · left
    refine lexS T hY h33 [(0, 4), (4, 3), (3, 2), (1, 4), (1, 2)] ?_ (by decide)
    intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ll_tieY (v := 2) (w := 6) z26 (by rw [hEY]; norm_num)
    · exact ll_tieY (v := 6) (w := 4) z46.symm (by rw [h4Y]; exact hτ)
    · exact ll_of_lt (v := 4) (w := 3) (by rw [z46, ← z26]; exact z23)
    · exact ll_tieY (v := 5) (w := 6) (by rw [z52, z26]) (by rw [show x 6 - x 5 = -(x 5 - x 6) by abel, inner_neg_left]; linarith)
    · exact ll_of_lt (v := 5) (w := 3) (by rw [z52]; exact z23)
  · right
    have ν : 0 < ⟪x 4 - x 0, Tv x (ys F)⟫ := by rw [inner_sub_left]; linarith
    have n4T := f4 W hys
    have hN3 : ⟪x 4 - x 0, F.N 3⟫ = 0 := by
      rw [real_inner_comm, F.inner_sub 3 4 0, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
    have hN4 : ⟪x 4 - x 0, F.N 4⟫ = 0 := by
      rw [real_inner_comm, F.inner_sub 4 4 0, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
    have hT3 : ⟪Tv x (ys F), F.N 3⟫ = 0 := by rw [real_inner_comm]; exact ts_n3 T
    have hT4 : ⟪Tv x (ys F), F.N 4⟫ < 0 := by rw [real_inner_comm]; exact n4T
    have r64 : ⟪x 6 - x 4, F.N 3⟫ < 0 := by
      rw [real_inner_comm, F.inner_sub 3 6 4, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
    have r26 : 0 < ⟪x 2 - x 6, F.N 3⟫ := by
      rw [real_inner_comm, show x 2 - x 6 = -(x 6 - x 2) by abel, inner_neg_right]; linarith
    have r52 : 0 < ⟪x 5 - x 2, F.N 3⟫ := by
      rw [real_inner_comm, F.inner_sub 3 5 2, F.zero 3 5 (by decide)]; linarith [F.neg 3 2 (by decide)]
    have r05 : ⟪x 0 - x 5, F.N 3⟫ = 0 := by
      rw [real_inner_comm, F.inner_sub 3 0 5, F.zero 3 0 (by decide), F.zero 3 5 (by decide)]; ring
    have r05' : 0 < ⟪x 0 - x 5, F.N 4⟫ := by
      rw [real_inner_comm, F.inner_sub 4 0 5, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
    have hY' : 0 < ⟪Y, F.N 3⟫ := by rw [real_inner_comm]; exact hY
    refine Gen.splitAny_of_lex3 F (by norm_num) cSN cSN_inj patS cSN_ok (Tv x (ys F)) Y (F.N 3)
      (facS T hY) 0 2 (by decide) (by decide) (-Minimality.det3 (F.N 3) (F.N 4) (Tv x (ys F))) ?_
    intro i hi j hj hjc
    rcases rowsZ i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · refine splitRow (dep := x 4 - x 6) (e := x 6 - x 4) (N := x 4 - x 0) 1 ?_ hN3 hN4 hT3
        (Or.inl (by linarith only [mul_pos ν (mul_pos (neg_pos.2 r64) (neg_pos.2 hT4))]))
      refine Or.inr ⟨by rw [inner_sub_left, z46]; ring, Or.inl (by rw [h4Y]; linarith)⟩
    · refine splitRow (dep := x 2 - x 6) (e := x 2 - x 6) (N := x 4 - x 0) (-1) ?_ hN3 hN4 hT3
        (Or.inl (by linarith only [mul_pos ν (mul_pos r26 (neg_pos.2 hT4))]))
      refine Or.inr ⟨by rw [inner_sub_left, z26]; ring, Or.inl ?_⟩
      rw [show x 2 - x 6 = -(x 6 - x 2) by abel, inner_neg_left, hEY]; norm_num
    · refine splitRow (dep := x 2 - x 6) (e := x 5 - x 2) (N := x 4 - x 0) (-1) ?_ hN3 hN4 hT3
        (Or.inl (by linarith only [mul_pos ν (mul_pos r52 (neg_pos.2 hT4))]))
      refine Or.inr ⟨by rw [inner_sub_left, z26]; ring, Or.inl ?_⟩
      rw [show x 2 - x 6 = -(x 6 - x 2) by abel, inner_neg_left, hEY]; norm_num
    · refine splitRow (dep := x 5 - x 6) (e := x 5 - x 2) (N := x 4 - x 0) (-1) ?_ hN3 hN4 hT3
        (Or.inl (by linarith only [mul_pos ν (mul_pos r52 (neg_pos.2 hT4))]))
      refine Or.inr ⟨by rw [inner_sub_left, z52, z26]; ring, Or.inl (by linarith)⟩
    · refine splitRow (dep := x 5 - x 6) (e := x 0 - x 5) (N := x 4 - x 0) (-1) ?_ hN3 hN4 hT3
        (Or.inr ⟨r05, by linarith only [mul_pos ν (mul_pos r05' hY')]⟩)
      refine Or.inr ⟨by rw [inner_sub_left, z52, z26]; ring, Or.inl (by linarith)⟩
    · refine splitRow (dep := x 0 - x 6) (e := x 0 - x 5) (N := x 4 - x 0) (-1) ?_ hN3 hN4 hT3
        (Or.inr ⟨r05, by linarith only [mul_pos ν (mul_pos r05' hY')]⟩)
      exact Or.inl (by rw [inner_sub_left]; linarith)

/-! ## (3) residue (a), the case `α = β` (`n3(x6 - x2) = 0`, A54 sec. 2b) -/

theorem lp_ge {a b c : ℝ} (h0 : 0 ≤ a) (h1 : 0 < b) : LexPos3 a b c := by
  rcases h0.lt_or_eq with h | h
  · exact Or.inl h
  · exact lp_tie h.symm h1

theorem tv0 (x : Fin 7 → ℝ³) : Tv x 0 = WallEdges.Wv x := by unfold Tv sT; simp

private theorem eqb_f32 (hz : ⟪F.N 3, x 6 - x 2⟫ = 0) : F.f 3 (x 6) = F.f 3 (x 2) := by
  rw [F.inner_sub 3 6 2] at hz; linarith

private theorem eqb_n3W (hz : ⟪F.N 3, x 6 - x 2⟫ = 0) : ⟪F.N 3, WallEdges.Wv x⟫ = -F.f 3 (x 2) := by
  unfold WallEdges.Wv
  rw [inner_sub_right, real_inner_smul_right, hz, F.inner_sub 3 3 2, F.zero 3 3 (by decide)]; ring

private theorem nW5f (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, WallEdges.Wv x⟫ = F.f 5 (x 3) := by
  unfold WallEdges.Wv
  rw [inner_sub_right, real_inner_smul_right, nE5 F, F.inner_sub 5 3 2, F.zero 5 2 (by decide)]; ring

/-- `u = 1` (A54 (9)): `F5 + L5 = 1` when `α = β` -/
private theorem eqb_FL5 (W : WD x F) (hz : ⟪F.N 3, x 6 - x 2⟫ = 0) : F5 x + L5 x = 1 := by
  have h := congrArg (fun v => ⟪F.N 3, v⟫) (id3 F W.H.hhp W.H.hwall)
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [eqb_n3W hz, F.inner_sub 3 5 2, F.inner_sub 3 0 2, F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at h
  have a := F.neg 3 2 (by decide)
  have : (F5 x + L5 x - 1) * F.f 3 (x 2) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h' | h'
  · linarith
  · linarith

/-- `v4 = 1` (A54 (9)): `F4 + L4 = 1` when `α = β` -/
private theorem eqb_FL4 (W : WD x F) (hz : ⟪F.N 3, x 6 - x 2⟫ = 0) : F4 x + L4 x = 1 := by
  have h := congrArg (fun v => ⟪F.N 3, v⟫) (id4 F W.H.hO W.H.hR)
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [eqb_n3W hz, hz, F.inner_sub 3 4 6, F.inner_sub 3 0 6, F.zero 3 4 (by decide), F.zero 3 0 (by decide),
    eqb_f32 hz] at h
  have a := F.neg 3 2 (by decide)
  have : (F4 x + L4 x - 1) * F.f 3 (x 2) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h' | h'
  · linarith
  · linarith

/-- `y* = 1` when `α = β` -/
private theorem eqb_ys (hz : ⟪F.N 3, x 6 - x 2⟫ = 0) : ys F = 1 := by
  have a := F.neg 3 2 (by decide)
  unfold ys s3 Jv sJ
  rw [inner_sub_right, real_inner_smul_right, hz, eqb_n3W hz, F.inner_sub 3 0 2, F.zero 3 0 (by decide)]
  rw [mul_zero, sub_zero, zero_sub]; exact div_self (ne_of_gt (by linarith))

private theorem eqb_f53 (F : S0xFac 9 s0x_S24 x) : F.f 5 (x 3) = pp x * F.f 5 (x 0) := by
  have h := f5 F 0
  rw [tv0, nW5f F] at h
  linarith

private theorem eqb_f55 (W : WD x F) : F.f 5 (x 5) = F5 x * F.f 5 (x 3) + L5 x * F.f 5 (x 0) := by
  have h := congrArg (fun v => ⟪F.N 5, v⟫) (id3 F W.H.hhp W.H.hwall)
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [nW5f F, F.inner_sub 5 5 2, F.inner_sub 5 0 2, F.zero 5 2 (by decide)] at h
  linarith

private theorem eqb_f54 (W : WD x F) : F.f 5 (x 4) = F4 x * F.f 5 (x 3) + L4 x * F.f 5 (x 0) := by
  have h := congrArg (fun v => ⟪F.N 5, v⟫) (id4 F W.H.hO W.H.hR)
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [nW5f F, nE5 F, F.inner_sub 5 4 6, F.inner_sub 5 0 6, F.zero 5 6 (by decide)] at h
  linarith

theorem eqb_a32 (F : S0xFac 9 s0x_S24 x) : ⟪x 3 - x 2, x 6 - x 2⟫ = lam x * DD x := by
  rw [show x 3 - x 2 = WallEdges.Wv x + lam x • (x 6 - x 2) by unfold WallEdges.Wv; abel,
    inner_add_left, real_inner_smul_left, hWE F]
  unfold DD; ring

private theorem eqb_a63 (F : S0xFac 9 s0x_S24 x) : ⟪x 6 - x 3, x 6 - x 2⟫ = (1 - lam x) * DD x := by
  rw [show x 6 - x 3 = (x 6 - x 2) - (x 3 - x 2) by abel, inner_sub_left (x 6 - x 2) (x 3 - x 2), eqb_a32 F]
  unfold DD; ring

private theorem eqb_a05 (W : WD x F) (hz : ⟪F.N 3, x 6 - x 2⟫ = 0) :
    ⟪x 0 - x 5, x 6 - x 2⟫ = F5 x * chi x := by
  have FL := eqb_FL5 W hz
  have hc : ⟪x 0 - x 2, x 6 - x 2⟫ = chi x := by rw [real_inner_comm]; rfl
  have h5 : ⟪x 5 - x 2, x 6 - x 2⟫ = L5 x * chi x := by
    rw [id3 F W.H.hhp W.H.hwall, inner_add_left, real_inner_smul_left, real_inner_smul_left, hWE F, hc]; ring
  rw [show x 0 - x 5 = (x 0 - x 2) - (x 5 - x 2) by abel, inner_sub_left (x 0 - x 2) (x 5 - x 2), hc, h5]
  linear_combination (-chi x) * FL

private theorem eqb_a40 (W : WD x F) (hz : ⟪F.N 3, x 6 - x 2⟫ = 0) :
    ⟪x 4 - x 0, x 6 - x 2⟫ = K4 x * DD x + F4 x * (DD x - chi x) := by
  have FL := eqb_FL4 W hz
  have hc : ⟪x 0 - x 2, x 6 - x 2⟫ = chi x := by rw [real_inner_comm]; rfl
  have h06 : ⟪x 0 - x 6, x 6 - x 2⟫ = chi x - DD x := by
    rw [show x 0 - x 6 = (x 0 - x 2) - (x 6 - x 2) by abel, inner_sub_left (x 0 - x 2) (x 6 - x 2), hc]; rfl
  have h4 : ⟪x 4 - x 6, x 6 - x 2⟫ = K4 x * DD x + L4 x * (chi x - DD x) := by
    rw [id4 F W.H.hO W.H.hR, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hWE F, h06]
    unfold DD; ring
  rw [show x 4 - x 0 = ((x 4 - x 6) + (x 6 - x 2)) - (x 0 - x 2) by abel,
    inner_sub_left ((x 4 - x 6) + (x 6 - x 2)) (x 0 - x 2), inner_add_left (x 4 - x 6) (x 6 - x 2), h4, hc,
    show ⟪x 6 - x 2, x 6 - x 2⟫ = DD x from rfl]
  linear_combination (chi x - DD x) * FL

private theorem eqb_w32 (F : S0xFac 9 s0x_S24 x) : ⟪x 3 - x 2, WallEdges.Wv x⟫ = QQ x := by
  rw [show x 3 - x 2 = WallEdges.Wv x + lam x • (x 6 - x 2) by unfold WallEdges.Wv; abel,
    inner_add_left, real_inner_smul_left, hWE' F]
  unfold QQ; ring

/-- a split row whose determinant is strict at the first level (sign `σ = det3 N3 N2 T`). -/
theorem splitRowN {dep e N T Y d2 N3 N2 : ℝ³} (s : ℝ)
    (hdep : LexPos3 (s * ⟪dep, T⟫) (s * ⟪dep, Y⟫) (s * ⟪dep, d2⟫))
    (hN3 : ⟪N, N3⟫ = 0) (hN2 : ⟪N, N2⟫ = 0) (hT3 : ⟪T, N3⟫ = 0)
    (hNT : 0 < ⟪N, T⟫) (hTN2 : 0 < ⟪T, N2⟫) (hrow : s * ⟪e, N3⟫ < 0) :
    ∃ s' : ℝ, LexPos3 (s' * ⟪dep, T⟫) (s' * ⟪dep, Y⟫) (s' * ⟪dep, d2⟫) ∧
      LexPos3 (Minimality.det3 N3 N2 T * s' * Minimality.det3 e N T)
        (Minimality.det3 N3 N2 T * s' * Minimality.det3 e N Y)
        (Minimality.det3 N3 N2 T * s' * Minimality.det3 e N d2) := by
  refine ⟨s, hdep, Or.inl ?_⟩
  have k : Minimality.det3 N3 N2 T * s * Minimality.det3 e N T =
      s * (⟪N, T⟫ * (⟪e, N2⟫ * ⟪T, N3⟫ - ⟪e, N3⟫ * ⟪T, N2⟫)) := by
    have := Gen.det3_mul_det3_ortho e N T N3 N2 T
    rw [hN3, hN2] at this
    linear_combination s * this
  rw [k, hT3]
  have := mul_pos (mul_pos (neg_pos.2 hrow) hNT) hTN2
  linarith

def patT4 : Fin 9 → Bool := fun t => decide (t = 0 ∨ t = 2 ∨ t = 3 ∨ t = 6)
def patT5 : Fin 9 → Bool := fun t => decide (t = 1 ∨ t = 3 ∨ t = 4 ∨ t = 8)
theorem cT4_ok : S0xCycOK s0x_S24 cT4 patT4 := by unfold S0xCycOK; decide
private theorem cT5_ok : S0xCycOK s0x_S24 cT5 patT5 := by unfold S0xCycOK; decide

private theorem rowsF1 : ∀ i j : Fin 5, i ≠ 1 → (j = i ∨ j = i + 1) → j ≠ 3 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := by decide
theorem rowsZ1 : ∀ i j : ZMod 5, i ≠ 1 → (j = i ∨ j = i + 1) → j ≠ 3 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := rowsF1

theorem up_of {pat : Fin 9 → Bool} {a b c : Fin 9 → ℝ}
    (h : ∀ t, LexPos3 (if pat t then a t else -a t) (if pat t then b t else -b t) (if pat t then c t else -c t))
    {t : Fin 9} (ht : pat t = true) : LexPos3 (a t) (b t) (c t) := by
  have := h t; simp only [ht, ↓reduceIte] at this; exact this
theorem dn_of {pat : Fin 9 → Bool} {a b c : Fin 9 → ℝ}
    (h : ∀ t, LexPos3 (if pat t then a t else -a t) (if pat t then b t else -b t) (if pat t then c t else -c t))
    {t : Fin 9} (ht : pat t = false) : LexPos3 (-a t) (-b t) (-c t) := by
  have := h t; simp only [ht, Bool.false_eq_true, ↓reduceIte] at this; exact this

set_option maxHeartbeats 2000000 in
/-- **(3) case `α = β`** (A54 sec. 2b): views along `±(x6 - x2)`, tilted by `W` and `x0 - x1`. -/
private theorem resA_eq (T : TS x F) (hz : ⟪F.N 3, x 6 - x 2⟫ = 0) : Gen.LexAny F ∨ Gen.SplitAny F := by
  have W := T.W
  have H := W.H
  have hS := H.hS
  have hF5 := F5_pos F H.hhp
  have hF4 := F4_pos F H.hO H.hR H.hC
  have hL5 := L5_pos F H.hhp H.hwall
  have hL4 := L4_pos F H.hO H.hR
  have hK4 := K4_nonneg F H.hO H.hR H.hC H.h4
  have hDD : 0 < DD x := D_pos F
  have hQ : 0 < QQ x := H.Qp
  have hδ := W.hδ
  have hpp : 1 < pp x := by have := T.hlt; rwa [eqb_ys hz] at this
  have a0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have a3 : F.f 5 (x 3) < 0 := F.neg 5 3 (by decide)
  have g : 0 < F.f 5 (x 0) - F.f 5 (x 3) := by
    rw [eqb_f53 F]; have := mul_pos_of_neg_of_neg a0 (sub_neg.2 hpp); linarith
  have d43 : 0 < F.f 5 (x 4) - F.f 5 (x 3) := by
    have e : F.f 5 (x 4) - F.f 5 (x 3) = L4 x * (F.f 5 (x 0) - F.f 5 (x 3)) := by
      rw [eqb_f54 W]; linear_combination F.f 5 (x 3) * eqb_FL4 W hz
    rw [e]; exact mul_pos hL4 g
  have d04 : 0 < F.f 5 (x 0) - F.f 5 (x 4) := by
    have e : F.f 5 (x 0) - F.f 5 (x 4) = F4 x * (F.f 5 (x 0) - F.f 5 (x 3)) := by
      rw [eqb_f54 W]; linear_combination (-F.f 5 (x 0)) * eqb_FL4 W hz
    rw [e]; exact mul_pos hF4 g
  have d53 : 0 < F.f 5 (x 5) - F.f 5 (x 3) := by
    have e : F.f 5 (x 5) - F.f 5 (x 3) = L5 x * (F.f 5 (x 0) - F.f 5 (x 3)) := by
      rw [eqb_f55 W]; linear_combination F.f 5 (x 3) * eqb_FL5 W hz
    rw [e]; exact mul_pos hL5 g
  have d05 : 0 < F.f 5 (x 0) - F.f 5 (x 5) := by
    have e : F.f 5 (x 0) - F.f 5 (x 5) = F5 x * (F.f 5 (x 0) - F.f 5 (x 3)) := by
      rw [eqb_f55 W]; linear_combination (-F.f 5 (x 0)) * eqb_FL5 W hz
    rw [e]; exact mul_pos hF5 g
  -- depths along `E = x6 - x2` and `W`
  have A32 := eqb_a32 F; rw [inner_sub_left] at A32
  have A63 := eqb_a63 F; rw [inner_sub_left] at A63
  have A05 := eqb_a05 W hz; rw [inner_sub_left] at A05
  have A40 := eqb_a40 W hz; rw [inner_sub_left] at A40
  have A21 := C2E_neg F H.hO; rw [inner_sub_left] at A21
  have A61 := C6E_pos F H.hO; rw [inner_sub_left] at A61
  have W32 := eqb_w32 F; rw [inner_sub_left] at W32
  have W02 := haW x; rw [inner_sub_left] at W02
  have W12 := lt12 W (le_refl (0 : ℝ)); rw [tv0] at W12
  have p32 : 0 < lam x * DD x := mul_pos H.lamp hDD
  have p63 : 0 < (1 - lam x) * DD x := mul_pos (by linarith [H.lam1]) hDD
  have p05 : 0 < F5 x * chi x := mul_pos hF5 W.hχ
  have p40 : 0 < K4 x * DD x + F4 x * (DD x - chi x) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hK4 hDD.le) (mul_pos hF4 (sub_pos.2 W.hψ))
  -- facet patterns
  have fac5 : ∀ t : Fin 9, LexPos3 (if patT5 t then ⟪F.N t, x 6 - x 2⟫ else -⟪F.N t, x 6 - x 2⟫)
      (if patT5 t then ⟪F.N t, WallEdges.Wv x⟫ else -⟪F.N t, WallEdges.Wv x⟫)
      (if patT5 t then ⟪F.N t, x 0 - x 1⟫ else -⟪F.N t, x 0 - x 1⟫) := by
    intro t; fin_cases t
    · exact Or.inl (by simpa [patT5] using nE0 F)
    · exact Or.inl (by simpa [patT5] using nE1 F)
    · exact Or.inl (by simpa [patT5] using Tie236.n2_E F)
    · exact Or.inr ⟨by simpa [patT5] using hz, Or.inl (by simpa [patT5] using nW3 F hS)⟩
    · exact Or.inl (by simpa [patT5] using Tie236.n4_E F)
    · exact Or.inr ⟨by simpa [patT5] using nE5 F, Or.inl (by simpa [patT5] using nW5 F hS)⟩
    · exact Or.inl (by simpa [patT5] using nE6 F)
    · exact Or.inr ⟨by simpa [patT5] using Tie236.n7_E F,
        Or.inr ⟨by simpa [patT5] using nW7 F, by simpa [patT5] using n7negA' H⟩⟩
    · exact Or.inl (by simpa [patT5] using nE8 F)
  have fac4 : ∀ t : Fin 9, LexPos3 (if patT4 t then ⟪F.N t, -(x 6 - x 2)⟫ else -⟪F.N t, -(x 6 - x 2)⟫)
      (if patT4 t then ⟪F.N t, WallEdges.Wv x⟫ else -⟪F.N t, WallEdges.Wv x⟫)
      (if patT4 t then ⟪F.N t, x 0 - x 1⟫ else -⟪F.N t, x 0 - x 1⟫) := by
    intro t; fin_cases t
    · exact Or.inl (by simpa [patT4, -neg_sub] using nE0 F)
    · exact Or.inl (by simpa [patT4, -neg_sub] using nE1 F)
    · exact Or.inl (by simpa [patT4, -neg_sub] using Tie236.n2_E F)
    · exact Or.inr ⟨by simpa [patT4, -neg_sub] using hz, Or.inl (by simpa [patT4, -neg_sub] using nW3 F hS)⟩
    · exact Or.inl (by simpa [patT4, -neg_sub] using Tie236.n4_E F)
    · exact Or.inr ⟨by simpa [patT4, -neg_sub] using nE5 F, Or.inl (by simpa [patT4, -neg_sub] using nW5 F hS)⟩
    · exact Or.inl (by simpa [patT4, -neg_sub] using nE6 F)
    · exact Or.inr ⟨by simpa [patT4, -neg_sub] using Tie236.n7_E F,
        Or.inr ⟨by simpa [patT4, -neg_sub] using nW7 F, by simpa [patT4, -neg_sub] using n7negA' H⟩⟩
    · exact Or.inl (by simpa [patT4, -neg_sub] using nE8 F)
  have e5 : ∀ v : Fin 7, ⟪x v - x 0, F.N 5⟫ = F.f 5 (x v) - F.f 5 (x 0) := fun v => by
    rw [real_inner_comm, F.inner_sub]
  have q10 : ⟪x 1 - x 0, F.N 5⟫ = -F.f 5 (x 0) := by
    rw [real_inner_comm, F.inner_sub 5 1 0, F.zero 5 1 (by decide)]; ring
  rcases lt_trichotomy (⟪x 0, x 6 - x 2⟫ - ⟪x 1, x 6 - x 2⟫) 0 with z0 | z0 | z0
  · -- `z0(E) < 0`: lex view `(E, W, A)`, rim `0-1-6-3-5`
    left
    refine gen_closer F cT5 (by norm_num) cT5_inj _ _ hcycT5 (x 6 - x 2) (WallEdges.Wv x) (x 0 - x 1)
      ?_ ?_ [(4, 0), (0, 1), (1, 2), (3, 2)] ?_ (by decide)
    · intro t ht
      exact up_of (pat := patT5) (a := fun t => ⟪F.N t, x 6 - x 2⟫) (b := fun t => ⟪F.N t, WallEdges.Wv x⟫)
        (c := fun t => ⟪F.N t, x 0 - x 1⟫) fac5 (by revert t; decide)
    · intro t ht
      exact dn_of (pat := patT5) (a := fun t => ⟪F.N t, x 6 - x 2⟫) (b := fun t => ⟪F.N t, WallEdges.Wv x⟫)
        (c := fun t => ⟪F.N t, x 0 - x 1⟫) fac5 (by revert t; decide)
    · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ll_of_lt (v := 5) (w := 0) (by linarith)
      · exact ll_of_lt (v := 0) (w := 1) (by linarith)
      · exact ll_of_lt (v := 1) (w := 6) (by linarith)
      · exact ll_of_lt (v := 3) (w := 6) (by linarith)
  · -- `z0(E) = 0`: splits at corner 3
    rcases le_or_gt (⟪x 3, x 6 - x 2⟫ - ⟪x 1, x 6 - x 2⟫) 0 with z3 | z3
    · -- base 12, lex view `(-E, W, A)`
      right
      have b5 : ⟪x 2 - x 1, F.N 5⟫ = 0 := by
        rw [real_inner_comm, F.inner_sub 5 2 1, F.zero 5 2 (by decide), F.zero 5 1 (by decide)]; ring
      have b0 : ⟪x 2 - x 1, F.N 0⟫ = 0 := by
        rw [real_inner_comm, F.inner_sub 0 2 1, F.zero 0 2 (by decide), F.zero 0 1 (by decide)]; ring
      have t5 : ⟪-(x 6 - x 2), F.N 5⟫ = 0 := by rw [inner_neg_left, real_inner_comm, nE5 F, neg_zero]
      have nt : 0 < ⟪x 2 - x 1, -(x 6 - x 2)⟫ := by rw [inner_neg_right, inner_sub_left]; linarith
      have tn : 0 < ⟪-(x 6 - x 2), F.N 0⟫ := by rw [inner_neg_left, real_inner_comm]; linarith [nE0 F]
      refine Gen.splitAny_of_lex3 F (by norm_num) cT4 cT4_inj patT4 cT4_ok (-(x 6 - x 2)) (WallEdges.Wv x)
        (x 0 - x 1) fac4 1 3 (by decide) (by decide) (Minimality.det3 (F.N 5) (F.N 0) (-(x 6 - x 2))) ?_
      intro i hi j hj hjc
      rcases rowsZ1 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩
      · refine splitRowN (dep := x 0 - x 3) (e := x 1 - x 0) (N := x 2 - x 1) (-1) ?_ b5 b0 t5 nt tn
          (by rw [q10]; linarith)
        simp only [inner_neg_right, inner_sub_left]; exact lp_ge (by linarith) (by linarith)
      · refine splitRowN (dep := x 1 - x 3) (e := x 1 - x 0) (N := x 2 - x 1) (-1) ?_ b5 b0 t5 nt tn
          (by rw [q10]; linarith)
        simp only [inner_neg_right, inner_sub_left]; exact lp_ge (by linarith) (by linarith)
      · refine splitRowN (dep := x 2 - x 3) (e := x 3 - x 2) (N := x 2 - x 1) 1 ?_ b5 b0 t5 nt tn
          (by rw [real_inner_comm, F.inner_sub 5 3 2, F.zero 5 2 (by decide)]; linarith)
        simp only [inner_neg_right, inner_sub_left]; exact Or.inl (by linarith)
      · refine splitRowN (dep := x 4 - x 3) (e := x 4 - x 3) (N := x 2 - x 1) (-1) ?_ b5 b0 t5 nt tn
          (by rw [real_inner_comm, F.inner_sub 5 4 3]; linarith)
        simp only [inner_neg_right, inner_sub_left]; exact Or.inl (by linarith)
      · refine splitRowN (dep := x 4 - x 3) (e := x 0 - x 4) (N := x 2 - x 1) (-1) ?_ b5 b0 t5 nt tn
          (by rw [real_inner_comm, F.inner_sub 5 0 4]; linarith)
        simp only [inner_neg_right, inner_sub_left]; exact Or.inl (by linarith)
      · refine splitRowN (dep := x 0 - x 3) (e := x 0 - x 4) (N := x 2 - x 1) (-1) ?_ b5 b0 t5 nt tn
          (by rw [real_inner_comm, F.inner_sub 5 0 4]; linarith)
        simp only [inner_neg_right, inner_sub_left]; exact lp_ge (by linarith) (by linarith)
    · -- base 16, lex view `(E, W, A)`
      right
      have b5 : ⟪x 6 - x 1, F.N 5⟫ = 0 := by
        rw [real_inner_comm, F.inner_sub 5 6 1, F.zero 5 6 (by decide), F.zero 5 1 (by decide)]; ring
      have b1 : ⟪x 6 - x 1, F.N 1⟫ = 0 := by
        rw [real_inner_comm, F.inner_sub 1 6 1, F.zero 1 6 (by decide), F.zero 1 1 (by decide)]; ring
      have t5 : ⟪x 6 - x 2, F.N 5⟫ = 0 := by rw [real_inner_comm, nE5 F]
      have nt : 0 < ⟪x 6 - x 1, x 6 - x 2⟫ := C6E_pos F H.hO
      have tn : 0 < ⟪x 6 - x 2, F.N 1⟫ := by rw [real_inner_comm]; exact nE1 F
      refine Gen.splitAny_of_lex3 F (by norm_num) cT5 cT5_inj patT5 cT5_ok (x 6 - x 2) (WallEdges.Wv x)
        (x 0 - x 1) fac5 1 3 (by decide) (by decide) (Minimality.det3 (F.N 5) (F.N 1) (x 6 - x 2)) ?_
      intro i hi j hj hjc
      rcases rowsZ1 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩
      · refine splitRowN (dep := x 0 - x 3) (e := x 1 - x 0) (N := x 6 - x 1) (-1) ?_ b5 b1 t5 nt tn
          (by rw [q10]; linarith)
        simp only [inner_sub_left]; exact Or.inl (by linarith)
      · refine splitRowN (dep := x 1 - x 3) (e := x 1 - x 0) (N := x 6 - x 1) (-1) ?_ b5 b1 t5 nt tn
          (by rw [q10]; linarith)
        simp only [inner_sub_left]; exact Or.inl (by linarith)
      · refine splitRowN (dep := x 6 - x 3) (e := x 3 - x 6) (N := x 6 - x 1) 1 ?_ b5 b1 t5 nt tn
          (by rw [real_inner_comm, F.inner_sub 5 3 6, F.zero 5 6 (by decide)]; linarith)
        simp only [inner_sub_left]; exact Or.inl (by linarith)
      · refine splitRowN (dep := x 5 - x 3) (e := x 5 - x 3) (N := x 6 - x 1) (-1) ?_ b5 b1 t5 nt tn
          (by rw [real_inner_comm, F.inner_sub 5 5 3]; linarith)
        simp only [inner_sub_left]; exact Or.inl (by linarith)
      · refine splitRowN (dep := x 5 - x 3) (e := x 0 - x 5) (N := x 6 - x 1) (-1) ?_ b5 b1 t5 nt tn
          (by rw [real_inner_comm, F.inner_sub 5 0 5]; linarith)
        simp only [inner_sub_left]; exact Or.inl (by linarith)
      · refine splitRowN (dep := x 0 - x 3) (e := x 0 - x 5) (N := x 6 - x 1) (-1) ?_ b5 b1 t5 nt tn
          (by rw [real_inner_comm, F.inner_sub 5 0 5]; linarith)
        simp only [inner_sub_left]; exact Or.inl (by linarith)
  · -- `z0(E) > 0`: lex view `(-E, W, A)`, rim `0-1-2-3-4`
    left
    refine gen_closer F cT4 (by norm_num) cT4_inj _ _ hcycT4 (-(x 6 - x 2)) (WallEdges.Wv x) (x 0 - x 1)
      ?_ ?_ [(4, 0), (0, 1), (1, 2), (3, 2)] ?_ (by decide)
    · intro t ht
      exact up_of (pat := patT4) (a := fun t => ⟪F.N t, -(x 6 - x 2)⟫) (b := fun t => ⟪F.N t, WallEdges.Wv x⟫)
        (c := fun t => ⟪F.N t, x 0 - x 1⟫) fac4 (by revert t; decide)
    · intro t ht
      exact dn_of (pat := patT4) (a := fun t => ⟪F.N t, -(x 6 - x 2)⟫) (b := fun t => ⟪F.N t, WallEdges.Wv x⟫)
        (c := fun t => ⟪F.N t, x 0 - x 1⟫) fac4 (by revert t; decide)
    · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ll_of_lt (v := 4) (w := 0) (by rw [inner_neg_right, inner_neg_right]; linarith)
      · exact ll_of_lt (v := 0) (w := 1) (by rw [inner_neg_right, inner_neg_right]; linarith)
      · exact ll_of_lt (v := 1) (w := 2) (by rw [inner_neg_right, inner_neg_right]; linarith)
      · exact ll_of_lt (v := 3) (w := 2) (by rw [inner_neg_right, inner_neg_right]; linarith)

/-- **(3)**: residue (a) closes. -/
theorem resA : ResA := by
  intro x F s t h hlt hC
  have W := wd_of psiPos h
  have T := ts_of W hlt hC
  have hL : ¬ Gen.LexAny F := h.1.2.1.1.2.2.2.1
  have hS : ¬ Gen.SplitAny F := h.1.2.1.1.2.2.2.2.1
  have key : Gen.LexAny F ∨ Gen.SplitAny F := by
    rcases lt_trichotomy ⟪F.N 3, x 6 - x 2⟫ 0 with hn | hz | hp
    · exact resA_N T hn
    · exact resA_eq T hz
    · exact resA_P T hp
  rcases key with a | a
  · exact hL a
  · exact hS a

/-- **(4) final**: residue (b) alone gives both walls. -/
theorem walls_of (hB : ResB) : WallN2Edges ∧ WallN4Edges :=
  ⟨wallN2Edges_of_res resA hB, wallN4Edges_of_res resA hB⟩

end Minimality.A54
