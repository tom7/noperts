module

public import Minimality.A54
public import Minimality.G13Assembly2
public import Minimality.A20OrbitMirror

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.T24.Kenobi Minimality.B17 Minimality.LCCell Minimality.TailK2Close Minimality.T24.Corner
open Minimality.H24K.SAT (OB1)
open Minimality.WallEdges Minimality.A47 Minimality.A54

namespace Minimality.A57

/-! # A57: the tangent line and the caps on the N2 wall

The tangent line `T_τ = r0(τ) W - A2 + τ E` (A57 (4)), `r0(τ) = (n3(A2) - τ n3(E)) / n3(W)`,
has `n3(T_τ) = 0`.  The file has the identities of its facet values and of the endpoint `d0 = enD0 x`, the cap
`en_capR` (A57 (10)) and the reflected cap `en_refCap`; none of them needs the sign of `V - U`. -/

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}

/-- `r0(τ) = (n3(A2) - τ n3(E)) / n3(W)` -/
noncomputable def enR0 (F : S0xFac 9 s0x_S24 x) (τ : ℝ) : ℝ :=
  (⟪F.N 3, x 0 - x 2⟫ - τ * ⟪F.N 3, x 6 - x 2⟫) / ⟪F.N 3, WallEdges.Wv x⟫
/-- the tangent view `T_τ = r0(τ) W - A2 + τ E` -/
noncomputable def enT (F : S0xFac 9 s0x_S24 x) (τ : ℝ) : ℝ³ :=
  enR0 F τ • WallEdges.Wv x - (x 0 - x 2) + τ • (x 6 - x 2)

private theorem enT_inner (n : ℝ³) (τ : ℝ) : ⟪n, enT F τ⟫ =
    enR0 F τ * ⟪n, WallEdges.Wv x⟫ - ⟪n, x 0 - x 2⟫ + τ * ⟪n, x 6 - x 2⟫ := by
  unfold enT; rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]

theorem en_a3 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, x 0 - x 2⟫ := by
  rw [F.inner_sub 3 0 2, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)]
theorem en_a3e (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 6 - x 2⟫ < ⟪F.N 3, x 0 - x 2⟫ := by
  rw [F.inner_sub 3 0 2, F.inner_sub 3 6 2, F.zero 3 0 (by decide)]; linarith [F.neg 3 6 (by decide)]

theorem enR0_pos (W : WD x F) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : 0 < enR0 F τ := by
  unfold enR0
  have a := en_a3 F
  have b := en_a3e F
  refine div_pos ?_ (nW3 F W.H.hS)
  nlinarith only [mul_nonneg h0 (sub_pos.2 b).le, mul_nonneg (sub_nonneg.2 h1) a.le, a, b, h1, h0]

section facets
variable (W : WD x F) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1)
include W h0 h1

end facets

/-! ## the split certificate -/

/-! ## A57 sec. 1b-1c: the endpoint, reduced to the metric package `EnMetric` -/

/-- `u = 1/F5 - D5` -/
noncomputable def enU (x : Fin 7 → ℝ³) : ℝ := (1 - L5 x) / F5 x
/-- `v4 = 1/F4 - D4` -/
noncomputable def enV4 (x : Fin 7 → ℝ³) : ℝ := (1 - L4 x) / F4 x
/-- `κ = K4/F4` -/
noncomputable def enKa (x : Fin 7 → ℝ³) : ℝ := K4 x / F4 x
/-- `R = v4 + κ` -/
noncomputable def enRR (x : Fin 7 → ℝ³) : ℝ := enV4 x + enKa x
/-- `d0 = (Q + p δ) / (δ + p P)` -/
noncomputable def enD0 (x : Fin 7 → ℝ³) : ℝ := (QQ x + pp x * dlt x) / (dlt x + pp x * PP x)

/-- the strict tangent residue (A57 (5)) in the orientation `V > U` with the A55 cuts `i >= j`,
`λ > θ` -/
structure StrictTan (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop where
  hp : pp x < ys F
  c5 : 0 < C5 x (ys F)
  c4 : 0 < C4 x (ys F)
  g5 : G5 x (ys F) < 0
  g4 : G4 x (ys F) < 0
  hV : 0 < ⟪F.N 3, x 6 - x 2⟫
  hij : 0 ≤ ⟪x 0 - x 1, x 6 - x 2⟫
  hlt : th x < lam x

theorem en_AA (F : S0xFac 9 s0x_S24 x) : ⟪x 0 - x 2, x 0 - x 2⟫ = PP x + th x * chi x := by
  have h := (gram F).A_J
  unfold PP Jv; rw [← h]; unfold sJ
  rw [inner_sub_right (x 0 - x 2) (x 0 - x 2) (th x • (x 6 - x 2)), real_inner_smul_right, (gram F).hAE]; ring

theorem en_n6 (W : WD x F) (τ : ℝ) :
    ⟪F.N 6, enT F τ⟫ = (-⟪F.N 6, x 6 - x 2⟫) * (enR0 F τ * lam x + lam x / D5 x - τ) := by
  have hL := (L5_pos F W.H.hhp W.H.hwall).ne'
  have hF := (F5_pos F W.H.hhp).ne'
  have hW : ⟪F.N 6, WallEdges.Wv x⟫ = -(lam x * ⟪F.N 6, x 6 - x 2⟫) := by rw [nW_eq F 6, nU6 F]; ring
  have h5 : F5 x * ⟪F.N 6, WallEdges.Wv x⟫ + L5 x * ⟪F.N 6, x 0 - x 2⟫ = 0 := by
    have := congrArg (fun v => ⟪F.N 6, v⟫) (id3 F W.H.hhp W.H.hwall)
    simp only [inner_add_right, real_inner_smul_right] at this
    rw [F.inner_sub 6 5 2, F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at this; linarith
  have hA : ⟪F.N 6, x 0 - x 2⟫ = lam x * ⟪F.N 6, x 6 - x 2⟫ / D5 x := by
    unfold D5; field_simp; rw [hW] at h5; linarith
  rw [enT_inner, hW, hA]; ring

theorem en_n8 (W : WD x F) (τ : ℝ) :
    ⟪F.N 8, enT F τ⟫ = ⟪F.N 8, x 6 - x 2⟫ *
      (enR0 F τ * (1 - lam x) - 1 + τ + ((1 - lam x) + enKa x) / D4 x) := by
  have hL := (L4_pos F W.H.hO W.H.hR).ne'
  have hF := (F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hW : ⟪F.N 8, WallEdges.Wv x⟫ = (1 - lam x) * ⟪F.N 8, x 6 - x 2⟫ := by
    rw [nW_eq F 8, F.inner_sub 8 3 2, F.inner_sub 8 6 2, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]; ring
  have h4 : F4 x * ⟪F.N 8, WallEdges.Wv x⟫ + K4 x * ⟪F.N 8, x 6 - x 2⟫ +
      L4 x * (⟪F.N 8, x 0 - x 2⟫ - ⟪F.N 8, x 6 - x 2⟫) = 0 := by
    have := congrArg (fun v => ⟪F.N 8, v⟫) (id4 F W.H.hO W.H.hR)
    simp only [inner_add_right, real_inner_smul_right] at this
    rw [show x 0 - x 6 = (x 0 - x 2) - (x 6 - x 2) by abel, inner_sub_right (F.N 8) (x 0 - x 2) (x 6 - x 2),
      F.inner_sub 8 4 6,
      F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at this; linarith
  have hA : ⟪F.N 8, x 0 - x 2⟫ = ⟪F.N 8, x 6 - x 2⟫ * (1 - ((1 - lam x) + enKa x) / D4 x) := by
    unfold D4 enKa; field_simp; rw [hW] at h4; linear_combination h4
  rw [enT_inner, hW, hA]; ring

theorem en_r0θ (W : WD x F) : enR0 F (th x) * ys F = 1 := by
  have h3 := (s3_pos W).ne'
  have hw := (nW3 F W.H.hS).ne'
  unfold enR0 ys s3 Jv sJ at *
  rw [inner_sub_right (F.N 3) (x 0 - x 2) (th x • (x 6 - x 2)), real_inner_smul_right] at *; field_simp

/-- `T_θ = Tv(y*) / y*` -/
theorem en_Tθ (W : WD x F) : ys F • enT F (th x) = Tv x (ys F) := by
  have e := en_r0θ W
  unfold enT Tv sT sJ
  rw [smul_add, smul_sub, smul_smul, mul_comm (ys F), e, one_smul]
  module

/-- the `n3` incidence scalars: `n3(W) = n3(A2) - λ n3(E)`, `u n3(A2) = n3(W)`,
`R (n3(A2) - n3(E)) = n3(W) + κ n3(A2)` -/
theorem en_om (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 3, WallEdges.Wv x⟫ = ⟪F.N 3, x 0 - x 2⟫ - lam x * ⟪F.N 3, x 6 - x 2⟫ := by
  rw [nW_eq F 3, F.inner_sub 3 3 2, F.inner_sub 3 0 2, F.zero 3 3 (by decide), F.zero 3 0 (by decide)]

theorem en_ua (W : WD x F) : enU x * ⟪F.N 3, x 0 - x 2⟫ = ⟪F.N 3, WallEdges.Wv x⟫ := by
  have hF := (F5_pos F W.H.hhp).ne'
  have h := congrArg (fun v => ⟪F.N 3, v⟫) (id3 F W.H.hhp W.H.hwall)
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [F.inner_sub 3 5 2, F.zero 3 5 (by decide), F.inner_sub 3 0 2, F.zero 3 0 (by decide)] at h
  rw [F.inner_sub 3 0 2, F.zero 3 0 (by decide)]
  unfold enU; field_simp; linarith

theorem en_Ra (W : WD x F) : enRR x * (⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫) =
    ⟪F.N 3, WallEdges.Wv x⟫ + enKa x * ⟪F.N 3, x 0 - x 2⟫ := by
  have hF := (F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have h := congrArg (fun v => ⟪F.N 3, v⟫) (id4 F W.H.hO W.H.hR)
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [show x 0 - x 6 = (x 0 - x 2) - (x 6 - x 2) by abel, inner_sub_right (F.N 3) (x 0 - x 2) (x 6 - x 2),
    F.inner_sub 3 4 6, F.zero 3 4 (by decide)] at h
  have e : ⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫ = -F.f 3 (x 6) := by
    rw [F.inner_sub 3 0 2, F.inner_sub 3 6 2, F.zero 3 0 (by decide)]; ring
  rw [e] at h
  have h1 : F4 x * enRR x = 1 - L4 x + K4 x := by unfold enRR enV4 enKa; field_simp
  have h2 : F4 x * enKa x = K4 x := by unfold enKa; field_simp
  have : F4 x * (enRR x * (⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫) -
      (⟪F.N 3, WallEdges.Wv x⟫ + enKa x * ⟪F.N 3, x 0 - x 2⟫)) = 0 := by
    linear_combination (⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫) * h1 - ⟪F.N 3, x 0 - x 2⟫ * h2 + h +
      (1 - L4 x) * e
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' hF
  · linarith

/-! ## the metric package: `d0 <= L <= 1`, `θ d0 <= h` (A57 (7)/(8)), the cap (10), `z2 >= z1` at `1` -/

/-- `l0 = -B·J0` -/
noncomputable def enL0 (x : Fin 7 → ℝ³) : ℝ := -⟪Jv x, x 2 - x 1⟫
/-- `W·B` -/
noncomputable def enWB (x : Fin 7 → ℝ³) : ℝ := ⟪WallEdges.Wv x, x 2 - x 1⟫

private theorem en_Tp (F : S0xFac 9 s0x_S24 x) : Tv x (pp x) =
    (mm x + pp x * (1 - th x)) • (x 2 - x 1) + (hh x + pp x * th x) • (x 6 - x 1) := by
  unfold Tv sT sJ; rw [Wv_rep F]; unfold pp; module

private theorem en_TvJ (y : ℝ) : Tv x y = WallEdges.Wv x - y • Jv x := rfl

private theorem en_JC (F : S0xFac 9 s0x_S24 x) : ⟪Jv x, x 6 - x 1⟫ = ⟪Jv x, x 2 - x 1⟫ := by
  have h : ⟪Jv x, x 6 - x 2⟫ = 0 := (gram F).J_E
  rw [show x 6 - x 1 = (x 6 - x 2) + (x 2 - x 1) by abel, inner_add_right, h, zero_add]

theorem en_WC (F : S0xFac 9 s0x_S24 x) : ⟪WallEdges.Wv x, x 6 - x 1⟫ = enWB x := by
  rw [show x 6 - x 1 = (x 6 - x 2) + (x 2 - x 1) by abel, inner_add_right, hWE F, zero_add]; rfl

theorem en_dP (F : S0xFac 9 s0x_S24 x) : dlt x + pp x * PP x = (pp x + mm x + hh x) * enL0 x := by
  have a : ⟪Jv x, WallEdges.Wv x⟫ = -dlt x := (gram F).J_W
  have h1 : ⟪Jv x, Tv x (pp x)⟫ = -dlt x - pp x * PP x := by
    rw [en_TvJ, inner_sub_right, real_inner_smul_right, a]; unfold PP; ring
  rw [en_Tp F, inner_add_right, real_inner_smul_right, real_inner_smul_right, en_JC F] at h1
  unfold enL0; linear_combination h1

theorem en_QP (F : S0xFac 9 s0x_S24 x) : QQ x + pp x * dlt x = (pp x + mm x + hh x) * enWB x := by
  have a : ⟪WallEdges.Wv x, Jv x⟫ = -dlt x := (gram F).W_J
  have h1 : ⟪WallEdges.Wv x, Tv x (pp x)⟫ = QQ x + pp x * dlt x := by
    rw [en_TvJ, inner_sub_right, real_inner_smul_right, a]; unfold QQ; ring
  rw [en_Tp F, inner_add_right, real_inner_smul_right, real_inner_smul_right, en_WC F] at h1
  unfold enWB at *; linear_combination -h1

/-- pure Gram algebra for `θ d0 <= h` (A57 (8), third line) -/
theorem en_algb (ab ac bc X Y p m h θ : ℝ) (hWE : p * ac + m * bc + h * Y = p * ab + m * X + h * bc)
    (hθ : θ * (Y - 2 * bc + X) = ac - bc - ab + X) :
    (Y - 2 * bc + X) * (h * (-(ab - X) + θ * (bc - X)) - θ * (p * ab + m * X + h * bc)) =
      (p + m + h) * ((X - bc) * (-ac) + (ac - ab) * (-bc)) := by
  linear_combination (h * (bc - X) - (p * ab + m * X + h * bc)) * hθ + (X - ab) * hWE

section metric
variable {s t : ℝ} (h : N2Hyp x F s t) (hST : StrictTan x F)
include h hST

end metric

set_option maxHeartbeats 1000000 in
open Minimality.FootView012 in
/-- the A57 cap (10): `R(1+μ) <= p+m-hμ`, with `μ >= 0`, `-B·C <= μ B·B` (A8 package (2): `h012(x4) >= 1`) -/
theorem en_capR {s t : ℝ} (h : N2Hyp x F s t) :
    0 ≤ mu012 x ∧ -Gm x 1 2 ≤ mu012 x * Gm x 1 1 ∧
      enRR x * (1 + mu012 x) ≤ pp x + mm x - hh x * mu012 x := by
  have W := wd_of psiPos h
  have hO := W.H.hO
  obtain ⟨-, h4, -, -⟩ := Minimality.A8.pkg2 h.1 h.2.2.1
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have nA1 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub 1 0 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide)]; ring
  have nB1 : ⟪F.N 1, x 2 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 1 2 1, F.zero 1 1 (by decide)]; linarith [F.neg 1 2 (by decide)]
  have nA5 : ⟪F.N 5, x 0 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 5 0 1, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nA5 (by rw [h0, inner_zero_right]))
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nB1 (by rw [h0, inner_zero_right]))
  have cAB := cs_strict nA1 nB1 hg
  have hMp : 0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := by rw [g00, g11, g01]; linarith
  have hM : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hMp.ne'
  rw [h012_eq F hM 4] at h4
  obtain ⟨y0, y1, y2⟩ := TailK1aClose.yf_obl F 4
  rw [y0, y1, y2] at h4
  have hμM : mu012 x * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) =
      (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) := by
    rw [mu012_eq x]; field_simp
    exact mul_div_cancel_right₀ _ (by intro h0; linarith [hMp])
  have i0 : 0 ≤ -Gm x 0 1 := by rw [g01]; linarith [hO.1]
  have j0 : 0 ≤ -Gm x 0 2 := by rw [g02]; linarith [hO.2.1]
  have k0 : 0 ≤ -Gm x 1 2 := by rw [g12]; linarith [hO.2.2]
  have hX' : 0 < Gm x 1 1 := by rw [g11]; exact hX
  have hg' : 0 < Gm x 0 0 := by rw [g00]; exact hg
  have hnum : 0 ≤ (Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2) :=
    add_nonneg (mul_nonneg (by linarith) j0) (mul_nonneg (by linarith) k0)
  have hμ0 : 0 ≤ mu012 x := by
    rw [mu012_eq x]; exact div_nonneg hnum hMp.le
  have hμX : -Gm x 1 2 ≤ mu012 x * Gm x 1 1 := by
    have e : (mu012 x * Gm x 1 1 + Gm x 1 2) * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) =
        (Gm x 1 1 - Gm x 0 1) * (Gm x 1 1 * (-Gm x 0 2) + (-Gm x 0 1) * (-Gm x 1 2)) := by
      linear_combination Gm x 1 1 * hμM
    have h0 : 0 ≤ (mu012 x * Gm x 1 1 + Gm x 1 2) * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) := by
      rw [e]; exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg hX'.le j0) (mul_nonneg i0 k0))
    have h1 : 0 ≤ mu012 x * Gm x 1 1 + Gm x 1 2 := by
      by_contra hc; push Not at hc; linarith [mul_neg_of_neg_of_pos hc hMp]
    linarith
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hm := mm_pos F W.H.hO W.H.hR
  have hhp := W.H.hhp
  have hF4 := F4_pos F W.H.hO W.H.hR W.H.hC
  have hZ : 0 < pp x + mm x + hh x := by linarith
  have hF4Z : F4 x * (pp x + mm x + hh x) = oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 := by
    unfold F4 pp; unfold pp at hZ; field_simp
  have hR4 : F4 x * enRR x = 1 - (oblX0 x 4 - pp x * F4 x) + (mm x * F4 x - oblX2 x 4) := by
    unfold enRR enV4 enKa L4 K4 pp; field_simp
  have capF : F4 x * (pp x + mm x - enRR x - mu012 x * (hh x + enRR x)) =
      (oblX0 x 4 + oblX2 x 4) - oblX6 x 4 * mu012 x - 1 := by
    linear_combination (-(1 + mu012 x)) * hR4 - mu012 x * hF4Z
  have hc0 : 0 ≤ pp x + mm x - enRR x - mu012 x * (hh x + enRR x) := by
    have : 0 ≤ F4 x * (pp x + mm x - enRR x - mu012 x * (hh x + enRR x)) := by rw [capF]; linarith
    by_contra hc; push Not at hc; linarith [mul_neg_of_pos_of_neg hF4 hc]
  refine ⟨hμ0, hμX, ?_⟩
  have : enRR x * (1 + mu012 x) - (pp x + mm x - hh x * mu012 x) =
      -(pp x + mm x - enRR x - mu012 x * (hh x + enRR x)) := by ring
  linarith

/-- the reflected `A8.pkg2` cap (`A47.u_le` conclusion) with `μ' = ((Y+j)i+(g+j)k)/(gY-j²)` -/
noncomputable def enMu' (x : Fin 7 → ℝ³) : ℝ :=
  ((⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫) * (-⟪x 0 - x 1, x 2 - x 1⟫) +
    (⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫) * (-⟪x 2 - x 1, x 6 - x 1⟫)) /
  (⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ ^ 2)

set_option maxHeartbeats 1000000 in
open Minimality.FootView012 Minimality.T24.Sym in
/-- **the reflected cap at a non-Rupert point**: `A8.pkg2` at the mirror `x ∘ pi24` (`h012 >= 1` at the
mirror's vertex 4 = our vertex 5) gives `u(1+μ') <= p + h - mμ'`. -/
theorem en_refCap {s t : ℝ} (h : N2Hyp x F s t) (hRup : ¬ IsRupert (Finset.univ.image x)) :
    enU x * (1 + enMu' x) ≤ pp x + hh x - mm x * enMu' x := by
  have W := wd_of psiPos h
  have hm := Minimality.G13Assembly2.coreRest_mirror h.1 hRup
  have hY3 : Yf (x ∘ pi24) 3 2 ≤ 1 := by
    rw [(TailK1aClose.yf_obl (sym24 F) 3).2.2, Minimality.A20Mirror.oblX6_pi24_3,
      ← (TailK1aClose.yf_obl F 3).2.1]
    exact h.2.1
  obtain ⟨-, h4, -, -⟩ := Minimality.A8.pkg2 hm hY3
  have g00 : Gm (x ∘ pi24) 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have g11 : Gm (x ∘ pi24) 1 1 = ⟪x 6 - x 1, x 6 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have g01 : Gm (x ∘ pi24) 0 1 = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have g02 : Gm (x ∘ pi24) 0 2 = ⟪x 0 - x 1, x 2 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have g12 : Gm (x ∘ pi24) 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := by simp [Gm, Minimality.CoverOB1.frameGram, pi24, real_inner_comm]
  have nA0 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub 0 0 1, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; ring
  have nC0 : ⟪F.N 0, x 6 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 0 6 1, F.zero 0 1 (by decide)]; linarith [F.neg 0 6 (by decide)]
  have nA5 : ⟪F.N 5, x 0 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 5 0 1, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nA5 (by rw [h0, inner_zero_right]))
  have cAC := cs_strict nA0 nC0 hg
  have hMp : 0 < Gm (x ∘ pi24) 0 0 * Gm (x ∘ pi24) 1 1 - Gm (x ∘ pi24) 0 1 ^ 2 := by
    rw [g00, g11, g01]; linarith
  have hM : M22_012 (x ∘ pi24) ≠ 0 := by rw [M22_012_eq]; exact hMp.ne'
  rw [h012_eq (sym24 F) hM 4] at h4
  obtain ⟨y0, y1, y2⟩ := TailK1aClose.yf_obl (sym24 F) 4
  rw [y0, y1, y2, oblX0_comp_pi24, oblX2_comp_pi24, oblX6_comp_pi24, pi24_4] at h4
  have hμM : mu012 (x ∘ pi24) * (Gm (x ∘ pi24) 0 0 * Gm (x ∘ pi24) 1 1 - Gm (x ∘ pi24) 0 1 ^ 2) =
      (Gm (x ∘ pi24) 1 1 - Gm (x ∘ pi24) 0 1) * (-Gm (x ∘ pi24) 0 2) +
      (Gm (x ∘ pi24) 0 0 - Gm (x ∘ pi24) 0 1) * (-Gm (x ∘ pi24) 1 2) := by
    rw [mu012_eq (x ∘ pi24)]; field_simp
    exact mul_div_cancel_right₀ _ (by intro h0; linarith [hMp])
  rw [g00, g11, g01, g02, g12] at hμM
  rw [g00, g11, g01] at hMp
  have hμ' : mu012 (x ∘ pi24) = enMu' x := by
    unfold enMu'; rw [eq_div_iff hMp.ne']; linear_combination hμM
  rw [hμ'] at h4
  -- coordinates of `x5`
  have hhp := W.H.hhp
  have hwall := W.H.hwall
  have e5 := Minimality.T24.M4.eq5 F
  have c1 : oblX0 x 5 = F5 x * oblX0 x 3 + L5 x := by unfold L5; ring
  have c3 : oblX6 x 5 = F5 x * hh x := by unfold F5; field_simp
  have c2 : oblX2 x 5 = F5 x * mm x - L5 x + 1 := by
    unfold L5
    linear_combination e5 - F5 x * hwall + omega5 x * c3
  have hF5 := F5_pos F hhp
  have key : F5 x * (pp x + hh x - mm x * enMu' x - enU x * (1 + enMu' x)) =
      (oblX0 x 5 + oblX6 x 5) - oblX2 x 5 * enMu' x - 1 := by
    rw [c1, c2, c3]; unfold enU pp; field_simp; ring
  by_contra hc; push Not at hc
  linarith only [mul_neg_of_pos_of_neg hF5 (by linarith : pp x + hh x - mm x * enMu' x - enU x * (1 + enMu' x) < 0),
    hc, h4, key, hF5]

end Minimality.A57
