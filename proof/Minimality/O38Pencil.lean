module

public import Minimality.B17Bridge
public import Minimality.A33Rows
public import Minimality.A34
public import Minimality.Type24VVFree
public import Minimality.Type24ViewGen
public import Minimality.SeamT1Neg

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.B17Bridge
open Minimality.H38

namespace Minimality.O38Pencil

variable {x : Fin 7 → ℝ³}

/-! ## Gram data `A = x0-x1, B = x2-x1, C = x6-x1` -/

noncomputable def gG (x : Fin 7 → ℝ³) : ℝ := ⟪x 0 - x 1, x 0 - x 1⟫
noncomputable def gX (x : Fin 7 → ℝ³) : ℝ := ⟪x 2 - x 1, x 2 - x 1⟫
noncomputable def gY (x : Fin 7 → ℝ³) : ℝ := ⟪x 6 - x 1, x 6 - x 1⟫
noncomputable def gI (x : Fin 7 → ℝ³) : ℝ := -⟪x 0 - x 1, x 2 - x 1⟫
noncomputable def gJ (x : Fin 7 → ℝ³) : ℝ := -⟪x 0 - x 1, x 6 - x 1⟫
noncomputable def gK (x : Fin 7 → ℝ³) : ℝ := -⟪x 2 - x 1, x 6 - x 1⟫
noncomputable def gS (x : Fin 7 → ℝ³) : ℝ := gX x * gY x - gK x ^ 2
noncomputable def gD (x : Fin 7 → ℝ³) : ℝ :=
  gG x * gS x - gY x * gI x ^ 2 - 2 * gI x * gJ x * gK x - gX x * gJ x ^ 2
noncomputable def muG (x : Fin 7 → ℝ³) : ℝ :=
  (gI x * (gY x + gK x) + gJ x * (gX x + gK x)) / gS x

private theorem gD_eq :
    gD x = det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ^ 2 := by
  rw [Minimality.SeamT1Neg.gram_det3]
  simp only [gD, gS, gG, gX, gY, gI, gJ, gK]
  rw [real_inner_comm (x 6 - x 1) (x 0 - x 1)]
  ring

theorem gD_pos (F : S0xFac 9 s0x_S24 x) : 0 < gD x := by
  rw [gD_eq]
  exact pow_pos (abs_pos.2 (det3_e026_ne F)) 2 |>.trans_eq (sq_abs _)

theorem gG_pos (F : S0xFac 9 s0x_S24 x) : 0 < gG x := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  exact real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))
theorem gX_pos (F : S0xFac 9 s0x_S24 x) : 0 < gX x := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  exact real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))
theorem gY_pos (F : S0xFac 9 s0x_S24 x) : 0 < gY x := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  exact real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))

theorem gS_pos (F : S0xFac 9 s0x_S24 x) : 0 < gS x := by
  by_contra hS
  push Not at hS
  set V : ℝ³ := gY x • (x 2 - x 1) + gK x • (x 6 - x 1) with hV
  have hVV : ⟪V, V⟫ = gY x * gS x := by
    simp only [hV, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (x 2 - x 1) (x 6 - x 1)]
    simp only [gS, gX, gY, gK] at *
    ring
  have h0 : ⟪V, V⟫ ≤ 0 := by rw [hVV]; exact mul_nonpos_of_nonneg_of_nonpos (gY_pos F).le hS
  have hV0 : V = 0 := inner_self_eq_zero.1 (le_antisymm h0 (real_inner_self_nonneg))
  have hd : det3 (x 0 - x 1) V (x 6 - x 1) = gY x * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp only [hV, det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hV0] at hd
  have : det3 (x 0 - x 1) 0 (x 6 - x 1) = 0 := by simp [det3_expand]
  rw [this] at hd
  exact (mul_ne_zero (gY_pos F).ne' (det3_e026_ne F)) hd.symm

/-! ## The pencil `Z(h) = G⁻¹ (h, 1, 1)` -/

noncomputable def aZ (x : Fin 7 → ℝ³) (h : ℝ) : ℝ :=
  (gS x * h + gI x * (gY x + gK x) + gJ x * (gX x + gK x)) / gD x
noncomputable def bZ (x : Fin 7 → ℝ³) (h : ℝ) : ℝ :=
  (gY x + gK x + (gY x * gI x + gK x * gJ x) * aZ x h) / gS x
noncomputable def cZ (x : Fin 7 → ℝ³) (h : ℝ) : ℝ :=
  (gX x + gK x + (gK x * gI x + gX x * gJ x) * aZ x h) / gS x
noncomputable def Zv (x : Fin 7 → ℝ³) (h : ℝ) : ℝ³ := capView x (aZ x h) (bZ x h) (cZ x h)

theorem gram_rows (F : S0xFac 9 s0x_S24 x) (h : ℝ) :
    gG x * aZ x h - gI x * bZ x h - gJ x * cZ x h = h ∧
    -gI x * aZ x h + gX x * bZ x h - gK x * cZ x h = 1 ∧
    -gJ x * aZ x h - gK x * bZ x h + gY x * cZ x h = 1 := by
  have hS := (gS_pos F).ne'
  have hD := (gD_pos F).ne'
  have hS' : gS x = gX x * gY x - gK x ^ 2 := rfl
  have hD' : gD x = gG x * gS x - gY x * gI x ^ 2 - 2 * gI x * gJ x * gK x - gX x * gJ x ^ 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [bZ, cZ]
    field_simp
    simp only [aZ]
    field_simp
    rw [hD', hS']
    ring
  · simp only [bZ, cZ]
    field_simp
    rw [hS']
    ring
  · simp only [bZ, cZ]
    field_simp
    rw [hS']
    ring

private theorem inner_Z (h : ℝ) (y : ℝ³) :
    ⟪y, Zv x h⟫ = aZ x h * ⟪y, x 0 - x 1⟫ + bZ x h * ⟪y, x 2 - x 1⟫ + cZ x h * ⟪y, x 6 - x 1⟫ :=
  Minimality.VVFree.inner_capView_split y _ _ _

theorem zA (F : S0xFac 9 s0x_S24 x) (h : ℝ) : ⟪x 0 - x 1, Zv x h⟫ = h := by
  rw [inner_Z]
  have := (gram_rows F h).1
  simp only [gG, gI, gJ] at this
  linarith
theorem zB (F : S0xFac 9 s0x_S24 x) (h : ℝ) : ⟪x 2 - x 1, Zv x h⟫ = 1 := by
  rw [inner_Z, real_inner_comm (x 0 - x 1) (x 2 - x 1)]
  have := (gram_rows F h).2.1
  simp only [gX, gI, gK] at this
  linarith
theorem zC (F : S0xFac 9 s0x_S24 x) (h : ℝ) : ⟪x 6 - x 1, Zv x h⟫ = 1 := by
  rw [inner_Z, real_inner_comm (x 0 - x 1) (x 6 - x 1), real_inner_comm (x 2 - x 1) (x 6 - x 1)]
  have := (gram_rows F h).2.2
  simp only [gY, gJ, gK] at this
  linarith

/-- the depth of the vertex `v` relative to `x 1` at the pencil view. -/
theorem zdepth (F : S0xFac 9 s0x_S24 x) (h : ℝ) (v : Fin 7) :
    ⟪x v - x 1, Zv x h⟫ = Yf x v 0 * h + Yf x v 1 + Yf x v 2 := by
  have e := hxY F v
  rw [e, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    zA F, zB F, zC F]
  ring

theorem zdiff (h : ℝ) (u v : Fin 7) :
    ⟪x u - x v, Zv x h⟫ = ⟪x u - x 1, Zv x h⟫ - ⟪x v - x 1, Zv x h⟫ := by
  rw [← inner_sub_left]; congr 1; abel

/-- bilinear expansion in the frame -/
theorem inner_comb (a b c u v t : ℝ) :
    ⟪a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1), u • (x 0 - x 1) + v • (x 2 - x 1) + t • (x 6 - x 1)⟫ =
      a * u * gG x - (a * v + b * u) * gI x - (a * t + c * u) * gJ x + b * v * gX x - (b * t + c * v) * gK x
        + c * t * gY x := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, gG, gI, gJ, gX, gK, gY,
    real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1),
    real_inner_comm (x 2 - x 1) (x 6 - x 1)]
  ring

theorem gI_nn (hO : OB1 x) : 0 ≤ gI x := by have := hO.1; unfold gI; linarith
theorem gJ_nn (hO : OB1 x) : 0 ≤ gJ x := by have := hO.2.1; unfold gJ; linarith
theorem gK_nn (hO : OB1 x) : 0 ≤ gK x := by have := hO.2.2; unfold gK; linarith

theorem aZ_pos (F : S0xFac 9 s0x_S24 x) {h : ℝ} (hh : -muG x < h) : 0 < aZ x h := by
  have hS := gS_pos F
  have e : gS x * h + gI x * (gY x + gK x) + gJ x * (gX x + gK x) = gS x * (h + muG x) := by
    unfold muG; field_simp; ring
  unfold aZ
  rw [e]
  exact div_pos (mul_pos hS (by linarith)) (gD_pos F)

theorem bZ_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) {h : ℝ} (hh : -muG x < h) : 0 < bZ x h := by
  have := aZ_pos F hh
  have hY := gY_pos F
  have := gI_nn hO; have := gJ_nn hO; have := gK_nn hO
  unfold bZ
  apply div_pos _ (gS_pos F)
  have : 0 ≤ (gY x * gI x + gK x * gJ x) * aZ x h := by positivity
  linarith

theorem cZ_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) {h : ℝ} (hh : -muG x < h) : 0 < cZ x h := by
  have := aZ_pos F hh
  have hX := gX_pos F
  have := gI_nn hO; have := gJ_nn hO; have := gK_nn hO
  unfold cZ
  apply div_pos _ (gS_pos F)
  have : 0 ≤ (gK x * gI x + gX x * gJ x) * aZ x h := by positivity
  linarith

/-- `h - 1` as a linear form in the coordinates -/
private theorem hm1_eq (F : S0xFac 9 s0x_S24 x) (h : ℝ) :
    h - 1 = aZ x h * (gG x + gI x) - bZ x h * (gX x + gI x) + cZ x h * (gK x - gJ x) := by
  obtain ⟨r1, r2, -⟩ := gram_rows F h
  linarith

/-- pure core of the facet-7 sign -/
theorem f7_pure {g i j k X p q r w h α β γ : ℝ} (hi : 0 ≤ i) (hk : 0 ≤ k) (hw : 0 < w) (hg : 0 < g)
    (hwp : w * p = q + r - 1) (hq : q ≤ 1) (hr : 1 < r) (hbox : w * (X + i) ≤ g + i)
    (hcrown : 0 ≤ p * (g - w * i) + (q - 1) * (w * X - i) - r * (j + w * k))
    (hu : 0 < g - 2 * w * i + w ^ 2 * X) (hβ : 0 < β) (hγ : 0 < γ) (hh : h < 1)
    (hrow : h - 1 = α * (g + i) - β * (X + i) + γ * (k - j)) : w * α < β + γ := by
  by_contra hc
  push Not at hc
  have s1 : w * r * (j + w * k) ≤ r * (g - w * i) := by
    have e1 : w * (p * (g - w * i) + (q - 1) * (w * X - i) - r * (j + w * k)) ≥ 0 := mul_nonneg hw.le hcrown
    have e2 : (1 - q) * (g - 2 * w * i + w ^ 2 * X) ≥ 0 := mul_nonneg (by linarith) hu.le
    have e4 : w * p * (g - w * i) = (q + r - 1) * (g - w * i) := by rw [hwp]
    nlinarith [e1, e2, e4]
  have s2 : w * (j + w * k) ≤ g - w * i := by
    by_contra hn
    push Not at hn
    nlinarith [mul_lt_mul_of_pos_left hn (by linarith : (0:ℝ) < r)]
  have s3 : 0 ≤ g + i - w * j + w * k := by
    nlinarith [mul_nonneg hw.le hk, mul_nonneg hw.le hi, mul_nonneg hw.le (mul_nonneg hw.le hk)]
  have s4 : 0 ≤ (g + i) - w * (X + i) := by linarith
  have s5 : 0 ≤ (β + γ) * (g + i) - w * β * (X + i) + w * γ * (k - j) := by
    nlinarith [mul_nonneg hβ.le s4, mul_nonneg hγ.le s3]
  have s6 : w * (h - 1) < 0 := mul_neg_of_pos_of_neg hw (by linarith)
  have s7 : w * (h - 1) = w * α * (g + i) - w * β * (X + i) + w * γ * (k - j) := by rw [hrow]; ring
  have hgi : 0 < g + i := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hc hgi.le]

/-! ## facet values on the pencil -/

/-- `F_t(h) = n_t(Z(h))`. -/
noncomputable def Fv (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (h : ℝ) : ℝ := ⟪F.N t, Zv x h⟫

theorem Fv_eq (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (h : ℝ) :
    Fv F t h = F.f t (x 0) * aZ x h - F.f t (x 1) * aZ x h + (F.f t (x 2) - F.f t (x 1)) * bZ x h +
      (F.f t (x 6) - F.f t (x 1)) * cZ x h := by
  unfold Fv Zv
  rw [Minimality.VVFree.inner_N_capView]
  simp only [Minimality.VVFree.capFac]
  ring

/-- the interval (1) -/
def In1 (x : Fin 7 → ℝ³) (h : ℝ) : Prop := -muG x < h ∧ -omega3 x < h ∧ h < 1

theorem F0_neg (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) {h : ℝ} (hh : In1 x h) : Fv F 0 h < 0 := by
  rw [Fv_eq, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
  have := F.neg 0 6 (by decide)
  have := cZ_pos F hO hh.1
  nlinarith

private theorem F1_neg (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) {h : ℝ} (hh : In1 x h) : Fv F 1 h < 0 := by
  rw [Fv_eq, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
  have := F.neg 1 2 (by decide)
  have := bZ_pos F hO hh.1
  nlinarith

theorem F5_neg (F : S0xFac 9 s0x_S24 x) {h : ℝ} (hh : In1 x h) : Fv F 5 h < 0 := by
  rw [Fv_eq, F.zero 5 6 (by decide), F.zero 5 1 (by decide), F.zero 5 2 (by decide)]
  have := F.neg 5 0 (by decide)
  have := aZ_pos F hh.1
  nlinarith

/-- `F_7 = c7 (beta + gamma - w alpha)`, `c7 = -f7(x1) > 0`. -/
private theorem F7_eq (F : S0xFac 9 s0x_S24 x) (h : ℝ) :
    Fv F 7 h = (-F.f 7 (x 1)) * (bZ x h + cZ x h - omega3 x * aZ x h) := by
  have hp := p_pos F
  have hwp := w_mul_p F
  have e := congrArg (fun y => ⟪F.N 7, y⟫) (hxY F 3)
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at e
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e
  have hA : F.f 7 (x 0) - F.f 7 (x 1) = -(-F.f 7 (x 1)) * omega3 x := by
    have : Yf x 3 0 * (F.f 7 (x 0) - F.f 7 (x 1)) = Yf x 3 0 * (-(-F.f 7 (x 1)) * omega3 x) := by
      linear_combination (-1) * e + (-F.f 7 (x 1)) * hwp
    exact mul_left_cancel₀ hp.ne' this
  rw [Fv_eq, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
  linear_combination (aZ x h) * hA

theorem c7_pos (F : S0xFac 9 s0x_S24 x) : 0 < -F.f 7 (x 1) := neg_pos.2 (F.neg 7 1 (by decide))

theorem hcrown_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) :
    0 ≤ Yf x 3 0 * (gG x - omega3 x * gI x) + (Yf x 3 1 - 1) * (omega3 x * gX x - gI x) -
      Yf x 3 2 * (gJ x + omega3 x * gK x) := by
  have hCR := h38_dom hF
  have hr := h38_hr hF
  have cd := (Minimality.A11.crown_data_of_rgt1 hCR hr).2.2.2.1
  have h2 := cd.2.1
  have e : x 3 - x 2 = Yf x 3 0 • (x 0 - x 1) + (Yf x 3 1 - 1) • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
    have := hxY F 3
    have e2 : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
    rw [e2, this]; module
  have hb : Minimality.C2E9.bE9 x = (1:ℝ) • (x 0 - x 1) + omega3 x • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by
    simp only [Minimality.C2E9.bE9, capView]
  have : 0 ≤ ⟪x 3 - x 2, Minimality.C2E9.bE9 x⟫ := by
    rw [inner_sub_left]; linarith
  rw [e, hb, inner_comb] at this
  linarith

private theorem hu_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) {w : ℝ} :
    0 < gG x - 2 * w * gI x + w ^ 2 * gX x := by
  have hcs := cs_strict F hO
  have hX := gX_pos F
  have e : gI x ^ 2 < gG x * gX x := by simp only [gI, gG, gX]; nlinarith
  have : 0 < gX x * (gG x - 2 * w * gI x + w ^ 2 * gX x) := by nlinarith [sq_nonneg (w * gX x - gI x)]
  exact pos_of_mul_pos_right this hX.le

/-- `gate23_of_b17` on `H38Facts` (via `ca_cut`; no box row). -/
private theorem gate23_h38 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : H38Facts x F s t)
    (hik : ⟪x 0 - x 1, x 2 - x 1⟫ < ⟪x 2 - x 1, x 6 - x 1⟫)
    (hKL : F.f 6 (x 6) ≤ F.f 6 (x 0)) : Gen.LexAny F := by
  have hCR := h38_dom hF
  have hO : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hw := w_pos hCR
  have hp := p_pos F
  have hr : 0 < Yf x 3 2 := by linarith [h38_hr hF]
  have hq := h38_hq hF
  have hwp := w_mul_p F
  have hx3 := hxY F 3
  obtain ⟨-, -, -, hRH⟩ := Minimality.A33Rows.crown_pack hCR (h38_hr hF)
  have hmr := (mirror_rows hCR hq).1
  have e2 : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  have hcap : ⟪x 0 - x 1, x 0 - x 6⟫ ≤ omega3 x * ⟪x 6 - x 1, x 6 - x 0⟫ := by
    have e3 : ⟪x 0 - x 1, x 0 - x 6⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    have e4 : ⟪x 6 - x 1, x 6 - x 0⟫ = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
      rw [real_inner_comm (x 6 - x 1) (x 0 - x 1), ← inner_sub_right]; congr 1
    rw [e3, e4]; linarith
  have hl := hl_of_fac F hCR
  have hik' : 0 < ⟪x 2 - x 1, x 6 - x 0⟫ := by
    have := real_inner_comm (x 0 - x 1) (x 2 - x 1)
    rw [e2, inner_sub_right]
    linarith
  exact Minimality.A34.ca_cut F hO hinj hw hp hr hq hwp hx3 hRH hcap hKL hl hik'

theorem F7_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hh : In1 x h) :
    0 < Fv F 7 h := by
  have hCR := h38_dom hF
  have hO : OB1 x := hCR.1
  rw [F7_eq]
  refine mul_pos (c7_pos F) ?_
  have hbox := hF.hD
  have g00 : Gm x 0 0 = gG x := rfl
  have g01 : Gm x 0 1 = -gI x := by simp only [gI, neg_neg]; rfl
  have g11 : Gm x 1 1 = gX x := rfl
  rw [g00, g01, g11] at hbox
  have := f7_pure (g := gG x) (i := gI x) (j := gJ x) (k := gK x) (X := gX x) (p := Yf x 3 0) (q := Yf x 3 1)
    (r := Yf x 3 2) (w := omega3 x) (h := h) (α := aZ x h) (β := bZ x h) (γ := cZ x h) (gI_nn hO)
    (gK_nn hO) (w_pos hCR) (gG_pos F) (w_mul_p F) (h38_hq hF) (h38_hr hF) (by linarith) (hcrown_of F hF)
    (hu_pos F hO) (bZ_pos F hO hh.1) (cZ_pos F hO hh.1) hh.2.2 (hm1_eq F h)
  linarith

/-! ## `F4 >= 0 -> F8 > 0` (pure core) -/

theorem f8_of_f4_pure {c8 u0 u2 c4 g2 a b c p q r w α β γ : ℝ} (hc8 : 0 < c8) (hu0 : 0 < u0) (hu2 : 0 < u2)
    (hc4 : 0 < c4) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hα : 0 < α)
    (E1 : p * u0 + q * u2 = c8 * (p + q + r - 1)) (E2 : a * u0 + b * u2 = c8 * (a + b + c - 1))
    (E3 : b * g2 = c4 * (a + b + c - 1)) (hw : w * p = q + r - 1) (hF7 : 0 < β + γ - w * α)
    (hadd : 0 < w * a - b - c + 1) (hF4 : 0 ≤ c4 * (α + β + γ) - g2 * β) :
    0 < c8 * (α + β + γ) - u0 * α - u2 * β := by
  have hq : 0 < a * q - b * p := by
    have e : (a * q - b * p) * u2 = c8 * p * (w * a - b - c + 1) := by
      linear_combination a * E1 - p * E2 - (c8 * a) * hw
    have : 0 < (a * q - b * p) * u2 := by rw [e]; positivity
    exact pos_of_mul_pos_left this hu2.le
  have I2 : p * (c8 * (α + β + γ) - u0 * α - u2 * β) = p * c8 * (β + γ - w * α) + u2 * (q * α - p * β) := by
    linear_combination (-α) * E1 + (c8 * α) * hw
  have I1 : b * c4 * (c8 * (α + β + γ) - u0 * α - u2 * β) =
      b * c8 * (c4 * (α + β + γ) - g2 * β) + c4 * u0 * (a * β - b * α) := by
    linear_combination (c8 * β) * E3 - (c4 * β) * E2
  by_cases hc : b * α < a * β
  · have : 0 < b * c4 * (c8 * (α + β + γ) - u0 * α - u2 * β) := by
      rw [I1]; nlinarith [mul_nonneg (mul_pos hb hc8).le hF4, mul_pos (mul_pos hc4 hu0) (sub_pos.2 hc)]
    exact pos_of_mul_pos_right this (mul_pos hb hc4).le
  · push Not at hc
    have h1 : 0 < q * α - p * β := by
      have : p * (a * β) ≤ p * (b * α) := mul_le_mul_of_nonneg_left hc hp.le
      nlinarith [mul_pos hα hq]
    have : 0 < p * (c8 * (α + β + γ) - u0 * α - u2 * β) := by
      rw [I2]; nlinarith [mul_pos (mul_pos hp hc8) hF7, mul_pos hu2 h1]
    exact pos_of_mul_pos_right this hp.le

/-! ## coordinates of the vertices -/

theorem yf_pos' (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : v = 3 ∨ v = 4 ∨ v = 5) :
    0 < Yf x v 0 ∧ 0 < Yf x v 1 ∧ 0 < Yf x v 2 := by
  have T := Minimality.T24.M4.type24OfFac F
  obtain ⟨y0, y1, y2⟩ := yf_obl F v
  rw [y0, y1, y2]
  rcases hv with rfl | rfl | rfl
  · exact ⟨T.X0_pos (v := 3) (by decide), T.X2_pos (v := 3) (by decide), T.X6_pos (v := 3) (by decide)⟩
  · exact ⟨T.X0_pos (v := 4) (by decide), T.X2_pos (v := 4) (by decide), T.X6_pos (v := 4) (by decide)⟩
  · exact ⟨T.X0_pos (v := 5) (by decide), T.X2_pos (v := 5) (by decide), T.X6_pos (v := 5) (by decide)⟩

/-- expansion of a facet value at a vertex in the frame -/
theorem f_expand (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    F.f t (x v) - F.f t (x 1) = Yf x v 0 * (F.f t (x 0) - F.f t (x 1)) + Yf x v 1 * (F.f t (x 2) - F.f t (x 1)) +
      Yf x v 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have e := congrArg (fun y => ⟪F.N t, y⟫) (hxY F v)
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at e
  exact e

theorem F8_pos_of_F4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hh : In1 x h)
    (h4 : 0 ≤ Fv F 4 h) : 0 < Fv F 8 h := by
  have hCR := h38_dom hF
  have hO : OB1 x := hCR.1
  have hα := aZ_pos F hh.1
  have hβ := bZ_pos F hO hh.1
  have hw := w_pos hCR
  have hwp := w_mul_p F
  obtain ⟨hp3, -, -⟩ := yf_pos' F 3 (by decide)
  obtain ⟨ha, hb, -⟩ := yf_pos' F 4 (by decide)
  have f7 := F7_pos F hF hh
  rw [F7_eq] at f7
  have hc7 := c7_pos F
  have f7' : 0 < bZ x h + cZ x h - omega3 x * aZ x h := pos_of_mul_pos_right f7 hc7.le
  -- facet 7 at 4 and at 3
  have e73 := f_expand F 7 3
  have e74 := f_expand F 7 4
  have hA7 : F.f 7 (x 0) - F.f 7 (x 1) = -(-F.f 7 (x 1)) * omega3 x := by
    have : Yf x 3 0 * (F.f 7 (x 0) - F.f 7 (x 1)) = Yf x 3 0 * (-(-F.f 7 (x 1)) * omega3 x) := by
      rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e73
      linear_combination (-1) * e73 + (-F.f 7 (x 1)) * hwp
    exact mul_left_cancel₀ hp3.ne' this
  have f74 := F.neg 7 4 (by decide)
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e74
  have hadd : 0 < omega3 x * Yf x 4 0 - Yf x 4 1 - Yf x 4 2 + 1 := by
    rw [hA7] at e74
    have h1 := F.neg 7 1 (by decide)
    by_contra hn
    push Not at hn
    have : 0 ≤ F.f 7 (x 1) * (omega3 x * Yf x 4 0 - Yf x 4 1 - Yf x 4 2 + 1) :=
      mul_nonneg_of_nonpos_of_nonpos h1.le hn
    nlinarith
  -- facets 8 and 4
  have e83 := f_expand F 8 3
  have e84 := f_expand F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e83
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e84
  have e44 := f_expand F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e44
  have n80 := F.neg 8 0 (by decide)
  have n82 := F.neg 8 2 (by decide)
  have n81 := F.neg 8 1 (by decide)
  have n42 := F.neg 4 2 (by decide)
  have n41 := F.neg 4 1 (by decide)
  have F8e : Fv F 8 h = (-F.f 8 (x 1)) * (aZ x h + bZ x h + cZ x h) - (-F.f 8 (x 0)) * aZ x h -
      (-F.f 8 (x 2)) * bZ x h := by
    rw [Fv_eq, F.zero 8 6 (by decide)]; ring
  have F4e : Fv F 4 h = (-F.f 4 (x 1)) * (aZ x h + bZ x h + cZ x h) - (-F.f 4 (x 2)) * bZ x h := by
    rw [Fv_eq, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]; ring
  rw [F4e] at h4
  rw [F8e]
  have := f8_of_f4_pure (c8 := -F.f 8 (x 1)) (u0 := -F.f 8 (x 0)) (u2 := -F.f 8 (x 2)) (c4 := -F.f 4 (x 1))
    (g2 := -F.f 4 (x 2)) (a := Yf x 4 0) (b := Yf x 4 1) (c := Yf x 4 2) (p := Yf x 3 0) (q := Yf x 3 1)
    (r := Yf x 3 2) (w := omega3 x) (α := aZ x h) (β := bZ x h) (γ := cZ x h)
    (neg_pos.2 n81) (neg_pos.2 n80) (neg_pos.2 n82) (neg_pos.2 n41) ha hb hp3 hα
    (by linear_combination e83) (by linear_combination e84) (by linear_combination e44) hwp f7' hadd h4
  linarith

/-! ## rim lemmas (lex views) -/

/-- facet `t` lex-up at the lex view `(b, d1, d2)` -/
def LP (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³) (t : Fin 9) : Prop :=
  LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d1⟫ ⟪F.N t, d2⟫
/-- facet `t` lex-down -/
def LN (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³) (t : Fin 9) : Prop :=
  LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, d2⟫)
/-- the lex depth triple of the vertex `v` -/
noncomputable def zt (x : Fin 7 → ℝ³) (b d1 d2 : ℝ³) (v : Fin 7) : ℝ × ℝ × ℝ :=
  (⟪x v, b⟫, ⟪x v, d1⟫, ⟪x v, d2⟫)

theorem lexAny_core (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³) {k : ℕ} [NeZero k] (c : ZMod k → Fin 7) (hk : 4 ≤ k)
    (hinj : Function.Injective c) (U Dn : Finset (Fin 9)) (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hU : ∀ t ∈ U, LP F b d1 d2 t) (hD : ∀ t ∈ Dn, LN F b d1 d2 t) (cls : List (List (ℕ × ℕ)))
    (hc : CnfP (fun p : ℕ × ℕ => LexLt3 (zt x b d1 d2 (c p.1)) (zt x b d1 d2 (c p.2))) cls)
    (hok : cnfRU k cls = true) : Gen.LexAny F :=
  ⟨k, inferInstance, c, U, Dn, b, d1, d2, hk, hinj, hcyc, hU, hD,
    robUniLex_of_cnf (fun i => zt x b d1 d2 (c i)) cls hc hok⟩

def rAc : ZMod 4 → Fin 7 := ![2, 5, 3, 6]
def rAU : Finset (Fin 9) := {6, 7}
def rAD : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 8}
theorem rA_cyc : S0xCycUD s0x_S24 rAc rAU rAD := by decide
theorem rA_inj : Function.Injective rAc := by decide
private theorem rA_ok : cnfRU 4 [[(3, 0)], [(0, 1)], [(3, 2)]] = true := by decide

def rBc : ZMod 5 → Fin 7 := ![6, 2, 5, 3, 4]
def rBU : Finset (Fin 9) := {6, 7, 8}
def rBD : Finset (Fin 9) := {0, 1, 2, 3, 4, 5}
theorem rB_cyc : S0xCycUD s0x_S24 rBc rBU rBD := by decide
theorem rB_inj : Function.Injective rBc := by decide
private theorem rB_ok : cnfRU 5 [[(0, 1)], [(1, 2)], [(4, 3), (2, 3)]] = true := by decide

def rCc : ZMod 6 → Fin 7 := ![0, 6, 2, 5, 3, 4]
def rCU : Finset (Fin 9) := {4, 6, 7, 8}
def rCD : Finset (Fin 9) := {0, 1, 2, 3, 5}
private theorem rC_cyc : S0xCycUD s0x_S24 rCc rCU rCD := by decide
private theorem rC_inj : Function.Injective rCc := by decide
private theorem rC_ok : cnfRU 6 [[(0, 1)], [(1, 2)], [(2, 3)], [(5, 4), (3, 4)]] = true := by decide

def rDc : ZMod 4 → Fin 7 := ![6, 2, 3, 4]
def rDU : Finset (Fin 9) := {7, 8}
def rDD : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 6}
private theorem rD_cyc : S0xCycUD s0x_S24 rDc rDU rDD := by decide
private theorem rD_inj : Function.Injective rDc := by decide
private theorem rD_ok : cnfRU 4 [[(0, 1)], [(1, 2)]] = true := by decide

def rEc : ZMod 5 → Fin 7 := ![0, 6, 2, 3, 4]
def rEU : Finset (Fin 9) := {4, 7, 8}
def rED : Finset (Fin 9) := {0, 1, 2, 3, 5, 6}
private theorem rE_cyc : S0xCycUD s0x_S24 rEc rEU rED := by decide
private theorem rE_inj : Function.Injective rEc := by decide
private theorem rE_ok : cnfRU 5 [[(0, 1)], [(1, 2)], [(2, 3)]] = true := by decide

def rFc : ZMod 4 → Fin 7 := ![0, 6, 2, 5]
def rFU : Finset (Fin 9) := {3, 4, 6, 7, 8}
def rFD : Finset (Fin 9) := {0, 1, 2, 5}
private theorem rF_cyc : S0xCycUD s0x_S24 rFc rFU rFD := by decide
private theorem rF_inj : Function.Injective rFc := by decide
private theorem rF_ok : cnfRU 4 [[(0, 1)], [(1, 2)], [(2, 3)]] = true := by decide

def rF7c : ZMod 4 → Fin 7 := ![0, 5, 2, 6]
def rF7U : Finset (Fin 9) := {3, 4, 6, 7, 8}
def rF7D : Finset (Fin 9) := {0, 1, 2, 5}
private theorem rF7_cyc : S0xCycUD s0x_S24 rF7c rF7U rF7D := by decide
private theorem rF7_inj : Function.Injective rF7c := by decide
private theorem rF7_ok : cnfRU 4 [[(0, 1)], [(1, 2)], [(2, 3)]] = true := by decide

def rGc : ZMod 5 → Fin 7 := ![0, 5, 3, 2, 6]
def rGU : Finset (Fin 9) := {3, 4, 7, 8}
def rGD : Finset (Fin 9) := {0, 1, 2, 5, 6}
private theorem rG_cyc : S0xCycUD s0x_S24 rGc rGU rGD := by decide
private theorem rG_inj : Function.Injective rGc := by decide
private theorem rG_ok : cnfRU 5 [[(0, 1)], [(0, 4)], [(4, 3)], [(3, 2)]] = true := by decide

def rHc : ZMod 5 → Fin 7 := ![0, 5, 2, 6, 4]
def rHU : Finset (Fin 9) := {3, 6, 7, 8}
def rHD : Finset (Fin 9) := {0, 1, 2, 4, 5}
private theorem rH_cyc : S0xCycUD s0x_S24 rHc rHU rHD := by decide
private theorem rH_inj : Function.Injective rHc := by decide
private theorem rH_ok : cnfRU 5 [[(4, 3)], [(3, 2)], [(2, 1)]] = true := by decide

def rH7c : ZMod 5 → Fin 7 := ![0, 5, 2, 6, 4]
def rH7U : Finset (Fin 9) := {3, 6, 7, 8}
def rH7D : Finset (Fin 9) := {0, 1, 2, 4, 5}
private theorem rH7_cyc : S0xCycUD s0x_S24 rH7c rH7U rH7D := by decide
private theorem rH7_inj : Function.Injective rH7c := by decide
private theorem rH7_ok : cnfRU 5 [[(0, 1)], [(1, 2)], [(2, 3)]] = true := by decide

def rIc : ZMod 6 → Fin 7 := ![0, 5, 3, 2, 6, 4]
def rIU : Finset (Fin 9) := {3, 7, 8}
def rID : Finset (Fin 9) := {0, 1, 2, 4, 5, 6}
private theorem rI_cyc : S0xCycUD s0x_S24 rIc rIU rID := by decide
private theorem rI_inj : Function.Injective rIc := by decide
private theorem rI_ok : cnfRU 6 [[(0, 1)], [(5, 4)], [(4, 3)], [(3, 2)]] = true := by decide

def rJc : ZMod 6 → Fin 7 := ![0, 5, 2, 6, 3, 4]
def rJU : Finset (Fin 9) := {3, 6, 7}
def rJD : Finset (Fin 9) := {0, 1, 2, 4, 5, 8}
private theorem rJ_cyc : S0xCycUD s0x_S24 rJc rJU rJD := by decide
private theorem rJ_inj : Function.Injective rJc := by decide
private theorem rJ_ok : cnfRU 6 [[(0, 1)], [(1, 2)], [(2, 3)], [(3, 4)]] = true := by decide

section rims
variable (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³)

local notation "Z" => zt x b d1 d2

theorem rA (hu6 : LP F b d1 d2 6) (hu7 : LP F b d1 d2 7) (hd0 : LN F b d1 d2 0) (hd1 : LN F b d1 d2 1) (hd2 : LN F b d1 d2 2) (hd3 : LN F b d1 d2 3) (hd4 : LN F b d1 d2 4) (hd5 : LN F b d1 d2 5) (hd8 : LN F b d1 d2 8)
    (l0 : LexLt3 (Z 6) (Z 2)) (l1 : LexLt3 (Z 2) (Z 5)) (l2 : LexLt3 (Z 6) (Z 3)) : Gen.LexAny F :=
  lexAny_core (k := 4) F b d1 d2 rAc (by norm_num) rA_inj rAU rAD rA_cyc
    (by simp only [rAU, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hu6, hu7⟩)
    (by simp only [rAD, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd8⟩)
    [[(3, 0)], [(0, 1)], [(3, 2)]] (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2⟩) rA_ok

theorem rB (hu6 : LP F b d1 d2 6) (hu7 : LP F b d1 d2 7) (hu8 : LP F b d1 d2 8) (hd0 : LN F b d1 d2 0) (hd1 : LN F b d1 d2 1) (hd2 : LN F b d1 d2 2) (hd3 : LN F b d1 d2 3) (hd4 : LN F b d1 d2 4) (hd5 : LN F b d1 d2 5)
    (l0 : LexLt3 (Z 6) (Z 2)) (l1 : LexLt3 (Z 2) (Z 5)) (l2 : LexLt3 (Z 4) (Z 3) ∨ LexLt3 (Z 5) (Z 3)) : Gen.LexAny F :=
  lexAny_core (k := 5) F b d1 d2 rBc (by norm_num) rB_inj rBU rBD rB_cyc
    (by simp only [rBU, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hu6, hu7, hu8⟩)
    (by simp only [rBD, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩)
    [[(0, 1)], [(1, 2)], [(4, 3), (2, 3)]] (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2⟩) rB_ok

theorem rC (hu4 : LP F b d1 d2 4) (hu6 : LP F b d1 d2 6) (hu7 : LP F b d1 d2 7) (hu8 : LP F b d1 d2 8) (hd0 : LN F b d1 d2 0) (hd1 : LN F b d1 d2 1) (hd2 : LN F b d1 d2 2) (hd3 : LN F b d1 d2 3) (hd5 : LN F b d1 d2 5)
    (l0 : LexLt3 (Z 0) (Z 6)) (l1 : LexLt3 (Z 6) (Z 2)) (l2 : LexLt3 (Z 2) (Z 5)) (l3 : LexLt3 (Z 4) (Z 3) ∨ LexLt3 (Z 5) (Z 3)) : Gen.LexAny F :=
  lexAny_core (k := 6) F b d1 d2 rCc (by norm_num) rC_inj rCU rCD rC_cyc
    (by simp only [rCU, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hu4, hu6, hu7, hu8⟩)
    (by simp only [rCD, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hd0, hd1, hd2, hd3, hd5⟩)
    [[(0, 1)], [(1, 2)], [(2, 3)], [(5, 4), (3, 4)]] (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2, l3⟩) rC_ok

private theorem rD (hu7 : LP F b d1 d2 7) (hu8 : LP F b d1 d2 8) (hd0 : LN F b d1 d2 0) (hd1 : LN F b d1 d2 1) (hd2 : LN F b d1 d2 2) (hd3 : LN F b d1 d2 3) (hd4 : LN F b d1 d2 4) (hd5 : LN F b d1 d2 5) (hd6 : LN F b d1 d2 6)
    (l0 : LexLt3 (Z 6) (Z 2)) (l1 : LexLt3 (Z 2) (Z 3)) : Gen.LexAny F :=
  lexAny_core (k := 4) F b d1 d2 rDc (by norm_num) rD_inj rDU rDD rD_cyc
    (by simp only [rDU, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hu7, hu8⟩)
    (by simp only [rDD, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6⟩)
    [[(0, 1)], [(1, 2)]] (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1⟩) rD_ok

private theorem rE (hu4 : LP F b d1 d2 4) (hu7 : LP F b d1 d2 7) (hu8 : LP F b d1 d2 8) (hd0 : LN F b d1 d2 0) (hd1 : LN F b d1 d2 1) (hd2 : LN F b d1 d2 2) (hd3 : LN F b d1 d2 3) (hd5 : LN F b d1 d2 5) (hd6 : LN F b d1 d2 6)
    (l0 : LexLt3 (Z 0) (Z 6)) (l1 : LexLt3 (Z 6) (Z 2)) (l2 : LexLt3 (Z 2) (Z 3)) : Gen.LexAny F :=
  lexAny_core (k := 5) F b d1 d2 rEc (by norm_num) rE_inj rEU rED rE_cyc
    (by simp only [rEU, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hu4, hu7, hu8⟩)
    (by simp only [rED, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hd0, hd1, hd2, hd3, hd5, hd6⟩)
    [[(0, 1)], [(1, 2)], [(2, 3)]] (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2⟩) rE_ok

private theorem rF (hu3 : LP F b d1 d2 3) (hu4 : LP F b d1 d2 4) (hu6 : LP F b d1 d2 6) (hu7 : LP F b d1 d2 7) (hu8 : LP F b d1 d2 8) (hd0 : LN F b d1 d2 0) (hd1 : LN F b d1 d2 1) (hd2 : LN F b d1 d2 2) (hd5 : LN F b d1 d2 5)
    (l0 : LexLt3 (Z 0) (Z 6)) (l1 : LexLt3 (Z 6) (Z 2)) (l2 : LexLt3 (Z 2) (Z 5)) : Gen.LexAny F :=
  lexAny_core (k := 4) F b d1 d2 rFc (by norm_num) rF_inj rFU rFD rF_cyc
    (by simp only [rFU, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hu3, hu4, hu6, hu7, hu8⟩)
    (by simp only [rFD, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hd0, hd1, hd2, hd5⟩)
    [[(0, 1)], [(1, 2)], [(2, 3)]] (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2⟩) rF_ok

private theorem rF7 (hu3 : LP F b d1 d2 3) (hu4 : LP F b d1 d2 4) (hu6 : LP F b d1 d2 6) (hu7 : LP F b d1 d2 7) (hu8 : LP F b d1 d2 8) (hd0 : LN F b d1 d2 0) (hd1 : LN F b d1 d2 1) (hd2 : LN F b d1 d2 2) (hd5 : LN F b d1 d2 5)
    (l0 : LexLt3 (Z 0) (Z 5)) (l1 : LexLt3 (Z 5) (Z 2)) (l2 : LexLt3 (Z 2) (Z 6)) : Gen.LexAny F :=
  lexAny_core (k := 4) F b d1 d2 rF7c (by norm_num) rF7_inj rF7U rF7D rF7_cyc
    (by simp only [rF7U, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hu3, hu4, hu6, hu7, hu8⟩)
    (by simp only [rF7D, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hd0, hd1, hd2, hd5⟩)
    [[(0, 1)], [(1, 2)], [(2, 3)]] (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2⟩) rF7_ok

private theorem rG (hu3 : LP F b d1 d2 3) (hu4 : LP F b d1 d2 4) (hu7 : LP F b d1 d2 7) (hu8 : LP F b d1 d2 8) (hd0 : LN F b d1 d2 0) (hd1 : LN F b d1 d2 1) (hd2 : LN F b d1 d2 2) (hd5 : LN F b d1 d2 5) (hd6 : LN F b d1 d2 6)
    (l0 : LexLt3 (Z 0) (Z 5)) (l1 : LexLt3 (Z 0) (Z 6)) (l2 : LexLt3 (Z 6) (Z 2)) (l3 : LexLt3 (Z 2) (Z 3)) : Gen.LexAny F :=
  lexAny_core (k := 5) F b d1 d2 rGc (by norm_num) rG_inj rGU rGD rG_cyc
    (by simp only [rGU, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hu3, hu4, hu7, hu8⟩)
    (by simp only [rGD, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hd0, hd1, hd2, hd5, hd6⟩)
    [[(0, 1)], [(0, 4)], [(4, 3)], [(3, 2)]] (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2, l3⟩) rG_ok

private theorem rH (hu3 : LP F b d1 d2 3) (hu6 : LP F b d1 d2 6) (hu7 : LP F b d1 d2 7) (hu8 : LP F b d1 d2 8) (hd0 : LN F b d1 d2 0) (hd1 : LN F b d1 d2 1) (hd2 : LN F b d1 d2 2) (hd4 : LN F b d1 d2 4) (hd5 : LN F b d1 d2 5)
    (l0 : LexLt3 (Z 4) (Z 6)) (l1 : LexLt3 (Z 6) (Z 2)) (l2 : LexLt3 (Z 2) (Z 5)) : Gen.LexAny F :=
  lexAny_core (k := 5) F b d1 d2 rHc (by norm_num) rH_inj rHU rHD rH_cyc
    (by simp only [rHU, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hu3, hu6, hu7, hu8⟩)
    (by simp only [rHD, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hd0, hd1, hd2, hd4, hd5⟩)
    [[(4, 3)], [(3, 2)], [(2, 1)]] (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2⟩) rH_ok

private theorem rH7 (hu3 : LP F b d1 d2 3) (hu6 : LP F b d1 d2 6) (hu7 : LP F b d1 d2 7) (hu8 : LP F b d1 d2 8) (hd0 : LN F b d1 d2 0) (hd1 : LN F b d1 d2 1) (hd2 : LN F b d1 d2 2) (hd4 : LN F b d1 d2 4) (hd5 : LN F b d1 d2 5)
    (l0 : LexLt3 (Z 0) (Z 5)) (l1 : LexLt3 (Z 5) (Z 2)) (l2 : LexLt3 (Z 2) (Z 6)) : Gen.LexAny F :=
  lexAny_core (k := 5) F b d1 d2 rH7c (by norm_num) rH7_inj rH7U rH7D rH7_cyc
    (by simp only [rH7U, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hu3, hu6, hu7, hu8⟩)
    (by simp only [rH7D, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hd0, hd1, hd2, hd4, hd5⟩)
    [[(0, 1)], [(1, 2)], [(2, 3)]] (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2⟩) rH7_ok

private theorem rI (hu3 : LP F b d1 d2 3) (hu7 : LP F b d1 d2 7) (hu8 : LP F b d1 d2 8) (hd0 : LN F b d1 d2 0) (hd1 : LN F b d1 d2 1) (hd2 : LN F b d1 d2 2) (hd4 : LN F b d1 d2 4) (hd5 : LN F b d1 d2 5) (hd6 : LN F b d1 d2 6)
    (l0 : LexLt3 (Z 0) (Z 5)) (l1 : LexLt3 (Z 4) (Z 6)) (l2 : LexLt3 (Z 6) (Z 2)) (l3 : LexLt3 (Z 2) (Z 3)) : Gen.LexAny F :=
  lexAny_core (k := 6) F b d1 d2 rIc (by norm_num) rI_inj rIU rID rI_cyc
    (by simp only [rIU, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hu3, hu7, hu8⟩)
    (by simp only [rID, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hd0, hd1, hd2, hd4, hd5, hd6⟩)
    [[(0, 1)], [(5, 4)], [(4, 3)], [(3, 2)]] (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2, l3⟩) rI_ok

theorem rJ (hu3 : LP F b d1 d2 3) (hu6 : LP F b d1 d2 6) (hu7 : LP F b d1 d2 7) (hd0 : LN F b d1 d2 0) (hd1 : LN F b d1 d2 1) (hd2 : LN F b d1 d2 2) (hd4 : LN F b d1 d2 4) (hd5 : LN F b d1 d2 5) (hd8 : LN F b d1 d2 8)
    (l0 : LexLt3 (Z 0) (Z 5)) (l1 : LexLt3 (Z 5) (Z 2)) (l2 : LexLt3 (Z 2) (Z 6)) (l3 : LexLt3 (Z 6) (Z 3)) : Gen.LexAny F :=
  lexAny_core (k := 6) F b d1 d2 rJc (by norm_num) rJ_inj rJU rJD rJ_cyc
    (by simp only [rJU, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hu3, hu6, hu7⟩)
    (by simp only [rJD, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hd0, hd1, hd2, hd4, hd5, hd8⟩)
    [[(0, 1)], [(1, 2)], [(2, 3)], [(3, 4)]] (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2, l3⟩) rJ_ok

end rims

/-! ## the pencil statements (6) and (7) -/

noncomputable def Hh (x : Fin 7 → ℝ³) : ℝ := (1 - Yf x 5 1 - Yf x 5 2) / Yf x 5 0

private theorem Hlt_iff (F : S0xFac 9 s0x_S24 x) (h : ℝ) :
    Hh x < h ↔ 1 < Yf x 5 0 * h + Yf x 5 1 + Yf x 5 2 := by
  obtain ⟨hd, -, -⟩ := yf_pos' F 5 (by decide)
  unfold Hh
  rw [div_lt_iff₀ hd]
  constructor <;> intro h' <;> linarith

private theorem lt_Hh_iff (F : S0xFac 9 s0x_S24 x) (h : ℝ) :
    h < Hh x ↔ Yf x 5 0 * h + Yf x 5 1 + Yf x 5 2 < 1 := by
  obtain ⟨hd, -, -⟩ := yf_pos' F 5 (by decide)
  unfold Hh
  rw [lt_div_iff₀ hd]
  constructor <;> intro h' <;> linarith

private theorem eps_exists (a c : ℝ) (ha : 0 < a) : ∃ e : ℝ, 0 < e ∧ ∀ ε : ℝ, 0 < ε → ε ≤ e → 0 < a + ε * c := by
  refine ⟨a / (|c| + 1), by positivity, fun ε hε hle => ?_⟩
  have h1 : ε * (|c| + 1) ≤ a := by
    calc ε * (|c| + 1) ≤ a / (|c| + 1) * (|c| + 1) := by gcongr
      _ = a := by field_simp
  have h2 : ε * |c| < a := by nlinarith
  have h3 : -(ε * |c|) ≤ ε * c := by
    have := neg_abs_le c
    nlinarith
  linarith

section stmts
variable (F : S0xFac 9 s0x_S24 x)

theorem lp_pos {t : Fin 9} {b d1 d2 : ℝ³} (h : 0 < ⟪F.N t, b⟫) : LP F b d1 d2 t := Or.inl h
theorem lp_tie {t : Fin 9} {b d1 d2 : ℝ³} (h : ⟪F.N t, b⟫ = 0) (h' : 0 < ⟪F.N t, d1⟫) : LP F b d1 d2 t :=
  Or.inr ⟨h, Or.inl h'⟩
theorem ln_neg {t : Fin 9} {b d1 d2 : ℝ³} (h : ⟪F.N t, b⟫ < 0) : LN F b d1 d2 t := Or.inl (neg_pos.2 h)
theorem ln_tie {t : Fin 9} {b d1 d2 : ℝ³} (h : ⟪F.N t, b⟫ = 0) (h' : ⟪F.N t, d1⟫ < 0) : LN F b d1 d2 t :=
  Or.inr ⟨by rw [h]; simp, Or.inl (neg_pos.2 h')⟩

private theorem lex3 (b d1 : ℝ³) : LP F b d1 (F.N 3) 3 ∨ LN F b d1 (F.N 3) 3 := by
  rcases lt_trichotomy ⟪F.N 3, b⟫ 0 with h | h | h
  · exact Or.inr (ln_neg F h)
  · rcases lt_trichotomy ⟪F.N 3, d1⟫ 0 with h' | h' | h'
    · exact Or.inr (ln_tie F h h')
    · exact Or.inl (Or.inr ⟨h, Or.inr ⟨h', real_inner_self_pos.2 (N_ne_zero F 3)⟩⟩)
    · exact Or.inl (lp_tie F h h')
  · exact Or.inl (lp_pos F h)

theorem tie4 : ⟪F.N 4, x 2 - x 6⟫ < 0 := by
  rw [F.inner_sub, F.zero 4 6 (by decide)]; have := F.neg 4 2 (by decide); linarith
private theorem tie6 : 0 < ⟪F.N 6, x 2 - x 6⟫ := by
  rw [F.inner_sub, F.zero 6 2 (by decide)]; have := F.neg 6 6 (by decide); linarith
theorem tie8 : ⟪F.N 8, x 2 - x 6⟫ < 0 := by
  rw [F.inner_sub, F.zero 8 6 (by decide)]; have := F.neg 8 2 (by decide); linarith

theorem lt_strict (h : ℝ) (b d1 d2 : ℝ³) (hb : b = Zv x h) (u v : Fin 7)
    (hl : ⟪x u - x 1, Zv x h⟫ < ⟪x v - x 1, Zv x h⟫) : LexLt3 (zt x b d1 d2 u) (zt x b d1 d2 v) := by
  subst hb
  apply lexLt3_of_lt
  simp only [zt]
  rw [inner_sub_left, inner_sub_left] at hl
  linarith

theorem lt_tie (h : ℝ) (b d1 d2 : ℝ³) (hb : b = Zv x h) (u v : Fin 7)
    (hl : ⟪x u - x 1, Zv x h⟫ = ⟪x v - x 1, Zv x h⟫) (hd : 0 < ⟪x v - x u, d1⟫) :
    LexLt3 (zt x b d1 d2 u) (zt x b d1 d2 v) := by
  subst hb
  rw [inner_sub_left, inner_sub_left] at hl
  right
  refine ⟨?_, Or.inl ?_⟩
  · simp only [zt]; linarith
  · simp only [zt]; rw [inner_sub_left] at hd; linarith

theorem facetCell_76 (b d1 : ℝ³) (h7 : 0 < ⟪F.N 7, b⟫) (h5 : ⟪F.N 5, b⟫ < 0) (h6 : ⟪F.N 6, b⟫ < 0)
    (h8 : ⟪F.N 8, b⟫ ≤ 0) (d8 : ⟪F.N 8, d1⟫ < 0) : T24.Z0.FacetCellF F := by
  obtain ⟨e1, he1, k1⟩ := eps_exists ⟪F.N 7, b⟫ ⟪F.N 7, d1⟫ h7
  obtain ⟨e2, he2, k2⟩ := eps_exists (-⟪F.N 5, b⟫) (-⟪F.N 5, d1⟫) (by linarith)
  obtain ⟨e3, he3, k3⟩ := eps_exists (-⟪F.N 6, b⟫) (-⟪F.N 6, d1⟫) (by linarith)
  set ε := min e1 (min e2 e3) with hε
  have hε0 : 0 < ε := lt_min he1 (lt_min he2 he3)
  have a1 := k1 ε hε0 (min_le_left _ _)
  have a2 := k2 ε hε0 ((min_le_right _ _).trans (min_le_left _ _))
  have a3 := k3 ε hε0 ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨7, b + ε • d1, ?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_right]; exact a1
  · intro s hs
    have hs' : s ∈ ({6, 8, 5} : Finset (Fin 9)) := hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
    rw [inner_add_right, real_inner_smul_right]
    rcases hs' with rfl | rfl | rfl
    · linarith
    · nlinarith
    · linarith

end stmts

section stmts2
variable (F : S0xFac 9 s0x_S24 x)
include F

private theorem lpA {t : Fin 9} {b d1 d2 : ℝ³} (h : 0 ≤ ⟪F.N t, b⟫) (h' : 0 < ⟪F.N t, d1⟫) : LP F b d1 d2 t := by
  rcases h.lt_or_eq with h | h
  · exact lp_pos F h
  · exact lp_tie F h.symm h'
private theorem lnA {t : Fin 9} {b d1 d2 : ℝ³} (h : ⟪F.N t, b⟫ ≤ 0) (h' : ⟪F.N t, d1⟫ < 0) : LN F b d1 d2 t := by
  rcases h.lt_or_eq with h | h
  · exact ln_neg F h
  · exact ln_tie F h h'

private theorem d1_pos : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  exact real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))

theorem basic_facets {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hh : In1 x h) (d1 d2 : ℝ³) :
    LN F (Zv x h) d1 d2 0 ∧ LN F (Zv x h) d1 d2 1 ∧ LN F (Zv x h) d1 d2 5 ∧ LP F (Zv x h) d1 d2 7 := by
  have hO : OB1 x := (h38_dom hF).1
  exact ⟨ln_neg F (F0_neg F hO hh), ln_neg F (F1_neg F hO hh), ln_neg F (F5_neg F hh),
    lp_pos F (F7_pos F hF hh)⟩

theorem dz_vals (h : ℝ) : ⟪x 0 - x 1, Zv x h⟫ = h ∧ ⟪x 2 - x 1, Zv x h⟫ = 1 ∧ ⟪x 6 - x 1, Zv x h⟫ = 1 :=
  ⟨zA F h, zB F h, zC F h⟩

theorem dz3_gt {h : ℝ} (hh : In1 x h) :
    1 < ⟪x 3 - x 1, Zv x h⟫ := by
  rw [zdepth F h 3]
  have hwp := w_mul_p F
  have hp := p_pos F
  nlinarith [mul_pos hp (show 0 < omega3 x + h by linarith [hh.2.1])]

theorem min45 {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hh : In1 x h) :
    ⟪x 4 - x 1, Zv x h⟫ < ⟪x 3 - x 1, Zv x h⟫ ∨ ⟪x 5 - x 1, Zv x h⟫ < ⟪x 3 - x 1, Zv x h⟫ := by
  have hCR := h38_dom hF
  have hst : 1 < s + t := (Minimality.T24.chamber24_of_hole hCR).hst
  have hs := h38_hs hF
  have ht := h38_ht hF
  have hx3 := h38_hx3 hF
  have e : ⟪x 3 - x 0, Zv x h⟫ = s * ⟪x 4 - x 0, Zv x h⟫ + t * ⟪x 5 - x 0, Zv x h⟫ := by
    rw [hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [zdiff h 3 0, zdiff h 4 0, zdiff h 5 0, (dz_vals F h).1] at e
  have h3 := dz3_gt F hh
  by_contra hc
  push Not at hc
  have h0 := hh.2.2
  nlinarith [mul_nonneg hs.le (sub_nonneg.2 hc.1), mul_nonneg ht.le (sub_nonneg.2 hc.2),
    mul_pos (sub_pos.2 hst) (show 0 < ⟪x 3 - x 1, Zv x h⟫ - h by linarith)]

end stmts2

section stmts3
variable (F : S0xFac 9 s0x_S24 x)
include F

private theorem dn3_false {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hh : In1 x h) (hH : Hh x < h)
    (hF2 : Fv F 2 h < 0) (h3 : LN F (Zv x h) (x 2 - x 6) (F.N 3) 3) : False := by
  have hCR := h38_dom hF
  have hnl := h38_hnl hF
  have hfc : ¬ T24.Z0.FacetCellF F := hCR.2.1.1.2.1
  obtain ⟨v0, v2, v6⟩ := dz_vals F h
  have z3 := dz3_gt F hh
  have p7 : 0 < Fv F 7 h := F7_pos F hF hh
  have hO : OB1 x := hCR.1
  have hz5 : 1 < ⟪x 5 - x 1, Zv x h⟫ := by rw [zdepth F h 5]; exact (Hlt_iff F h).1 hH
  obtain ⟨n0, n1, n5, u7⟩ := basic_facets F hF hh (x 2 - x 6) (F.N 3)
  have n2 : LN F (Zv x h) (x 2 - x 6) (F.N 3) 2 := ln_neg F hF2
  have l62 := lt_tie h (Zv x h) (x 2 - x 6) (F.N 3) rfl 6 2 (by rw [v6, v2]) (d1_pos F)
  have l25 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 2 5 (by rw [v2]; exact hz5)
  have l63 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 6 3 (by rw [v6]; exact z3)
  have l23 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 2 3 (by rw [v2]; exact z3)
  have l06 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 0 6 (by rw [v0, v6]; exact hh.2.2)
  have l05 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 0 5 (by rw [v0]; linarith [hh.2.2])
  have l45 : LexLt3 (zt x (Zv x h) (x 2 - x 6) (F.N 3) 4) (zt x (Zv x h) (x 2 - x 6) (F.N 3) 3) ∨
      LexLt3 (zt x (Zv x h) (x 2 - x 6) (F.N 3) 5) (zt x (Zv x h) (x 2 - x 6) (F.N 3) 3) := by
    rcases min45 F hF hh with hm | hm
    · exact Or.inl (lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 4 3 hm)
    · exact Or.inr (lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 5 3 hm)
  by_cases h4 : 0 < Fv F 4 h
  · have h8 := F8_pos_of_F4 F hF hh h4.le
    have u4 : LP F (Zv x h) (x 2 - x 6) (F.N 3) 4 := lp_pos F h4
    have u8 : LP F (Zv x h) (x 2 - x 6) (F.N 3) 8 := lp_pos F h8
    by_cases h6 : 0 ≤ Fv F 6 h
    · exact hnl (rC F (Zv x h) (x 2 - x 6) (F.N 3) u4 (lpA F h6 (tie6 F)) u7 u8 n0 n1 n2 h3 n5 l06 l62 l25 l45)
    · exact hnl (rE F (Zv x h) (x 2 - x 6) (F.N 3) u4 u7 u8 n0 n1 n2 h3 n5 (ln_neg F (not_le.1 h6)) l06 l62 l23)
  · have n4 : LN F (Zv x h) (x 2 - x 6) (F.N 3) 4 := lnA F (not_lt.1 h4) (tie4 F)
    by_cases h6 : 0 ≤ Fv F 6 h
    · have u6 : LP F (Zv x h) (x 2 - x 6) (F.N 3) 6 := lpA F h6 (tie6 F)
      by_cases h8 : 0 < Fv F 8 h
      · exact hnl (rB F (Zv x h) (x 2 - x 6) (F.N 3) u6 u7 (lp_pos F h8) n0 n1 n2 h3 n4 n5 l62 l25 l45)
      · exact hnl (rA F (Zv x h) (x 2 - x 6) (F.N 3) u6 u7 n0 n1 n2 h3 n4 n5 (lnA F (not_lt.1 h8) (tie8 F)) l62 l25 l63)
    · have n6 : LN F (Zv x h) (x 2 - x 6) (F.N 3) 6 := ln_neg F (not_le.1 h6)
      by_cases h8 : 0 < Fv F 8 h
      · exact hnl (rD F (Zv x h) (x 2 - x 6) (F.N 3) u7 (lp_pos F h8) n0 n1 n2 h3 n4 n5 n6 l62 l23)
      · exact hfc (facetCell_76 F (Zv x h) (x 2 - x 6) p7 (F5_neg F hh) (not_le.1 h6) (not_lt.1 h8) (tie8 F))

private theorem up3_up4_false {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hh : In1 x h) (hH : Hh x < h)
    (hF2 : Fv F 2 h < 0) (u3 : LP F (Zv x h) (x 2 - x 6) (F.N 3) 3) (h4 : 0 < Fv F 4 h) : False := by
  have hCR := h38_dom hF
  have hnl := h38_hnl hF
  have hfc : ¬ T24.Z0.FacetCellF F := hCR.2.1.1.2.1
  obtain ⟨v0, v2, v6⟩ := dz_vals F h
  have z3 := dz3_gt F hh
  have p7 : 0 < Fv F 7 h := F7_pos F hF hh
  have hO : OB1 x := hCR.1
  have hz5 : 1 < ⟪x 5 - x 1, Zv x h⟫ := by rw [zdepth F h 5]; exact (Hlt_iff F h).1 hH
  obtain ⟨n0, n1, n5, u7⟩ := basic_facets F hF hh (x 2 - x 6) (F.N 3)
  have n2 : LN F (Zv x h) (x 2 - x 6) (F.N 3) 2 := ln_neg F hF2
  have l62 := lt_tie h (Zv x h) (x 2 - x 6) (F.N 3) rfl 6 2 (by rw [v6, v2]) (d1_pos F)
  have l25 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 2 5 (by rw [v2]; exact hz5)
  have l63 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 6 3 (by rw [v6]; exact z3)
  have l23 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 2 3 (by rw [v2]; exact z3)
  have l06 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 0 6 (by rw [v0, v6]; exact hh.2.2)
  have l05 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 0 5 (by rw [v0]; linarith [hh.2.2])
  have l45 : LexLt3 (zt x (Zv x h) (x 2 - x 6) (F.N 3) 4) (zt x (Zv x h) (x 2 - x 6) (F.N 3) 3) ∨
      LexLt3 (zt x (Zv x h) (x 2 - x 6) (F.N 3) 5) (zt x (Zv x h) (x 2 - x 6) (F.N 3) 3) := by
    rcases min45 F hF hh with hm | hm
    · exact Or.inl (lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 4 3 hm)
    · exact Or.inr (lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 5 3 hm)
  have h8 := F8_pos_of_F4 F hF hh h4.le
  have u4 : LP F (Zv x h) (x 2 - x 6) (F.N 3) 4 := lp_pos F h4
  have u8 : LP F (Zv x h) (x 2 - x 6) (F.N 3) 8 := lp_pos F h8
  by_cases h6 : 0 ≤ Fv F 6 h
  · exact hnl (rF F (Zv x h) (x 2 - x 6) (F.N 3) u3 u4 (lpA F h6 (tie6 F)) u7 u8 n0 n1 n2 n5 l06 l62 l25)
  · exact hnl (rG F (Zv x h) (x 2 - x 6) (F.N 3) u3 u4 u7 u8 n0 n1 n2 n5 (ln_neg F (not_le.1 h6)) l05 l06 l62 l23)

private theorem up3_dn4_false {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hh : In1 x h) (hH : Hh x < h)
    (hF2 : Fv F 2 h < 0) (u3 : LP F (Zv x h) (x 2 - x 6) (F.N 3) 3) (h4 : Fv F 4 h ≤ 0) (h8 : 0 < Fv F 8 h)
    (hD4 : Yf x 4 0 * h + Yf x 4 1 + Yf x 4 2 < 1) : False := by
  have hCR := h38_dom hF
  have hnl := h38_hnl hF
  have hfc : ¬ T24.Z0.FacetCellF F := hCR.2.1.1.2.1
  obtain ⟨v0, v2, v6⟩ := dz_vals F h
  have z3 := dz3_gt F hh
  have p7 : 0 < Fv F 7 h := F7_pos F hF hh
  have hO : OB1 x := hCR.1
  have hz5 : 1 < ⟪x 5 - x 1, Zv x h⟫ := by rw [zdepth F h 5]; exact (Hlt_iff F h).1 hH
  obtain ⟨n0, n1, n5, u7⟩ := basic_facets F hF hh (x 2 - x 6) (F.N 3)
  have n2 : LN F (Zv x h) (x 2 - x 6) (F.N 3) 2 := ln_neg F hF2
  have l62 := lt_tie h (Zv x h) (x 2 - x 6) (F.N 3) rfl 6 2 (by rw [v6, v2]) (d1_pos F)
  have l25 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 2 5 (by rw [v2]; exact hz5)
  have l63 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 6 3 (by rw [v6]; exact z3)
  have l23 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 2 3 (by rw [v2]; exact z3)
  have l06 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 0 6 (by rw [v0, v6]; exact hh.2.2)
  have l05 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 0 5 (by rw [v0]; linarith [hh.2.2])
  have l45 : LexLt3 (zt x (Zv x h) (x 2 - x 6) (F.N 3) 4) (zt x (Zv x h) (x 2 - x 6) (F.N 3) 3) ∨
      LexLt3 (zt x (Zv x h) (x 2 - x 6) (F.N 3) 5) (zt x (Zv x h) (x 2 - x 6) (F.N 3) 3) := by
    rcases min45 F hF hh with hm | hm
    · exact Or.inl (lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 4 3 hm)
    · exact Or.inr (lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 5 3 hm)
  have n4 : LN F (Zv x h) (x 2 - x 6) (F.N 3) 4 := lnA F h4 (tie4 F)
  have u8 : LP F (Zv x h) (x 2 - x 6) (F.N 3) 8 := lp_pos F h8
  have l46 := lt_strict h (Zv x h) (x 2 - x 6) (F.N 3) rfl 4 6 (by rw [v6, zdepth F h 4]; exact hD4)
  by_cases h6 : 0 ≤ Fv F 6 h
  · exact hnl (rH F (Zv x h) (x 2 - x 6) (F.N 3) u3 (lpA F h6 (tie6 F)) u7 u8 n0 n1 n2 n4 n5 l46 l62 l25)
  · exact hnl (rI F (Zv x h) (x 2 - x 6) (F.N 3) u3 u7 u8 n0 n1 n2 n4 n5 (ln_neg F (not_le.1 h6)) l05 l46 l62 l23)

/-- **(6)**: the right of the `256` normal. -/
theorem stmt6 {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hh : In1 x h) (hH : Hh x < h)
    (hF2 : Fv F 2 h < 0) :
    0 ≤ Fv F 3 h ∧ Fv F 4 h ≤ 0 ∧ (Fv F 8 h ≤ 0 ∨ 1 ≤ Yf x 4 0 * h + Yf x 4 1 + Yf x 4 2) := by
  have c3 : 0 ≤ Fv F 3 h := by
    by_contra hc
    exact dn3_false F hF hh hH hF2 (ln_neg F (not_le.1 hc))
  have c4 : Fv F 4 h ≤ 0 := by
    by_contra hc
    rcases lex3 F (Zv x h) (x 2 - x 6) with h3 | h3
    · exact up3_up4_false F hF hh hH hF2 h3 (not_le.1 hc)
    · exact dn3_false F hF hh hH hF2 h3
  refine ⟨c3, c4, ?_⟩
  by_contra hc
  push Not at hc
  rcases lex3 F (Zv x h) (x 2 - x 6) with h3 | h3
  · exact up3_dn4_false F hF hh hH hF2 h3 c4 hc.1 hc.2
  · exact dn3_false F hF hh hH hF2 h3

end stmts3

section stmts7
variable (F : S0xFac 9 s0x_S24 x)
include F

private theorem tie4' : 0 < ⟪F.N 4, x 6 - x 2⟫ := by
  rw [F.inner_sub, F.zero 4 6 (by decide)]; have := F.neg 4 2 (by decide); linarith
private theorem tie8' : 0 < ⟪F.N 8, x 6 - x 2⟫ := by
  rw [F.inner_sub, F.zero 8 6 (by decide)]; have := F.neg 8 2 (by decide); linarith
private theorem d1_pos' : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  exact real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))

/-- **(7)**: the left of the `256` normal. -/
theorem stmt7 {s t : ℝ} (hF : H38Facts x F s t) {h : ℝ} (hh : In1 x h) (hH : h < Hh x)
    (hF2 : Fv F 2 h < 0) (hF6 : 0 < Fv F 6 h) (h8 : h < Yf x 5 0 * h + Yf x 5 1 + Yf x 5 2) :
    Fv F 3 h ≤ 0 := by
  by_contra hc
  have hF3 := not_le.1 hc
  have hnl := h38_hnl hF
  obtain ⟨v0, v2, v6⟩ := dz_vals F h
  have z3 := dz3_gt F hh
  have p7 : 0 < Fv F 7 h := F7_pos F hF hh
  have hz5 : ⟪x 5 - x 1, Zv x h⟫ < 1 := by rw [zdepth F h 5]; exact (lt_Hh_iff F h).1 hH
  obtain ⟨n0, n1, n5, u7⟩ := basic_facets F hF hh (x 6 - x 2) (x 6 - x 2)
  have n2 : LN F (Zv x h) (x 6 - x 2) (x 6 - x 2) 2 := ln_neg F hF2
  have u3 : LP F (Zv x h) (x 6 - x 2) (x 6 - x 2) 3 := lp_pos F hF3
  have u6 : LP F (Zv x h) (x 6 - x 2) (x 6 - x 2) 6 := lp_pos F hF6
  have l26 := lt_tie h (Zv x h) (x 6 - x 2) (x 6 - x 2) rfl 2 6 (by rw [v6, v2]) (d1_pos' F)
  have l52 := lt_strict h (Zv x h) (x 6 - x 2) (x 6 - x 2) rfl 5 2 (by rw [v2]; exact hz5)
  have l63 := lt_strict h (Zv x h) (x 6 - x 2) (x 6 - x 2) rfl 6 3 (by rw [v6]; exact z3)
  have l05 := lt_strict h (Zv x h) (x 6 - x 2) (x 6 - x 2) rfl 0 5 (by rw [v0, zdepth F h 5]; exact h8)
  by_cases h4 : 0 ≤ Fv F 4 h
  · have h8' := F8_pos_of_F4 F hF hh h4
    exact hnl (rF7 F (Zv x h) (x 6 - x 2) (x 6 - x 2) u3 (lpA F h4 (tie4' F)) u6 u7 (lp_pos F h8') n0 n1 n2 n5 l05 l52 l26)
  · have n4 : LN F (Zv x h) (x 6 - x 2) (x 6 - x 2) 4 := ln_neg F (not_le.1 h4)
    by_cases h8' : 0 ≤ Fv F 8 h
    · exact hnl (rH7 F (Zv x h) (x 6 - x 2) (x 6 - x 2) u3 u6 u7 (lpA F h8' (tie8' F)) n0 n1 n2 n4 n5 l05 l52 l26)
    · exact hnl (rJ F (Zv x h) (x 6 - x 2) (x 6 - x 2) u3 u6 u7 n0 n1 n2 n4 n5 (ln_neg F (not_le.1 h8')) l05 l52 l26 l63)

end stmts7

/-! ## the reduction (10) -/

/-- `R5`: the normalized `126` height of `5`. -/
noncomputable def R5 (x : Fin 7 → ℝ³) : ℝ := Yf x 5 1 + Yf x 5 2 - Yf x 5 0 * muG x
/-- `chi = X + i + k - j` (Astra A31 (4), corrected). -/
noncomputable def chi (x : Fin 7 → ℝ³) : ℝ := gX x + gI x + gK x - gJ x
/-- `K` and `L`: the `x6`- and `x0`-coefficients of the normalized facet-`6` covector `n6 = (L, 1, K)`. -/
noncomputable def Kc (F : S0xFac 9 s0x_S24 x) : ℝ := (F.f 6 (x 6) - F.f 6 (x 1)) / (-F.f 6 (x 1))
noncomputable def Lc (F : S0xFac 9 s0x_S24 x) : ℝ := (F.f 6 (x 0) - F.f 6 (x 1)) / (-F.f 6 (x 1))

theorem cA7_eq (F : S0xFac 9 s0x_S24 x) :
    F.f 7 (x 0) - F.f 7 (x 1) = -(-F.f 7 (x 1)) * omega3 x := by
  have hp := p_pos F
  have hwp := w_mul_p F
  have e73 := f_expand F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e73
  have : Yf x 3 0 * (F.f 7 (x 0) - F.f 7 (x 1)) = Yf x 3 0 * (-(-F.f 7 (x 1)) * omega3 x) := by
    linear_combination (-1) * e73 + (-F.f 7 (x 1)) * hwp
  exact mul_left_cancel₀ hp.ne' this

theorem Hh_lt_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) : Hh x < 1 := by
  have hCR := h38_dom hF
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have T := Minimality.T24.M4.type24OfFac F
  obtain ⟨y0, y1, y2⟩ := yf_obl F 5
  have e5 := Minimality.T24.M4.eq5 F
  have h5 : 0 < omega5 x := (Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR).2.2.1
  rw [← y0, ← y1, ← y2] at e5
  have : 0 < omega5 x * Yf x 5 2 := mul_pos h5 hf
  unfold Hh
  rw [div_lt_one hd]
  linarith

theorem neg_w_lt_Hh (F : S0xFac 9 s0x_S24 x) : -omega3 x < Hh x := by
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have e75 := f_expand F 7 5
  rw [cA7_eq F, F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e75
  have n5 := F.neg 7 5 (by decide)
  have hc7 := c7_pos F
  unfold Hh
  rw [lt_div_iff₀ hd]
  by_contra hn
  push Not at hn
  -- f7(x5) = f7(x1) + c7 (e + f - d w)
  nlinarith [mul_nonneg hc7.le (sub_nonneg.2 hn)]

theorem R5_iff (F : S0xFac 9 s0x_S24 x) : R5 x < 1 ↔ -muG x < Hh x := by
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  unfold R5 Hh
  rw [← sub_pos, show -muG x < (1 - Yf x 5 1 - Yf x 5 2) / Yf x 5 0 ↔ 0 < (1 - Yf x 5 1 - Yf x 5 2) / Yf x 5 0 + muG x
    by constructor <;> intro h <;> linarith]
  rw [show (1 - Yf x 5 1 - Yf x 5 2) / Yf x 5 0 + muG x = (1 - (Yf x 5 1 + Yf x 5 2 - Yf x 5 0 * muG x)) / Yf x 5 0 by
    field_simp; ring]
  constructor
  · intro h; exact div_pos h hd
  · intro h; exact (div_pos_iff_of_pos_right hd).1 h

theorem In1_Hh (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (h5 : R5 x < 1) : In1 x (Hh x) :=
  ⟨(R5_iff F).1 h5, neg_w_lt_Hh F, Hh_lt_one F hF⟩

theorem Fv_cont (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : Continuous (Fv F t) := by
  have : Fv F t = fun h => F.f t (x 0) * aZ x h - F.f t (x 1) * aZ x h + (F.f t (x 2) - F.f t (x 1)) * bZ x h +
      (F.f t (x 6) - F.f t (x 1)) * cZ x h := funext (Fv_eq F t)
  rw [this]
  have ha : Continuous (aZ x) := by unfold aZ; fun_prop
  have hb : Continuous (bZ x) := by unfold bZ; fun_prop
  have hc : Continuous (cZ x) := by unfold cZ; fun_prop
  fun_prop

theorem In1_open (x : Fin 7 → ℝ³) : IsOpen {h | In1 x h} := by
  unfold In1
  exact (isOpen_lt continuous_const continuous_id).inter ((isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt continuous_id continuous_const))

open Filter Topology

section reduce
variable (F : S0xFac 9 s0x_S24 x)
include F

/-- (A) the `F2` exception: `F2(H) >= 0` forces `chi < 0` (Astra (5), corrected `chi`). -/
def SubA (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ {s t : ℝ}, B17Facts x F s t → R5 x < 1 → 0 ≤ Fv F 2 (Hh x) → chi x < 0

/-- (B) the `F6` exception. -/
def SubB (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ {s t : ℝ}, B17Facts x F s t → R5 x < 1 → Fv F 6 (Hh x) ≤ 0 →
    Yf x 3 1 = 1 ∧ Yf x 5 1 < 1 ∧ omega3 x < 1 ∧ gI x ≤ gK x

/-- (C) the `F3 = 0` exception. -/
def SubC (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ {s t : ℝ}, B17Facts x F s t → Open38 x → R5 x < 1 → Fv F 2 (Hh x) < 0 → 0 < Fv F 6 (Hh x) →
    Fv F 3 (Hh x) = 0 → 1 ≤ t ∧ ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0

omit F in
theorem Hh_eq (hd : 0 < Yf x 5 0) : Yf x 5 0 * Hh x + Yf x 5 1 + Yf x 5 2 = 1 := by
  unfold Hh; field_simp; ring

/-- **(10)** -/
theorem open38_reduce (sA : SubA x F) (sB : SubB x F) (sC : SubC x F) {s t : ℝ} (hF : B17Facts x F s t) (hO : Open38 x) :
    1 ≤ R5 x ∨ (chi x < 0 ∧ 0 ≤ Fv F 2 (Hh x)) ∨
      (Yf x 3 1 = 1 ∧ Yf x 5 1 < 1 ∧ omega3 x < 1 ∧ gI x ≤ gK x ∧ Fv F 6 (Hh x) ≤ 0) ∨
      (1 ≤ t ∧ Fv F 3 (Hh x) = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0) := by
  by_cases h5 : 1 ≤ R5 x
  · exact Or.inl h5
  push Not at h5
  have hI := In1_Hh F (h38Facts_of_b17 hF) h5
  by_cases hF2 : 0 ≤ Fv F 2 (Hh x)
  · exact Or.inr (Or.inl ⟨sA hF h5 hF2, hF2⟩)
  push Not at hF2
  by_cases hF6 : Fv F 6 (Hh x) ≤ 0
  · obtain ⟨a, b, c, d⟩ := sB hF h5 hF6
    exact Or.inr (Or.inr (Or.inl ⟨a, b, c, d, hF6⟩))
  push Not at hF6
  obtain ⟨hd, -, -⟩ := yf_pos' F 5 (by decide)
  have hHe := Hh_eq hd
  have hH1 := Hh_lt_one F (h38Facts_of_b17 hF)
  have hge : 0 ≤ Fv F 3 (Hh x) := by
    by_contra hn
    push Not at hn
    have hS : IsOpen {h | In1 x h ∧ Fv F 2 h < 0 ∧ Fv F 3 h < 0} :=
      (In1_open x).inter (((isOpen_lt (Fv_cont F 2) continuous_const)).inter
        (isOpen_lt (Fv_cont F 3) continuous_const))
    have e0 : ∀ᶠ h in 𝓝 (Hh x), (In1 x h ∧ Fv F 2 h < 0 ∧ Fv F 3 h < 0) := hS.mem_nhds ⟨hI, hF2, hn⟩
    have ev : ∀ᶠ h in 𝓝[>] (Hh x), (In1 x h ∧ Fv F 2 h < 0 ∧ Fv F 3 h < 0) ∧ Hh x < h :=
      (eventually_nhdsWithin_of_eventually_nhds e0).and self_mem_nhdsWithin
    obtain ⟨h, ⟨h1, h2, h3⟩, h4⟩ := ev.exists
    exact absurd (stmt6 F (h38Facts_of_b17 hF) h1 h4 h2).1 (not_le.2 h3)
  have hle : Fv F 3 (Hh x) ≤ 0 := by
    by_contra hn
    push Not at hn
    have hS : IsOpen {h | In1 x h ∧ Fv F 2 h < 0 ∧ 0 < Fv F 6 h ∧ 0 < Fv F 3 h ∧
        h < Yf x 5 0 * h + Yf x 5 1 + Yf x 5 2} :=
      (In1_open x).inter (((isOpen_lt (Fv_cont F 2) continuous_const)).inter
        ((isOpen_lt continuous_const (Fv_cont F 6)).inter ((isOpen_lt continuous_const (Fv_cont F 3)).inter
          (isOpen_lt continuous_id (by fun_prop)))))
    have e0 : ∀ᶠ h in 𝓝 (Hh x), (In1 x h ∧ Fv F 2 h < 0 ∧ 0 < Fv F 6 h ∧ 0 < Fv F 3 h ∧
        h < Yf x 5 0 * h + Yf x 5 1 + Yf x 5 2) := hS.mem_nhds ⟨hI, hF2, hF6, hn, by linarith⟩
    have ev : ∀ᶠ h in 𝓝[<] (Hh x), (In1 x h ∧ Fv F 2 h < 0 ∧ 0 < Fv F 6 h ∧ 0 < Fv F 3 h ∧
        h < Yf x 5 0 * h + Yf x 5 1 + Yf x 5 2) ∧ h < Hh x :=
      (eventually_nhdsWithin_of_eventually_nhds e0).and self_mem_nhdsWithin
    obtain ⟨h, ⟨h1, h2, h3, h4, h5'⟩, h6⟩ := ev.exists
    exact absurd (stmt7 F (h38Facts_of_b17 hF) h1 h6 h2 h3 h5') (not_le.2 h4)
  have h3 : Fv F 3 (Hh x) = 0 := le_antisymm hle hge
  obtain ⟨c1, c2⟩ := sC hF hO h5 hF2 hF6 h3
  exact Or.inr (Or.inr (Or.inr ⟨c1, h3, c2⟩))

end reduce

/-! ## (A) -/

theorem subA_pure {g i j k X Y m α β γ h : ℝ}
    (e1 : g * α - i * β - j * γ = h) (e2 : -i * α + X * β - k * γ = 1) (e3 : -j * α - k * β + Y * γ = 1)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hX : 0 ≤ X) (hg : 0 ≤ g) (hgX : i ^ 2 ≤ g * X)
    (hγ : 0 < γ) (hh : h < 1) (hn : 0 ≤ α + β - m * γ)
    (hLU : ((X + i) * m + (j - k)) * (i - j) + ((g + i) * m - (j - k)) * (-k - X) + ((X + i) + (g + i)) * (Y + k) < 0) :
    X + i + k - j < 0 := by
  have hid : γ * (((X + i) * m + (j - k)) * (i - j) + ((g + i) * m - (j - k)) * (-k - X) + ((X + i) + (g + i)) * (Y + k))
      - (1 - h) * (X + i + k - j) = (α + β - m * γ) * (j * (X + i) + k * (g + i) + g * X - i ^ 2) := by
    linear_combination (-(X + i + k - j)) * e1 + (-(i + j + g - k)) * e2 + (X + g + 2 * i) * e3
  have hQ : 0 ≤ j * (X + i) + k * (g + i) + g * X - i ^ 2 := by
    nlinarith [mul_nonneg hj (add_nonneg hX hi), mul_nonneg hk (add_nonneg hg hi)]
  have h1 : γ * (((X + i) * m + (j - k)) * (i - j) + ((g + i) * m - (j - k)) * (-k - X) + ((X + i) + (g + i)) * (Y + k)) < 0 :=
    mul_neg_of_pos_of_neg hγ hLU
  have h2 := mul_nonneg hn hQ
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg (sub_pos.2 hh).le hc]

private theorem gm_eqs (x : Fin 7 → ℝ³) : Gm x 0 0 = gG x ∧ Gm x 1 1 = gX x ∧ Gm x 2 2 = gY x ∧ Gm x 0 1 = -gI x ∧
    Gm x 0 2 = -gJ x ∧ Gm x 1 2 = -gK x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Gm, Minimality.CoverOB1.frameGram, gG, gX, gY, gI, gJ, gK]

private theorem hLU_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : B17Facts x F s t) :
    ((gX x + gI x) * o5_of x + (gJ x - gK x)) * (gI x - gJ x) +
      ((gG x + gI x) * o5_of x - (gJ x - gK x)) * (-gK x - gX x) +
      ((gX x + gI x) + (gG x + gI x)) * (gY x + gK x) < 0 := by
  obtain ⟨hz, h60, -⟩ := wsign_depths F (facts_dom hF) (facts_boxL2 hF) (facts_up hF)
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have hO : OB1 x := (facts_dom hF).1
  obtain ⟨g00, g11, g22, g01, g02, g12⟩ := gm_eqs x
  have hy : 0 < Yf x 5 2 := hf
  have hAB : 0 < A025 x + B025 x := by
    have := gX_pos F; have := gG_pos F; have := gI_nn hO
    simp only [A025, B025, g00, g11, g01]; linarith
  have hc : 0 < (Yf x 5 2 * (A025 x + B025 x))⁻¹ := inv_pos.2 (mul_pos hy hAB)
  have hlt : ⟪x 6 - x 1, Wn x⟫ < ⟪x 2 - x 1, Wn x⟫ := by
    rw [inner_sub_left, inner_sub_left]; linarith
  unfold Wn at hlt
  simp only [inner_smul_right, inner_neg_right, inner_e6_V025, inner_e2_V025] at hlt
  have h2 := lt_of_mul_lt_mul_left hlt hc.le
  have key : Yf x 5 2 * (((A025 x * o5_of x + delta012 x)) * (Gm x 0 2 - Gm x 0 1) +
      (B025 x * o5_of x - delta012 x) * (Gm x 1 2 - Gm x 1 1) + (A025 x + B025 x) * (Gm x 2 2 - Gm x 1 2)) < 0 := by
    linarith
  have key2 : ((A025 x * o5_of x + delta012 x)) * (Gm x 0 2 - Gm x 0 1) +
      (B025 x * o5_of x - delta012 x) * (Gm x 1 2 - Gm x 1 1) + (A025 x + B025 x) * (Gm x 2 2 - Gm x 1 2) < 0 := by
    by_contra hn
    push Not at hn
    linarith [mul_nonneg hy.le hn]
  simp only [A025, B025, delta012, g00, g11, g22, g01, g02, g12] at key2
  linarith

private theorem f2_expr (F : S0xFac 9 s0x_S24 x) (h : ℝ) :
    Fv F 2 h = (-F.f 2 (x 1)) * (aZ x h + bZ x h - o5_of x * cZ x h) := by
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have e := f_expand F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e
  have hδ : F.f 2 (x 6) - F.f 2 (x 1) = -(-F.f 2 (x 1)) * o5_of x := by
    unfold o5_of
    field_simp
    linarith [e]
  rw [Fv_eq, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
  linear_combination (cZ x h) * hδ

private theorem gX_ge : gI x ^ 2 ≤ gG x * gX x := by
  have := real_inner_mul_inner_self_le (x 0 - x 1) (x 2 - x 1)
  simp only [gI, gG, gX]; nlinarith

theorem subA_holds (F : S0xFac 9 s0x_S24 x) : SubA x F := by
  intro s t hF h5 hF2
  have hO : OB1 x := (facts_dom hF).1
  have hI := In1_Hh F (h38Facts_of_b17 hF) h5
  obtain ⟨r1, r2, r3⟩ := gram_rows F (Hh x)
  have hc := cZ_pos F hO hI.1
  have hn : 0 ≤ aZ x (Hh x) + bZ x (Hh x) - o5_of x * cZ x (Hh x) := by
    have hf := f2_expr F (Hh x)
    have hneg : 0 < -F.f 2 (x 1) := neg_pos.2 (F.neg 2 1 (by decide))
    by_contra hnn
    push Not at hnn
    have := mul_neg_of_pos_of_neg hneg hnn
    linarith
  exact subA_pure r1 r2 r3 (gI_nn hO) (gJ_nn hO) (gK_nn hO) (gX_pos F).le (gG_pos F).le gX_ge hc hI.2.2 hn
    (hLU_of F hF)

/-! ## (B) -/

theorem crownj_pure {g i j k X p q r w : ℝ} (hw : 0 < w)
    (hwp : w * p = q + r - 1) (hq : q ≤ 1) (hr : 1 < r)
    (hcrown : 0 ≤ p * (g - w * i) + (q - 1) * (w * X - i) - r * (j + w * k))
    (hu : 0 < g - 2 * w * i + w ^ 2 * X) : w * (j + w * k) ≤ g - w * i := by
  have s1 : w * r * (j + w * k) ≤ r * (g - w * i) := by
    have e1 : w * (p * (g - w * i) + (q - 1) * (w * X - i) - r * (j + w * k)) ≥ 0 := mul_nonneg hw.le hcrown
    have e2 : (1 - q) * (g - 2 * w * i + w ^ 2 * X) ≥ 0 := mul_nonneg (by linarith) hu.le
    have e4 : w * p * (g - w * i) = (q + r - 1) * (g - w * i) := by rw [hwp]
    nlinarith [e1, e2, e4]
  by_contra hn
  push Not at hn
  nlinarith [mul_lt_mul_of_pos_left hn (by linarith : (0:ℝ) < r)]

private theorem pure3 {g i j k X Y w : ℝ} (hw : 1 ≤ w) (hi : 0 ≤ i) (hk : 0 ≤ k)
    (hmir : g + j ≤ w * (Y + j)) (hbox : w * (X + i) ≤ g + i) (hcj : w * (j + w * k) ≤ g - w * i) :
    X ≤ w * Y ∧ j ≤ w * Y := by
  have hw0 : 0 < w := by linarith
  have m1 : g - (w - 1) * j ≤ w * Y := by nlinarith
  have s : w * j ≤ g := by nlinarith [mul_nonneg hw0.le (mul_nonneg hw0.le hk), mul_nonneg hw0.le hi]
  have hgX : w * X ≤ g := by nlinarith [mul_nonneg (sub_nonneg.2 hw) hi]
  have key : g ≤ w * (w * Y) := by
    nlinarith [mul_le_mul_of_nonneg_left m1 hw0.le, mul_nonneg (sub_nonneg.2 hw) (sub_nonneg.2 s)]
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_left hc hw0]
  · by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_left hc hw0]

private theorem pure1 {p q r w K L α β γ : ℝ} (hp : 0 < p) (hwp : w * p = q + r - 1) (hq : q ≤ 1)
    (hK0 : 0 ≤ K) (hK1 : K < 1) (eq1 : p * L + r * K = 1 - q) (hα : 0 < α) (hβ : 0 < β)
    (h7 : 0 < β + γ - w * α) : 0 < L * α + β + K * γ := by
  have hid : p * (L * α + β + K * γ) = K * p * (β + γ - w * α) + (1 - K) * p * β + (1 - q) * (1 - K) * α := by
    linear_combination α * eq1 + (K * α) * hwp
  have t1 : 0 ≤ K * p * (β + γ - w * α) := mul_nonneg (mul_nonneg hK0 hp.le) h7.le
  have t2 : 0 < (1 - K) * p * β := mul_pos (mul_pos (sub_pos.2 hK1) hp) hβ
  have t3 : 0 ≤ (1 - q) * (1 - K) * α := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hα.le
  by_contra hc
  push Not at hc
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le hc]

private theorem pure2 {i j k X Y w K L α β γ : ℝ} (hw : 1 ≤ w) (hi : 0 ≤ i) (hk : 0 ≤ k) (hY : 0 < Y)
    (e2 : -i * α + X * β - k * γ = 1) (e3 : -j * α - k * β + Y * γ = 1)
    (hX : X ≤ w * Y) (hj : j ≤ w * Y) (hα : 0 < α) (hβ : 0 < β) (hK : K < 0) (hL : L = -w * K) (hL1 : L < 1) :
    0 < L * α + β + K * γ := by
  have hrow : (Y + k) * γ = (X + k) * β + (j - i) * α := by linear_combination e3 - e2
  have hYk : 0 < Y + k := by linarith
  have h1 : (Y + k) * γ ≤ (Y + k) * (w * (α + β)) := by
    nlinarith [mul_nonneg (show 0 ≤ w * Y + w * k - X - k by nlinarith) hβ.le,
      mul_nonneg (show 0 ≤ w * Y + w * k - j + i by nlinarith) hα.le]
  have h2 : γ ≤ w * (α + β) := le_of_mul_le_mul_left h1 hYk
  have h3 : 0 ≤ (-K) * (w * (α + β) - γ) := mul_nonneg (by linarith) (by linarith)
  have e : L * α + β + K * γ = β * (1 - L) + (-K) * (w * (α + β) - γ) := by rw [hL]; ring
  rw [e]
  nlinarith [mul_pos hβ (sub_pos.2 hL1)]

private theorem aux_pos_div {a b : ℝ} (hb : 0 < b) (h : a / b < 0) : a < 0 := by
  by_contra hc; push Not at hc; exact absurd (div_nonneg hc hb.le) (not_le.2 h)

section subBlem
variable (F : S0xFac 9 s0x_S24 x)
include F

theorem mirror_cut {s t : ℝ} (hF : H38Facts x F s t) (hq : Yf x 3 1 < 1) :
    0 ≤ Yf x 5 0 * (1 - Yf x 3 1) - Yf x 3 0 * (1 - Yf x 5 1) := by
  have hCR := h38_dom hF
  have hR := Minimality.G10DUWire.notRupert_of_coreRest hCR
  have hm := Minimality.G13Assembly2.coreRest_mirror hCR hR
  obtain ⟨a3, b3, c3⟩ := Minimality.G13Q.yf_pi24_swapQ F 3 3 rfl
  obtain ⟨a4, b4, c4⟩ := Minimality.G13Q.yf_pi24_swapQ F 4 5 rfl
  have hr' : 1 < Yf (x ∘ Minimality.T24.Sym.pi24) 3 1 := by rw [b3]; exact h38_hr hF
  have hq' : Yf (x ∘ Minimality.T24.Sym.pi24) 3 2 < 1 := by rw [c3]; exact hq
  have := (Minimality.A8.tail_cuts hm hr' hq').1
  rw [a4, c3, a3, c4] at this
  exact this

theorem c6_pos : 0 < -F.f 6 (x 1) := neg_pos.2 (F.neg 6 1 (by decide))

theorem Kc_eqs : Yf x 3 0 * Lc F + Yf x 3 2 * Kc F = 1 - Yf x 3 1 ∧
    Yf x 5 0 * Lc F + Yf x 5 2 * Kc F = 1 - Yf x 5 1 := by
  have h6 := c6_pos F
  have e3 := f_expand F 6 3
  have e5 := f_expand F 6 5
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e3
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at e5
  have hne : F.f 6 (x 1) ≠ 0 := by intro h; rw [h] at h6; simp at h6
  unfold Kc Lc
  constructor
  · field_simp; linarith
  · field_simp; linarith

private theorem Kc_lt : Kc F < 1 := by
  unfold Kc; rw [div_lt_one (c6_pos F)]; have := F.neg 6 6 (by decide); linarith
theorem Lc_lt : Lc F < 1 := by
  unfold Lc; rw [div_lt_one (c6_pos F)]; have := F.neg 6 0 (by decide); linarith

private theorem Fv6_eq (h : ℝ) : Fv F 6 h = (-F.f 6 (x 1)) * (Lc F * aZ x h + bZ x h + Kc F * cZ x h) := by
  have h6 := c6_pos F
  have hne : F.f 6 (x 1) ≠ 0 := by intro h; rw [h] at h6; simp at h6
  rw [Fv_eq, F.zero 6 2 (by decide)]
  unfold Kc Lc
  field_simp
  ring

private theorem sev5 : Yf x 5 1 + Yf x 5 2 - omega3 x * Yf x 5 0 < 1 := by
  have e75 := f_expand F 7 5
  rw [cA7_eq F, F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e75
  have n5 := F.neg 7 5 (by decide)
  have hc7 := c7_pos F
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg hc7.le (sub_nonneg.2 hn)]

theorem K_neg {s t : ℝ} (hF : H38Facts x F s t) (h5 : R5 x < 1) (hF6 : Fv F 6 (Hh x) ≤ 0) : Kc F < 0 := by
  by_contra hK
  push Not at hK
  have hO : OB1 x := (h38_dom hF).1
  have hI := In1_Hh F hF h5
  have hα := aZ_pos F hI.1
  have hβ := bZ_pos F hO hI.1
  have f7 := F7_pos F hF hI
  rw [F7_eq] at f7
  have f7' := pos_of_mul_pos_right f7 (c7_pos F).le
  rw [Fv6_eq] at hF6
  have := pure1 (p_pos F) (w_mul_p F) (h38_hq hF) hK (Kc_lt F) (Kc_eqs F).1 hα hβ f7'
  nlinarith [mul_pos (c6_pos F) this]

theorem subB_holds' {s t : ℝ} (hF : H38Facts x F s t) (h5 : R5 x < 1) (hF6 : Fv F 6 (Hh x) ≤ 0) :
    Yf x 3 1 = 1 ∧ Yf x 5 1 < 1 ∧ omega3 x < 1 ∧ gI x ≤ gK x := by
  have hCR := h38_dom hF
  have hO : OB1 x := hCR.1
  have hI := In1_Hh F hF h5
  have hK := K_neg F hF h5 hF6
  have hp := p_pos F
  have hwp := w_mul_p F
  have hq := h38_hq hF
  have hr := h38_hr hF
  have hw := w_pos hCR
  obtain ⟨eq1, eq2⟩ := Kc_eqs F
  have s7 := sev5 F
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have hmain : (Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2) * Kc F =
      Yf x 5 0 * (1 - Yf x 3 1) - Yf x 3 0 * (1 - Yf x 5 1) := by
    linear_combination Yf x 5 0 * eq1 - Yf x 3 0 * eq2
  have hrd : 0 < Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2 := by
    have h1 : (Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2) * (1 - Kc F) =
        Yf x 3 0 * (omega3 x * Yf x 5 0 - Yf x 5 1 - Yf x 5 2 + 1) := by
      linear_combination (-1) * hmain + (-Yf x 5 0) * hwp
    have h2 : 0 < Yf x 3 0 * (omega3 x * Yf x 5 0 - Yf x 5 1 - Yf x 5 2 + 1) :=
      mul_pos hp (by linarith)
    rw [← h1] at h2
    exact pos_of_mul_pos_left h2 (sub_pos.2 (Kc_lt F)).le
  have hneg : Yf x 5 0 * (1 - Yf x 3 1) - Yf x 3 0 * (1 - Yf x 5 1) < 0 := by
    rw [← hmain]; exact mul_neg_of_pos_of_neg hrd hK
  have hq1 : Yf x 3 1 = 1 := by
    by_contra hne
    have hlt : Yf x 3 1 < 1 := lt_of_le_of_ne hq hne
    have := mirror_cut F hF hlt
    linarith
  have he1 : Yf x 5 1 < 1 := by
    rw [hq1] at hneg
    nlinarith
  have hL : Lc F = -omega3 x * Kc F := by
    rw [hq1] at eq1
    have : Yf x 3 0 * (Lc F - (-omega3 x * Kc F)) = 0 := by linear_combination eq1 + Kc F * hwp + Kc F * hq1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have hLpos : 0 < Lc F := by rw [hL]; nlinarith
  have hbox' : omega3 x * (gX x + gI x) ≤ gG x + gI x := by
    have hbox := hF.hD
    have g00 : Gm x 0 0 = gG x := rfl
    have g01 : Gm x 0 1 = -gI x := by simp only [gI, neg_neg]; rfl
    have g11 : Gm x 1 1 = gX x := rfl
    rw [g00, g01, g11] at hbox
    linarith
  have hgj := crownj_pure hw hwp hq hr (hcrown_of F hF) (hu_pos F hO)
  have hmir : gG x + gJ x ≤ omega3 x * (gY x + gJ x) := by
    have := (mirror_rows hCR hq).1
    simp only [gG, gJ, gY]; linarith
  refine ⟨hq1, he1, ?_, ?_⟩
  · by_contra hw1
    push Not at hw1
    obtain ⟨hX, hj⟩ := pure3 hw1 (gI_nn hO) (gK_nn hO) hmir hbox' hgj
    obtain ⟨-, r2, r3⟩ := gram_rows F (Hh x)
    have hpos := pure2 hw1 (gI_nn hO) (gK_nn hO) (gY_pos F) r2 r3 hX hj (aZ_pos F hI.1) (bZ_pos F hO hI.1) hK hL
      (Lc_lt F)
    have := Fv6_eq F (Hh x)
    nlinarith [mul_pos (c6_pos F) hpos]
  · by_contra hik
    push Not at hik
    have hik' : ⟪x 0 - x 1, x 2 - x 1⟫ < ⟪x 2 - x 1, x 6 - x 1⟫ := by simp only [gI, gK] at hik; linarith
    have hc6 := c6_pos F
    have d6 : F.f 6 (x 6) - F.f 6 (x 1) < 0 := aux_pos_div hc6 hK
    have d0 : 0 < F.f 6 (x 0) - F.f 6 (x 1) := (div_pos_iff_of_pos_right hc6).1 hLpos
    exact h38_hnl hF (gate23_h38 hF hik' (by linarith))

end subBlem

end Minimality.O38Pencil
