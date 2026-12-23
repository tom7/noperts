module

public import Minimality.A101
public import Minimality.A113S2
public import Minimality.A113S3
public import Minimality.A113b
public import Minimality.A113e
public import Minimality.A113c

@[expose] public section

set_option autoImplicit false

namespace Minimality.A113f

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83
open Minimality.A101
open Minimality.A113e
open Minimality.A113a
open Minimality.WallEdges (chi dlt lam F4 F5 L4 L5 K4 mm hh)

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-! ## Part 1: frame algebra (pure) -/

/-- Astra 2c: `Z (z4 - z6)` at the view `y A - B`, in the orthogonal frame `W, I, E` with `Z B = W - p I - h E`. -/
private theorem z46_alg (W I E : ℝ³) (Q H θ DD p h Z F4 D4 κ y : ℝ)
    (hWW : ⟪W, W⟫ = Q * DD) (hWI : ⟪W, I⟫ = 0) (hWE : ⟪W, E⟫ = 0) (hII : ⟪I, I⟫ = H * DD)
    (hIE : ⟪I, E⟫ = θ * DD) (hEE : ⟪E, E⟫ = DD) (hZ : Z ≠ 0) :
    Z * ⟪F4 • (W + D4 • I + (κ - D4) • E),
        y • ((1 / Z) • (W - p • I - h • E) + I) - (1 / Z) • (W - p • I - h • E)⟫ =
      F4 * DD * ((p * (1 - y) + Z * y) * (D4 * (H - θ) + κ * θ) -
        (1 - y) * (Q + h * (D4 * (1 - θ) - κ))) := by
  have hIW : ⟪I, W⟫ = 0 := by rw [real_inner_comm]; exact hWI
  have hEW : ⟪E, W⟫ = 0 := by rw [real_inner_comm]; exact hWE
  have hEI : ⟪E, I⟫ = θ * DD := by rw [real_inner_comm]; exact hIE
  simp only [inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hWW, hWI, hWE, hII, hIE, hEE, hIW, hEW, hEI]
  field_simp
  ring

/-- Astra 2c facet 8 at the view `y A - B`: `D4 Z n8(T) = n8(E) [(1-y) D4 (h - η) + (p(1-y) + Z y)(D4 - κ - η)]` -/
theorem n8_alg (nW nI nE p h Z D4 κ lam y : ℝ) (hZ : Z ≠ 0) (hN6 : nW = (1 - lam) * nE)
    (hN4 : nW + D4 * nI + (κ - D4) * nE = 0) :
    D4 * Z * (y * ((1 / Z) * (nW - p * nI - h * nE) + nI) - (1 / Z) * (nW - p * nI - h * nE)) =
      nE * ((1 - y) * D4 * (h - (1 - lam)) + (p * (1 - y) + Z * y) * (D4 - κ - (1 - lam))) := by
  subst hN6
  field_simp
  linear_combination (Z * y - (y - 1) * p) * hN4

/-! ## Part 2: the geometric identities -/

private theorem Z_pos (c : WCtx x F s t) : 0 < pp x + mm x + hh x := by
  have a := scA_of_c c
  have := a.hp; have := a.hm; have := a.hh
  show 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h
  linarith

private theorem Wrep' (F : S0xFac 9 s0x_S24 x) : WallEdges.Wv x =
    pp x • (x 0 - x 2) + (pp x + mm x + hh x) • (x 2 - x 1) + hh x • (x 6 - x 2) := by
  have e := WallEdges.Wv_rep F
  rw [e]; unfold pp
  rw [show x 0 - x 1 = (x 0 - x 2) + (x 2 - x 1) by abel, show x 6 - x 1 = (x 6 - x 2) + (x 2 - x 1) by abel]
  module

private theorem Brep (F : S0xFac 9 s0x_S24 x) (hZ : pp x + mm x + hh x ≠ 0) :
    x 2 - x 1 = (1 / (pp x + mm x + hh x)) • (WallEdges.Wv x - pp x • (x 0 - x 2) - hh x • (x 6 - x 2)) := by
  have e' := Wrep' F
  have : WallEdges.Wv x - pp x • (x 0 - x 2) - hh x • (x 6 - x 2) = (pp x + mm x + hh x) • (x 2 - x 1) := by
    rw [e']; abel
  rw [this, smul_smul, one_div, inv_mul_cancel₀ hZ, one_smul]

private theorem X46 (c : WCtx x F s t) :
    x 4 - x 6 = F4 x • (WallEdges.Wv x + (sdOf x).D4 • (x 0 - x 2) + ((sdOf x).κ - (sdOf x).D4) • (x 6 - x 2)) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  rw [WallEdges.id4 F W.H.hO W.H.hR, show x 0 - x 6 = (x 0 - x 2) - (x 6 - x 2) by abel]
  show _ = F4 x • (WallEdges.Wv x + (L4 x / F4 x) • (x 0 - x 2) + (K4 x / F4 x - L4 x / F4 x) • (x 6 - x 2))
  match_scalars <;> field_simp <;> ring

theorem z46_geom (c : WCtx x F s t) (y : ℝ) :
    (pp x + mm x + hh x) * ⟪x 4 - x 6, y • (x 0 - x 1) - (x 2 - x 1)⟫ =
      F4 x * DD x * ((pp x * (1 - y) + (pp x + mm x + hh x) * y) *
          ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ) -
        (1 - y) * ((sdOf x).Q + (sdOf x).h * ((sdOf x).D4 * (1 - (sdOf x).θ) - (sdOf x).κ))) := by
  have hZ := (Z_pos c).ne'
  have hD := DD_pos F
  have hB := Brep F hZ
  have hT : y • (x 0 - x 1) - (x 2 - x 1) = y • ((1 / (pp x + mm x + hh x)) •
      (WallEdges.Wv x - pp x • (x 0 - x 2) - hh x • (x 6 - x 2)) + (x 0 - x 2)) -
      (1 / (pp x + mm x + hh x)) • (WallEdges.Wv x - pp x • (x 0 - x 2) - hh x • (x 6 - x 2)) := by
    rw [← hB, show x 0 - x 1 = (x 2 - x 1) + (x 0 - x 2) by abel, add_comm (x 2 - x 1)]
  rw [hT, X46 c]
  have hWI : ⟪WallEdges.Wv x, x 0 - x 2⟫ = 0 := by
    rw [real_inner_comm, WallEdges.haW, dlt_zero_c c]; simp
  refine z46_alg _ _ _ ((QQ x) / DD x) (⟪x 0 - x 2, x 0 - x 2⟫ / DD x) (th x) (DD x) _ _ _ _ _ _ _ ?_ hWI
    (WallEdges.hWE F) ?_ ?_ rfl hZ
  · unfold QQ; field_simp
  · field_simp
  · unfold th; rw [real_inner_comm]; show _ = chi x / DD x * DD x; field_simp; rfl

/-! ## Part 3: the view `bv`, `y = nB3 / G3` -/

/-- `a = <N3, A - B>`, `e = <N3, E>` -/
theorem y_facts (c : WCtx x F s t) :
    G3 F - nB3 F = ⟪F.N 3, x 0 - x 2⟫ ∧
    (pp x + mm x + hh x) * nB3 F = ⟪F.N 3, x 0 - x 2⟫ - lam x * ⟪F.N 3, x 6 - x 2⟫ -
      pp x * ⟪F.N 3, x 0 - x 2⟫ - hh x * ⟪F.N 3, x 6 - x 2⟫ := by
  have hZ := (Z_pos c).ne'
  have hB := Brep F hZ
  constructor
  · rw [G3_eq, nB3_eq, F.inner_sub 3 0 2, F.zero 3 0 (by decide)]; ring
  · have e' := Wrep' F
    have h2 := congrArg (fun w => ⟪F.N 3, w⟫) e'
    simp only [inner_add_right, real_inner_smul_right] at h2
    have h3 := en_om F
    have h4 : nB3 F = ⟪F.N 3, x 2 - x 1⟫ := rfl
    rw [← h4] at h2
    linear_combination (-1 : ℝ) * h2 + h3

/-- `bv F = - G3 * (y A - B)` -/
private theorem bv_eq (F : S0xFac 9 s0x_S24 x) :
    bv F = (-G3 F) • ((nB3 F / G3 F) • (x 0 - x 1) - (x 2 - x 1)) := by
  have hG := (G3_pos F).ne'
  have h : (-G3 F) * (nB3 F / G3 F) = -nB3 F := by field_simp
  unfold bv
  rw [smul_sub (-G3 F), smul_smul, h]; module

/-- geometric 2a: from `a Y4 < (a - (λ+h) e) X4` to `z4 > z6` at `bv` -/
theorem h46_geom (c : WCtx x F s t)
    (hK : ⟪F.N 3, x 0 - x 2⟫ * ((sdOf x).Q + (sdOf x).h * ((sdOf x).D4 * (1 - (sdOf x).θ) - (sdOf x).κ)) <
      (⟪F.N 3, x 0 - x 2⟫ - (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫) *
        ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ)) :
    ⟪x 4, bv F⟫ < ⟪x 6, bv F⟫ := by
  have hG := G3_pos F
  have hZ := Z_pos c
  have hF4 := WallEdges.F4_pos F (A54.wd_of A54.psiPos c.N).H.hO (A54.wd_of A54.psiPos c.N).H.hR
    (A54.wd_of A54.psiPos c.N).H.hC
  have hD := DD_pos F
  have z := z46_geom c (nB3 F / G3 F)
  obtain ⟨y1, y2⟩ := y_facts c
  set y := nB3 F / G3 F with hy
  have hyG : y * G3 F = nB3 F := by rw [hy]; field_simp
  have hy1 : (1 - y) * G3 F = ⟪F.N 3, x 0 - x 2⟫ := by linear_combination y1 - hyG
  have hy2 : (pp x * (1 - y) + (pp x + mm x + hh x) * y) * G3 F = ⟪F.N 3, x 0 - x 2⟫ - (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫ := by
    linear_combination pp x * hy1 + (pp x + mm x + hh x) * hyG + y2
  have hpos : 0 < ⟪x 4 - x 6, y • (x 0 - x 1) - (x 2 - x 1)⟫ := by
    have h5 : 0 < (pp x + mm x + hh x) * G3 F * ⟪x 4 - x 6, y • (x 0 - x 1) - (x 2 - x 1)⟫ := by
      have : (pp x + mm x + hh x) * G3 F * ⟪x 4 - x 6, y • (x 0 - x 1) - (x 2 - x 1)⟫ =
          F4 x * DD x * ((⟪F.N 3, x 0 - x 2⟫ - (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫) *
          ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ) - ⟪F.N 3, x 0 - x 2⟫ *
          ((sdOf x).Q + (sdOf x).h * ((sdOf x).D4 * (1 - (sdOf x).θ) - (sdOf x).κ))) := by
        linear_combination G3 F * z + F4 x * DD x * ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ) * hy2 -
          F4 x * DD x * ((sdOf x).Q + (sdOf x).h * ((sdOf x).D4 * (1 - (sdOf x).θ) - (sdOf x).κ)) * hy1
      rw [this]
      exact mul_pos (mul_pos hF4 hD) (by linarith)
    exact pos_of_mul_pos_right h5 (mul_pos hZ hG).le
  have : ⟪x 4, bv F⟫ - ⟪x 6, bv F⟫ = (-G3 F) * ⟪x 4 - x 6, y • (x 0 - x 1) - (x 2 - x 1)⟫ := by
    rw [Minimality.A113e.dep (F := F) 4 6, bv_eq F, real_inner_smul_right]
  nlinarith only [this, hG, hpos]

/-! ## Part 4: facet 8 -/

theorem D4_pos (c : WCtx x F s t) : 0 < (sdOf x).D4 := by
  have W := A54.wd_of A54.psiPos c.N
  show 0 < L4 x / F4 x
  exact div_pos (WallEdges.L4_pos F W.H.hO W.H.hR) (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC)

theorem h8_geom (c : WCtx x F s t)
    (hK : ⟪F.N 3, x 0 - x 2⟫ * ((sdOf x).D4 * ((sdOf x).h - (1 - (sdOf x).lam))) +
      (⟪F.N 3, x 0 - x 2⟫ - (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫) *
        ((sdOf x).D4 - (sdOf x).κ - (1 - (sdOf x).lam)) < 0) :
    0 < ⟪F.N 8, bv F⟫ := by
  have W := A54.wd_of A54.psiPos c.N
  have hG := G3_pos F
  have hZ := Z_pos c
  have hD4 := D4_pos c
  have hE8 := WallEdges.nE8 F
  have hF4 := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC)
  obtain ⟨y1, y2⟩ := y_facts c
  have hB := Brep F hZ.ne'
  have hX := X46 c
  have hn4 : ⟪F.N 8, x 4 - x 6⟫ = 0 := by
    rw [F.inner_sub 8 4 6, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring
  have hn3 : ⟪F.N 8, x 3 - x 6⟫ = 0 := by
    rw [F.inner_sub 8 3 6, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]; ring
  have hN6 : ⟪F.N 8, WallEdges.Wv x⟫ = (1 - lam x) * ⟪F.N 8, x 6 - x 2⟫ := by
    have e : WallEdges.Wv x = (x 3 - x 6) + (1 - lam x) • (x 6 - x 2) := by
      unfold WallEdges.Wv; module
    rw [e, inner_add_right, real_inner_smul_right, hn3, zero_add]
  have hN4 : ⟪F.N 8, WallEdges.Wv x⟫ + (sdOf x).D4 * ⟪F.N 8, x 0 - x 2⟫ +
      ((sdOf x).κ - (sdOf x).D4) * ⟪F.N 8, x 6 - x 2⟫ = 0 := by
    rw [hX] at hn4
    simp only [inner_add_right, real_inner_smul_right] at hn4
    exact (mul_eq_zero.1 hn4).resolve_left hF4.ne'
  set y := nB3 F / G3 F with hy
  have hyG : y * G3 F = nB3 F := by rw [hy]; field_simp
  have hy1 : (1 - y) * G3 F = ⟪F.N 3, x 0 - x 2⟫ := by linear_combination y1 - hyG
  have hy2 : (pp x * (1 - y) + (pp x + mm x + hh x) * y) * G3 F = ⟪F.N 3, x 0 - x 2⟫ - (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫ := by
    linear_combination pp x * hy1 + (pp x + mm x + hh x) * hyG + y2
  have hT : y • (x 0 - x 1) - (x 2 - x 1) = y • ((1 / (pp x + mm x + hh x)) •
      (WallEdges.Wv x - pp x • (x 0 - x 2) - hh x • (x 6 - x 2)) + (x 0 - x 2)) -
      (1 / (pp x + mm x + hh x)) • (WallEdges.Wv x - pp x • (x 0 - x 2) - hh x • (x 6 - x 2)) := by
    rw [← hB, show x 0 - x 1 = (x 2 - x 1) + (x 0 - x 2) by abel, add_comm (x 2 - x 1)]
  have key := n8_alg ⟪F.N 8, WallEdges.Wv x⟫ ⟪F.N 8, x 0 - x 2⟫ ⟪F.N 8, x 6 - x 2⟫ (pp x) (hh x)
    (pp x + mm x + hh x) (sdOf x).D4 (sdOf x).κ (lam x) y hZ.ne' hN6 hN4
  have hnT : ⟪F.N 8, y • (x 0 - x 1) - (x 2 - x 1)⟫ = y * ((1 / (pp x + mm x + hh x)) *
      (⟪F.N 8, WallEdges.Wv x⟫ - pp x * ⟪F.N 8, x 0 - x 2⟫ - hh x * ⟪F.N 8, x 6 - x 2⟫) + ⟪F.N 8, x 0 - x 2⟫) -
      (1 / (pp x + mm x + hh x)) * (⟪F.N 8, WallEdges.Wv x⟫ - pp x * ⟪F.N 8, x 0 - x 2⟫ - hh x * ⟪F.N 8, x 6 - x 2⟫) := by
    rw [hT]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
  rw [← hnT] at key
  have hneg : ⟪F.N 8, y • (x 0 - x 1) - (x 2 - x 1)⟫ < 0 := by
    have h1 : (sdOf x).D4 * (pp x + mm x + hh x) * G3 F * ⟪F.N 8, y • (x 0 - x 1) - (x 2 - x 1)⟫ < 0 := by
      have : (sdOf x).D4 * (pp x + mm x + hh x) * G3 F * ⟪F.N 8, y • (x 0 - x 1) - (x 2 - x 1)⟫ =
          ⟪F.N 8, x 6 - x 2⟫ * (⟪F.N 3, x 0 - x 2⟫ * ((sdOf x).D4 * (hh x - (1 - lam x))) +
          (⟪F.N 3, x 0 - x 2⟫ - (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫) * ((sdOf x).D4 - (sdOf x).κ - (1 - lam x))) := by
        linear_combination G3 F * key + ⟪F.N 8, x 6 - x 2⟫ * (sdOf x).D4 * (hh x - (1 - lam x)) * hy1 +
          ⟪F.N 8, x 6 - x 2⟫ * ((sdOf x).D4 - (sdOf x).κ - (1 - lam x)) * hy2
      rw [this]; exact mul_neg_of_pos_of_neg hE8 hK
    by_contra hc; push Not at hc
    have := mul_nonneg (mul_pos (mul_pos hD4 hZ) hG).le hc
    linarith
  have : ⟪F.N 8, bv F⟫ = (-G3 F) * ⟪F.N 8, y • (x 0 - x 1) - (x 2 - x 1)⟫ := by
    rw [bv_eq F, real_inner_smul_right]
  rw [this]; nlinarith only [hG, hneg]

/-! ## Part 5: bridge to `Sc` -/

theorem uv_ae (c : WCtx x F s t) :
    (sdOf x).u = (⟪F.N 3, x 0 - x 2⟫ - lam x * ⟪F.N 3, x 6 - x 2⟫) / ⟪F.N 3, x 0 - x 2⟫ ∧
    (sdOf x).v0 = (⟪F.N 3, x 0 - x 2⟫ - lam x * ⟪F.N 3, x 6 - x 2⟫) / (⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫) := by
  have W := A54.wd_of A54.psiPos c.N
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have he : ⟪F.N 3, x 6 - x 2⟫ ≤ 0 := c.hV
  have hl0 := W.H.lamp
  have hom := en_om F
  have hua := en_ua W
  set a := ⟪F.N 3, x 0 - x 2⟫ with ha_def
  set e := ⟪F.N 3, x 6 - x 2⟫ with he_def
  have hu : enU x = (a - lam x * e) / a := by
    rw [eq_div_iff ha.ne']; rw [hom] at hua; linarith
  have hae' : 0 < a - e := by linarith
  have hd : enU x - (1 - lam x) = lam x * (a - e) / a := by rw [hu]; field_simp; ring
  refine ⟨hu, ?_⟩
  show lam x * enU x / (enU x - (1 - lam x)) = _
  rw [hd, hu]
  field_simp

theorem K_ae (c : WCtx x F s t) :
    ((sdOf x).u - (sdOf x).h) * (sdOf x).v0 + (sdOf x).h * (sdOf x).u =
      (sdOf x).v0 * ((⟪F.N 3, x 0 - x 2⟫ - (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫) / ⟪F.N 3, x 0 - x 2⟫) := by
  obtain ⟨hu, hv⟩ := uv_ae c
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have he : ⟪F.N 3, x 6 - x 2⟫ ≤ 0 := c.hV
  have hae' : 0 < ⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫ := by linarith
  rw [hu, hv]
  show ((_ : ℝ) / _ - hh x) * _ + hh x * _ = _
  field_simp; ring

theorem sc_of_c (c : WCtx x F s t) (ht : 1 ≤ t) :
    Sc (sdOf x).p (sdOf x).m (sdOf x).h (sdOf x).κ (sdOf x).u (sdOf x).v0 (sdOf x).R (sdOf x).lam (sdOf x).θ
      (sdOf x).d0 (sdOf x).Q (sdOf x).D4 (sdOf x).R0 := by
  have a := scA_of_c c
  have b := reg2_of_c c
  have hu0 : 0 < (sdOf x).u := by linarith [b.hu1]
  have hl0 : 0 < (sdOf x).lam := by linarith [a.hm, a.hmL]
  have hRv : (sdOf x).v0 ≤ (sdOf x).R := by
    have : 0 ≤ (sdOf x).κ / (sdOf x).u := div_nonneg a.hκ0 hu0.le
    rw [b.e2]; nlinarith [b.hv0]
  have e1 : (1 - (sdOf x).lam) * (sdOf x).v0 + (sdOf x).lam * (sdOf x).u = (sdOf x).u * (sdOf x).v0 := by
    have h := b.e1
    rw [div_add_div _ _ hu0.ne' b.hv0.ne', div_eq_one_iff_eq (mul_ne_zero hu0.ne' b.hv0.ne')] at h
    linarith
  have e2 : (sdOf x).R * (sdOf x).u = (sdOf x).v0 * ((sdOf x).u + (sdOf x).κ) := by
    rw [b.e2]; field_simp
  have hQη : (sdOf x).Q ≤ (1 - (sdOf x).lam) * ((sdOf x).R * (1 - (sdOf x).θ) + (sdOf x).κ * (sdOf x).θ) := by
    have h2 : (sdOf x).Q ≤ (1 - (sdOf x).lam) * (sdOf x).B0 := (sc_q2_c c).2
    have : (sdOf x).R * (1 - (sdOf x).θ) + (sdOf x).κ * (sdOf x).θ = (sdOf x).B0 := by
      rw [a.eB0, a.eR]; ring
    rw [this]; exact h2
  have eQ : (sdOf x).Q = (sdOf x).p * (sdOf x).d0 * ((sdOf x).R0 + (sdOf x).θ * (1 - (sdOf x).θ)) := by
    rw [a.eQ, a.eP]
  exact
    { hp := a.hp, hl0 := hl0, hl1 := a.hl1, hθ0 := a.hθ0, hθ1 := a.hθ1, hh := a.hh, hhη := a.hhη,
      hκ0 := a.hκ0, hκm := a.hκm, hmL := a.hmL, hd := a.hd0, hD4 := D4_pos c, hR0 := a.hR0,
      hu := b.hu1, hv0 := b.hv0, hv01 := b.hv01, hRv := hRv, e1 := e1, e2 := e2,
      hRp := sc10_k1_g c, hup := sc10_k2_101k c, tang := tang_g c, hQv := hQ_of_t_ge_g c ht,
      hQη := hQη, eQ := eQ, hsd := (sc_c13_g c).1, htd := sc_θd_c c, hpd := (sc_c13_g c).2,
      k3 := sc10_k3_c c, k4 := (sc10_k4k12_c c).1, h6 := A113c.h6_113c c,
      hD4d := A113b.D4_le_d0_113b c (s_lt_of_t_ge' c ht) }

/-! ## Part 6: claim 1 -/

theorem claim1_113 :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), WCtx x F s t → 1 ≤ t →
      0 < z2end (sdOf x) → (sdOf x).p < 1 - (sdOf x).lam → 0 < G4 (sdOf x) := by
  intro x F s t c ht hz hp
  by_contra hGn
  push Not at hGn
  have S := sc_of_c c ht
  have a := scA_of_c c
  have hLd : L0T (sdOf x) * (sdOf x).p * ((sdOf x).lam - (sdOf x).κ) = (sdOf x).lam - (sdOf x).m := by
    have h1 : 0 < (sdOf x).lam - (sdOf x).κ := by linarith [a.hκm, a.hmL]
    unfold L0T; field_simp [a.hp.ne', h1.ne']
  have hG : (sdOf x).R * (1 - (sdOf x).θ) - (sdOf x).D4 * (sdOf x).R0 +
      L0T (sdOf x) * ((sdOf x).Q + (sdOf x).κ * ((sdOf x).R + (sdOf x).D4 * (sdOf x).θ)) ≤ 0 := hGn
  have hz' : (sdOf x).h * (1 - (sdOf x).θ) - (sdOf x).p * (sdOf x).R0 <
      L0T (sdOf x) * ((sdOf x).Q - (sdOf x).κ * ((sdOf x).p * (sdOf x).θ + (sdOf x).h)) := by
    unfold z2end at hz; linarith
  have hdlt : (sdOf x).d0 < 1 - (sdOf x).lam + (sdOf x).κ := by
    by_contra hh; push Not at hh
    exact two_b S hLd hG hz' hh
  have hLp := L_pos S hLd
  have hQp := Q_pos S
  have hRp := hR_pos S
  have hX4 : 0 < (sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ := by
    have h1 : 0 < (sdOf x).R * (1 - (sdOf x).θ) := mul_pos hRp (by linarith [S.hθ1])
    have h2 : 0 ≤ L0T (sdOf x) * ((sdOf x).Q + (sdOf x).κ * ((sdOf x).R + (sdOf x).D4 * (sdOf x).θ)) :=
      mul_nonneg hLp.le (by linarith only [mul_nonneg S.hκ0 (add_pos hRp (mul_pos S.hD4 S.hθ0)).le, hQp, hRp])
    linarith only [mul_nonneg S.hκ0 S.hθ0.le, hG, h1, h2]
  have hK8 : (sdOf x).v0 * ((sdOf x).Q + (sdOf x).h * ((sdOf x).D4 * (1 - (sdOf x).θ) - (sdOf x).κ)) <
      (((sdOf x).u - (sdOf x).h) * (sdOf x).v0 + (sdOf x).h * (sdOf x).u) *
        ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ) := by
    by_cases hp1 : (sdOf x).p ≤ 1 - (sdOf x).v0
    · have h1 := Y4_lt S hLd hG hz'
      have h2 := K_ge S hLd hG hp1
      linarith only [mul_lt_mul_of_pos_left h1 S.hv0, mul_le_mul_of_nonneg_right h2 hX4.le, h1, h2,
        hX4]
    · push Not at hp1
      exact Y4_lt_K S hLd hG hp1
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have he : ⟪F.N 3, x 6 - x 2⟫ ≤ 0 := c.hV
  have hKq : ⟪F.N 3, x 0 - x 2⟫ * ((sdOf x).Q + (sdOf x).h * ((sdOf x).D4 * (1 - (sdOf x).θ) - (sdOf x).κ)) <
      (⟪F.N 3, x 0 - x 2⟫ - (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫) *
        ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ) := by
    rw [K_ae c, mul_assoc] at hK8
    have h1 := lt_of_mul_lt_mul_left hK8 S.hv0.le
    have h2 := mul_lt_mul_of_pos_left h1 ha
    have : ⟪F.N 3, x 0 - x 2⟫ * ((⟪F.N 3, x 0 - x 2⟫ - (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫) /
        ⟪F.N 3, x 0 - x 2⟫ * ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ)) =
        (⟪F.N 3, x 0 - x 2⟫ - (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫) *
        ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ) := by field_simp
    linarith
  have hK2 : ⟪F.N 3, x 0 - x 2⟫ * ((sdOf x).D4 * ((sdOf x).h - (1 - (sdOf x).lam))) +
      (⟪F.N 3, x 0 - x 2⟫ - (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫) *
        ((sdOf x).D4 - (sdOf x).κ - (1 - (sdOf x).lam)) < 0 := by
    have hD4d : (sdOf x).D4 ≤ (sdOf x).d0 := S.hD4d
    have t1 : ⟪F.N 3, x 0 - x 2⟫ * ((sdOf x).D4 * ((sdOf x).h - (1 - (sdOf x).lam))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ha.le (mul_nonpos_of_nonneg_of_nonpos S.hD4.le (by linarith [S.hhη]))
    have hA : 0 < ⟪F.N 3, x 0 - x 2⟫ - (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫ := by
      have := S.hl0; have := S.hh
      have h3 : (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by show 0 ≤ (sdOf x).lam + (sdOf x).h; linarith) he
      linarith
    have t2 := mul_neg_of_pos_of_neg hA (show (sdOf x).D4 - (sdOf x).κ - (1 - (sdOf x).lam) < 0 by linarith)
    linarith
  have h46 := h46_geom c hKq
  have h8 := h8_geom c hK2
  exact (c.N.1.2.1.1.2.2.2.1) (lex0164_113e c hp h8 h46)

end Minimality.A113f
