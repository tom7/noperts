module

public import Minimality.A101
public import Minimality.A114g
public import Minimality.A114f
public import Minimality.A113c
public import Minimality.A114e

@[expose] public section

set_option autoImplicit false

namespace Minimality.A114i

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83
open Minimality.A101
open Minimality.A114g
open Minimality.A113c
open Minimality.WallEdges (chi dlt lam F4 F5 L4 L5 K4 mm hh)

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- u convention: in `Ctx2b101b` (Astra's regime) `u >= 1 >= v0 > 0`, `0 < v <= v0` (`Reg2`);
(the A83 `Sc6` regime `u < 1 < v0` is the other one, `Ctx`). -/
theorem u_convention (c : Ctx2b101b x F s t) :
    1 ≤ (sdOf x).u ∧ (sdOf x).v0 ≤ 1 ∧ 0 < (sdOf x).v ∧ (sdOf x).v ≤ (sdOf x).v0 := by
  have b := reg2_of_101b c
  exact ⟨b.hu1, b.hv01, b.hv, b.hv0v⟩

/-- the Gram frame of `(A,B,C) = (x0-x1, x2-x1, x6-x1)`, normalised by `DD = |C-B|^2` -/
theorem gf_of_ctx (c : Ctx2b101b x F s t) :
    GF (q83A x / DD x) (-q83AB x / DD x) (-q83AC x / DD x) (-q83BC x / DD x) (q83B x / DD x) (q83C x / DD x)
      (pp x) (mm x) (hh x) (QQ x / DD x) := by
  obtain ⟨R1, R2, hDD, hI2, hχ, hQ, hPP⟩ := gram_data_2_101b c
  obtain ⟨gAB, gAC, gAB', gAC', gBC', gA, gB, gC⟩ := gm_pos83_2_101b c
  have a := scA_of_2_101b c
  have hD : 0 < DD x := by rw [hDD]; nlinarith [gA, gB, gC, gBC', gAB', gAC']
  have hDD' : DD x = q83C x - 2 * q83BC x + q83B x := hDD
  have hQe : QQ x = pp x * enD0 x * PP x := by
    have := a.eQ
    simp only [sdOf] at this
    field_simp at this
    linarith
  have hPpos : 0 < PP x := PP_pos_2_101b c
  have hp0 : 0 < pp x := a.hp
  have hm0 : 0 < mm x := a.hm
  have hh0 : 0 < hh x := a.hh
  have hd0 : 0 < enD0 x := a.hd0
  have hQ' : QQ x = (pp x + mm x + hh x) * (pp x * q83AB x + mm x * q83B x + hh x * q83BC x) := by
    rw [hQe]; exact hQ
  refine ⟨?_, ?_, ?_, ?_, hp0, hm0, hh0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp; linarith
  · rw [show (pp x + mm x + hh x) * (pp x * (q83A x / DD x) - mm x * (-q83AB x / DD x) - hh x * (-q83AC x / DD x))
        = (pp x + mm x + hh x) * (pp x * q83A x + mm x * q83AB x + hh x * q83AC x) / DD x by ring, R2, ← hQ']
  · rw [show (pp x + mm x + hh x) * (-pp x * (-q83AB x / DD x) + mm x * (q83B x / DD x) - hh x * (-q83BC x / DD x))
        = (pp x + mm x + hh x) * (pp x * q83AB x + mm x * q83B x + hh x * q83BC x) / DD x by ring, ← hQ']
  · rw [show (pp x + mm x + hh x) * (-pp x * (-q83AC x / DD x) - mm x * (-q83BC x / DD x) + hh x * (q83C x / DD x))
        = (pp x + mm x + hh x) * (pp x * q83AC x + mm x * q83BC x + hh x * q83C x) / DD x by ring, R1, ← hQ']
  · rw [hQe]; have := mul_pos (mul_pos hp0 hd0) hPpos; positivity
  · exact div_nonneg (neg_nonneg.2 gAB') hD.le
  · exact div_nonneg (neg_nonneg.2 gAC') hD.le
  · exact div_nonneg (neg_nonneg.2 gBC') hD.le
  · positivity
  · positivity
  · rw [div_pow, div_mul_div_comm, ← sq]
    exact div_lt_div_of_pos_right (by nlinarith) (by positivity)

/-- the Gram variables as plain abbreviations -/
theorem dict_theta (c : Ctx2b101b x F s t) :
    (sdOf x).θ = (-q83AB x / DD x) - (-q83AC x / DD x) + (-q83BC x / DD x) + q83B x / DD x ∧
    (sdOf x).H = q83A x / DD x + 2 * (-q83AB x / DD x) + q83B x / DD x := by
  obtain ⟨R1, R2, hDD, hI2, hχ, hQ, hPP⟩ := gram_data_2_101b c
  obtain ⟨gAB, gAC, gAB', gAC', gBC', gA, gB, gC⟩ := gm_pos83_2_101b c
  have hD : 0 < DD x := by rw [hDD]; nlinarith [gA, gB, gC, gBC', gAB', gAC']
  constructor
  · simp only [sdOf, th]; rw [hχ]; field_simp; ring
  · simp only [sdOf]; rw [hI2]; field_simp; ring

/-- (7) full: `h σ - m θ <= (u-1) θ` -/
theorem h7full (c : Ctx2b101b x F s t) :
    (sdOf x).h * (1 - (sdOf x).θ) - (sdOf x).m * (sdOf x).θ ≤ ((sdOf x).u - 1) * (sdOf x).θ := by
  have h7 := A114f.h7_114f c
  have a := scA_of_2_101b c
  have b := reg2_of_101b c
  obtain ⟨q1, -, -⟩ := sc8q_2_101b c
  have hl0 : 0 < (sdOf x).lam := by linarith [a.hm, a.hmL]
  have hu0 : 0 < (sdOf x).u := by linarith [b.hu1]
  have e : 1 / (sdOf x).v0 - 1 / (sdOf x).u = ((sdOf x).u - 1) / ((sdOf x).u * (sdOf x).lam) := by
    have h1 := b.e1
    have hv := b.hv0
    field_simp at h1 ⊢
    nlinarith [h1]
  rw [e] at h7
  refine h7.trans ?_
  rw [mul_div_assoc', div_le_iff₀ (mul_pos hu0 hl0)]
  nlinarith [mul_nonneg (sub_nonneg.2 b.hu1) (mul_pos hu0 hl0).le, q1, mul_le_mul_of_nonneg_left q1 (sub_nonneg.2 b.hu1)]

/-- `Q >= m u θ` (A114 (6)) -/
theorem Qmu (c : Ctx2b101b x F s t) : (sdOf x).m * (sdOf x).u * (sdOf x).θ ≤ (sdOf x).Q := by
  have a := scA_of_2_101b c
  obtain ⟨-, -, k3⟩ := sc8q_2_101b c
  have h1 : (sdOf x).θ * ((sdOf x).m * (sdOf x).u) ≤ (sdOf x).θ * ((sdOf x).p * (sdOf x).d0 * ((sdOf x).R0 + (1 - (sdOf x).θ))) :=
    mul_le_mul_of_nonneg_left k3 a.hθ0.le
  have h2 : 0 ≤ (sdOf x).p * (sdOf x).d0 * (sdOf x).R0 * (1 - (sdOf x).θ) :=
    mul_nonneg (mul_nonneg (mul_nonneg a.hp.le a.hd0.le) a.hR0) (by linarith [a.hθ1])
  rw [a.eQ, a.eP]; nlinarith

/-- depth dictionary (1) in the Lean frame: `<x_v - x_1, T> / DD` -/
theorem zdict (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (α β γ : ℝ) :
    ⟪x v - x 1, α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1)⟫ =
      oblX0 x v * (α * q83A x + β * q83AB x + γ * q83AC x) + oblX2 x v * (α * q83AB x + β * q83B x + γ * q83BC x)
      + oblX6 x v * (α * q83AC x + β * q83BC x + γ * q83C x) := by
  rw [Cell2LC.hrep x F v]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, q83A, q83AB, q83AC, q83B, q83BC, q83C]
  rw [real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1),
    real_inner_comm (x 2 - x 1) (x 6 - x 1)]
  ring

theorem zdictA (α β γ : ℝ) :
    ⟪x 0 - x 1, α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1)⟫ =
      α * q83A x + β * q83AB x + γ * q83AC x := by
  simp only [inner_add_right, real_inner_smul_right, q83A, q83AB, q83AC]

theorem zdictC (α β γ : ℝ) :
    ⟪x 6 - x 1, α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1)⟫ =
      α * q83AC x + β * q83BC x + γ * q83C x := by
  simp only [inner_add_right, real_inner_smul_right, q83AC, q83BC, q83C]
  rw [real_inner_comm (x 0 - x 1) (x 6 - x 1), real_inner_comm (x 2 - x 1) (x 6 - x 1)]

/-- (12), branch `D >= 0` (A114 2b), at the real view `T = pA + hC`:
`z0 > 0`, `z0 <= z6`, `z6 < z3`, `z0 <= z5` (depths of `x_v - x_1`). -/
theorem rowsP_114i (c : W3 x F s t) (hD : 0 ≤ hh x * (1 - th x) - pp x * (sdOf x).R0) :
    0 < ⟪x 0 - x 1, pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + hh x • (x 6 - x 1)⟫ ∧
    ⟪x 0 - x 1, pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + hh x • (x 6 - x 1)⟫ ≤
      ⟪x 6 - x 1, pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + hh x • (x 6 - x 1)⟫ ∧
    ⟪x 6 - x 1, pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + hh x • (x 6 - x 1)⟫ <
      ⟪x 3 - x 1, pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + hh x • (x 6 - x 1)⟫ ∧
    ⟪x 0 - x 1, pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + hh x • (x 6 - x 1)⟫ ≤
      ⟪x 5 - x 1, pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + hh x • (x 6 - x 1)⟫ := by
  have c2 := ctx2b_of_w3_101b c
  have G := gf_of_ctx c2
  obtain ⟨hθ, hH⟩ := dict_theta c2
  have a := scA_of_2_101b c2
  have b := reg2_of_101b c2
  have W := A54.wd_of A54.psiPos c2.N
  have hF5 := WallEdges.F5_pos F W.H.hhp
  obtain ⟨-, -, k3⟩ := sc8q_2_101b c2
  have k2 := sc10_k2_101k c.c
  have hDD : 0 < DD x := DD_pos F
  obtain ⟨a5, b5, c5⟩ := A114e.obl5_114e c2
  have o3b : oblX2 x 3 = WallEdges.mm x + (1 - WallEdges.lam x) := by unfold WallEdges.mm; ring
  have o3c : oblX6 x 3 = WallEdges.hh x + WallEdges.lam x := by unfold WallEdges.hh; ring
  have hD' : 0 ≤ hh x * (1 - (sdOf x).θ) - pp x * (sdOf x).R0 := by simpa [sdOf] using hD
  have hR0 : (sdOf x).R0 = (sdOf x).H - (sdOf x).θ := a.eR0
  have z0 := rowP_z0 G
  have z6 := rowP_z6 G hD' hθ hH hR0
  have z3 := rowP_z3 G (u := (sdOf x).u) (lam := lam x) hθ a.hθ0 a.hmL a.hl1 (show 1 - (sdOf x).lam < (sdOf x).u by linarith [b.hu1, a.hm, a.hmL]) k2 (Qmu c2) (h7full c2)
  have z5 := rowP_z5 G (u := (sdOf x).u) (d := (sdOf x).d0) a.hθ0 hθ hH hR0 (by have := a.eQ; rw [a.eP] at this; exact this) a.hd0 a.hR0 hD' k3
  have o3 : oblX0 x 3 = pp x := rfl
  have e0 := zdictA (x := x) (pp x) 0 (hh x)
  have e6 := zdictC (x := x) (pp x) 0 (hh x)
  have e3 := zdict F 3 (pp x) 0 (hh x)
  have e5 := zdict F 5 (pp x) 0 (hh x)
  have eB : pp x * q83AB x + 0 * q83B x + hh x * q83BC x = DD x * (-pp x * (-q83AB x / DD x) - hh x * (-q83BC x / DD x)) := by
    field_simp; ring
  have eA : pp x * q83A x + 0 * q83AB x + hh x * q83AC x = DD x * (pp x * (q83A x / DD x) - hh x * (-q83AC x / DD x)) := by
    field_simp; ring
  have eC : pp x * q83AC x + 0 * q83BC x + hh x * q83C x = DD x * (-pp x * (-q83AC x / DD x) + hh x * (q83C x / DD x)) := by
    field_simp; ring
  rw [e0, e6, e3, e5, eA, eC]
  rw [eB, o3, o3b, o3c, a5, b5, c5]
  set z0' := pp x * (q83A x / DD x) - hh x * (-q83AC x / DD x)
  set z2' := -pp x * (-q83AB x / DD x) - hh x * (-q83BC x / DD x)
  set z6' := -pp x * (-q83AC x / DD x) + hh x * (q83C x / DD x)
  have h5 : 0 ≤ (pp x * z0' + mm x * z2' + hh x * z6') - (sdOf x).u * (z0' - z2') := z5
  have hu5 : enU x = (sdOf x).u := rfl
  have pz0 : 0 < z0' := z0
  have h6' : z0' ≤ z6' := z6
  have h3' : z6' < pp x * z0' + (mm x + (1 - lam x)) * z2' + (hh x + lam x) * z6' := z3
  have hF5' := mul_nonneg hF5.le h5
  rw [hu5]
  refine ⟨mul_pos hDD pz0, mul_le_mul_of_nonneg_left h6' hDD.le, by have := mul_lt_mul_of_pos_left h3' hDD; linarith, ?_⟩
  have : DD x * ((1 - F5 x * ((sdOf x).u - pp x)) * z0' + F5 x * ((sdOf x).u + mm x) * z2' + F5 x * hh x * z6') -
      DD x * z0' = DD x * (F5 x * ((pp x * z0' + mm x * z2' + hh x * z6') - (sdOf x).u * (z0' - z2'))) := by ring
  have := mul_nonneg hDD.le hF5'
  linarith

end Minimality.A114i
