/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24CollarA2
public import Minimality.Type24CollarC4

@[expose] public section

/-!
# Collar i = 2, cell `a3 > 1`: the sign facts of Claim A2 derived (OB1-LEVEL-WALLS sec. 23)

`collar_i2_a3gt1_core`: frame Z, named-fact literals + rows `G, FD, J, K46 >= 0` + `PK >= 0`
(`PK = (a3-1) k(n) = PhiA`) + class row `<x6-x2, x3-x2>_G <= 0` give `False`.  Derives `t > 1`, `a2 > 1`,
`D > 0`, `NG > 0`, `f3 > 0` from the identities I1, I2, I5, I6, I7; closing identity `closeC` (C).  Strictness:
the term `(a3-1)(t-1) Z2 D |x3-x2|^2` of (C) is strictly positive (G PD, `a3 > 1`).
`collar_i2_a3gt1_tree`: the same on `S0xFac 9 s0x_S24 x` (frame `frameY x 0 4 5 6`); the facet signs, `PhiA`
and the class row `rowL1_note x 1 0 2 6 2 0` are converted; the four pivot rows are carried in frame Z.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Minimality.T24.CollarA2S

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarI1
  Minimality.T24.CollarI1T Minimality.T24.CollarI2 Minimality.T24.CollarA2 Fz

/-- `PK = a3 K3 - (a3-1)(s Z2 + t mZ1)` (`= (a3-1) k(n) = PhiA` in frame Z). -/
def PK (p : Fz) : ℝ := p.a3 * (p.a1 * p.b2 - p.a2 * p.b1) - (p.a3 - 1) * (p.s * p.Z2 + p.t * (-p.Z1))

theorem I1 (p : Fz) : (p.t - 1) * (p.t * (1 - p.a1 - p.a3) + p.a2 * (p.s - 1)) =
    p.t * p.f1 + (p.t - p.a2) * (p.s + p.t - 1) := by
  simp only [Fz.f1]; ring

theorem I2 (p : Fz) : (p.s + p.t - 1) * (p.a2 - 1) =
    p.t * p.f1 + (p.t - 1) * (p.t * (p.a1 + p.a3) + (1 - p.s) * (p.a2 - 1)) := by
  simp only [Fz.f1]; ring

theorem I5 (p : Fz) : p.D = p.Z2 * (p.f1 + (p.t - 1) * (p.a1 + p.s * p.a3))
    + (-p.Z1) * (p.t - 1) * (p.a2 + p.a3 * p.t) := by
  simp only [Fz.D, Fz.f1, Fz.kq, Fz.k, cdet, Fz.Z1, Fz.Z2]; ring

theorem I6 (p : Fz) : p.NG = ((p.a3 - 1) * p.t + p.a2) * (p.Z2 * p.f1 + (-p.Z1) * p.a2 * (p.t - 1))
    + p.Z2 * (p.t - 1) * ((-p.a1) * (p.t - p.a2) + p.a2 * p.a3 * p.s) := by
  simp only [Fz.NG, Fz.f1, Fz.kq, Fz.k, cdet, Fz.Z1, Fz.Z2]; ring

theorem I7 (p : Fz) : p.f3 = p.s * (p.a2 - 1) * p.Z2 + p.a2 * (p.t - 1) * (-p.Z1) := by
  simp only [Fz.f3, Fz.kq, Fz.k, cdet, Fz.Z1, Fz.Z2]; ring

theorem closeC (p : Fz) (G : Fin 3 → Fin 3 → ℝ) (hs : ∀ a b, G a b = G b a) :
    p.a3 * (p.t - 1) * p.Z2 * p.D * ipG G (vP6 - p.P2) (p.P3 - p.P2) =
      (p.a3 - 1) * (p.t - 1) * p.Z2 * p.D * ipG G (p.P3 - p.P2) (p.P3 - p.P2)
      + p.NG * p.rowG G + p.a3 ^ 2 * (p.t - 1) ^ 2 * PK p * p.rowFD G
      + p.a3 * (p.t - 1) * p.f3 * PK p * p.rowK46 G
      + (p.t - p.a2) * p.Z2 * p.D * p.rowJ G + p.f1 * p.f3 * PK p * G 0 0 := by
  have h10 := hs 1 0; have h20 := hs 2 0; have h21 := hs 2 1
  simp only [PK, rowG, rowFD, rowJ, rowK46, ipG, Fin.sum_univ_three, P2, P3, vP6, vv, f3, f1, D, NG, kq,
    k, h, cdet, Z1, Z2, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  rw [h10, h20, h21]
  ring

/-- Collar i = 2, cell a3 > 1, frame Z, from the named facts. -/
theorem collar_i2_a3gt1_core (p : Fz) (G : Fin 3 → Fin 3 → ℝ) (hs : ∀ a b, G a b = G b a)
    (hPD : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < ipG G w w)
    (ha3 : 1 < p.a3) (hs0 : 0 < p.s) (ht0 : 0 < p.t) (ha1 : p.a1 < 0)
    (hZ2 : 0 < p.Z2) (hZ1 : p.Z1 < 0)
    (hF82 : 0 < p.t * (1 - p.a1 - p.a3) + p.a2 * (p.s - 1)) (hF85 : 0 < p.s + p.t - 1)
    (hg1 : p.a2 < p.t) (hg3 : 0 < p.f1) (hg5 : 0 < p.a1 + p.s * p.a3)
    (hg6 : 0 < p.t * (p.a1 + p.a3) + (1 - p.s) * (p.a2 - 1)) (hPK : 0 ≤ PK p)
    (hG : 0 ≤ p.rowG G) (hFD : 0 ≤ p.rowFD G) (hK : 0 ≤ p.rowK46 G) (hJ : 0 ≤ p.rowJ G)
    (hL : ipG G (vP6 - p.P2) (p.P3 - p.P2) ≤ 0) : False := by
  have ht1 : 1 < p.t := by nlinarith [I1 p, mul_pos ht0 hg3, mul_pos (sub_pos.2 hg1) hF85]
  have ha21 : 1 < p.a2 := by
    nlinarith [I2 p, mul_pos ht0 hg3, mul_pos (sub_pos.2 ht1) hg6]
  have h3 : 0 < p.a3 := by linarith
  have ht1' : 0 < p.t - 1 := by linarith
  have hmZ : 0 < -p.Z1 := by linarith
  have hf3 : 0 < p.f3 := by
    rw [I7]; have := sub_pos.2 ha21
    have : 0 < p.s * (p.a2 - 1) * p.Z2 := by positivity
    have : 0 < p.a2 * (p.t - 1) * (-p.Z1) := by positivity
    linarith
  have hD : 0 < p.D := by
    rw [I5]
    have : 0 < p.Z2 * (p.f1 + (p.t - 1) * (p.a1 + p.s * p.a3)) := by positivity
    have : 0 < (-p.Z1) * (p.t - 1) * (p.a2 + p.a3 * p.t) := by positivity
    linarith
  have hNG : 0 < p.NG := by
    rw [I6]
    have h1 : 0 < ((p.a3 - 1) * p.t + p.a2) * (p.Z2 * p.f1 + (-p.Z1) * p.a2 * (p.t - 1)) := by
      have := sub_pos.2 ha3; positivity
    have h2 : 0 ≤ p.Z2 * (p.t - 1) * ((-p.a1) * (p.t - p.a2) + p.a2 * p.a3 * p.s) := by
      have := sub_pos.2 hg1; have : 0 < -p.a1 := by linarith
      positivity
    linarith
  have hid := closeC p G hs
  have hpd : 0 < G 0 0 := by
    have := hPD (vv 1 0 0) (by
      intro h; have := congrFun h 0; simp [vv] at this)
    simpa [ipG, Fin.sum_univ_three, vv] using this
  have hw : p.P3 - p.P2 ≠ 0 := by
    intro h; have := congrFun h 2
    simp [P3, P2, vv] at this; linarith
  have hq := hPD _ hw
  have ha31 := sub_pos.2 ha3
  have hden : 0 < p.a3 * (p.t - 1) * p.Z2 * p.D := by positivity
  have e0 : 0 < (p.a3 - 1) * (p.t - 1) * p.Z2 * p.D * ipG G (p.P3 - p.P2) (p.P3 - p.P2) := by positivity
  have e1 : 0 ≤ p.NG * p.rowG G := by positivity
  have e2 : 0 ≤ p.a3 ^ 2 * (p.t - 1) ^ 2 * PK p * p.rowFD G := by positivity
  have e3 : 0 ≤ p.a3 * (p.t - 1) * p.f3 * PK p * p.rowK46 G := by positivity
  have e4 : 0 ≤ (p.t - p.a2) * p.Z2 * p.D * p.rowJ G := by
    have := sub_pos.2 hg1; positivity
  have e5 : 0 ≤ p.f1 * p.f3 * PK p * G 0 0 := by positivity
  have : p.a3 * (p.t - 1) * p.Z2 * p.D * ipG G (vP6 - p.P2) (p.P3 - p.P2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hden.le hL
  linarith

/-! ### Bridge to the tree -/

section Bridge

theorem sub_emb_g {n : ℕ} (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0) (i j : Fin n) :
    x i - x j = emb (frameE x v p q r) (frameY x v p q r i - frameY x v p q r j) := by
  have hi := frame_eq x v p q r hE i
  have hj := frame_eq x v p q r hE j
  simp only [emb, Matrix.mulVec_sub, WithLp.toLp_sub] at hi hj ⊢
  rw [hi, hj]; abel

theorem det3_g {n : ℕ} (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0)
    (a b c d e f : Fin n) :
    det3 (x a - x b) (x c - x d) (x e - x f) = (frameE x v p q r).det *
      (Matrix.of ![frameY x v p q r a - frameY x v p q r b, frameY x v p q r c - frameY x v p q r d,
        frameY x v p q r e - frameY x v p q r f]).det := by
  rw [sub_emb_g x v p q r hE a b, sub_emb_g x v p q r hE c d, sub_emb_g x v p q r hE e f, det3_emb]

theorem inner_g {n : ℕ} (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0)
    (a b c d : Fin n) :
    ⟪x a - x b, x c - x d⟫ = ipG (frameGram x v p q r)
      (frameY x v p q r a - frameY x v p q r b) (frameY x v p q r c - frameY x v p q r d) := by
  rw [sub_emb_g x v p q r hE a b, sub_emb_g x v p q r hE c d]
  simp only [ipG, frameGram_eq, Matrix.mul_apply, Matrix.transpose_apply, emb, PiLp.inner_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

theorem frameY_v {n : ℕ} (x : Fin n → ℝ³) (v p q r : Fin n) : frameY x v p q r v = 0 := by
  ext c; simp [frameY, Matrix.mulVec_zero]

theorem frameY_p {n : ℕ} (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0) :
    frameY x v p q r p = ![1, 0, 0] := by
  have he : Matrix.mulVec (frameE x v p q r) ![1, 0, 0] = WithLp.ofLp (x p - x v) := by
    ext c; simp [frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [frameY, ← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE),
    Matrix.one_mulVec]

theorem frameY_q {n : ℕ} (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0) :
    frameY x v p q r q = ![0, 1, 0] := by
  have he : Matrix.mulVec (frameE x v p q r) ![0, 1, 0] = WithLp.ofLp (x q - x v) := by
    ext c; simp [frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [frameY, ← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE),
    Matrix.one_mulVec]

theorem frameY_r {n : ℕ} (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0) :
    frameY x v p q r r = ![0, 0, 1] := by
  have he : Matrix.mulVec (frameE x v p q r) ![0, 0, 1] = WithLp.ofLp (x r - x v) := by
    ext c; simp [frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [frameY, ← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE),
    Matrix.one_mulVec]

theorem frameY_x3 {x : Fin 7 → ℝ³} (hE : (frameE x 0 4 5 6).det ≠ 0) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    frameY x 0 4 5 6 3 = ![s, t, 0] := by
  have he : Matrix.mulVec (frameE x 0 4 5 6) ![s, t, 0] = WithLp.ofLp (x 3 - x 0) := by
    ext c
    have hk := congrArg (fun v : ℝ³ => v c) hx3
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hk
    simp [frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hk]
    ring
  rw [frameY, ← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hE),
    Matrix.one_mulVec]

/-- The frame-Z parameters of a tree shape. -/
noncomputable def frameFz (x : Fin 7 → ℝ³) (s t : ℝ) : Fz :=
  ⟨s, t, frameY x 0 4 5 6 2 0, frameY x 0 4 5 6 2 1, frameY x 0 4 5 6 2 2,
    frameY x 0 4 5 6 1 0, frameY x 0 4 5 6 1 1, frameY x 0 4 5 6 1 2⟩

end Bridge

/-- Sign facts (frame Z) from facets 4 and 2: `a2 < t`, `0 < a2`, `0 < b2`, `a1 < 0`, `0 < a1 + s a3`. -/
theorem facet_g1 (d5 a2 b2 t : ℝ) (hd5 : d5 < 0) (h2 : a2 * d5 < 0) (h1 : b2 * d5 < 0)
    (hg : t * d5 < a2 * d5) : 0 < a2 ∧ 0 < b2 ∧ a2 < t := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem facet_g5 (e4 e6 a1 a3 s : ℝ) (he4 : e4 < 0) (he6 : e6 < 0) (ha3 : 0 < a3)
    (hz : a1 * e4 + a3 * e6 = 0) (hg : s * e4 < e6) : a1 < 0 ∧ 0 < a1 + s * a3 := by
  constructor <;> nlinarith

theorem facet_g8 (c0 c5 f2 s t a1 a2 a3 : ℝ) (ht : 0 < t) (hc0 : c0 < 0) (hc5 : c5 < 0)
    (hz : c0 * (1 - s - t) + t * c5 = 0) (hf2 : c0 * (1 - a1 - a2 - a3) + a2 * c5 = f2)
    (hf2n : f2 < 0) (hg : c5 < f2) :
    0 < s + t - 1 ∧ 0 < t * (1 - a1 - a3) + a2 * (s - 1) ∧
      0 < t * (a1 + a3) + (1 - s) * (a2 - 1) := by
  have h85 : 0 < s + t - 1 := by nlinarith
  have key : (s + t - 1) * f2 = c5 * (t * (1 - a1 - a3) + a2 * (s - 1)) := by
    rw [← hf2]; linear_combination (-(1 - a1 - a2 - a3)) * hz
  refine ⟨h85, ?_, ?_⟩
  · by_contra hh; push Not at hh; nlinarith [mul_pos h85 (neg_pos.2 hf2n)]
  · by_contra hh; push Not at hh
    nlinarith [mul_pos h85 (sub_pos.2 hg)]

theorem facet_g3 (s t a1 a2 a3 c0 c4 c6 : ℝ) (hs : 0 < s) (ha3 : 0 < a3) (hc0 : c0 < 0)
    (hc4 : s * c4 = (s + t - 1) * c0) (hf6 : c0 * (1 - a1 - a2 - a3) + a1 * c4 + a3 * c6 = 0)
    (hg3 : c6 < c4) : 0 < (1 - t) * (a1 + a3) + s * (a2 - 1) := by
  have h1 : a3 * c6 < a3 * c4 := mul_lt_mul_of_pos_left hg3 ha3
  have h2 : c0 * (1 - a1 - a2 - a3) + (a1 + a3) * c4 > 0 := by nlinarith
  have h3 : s * (c0 * (1 - a1 - a2 - a3) + (a1 + a3) * c4) > 0 := mul_pos hs h2
  have h4 : s * (c0 * (1 - a1 - a2 - a3) + (a1 + a3) * c4) =
      c0 * (s * (1 - a1 - a2 - a3) + (a1 + a3) * (s + t - 1)) := by
    linear_combination (a1 + a3) * hc4
  have h5 : s * (1 - a1 - a2 - a3) + (a1 + a3) * (s + t - 1) =
      -((1 - t) * (a1 + a3) + s * (a2 - 1)) := by ring
  rw [h4, h5] at h3
  by_contra hh; push Not at hh
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hc0.le hh]

theorem facet_Z (a1 a2 a3 b1 b2 b3 d4 d5 d6 u4 u5 : ℝ) (hd4 : d4 < 0) (hd5 : d5 < 0) (hd6 : d6 < 0)
    (ha : a1 * d4 + a2 * d5 + a3 * d6 = 0) (hb : b1 * d4 + b2 * d5 + b3 * d6 = 0)
    (hu4 : u4 < 0) (hbu : b1 * u4 + b2 * u5 = 0) (hau : a1 * u4 + a2 * u5 < 0)
    (hb2 : 0 < b2) :
    0 < a2 * b3 - a3 * b2 ∧ 0 < a3 * b1 - a1 * b3 := by
  have hK : 0 < a1 * b2 - a2 * b1 := by
    have : (a1 * b2 - a2 * b1) * u4 = b2 * (a1 * u4 + a2 * u5) := by linear_combination (-a2) * hbu
    nlinarith [mul_neg_of_pos_of_neg hb2 hau]
  have e1 : (a1 * b2 - a2 * b1) * d4 = (a2 * b3 - a3 * b2) * d6 := by
    linear_combination b2 * ha - a2 * hb
  have e2 : (a1 * b2 - a2 * b1) * d5 = (a3 * b1 - a1 * b3) * d6 := by
    linear_combination (-b1) * ha + a1 * hb
  constructor <;> nlinarith [mul_neg_of_pos_of_neg hK hd4, mul_neg_of_pos_of_neg hK hd5]

theorem phiA_pk {x : Fin 7 → ℝ³} (hE : (frameE x 0 4 5 6).det ≠ 0) (hEY : (frameE x 1 0 2 6).det ≠ 0)
    {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6)) : 0 ≤ PK (frameFz x s t) := by
  have hY3 := frameY_x3 hE hx3
  have hY4 := frameY_p x 0 4 5 6 hE
  have hY5 := frameY_q x 0 4 5 6 hE
  have hY6 := frameY_r x 0 4 5 6 hE
  have hY0 := frameY_v x 0 4 5 6
  have hY3a : frameY x 0 4 5 6 3 0 = s := by rw [hY3]; rfl
  have hY3b : frameY x 0 4 5 6 3 1 = t := by rw [hY3]; rfl
  have hY3c : frameY x 0 4 5 6 3 2 = 0 := by rw [hY3]; rfl
  have e1 := det3_g x 1 0 2 6 hEY 4 0 5 0 1 0
  have e2 := det3_g x 1 0 2 6 hEY 3 2 6 2 0 2
  have e3 := det3_g x 1 0 2 6 hEY 4 0 5 0 2 0
  have e4 := det3_g x 1 0 2 6 hEY 3 2 6 2 1 2
  have f1 := det3_g x 0 4 5 6 hE 4 0 5 0 1 0
  have f2 := det3_g x 0 4 5 6 hE 3 2 6 2 0 2
  have f3 := det3_g x 0 4 5 6 hE 4 0 5 0 2 0
  have f4 := det3_g x 0 4 5 6 hE 3 2 6 2 1 2
  unfold PhiA at hPhiA
  generalize (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0, frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
    frameY x 1 0 2 6 1 - frameY x 1 0 2 6 0]).det = A1 at hPhiA e1
  generalize (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2, frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2,
    frameY x 1 0 2 6 0 - frameY x 1 0 2 6 2]).det = A2 at hPhiA e2
  generalize (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0, frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
    frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0]).det = A3 at hPhiA e3
  generalize (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2, frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2,
    frameY x 1 0 2 6 1 - frameY x 1 0 2 6 2]).det = A4 at hPhiA e4
  have hPKe : PK (frameFz x s t) =
      (Matrix.of ![frameY x 0 4 5 6 4 - frameY x 0 4 5 6 0, frameY x 0 4 5 6 5 - frameY x 0 4 5 6 0,
        frameY x 0 4 5 6 1 - frameY x 0 4 5 6 0]).det *
      (Matrix.of ![frameY x 0 4 5 6 3 - frameY x 0 4 5 6 2, frameY x 0 4 5 6 6 - frameY x 0 4 5 6 2,
        frameY x 0 4 5 6 0 - frameY x 0 4 5 6 2]).det +
      (Matrix.of ![frameY x 0 4 5 6 4 - frameY x 0 4 5 6 0, frameY x 0 4 5 6 5 - frameY x 0 4 5 6 0,
        frameY x 0 4 5 6 2 - frameY x 0 4 5 6 0]).det *
      ((Matrix.of ![frameY x 0 4 5 6 3 - frameY x 0 4 5 6 2, frameY x 0 4 5 6 6 - frameY x 0 4 5 6 2,
        frameY x 0 4 5 6 1 - frameY x 0 4 5 6 2]).det -
       (Matrix.of ![frameY x 0 4 5 6 3 - frameY x 0 4 5 6 2, frameY x 0 4 5 6 6 - frameY x 0 4 5 6 2,
        frameY x 0 4 5 6 0 - frameY x 0 4 5 6 2]).det) := by
    simp only [PK, frameFz, Fz.Z1, Fz.Z2, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY4, hY5, hY6, hY3a, hY3b, hY3c,
      Pi.zero_apply]
    simp
    ring
  rw [hPKe]
  generalize (Matrix.of ![frameY x 0 4 5 6 4 - frameY x 0 4 5 6 0, frameY x 0 4 5 6 5 - frameY x 0 4 5 6 0,
    frameY x 0 4 5 6 1 - frameY x 0 4 5 6 0]).det = B1 at f1 ⊢
  generalize (Matrix.of ![frameY x 0 4 5 6 3 - frameY x 0 4 5 6 2, frameY x 0 4 5 6 6 - frameY x 0 4 5 6 2,
    frameY x 0 4 5 6 0 - frameY x 0 4 5 6 2]).det = B2 at f2 ⊢
  generalize (Matrix.of ![frameY x 0 4 5 6 4 - frameY x 0 4 5 6 0, frameY x 0 4 5 6 5 - frameY x 0 4 5 6 0,
    frameY x 0 4 5 6 2 - frameY x 0 4 5 6 0]).det = B3 at f3 ⊢
  generalize (Matrix.of ![frameY x 0 4 5 6 3 - frameY x 0 4 5 6 2, frameY x 0 4 5 6 6 - frameY x 0 4 5 6 2,
    frameY x 0 4 5 6 1 - frameY x 0 4 5 6 2]).det = B4 at f4 ⊢
  have hZ : (frameE x 0 4 5 6).det ≠ 0 := hE
  generalize (frameE x 0 4 5 6).det = dZ at *
  generalize (frameE x 1 0 2 6).det = dY at *
  have key : dY ^ 2 * (A1 * A2 + A3 * (A4 - A2)) = dZ ^ 2 * (B1 * B2 + B3 * (B4 - B2)) := by
    have g1 : dY * A1 = dZ * B1 := by rw [← e1, ← f1]
    have g2 : dY * A2 = dZ * B2 := by rw [← e2, ← f2]
    have g3 : dY * A3 = dZ * B3 := by rw [← e3, ← f3]
    have g4 : dY * A4 = dZ * B4 := by rw [← e4, ← f4]
    linear_combination (dY * A2) * g1 + (dZ * B1) * g2 + (dY * A4) * g3 + (dZ * B3) * g4
      - (dY * A2) * g3 - (dZ * B3) * g2
  have hd2 : 0 < dZ ^ 2 := by positivity
  have hpos : 0 ≤ dZ ^ 2 * (B1 * B2 + B3 * (B4 - B2)) := by
    rw [← key]; exact mul_nonneg (sq_nonneg _) hPhiA
  exact nonneg_of_mul_nonneg_right hpos hd2


theorem frameE_det_ne_Y {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : (frameE x 1 0 2 6).det ≠ 0 :=
  frameE_det_ne_of_fac F

/-- **Collar i = 2, cell a3 > 1, on the tree** (Claim A2 sign facts derived; rows carried in frame Z). -/
theorem collar_i2_a3gt1_tree {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) < F.f 4 (x 2)) (hg3 : F.f 6 (x 6) < F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) < F.f 2 (x 6)) (hg6 : F.f 8 (x 5) < F.f 8 (x 2))
    (ha3 : F.f 3 (x 2) < F.f 3 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6))
    (hG : 0 ≤ (frameFz x s t).rowG (frameGram x 0 4 5 6))
    (hFD : 0 ≤ (frameFz x s t).rowFD (frameGram x 0 4 5 6))
    (hK : 0 ≤ (frameFz x s t).rowK46 (frameGram x 0 4 5 6))
    (hJ : 0 ≤ (frameFz x s t).rowJ (frameGram x 0 4 5 6))
    (hL : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 2 0) ≤ 0) : False := by
  have hE := frameE_0456_ne F hx3
  have hEY := frameE_det_ne_Y F
  have hY3 := frameY_x3 hE hx3
  have hY4 := frameY_p x 0 4 5 6 hE
  have hY5 := frameY_q x 0 4 5 6 hE
  have hY6 := frameY_r x 0 4 5 6 hE
  have hY0 := frameY_v x 0 4 5 6
  have hY3a : frameY x 0 4 5 6 3 0 = s := by rw [hY3]; rfl
  have hY3b : frameY x 0 4 5 6 3 1 = t := by rw [hY3]; rfl
  have hY3c : frameY x 0 4 5 6 3 2 = 0 := by rw [hY3]; rfl
  -- facet 3: a3 > 1
  have l3 := f_lin F 0 4 5 6 hE 3 2
  rw [F.zero 3 0 (by decide), F.zero 3 4 (by decide), F.zero 3 5 (by decide)] at l3
  have h3x6 := F.neg 3 6 (by decide)
  have ha31 : 1 < frameY x 0 4 5 6 2 2 := by
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hh) h3x6.le]
  have ha3p : 0 < frameY x 0 4 5 6 2 2 := by linarith
  -- facet 4
  have l4 := f_lin F 0 4 5 6 hE 4 2
  have l4b := f_lin F 0 4 5 6 hE 4 3
  have l4c := f_lin F 0 4 5 6 hE 4 1
  rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at l4 l4b l4c
  rw [hY3a, hY3b, hY3c] at l4b
  have hd5 := F.neg 4 5 (by decide)
  have h42 := F.neg 4 2 (by decide)
  have h41 := F.neg 4 1 (by decide)
  obtain ⟨ha2, hb2, hgg1⟩ := facet_g1 (F.f 4 (x 5)) (frameY x 0 4 5 6 2 1) (frameY x 0 4 5 6 1 1) t hd5
    (by rw [l4] at h42; linarith) (by rw [l4c] at h41; linarith)
    (by rw [l4b, l4] at hg1; linarith)
  -- facet 2
  have l2 := f_lin F 0 4 5 6 hE 2 2
  have l2b := f_lin F 0 4 5 6 hE 2 3
  rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at l2
  rw [F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at l2b
  rw [hY3a, hY3b, hY3c] at l2b
  have he4 := F.neg 2 4 (by decide)
  have he6 := F.neg 2 6 (by decide)
  obtain ⟨ha1, hgg5⟩ := facet_g5 (F.f 2 (x 4)) (F.f 2 (x 6)) (frameY x 0 4 5 6 2 0)
    (frameY x 0 4 5 6 2 2) s he4 he6 ha3p (by linarith) (by rw [l2b] at hg5; linarith)
  -- facet 8
  have l8 := f_lin F 0 4 5 6 hE 8 2
  have l8b := f_lin F 0 4 5 6 hE 8 3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at l8 l8b
  rw [F.zero 8 3 (by decide)] at l8b
  rw [hY3a, hY3b, hY3c] at l8b
  have hc0 := F.neg 8 0 (by decide)
  have hc5 := F.neg 8 5 (by decide)
  have h82 := F.neg 8 2 (by decide)
  obtain ⟨hF85, hF82, hmg6⟩ := facet_g8 (F.f 8 (x 0)) (F.f 8 (x 5)) (F.f 8 (x 2)) s t
    (frameY x 0 4 5 6 2 0) (frameY x 0 4 5 6 2 1) (frameY x 0 4 5 6 2 2) ht hc0 hc5
    (by linarith) (by rw [l8]; ring) h82 hg6
  -- facet 6
  have l6 := f_lin F 0 4 5 6 hE 6 2
  have l6b := f_lin F 0 4 5 6 hE 6 3
  rw [F.zero 6 2 (by decide), F.zero 6 5 (by decide)] at l6
  rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at l6b
  rw [hY3a, hY3b, hY3c] at l6b
  have h60 := F.neg 6 0 (by decide)
  have hgg3 := facet_g3 s t (frameY x 0 4 5 6 2 0) (frameY x 0 4 5 6 2 1) (frameY x 0 4 5 6 2 2)
    (F.f 6 (x 0)) (F.f 6 (x 4)) (F.f 6 (x 6)) hs ha3p h60 (by linarith) (by linarith) hg3
  -- facets 0 and 1
  have l0a := f_lin F 0 4 5 6 hE 0 2
  have l0b := f_lin F 0 4 5 6 hE 0 1
  rw [F.zero 0 2 (by decide), F.zero 0 0 (by decide)] at l0a
  rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide)] at l0b
  have l1a := f_lin F 0 4 5 6 hE 1 2
  have l1b := f_lin F 0 4 5 6 hE 1 1
  rw [F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at l1a l1b
  rw [F.zero 1 1 (by decide)] at l1b
  have h04 := F.neg 0 4 (by decide)
  have h05 := F.neg 0 5 (by decide)
  have h06 := F.neg 0 6 (by decide)
  have h14 := F.neg 1 4 (by decide)
  have h12 := F.neg 1 2 (by decide)
  obtain ⟨hZ2, hmZ1⟩ := facet_Z (frameY x 0 4 5 6 2 0) (frameY x 0 4 5 6 2 1) (frameY x 0 4 5 6 2 2)
    (frameY x 0 4 5 6 1 0) (frameY x 0 4 5 6 1 1) (frameY x 0 4 5 6 1 2)
    (F.f 0 (x 4)) (F.f 0 (x 5)) (F.f 0 (x 6)) (F.f 1 (x 4)) (F.f 1 (x 5)) h04 h05 h06
    (by linarith) (by linarith) h14 (by linarith) (by rw [l1a] at h12; linarith) hb2
  -- PhiA
  have hPK := phiA_pk hE hEY hx3 hPhiA
  -- class row
  have hsy : ∀ a b, frameGram x 1 0 2 6 a b = frameGram x 1 0 2 6 b a := frameGram_symm x 1 0 2 6
  have eL : rowL1_note x 1 0 2 6 2 0 =
      symOuter (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2) (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2) := rfl
  rw [eL, pairG_symOuter_eq _ hsy, ← inner_g x 1 0 2 6 hEY 6 2 3 2, inner_g x 0 4 5 6 hE 6 2 3 2] at hL
  have hv2 : frameY x 0 4 5 6 2 = (frameFz x s t).P2 := by
    ext i; fin_cases i <;> rfl
  have hv3 : frameY x 0 4 5 6 3 = (frameFz x s t).P3 := by
    rw [hY3]; ext i; fin_cases i <;> rfl
  have hv6 : frameY x 0 4 5 6 6 = vP6 := by
    rw [hY6]; ext i; fin_cases i <;> rfl
  rw [hv2, hv3, hv6] at hL
  exact collar_i2_a3gt1_core (frameFz x s t) (frameGram x 0 4 5 6) (frameGram_symm x 0 4 5 6)
    (fun w hw => frameGram_quad x 0 4 5 6 hE w hw) ha31 hs ht ha1 hZ2 (by
      show frameY x 0 4 5 6 2 0 * frameY x 0 4 5 6 1 2 - frameY x 0 4 5 6 2 2 * frameY x 0 4 5 6 1 0 < 0
      linarith)
    hF82 hF85 hgg1 hgg3 hgg5 hmg6 hPK hG hFD hK hJ hL


/-- Satisfiability of the core hypotheses (without the rows) at the collar shape `s0_9`. -/
theorem collar_i2_core_signs_sat :
    let p : Fz := ⟨681 / 500, 1661 / 500, -64142 / 93573, 195998 / 93573, 39121 / 31191,
      -183805 / 343101, 14345 / 31191, 228991 / 228734⟩
    1 < p.a3 ∧ 0 < p.s ∧ 0 < p.t ∧ p.a1 < 0 ∧ 0 < p.Z2 ∧ p.Z1 < 0 ∧
      0 < p.t * (1 - p.a1 - p.a3) + p.a2 * (p.s - 1) ∧ 0 < p.s + p.t - 1 ∧ p.a2 < p.t ∧ 0 < p.f1 ∧
      0 < p.a1 + p.s * p.a3 ∧ 0 < p.t * (p.a1 + p.a3) + (1 - p.s) * (p.a2 - 1) ∧ 0 ≤ PK p := by
  intro p
  simp only [p, PK, Fz.Z1, Fz.Z2, Fz.f1]
  norm_num

end Minimality.T24.CollarA2S
