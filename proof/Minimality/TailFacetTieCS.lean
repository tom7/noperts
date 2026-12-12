module

public import Minimality.ResidueRT246
public import Minimality.TriView246

@[expose] public section

/-!
# s717: letters L716a-e for the `c <= 1` stratum (REPORT716)
Frame: `p = a3, q = b3, r = c3 = 1, (a,b,c) = x4, (d,e,f) = x5`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.TailFacetTieCS

open Minimality Minimality.H21 Minimality.T24 Minimality.T24.Cell Minimality.T24.SAT Minimality.ResidueRT246 Minimality.ResidueRWindow
  Minimality.TailK2Close Minimality.Frame

section Pure

/-- **L716b**: `B' = f (p + q) - (d + e + f - 1) < 0`. -/
theorem Bp_neg {a3 b3 c3 a4 b4 c4 a5 b5 c5 s t o3 o4 o5 : ℝ}
    (h : ChamR a3 b3 c3 a4 b4 c4 a5 b5 c5 s t o3 o4 o5) (hr : c3 = 1) :
    c5 * (a3 + b3) - (a5 + b5 + c5 - 1) < 0 := by
  have h1 := h.l025_3
  have h2 := h.e5
  subst hr
  nlinarith [mul_pos h.pc5 (show 0 < 1 - (a3 + b3 - o5 * 1) by linarith)]

theorem X1_eq {a3 b3 c3 a4 b4 c4 a5 b5 c5 s t o3 o4 o5 : ℝ}
    (h : ChamR a3 b3 c3 a4 b4 c4 a5 b5 c5 s t o3 o4 o5) (hr : c3 = 1) :
    s * (c4 * (a3 + b3) - (a4 + b4 + c4 - 1)) = -t * (c5 * (a3 + b3) - (a5 + b5 + c5 - 1)) := by
  have qa := h.qa
  have qb := h.qb
  have qc := h.qc
  subst hr
  linear_combination (-(a3 + b3)) * qc + qa + qb + qc

/-- **L716c**: `X1 = c (p + q) - h0 > 0`. -/
theorem X1_pos {a3 b3 c3 a4 b4 c4 a5 b5 c5 s t o3 o4 o5 : ℝ}
    (h : ChamR a3 b3 c3 a4 b4 c4 a5 b5 c5 s t o3 o4 o5) (hr : c3 = 1) :
    0 < c4 * (a3 + b3) - (a4 + b4 + c4 - 1) := by
  have e := X1_eq h hr
  have hB := Bp_neg h hr
  have : 0 < s * (c4 * (a3 + b3) - (a4 + b4 + c4 - 1)) := by
    rw [e]; nlinarith [h.pt]
  exact pos_of_mul_pos_right this h.ps.le

/-- identity behind L716d (pure, after eliminating `c, d, e, f`). -/
theorem Zp_id {p a b c d e f o3 o4 s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (e4 : a + c - 1 = o4 * b) (qa : p - 1 = s * (a - 1) + t * (d - 1))
    (qb : o3 * p = s * b + t * e) (qc : 1 = s * c + t * f) :
    t * c * (a + b + c - 1) * (o4 * p * (1 + o3 * d - e - f) - (1 + o4) * (d - f * p)) =
      c * t * (o4 * (p + o3 * p - 1) - 1) * (a * (1 - e - f) + d * (b + c - 1)) +
      t * (a + b + c - 1) * (a * (o4 * (o3 * p) - 1 - o4 - p) + p * (1 + o4)) * f +
      (c * (p + o3 * p) - (a + b + c - 1)) *
        (a * (o4 * (o3 * p) - 1 - o4 - p) + p * (1 - c) * (1 + o4)) := by
  have hc : c = 1 + o4 * b - a := by linarith
  have hd : d = (t + p - 1 - s * (a - 1)) / t := by
    rw [eq_div_iff ht.ne']; linarith
  have he : e = (o3 * p - s * b) / t := by
    rw [eq_div_iff ht.ne']; linarith
  have hf : f = (1 - s * c) / t := by
    rw [eq_div_iff ht.ne']; linarith
  subst hf hd he
  subst hc
  field_simp
  ring

/-- **L716d**: `Z' = o4 p A - (1 + o4) φ5 > 0` on the tail with `c ≤ 1`, `h5 ≥ 0`. -/
theorem Zp_pos {a3 b3 c3 a4 b4 c4 a5 b5 c5 s t o3 o4 o5 : ℝ}
    (h : ChamR a3 b3 c3 a4 b4 c4 a5 b5 c5 s t o3 o4 o5) (hr : c3 = 1)
    (hGt : 0 < o4 * b3 - 1 - o4 - a3) (hc : c4 ≤ 1)
    (hh5 : 0 ≤ a4 * (1 - b5 - c5) + a5 * (b4 + c4 - 1)) :
    0 < o4 * a3 * (1 + o3 * a5 - b5 - c5) - (1 + o4) * (a5 - c5 * a3) := by
  have X1 := X1_pos h hr
  have e3 := h.e3
  have e4 := h.e4
  have qa := h.qa
  have qb := h.qb
  have qc := h.qc
  have hq : b3 = o3 * a3 := by subst hr; linarith
  have key := Zp_id (p := a3) (a := a4) (b := b4) (c := c4) (d := a5) (e := b5) (f := c5) (o3 := o3)
    (o4 := o4) (s := s) (t := t) h.ps h.pt (by linarith) (by linarith)
    (by rw [← hq]; linarith) (by subst hr; linarith)
  rw [← hq] at key
  have h0 : 0 < a4 + b4 + c4 - 1 := by nlinarith [h.pb4, mul_pos h.pb4 h.po4]
  have hDA : 0 < o4 * (a3 + b3 - 1) - 1 := by nlinarith [h.pa3, mul_pos h.pa3 h.po4]
  have hD4 : 0 < a4 * (o4 * b3 - 1 - o4 - a3) + a3 * (1 + o4) := by
    nlinarith [mul_pos h.pa4 hGt, mul_pos h.pa3 h.po4, h.pa3]
  have hK : 0 < a4 * (o4 * b3 - 1 - o4 - a3) + a3 * (1 - c4) * (1 + o4) := by
    nlinarith [mul_pos h.pa4 hGt, mul_nonneg h.pa3.le (mul_nonneg (sub_nonneg.2 hc) (show 0 ≤ 1 + o4 by linarith [h.po4]))]
  have pos : 0 < t * c4 * (a4 + b4 + c4 - 1) * (o4 * a3 * (1 + o3 * a5 - b5 - c5) - (1 + o4) * (a5 - c5 * a3)) := by
    rw [key]
    have t1 := mul_nonneg (mul_pos h.pc4 h.pt).le (mul_nonneg hDA.le hh5)
    have t2 := mul_pos (mul_pos (mul_pos h.pt h0) hD4) h.pc5
    have t3 := mul_pos X1 hK
    nlinarith
  have := pos_of_mul_pos_right pos (mul_pos (mul_pos h.pt h.pc4) h0).le
  exact this


/-- `φ5 A66 = h6 (φ5 - p A)` from the two evaluations of facet `235`. -/
theorem phi5_core {p q r d e f o3 h6 A60 A66 : ℝ}
    (E3 : h6 = p * A60 + q * h6 + r * A66) (E5 : h6 = d * A60 + e * h6 + f * A66)
    (hr : r = 1) (hq : q = o3 * p) :
    (d - f * p) * A66 = h6 * ((d - f * p) - p * (1 + o3 * d - e - f)) := by
  subst hr hq
  linear_combination (-d) * E3 + p * E5

/-- `φ5 S6 = h6 Sx`. -/
theorem f6num {p q r d e f h6 A60 A66 w0 w1 w2 S6 : ℝ}
    (hS6 : S6 = w0 * A60 + w1 * h6 + w2 * A66)
    (E3 : h6 = p * A60 + q * h6 + r * A66) (E5 : h6 = d * A60 + e * h6 + f * A66) (hr : r = 1) :
    (d - f * p) * S6 = h6 * (w0 * (1 - e - f + f * q) + (d - f * p) * w1 +
      w2 * ((d - f * p) * (1 - q) - p * (1 - e - f + f * q))) := by
  subst hr
  rw [hS6]
  linear_combination (w0 * f - w2 * d) * E3 + (-w0 + w2 * p) * E5

/-- (C'') identity. -/
theorem c2_id {p q a b c d e f o3 o4 w0 w1 w2 : ℝ} (e4 : a + c - 1 = o4 * b) (hq : q = o3 * p) :
    (a + b + c - 1) * (w0 * (1 - e - f + f * q) + (d - f * p) * w1 +
      w2 * ((d - f * p) * (1 - q) - p * (1 - e - f + f * q))) =
    b * p * (1 + o3 * d - e - f) * (-(w0 - o4 * w1 + w2)) +
    b * (o4 * p * (1 + o3 * d - e - f) - (1 + o4) * (d - f * p)) * (-(-o3 * w0 + w1 + w2)) +
    (1 + o3 * d - e - f) * b * (o4 * q - 1 - o4 - p) * (-w0) := by
  have hc : c = 1 + o4 * b - a := by linarith
  subst hq hc
  ring

/-- (B) identity, `e = 1 + o5 f - d`. -/
theorem b_id {p q d e f o3 o5 w0 w1 w2 : ℝ} (hq : q = o3 * p) (he : e = 1 + o5 * f - d) :
    f * (1 + o3) * (w0 * (1 - e - f + f * q) + (d - f * p) * w1 +
      w2 * ((d - f * p) * (1 - q) - p * (1 - e - f + f * q))) =
    f * (1 + o3 * d - e - f) * (w0 + w1 - o5 * w2) -
      f * (f * (p + q) - (d + e + f - 1)) * (-o3 * w0 + w1 + w2) -
      (1 + o3 * d - e - f) * (f * (p + q) - (d + e + f - 1)) * w2 := by
  subst hq he
  ring

end Pure

section Geo

variable {x : Fin 7 → ℝ³} {s t o3 o4 o5 : ℝ}

theorem Apos (h : YCham x s t o3 o4 o5) : 0 < 1 + o3 * Yf x 5 0 - Yf x 5 1 - Yf x 5 2 := by
  have := h.l236_5; linarith

/-- the two evaluations of facet `235` at `x3, x5` -/
theorem fac6_evals (F : S0xFac 9 s0x_S24 x) :
    -F.f 6 (x 1) = Yf x 3 0 * (F.f 6 (x 0) - F.f 6 (x 1)) + Yf x 3 1 * (-F.f 6 (x 1)) +
      Yf x 3 2 * (F.f 6 (x 6) - F.f 6 (x 1)) ∧
    -F.f 6 (x 1) = Yf x 5 0 * (F.f 6 (x 0) - F.f 6 (x 1)) + Yf x 5 1 * (-F.f 6 (x 1)) +
      Yf x 5 2 * (F.f 6 (x 6) - F.f 6 (x 1)) := by
  have e3 := TailR0Cells.fac_eval_Yf F 6 3
  have e5 := TailR0Cells.fac_eval_Yf F 6 5
  rw [F.zero 6 2 (by decide)] at e3 e5
  rw [F.zero 6 3 (by decide)] at e3
  rw [F.zero 6 5 (by decide)] at e5
  exact ⟨by linear_combination e3, by linear_combination e5⟩

/-- **L716a**: `φ5 = d - f p > 0`. -/
theorem phi5_pos (F : S0xFac 9 s0x_S24 x) (h : YCham x s t o3 o4 o5) (hr : Yf x 3 2 = 1) :
    0 < Yf x 5 0 - Yf x 5 2 * Yf x 3 0 := by
  obtain ⟨E3, E5⟩ := fac6_evals F
  have hq : Yf x 3 1 = o3 * Yf x 3 0 := by have := h.e3; rw [hr] at this; linarith
  have core := phi5_core E3 E5 hr hq
  have n1 := F.neg 6 1 (by decide)
  have n6 := F.neg 6 6 (by decide)
  have hA := Apos h
  have hp := h.pa3
  have key : (Yf x 5 0 - Yf x 5 2 * Yf x 3 0) * F.f 6 (x 6) = Yf x 3 0 * (1 + o3 * Yf x 5 0 - Yf x 5 1 - Yf x 5 2) * F.f 6 (x 1) := by
    linear_combination core
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hc n6.le, mul_pos (mul_pos hp hA) (neg_pos.2 n1)]

/-- `φ5 D² ⟪N6,b⟫ = h6 Sx`. -/
theorem s6_eq (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (hr : Yf x 3 2 = 1) :
    (Yf x 5 0 - Yf x 5 2 * Yf x 3 0) * (Dapex x ^ 2 * ⟪F.N 6, b⟫) =
      (-F.f 6 (x 1)) * (wv0 x b * (1 - Yf x 5 1 - Yf x 5 2 + Yf x 5 2 * Yf x 3 1) +
        (Yf x 5 0 - Yf x 5 2 * Yf x 3 0) * wv1 x b +
        wv2 x b * ((Yf x 5 0 - Yf x 5 2 * Yf x 3 0) * (1 - Yf x 3 1) -
          Yf x 3 0 * (1 - Yf x 5 1 - Yf x 5 2 + Yf x 5 2 * Yf x 3 1))) := by
  obtain ⟨E3, E5⟩ := fac6_evals F
  have k := frame_facing F b 6
  rw [F.zero 6 2 (by decide)] at k
  exact f6num (A60 := F.f 6 (x 0) - F.f 6 (x 1)) (A66 := F.f 6 (x 6) - F.f 6 (x 1))
    (by rw [k]; ring) E3 E5 hr

/-- **L716e** (C''): `h5 ≥ 0` side, `235` up. -/
theorem f235_up_of_h5 (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (h : YCham x s t o3 o4 o5)
    (hr : Yf x 3 2 = 1) (hphi : 0 < Yf x 5 0 - Yf x 5 2 * Yf x 3 0)
    (hZ : 0 < o4 * Yf x 3 0 * (1 + o3 * Yf x 5 0 - Yf x 5 1 - Yf x 5 2) -
      (1 + o4) * (Yf x 5 0 - Yf x 5 2 * Yf x 3 0))
    (hGt : 0 < o4 * Yf x 3 1 - 1 - o4 - Yf x 3 0) (hw0 : wv0 x b < 0)
    (hN4 : ⟪F.N 4, b⟫ ≤ 0) (hN7 : ⟪F.N 7, b⟫ ≤ 0) : 0 < ⟪F.N 6, b⟫ := by
  have hD2 := Dapex_sq_pos F
  have T4 := T_nonpos hD2.le hN4 (by linarith [F.neg 4 1 (by decide)]) (s4_eq F b h)
  have T7 := T_nonpos hD2.le hN7 (by linarith [F.neg 7 1 (by decide)]) (s7_eq F b h)
  have hq : Yf x 3 1 = o3 * Yf x 3 0 := by have := h.e3; rw [hr] at this; linarith
  have S := s6_eq F b hr
  have I := c2_id (p := Yf x 3 0) (q := Yf x 3 1) (a := Yf x 4 0) (b := Yf x 4 1) (c := Yf x 4 2)
    (d := Yf x 5 0) (e := Yf x 5 1) (f := Yf x 5 2) (o3 := o3) (o4 := o4)
    (w0 := wv0 x b) (w1 := wv1 x b) (w2 := wv2 x b) (by linarith [h.e4]) hq
  have hA := Apos h
  have hb := h.pb4
  have hp := h.pa3
  have h0 : 0 < Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1 := by nlinarith [mul_pos h.pb4 h.po4, h.e4]
  have h6 := F.neg 6 1 (by decide)
  have rhs : 0 < (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) * (wv0 x b * (1 - Yf x 5 1 - Yf x 5 2 + Yf x 5 2 * Yf x 3 1) +
        (Yf x 5 0 - Yf x 5 2 * Yf x 3 0) * wv1 x b +
        wv2 x b * ((Yf x 5 0 - Yf x 5 2 * Yf x 3 0) * (1 - Yf x 3 1) -
          Yf x 3 0 * (1 - Yf x 5 1 - Yf x 5 2 + Yf x 5 2 * Yf x 3 1))) := by
    rw [I]
    have a1 := mul_nonneg (mul_pos (mul_pos hb hp) hA).le (neg_nonneg.2 T4)
    have a2 := mul_nonneg (mul_pos hb hZ).le (neg_nonneg.2 T7)
    have a3 := mul_pos (mul_pos (mul_pos hA hb) hGt) (neg_pos.2 hw0)
    nlinarith
  have hSx : 0 < wv0 x b * (1 - Yf x 5 1 - Yf x 5 2 + Yf x 5 2 * Yf x 3 1) +
        (Yf x 5 0 - Yf x 5 2 * Yf x 3 0) * wv1 x b +
        wv2 x b * ((Yf x 5 0 - Yf x 5 2 * Yf x 3 0) * (1 - Yf x 3 1) -
          Yf x 3 0 * (1 - Yf x 5 1 - Yf x 5 2 + Yf x 5 2 * Yf x 3 1)) :=
    pos_of_mul_pos_right rhs h0.le
  have : 0 < (Yf x 5 0 - Yf x 5 2 * Yf x 3 0) * (Dapex x ^ 2 * ⟪F.N 6, b⟫) := by
    rw [S]; exact mul_pos (by linarith) hSx
  have := pos_of_mul_pos_right this hphi.le
  exact pos_of_mul_pos_right this hD2.le

/-- **(B)**, geometric: `f2 ≤ 0`, `f7 ≤ 0`, `w₂ < 0`, `φ5 > 0` give `235` down (no `e > 1` needed). -/
theorem f235_down_B (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (h : YCham x s t o3 o4 o5)
    (hr : Yf x 3 2 = 1) (hphi : 0 < Yf x 5 0 - Yf x 5 2 * Yf x 3 0) (hw2 : wv2 x b < 0)
    (hN2 : ⟪F.N 2, b⟫ ≤ 0) (hN7 : ⟪F.N 7, b⟫ ≤ 0) : ⟪F.N 6, b⟫ < 0 := by
  have hD2 := Dapex_sq_pos F
  have T2 := T_nonpos hD2.le hN2 (by linarith [F.neg 2 1 (by decide)]) (s2_eq F b h)
  have T7 := T_nonpos hD2.le hN7 (by linarith [F.neg 7 1 (by decide)]) (s7_eq F b h)
  have hq : Yf x 3 1 = o3 * Yf x 3 0 := by have := h.e3; rw [hr] at this; linarith
  have he : Yf x 5 1 = 1 + o5 * Yf x 5 2 - Yf x 5 0 := by have := h.e5; linarith
  have S := s6_eq F b hr
  have I := b_id (p := Yf x 3 0) (q := Yf x 3 1) (d := Yf x 5 0) (e := Yf x 5 1)
    (f := Yf x 5 2) (o3 := o3) (o5 := o5) (w0 := wv0 x b) (w1 := wv1 x b) (w2 := wv2 x b) hq he
  have Bn : Yf x 5 2 * (Yf x 3 0 + Yf x 3 1) - (Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1) < 0 := by
    have := Bp_neg h hr; exact this
  have hA := Apos h
  have hf := h.pc5
  have h6 := F.neg 6 1 (by decide)
  set Sx := wv0 x b * (1 - Yf x 5 1 - Yf x 5 2 + Yf x 5 2 * Yf x 3 1) +
        (Yf x 5 0 - Yf x 5 2 * Yf x 3 0) * wv1 x b +
        wv2 x b * ((Yf x 5 0 - Yf x 5 2 * Yf x 3 0) * (1 - Yf x 3 1) -
          Yf x 3 0 * (1 - Yf x 5 1 - Yf x 5 2 + Yf x 5 2 * Yf x 3 1)) with hSx
  have key : Yf x 5 2 * (1 + o3) * Sx < 0 := by
    rw [I]
    have a1 := mul_nonpos_of_nonneg_of_nonpos (mul_pos hf (Apos h)).le T2
    have a2 := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hf.le Bn.le) T7
    have a3 := mul_pos (mul_pos (Apos h) (neg_pos.2 Bn)) (neg_pos.2 hw2)
    nlinarith
  have hSn : Sx < 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (mul_pos hf (by linarith [h.po3] : (0:ℝ) < 1 + o3)).le hc]
  have : (Yf x 5 0 - Yf x 5 2 * Yf x 3 0) * (Dapex x ^ 2 * ⟪F.N 6, b⟫) < 0 := by
    rw [S]; exact mul_neg_of_pos_of_neg (by linarith) hSn
  have h2 : Dapex x ^ 2 * ⟪F.N 6, b⟫ < 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hphi.le hc]
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hD2.le hc]

/-! ## L716f: the T246 cell `S` -/

open Minimality.TriView246 Minimality.T24.SAT in
/-- heights over plane 246 for every frame point. -/
theorem height_i (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (hb4 : ⟪x 4 - x 2, b⟫ = 0)
    (hb6 : ⟪x 6 - x 2, b⟫ = 0) (i : Fin 7) :
    Yf x 4 0 * ⟪x i - x 2, b⟫ = (Yf x i 0 * (Yf x 4 1 + Yf x 4 2 - 1) +
      Yf x 4 0 * (1 - Yf x i 1 - Yf x i 2)) * ⟪x 1 - x 2, b⟫ := by
  have yi := inner_frame1 F b i
  have y4 := inner_frame1 F b 4
  simp only [inner_sub_left] at yi y4 hb4 hb6 ⊢
  linear_combination Yf x 4 0 * yi - Yf x i 0 * y4 + (Yf x i 0) * hb4 + (Yf x 4 0 * Yf x i 2 - Yf x i 0 * Yf x 4 2) * hb6

open Minimality.TriView246 Minimality.T24.ViewGen Minimality.T24.ViewCell Minimality.TailSplit
  Minimality.T24.ResidueRows Minimality.TailK2Wire Minimality.RimCell Minimality.MidAssembly

def etaS5 : Fin 7 → Bool := ![true, true, false, false, false, true, false]

theorem t246_core (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (hb4 : ⟪x 4 - x 2, b⟫ = 0)
    (hb6 : ⟪x 6 - x 2, b⟫ = 0) (η : Fin 7 → Bool)
    (hη : ∀ v ∈ offs, SgnRel (sg246 (η v)) ⟪x v - x 2, b⟫)
    (f0 : 0 < ⟪F.N 0, b⟫) (f1 : 0 < ⟪F.N 1, b⟫) (f5 : 0 < ⟪F.N 5, b⟫) (f7 : ⟪F.N 7, b⟫ < 0)
    (f8 : ⟪F.N 8, b⟫ < 0) (g2 : ⟪F.N 2, b⟫ ≠ 0) (g3 : ⟪F.N 3, b⟫ ≠ 0) (g4 : ⟪F.N 4, b⟫ ≠ 0)
    (g6 : ⟪F.N 6, b⟫ ≠ 0)
    (hfail : ∀ s2 s3 s4 s6 : Bool, t246OK η (sigOf s2 s3 s4 s6) = false →
      SgnRel (sg246 s2) ⟪F.N 2, b⟫ → SgnRel (sg246 s3) ⟪F.N 3, b⟫ → SgnRel (sg246 s4) ⟪F.N 4, b⟫ →
      SgnRel (sg246 s6) ⟪F.N 6, b⟫ → False) : Gen.LexAny F := by
  obtain ⟨s2, f2⟩ := sgn246_of_ne g2
  obtain ⟨s3, f3⟩ := sgn246_of_ne g3
  obtain ⟨s4, f4⟩ := sgn246_of_ne g4
  obtain ⟨s6, f6⟩ := sgn246_of_ne g6
  by_cases hk : t246OK η (sigOf s2 s3 s4 s6) = true
  · exact lexAny_of_t246 F b hb4 hb6 η hη (sigOf s2 s3 s4 s6)
      (by intro t; fin_cases t <;> assumption) hk
  · exact (hfail s2 s3 s4 s6 (by simpa using hk) f2 f3 f4 f6).elim

/-- the `h5 < 0` half of `S`: `x5` below plane 246. -/
theorem t246_S_neg (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (hb4 : ⟪x 4 - x 2, b⟫ = 0)
    (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h0 : 0 < ⟪x 0 - x 2, b⟫) (h1 : 0 < ⟪x 1 - x 2, b⟫)
    (h3 : ⟪x 3 - x 2, b⟫ < 0) (h5 : ⟪x 5 - x 2, b⟫ < 0)
    (f0 : 0 < ⟪F.N 0, b⟫) (f1 : 0 < ⟪F.N 1, b⟫) (f5 : 0 < ⟪F.N 5, b⟫) (f7 : ⟪F.N 7, b⟫ < 0)
    (f8 : ⟪F.N 8, b⟫ < 0) (g2 : ⟪F.N 2, b⟫ ≠ 0) (g3 : ⟪F.N 3, b⟫ ≠ 0) (g4 : ⟪F.N 4, b⟫ ≠ 0)
    (g6 : ⟪F.N 6, b⟫ ≠ 0)
    (hU : ⟪F.N 2, b⟫ ≤ 0 → 0 < ⟪F.N 4, b⟫ ∧ ⟪F.N 6, b⟫ < 0) : Gen.LexAny F := by
  have hη : ∀ v ∈ offs, SgnRel (sg246 (etaR0 v)) ⟪x v - x 2, b⟫ := by
    intro v hv
    simp only [offs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [h0, h1, h3, h5]
  refine t246_core F b hb4 hb6 etaR0 hη f0 f1 f5 f7 f8 g2 g3 g4 g6 ?_
  intro s2 s3 s4 s6 hbad f2 f3 f4 f6
  cases s2 <;> cases s3 <;> cases s4 <;> cases s6 <;>
    first
    | exact absurd hbad (by decide)
    | (simp only [sg246, SgnRel, Bool.false_eq_true, ↓reduceIte] at f2 f3 f4 f6
       obtain ⟨u4, d6⟩ := hU f2.le
       linarith)

/-- the `h5 > 0` half of `S`. -/
theorem t246_S_pos (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (hb4 : ⟪x 4 - x 2, b⟫ = 0)
    (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h0 : 0 < ⟪x 0 - x 2, b⟫) (h1 : 0 < ⟪x 1 - x 2, b⟫)
    (h3 : ⟪x 3 - x 2, b⟫ < 0) (h5 : 0 < ⟪x 5 - x 2, b⟫)
    (f0 : 0 < ⟪F.N 0, b⟫) (f1 : 0 < ⟪F.N 1, b⟫) (f5 : 0 < ⟪F.N 5, b⟫) (f7 : ⟪F.N 7, b⟫ < 0)
    (f8 : ⟪F.N 8, b⟫ < 0) (g2 : ⟪F.N 2, b⟫ ≠ 0) (g3 : ⟪F.N 3, b⟫ ≠ 0) (g4 : ⟪F.N 4, b⟫ ≠ 0)
    (g6 : ⟪F.N 6, b⟫ ≠ 0)
    (hB : ⟪F.N 2, b⟫ ≤ 0 → ⟪F.N 6, b⟫ < 0) (hC : ⟪F.N 4, b⟫ ≤ 0 → 0 < ⟪F.N 6, b⟫) :
    Gen.LexAny F := by
  have hη : ∀ v ∈ offs, SgnRel (sg246 (etaS5 v)) ⟪x v - x 2, b⟫ := by
    intro v hv
    simp only [offs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [h0, h1, h3, h5]
  refine t246_core F b hb4 hb6 etaS5 hη f0 f1 f5 f7 f8 g2 g3 g4 g6 ?_
  intro s2 s3 s4 s6 hbad f2 f3 f4 f6
  cases s2 <;> cases s3 <;> cases s4 <;> cases s6 <;>
    first
    | exact absurd hbad (by decide)
    | (simp only [sg246, SgnRel, Bool.false_eq_true, ↓reduceIte] at f2 f3 f4 f6
       first
       | linarith [hC f4.le]
       | linarith [hB f2.le])

/-- **L716f** (`t246_S`): the `c ≤ 1` stratum with `r = 1`, a T246 view `b` with `0 < ⟪N5,b⟫`,
`⟪N7,b⟫ < 0`, `⟪N8,b⟫ < 0`, `025, 0345, 046, 235` not edge-on and `x5` off the plane 246 gives `LexAny`. -/
theorem t246_S {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hdom : T24.Corner.CoreRestDomain x F s t)
    (hT : Tail x) (hr : Yf x 3 2 = 1) (hc : Yf x 4 2 ≤ 1)
    (b : ℝ³) (hb4 : ⟪x 4 - x 2, b⟫ = 0) (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h1 : 0 < ⟪x 1 - x 2, b⟫)
    (f5 : 0 < ⟪F.N 5, b⟫) (f7 : ⟪F.N 7, b⟫ < 0) (f8 : ⟪F.N 8, b⟫ < 0)
    (g2 : ⟪F.N 2, b⟫ ≠ 0) (g3 : ⟪F.N 3, b⟫ ≠ 0) (g4 : ⟪F.N 4, b⟫ ≠ 0) (g6 : ⟪F.N 6, b⟫ ≠ 0)
    (hh : Yf x 4 0 * (1 - Yf x 5 1 - Yf x 5 2) + Yf x 5 0 * (Yf x 4 1 + Yf x 4 2 - 1) ≠ 0) :
    Gen.LexAny F := by
  have hO := hdom.1
  have C24 := T24.chamber24_of_hole hdom
  have h : YCham x s t (omega3 x) (omega4 x) (omega5 x) := C24.cham
  obtain ⟨-, hH, -, -, hs, ht, hx3, -⟩ := hdom
  have H : Facts (Yf x) s t := facts_of_fac F hs ht hx3
  have B : Basis x := ⟨H.hY0, H.hY1, H.hY2, H.hY6⟩
  obtain ⟨w0n, w1n, w2n⟩ := apex_w_neg F hO hb6 h1 f5
  obtain ⟨f0, f1⟩ := ApexBlock.e1_facings F hO hb6 h1 f5.le
  have phi := phi5_pos F h hr
  have hq : Yf x 3 1 = omega3 x * Yf x 3 0 := by have := h.e3; rw [hr] at this; linarith
  have hGt : 0 < omega4 x * Yf x 3 1 - 1 - omega4 x - Yf x 3 0 := by
    have g := gdet_unfold B
    have gT : gdet x < 0 := hT
    have e4 := h.e4
    rw [hr] at g
    have hb := h.pb4
    have id : Yf x 4 1 * (omega4 x * Yf x 3 1 - 1 - omega4 x - Yf x 3 0) = -gdet x := by
      linear_combination (-(Yf x 3 1 - 1)) * e4 + g
    have : 0 < Yf x 4 1 * (omega4 x * Yf x 3 1 - 1 - omega4 x - Yf x 3 0) := by
      rw [id]; linarith
    exact pos_of_mul_pos_right this hb.le
  -- heights
  have ha := h.pa4
  have hβ := h1
  have v0 : 0 < ⟪x 0 - x 2, b⟫ := by
    have k := height_i F b hb4 hb6 0
    rw [B.h0] at k
    simp at k
    have : 0 < Yf x 4 0 * ⟪x 0 - x 2, b⟫ := by
      rw [k]; exact mul_pos (by nlinarith [h.pb4, h.e4, mul_pos h.pb4 h.po4]) hβ
    exact (mul_pos_iff_of_pos_left ha).1 this
  have v3 : ⟪x 3 - x 2, b⟫ < 0 := by
    have k := height_i F b hb4 hb6 3
    have : Yf x 4 0 * ⟪x 3 - x 2, b⟫ < 0 := by
      rw [k]
      refine mul_neg_of_neg_of_pos ?_ hβ
      have := h.l236_4
      rw [hr, hq]
      nlinarith [mul_pos h.pa3 (sub_pos.2 this)]
    by_contra hc'
    push Not at hc'
    nlinarith [mul_nonneg ha.le hc']
  have k5 := height_i F b hb4 hb6 5
  rcases lt_or_gt_of_ne hh with hneg | hpos
  · have v5 : ⟪x 5 - x 2, b⟫ < 0 := by
      have : Yf x 4 0 * ⟪x 5 - x 2, b⟫ < 0 := by
        rw [k5]; exact mul_neg_of_neg_of_pos (by linarith) hβ
      by_contra hc'
      push Not at hc'
      nlinarith [mul_nonneg ha.le hc']
    refine t246_S_neg F b hb4 hb6 v0 h1 v3 v5 f0 f1 f5 f7 f8 g2 g3 g4 g6 ?_
    intro n2
    exact ⟨f046_up F b h w0n.le w1n.le w2n.le n2 f7,
      f235_down_B F b h hr phi w2n n2 f7.le⟩
  · have v5 : 0 < ⟪x 5 - x 2, b⟫ := by
      have : 0 < Yf x 4 0 * ⟪x 5 - x 2, b⟫ := by
        rw [k5]; exact mul_pos (by linarith) hβ
      exact (mul_pos_iff_of_pos_left ha).1 this
    have hZ := Zp_pos h hr hGt hc hpos.le
    refine t246_S_pos F b hb4 hb6 v0 h1 v3 v5 f0 f1 f5 f7 f8 g2 g3 g4 g6
      (fun n2 => f235_down_B F b h hr phi w2n n2 f7.le) (fun n4 => ?_)
    exact f235_up_of_h5 F b h hr phi hZ hGt w0n n4 f7.le

end Geo

end Minimality.TailFacetTieCS
