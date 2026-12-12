module

public import Minimality.OffBandT2C1
public import Minimality.OffBandT2Wire
public import Minimality.Q45

@[expose] public section

/-!
# OffBandT2Signs (s631): identities I1-I7, J1-J4 of w626 / w629 and the sign lemmas built on them (T2, off band)
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandT2Signs

open Minimality Minimality.OffBandT2Cert Minimality.OffBandT2C1 Minimality.T24.ResidueRows
  Minimality.OffBandT2Rows Minimality.OffBandT2Assemble Minimality.OffBandT2G0

/-! ## (1) Pure real identities.  Frame `x4 = (a,b,c)`, `x5 = (d,e,f)`,
`x3 = (p,q,r) = (1 + s(a-1) + t(d-1), s b + t e, s c + t f)`. -/

def p3 (a d s t : ℝ) : ℝ := 1 + s * (a - 1) + t * (d - 1)
def q3 (b e s t : ℝ) : ℝ := s * b + t * e
def r3 (c f s t : ℝ) : ℝ := s * c + t * f

/-- `X = (e-1)(a+c-1) - b(d+f)`. -/
def Xf (a b c d e f : ℝ) : ℝ := (e - 1) * (a + c - 1) - b * (d + f)
/-- `P = (1-c)(d+e-1) + f(a+b)`. -/
def Pf (a b c d e f : ℝ) : ℝ := (1 - c) * (d + e - 1) + f * (a + b)
def Echf (d e f : ℝ) : ℝ := d + e + f - 1
def abc1f (a b c : ℝ) : ℝ := a + b + c - 1
def a2f (a b c d e f : ℝ) : ℝ := c * (d + e - 1) - f * (a + b - 1)
def a6f (a b c d e f : ℝ) : ℝ := e * (a + c - 1) - b * (d + f - 1)
/-- tie `= sigB = (s-1) X - t P`. -/
def tieF (a b c d e f s t : ℝ) : ℝ := (s - 1) * Xf a b c d e f - t * Pf a b c d e f
/-- `tauB = s X - (t-1) P`. -/
def tauF (a b c d e f s t : ℝ) : ℝ := s * Xf a b c d e f - (t - 1) * Pf a b c d e f
/-- `gdet = det(x4-x0, x6-x0, x3-x2)` in terms of `x3 = (p,q,r)`. -/
def gdetG (a b c p q r : ℝ) : ℝ := -(a - 1) * (q - 1) + b * (r + p) - c * (q - 1)
def hd5F (a b c d e f s t : ℝ) : ℝ :=
  d * (q3 b e s t + r3 c f s t - 1) - p3 a d s t * (e + f - 1)
def B4F (a b c d e f s t : ℝ) : ℝ :=
  a * (q3 b e s t + r3 c f s t - 1) - p3 a d s t * (b + c - 1)
def hgNf (a b c d e f s t : ℝ) : ℝ := t * Echf d e f - s * Xf a b c d e f
/-- `kJY = d(b+c-1) - a(e+f-1)`. -/
def kJYf (a b c d e f : ℝ) : ℝ := d * (b + c - 1) - a * (e + f - 1)
/-- `bep` (`bepG`), `f1`, `Y`, `gam`, `lsel5`, in coordinates. -/
def bepF (e f q r : ℝ) : ℝ := r * (e - 1) - f * (q - 1)
def gamF (a b c d e f p q r : ℝ) : ℝ :=
  b * (d * r - f * p) + (a + c - 1) * (r * (1 - e) - f * (1 - q))
def Yv (d e f p q r : ℝ) : ℝ := (q - 1) * (d + f) - (e - 1) * (p + r)
def F1f (b c e f : ℝ) : ℝ := c * (e - 1) - b * f
def NN (a b c d e f : ℝ) : ℝ := d * a6f a b c d e f - a * a2f a b c d e f

theorem I1 (a b c d e f s t : ℝ) :
    gamF a b c d e f (p3 a d s t) (q3 b e s t) (r3 c f s t) -
      c * Yv d e f (p3 a d s t) (q3 b e s t) (r3 c f s t) = (1 - t) * a2f a b c d e f := by
  simp only [gamF, Yv, p3, q3, r3, a2f]; ring

theorem I2 (a b c d e f s t : ℝ) :
    gamF a b c d e f (p3 a d s t) (q3 b e s t) (r3 c f s t) =
      -(1 - t) * f * abc1f a b c - c * s * Xf a b c d e f := by
  simp only [gamF, p3, q3, r3, abc1f, Xf]; ring

theorem I3 (a b c d e f s t : ℝ) :
    F1f b c e f * gamF a b c d e f (p3 a d s t) (q3 b e s t) (r3 c f s t) +
      c * bepF e f (q3 b e s t) (r3 c f s t) * Xf a b c d e f = b * f * (t - 1) * a2f a b c d e f := by
  simp only [gamF, F1f, bepF, p3, q3, r3, Xf, a2f]; ring

theorem I4 (a b c d e f s t : ℝ) :
    t * Xf a b c d e f = (1 - t) * abc1f a b c -
      gdetG a b c (p3 a d s t) (q3 b e s t) (r3 c f s t) := by
  simp only [gdetG, p3, q3, r3, abc1f, Xf]; ring

theorem I5 (a b c d e f : ℝ) : a6f a b c d e f = Xf a b c d e f + abc1f a b c := by
  simp only [a6f, Xf, abc1f]; ring

theorem I6 (a b c d e f s t : ℝ) :
    B4F a b c d e f s t * hgNf a b c d e f s t =
      t * a6f a b c d e f * hd5F a b c d e f s t -
        (s * abc1f a b c + t * Echf d e f) * tieF a b c d e f s t := by
  simp only [B4F, hgNf, hd5F, a6f, abc1f, Echf, tieF, Xf, Pf, p3, q3, r3]; ring

theorem I7 (a b c d e f s t : ℝ) :
    hgNf a b c d e f s t = t * a2f a b c d e f - Xf a b c d e f - tieF a b c d e f s t := by
  simp only [hgNf, Echf, a2f, tieF, Xf, Pf]; ring

theorem J1 (a b c d e f s t : ℝ) :
    Xf a b c d e f * (p3 a d s t - a) =
      t * NN a b c d e f + (a - 1) * tieF a b c d e f s t := by
  simp only [NN, a6f, a2f, tieF, Xf, Pf, p3]; ring

theorem J2 (a b c d e f s t : ℝ) :
    t * tauF a b c d e f s t =
      (s + t - 1) * Xf a b c d e f + (t - 1) * tieF a b c d e f s t := by
  simp only [tauF, tieF]; ring

theorem J4 (a b c d e f s t : ℝ) :
    Xf a b c d e f * hd5F a b c d e f s t + kJYf a b c d e f * hgNf a b c d e f s t =
      Echf d e f * tieF a b c d e f s t := by
  simp only [kJYf, hgNf, hd5F, Echf, tieF, Xf, Pf, p3, q3, r3]; ring

/-- `(p - a) = ...` relation `N = (a-1)P + (d-1)X` (the `Z0` form). -/
theorem NN_eq (a b c d e f : ℝ) :
    NN a b c d e f = (a - 1) * Pf a b c d e f + (d - 1) * Xf a b c d e f := by
  simp only [NN, a6f, a2f, Pf, Xf]; ring

/-! ## (2) Sign lemmas (pure) -/

theorem x_pos_of_tau {a b c d e f s t : ℝ} (ht : 0 < t) (hst : 0 < s + t - 1)
    (hσ : tieF a b c d e f s t = 0) (hτ : 0 < tauF a b c d e f s t) :
    0 < Xf a b c d e f := by
  have h := J2 a b c d e f s t
  rw [hσ, mul_zero, add_zero] at h
  have : 0 < (s + t - 1) * Xf a b c d e f := by rw [← h]; exact mul_pos ht hτ
  exact (pos_iff_pos_of_mul_pos this).1 hst

theorem P_pos_of_tie {a b c d e f s t : ℝ} (hs1 : 1 < s) (ht : 0 < t)
    (hσ : tieF a b c d e f s t = 0) (hX : 0 < Xf a b c d e f) : 0 < Pf a b c d e f := by
  unfold tieF at hσ
  have : 0 < t * Pf a b c d e f := by nlinarith [mul_pos (sub_pos.2 hs1) hX]
  exact (pos_iff_pos_of_mul_pos this).1 ht

theorem hgN_pos {a b c d e f s t : ℝ} (ht : 0 < t) (hB4 : 0 < B4F a b c d e f s t)
    (hhd5 : 0 < hd5F a b c d e f s t) (ha6 : 0 < a6f a b c d e f)
    (hσ : tieF a b c d e f s t = 0) : 0 < hgNf a b c d e f s t := by
  have h := I6 a b c d e f s t
  rw [hσ, mul_zero, sub_zero] at h
  have : 0 < B4F a b c d e f s t * hgNf a b c d e f s t := by
    rw [h]; exact mul_pos (mul_pos ht ha6) hhd5
  by_contra hc; push Not at hc; nlinarith [mul_nonneg hB4.le (neg_nonneg.2 hc)]

theorem kJY_neg_of {a b c d e f s t : ℝ} (hX : 0 < Xf a b c d e f)
    (hhd5 : 0 < hd5F a b c d e f s t) (hg : 0 < hgNf a b c d e f s t)
    (hσ : tieF a b c d e f s t = 0) : kJYf a b c d e f < 0 := by
  have h := J4 a b c d e f s t
  rw [hσ, mul_zero] at h
  by_contra hc; push Not at hc
  nlinarith [mul_pos hX hhd5, mul_nonneg hc hg.le]

theorem x_pos_of_t_le_one {a b c d e f s t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hg : gdetG a b c (p3 a d s t) (q3 b e s t) (r3 c f s t) < 0) (habc : 0 < abc1f a b c) :
    0 < Xf a b c d e f := by
  have h := I4 a b c d e f s t
  have : 0 < t * Xf a b c d e f := by
    rw [h]; nlinarith [mul_nonneg (sub_nonneg.2 ht1) habc.le]
  exact (pos_iff_pos_of_mul_pos this).1 ht

theorem t_le_one_iff_lsel5 {a b c d e f s t : ℝ} (hb : 0 < b) (hf : 0 < f)
    (ha2 : 0 < a2f a b c d e f) :
    t ≤ 1 ↔ F1f b c e f * gamF a b c d e f (p3 a d s t) (q3 b e s t) (r3 c f s t) +
      c * bepF e f (q3 b e s t) (r3 c f s t) * Xf a b c d e f ≤ 0 := by
  rw [I3]
  have : 0 < b * f * a2f a b c d e f := mul_pos (mul_pos hb hf) ha2
  constructor
  · intro h; nlinarith
  · intro h; by_contra hc; push Not at hc; nlinarith

theorem t_lt_one_iff_lsel5 {a b c d e f s t : ℝ} (hb : 0 < b) (hf : 0 < f)
    (ha2 : 0 < a2f a b c d e f) :
    t < 1 ↔ F1f b c e f * gamF a b c d e f (p3 a d s t) (q3 b e s t) (r3 c f s t) +
      c * bepF e f (q3 b e s t) (r3 c f s t) * Xf a b c d e f < 0 := by
  rw [I3]
  have : 0 < b * f * a2f a b c d e f := mul_pos (mul_pos hb hf) ha2
  constructor
  · intro h; nlinarith
  · intro h; by_contra hc; push Not at hc; nlinarith

/-- gam - cY = (1-t) a2: so `t ≤ 1` and `Y ≤ 0` give `gam ≥ 0`-side comparison etc. -/
theorem gam_le_of_t {a b c d e f s t : ℝ} (ha2 : 0 < a2f a b c d e f)
    (ht1 : t ≤ 1) :
    c * Yv d e f (p3 a d s t) (q3 b e s t) (r3 c f s t) ≤
      gamF a b c d e f (p3 a d s t) (q3 b e s t) (r3 c f s t) := by
  have := I1 a b c d e f s t
  nlinarith [mul_nonneg (sub_nonneg.2 ht1) ha2.le]

/-! ## Non-vacuity: a point with `tie = 0`, `tau > 0`, `s > 1` (exact, not a full hole point) -/
example : tieF 1 1 1 1 5 1 2 1 = 0 ∧ 0 < tauF 1 1 1 1 5 1 2 1 ∧ 0 < Xf 1 1 1 1 5 1 ∧
    0 < Pf 1 1 1 1 5 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [tieF, tauF, Xf, Pf] <;> norm_num


/-! ## (2b) Facts-level versions -/

section Y

variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

theorem a2_coord (H : Facts Y s t) :
    0 < a2f (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) := by
  have h := H.a2
  have ea2 : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det =
      a2f (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, a2f]
    simp; ring
  rwa [ea2] at h

theorem a6_coord (H : Facts Y s t) :
    0 < a6f (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) := by
  have h := H.a6
  have ea6 : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det =
      a6f (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6, a6f]
    simp; ring
  rwa [ea6] at h

theorem gdet_coord (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det =
      gdetG (Y 4 0) (Y 4 1) (Y 4 2) (Y 3 0) (Y 3 1) (Y 3 2) := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6, gdetG]
  simp; ring

theorem kJY_coord (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 6, Y 2 - Y 6, Y 4 - Y 6]).det =
      kJYf (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6, kJYf]
  simp; ring

theorem sig_coord (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ) :
    OffBandT2Wire.sigB Y s t = tieF (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) s t := by
  simp only [OffBandT2Wire.sigB, tieF, Xf, Pf]; ring

theorem tau_coord (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ) :
    OffBandT2Wire.tauB Y s t = tauF (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) s t := by
  simp only [OffBandT2Wire.tauB, tauF, Xf, Pf]; ring

theorem hd5_B4_coord (H : Facts Y s t) :
    0 < hd5F (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) s t ∧
    0 < B4F (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) s t := by
  obtain ⟨h5, h4, -, -⟩ := c1_facts H
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  simp only [hd5, B4, shY] at h5 h4
  rw [e30, e31, e32] at h5 h4
  exact ⟨by simpa only [hd5F, p3, q3, r3] using h5, by simpa only [B4F, p3, q3, r3] using h4⟩

/-- `X > 0` on T2 with `tau > 0` (J2). -/
theorem x_pos_of_tau_Y (H : Facts Y s t) (hσ : OffBandT2Wire.sigB Y s t = 0)
    (hτ : 0 < OffBandT2Wire.tauB Y s t) :
    0 < Xf (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) := by
  rw [sig_coord Y s t] at hσ; rw [tau_coord Y s t] at hτ
  exact x_pos_of_tau H.ht H.hst hσ hτ

/-- `hgN > 0` on T2 (J3 = I6; needs only `Facts` and `sigma = 0`). -/
theorem hgN_pos_Y (H : Facts Y s t) (hσ : OffBandT2Wire.sigB Y s t = 0) :
    0 < hgNf (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) s t := by
  rw [sig_coord Y s t] at hσ
  obtain ⟨h5, h4⟩ := hd5_B4_coord H
  exact hgN_pos H.ht h4 h5 (a6_coord H) hσ

/-- **kJY < 0** (J4): `Facts`, `sigma = 0`, `tau > 0`; also exports `X > 0`, `hgN > 0`. -/
theorem kJY_neg (H : Facts Y s t) (hσ : OffBandT2Wire.sigB Y s t = 0)
    (hτ : 0 < OffBandT2Wire.tauB Y s t) :
    0 < Xf (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) ∧
    0 < hgNf (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) s t ∧
    (Matrix.of ![Y 5 - Y 6, Y 2 - Y 6, Y 4 - Y 6]).det < 0 := by
  have hX := x_pos_of_tau_Y H hσ hτ
  have hg := hgN_pos_Y H hσ
  rw [sig_coord Y s t] at hσ
  refine ⟨hX, hg, ?_⟩
  rw [kJY_coord H]
  exact kJY_neg_of hX (hd5_B4_coord H).1 hg hσ

/-- `X > 0` on `t <= 1` (I4), in frame coordinates. -/
theorem x_pos_of_t_le_one_Y (H : Facts Y s t) (ht1 : t ≤ 1)
    (hA4 : 1 < Y 4 0 + Y 4 2)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0) :
    0 < Xf (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  rw [gdet_coord H, e30, e31, e32] at hg
  refine x_pos_of_t_le_one (s := s) H.ht ht1 ?_ ?_
  · simpa only [p3, q3, r3] using hg
  · have := H.p41; simp only [abc1f]; linarith

/-- `t <= 1 <-> lsel5 <= 0` on T2 frame coordinates (I3). -/
theorem t_le_one_iff_lsel5_Y (H : Facts Y s t) :
    t ≤ 1 ↔ lsel5 (shY Y) ≤ 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  have h := t_le_one_iff_lsel5 (a := Y 4 0) (b := Y 4 1) (c := Y 4 2) (d := Y 5 0) (e := Y 5 1)
    (f := Y 5 2) (s := s) (t := t) H.p41 H.p52 (a2_coord H)
  rw [h]
  simp only [lsel5, shY, F1c, Xs, gam, bepG, gamF, F1f, bepF, Xf, p3, q3, r3, e30, e31, e32]

end Y

/-! ## (3) Transfer to `x` and `p <= a` -/

section X

open scoped RealInnerProductSpace
open Minimality.T24.CollarA2S Minimality.T24 Minimality.Frame Minimality.RimCell Minimality.T24.SAT Minimality.H24.SAT Minimality.H21 Minimality.T24.Q45

variable {x : Fin 7 → ℝ³}

/-- Transfer: `kJ * Omega < 0`, `kJ = det3 (x5-x6) (x2-x6) (x4-x6)`, `Omega = det3 (x0-x1) (x2-x1) (x6-x1)`;
product `= Omega^2 * kJY`. -/
theorem kJ_Omega_neg {s t : ℝ} (hE : (frameE x 1 0 2 6).det ≠ 0)
    (H : Facts (frameY x 1 0 2 6) s t)
    (hk : (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 6, frameY x 1 0 2 6 2 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6]).det < 0) :
    det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) < 0 := by
  rw [det3_g x 1 0 2 6 hE, det3_g x 1 0 2 6 hE]
  have h1 : (Matrix.of ![frameY x 1 0 2 6 0 - frameY x 1 0 2 6 1, frameY x 1 0 2 6 2 - frameY x 1 0 2 6 1,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 1]).det = 1 := by
    rw [H.hY0, H.hY1, H.hY2, H.hY6]
    simp [Matrix.det_fin_three]
  rw [h1]
  have : 0 < (frameE x 1 0 2 6).det ^ 2 := by positivity
  nlinarith [mul_neg_of_pos_of_neg this hk]

theorem det3_kJ_ne (hE : (frameE x 1 0 2 6).det ≠ 0)
    (hk : (Matrix.of ![frameY x 1 0 2 6 5 - frameY x 1 0 2 6 6, frameY x 1 0 2 6 2 - frameY x 1 0 2 6 6,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 6]).det < 0) :
    det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) ≠ 0 := by
  rw [det3_g x 1 0 2 6 hE]
  exact mul_ne_zero hE hk.ne

/-- facet-5 function in the frame: `f5 (x i) = Y_i0 * f5 (x 0)` -/
theorem f5_frame (F : S0xFac 9 s0x_S24 x) (hE : (frameE x 1 0 2 6).det ≠ 0) (i : Fin 7) :
    F.f 5 (x i) = frameY x 1 0 2 6 i 0 * F.f 5 (x 0) := by
  have e1 : x i - x 1 = (frameY x 1 0 2 6 i 0) • (x 0 - x 1) + (frameY x 1 0 2 6 i 1) • (x 2 - x 1) +
      (frameY x 1 0 2 6 i 2) • (x 6 - x 1) := by
    rw [sub_emb_g x 1 0 2 6 hE i 1, frameY_v]
    ext c
    simp [emb, Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE]
    ring
  have ev := congrArg (fun v => ⟪F.N 5, v⟫) e1
  simp only [inner_add_right, real_inner_smul_right] at ev
  rw [← F.hN 5 (x i) (x 1), ← F.hN 5 (x 0) (x 1), ← F.hN 5 (x 2) (x 1), ← F.hN 5 (x 6) (x 1)] at ev
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at ev
  linarith

/-- On T2 (`Facts`, `s > 1`, `sigma = 0`, `tau > 0`), failure of `Q45HalfHyp` forces `p <= a`. -/
theorem pa_le_of_notQ45hyp {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hE : (frameE x 1 0 2 6).det ≠ 0)
    (H : Facts (frameY x 1 0 2 6) s t) (hs1 : 1 < s)
    (hσ : OffBandT2Wire.sigB (frameY x 1 0 2 6) s t = 0)
    (hτ : 0 < OffBandT2Wire.tauB (frameY x 1 0 2 6) s t)
    (hn : ¬ Q45HalfHyp F s t) :
    frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨-, -, hk⟩ := kJY_neg H hσ hτ
  have hkk := kJ_Omega_neg hE H hk
  have hk0 := det3_kJ_ne hE hk
  apply hn
  have h0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  refine ⟨fun _ => ⟨fun h => absurd h (not_le.2 hs1), fun _ => ?_⟩, fun h => absurd h (not_lt.2 hkk.le),
    fun h => absurd h hk0⟩
  rw [← F.hN 5 (x 3) (x 4), f5_frame F hE 3, f5_frame F hE 4]
  nlinarith

end X

/-! ## Non-vacuity of the Facts-level hypotheses: see report -/

end Minimality.OffBandT2Signs
