module

public import Minimality.SeamRouteLits
public import Minimality.HeadLeafR
public import Minimality.K02General
public import Minimality.TailLam2Neg
public import Minimality.NotFacetBundle

@[expose] public section

set_option autoImplicit false

namespace Minimality.SeamRoute3

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame
  Minimality.T24.M4 Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute
  Minimality.SeamRoute2 Minimality.T24.ResidueRows Minimality.TailFlipFacet

/-! ### Pure real algebra -/

/-- `a6 = det (Y4 - Y0, Y5 - Y0, Y6 - Y0)`. -/
def A6 (a b c d e f : ℝ) : ℝ := (a + c - 1) * e - b * (d + f - 1)

theorem K1_neg_of {a b c d e f : ℝ} (ha : a ≤ 1) (hb : 0 < b) (hc : 0 < c) (hd : 1 < d)
    (he : 0 < e) (hf : 0 < f) : (a - 1) * (e + f) - (d - 1) * (b + c) < 0 := by
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (add_pos he hf).le, mul_pos (sub_pos.2 hd) (add_pos hb hc)]

/-- ID_t: `g = 0` iff `t * a6 = B2` (here `g = b (p + r) - (a + c - 1)(q - 1)`). -/
theorem t_id {a b c d e f s t p q r : ℝ} (hp : p = 1 + s * (a - 1) + t * (d - 1))
    (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (hg : b * (p + r) - (a + c - 1) * (q - 1) = 0) : t * A6 a b c d e f = a + b + c - 1 := by
  subst hp hq hr; unfold A6; linear_combination (-1) * hg

/-- `Delta_v = e (p + r) - (q - 1)(d + f - 1) = s a6 + (d + e + f - 1)` (no hypothesis). -/
theorem Dv_eq {a b c d e f s t p q r : ℝ} (hp : p = 1 + s * (a - 1) + t * (d - 1))
    (hq : q = s * b + t * e) (hr : r = s * c + t * f) :
    e * (p + r) - (q - 1) * (d + f - 1) = s * A6 a b c d e f + (d + e + f - 1) := by
  subst hp hq hr; unfold A6; ring

/-- `d0 = t * Delta_v` on `g = 0`. -/
theorem d0_eq {a b c d e f s t p q r : ℝ} (hp : p = 1 + s * (a - 1) + t * (d - 1))
    (hq : q = s * b + t * e) (hr : r = s * c + t * f) (ht : t * A6 a b c d e f = a + b + c - 1) :
    p + q + r - 1 = t * (e * (p + r) - (q - 1) * (d + f - 1)) := by
  rw [Dv_eq hp hq hr]
  subst hp hq hr
  linear_combination (-s) * ht

/-- `(p + r) pc1 = p (d0 - Delta_v) + (q - 1) F1` (ring). -/
theorem pc1_id (p q r d e f : ℝ) :
    (p + r) * (p * (1 - e) + (q - 1) * d) =
      p * ((p + q + r - 1) - (e * (p + r) - (q - 1) * (d + f - 1))) + (q - 1) * (d * r - f * p) := by
  ring

theorem poly1_eq {a b d e s t p q : ℝ} (hp : p = 1 + s * (a - 1) + t * (d - 1))
    (hq : q = s * b + t * e) :
    -(a*e*s) + a*s + b*d*s + d*t - d + e*s + e*t - e - s - t + 1 = p * (1 - e) + (q - 1) * d := by
  subst hp hq; ring

theorem pc1_pos {a b c d e f s t p q r : ℝ} (hp : p = 1 + s * (a - 1) + t * (d - 1))
    (hq : q = s * b + t * e) (hr : r = s * c + t * f) (ht1 : 1 ≤ t)
    (hA6 : 0 < A6 a b c d e f) (hc6 : 0 < d + e + f - 1) (hs : 0 < s) (p0 : 0 < p) (q1 : 1 < q)
    (r0 : 0 < r) (F1 : 0 < d * r - f * p) (hid : p + q + r - 1 = t * (e * (p + r) - (q - 1) * (d + f - 1))) :
    0 < -(a*e*s) + a*s + b*d*s + d*t - d + e*s + e*t - e - s - t + 1 := by
  rw [poly1_eq hp hq]
  have hDv : 0 < e * (p + r) - (q - 1) * (d + f - 1) := by
    rw [Dv_eq hp hq hr]; nlinarith [mul_pos hs hA6]
  have h1 : 0 ≤ (p + q + r - 1) - (e * (p + r) - (q - 1) * (d + f - 1)) := by
    rw [hid]; nlinarith [mul_nonneg (sub_nonneg.2 ht1) hDv.le]
  have key := pc1_id p q r d e f
  have : 0 < (p + r) * (p * (1 - e) + (q - 1) * d) := by
    rw [key]; nlinarith [mul_nonneg p0.le h1, mul_pos (sub_pos.2 q1) F1]
  by_contra h
  push Not at h
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (add_pos p0 r0).le h]

/-- `pc2` polynomial `= (t - 1)(Delta_v - a2)` on `g = 0`. -/
theorem pc2_id {a b c d e f s t : ℝ} (ht : t * A6 a b c d e f = a + b + c - 1) :
    (-(a*e*s) + a*f*t - a*f + a*s + b*d*s + b*f*s + b*f*t - b*f - c*d*t + c*d - c*e*s - c*e*t
      + c*e + c*s + c*t - c + d*t - d + e*s + e*t - e - s - t + 1) =
    (t - 1) * (s * A6 a b c d e f + (d + e + f - 1) + (a * f + b * f - c * d - c * e + c - f)) := by
  unfold A6 at *
  linear_combination (-s) * ht

/-- `Delta_v - a2 > 0` (needs `d0 >= d5` only when `b + c > 1`). -/
theorem Dva2_pos {a b c d e f s p W : ℝ} (hs : 1 < s) (hA6 : 0 < A6 a b c d e f) (ha : 0 < a)
    (he : 0 < e) (hf : 0 < f) (hd : 1 < d) (hW : 0 < W)
    (hd4 : 0 < a * W - p * (b + c - 1)) (hd05 : 0 ≤ p * (e + f) - W * (d - 1)) :
    0 < s * A6 a b c d e f + (d + e + f - 1) + (a * f + b * f - c * d - c * e + c - f) := by
  have e1 : s * A6 a b c d e f + (d + e + f - 1) + (a * f + b * f - c * d - c * e + c - f)
      = (s - 1) * A6 a b c d e f + a * (e + f) - (b + c - 1) * (d - 1) := by unfold A6; ring
  rw [e1]
  have h1 : 0 < (s - 1) * A6 a b c d e f := mul_pos (sub_pos.2 hs) hA6
  rcases le_total (b + c) 1 with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_pos.2 hd).le, mul_pos ha (add_pos he hf)]
  · have e2 : W * ((s - 1) * A6 a b c d e f + a * (e + f) - (b + c - 1) * (d - 1)) =
        W * ((s - 1) * A6 a b c d e f) + (a * W - p * (b + c - 1)) * (e + f)
          + (b + c - 1) * (p * (e + f) - W * (d - 1)) := by ring
    have h3 : 0 < W * ((s - 1) * A6 a b c d e f + a * (e + f) - (b + c - 1) * (d - 1)) := by
      rw [e2]
      nlinarith [mul_pos hW h1, mul_pos hd4 (add_pos he hf), mul_nonneg (sub_nonneg.2 h) hd05]
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hW.le h]

/-! ### Frame glue -/

theorem coords3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    frameY x 1 0 2 6 3 0 = 1 + s * (frameY x 1 0 2 6 4 0 - 1) + t * (frameY x 1 0 2 6 5 0 - 1) ∧
    frameY x 1 0 2 6 3 1 = s * frameY x 1 0 2 6 4 1 + t * frameY x 1 0 2 6 5 1 ∧
    frameY x 1 0 2 6 3 2 = s * frameY x 1 0 2 6 4 2 + t * frameY x 1 0 2 6 5 2 := by
  have H := facts_of_fac F hs ht hx3
  have hx := H.hx3
  have e0 := congrFun hx 0
  have e1 := congrFun hx 1
  have e2 := congrFun hx 2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at e0 e1 e2
  simp at e0 e1 e2
  exact ⟨by linarith, by linarith, by linarith⟩

theorem gdet_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    gdet x = frameY x 1 0 2 6 4 1 * (frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 2)
      - (frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2 - 1) * (frameY x 1 0 2 6 3 1 - 1) := by
  have H := facts_of_fac F hs ht hx3
  unfold gdet
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
  simp
  ring

theorem dD_formula {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (i : Fin 7) :
    dD Y i = Y i 0 * (Y 3 1 + Y 3 2 - 1) - Y 3 0 * (Y i 1 + Y i 2 - 1) := by
  unfold dD
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6]
  simp
  ring

theorem facts_poly {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    0 < A6 (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) ∧
    0 < Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0 := by
  constructor
  · have h := H.a6
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6] at h
    simp at h
    unfold A6; nlinarith [h]
  · have h := H.f1
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY2] at h
    simp at h
    nlinarith [h]


/-- `a <= 1` from `d > 1` and `not Q45HalfHyp` (A255). -/
theorem a_le_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hst : 1 < s + t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd : 1 < frameY x 1 0 2 6 5 0) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t) :
    frameY x 1 0 2 6 4 0 ≤ 1 := by
  by_contra h
  push Not at h
  have hE := frameE_det_ne F
  apply hQ
  exact Minimality.T24.Reg.q45HalfPred_of_gt F (by rw [← (Minimality.HeadLeafR.eo hE 4).1]; exact h)
    (by rw [← (Minimality.HeadLeafR.eo hE 5).1]; exact hd) s t hs ht hst hx3

theorem K1_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 1 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd : 1 < frameY x 1 0 2 6 5 0) (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t) : K1 x < 0 := by
  have D := fd_of F hx3
  exact K1_neg_of (a_le_one F (by linarith) ht (by linarith) hx3 hd hQ) D.hb D.hc hd D.he D.hf

theorem fF34_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 1 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2))) :
    0 < ⟪F.N 5, x 4 - x 3⟫ := by
  have hE := frameE_det_ne F
  have D := fd_of F hx3
  obtain ⟨c1, c2, c3⟩ := coords3 F (by linarith) ht hx3
  have hp : frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0 := by
    by_contra h
    push Not at h
    refine hS ⟨h, ?_, ?_, Or.inr ?_⟩
    · nlinarith [mul_pos (sub_pos.2 hs) D.hb, mul_pos ht D.he]
    · nlinarith [mul_pos (sub_pos.2 hs) D.hc, mul_pos ht D.hf]
    · nlinarith [mul_pos (sub_pos.2 hs) D.hc, mul_pos ht D.hf]
  have h0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have e : ∀ v, F.f 5 (x v) = oblX0 x v * F.f 5 (x 0) := by
    intro v
    rw [Minimality.T24.M4.fac_eval F 5 v, F.zero 5 1 (by decide), F.zero 5 2 (by decide),
      F.zero 5 6 (by decide)]
    ring
  rw [F.inner_sub, e 4, e 3, ← (Minimality.HeadLeafR.eo hE 4).1, ← (Minimality.HeadLeafR.eo hE 3).1]
  nlinarith [mul_pos (sub_pos.2 hp) (neg_pos.2 h0)]


/-- Case A' fields not derived by `seam_route''` (`fF34` is derived). -/
structure SeamLitsA' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  p1 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → (D53 x s t β α).Lits
  p1mu : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    (D53 x s t β α).dl ≤ (D53 x s t β α).m43

/-- Case B fields not derived by `seam_route''` (`pc1`, `pc2` are derived; `fF53` is not). -/
structure SeamLitsB' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  fF53 : 0 < ⟪F.N 5, x 3 - x 5⟫
  p2a : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    P2Lits (D53 x s t β α) (p2T (D53 x s t β α) β (1 - α) 0)
  p2b : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
    P2Lits (D53 x s t β α) (p2T (D53 x s t β α) (s * β) (1 - s * α) t)
  p3 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → P3Lits (D53 x s t β α)
  p4 : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) → P4Lits (D53 x s t β α)

/-- In case B, `1 < t` from the `dl < d0` literal of `P2Lits`, and `pc1`, `pc2` positive. -/
theorem caseB_derived {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs1 : 1 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb : 1 < b3 x) (hg : gdet x = 0)
    (hnf : ¬ Minimality.T24.Z0.FacetCellF F) (hD : 0 < Delta x) (hd : 1 < frameY x 1 0 2 6 5 0)
    (hp2a : ∀ α β : ℝ, x 4 - x 0 = α • (x 6 - x 0) + β • (x 3 - x 2) →
      P2Lits (D53 x s t β α) (p2T (D53 x s t β α) β (1 - α) 0)) :
    1 < t ∧ 0 < det3 (x 3 - x 2) (x 1 - x 6) (x 3 - x 5) ∧
      0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5) := by
  have hs : 0 < s := by linarith
  have H := facts_of_fac F hs ht hx3
  have D := fd_of F hx3
  obtain ⟨c1, c2, c3⟩ := coords3 F hs ht hx3
  have hgq := gdet_eq F hs ht hx3
  have hid_t := t_id c1 c2 c3 (by rw [← hgq]; exact hg)
  obtain ⟨hA6, hF1⟩ := facts_poly H
  have hid := d0_eq c1 c2 c3 hid_t
  have hb' : 1 < frameY x 1 0 2 6 3 1 := hb
  have hDv : 0 < frameY x 1 0 2 6 5 1 * (frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 2)
      - (frameY x 1 0 2 6 3 1 - 1) * (frameY x 1 0 2 6 5 0 + frameY x 1 0 2 6 5 2 - 1) := by
    rw [Dv_eq c1 c2 c3]; nlinarith [mul_pos hs hA6, D.c6]
  have ht1 : 1 < t := by
    obtain ⟨α, β, hβ, hq⟩ := seam_decomp F hb hg
    have hlt : fDl (frameY x 1 0 2 6 3 0) (frameY x 1 0 2 6 3 1) (frameY x 1 0 2 6 3 2)
        (frameY x 1 0 2 6 5 0) (frameY x 1 0 2 6 5 1) (frameY x 1 0 2 6 5 2) <
        frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1 :=
      (hp2a α β hq).2.1
    unfold fDl at hlt
    rw [hid] at hlt
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) hDv.le]
  refine ⟨ht1, ?_, ?_⟩
  · rw [D.pc1]
    refine mul_pos hD (pc1_pos c1 c2 c3 ht1.le hA6 D.c6 hs H.p30 hb' H.p32 hF1 hid)
  · rw [D.pc2, pc2_id hid_t]
    refine mul_pos hD (mul_pos (sub_pos.2 ht1) ?_)
    obtain ⟨-, -, -, h5⟩ := Minimality.NotFacetBundle.notFacet_bundle F hs ht hx3 hnf
    have h4 : 0 < dD (frameY x 1 0 2 6) 4 := H.d4
    rw [dD_formula H] at h4 h5
    rw [dD_formula H] at h5
    have y0 : frameY x 1 0 2 6 0 = ![1, 0, 0] := H.hY0
    have y00 : frameY x 1 0 2 6 0 0 = 1 := by simp [y0]
    have y01 : frameY x 1 0 2 6 0 1 = 0 := by simp [y0]
    have y02 : frameY x 1 0 2 6 0 2 = 0 := by simp [y0]
    rw [y00, y01, y02] at h5
    exact Dva2_pos hs1 hA6 H.p40 D.he D.hf hd
      (by linarith [H.p32] : 0 < frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1) h4 (by linarith [h5])


/-- `seam_route'` with `ht1`, `hK1` removed and the fields `fF34`, `pc1`, `pc2` derived.
New hypotheses: `hS` (the not-S2 class condition of `MidG0SeamR6'`) and `hQ` (`not Q45HalfHyp`). -/
theorem seam_route'' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (hM : MidShape x F s t) (hg : gdet x = 0) (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h30 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hd : 1 < frameY x 1 0 2 6 5 0) (hs1 : 1 < s)
    (hD : 0 < Delta x)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (hQ : ¬ Minimality.T24.Q45.Q45HalfHyp F s t)
    (LA : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ → SeamLitsA' x F s t)
    (LB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫ → SeamLitsB' x F s t)
    (hC : ¬ SeamCaseCp x) :
    IsRupert (univ.image x) := by
  obtain ⟨⟨hO, hH, _, _, _, ht, hx3, _⟩, hb⟩ := hM
  have hnf : ¬ Minimality.T24.Z0.FacetCellF F := hH.1.2.1
  have hs : 0 < s := by linarith
  have hK1 : K1 x < 0 := K1_neg F hs1 ht hx3 hd hQ
  by_cases hB : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 5, x 4 - x 3⟫
  · have L := LB hB
    obtain ⟨ht1, pc1, pc2⟩ := caseB_derived F hs1 ht hx3 hb hg hnf hD hd L.p2a
    have fA53 := fA53_of F hx3 hs ht1
    have fB53 := fB53_of F hx3 hs ht1
    have fE53 := fE53_of F hx3 ht1
    have pc0 := pc0_of F hx3 hs ht1 hD hK1
    have z64 := seam53_z6_lt_z4 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB L.p2a
    have z63 := seam53_z6_lt_z3 F hO hs1 hx3 hb hg h5 h60 ha5 h43 h40' hB L.p2b
    have z16 := seam53_z1_lt_z6 F hO hs1 ht hx3 hb hg h5 h60 ha56 h30 h40' hB L.p3
    have z26 := seam53_z2_lt_z6 F hO hs1 ht hx3 hb hg h5 h60 h30 h43 hB L.p4
    refine isRupert_seam53 F fA53 fB53 fE53 L.fF53 pc0 pc1 pc2 ?_ ?_ ?_ ?_
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
  · push Not at hB
    have L := LA hB
    have z24 : ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫ := by
      by_contra h
      exact hC ⟨hB, not_lt.1 h⟩
    have z50 := seam34_z5_lt_z0' F hs ht hx3 hb hg h5 h60 ha5 ha56 h40'
    have z56 := seam34_z5_lt_z6' F hs ht hx3 hb hg h5 h60 ha5 ha56 h40' h43
    have z26 := seam34_z2_lt_z6 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 hd L.p1
    have z20 := seam34_z2_lt_z0 F hO hs1 ht hx3 hb hg h5 h60 ha5 h43 hd
      (fun α β hq => ⟨L.p1 α β hq, L.p1mu α β hq⟩)
    refine isRupert_seam34 F (fA34_of F hx3 hs1 ht) (fB34_of F hx3 hs1 ht) (fC34_of F hx3 hs1)
      (fF34_of F hs1 ht hx3 hS) (pa0_of F hx3 hs1 ht hD hK1) (pa1_of F hx3 hs1 hD hK1)
      (pa2_of F hx3 hs1 ht hD hK1) (pb0_of F hx3 hs1 hD) (pb1_of F hx3 hs1 hD)
      (pb2_of F hx3 hs1 hD hK1) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith
    · rw [inner_sub_left]; linarith

/-! ### Satisfiability: the derived inequalities at `xe` (`s = 26/25`, `t = 56/25`) -/

theorem a_le_xe : frameY xe 1 0 2 6 4 0 ≤ 1 ∧ frameY xe 1 0 2 6 4 0 < frameY xe 1 0 2 6 3 0 ∧
    1 < frameY xe 1 0 2 6 5 0 := by
  simp only [frameY, frameE_xe, inv_one, Matrix.one_mulVec]
  simp [xe]
  norm_num

/-- At `xe`: `a <= 1`, `d > 1`, `p > a` (so `hS` holds), `K1 < 0`, and the derived frame fields
`fF34`, `pc1`, `pc2` (all hold, from `sat305`); `s = 26/25`, `t = 56/25`. -/
theorem sat307 : ∃ s t : ℝ, 1 < s ∧ 1 < t ∧ frameY xe 1 0 2 6 4 0 ≤ 1 ∧ 1 < frameY xe 1 0 2 6 5 0 ∧
    frameY xe 1 0 2 6 4 0 < frameY xe 1 0 2 6 3 0 ∧ K1 xe < 0 ∧
    0 < ⟪Fe.N 5, xe 4 - xe 3⟫ ∧ 0 < det3 (xe 3 - xe 2) (xe 1 - xe 6) (xe 3 - xe 5) ∧
    0 < det3 (xe 3 - xe 2) (xe 4 - xe 6) (xe 3 - xe 5) := by
  obtain ⟨s, t, hs, ht, -, -, -, ⟨f34, -, c1, c2⟩⟩ := sat305
  obtain ⟨h1, h2, h3⟩ := a_le_xe
  exact ⟨s, t, hs, ht, h1, h3, h2, K1_xe, f34, c1, c2⟩

end Minimality.SeamRoute3
