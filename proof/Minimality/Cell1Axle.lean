import Minimality.Cell1E2V
import Minimality.Cell1M3Mirror
import Minimality.M4bType24
import Minimality.ChainAssembly

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E2V

namespace Minimality.Cell1Axle

variable {x : Fin 7 → ℝ³}

/-! ### Pure real algebra (frame coordinates `a b c` of `x4`, `d e f` of `x5`) -/

/-- Identity 2: `h4 - h3 = (1 - s)(h4 - h5)` (row 3 of `e2v_fail`). -/
theorem id2 (a c d f s t p r : ℝ) (hp : p - 1 = s * (a - 1) + t * (d - 1)) (hr : r = s * c + t * f) :
    f * (a - p) + (1 - d) * (c - r) = (1 - s) * ((1 - d) * c - (1 - a) * f) := by
  subst hr
  have : p = 1 + s * (a - 1) + t * (d - 1) := by linarith
  subst this; ring

theorem id2_pos (a c d f s t p r : ℝ) (hp : p - 1 = s * (a - 1) + t * (d - 1)) (hr : r = s * c + t * f)
    (hs : s < 1) (hsh : (1 - a) * f < (1 - d) * c) : 0 < f * (a - p) + (1 - d) * (c - r) := by
  rw [id2 a c d f s t p r hp hr]; exact mul_pos (by linarith) (by linarith)

/-- Identity 3 (second form). -/
theorem id3 (a c d f : ℝ) :
    f * a - (1 - d) * (1 - c) = f * (a + c - 1) + (d + f - 1) * (1 - c) := by ring

/-- Identity 3: `h4 > h6` is automatic. -/
theorem id3_pos (a c d f : ℝ) (ha : 0 < a) (hf : 0 < f) (hd : d < 1) (hac : 1 < a + c)
    (hdf : 1 < d + f) : (1 - d) * (1 - c) < f * a := by
  rcases le_or_gt 1 c with hc | hc
  · nlinarith [mul_pos hf ha, mul_nonneg (sub_pos.2 hd).le (sub_nonneg.2 hc)]
  · have := id3 a c d f
    nlinarith [mul_pos hf (sub_pos.2 hac), mul_pos (sub_pos.2 hdf) (sub_pos.2 hc)]

/-- Mirror of identity 3 (`h_C(5) > h_C(2)`), same shape with `(a,b,c,d,e,f) -> (d,e,f,a,b,c)`. -/
theorem id3_pos' (d e a b : ℝ) (hd : 0 < d) (hb : 0 < b) (ha : a < 1) (hde : 1 < d + e)
    (hab : 1 < a + b) : (1 - a) * (1 - e) < b * d := id3_pos d e a b hd hb ha hde hab

/-- Subsumption 1 (real form): `o3 * z6 = F1b' + (1-d) g00 + e h01 + f h02`,
with `z6 = f g22 + (1-d) h02 - e h12`. -/
theorem sub1 (d e f o g0 g2 h01 h02 h12 : ℝ) :
    o * (f * g2 + (1 - d) * h02 - e * h12) =
      ((d - 1) * g0 + f * o * g2 - e * h01 - ((d - 1) * o + f) * h02 - e * o * h12)
        + (1 - d) * g0 + e * h01 + f * h02 := by ring

theorem sub1_pos (d e f o g0 g2 h01 h02 h12 : ℝ) (ho : 0 < o) (hd : d < 1) (he : 0 < e) (hf : 0 < f)
    (hg : 0 < g0) (h1 : 0 ≤ h01) (h2 : 0 ≤ h02)
    (F : 0 ≤ (d - 1) * g0 + f * o * g2 - e * h01 - ((d - 1) * o + f) * h02 - e * o * h12) :
    0 < f * g2 + (1 - d) * h02 - e * h12 := by
  have := sub1 d e f o g0 g2 h01 h02 h12
  have h : 0 < o * (f * g2 + (1 - d) * h02 - e * h12) := by
    rw [this]; nlinarith [mul_pos (sub_pos.2 hd) hg, mul_nonneg he.le h1, mul_nonneg hf.le h2]
  exact (pos_iff_pos_of_mul_pos h).1 ho

/-- Subsumption 2 (real form). -/
theorem sub2 (s t B P : ℝ) (hs : s < 1) (ht : 0 < t) (hst : 1 < s + t) (hB : 0 < B) (hBP : P < B) :
    0 < t * B + (s - 1) * P := by
  rcases le_or_gt 0 P with hP | hP
  · nlinarith [mul_pos ht (sub_pos.2 hBP), mul_nonneg (by linarith : (0:ℝ) ≤ s + t - 1) hP]
  · nlinarith [mul_pos ht hB, mul_pos (sub_pos.2 hs) (neg_pos.2 hP)]

/-- Exclusion identities of A557 section 2. -/
theorem excl1 (b c d e f a : ℝ) :
    e * ((1 - d) * c - (1 - a) * f) + f * ((1 - a) * e - (1 - d) * b) = (1 - d) * (c * e - b * f) := by
  ring

theorem excl1' (b c d e f a : ℝ) :
    b * ((1 - d) * c - (1 - a) * f) + c * ((1 - a) * e - (1 - d) * b) = (1 - a) * (c * e - b * f) := by
  ring

/-- at least one of the two pure-shape height conditions, when `d < 1` and `c e > b f` -/
theorem excl_height (b c d e f a : ℝ) (he : 0 < e) (hf : 0 < f) (hd : d < 1) (hdet : b * f < c * e) :
    (1 - a) * f < (1 - d) * c ∨ (1 - d) * b < (1 - a) * e := by
  by_contra h; push Not at h
  have := excl1 b c d e f a
  nlinarith [mul_nonneg he.le (sub_nonneg.2 h.1), mul_nonneg hf.le (sub_nonneg.2 h.2),
    mul_pos (sub_pos.2 hd) (sub_pos.2 hdet)]

theorem excl_st (b c e f s t : ℝ) (hs : 0 < s) (ht : 0 < t) (he : 0 < e) (hf : 0 < f)
    (hqr : s * b + t * e + (s * c + t * f) < 1) (hbc : 1 ≤ b + c) : s < 1 := by
  nlinarith [mul_pos ht (add_pos he hf), mul_le_mul_of_nonneg_left hbc hs.le]

/-! ### Facet `346` at `u_B` and facet `235` at `u_C` -/

theorem facet346_rel (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    t * (F.f 8 (x 5) - F.f 8 (x 0)) = (s - 1) * F.f 8 (x 0) := by
  have e := Minimality.T24.A1.f8_relation F hdec
  linarith

/-- Identity 1: `346` strict at `u_B` iff `s < 1`. -/
theorem facet346_iff (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    F.f 8 (x 0) < F.f 8 (x 5) ↔ s < 1 := by
  have r := facet346_rel F hdec
  have f0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  constructor
  · intro h
    by_contra hs; push Not at hs
    nlinarith [mul_pos ht (sub_pos.2 h), mul_nonneg (sub_nonneg.2 hs) (neg_nonneg.2 f0.le)]
  · intro hs
    by_contra h; push Not at h
    nlinarith [mul_nonneg ht.le (sub_nonneg.2 h), mul_pos (sub_pos.2 hs) (neg_pos.2 f0)]

theorem facet235_rel (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    s * (F.f 6 (x 4) - F.f 6 (x 0)) = (t - 1) * F.f 6 (x 0) := by
  have h3 : F.f 6 (x 3) = 0 := F.zero 6 3 (by decide)
  have h5 : F.f 6 (x 5) = 0 := F.zero 6 5 (by decide)
  have e : F.f 6 (x 3) - F.f 6 (x 0) =
      s * (F.f 6 (x 4) - F.f 6 (x 0)) + t * (F.f 6 (x 5) - F.f 6 (x 0)) := by
    rw [F.hN 6 (x 3) (x 0), hdec, inner_add_right, inner_smul_right, inner_smul_right,
      ← F.hN 6 (x 4) (x 0), ← F.hN 6 (x 5) (x 0)]
  rw [h3, h5] at e
  linarith

/-- Mirror of Identity 1: `235` strict at `u_C` iff `t < 1`. -/
theorem facet235_iff (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    F.f 6 (x 0) < F.f 6 (x 4) ↔ t < 1 := by
  have r := facet235_rel F hdec
  have f0 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  constructor
  · intro h
    by_contra ht; push Not at ht
    nlinarith [mul_pos hs (sub_pos.2 h), mul_nonneg (sub_nonneg.2 ht) (neg_nonneg.2 f0.le)]
  · intro ht
    by_contra h; push Not at h
    nlinarith [mul_nonneg hs.le (sub_nonneg.2 h), mul_pos (sub_pos.2 ht) (neg_pos.2 f0)]

/-! ### Depth identities in the tree -/

theorem z6B_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪x 6 - x 1, x 5 - x 0⟫ =
      oblX6 x 5 * G22 x + (1 - oblX0 x 5) * h02 x - oblX2 x 5 * h12 x := by
  have T := T24.M4.type24OfFac F
  have hu5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have hu6 : x 6 - x 1 = (0:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (1:ℝ) • (x 6 - x 1) := by module
  rw [depth_E0 hu5 hu6]; ring

theorem G00_posA (F : S0xFac 9 s0x_S24 x) : 0 < G00 x := by
  have := pd_Q F 1 0 0 (by simp)
  simpa [Cell1Leaves.Q] using this

/-- Subsumption 1 in the tree: on `9a`, `d < 1`, OB1 and `o3 > 0`, `z6 > z1` at `u_B`. -/
theorem z6B_pos (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (ho : 0 < omega3 x)
    (hd : oblX0 x 5 < 1) (h9a : Rows9a x) : 0 < ⟪x 6 - x 1, x 5 - x 0⟫ := by
  have T := T24.M4.type24OfFac F
  have he : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have h01' : 0 ≤ h01 x := by simp only [h01]; linarith [hO.1]
  have h02' : 0 ≤ h02 x := by simp only [h02]; linarith [hO.2.1]
  dsimp only [Rows9a] at h9a
  rw [z6B_eq F]
  exact sub1_pos _ _ _ _ _ _ _ _ _ ho hd he hf (G00_posA F) h01' h02' h9a.2.1

/-- Subsumption 1 as a row implication: `z4 <= z1 -> z4 <= z6`. -/
theorem sub1_row (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (ho : 0 < omega3 x)
    (hd : oblX0 x 5 < 1) (h9a : Rows9a x) (h : ⟪x 4 - x 1, x 5 - x 0⟫ ≤ 0) :
    ⟪x 4 - x 6, x 5 - x 0⟫ ≤ 0 := by
  have := z6B_pos F hO ho hd h9a
  have e : ⟪x 4 - x 6, x 5 - x 0⟫ = ⟪x 4 - x 1, x 5 - x 0⟫ - ⟪x 6 - x 1, x 5 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  linarith

/-- `z3 - z4 = t B + (s-1) P` with `P = <x4-x0,u>`, `B = <x5-x0,u>`. -/
theorem z34_eq {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 3 - x 4, x 5 - x 0⟫ = t * ⟪x 5 - x 0, x 5 - x 0⟫ + (s - 1) * ⟪x 4 - x 0, x 5 - x 0⟫ := by
  have : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hdec]; module
  rw [this, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring

/-- Subsumption 2 in the tree: `z3 <= z4 -> z5 <= z4` at `u_B`. -/
theorem sub2_row (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : s < 1) (ht : 0 < t) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hd : oblX0 x 5 < 1)
    (h : ⟪x 3 - x 4, x 5 - x 0⟫ ≤ 0) : ⟪x 5 - x 4, x 5 - x 0⟫ ≤ 0 := by
  by_contra hc; push Not at hc
  have hB : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    have := fac5 F hd
    rcases (real_inner_self_nonneg (x := x 5 - x 0)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : x 5 - x 0 = 0 := inner_self_eq_zero.1 h.symm
      have : (F.f 5 (x 5) - F.f 5 (x 0)) = 0 := by rw [F.hN, h0]; simp
      linarith
  have e : ⟪x 5 - x 4, x 5 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have := sub2 s t _ _ hs ht hst hB (by linarith)
  rw [z34_eq hdec] at h
  linarith

/-- `d + f > 1` from `BoxR1a`. -/
theorem boxR1a_df (F : S0xFac 9 s0x_S24 x) (h : ChainAssembly.BoxR1a x F) :
    1 < oblX0 x 5 + oblX6 x 5 := by
  have h1 := h.2.1
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac (Sym.sym24 F)
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 4
  have h0 : Minimality.TailK2Close.Yf (x ∘ Sym.pi24) 4 0 = oblX0 (x ∘ Sym.pi24) 4 := by simp [Minimality.TailK2Close.Yf, hob]
  have h2 : Minimality.TailK2Close.Yf (x ∘ Sym.pi24) 4 1 = oblX2 (x ∘ Sym.pi24) 4 := by simp [Minimality.TailK2Close.Yf, hob]
  rw [h0, h2] at h1
  simpa only [Sym.oblX0_comp_pi24, Sym.oblX2_comp_pi24, Sym.pi24_4, Sym.pi24_5] using h1

/-- `a + c > 1` (not from the box: from `o3 o4 > 1`, `b > 0`). -/
theorem ac_gt_one (F : S0xFac 9 s0x_S24 x) (hC : T24.CbarIn x) : 1 < oblX0 x 4 + oblX6 x 4 := by
  have T := T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have h4 : 0 < omega4 x := hC.2.1
  have hw4 : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4; exact div_mul_cancel₀ _ hb.ne'
  nlinarith [mul_pos h4 hb]

/-! ### Corollary -/

theorem e2v_reduced (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hO : H24K.SAT.OB1 x)
    (hdf : 1 < oblX0 x 5 + oblX6 x 5) (h9a : Rows9a x) (hd : oblX0 x 5 < 1)
    {s t : ℝ} (hs : s < 1) (ht : 0 < t) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hp : oblX0 x 3 - 1 = s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1))
    (hr : oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5)
    (hshape : (1 - oblX0 x 4) * oblX6 x 5 < (1 - oblX0 x 5) * oblX6 x 4) :
    ⟪x 4 - x 6, x 5 - x 0⟫ ≤ 0 ∨ ⟪x 2 - x 4, x 5 - x 0⟫ ≤ 0 ∨ ⟪x 5 - x 4, x 5 - x 0⟫ ≤ 0 := by
  have T := T24.M4.type24OfFac F
  have ho : 0 < omega3 x := h.1.1
  have h346 : F.f 8 (x 0) < F.f 8 (x 5) := (facet346_iff F ht hdec).2 hs
  have ha : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have key := e2v_fail F h hd h346
  rcases key with k1 | k2 | k3 | k4 | k5 | k6 | k7 | k8
  · exfalso
    have := id3_pos _ _ _ _ ha hf hd (ac_gt_one F h.1) hdf
    nlinarith
  · exfalso; nlinarith
  · exfalso
    have := id2_pos (oblX0 x 4) (oblX6 x 4) (oblX0 x 5) (oblX6 x 5) s t (oblX0 x 3) (oblX6 x 3) hp hr hs
      (by linarith)
    linarith
  · exact Or.inl (sub1_row F hO ho hd h9a k4)
  · exact Or.inl k5
  · exact Or.inr (Or.inl k6)
  · exact Or.inr (Or.inr k7)
  · exact Or.inr (Or.inr (sub2_row F hs ht hst hdec hd k8))

open Minimality.T24.Sym in
/-- `a + b > 1` from `BoxL1a`. -/
theorem boxL1a_ab (F : S0xFac 9 s0x_S24 x) (h : ChainAssembly.BoxL1a x F) :
    1 < oblX0 x 4 + oblX2 x 4 := by
  have h1 := h.2.1
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 4
  have h0 : Minimality.TailK2Close.Yf x 4 0 = oblX0 x 4 := by simp [Minimality.TailK2Close.Yf, hob]
  have h2 : Minimality.TailK2Close.Yf x 4 1 = oblX2 x 4 := by simp [Minimality.TailK2Close.Yf, hob]
  rw [h0, h2] at h1
  exact h1

open Minimality.T24.Sym in
/-- Mirror of `e2v_reduced`: view `x4 - x0`, three rows `z5 <= z2`, `z6 <= z5`, `z4 <= z5`...
(read off from `e2v_reduced` at `x ∘ pi24`). -/
theorem e2v_reduced' (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hO : H24K.SAT.OB1 x)
    (hab : 1 < oblX0 x 4 + oblX2 x 4) (h9pa : Rows9pa x) (hd : oblX0 x 4 < 1)
    {s t : ℝ} (ht : t < 1) (hs : 0 < s) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hp : oblX0 x 3 - 1 = s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1))
    (hq : oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5)
    (hshape : (1 - oblX0 x 5) * oblX2 x 4 < (1 - oblX0 x 4) * oblX2 x 5) :
    ⟪x 5 - x 2, x 4 - x 0⟫ ≤ 0 ∨ ⟪x 6 - x 5, x 4 - x 0⟫ ≤ 0 ∨ ⟪x 4 - x 5, x 4 - x 0⟫ ≤ 0 := by
  have hO' : H24K.SAT.OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have := e2v_reduced (sym24 F) (Minimality.Cell1Mirror.holeLeaf_pi24 h) hO'
    (by simpa only [oblX0_comp_pi24, oblX6_comp_pi24, pi24_4, pi24_5] using hab)
    (Minimality.Cell1M3Mirror.rows9a_pi24 h9pa)
    (by simpa only [oblX0_comp_pi24, pi24_5] using hd) (s := t) (t := s) ht hs (by linarith)
    (by
      have : (x ∘ pi24) 3 - (x ∘ pi24) 0 = t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
        simp only [Function.comp_apply, pi24_0, pi24_3, pi24_4, pi24_5]; rw [hdec]; abel
      exact this)
    (by simp only [oblX0_comp_pi24, pi24_3, pi24_4, pi24_5]; linarith)
    (by simp only [oblX6_comp_pi24, pi24_3, pi24_4, pi24_5]; linarith)
    (by simpa only [oblX0_comp_pi24, oblX6_comp_pi24, pi24_4, pi24_5] using hshape)
  simpa only [Function.comp_apply, pi24_0, pi24_1, pi24_2, pi24_3, pi24_4, pi24_5, pi24_6] using this

/-! ### Exclusion identities (inner-product forms) -/

theorem excl_dist (y0 y4 y5 : ℝ³) :
    (⟪y5 - y0, y5 - y0⟫ - ⟪y4 - y0, y5 - y0⟫) + (⟪y4 - y0, y4 - y0⟫ - ⟪y5 - y0, y4 - y0⟫) =
      ⟪y5 - y4, y5 - y4⟫ := by
  simp only [inner_sub_left, inner_sub_right, real_inner_comm y4 y5, real_inner_comm y0 y5,
    real_inner_comm y0 y4]
  ring

theorem pair3_sum (y0 y4 y5 y6 : ℝ³) :
    ⟪y6 - y4, y5 - y0⟫ + ⟪y5 - y6, y4 - y0⟫ = ⟪y5 - y4, y6 - y0⟫ := by
  simp only [inner_sub_left, inner_sub_right, real_inner_comm y4 y5, real_inner_comm y0 y5,
    real_inner_comm y0 y4, real_inner_comm y4 y6, real_inner_comm y0 y6, real_inner_comm y5 y6]
  ring

theorem pair3_coords (F : S0xFac 9 s0x_S24 x) :
    ⟪x 5 - x 4, x 6 - x 0⟫ =
      (oblX0 x 4 - oblX0 x 5) * (G00 x + h02 x) - (oblX6 x 4 - oblX6 x 5) * (G22 x + h02 x)
        + (oblX2 x 5 - oblX2 x 4) * (h01 x - h12 x) := by
  have T := T24.M4.type24OfFac F
  have hu : x 5 - x 4 = (oblX0 x 5 - oblX0 x 4) • (x 0 - x 1) + (oblX2 x 5 - oblX2 x 4) • (x 2 - x 1)
      + (oblX6 x 5 - oblX6 x 4) • (x 6 - x 1) := by
    rw [show x 5 - x 4 = (x 5 - x 1) - (x 4 - x 1) by abel, T.rep 5, T.rep 4]; module
  have := depth_of_coords hu (-1) 0 1
  rw [← capView_x60 (x := x), this]; ring

end Minimality.Cell1Axle
