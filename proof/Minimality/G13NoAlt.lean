module

public import Minimality.G13Corner
public import Minimality.G13Q

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13NoAlt: A371 sec. 1, weak NoAlt at view A on `b1` (except the sliver `r < c ∧ 0 ≤ zA0 ∧ q ≤ 1`)
-/

namespace Minimality.G13NoAlt

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails6 Minimality.ChainTails13
  Minimality.ViewA Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.W7Circle
  Minimality.G13Generic Minimality.G13Kill Minimality.G13Assembly2 Minimality.G13Tie
  Minimality.G13Q Minimality.G13CornerProof

variable {x : Fin 7 → ℝ³}

/-! ### Pure real lemmas -/

/-- `[ID-CE-GT-BF]`: `c e > b f` from the facet-046 side of `x5` and the facet-025 side of `x4`. -/
theorem ce_gt_bf_pure {a b c d e f o4 o5 : ℝ} (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (ho4 : 0 < o4)
    (e4 : a + c - o4 * b = 1) (e5 : d + e - o5 * f = 1)
    (l046_5 : d + f - o4 * e < 1) (l025_4 : a + b - o5 * c < 1) : b * f < c * e := by
  have h1 : 0 < e * (a + c - 1) - b * (d + f - 1) := by
    have : e * (a + c - 1) - b * (d + f - 1) = b * (1 - (d + f - o4 * e)) := by
      have : a + c - 1 = o4 * b := by linarith
      rw [this]; ring
    rw [this]; exact mul_pos hb (by linarith)
  have h2 : 0 < c * (d + e - 1) - f * (a + b - 1) := by
    have : c * (d + e - 1) - f * (a + b - 1) = f * (o5 * c - (a + b - 1)) := by
      have : d + e - 1 = o5 * f := by linarith
      rw [this]; ring
    rw [this]; exact mul_pos hf (by linarith)
  have h3 : 0 < a + b + c - 1 := by
    have : a + c - 1 = o4 * b := by linarith
    nlinarith [mul_pos ho4 hb]
  have hid : c * (e * (a + c - 1) - b * (d + f - 1)) + b * (c * (d + e - 1) - f * (a + b - 1)) =
      (c * e - b * f) * (a + b + c - 1) := by ring
  have : 0 < (c * e - b * f) * (a + b + c - 1) := by
    rw [← hid]; exact add_pos (mul_pos hc h1) (mul_pos hb h2)
  have := (pos_iff_pos_of_mul_pos this).mpr h3
  linarith

/-- `[ID-AQ-GT-PB]`, pure: the plane `(A, B, k)` of facet 346 (`A, B` are `f8(x0) - f8(x1)`,
`f8(x2) - f8(x1)`, `k = -f8(x1)`), `B < k`, and the facet-236 side of `x4`. -/
theorem aq_gt_pb_pure {a b c p q r A B k : ℝ} (hk : 0 < k) (hB : B < k)
    (h3 : p * A + q * B + r * k = k) (h4 : a * A + b * B + c * k = k)
    (h7 : 0 < a * (q + r - 1) - p * (b + c - 1)) : p * b < a * q := by
  have hid : (a * q - p * b) * (k - B) = k * (a * (q + r - 1) - p * (b + c - 1)) := by
    linear_combination (-a) * h3 + p * h4
  have hpos : 0 < (a * q - p * b) * (k - B) := by rw [hid]; exact mul_pos hk h7
  have := (pos_iff_pos_of_mul_pos hpos).mpr (by linarith)
  linarith

theorem idI0 {a b c d e f p q r s t W0 W2 W6 o4 o5 : ℝ} (e4 : a + c - o4 * b = 1)
    (e5 : d + e - o5 * f = 1)
    (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e) (hr : r = s * c + t * f) :
    c * ((p * W0 + q * W2 + r * W6) - (a * W0 + b * W2 + c * W6)) -
      (r - c) * ((a * W0 + b * W2 + c * W6) - W0) =
    t * ((c * (d + e - 1) - f * (a + b - 1)) * W0 + (c * e - b * f) * (W2 - W0)) := by
  have ha : a = 1 + o4 * b - c := by linarith
  have hd : d = 1 + o5 * f - e := by linarith
  subst hp hq hr ha hd; ring

theorem idI1 {a b c d e f p q r s t W0 W2 W6 o4 : ℝ} (e4 : a + c - o4 * b = 1)
    (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e) (hr : r = s * c + t * f) :
    c * ((p * W0 + q * W2 + r * W6) - (a * W0 + b * W2 + c * W6)) -
      (r - c) * ((a * W0 + b * W2 + c * W6) - W0) =
    t * ((c * e - b * f) * (o4 * W0 + W2) + c * (o4 * e - d - f + 1) * (-W0)) := by
  have ha : a = 1 + o4 * b - c := by linarith
  subst hp hq hr ha; ring

theorem idII {a b c p q o4 : ℝ} (e4 : a + c - o4 * b = 1) :
    b * (o4 * (q - b) - (p - a)) = (a * q - p * b) + (c - 1) * (q - b) := by
  linear_combination (-(q - b)) * e4

theorem idIII {a b c p q r W0 W2 W6 : ℝ} :
    (c - r) * (W2 - (p * W0 + q * W2 + r * W6)) +
      r * ((a * W0 + b * W2 + c * W6) - (p * W0 + q * W2 + r * W6)) =
    -(c * (p + q - 1) - r * (a + b - 1)) * W0 - ((c - r) * (q - 1) + r * (q - b)) * (W2 - W0) := by
  ring

theorem idH {a b c d e f p q r s t : ℝ}
    (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e) (hr : r = s * c + t * f) :
    c * (p + q - 1) - r * (a + b - 1) = t * (c * (d + e - 1) - f * (a + b - 1)) := by
  subst hp hq hr; ring

/-- **A371 sec. 1, pure:** the three view-A inequalities `W3 ≤ W2`, `W3 ≤ W4`, `W0 ≤ W4` are
impossible (`Wi = zA_i - zA_1`), except possibly on the sliver `r < c ∧ 0 ≤ W0 ∧ q ≤ 1`. -/
theorem weakNoAlt_pure {a b c d e f p q r s t o4 o5 W0 W2 W6 : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hb : 0 < b) (hc0 : 0 < c) (hf : 0 < f) (ho4 : 0 < o4)
    (e4 : a + c - o4 * b = 1) (e5 : d + e - o5 * f = 1)
    (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (l046_5 : d + f - o4 * e < 1) (l025_4 : a + b - o5 * c < 1)
    (haq : p * b < a * q) (hc : 1 < c) (hbq : b ≤ q)
    (hW6 : W6 ≤ 0) (hF2 : W0 < W2) (hu : 0 < o4 * W0 + W2)
    (hsl : 1 < q ∨ ¬ (r < c ∧ 0 ≤ W0)) :
    ¬ (p * W0 + q * W2 + r * W6 ≤ W2 ∧ p * W0 + q * W2 + r * W6 ≤ a * W0 + b * W2 + c * W6 ∧
      W0 ≤ a * W0 + b * W2 + c * W6) := by
  rintro ⟨h32, h34, h04⟩
  have hbf := ce_gt_bf_pure hb hc0 hf ho4 e4 e5 l046_5 l025_4
  have hD0 : 0 < c * (d + e - 1) - f * (a + b - 1) := by
    have : c * (d + e - 1) - f * (a + b - 1) = f * (o5 * c - (a + b - 1)) := by
      have : d + e - 1 = o5 * f := by linarith
      rw [this]; ring
    rw [this]; exact mul_pos hf (by linarith)
  have hD1 : 0 < o4 * e - d - f + 1 := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  rcases lt_or_ge r c with hrc | hrc
  · rcases lt_or_ge W0 0 with hW0 | hW0
    · -- Case II
      have hpa : 0 < o4 * (q - b) - (p - a) := by
        have hid := idII (p := p) (q := q) e4
        have hpos : 0 < b * (o4 * (q - b) - (p - a)) := by
          rw [hid]
          have := mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hbq)
          linarith
        exact (pos_iff_pos_of_mul_pos hpos).mp hb
      nlinarith [mul_nonneg (sub_nonneg.mpr hbq) hu.le,
        mul_nonneg (sub_nonneg.mpr hrc.le) (neg_nonneg.mpr hW6), mul_neg_of_pos_of_neg hpa hW0]
    · -- Case III
      have hq1 : 1 < q := by
        rcases hsl with h | h
        · exact h
        · exact absurd ⟨hrc, hW0⟩ h
      have hH : 0 < c * (p + q - 1) - r * (a + b - 1) := by
        rw [idH hp hq hr]; exact mul_pos ht hD0
      have hcoef : 0 < (c - r) * (q - 1) + r * (q - b) := by
        have := mul_pos (sub_pos.mpr hrc) (sub_pos.mpr hq1)
        have := mul_nonneg hr0.le (sub_nonneg.mpr hbq)
        linarith
      have hid := idIII (a := a) (b := b) (c := c) (p := p) (q := q) (r := r) (W0 := W0) (W2 := W2)
        (W6 := W6)
      have h1 : 0 ≤ (c - r) * (W2 - (p * W0 + q * W2 + r * W6)) +
          r * ((a * W0 + b * W2 + c * W6) - (p * W0 + q * W2 + r * W6)) :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hrc.le) (by linarith)) (mul_nonneg hr0.le (by linarith))
      rw [hid] at h1
      nlinarith [mul_nonneg hH.le hW0, mul_pos hcoef (sub_pos.mpr hF2)]
  · -- Case I
    have hL : c * ((p * W0 + q * W2 + r * W6) - (a * W0 + b * W2 + c * W6)) -
        (r - c) * ((a * W0 + b * W2 + c * W6) - W0) ≤ 0 := by
      have h1 : c * ((p * W0 + q * W2 + r * W6) - (a * W0 + b * W2 + c * W6)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc0.le (by linarith)
      have h2 : 0 ≤ (r - c) * ((a * W0 + b * W2 + c * W6) - W0) :=
        mul_nonneg (sub_nonneg.mpr hrc) (by linarith)
      linarith
    rcases le_total 0 W0 with hW0 | hW0
    · rw [idI0 e4 e5 hp hq hr] at hL
      have := mul_pos ht (add_pos_of_nonneg_of_pos (mul_nonneg hD0.le hW0)
        (mul_pos (sub_pos.mpr hbf) (sub_pos.mpr hF2)))
      linarith
    · rw [idI1 e4 hp hq hr] at hL
      have := mul_pos ht (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hbf) hu)
        (mul_nonneg (mul_pos hc0 hD1).le (neg_nonneg.mpr hW0)))
      linarith

/-! ### Frame forms -/

private theorem fexp (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) - F.f t (x 1) =
      Yf x i 0 * (F.f t (x 0) - F.f t (x 1)) + Yf x i 1 * (F.f t (x 2) - F.f t (x 1)) +
      Yf x i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have hE := frameE_det_ne_of_fac F
  have hi := frame_eq x 1 0 2 6 hE i
  have hx : x i - x 1 =
      Yf x i 0 • (x 0 - x 1) + Yf x i 1 • (x 2 - x 1) + Yf x i 2 • (x 6 - x 1) := by
    have h1 := congrArg (· - x 1) hi
    simp only [add_sub_cancel_left] at h1
    rw [h1]
    ext k
    simp [RimCell.emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Yf]
    ring
  rw [← F.inner_sub t i 1, hx, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub t 0 1, F.inner_sub t 2 1, F.inner_sub t 6 1]

/-- View-A heights relative to vertex 1 in frame coordinates. -/
theorem wexp (F : S0xFac 9 s0x_S24 x) (i : Fin 7) :
    ⟪x i - x 1, uViewA x⟫ = Yf x i 0 * ⟪x 0 - x 1, uViewA x⟫ + Yf x i 1 * ⟪x 2 - x 1, uViewA x⟫ +
      Yf x i 2 * ⟪x 6 - x 1, uViewA x⟫ := by
  have hE := frameE_det_ne_of_fac F
  have hi := frame_eq x 1 0 2 6 hE i
  have hx : x i - x 1 =
      Yf x i 0 • (x 0 - x 1) + Yf x i 1 • (x 2 - x 1) + Yf x i 2 • (x 6 - x 1) := by
    have h1 := congrArg (· - x 1) hi
    simp only [add_sub_cancel_left] at h1
    rw [h1]
    ext k
    simp [RimCell.emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Yf]
    ring
  rw [hx, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]

/-- `[ID-AQ-GT-PB]` in frame coordinates: `a q > p b`. -/
theorem aq_gt_pb {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hch : Chamber24 x s t) :
    Yf x 3 0 * Yf x 4 1 < Yf x 4 0 * Yf x 3 1 := by
  have hc := hch.cham
  have h3 := fexp F 8 3
  have h4 := fexp F 8 4
  have z3 : F.f 8 (x 3) = 0 := F.zero 8 3 (by decide)
  have z4 : F.f 8 (x 4) = 0 := F.zero 8 4 (by decide)
  have z6 : F.f 8 (x 6) = 0 := F.zero 8 6 (by decide)
  have n1 : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have n2 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
  rw [z3, z6] at h3
  rw [z4, z6] at h4
  have h7 : 0 < Yf x 4 0 * (Yf x 3 1 + Yf x 3 2 - 1) - Yf x 3 0 * (Yf x 4 1 + Yf x 4 2 - 1) := by
    have e3 := hc.e3
    have l := hc.l236_4
    have : Yf x 4 0 * (Yf x 3 1 + Yf x 3 2 - 1) - Yf x 3 0 * (Yf x 4 1 + Yf x 4 2 - 1) =
        Yf x 3 0 * (omega3 x * Yf x 4 0 - (Yf x 4 1 + Yf x 4 2 - 1)) := by
      have : Yf x 3 1 + Yf x 3 2 - 1 = omega3 x * Yf x 3 0 := by linarith
      rw [this]; ring
    rw [this]; exact mul_pos hc.pa3 (by linarith)
  exact aq_gt_pb_pure (A := F.f 8 (x 0) - F.f 8 (x 1)) (B := F.f 8 (x 2) - F.f 8 (x 1))
    (k := -F.f 8 (x 1)) (by linarith) (by linarith) (by linarith) (by linarith) h7

/-- **A371 sec. 1, frame form.**  On `b1` with `c > 1`, weak NoAlt at view A holds except on the sliver
`r < c ∧ 0 ≤ ⟪x0 - x1, uA⟫ ∧ q ≤ 1`. -/
theorem weakNoAlt_of_b1 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : G13b1 x F) (hc : 1 < Yf x 4 2)
    (hsl : 1 < Yf x 3 1 ∨ ¬ (Yf x 3 2 < Yf x 4 2 ∧ 0 ≤ ⟪x 0 - x 1, uViewA x⟫)) :
    G13WeakNoAlt x := by
  have hch := chamber24_of_hole hCR
  have hcR := hch.cham
  have hF2 := g13F2_of_b1 F hb.1
  have hbq : Yf x 4 1 ≤ Yf x 3 1 := by
    have := hch.noCell.1.2.2.2.1
    have hq := hcR.qb
    simp only [Minimality.NoCell24.cfgY, Minimality.NoCell24.Cfg.q] at this
    simp only [Yf]; linarith
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have hW6 : ⟪x 6 - x 1, uViewA x⟫ ≤ 0 := by
    have hu : uViewA x = omega4 x • (x 0 - x 1) + (x 2 - x 1) := rfl
    rw [hu, inner_add_right, real_inner_smul_right]
    have c1 : ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
    have c2 : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
    have := mul_nonpos_of_nonneg_of_nonpos hcR.po4.le hO.2.1
    rw [c1, c2]
    linarith [hO.2.2]
  have hu0 : uViewA x ≠ 0 := by
    intro h0
    have := N2_u0_pos F (by linarith [hcR.po4] : -1 < omega4 x)
    rw [h0, inner_zero_right] at this
    exact lt_irrefl _ this
  have hu : 0 < omega4 x * ⟪x 0 - x 1, uViewA x⟫ + ⟪x 2 - x 1, uViewA x⟫ := by
    have h : ⟪uViewA x, uViewA x⟫ = omega4 x * ⟪x 0 - x 1, uViewA x⟫ + ⟪x 2 - x 1, uViewA x⟫ := by
      have hu : uViewA x = omega4 x • (x 0 - x 1) + (x 2 - x 1) := rfl
      nth_rewrite 1 [hu]
      rw [inner_add_left, real_inner_smul_left]
    rw [← h]; exact real_inner_self_pos.mpr hu0
  have hF2' : ⟪x 0 - x 1, uViewA x⟫ < ⟪x 2 - x 1, uViewA x⟫ := by
    have : ⟪x 0 - x 2, uViewA x⟫ = ⟪x 0 - x 1, uViewA x⟫ - ⟪x 2 - x 1, uViewA x⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    have h2 : ⟪x 0 - x 2, uViewA x⟫ < 0 := hF2
    linarith
  have hp : Yf x 3 0 = 1 + s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) := by linarith [hcR.qa]
  have hq := hcR.qb
  have hr := hcR.qc
  have key := weakNoAlt_pure (a := Yf x 4 0) (b := Yf x 4 1) (c := Yf x 4 2) (d := Yf x 5 0)
    (e := Yf x 5 1) (f := Yf x 5 2) (p := Yf x 3 0) (q := Yf x 3 1) (r := Yf x 3 2) (s := s) (t := t)
    (o4 := omega4 x) (o5 := omega5 x) (W0 := ⟪x 0 - x 1, uViewA x⟫) (W2 := ⟪x 2 - x 1, uViewA x⟫)
    (W6 := ⟪x 6 - x 1, uViewA x⟫) hs ht hcR.pb4 hcR.pc4 hcR.pc5 hcR.po4 hcR.e4 hcR.e5 hp hq hr
    hcR.l046_5 hcR.l025_4 (aq_gt_pb F hch) hc hbq hW6 hF2' hu hsl
  intro ⟨h1, h2, h3⟩
  apply key
  have s1 : ∀ i j : Fin 7, zA x i ≤ zA x j ↔ ⟪x i - x 1, uViewA x⟫ ≤ ⟪x j - x 1, uViewA x⟫ := by
    intro i j; unfold zA; rw [inner_sub_left, inner_sub_left]; constructor <;> intro h <;> linarith
  have g1 := (s1 3 2).mp h1
  have g2 := (s1 3 4).mp h2
  have g3 := (s1 0 4).mp h3
  rw [wexp F 3] at g1 g2
  rw [wexp F 4] at g2 g3
  exact ⟨g1, g2, g3⟩

/-- `G13Props` from weak NoAlt on `b1` (`c > 1`, sliver excluded or handled by `hSl`) and NoTwoMax5. -/
theorem g13Props_of {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : G13b1 x F) (hc : 1 < Yf x 4 2)
    (hSl : Yf x 3 2 < Yf x 4 2 → 0 ≤ ⟪x 0 - x 1, uViewA x⟫ → Yf x 3 1 ≤ 1 → G13WeakNoAlt x)
    (hM : G13NoTwoMax5Hyp x F) : G13Props x F := by
  refine ⟨?_, hM⟩
  by_cases h1 : 1 < Yf x 3 1
  · exact weakNoAlt_of_b1 hCR hb hc (Or.inl h1)
  by_cases h2 : Yf x 3 2 < Yf x 4 2 ∧ 0 ≤ ⟪x 0 - x 1, uViewA x⟫
  · exact hSl h2.1 h2.2 (not_lt.mp h1)
  · exact weakNoAlt_of_b1 hCR hb hc (Or.inr h2)

/-- **Named open Prop (sliver, A371 sec. 1):** on the `hP` domain (`G13Hyp`, `b1`, Fail or Tie), in the
region `r < c ∧ 0 ≤ ⟪x0 - x1, uA⟫ ∧ q ≤ 1`, weak NoAlt holds (the only part of A371 not proved). -/
def G13WeakNoAltSliver : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t → G13b1 x F →
    (LC012Fail x F ∨ LC012Tie x F) → Yf x 3 2 < Yf x 4 2 → 0 ≤ ⟪x 0 - x 1, uViewA x⟫ →
    Yf x 3 1 ≤ 1 → G13WeakNoAlt x

/-- Mirror form of `G13WeakNoAltSliver` (the `hP'` domain). -/
def G13WeakNoAltSliver' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    G13b1 (x ∘ pi24) (sym24 F) → (LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
    Yf (x ∘ pi24) 3 2 < Yf (x ∘ pi24) 4 2 →
    0 ≤ ⟪(x ∘ pi24) 0 - (x ∘ pi24) 1, uViewA (x ∘ pi24)⟫ → Yf (x ∘ pi24) 3 1 ≤ 1 →
    G13WeakNoAlt (x ∘ pi24)

/-- **Assembly 5.**  `ChainTailG13_leaf2` from NoTwoMax5 (restricted to `b1` with Fail or Tie, both sides),
the weak-NoAlt sliver, and the two narrowed `B1` corner Props.  Weak NoAlt itself is proved. -/
theorem chainTailG13_leaf2_of_props5
    (hN : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
      G13b1 x F → (LC012Fail x F ∨ LC012Tie x F) → G13NoTwoMax5Hyp x F)
    (hN' : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
      G13b1 (x ∘ pi24) (sym24 F) → (LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
      G13NoTwoMax5Hyp (x ∘ pi24) (sym24 F))
    (hS : G13WeakNoAltSliver) (hS' : G13WeakNoAltSliver')
    (hL : G13TieB1L_open2) (hR : G13TieB1R_open2) : ChainTailG13_leaf2 := by
  refine chainTailG13_leaf2_of_props4 ?_ ?_ hL hR
  · intro x F s t hh hb hfail
    have hCR := hh.1
    have hc : 1 < Yf x 4 2 := by
      rcases hfail with hf | ht
      · exact c_gt_one_of_fail F hCR hb hf
      · exact Minimality.G13TieCProof.g13TieC_proof x F s t hh hb ht
    exact g13Props_of hCR hb hc (hS x F s t hh hb hfail) (hN x F s t hh hb hfail)
  · intro x F s t hh hb hfail
    have hCR := hh.1
    have hR : ¬ IsRupert (univ.image x) := fun h => hCR.2.2.2.2.2.2.2 (Or.inl h)
    have hCRm := coreRest_mirror hCR hR
    have hc : 1 < Yf (x ∘ pi24) 4 2 := by
      rcases hfail with hf | ht
      · exact c_gt_one_of_fail (sym24 F) hCRm hb hf
      · exact Minimality.G13TieCProof.g13TieC'_proof x F s t hh hb ht
    exact g13Props_of hCRm hb hc (hS' x F s t hh hb hfail) (hN' x F s t hh hb hfail)

end Minimality.G13NoAlt
