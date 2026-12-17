module

public import Minimality.A591

/-!
# A593: the `f δ` bound and `⟪N6, V025⟫ < 0` on `γ < 0 ∧ h126(5) < 1` (Carbon A593, w727/A593.md)

Pure algebra: `fdl_pure` (Lemma 2.1), `t2_h0_pure` (Prop. 2.2 at `h01 = h12 = 0`), `t3_h02_pure` (Prop. 2.3 at
`h02 = h12 = 0`), `combine_pure`, `thmB_T`.  Geometry: `fdl_geom`, `n6_v025_neg_of_T`, `t2_h0`, `t3_h02`.
Assembly: `Rem593` (the remaining `(o5 + 1) A (e - 1) < d B` on `c < 1 ∧ γ < 0 ∧ h126(5) < 1 ∧ e > 1`),
`rem590Rest_of`, `rem593_of_h01_h12`, `rem590Rest_of_h02_h12`, `r13_false4`, `r14_false4`.
-/

@[expose] public section

namespace Minimality.A593

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.FootView126
  Minimality.FootView025 Minimality.LC126Red Minimality.TailK2Close Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.TailR0Cells Minimality.H24K.SAT Minimality.Frame Minimality.CoverOB1
  Minimality.T24.Corner Minimality.T24.Sym Minimality.C2Tie Minimality.A583
  Minimality.FootView012b Minimality.A586 Minimality.FootView012 Minimality.ChainAssembly Minimality.A590
  Minimality.A591

variable {x : Fin 7 → ℝ³}

/-! ### Pure algebra -/

/-- Lemma 2.1: `f δ (o5 + 1)^3 < o5 (2 o5 + 1) d B`. -/
theorem fdl_pure {d e f o3 o4 o5 mu dl B : ℝ} (ho5 : 0 < o5) (hf : 0 < f) (hd : 0 < d) (hB : 0 < B)
    (h35 : 1 < o3 * o5) (h1a : o3 * o5 < o5 + 1) (h1b : o3 + o5 + 2 < o4 * o5)
    (hfo5 : f * o5 = d + e - 1) (h5 : e + f - 1 < d * mu) (hmu : mu ≤ o3) (hdl : o4 * dl ≤ B) :
    f * dl * (o5 + 1) ^ 3 < o5 * (2 * o5 + 1) * d * B := by
  have ho51 : 0 < o5 + 1 := by linarith
  have ha : o5 * (e + f - 1) < o5 * (d * mu) := mul_lt_mul_of_pos_left h5 ho5
  have hb : o5 * (d * mu) ≤ o5 * (d * o3) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmu hd.le) ho5.le
  have hc : d * (o3 * o5) < d * (o5 + 1) := mul_lt_mul_of_pos_left h1a hd
  have e1 : (o5 + 1) * (e - 1) < d * o5 := by linarith
  have e2 : f * o5 * (o5 + 1) < d * (2 * o5 + 1) := by
    have h' : f * o5 * (o5 + 1) = (d + e - 1) * (o5 + 1) := by rw [hfo5]
    linarith
  have e3 : (o5 + 1) ^ 2 < o4 * o5 ^ 2 := by nlinarith [mul_lt_mul_of_pos_right h1b ho5]
  have hR : 0 < o5 * (2 * o5 + 1) * d * B :=
    mul_pos (mul_pos (mul_pos ho5 (by linarith)) hd) hB
  rcases le_or_gt dl 0 with h0 | h0
  · have : f * dl * (o5 + 1) ^ 3 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hf.le h0) (pow_pos ho51 3).le
    linarith
  · have ho4 : 0 < o4 := by
      by_contra hc'; push Not at hc'; nlinarith [mul_nonpos_of_nonpos_of_nonneg hc' ho5.le]
    have s1 : o4 * (f * dl * (o5 + 1) ^ 3) ≤ f * (o5 + 1) ^ 3 * B := by
      have := mul_le_mul_of_nonneg_left hdl (mul_pos hf (pow_pos ho51 3)).le
      linarith
    have s2 : f * (o5 + 1) ^ 3 * B < f * (o5 + 1) * B * (o4 * o5 ^ 2) := by
      have := mul_lt_mul_of_pos_left e3 (mul_pos (mul_pos hf ho51) hB)
      nlinarith
    have s4 : o4 * o5 * B * (f * o5 * (o5 + 1)) < o4 * o5 * B * (d * (2 * o5 + 1)) :=
      mul_lt_mul_of_pos_left e2 (mul_pos (mul_pos ho4 ho5) hB)
    have : o4 * (f * dl * (o5 + 1) ^ 3) < o4 * (o5 * (2 * o5 + 1) * d * B) := by
      have s3 : f * (o5 + 1) * B * (o4 * o5 ^ 2) = o4 * o5 * B * (f * o5 * (o5 + 1)) := by ring
      have s5 : o4 * o5 * B * (d * (2 * o5 + 1)) = o4 * (o5 * (2 * o5 + 1) * d * B) := by ring
      linarith
    exact lt_of_mul_lt_mul_left this ho4.le

/-- Prop. 2.2's first step at `h01 = h12 = 0` (`A = G11`, `B = G00`, `δ = h02`). -/
theorem t2_h0_pure {A B G22 h02 d e f o5 : ℝ} (hA : 0 < A) (hd : 0 < d) (ho5 : 0 < o5) (hG22 : 0 < G22)
    (hg : A * h02 * o5 < (A + B) * G22) (h5 : (e + f - 1) * G22 < d * h02) (hfo5 : f * o5 = d + e - 1) :
    (o5 + 1) * A * (e - 1) < d * B := by
  have q1 : A * o5 * ((e + f - 1) * G22) < A * o5 * (d * h02) := mul_lt_mul_of_pos_left h5 (mul_pos hA ho5)
  have q2 : d * (A * h02 * o5) < d * ((A + B) * G22) := mul_lt_mul_of_pos_left hg hd
  have q3 : (A * o5 * (e + f - 1)) * G22 < (d * (A + B)) * G22 := by linarith
  have q4 : A * o5 * (e + f - 1) < d * (A + B) := lt_of_mul_lt_mul_right q3 hG22.le
  have q5 : A * (o5 * f) = A * (d + e - 1) := by rw [mul_comm o5 f, hfo5]
  linarith

/-- Prop. 2.3 at `h02 = h12 = 0` (`δ = 0`, `mu G11 = h01`). -/
theorem t3_h02_pure {A B G00 G11 h01 d e f mu : ℝ} (hf : 0 < f) (hA : A = G11 + h01) (hB : B = G00 + h01)
    (hG11 : 0 < G11) (h01p : 0 ≤ h01) (hpd : h01 ^ 2 < G00 * G11) (hd : 0 < d) (h5 : e + f - 1 < d * mu)
    (hmu : mu * G11 = h01) : A * (e - 1) < d * B := by
  have hA0 : 0 < A := by rw [hA]; linarith
  have q1 : A * (e - 1) < A * (e + f - 1) := mul_lt_mul_of_pos_left (by linarith) hA0
  have q2 : A * (e + f - 1) < A * (d * mu) := mul_lt_mul_of_pos_left h5 hA0
  have q3 : A * (d * mu) * G11 < d * B * G11 := by
    have e1 : A * (d * mu) * G11 = d * (G11 + h01) * h01 := by rw [hA, ← hmu]; ring
    rw [e1, hB]; nlinarith [mul_lt_mul_of_pos_left hpd hd]
  have q4 : A * (d * mu) < d * B := lt_of_mul_lt_mul_right q3 hG11.le
  linarith

/-- Adding Lemma 2.1 to `(o5 + 1) A (e - 1) < d B`: `A (e - 1) + f δ < d B` (slack `o5^3 / (o5 + 1)^3`). -/
theorem combine_pure {A B d e f dl o5 : ℝ} (ho5 : 0 < o5) (hdB : 0 < d * B)
    (h2 : (o5 + 1) * A * (e - 1) < d * B) (h1 : f * dl * (o5 + 1) ^ 3 < o5 * (2 * o5 + 1) * d * B) :
    A * (e - 1) + f * dl < d * B := by
  have ho51 : 0 < o5 + 1 := by linarith
  have q : (o5 + 1) ^ 2 * ((o5 + 1) * A * (e - 1)) < (o5 + 1) ^ 2 * (d * B) :=
    mul_lt_mul_of_pos_left h2 (pow_pos ho51 2)
  have q2 : 0 < o5 ^ 3 * (d * B) := mul_pos (pow_pos ho5 3) hdB
  have : (o5 + 1) ^ 3 * (A * (e - 1) + f * dl) < (o5 + 1) ^ 3 * (d * B) := by nlinarith
  exact lt_of_mul_lt_mul_left this (pow_pos ho51 3).le

/-- Theorem B's identity with the bracket as hypothesis (no `e ≤ 1`). -/
theorem thmB_T {A B dl d e f o5 k u0 u6 : ℝ} (hu0 : u0 < k) (hf : 0 < f)
    (hrel : d * u0 + f * u6 = (1 - e) * k) (hfo5 : f * o5 = d + e - 1) (hT : A * (e - 1) + f * dl < d * B) :
    0 < (A * o5 + dl) * u0 + (B * o5 - dl) * k + (A + B) * u6 := by
  have key : f * ((A * o5 + dl) * u0 + (B * o5 - dl) * k + (A + B) * u6) =
      (k - u0) * (B * d - A * (e - 1) - f * dl) := by
    linear_combination (A + B) * hrel + (k * (A + B) - (k - u0) * A) * hfo5
  have : 0 < f * ((A * o5 + dl) * u0 + (B * o5 - dl) * k + (A + B) * u6) := by
    rw [key]; exact mul_pos (by linarith) (by linarith)
  exact pos_of_mul hf this

/-! ### Geometry -/

/-- Lemma 2.1 on the region (all `h01, h02, h12 ≥ 0`). -/
theorem fdl_geom {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x) (hG : RegionA583 x)
    (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫) (h5 : h126 x 5 < 1) :
    Yf x 5 2 * delta012 x * (o5_of x + 1) ^ 3 < o5_of x * (2 * o5_of x + 1) * Yf x 5 0 * B025 x := by
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have hC := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  obtain ⟨hq, hr, hdf, -⟩ := hG
  have hv := v012_pos_of_ob1 F hCR.1
  have hst := hst_of F hCR.1 hC hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 ha hd hq (by linarith) hn3 hn4
  have ho5 : 0 < o5_of x := by rw [o5_of_eq F]; exact hC.2.2.1
  have hD : 0 ≤ omega3 x * omega4 x * o5_of x - omega3 x - omega4 x - o5_of x - 2 := by
    have := hC.2.2.2; unfold Minimality.Delta24 at this; rw [o5_of_eq F]; exact this
  have h1a := l1a H.p52 (o5f F) hdf hst
  have h1b := l1b hC.2.1 hD h1a
  have h35 : 1 < omega3 x * o5_of x := by
    rw [o5_of_eq F]; exact Minimality.ChainTails3.omega35_gt_one hC
  obtain ⟨hM0, hP2, -, -⟩ := core_facts hCR hr
  have ho4b : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := by
    rw [omega4_yf F]; field_simp [H.p41.ne']
  have ho4M := l1d_o4M ha H.p41 H.p42 hC.2.1 ho4b hM0 hP2
  have hdlM := dl_le_BM F hCR.1
  have hdl : omega4 x * delta012 x ≤ B025 x := by
    have hB : 0 < B025 x := hv.2.1
    have := mul_le_mul_of_nonneg_left hdlM hC.2.1.le
    linarith [mul_le_mul_of_nonneg_left ho4M hB.le]
  have hM := (v126_pos_of_ob1 F hCR.1).2.2.1
  rw [h126_eq F hM.ne' 5] at h5
  have hmu := mu_le_o3 F hCR.1 hC ha hd hR
  exact fdl_pure ho5 H.p52 H.p50 hv.2.1 h35 h1a h1b (o5f F) (by linarith) hmu hdl

/-- Theorem B with the bracket `A (e - 1) + f δ < d B` instead of `e ≤ 1`. -/
theorem n6_v025_neg_of_T {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hT : A025 x * (Yf x 5 1 - 1) + Yf x 5 2 * delta012 x < Yf x 5 0 * B025 x) : ⟪F.N 6, V025 x⟫ < 0 := by
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have h60 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have ev65 := fac_eval_Yf F 6 5
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at ev65
  have hS := thmB_T (A := A025 x) (B := B025 x) (dl := delta012 x) (k := -F.f 6 (x 1))
    (u0 := F.f 6 (x 0) - F.f 6 (x 1)) (u6 := F.f 6 (x 6) - F.f 6 (x 1)) (by linarith) H.p52
    (by linear_combination -ev65) (o5f F) hT
  rw [n6_v025_eq]
  have := mul_pos H.p52 hS
  linarith

/-- Prop. 2.2 at `h01 = h12 = 0`: `γ < 0 ∧ h126(5) < 1 ⇒ (o5 + 1) A (e - 1) < d B`. -/
theorem t2_h0 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h01 : Gm x 0 1 = 0) (h12 : Gm x 1 2 = 0) (hg : ⟪x 6 - x 1, V025 x⟫ < 0) (h5 : h126 x 5 < 1) :
    (o5_of x + 1) * A025 x * (Yf x 5 1 - 1) < Yf x 5 0 * B025 x := by
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have hC := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  obtain ⟨-, g1, g2, -, -, -, -⟩ := gram_facts F hCR.1
  have hv := v012_pos_of_ob1 F hCR.1
  have ho5 : 0 < o5_of x := by rw [o5_of_eq F]; exact hC.2.2.1
  have hM := (v126_pos_of_ob1 F hCR.1).2.2.1
  have hmu : mu126 x * Gm x 2 2 = -Gm x 0 2 := by
    have e : mu126 x * M00_126 x = A126 x * (-Gm x 0 1) + B126 x * (-Gm x 0 2) := by
      unfold mu126; exact div_mul_cancel₀ _ hM.ne'
    unfold M00_126 A126 B126 at e
    rw [h01, h12] at e
    have e2 : Gm x 1 1 * (mu126 x * Gm x 2 2) = Gm x 1 1 * (-Gm x 0 2) := by linear_combination e
    exact mul_left_cancel₀ g1.ne' e2
  rw [h126_eq F hM.ne' 5] at h5
  have h5' : (Yf x 5 1 + Yf x 5 2 - 1) * Gm x 2 2 < Yf x 5 0 * (-Gm x 0 2) := by
    have q := mul_lt_mul_of_pos_right h5 g2
    have : Yf x 5 0 * mu126 x * Gm x 2 2 = Yf x 5 0 * (-Gm x 0 2) := by rw [mul_assoc, hmu]
    linarith
  have key : ⟪x 6 - x 1, V025 x⟫ = Yf x 5 2 *
      ((A025 x * o5_of x + (-Gm x 0 2)) * (-Gm x 0 2) - (A025 x + B025 x) * Gm x 2 2) := by
    rw [gamma_eq x]; unfold delta012; rw [h12]; ring
  rw [key] at hg
  have hb := neg_of_mul_neg_right hg H.p52.le
  have hg3 : A025 x * (-Gm x 0 2) * o5_of x < (A025 x + B025 x) * Gm x 2 2 := by
    nlinarith [sq_nonneg (Gm x 0 2)]
  exact t2_h0_pure hv.1 H.p50 ho5 g2 hg3 h5' (o5f F)

/-- Prop. 2.3 at `h02 = h12 = 0`: `h126(5) < 1 ⇒ A (e - 1) + f δ < d B` (`δ = 0`). -/
theorem t3_h02 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h02 : Gm x 0 2 = 0) (h12 : Gm x 1 2 = 0) (h5 : h126 x 5 < 1) :
    A025 x * (Yf x 5 1 - 1) + Yf x 5 2 * delta012 x < Yf x 5 0 * B025 x := by
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  obtain ⟨-, g1, g2, g01, -, -, -⟩ := gram_facts F hCR.1
  have hv := v012_pos_of_ob1 F hCR.1
  have hM := (v126_pos_of_ob1 F hCR.1).2.2.1
  have hmu : mu126 x * Gm x 1 1 = -Gm x 0 1 := by
    have e : mu126 x * M00_126 x = A126 x * (-Gm x 0 1) + B126 x * (-Gm x 0 2) := by
      unfold mu126; exact div_mul_cancel₀ _ hM.ne'
    unfold M00_126 A126 B126 at e
    rw [h02, h12] at e
    have e2 : Gm x 2 2 * (mu126 x * Gm x 1 1) = Gm x 2 2 * (-Gm x 0 1) := by linear_combination e
    exact mul_left_cancel₀ g2.ne' e2
  rw [h126_eq F hM.ne' 5] at h5
  have hdl : delta012 x = 0 := by unfold delta012; rw [h02, h12]; ring
  rw [hdl, mul_zero, add_zero]
  exact t3_h02_pure H.p52 (by unfold A025; ring) (by unfold B025; ring) g1 (by linarith)
    (by have := hv.2.2.1; nlinarith) H.p50 (by linarith) hmu

/-! ### Assembly -/

/-- **The remainder after A593**: `(o5 + 1) A (e - 1) < d B` on `c < 1 ∧ γ < 0 ∧ h126(5) < 1 ∧ e > 1`
(proved at `h01 = h12 = 0` by `rem593_of_h01_h12`). -/
def Rem593 (x : Fin 7 → ℝ³) : Prop :=
  Yf x 4 2 < 1 → ⟪x 6 - x 1, V025 x⟫ < 0 → h126 x 5 < 1 → 1 < Yf x 5 1 →
    (o5_of x + 1) * A025 x * (Yf x 5 1 - 1) < Yf x 5 0 * B025 x

theorem rem593_of_h01_h12 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h01 : Gm x 0 1 = 0) (h12 : Gm x 1 2 = 0) : Rem593 x :=
  fun _ hg h5 _ => t2_h0 hCR h01 h12 hg h5

theorem rem590Rest_of {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x) (hG : RegionA583 x)
    (hn3 : ⟪F.N 3, V126 x⟫ < 0) (hn4 : 0 < ⟪F.N 4, V126 x⟫) (h5 : h126 x 5 < 1)
    (hRem : Rem593 x) : Rem590Rest x F := by
  intro hc hg he h6
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have hC := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  have ho5 : 0 < o5_of x := by rw [o5_of_eq F]; exact hC.2.2.1
  have hv := v012_pos_of_ob1 F hCR.1
  have hT := combine_pure ho5 (mul_pos H.p50 hv.2.1) (hRem hc hg h5 he) (fdl_geom hCR ha hd hR hG hn3 hn4 h5)
  exact absurd h6 (not_le.2 (n6_v025_neg_of_T hCR hT))

/-- At `h02 = h12 = 0` the guard of `Rem590Rest` is never met. -/
theorem rem590Rest_of_h02_h12 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h02 : Gm x 0 2 = 0) (h12 : Gm x 1 2 = 0) (h5 : h126 x 5 < 1) : Rem590Rest x F :=
  fun _ _ _ h6 => absurd h6 (not_le.2 (n6_v025_neg_of_T hCR (t3_h02 hCR h02 h12 h5)))

/-- `R13` is empty on `CoreRestDomain`, with only the remainder `Rem593`. -/
theorem r13_false4 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x) (hG : RegionA583 x) (hRem : Rem593 x)
    (hR13 : R13 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 5)) : False :=
  r13_false''' hCR ha hd hR hG
    (rem590Rest_of hCR ha hd hR hG hR13.2.1 hR13.2.2.1 hR13.2.2.2.2.2 hRem) hR13

/-- `R14` via the mirror. -/
theorem r14_false4 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf (x ∘ pi24) 4 0 ≤ 1) (hd : Yf (x ∘ pi24) 5 0 ≤ 1) (hR : HoleRows (x ∘ pi24))
    (hG : RegionA583 (x ∘ pi24)) (hRem : Rem593 (x ∘ pi24))
    (hR14 : R14 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 4)) : False := by
  have hCR' := Minimality.G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have hn3 : ⟪(sym24 F).N 3, V126 (x ∘ pi24)⟫ < 0 := by
    rw [Minimality.MirrorSym.lc126_atoms]; exact hR14.2.1
  have hn4 : 0 < ⟪(sym24 F).N 4, V126 (x ∘ pi24)⟫ := by
    rw [Minimality.MirrorSym.lc126_atoms]; exact hR14.1
  have h5 : h126 (x ∘ pi24) 5 < 1 := by
    rw [Minimality.MirrorSym.h126_mirror x 5]; exact hR14.2.2.2.2.2
  exact r14_false''' hCR ha hd hR hG (rem590Rest_of hCR' ha hd hR hG hn3 hn4 h5 hRem) hR14


/-! ### The `K` route (no `γ`, no `(o5 + 1) A (e - 1) < d B`) -/

/-- On `e > 1`, `h126(5) < 1` and `o5 (μ A - B) + (μ + 1) δ ≤ A + B` give `A (e - 1) + f δ < d B`. -/
theorem kred_pure {A B d e f dl mu o4 o5 : ℝ} (ho5 : 0 < o5) (hd : 0 < d) (hB : 0 < B) (he : 1 < e)
    (hfo5 : f * o5 = d + e - 1) (h5 : e + f - 1 < d * mu) (h45 : 1 < o4 * o5) (hdl : o4 * dl ≤ B)
    (hK : o5 * (mu * A - B) + (mu + 1) * dl ≤ A + B) : A * (e - 1) + f * dl < d * B := by
  have ho51 : 0 < o5 + 1 := by linarith
  have k1 : (o5 + 1) * (e - 1) < d * (o5 * mu - 1) := by
    have := mul_lt_mul_of_pos_left h5 ho5
    have h' : o5 * f = d + e - 1 := by rw [mul_comm]; exact hfo5
    linarith
  have key : o5 * (o5 + 1) * (A * (e - 1) + f * dl) = (o5 + 1) * (e - 1) * (o5 * A + dl) + (o5 + 1) * d * dl := by
    linear_combination (o5 + 1) * dl * hfo5
  have hpos : 0 < o5 * (o5 + 1) := mul_pos ho5 ho51
  suffices h : o5 * (o5 + 1) * (A * (e - 1) + f * dl) < o5 * (o5 + 1) * (d * B) from
    lt_of_mul_lt_mul_left h hpos.le
  rw [key]
  rcases le_or_gt (o5 * A + dl) 0 with hU | hU
  · have t1 : (o5 + 1) * (e - 1) * (o5 * A + dl) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ho51.le (by linarith)) hU
    have t2 : dl < o5 * B := by
      rcases le_or_gt dl 0 with h0 | h0
      · nlinarith [mul_pos ho5 hB]
      · have : dl < o4 * o5 * dl := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hdl ho5.le]
    have t3 : (o5 + 1) * d * dl < (o5 + 1) * d * (o5 * B) := mul_lt_mul_of_pos_left t2 (mul_pos ho51 hd)
    have t4 : (o5 + 1) * d * (o5 * B) = o5 * (o5 + 1) * (d * B) := by ring
    linarith
  · have t1 : (o5 + 1) * (e - 1) * (o5 * A + dl) < d * (o5 * mu - 1) * (o5 * A + dl) :=
      mul_lt_mul_of_pos_right k1 hU
    have t2 : d * (o5 * mu - 1) * (o5 * A + dl) + (o5 + 1) * d * dl =
        d * o5 * (o5 * (mu * A - B) + (mu + 1) * dl - A - B) + o5 * (o5 + 1) * (d * B) := by ring
    have t3 : d * o5 * (o5 * (mu * A - B) + (mu + 1) * dl - A - B) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hd ho5).le (by linarith)
    linarith

/-- `o4 δ ≤ B` on the region (`A591.n8_v025_neg`'s step). -/
theorem o4dl_le {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (ha : Yf x 4 0 ≤ 1)
    (hr : Yf x 3 2 ≤ 1) : omega4 x * delta012 x ≤ B025 x := by
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have hC := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  have hv := v012_pos_of_ob1 F hCR.1
  obtain ⟨hM0, hP2, -, -⟩ := core_facts hCR hr
  have ho4b : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := by
    rw [omega4_yf F]; field_simp [H.p41.ne']
  have ho4M := l1d_o4M ha H.p41 H.p42 hC.2.1 ho4b hM0 hP2
  have hdlM := dl_le_BM F hCR.1
  have hB : 0 < B025 x := hv.2.1
  have := mul_le_mul_of_nonneg_left hdlM hC.2.1.le
  linarith [mul_le_mul_of_nonneg_left ho4M hB.le]

/-- **The `K` remainder** (SAMPLED: `K / (A + B) ≤ -0.80` on every exact in-region point of a591t / a593t):
`o5 (μ126 A - B) + (μ126 + 1) δ ≤ A + B` on `c < 1 ∧ γ < 0 ∧ e > 1`. -/
def Rem593K (x : Fin 7 → ℝ³) : Prop :=
  Yf x 4 2 < 1 → ⟪x 6 - x 1, V025 x⟫ < 0 → 1 < Yf x 5 1 →
    o5_of x * (mu126 x * A025 x - B025 x) + (mu126 x + 1) * delta012 x ≤ A025 x + B025 x

theorem rem590Rest_of_K {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hr : Yf x 3 2 ≤ 1) (h5 : h126 x 5 < 1) (hK : Rem593K x) : Rem590Rest x F := by
  intro hc hg he h6
  have H : Facts (Yf x) s t := facts_of_fac F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
  have hC := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  have ho5 : 0 < o5_of x := by rw [o5_of_eq F]; exact hC.2.2.1
  have h45 : 1 < omega4 x * o5_of x := by
    rw [o5_of_eq F]; exact Minimality.ChainTails3.omega45_gt_one hC
  have hv := v012_pos_of_ob1 F hCR.1
  have hM := (v126_pos_of_ob1 F hCR.1).2.2.1
  rw [h126_eq F hM.ne' 5] at h5
  have hT := kred_pure ho5 H.p50 hv.2.1 he (o5f F) (by linarith) h45 (o4dl_le hCR ha hr) (hK hc hg he)
  exact absurd h6 (not_le.2 (n6_v025_neg_of_T hCR hT))

theorem r13_false5 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf x 4 0 ≤ 1) (hd : Yf x 5 0 ≤ 1) (hR : HoleRows x) (hG : RegionA583 x) (hK : Rem593K x)
    (hR13 : R13 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 5)) : False :=
  r13_false''' hCR ha hd hR hG (rem590Rest_of_K hCR ha hG.2.1 hR13.2.2.2.2.2 hK) hR13

theorem r14_false5 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (ha : Yf (x ∘ pi24) 4 0 ≤ 1) (hd : Yf (x ∘ pi24) 5 0 ≤ 1) (hR : HoleRows (x ∘ pi24))
    (hG : RegionA583 (x ∘ pi24)) (hK : Rem593K (x ∘ pi24))
    (hR14 : R14 ⟪F.N 2, V126 x⟫ ⟪F.N 3, V126 x⟫ ⟪F.N 4, V126 x⟫ ⟪F.N 6, V126 x⟫ ⟪F.N 8, V126 x⟫
      (h126 x 4)) : False := by
  have hCR' := Minimality.G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have h5 : h126 (x ∘ pi24) 5 < 1 := by
    rw [Minimality.MirrorSym.h126_mirror x 5]; exact hR14.2.2.2.2.2
  exact r14_false''' hCR ha hd hR hG (rem590Rest_of_K hCR' ha hG.2.1 h5 hK) hR14

end Minimality.A593
