module

public import Minimality.G13NoAlt
public import Minimality.HeadAltitude

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13Final: Carbon A372 (`r > c` on `b1`, slivers empty, `G13NoTwoMax5Hyp`)
-/

namespace Minimality.G13FinalProof

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails6 Minimality.ChainTails13
  Minimality.ViewA Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.W7Circle
  Minimality.G13Generic Minimality.G13Kill Minimality.G13Assembly2 Minimality.G13Tie Minimality.G13Q
  Minimality.RimCell Minimality.Circle012Lex Minimality.RimBridge24 Minimality.RimBridge Minimality.ViewP
  Minimality.EdgeOrient24 Minimality.G13TieProof Minimality.G13TieCProof Minimality.G13NoAlt
  Minimality.G13CornerProof Minimality.HeadAltitude Minimality.T24.ResidueRows

variable {x : Fin 7 → ℝ³}

/-! ### 1. Claim 1a (all `b1` points, no `Fail`/`Tie` needed): `h3 < 1 ∧ h3 < h4` -/

theorem h3h34_core (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hb : G13b1 x F) : h012 x 3 < 1 ∧ h012 x 3 < h012 x 4 := by
  have hch := chamber24_of_hole hCR
  have hCR' := hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have B := base_of_ob1 F hO
  have hMne := B.hMpos.ne'
  have hbq : Yf x 4 1 ≤ Yf x 3 1 := by
    have := hch.noCell.1.2.2.2.1
    have hq := hch.cham.qb
    simp only [Minimality.NoCell24.cfgY, Minimality.NoCell24.Cfg.q] at this
    simp only [Yf]; linarith
  have hN8le : ⟪F.N 8, V012 x⟫ ≤ 0 := by
    by_contra h; push Not at h
    exact hR (case1_gen F hCR' hb one_pos (Or.inl h))
  have hr : 0 < Yf x 3 2 := x6_pos' F 3 (by simp)
  have hf5 : 0 < Yf x 5 2 := x6_pos' F 5 (by simp)
  have ev1 : ∀ᶠ τ : ℝ in Filter.atTop, 0 < ⟪x 3 - x 2, v1t F τ⟫ := by
    have := aff_pos (a := ⟪x 3 - x 2, x 2 - x 0⟫) (b := (Yf x 3 2 - Yf x 2 2) * (-F.f 0 (x 6)))
      (Or.inl (mul_pos (by rw [B.hY22]; linarith) B.hK0))
    filter_upwards [this] with τ hτ
    rw [inner_v1t F τ 2 3]; exact hτ
  have ev2 : ∀ᶠ τ : ℝ in Filter.atTop, 0 < ⟪x 5 - x 2, v1t F τ⟫ := by
    have := aff_pos (a := ⟪x 5 - x 2, x 2 - x 0⟫) (b := (Yf x 5 2 - Yf x 2 2) * (-F.f 0 (x 6)))
      (Or.inl (mul_pos (by rw [B.hY22]; linarith) B.hK0))
    filter_upwards [this] with τ hτ
    rw [inner_v1t F τ 2 5]; exact hτ
  have ev3 : ∀ᶠ τ : ℝ in Filter.atTop, Yf x 4 2 < Yf x 3 2 → 0 < ⟪x 3 - x 4, v1t F τ⟫ := by
    by_cases hcr : Yf x 4 2 < Yf x 3 2
    · have := aff_pos (a := ⟪x 3 - x 4, x 2 - x 0⟫) (b := (Yf x 3 2 - Yf x 4 2) * (-F.f 0 (x 6)))
        (Or.inl (mul_pos (by linarith) B.hK0))
      filter_upwards [this] with τ hτ _
      rw [inner_v1t F τ 4 3]; exact hτ
    · exact Filter.Eventually.of_forall (fun τ h => absurd h hcr)
  have key : ∀ τ : ℝ, 0 < τ →
      LexPos3 (-⟪F.N 8, V012 x⟫) (-⟪F.N 8, v1t F τ⟫) (-⟪F.N 8, v2t F τ⟫) →
      0 < ⟪x 3 - x 2, v1t F τ⟫ → 0 < ⟪x 5 - x 2, v1t F τ⟫ →
      (Yf x 4 2 < Yf x 3 2 → 0 < ⟪x 3 - x 4, v1t F τ⟫) → (h012 x 3 < 1 ∧ h012 x 3 < h012 x 4) := by
    intro τ hτ hN8 h1 h2 h3
    rcases stepB_claims F hCR' hb hτ hN8 h1 h2 h3 with h | ⟨hh32, hh34⟩
    · exact absurd h hR
    · exact ⟨hh32, hh34⟩
  rcases hN8le.lt_or_eq with h | h
  · obtain ⟨τ, ⟨h1, h2, h3⟩, hτ⟩ :=
      ((ev1.and (ev2.and ev3)).and (Filter.eventually_gt_atTop 0)).exists
    exact key τ hτ (Or.inl (neg_pos.2 h)) h1 h2 h3
  · -- `N8.V012 = 0`: decided at level 1
    by_cases hp : 0 < ⟪F.N 8, -F.N 0⟫ ∨ (⟪F.N 8, -F.N 0⟫ = 0 ∧ 0 < ⟪F.N 8, x 2 - x 0⟫)
    · exfalso
      obtain ⟨τ, hτ1, hτ⟩ := ((aff_pos (a := ⟪F.N 8, x 2 - x 0⟫) (b := ⟪F.N 8, -F.N 0⟫) hp).and
        (Filter.eventually_gt_atTop 0)).exists
      exact hR (case1_gen F hCR' hb hτ (Or.inr ⟨h, Or.inl (by rw [n8_v1t]; exact hτ1)⟩))
    by_cases hn : ⟪F.N 8, -F.N 0⟫ < 0 ∨ (⟪F.N 8, -F.N 0⟫ = 0 ∧ ⟪F.N 8, x 2 - x 0⟫ < 0)
    · obtain ⟨τ, ⟨h0, h1, h2, h3⟩, hτ⟩ :=
        (((aff_neg (a := ⟪F.N 8, x 2 - x 0⟫) (b := ⟪F.N 8, -F.N 0⟫) hn).and
          (ev1.and (ev2.and ev3))).and (Filter.eventually_gt_atTop 0)).exists
      exact key τ hτ (Or.inr ⟨by rw [h]; simp, Or.inl (by rw [n8_v1t]; linarith)⟩) h1 h2 h3
    · exfalso
      have hz : ⟪F.N 8, -F.N 0⟫ = 0 ∧ ⟪F.N 8, x 2 - x 0⟫ = 0 := by
        rcases lt_trichotomy ⟪F.N 8, -F.N 0⟫ 0 with hβ | hβ | hβ
        · exact absurd (Or.inl hβ) hn
        · rcases lt_trichotomy ⟪F.N 8, x 2 - x 0⟫ 0 with hα | hα | hα
          · exact absurd (Or.inr ⟨hβ, hα⟩) hn
          · exact ⟨hβ, hα⟩
          · exact absurd (Or.inr ⟨hβ, hα⟩) hp
        · exact absurd (Or.inl hβ) hp
      have hinj := Minimality.H24.SAT.inj_of_fac F
      have hN0ne : F.N 0 ≠ 0 := fun h0 => by
        have := B.hN0sq; rw [h0] at this; simp at this
      have hdet : Minimality.det3 (V012 x) (x 2 - x 0) (-F.N 0) ≠ 0 := by
        refine det3_ne_of_orth _ _ _ B.hVne (sub_ne_zero.mpr (hinj.ne (by decide)))
          (neg_ne_zero.mpr hN0ne) ?_ ?_ ?_
        · rw [real_inner_comm, inner_diff_h hMne, B.hh2, B.hh0]; ring
        · rw [inner_neg_right, real_inner_comm, B.hf0, neg_zero]
        · rw [inner_neg_right, real_inner_comm, B.hP0, neg_zero]
      exact n8_ne F (zv_zero hdet h hz.2 hz.1)

/-! ### 2. Claim 1b (THEOREM-R-GT-C), pure and frame -/

/-- **THEOREM-R-GT-C, pure.** `h3 < 1`, `h3 < h4`, `D = c (h3 - 1) - r (h4 - 1) > 0` give `h4 < 1`, `c < r`. -/
theorem r_gt_c_pure {c r h3 h4 : ℝ} (hc : 0 < c) (hr : 0 < r) (h31 : h3 < 1) (h34 : h3 < h4)
    (hD : 0 < c * (h3 - 1) - r * (h4 - 1)) : h4 < 1 ∧ c < r := by
  have h4lt : h4 < 1 := by
    by_contra h; push Not at h
    nlinarith [mul_pos hc (sub_pos.mpr h31), mul_nonneg hr.le (sub_nonneg.mpr h)]
  refine ⟨h4lt, ?_⟩
  by_contra h; push Not at h
  nlinarith [mul_pos hc (sub_pos.mpr h34), mul_nonneg (sub_nonneg.mpr h) (sub_pos.mpr h4lt).le]

/-- Frame form: on `b1` (and `¬ IsRupert`), `h4 < 1` and `c < r`. -/
theorem r_gt_c_of_b1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hb : G13b1 x F) :
    h012 x 4 < 1 ∧ Yf x 4 2 < Yf x 3 2 := by
  obtain ⟨h31, h34⟩ := h3h34_core F hCR hR hb
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have hMne : M22_012 x ≠ 0 := by
    obtain ⟨_, _, hM22, _⟩ := v012_pos_of_ob1 F hO
    rw [M22_012_eq]; exact hM22.ne'
  have hid := (a341_id_h34 F ht hx3).2
  have hh3 := h012_eq F hMne 3
  have hh4 := h012_eq F hMne 4
  have hc := x6_pos' F 4 (by simp)
  have hr := x6_pos' F 3 (by simp)
  have hD : 0 < Yf x 4 2 * (h012 x 3 - 1) - Yf x 3 2 * (h012 x 4 - 1) := by
    have : Yf x 4 2 * (h012 x 3 - 1) - Yf x 3 2 * (h012 x 4 - 1) =
        Yf x 4 2 * (Yf x 3 0 + Yf x 3 1 - 1) - Yf x 3 2 * (Yf x 4 0 + Yf x 4 1 - 1) := by
      rw [hh3, hh4]; ring
    rw [this]; exact hid
  exact r_gt_c_pure hc hr h31 h34 hD

/-! ### 3. The slivers are empty -/

theorem g13WeakNoAltSliver_proof : G13WeakNoAltSliver := by
  intro x F s t hh hb _ hrc _ _
  have hR : ¬ IsRupert (univ.image x) := fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)
  exact absurd (r_gt_c_of_b1 F hh.1 hR hb).2 (not_lt.mpr hrc.le)

theorem g13WeakNoAltSliver'_proof : G13WeakNoAltSliver' := by
  intro x F s t hh hb _ hrc _ _
  have hR : ¬ IsRupert (univ.image x) := fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)
  have hCRm := coreRest_mirror hh.1 hR
  have hR' : ¬ IsRupert (univ.image (x ∘ pi24)) := fun h => hR (isRupert_of_comp_pi24 h)
  exact absurd (r_gt_c_of_b1 (sym24 F) hCRm hR' hb).2 (not_lt.mpr hrc.le)

/-! ### 4. NoTwoMax5 -/

/-- Case I of A371 sec. 1 without the hypothesis `W3 ≤ W2` (needs `c ≤ r`). -/
theorem caseI_pure {a b c d e f p q r s t o4 o5 W0 W2 W6 : ℝ}
    (ht : 0 < t) (hb : 0 < b) (hc0 : 0 < c) (hf : 0 < f) (ho4 : 0 < o4)
    (e4 : a + c - o4 * b = 1) (e5 : d + e - o5 * f = 1)
    (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (l046_5 : d + f - o4 * e < 1) (l025_4 : a + b - o5 * c < 1)
    (hrc : c ≤ r) (hF2 : W0 < W2) (hu : 0 < o4 * W0 + W2) :
    ¬ (p * W0 + q * W2 + r * W6 ≤ a * W0 + b * W2 + c * W6 ∧ W0 ≤ a * W0 + b * W2 + c * W6) := by
  rintro ⟨h34, h04⟩
  have hbf := ce_gt_bf_pure hb hc0 hf ho4 e4 e5 l046_5 l025_4
  have hD0 : 0 < c * (d + e - 1) - f * (a + b - 1) := by
    have : c * (d + e - 1) - f * (a + b - 1) = f * (o5 * c - (a + b - 1)) := by
      have : d + e - 1 = o5 * f := by linarith
      rw [this]; ring
    rw [this]; exact mul_pos hf (by linarith)
  have hD1 : 0 < o4 * e - d - f + 1 := by linarith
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

/-- **A372 conjunct 2, pure.** -/
theorem twoMax_pure {d e f p q r o4 W0 W2 W6 : ℝ} (hf : 0 < f) (ho4 : 0 < o4) (hfr : f ≤ r)
    (hΔ : 0 < d * r - p * f)
    (hS : o4 * (f * (q - 1) - r * (e - 1)) + (d * r - p * f) ≤ 0)
    (hF2 : W0 < W2) (hu : 0 < o4 * W0 + W2)
    (h52 : d * W0 + e * W2 + f * W6 ≤ W2)
    (h53 : d * W0 + e * W2 + f * W6 ≤ p * W0 + q * W2 + r * W6) : False := by
  have hK : f * (q - 1) - r * (e - 1) < 0 := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg ho4.le h]
  have hQ : 0 ≤ (r - f) * (W2 - (d * W0 + e * W2 + f * W6)) +
      f * ((p * W0 + q * W2 + r * W6) - (d * W0 + e * W2 + f * W6)) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hfr) (by linarith)) (mul_nonneg hf.le (by linarith))
  have hid : (r - f) * (W2 - (d * W0 + e * W2 + f * W6)) +
      f * ((p * W0 + q * W2 + r * W6) - (d * W0 + e * W2 + f * W6)) =
      (f * (q - 1) - r * (e - 1)) * W2 - (d * r - p * f) * W0 := by ring
  rw [hid] at hQ
  rcases le_total 0 W0 with hW0 | hW0
  · nlinarith [mul_neg_of_neg_of_pos hK (lt_of_le_of_lt hW0 hF2), mul_nonneg hΔ.le hW0]
  · have hid2 : (f * (q - 1) - r * (e - 1)) * W2 - (d * r - p * f) * W0 =
        (f * (q - 1) - r * (e - 1)) * (o4 * W0 + W2) -
          (o4 * (f * (q - 1) - r * (e - 1)) + (d * r - p * f)) * W0 := by ring
    rw [hid2] at hQ
    nlinarith [mul_neg_of_neg_of_pos hK hu, mul_nonneg (neg_nonneg.mpr hS) (neg_nonneg.mpr hW0)]

/-! ### 5. Frame forms -/

theorem viewA_basic (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : G13b1 x F) :
    ⟪x 0 - x 1, uViewA x⟫ < ⟪x 2 - x 1, uViewA x⟫ ∧
      0 < omega4 x * ⟪x 0 - x 1, uViewA x⟫ + ⟪x 2 - x 1, uViewA x⟫ := by
  have hch := chamber24_of_hole hCR
  have hcR := hch.cham
  have hF2 := g13F2_of_b1 F hb.1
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
  refine ⟨?_, hu⟩
  have : ⟪x 0 - x 2, uViewA x⟫ = ⟪x 0 - x 1, uViewA x⟫ - ⟪x 2 - x 1, uViewA x⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have h2 : ⟪x 0 - x 2, uViewA x⟫ < 0 := hF2
  linarith

theorem zA_le_iff (x : Fin 7 → ℝ³) (i j : Fin 7) :
    zA x i ≤ zA x j ↔ ⟪x i - x 1, uViewA x⟫ ≤ ⟪x j - x 1, uViewA x⟫ := by
  unfold zA; rw [inner_sub_left, inner_sub_left]; constructor <;> intro h <;> linarith

/-- Conjunct 1 core: with `c ≤ r`, `¬ (zA3 ≤ zA4 ∧ zA0 ≤ zA4)`. -/
theorem noAlt34_of_b1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : G13b1 x F) (hrc : Yf x 4 2 ≤ Yf x 3 2) :
    ¬ (zA x 3 ≤ zA x 4 ∧ zA x 0 ≤ zA x 4) := by
  obtain ⟨hF2', hu⟩ := viewA_basic F hCR hb
  have hch := chamber24_of_hole hCR
  have hcR := hch.cham
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have hp : Yf x 3 0 = 1 + s * (Yf x 4 0 - 1) + t * (Yf x 5 0 - 1) := by linarith [hcR.qa]
  rintro ⟨h1, h2⟩
  have g2 := (zA_le_iff x 3 4).mp h1
  have g3 := (zA_le_iff x 0 4).mp h2
  rw [wexp F 3, wexp F 4] at g2
  rw [wexp F 4] at g3
  exact caseI_pure (a := Yf x 4 0) (b := Yf x 4 1) (c := Yf x 4 2) (d := Yf x 5 0)
    (e := Yf x 5 1) (f := Yf x 5 2) (p := Yf x 3 0) (q := Yf x 3 1) (r := Yf x 3 2) (s := s)
    (t := t) (o4 := omega4 x) (o5 := omega5 x) (W0 := ⟪x 0 - x 1, uViewA x⟫)
    (W2 := ⟪x 2 - x 1, uViewA x⟫) (W6 := ⟪x 6 - x 1, uViewA x⟫) ht hcR.pb4 hcR.pc4 hcR.pc5
    hcR.po4 hcR.e4 hcR.e5 hp hcR.qb hcR.qc hcR.l046_5 hcR.l025_4 hrc hF2' hu ⟨g2, g3⟩

theorem noTwoMax1_of_b1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hb : G13b1 x F) :
    ¬ LPA x (x 4 - x 0) ∨ ¬ LPA x (x 4 - x 3) := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨l0, l3⟩ := hcon
  have hrc := (r_gt_c_of_b1 F hCR hR hb).2.le
  refine noAlt34_of_b1 F hCR hb hrc ⟨?_, ?_⟩
  · have := LPv_nonneg l3
    unfold zA; rw [inner_sub_left] at this; linarith
  · have := LPv_nonneg l0
    unfold zA; rw [inner_sub_left] at this; linarith

theorem noTwoMax2_of_b1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : G13b1 x F) (hN6 : LPA x (-F.N 6)) :
    ¬ LPA x (x 2 - x 5) ∨ ¬ LPA x (x 3 - x 5) := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨l25, l35⟩ := hcon
  obtain ⟨hF2', hu⟩ := viewA_basic F hCR hb
  have hch := chamber24_of_hole hCR
  have hcR := hch.cham
  have hfr := hfr_of_core hch
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have hΔ : 0 < Yf x 5 0 * Yf x 3 2 - Yf x 5 2 * Yf x 3 0 :=
    (scales_pos (facts_of_fac F hs ht hx3)).2.2.2.2.1
  have hk : 0 < -F.f 6 (x 1) := neg_pos.mpr (F.neg 6 1 (by decide))
  have hN6' : ⟪F.N 6, uViewA x⟫ ≤ 0 := by
    have := LPv_nonneg hN6
    rwa [inner_neg_left, neg_nonneg] at this
  have hN6eq : ⟪F.N 6, uViewA x⟫ = facPhi F 6 (omega4 x) 1 0 := by
    have hu' : uViewA x = omega4 x • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by
      simp [uViewA]
    rw [hu']; exact inner_N_frame F 6 (omega4 x) 1 0
  have hphi := facPhi6 F (omega4 x) 1 0
  have h1 : (-F.f 6 (x 1)) *
      ((-Yf x 5 1 * Yf x 3 2 + Yf x 5 2 * Yf x 3 1 - Yf x 5 2 + Yf x 3 2) * omega4 x +
        (Yf x 5 0 * Yf x 3 2 - Yf x 5 2 * Yf x 3 0) * 1 +
        (-Yf x 5 0 * Yf x 3 1 + Yf x 5 0 + Yf x 5 1 * Yf x 3 0 - Yf x 3 0) * 0) ≤ 0 := by
    rw [← hphi, ← hN6eq]; exact mul_nonpos_of_nonneg_of_nonpos hΔ.le hN6'
  have hS : omega4 x * (Yf x 5 2 * (Yf x 3 1 - 1) - Yf x 3 2 * (Yf x 5 1 - 1)) +
      (Yf x 5 0 * Yf x 3 2 - Yf x 3 0 * Yf x 5 2) ≤ 0 := by
    by_contra hE; push Not at hE
    nlinarith [mul_pos hk hE]
  have g2 := (zA_le_iff x 5 2).mp (by
    have := LPv_nonneg l25
    unfold zA; rw [inner_sub_left] at this; linarith)
  have g3 := (zA_le_iff x 5 3).mp (by
    have := LPv_nonneg l35
    unfold zA; rw [inner_sub_left] at this; linarith)
  rw [wexp F 5] at g2 g3
  rw [wexp F 3] at g3
  exact twoMax_pure (d := Yf x 5 0) (e := Yf x 5 1) (f := Yf x 5 2) (p := Yf x 3 0)
    (q := Yf x 3 1) (r := Yf x 3 2) (o4 := omega4 x) (W0 := ⟪x 0 - x 1, uViewA x⟫)
    (W2 := ⟪x 2 - x 1, uViewA x⟫) (W6 := ⟪x 6 - x 1, uViewA x⟫) hcR.pc5 hcR.po4 hfr
    (by linarith) hS hF2' hu g2 g3

/-- **`G13NoTwoMax5Hyp` on every `b1` point** (`CoreRestDomain`, `¬ IsRupert`). -/
theorem g13NoTwoMax5_of_b1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hb : G13b1 x F) : G13NoTwoMax5Hyp x F := by
  intro hN6
  refine ⟨?_, noTwoMax2_of_b1 F hCR hb hN6⟩
  rcases noTwoMax1_of_b1 F hCR hR hb with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Weak NoAlt on every `b1` point. -/
theorem g13WeakNoAlt_of_b1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hb : G13b1 x F) : G13WeakNoAlt x := by
  have hc := g13TieC_core F hCR hR hb
  have hrc := (r_gt_c_of_b1 F hCR hR hb).2
  exact weakNoAlt_of_b1 hCR hb hc (Or.inr (fun h => absurd h.1 (not_lt.mpr hrc.le)))

theorem g13Props_of_b1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hR : ¬ IsRupert (univ.image x)) (hb : G13b1 x F) : G13Props x F :=
  ⟨g13WeakNoAlt_of_b1 F hCR hR hb, g13NoTwoMax5_of_b1 F hCR hR hb⟩

/-! ### 6. Assembly -/

theorem chainTailG13_leaf2_of_props6 (hL : G13TieB1L_open2) (hR : G13TieB1R_open2) :
    ChainTailG13_leaf2 := by
  refine chainTailG13_leaf2_of_props4 ?_ ?_ hL hR
  · intro x F s t hh hb _
    exact g13Props_of_b1 F hh.1 (fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)) hb
  · intro x F s t hh hb _
    have hR : ¬ IsRupert (univ.image x) := fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)
    exact g13Props_of_b1 (sym24 F) (coreRest_mirror hh.1 hR)
      (fun h => hR (isRupert_of_comp_pi24 h)) hb

end Minimality.G13FinalProof
