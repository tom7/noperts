module

public import Minimality.G13Generic
public import Minimality.G13Carbon

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Minimality.G13Kill

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.CircleViews2 Minimality.ChainTails14 Minimality.ChainTails15
  Minimality.ChainTails16 Minimality.EdgeOrient24 Minimality.ViewA Minimality.G13ViewA
  Minimality.G13ViewA2 Minimality.ChainTails12 Minimality.ChainTails13 Minimality.ChainTails3
  Minimality.G13Carbon Minimality.G13Generic Minimality.W7Circle

/-- **A361 master lemma** (pure real). -/
theorem no_h5_lt_h3_of_fr {a b c d e f s t r o5 h3 h4 h5 mu : ℝ}
    (hs : 0 < s) (hf : 0 < f) (hr : r = s * c + t * f) (hfr : f ≤ r)
    (he5 : d + e - o5 * f = 1) (hl : a + b - o5 * c < 1)
    (hh4 : h4 = a + b - c * mu) (hh5 : h5 = d + e - f * mu)
    (hL : h3 - 1 = s * (h4 - 1) + t * (h5 - 1)) :
    ¬ (h5 < 1 ∧ h5 < h3) := by
  rintro ⟨h51, h53⟩
  have k1 : s * (1 - h4) < (1 - t) * (1 - h5) := by nlinarith
  have k2 : (1 - t) * f ≤ s * c := by nlinarith
  have k3 : s * f * (1 - h4) < (1 - t) * f * (1 - h5) := by
    nlinarith [mul_lt_mul_of_pos_right k1 hf]
  have k4 : (1 - t) * f * (1 - h5) ≤ s * c * (1 - h5) :=
    mul_le_mul_of_nonneg_right k2 (by linarith)
  have hX : 0 < f * (1 - h4) - c * (1 - h5) := by
    have : f * (1 - h4) - c * (1 - h5) = f * (o5 * c - (a + b - 1)) := by
      rw [hh4, hh5]; linear_combination c * he5
    rw [this]; exact mul_pos hf (by linarith)
  nlinarith [mul_pos hs hX]

/-- Instantiation at the tree's heights. -/
theorem no_h5_lt_h3_at {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hMne : M22_012 x ≠ 0) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hch : Chamber24 x s t) (hfr : Yf x 5 2 ≤ Yf x 3 2) :
    ¬ (h012 x 5 < 1 ∧ h012 x 5 < h012 x 3) := by
  obtain ⟨_, h2, _⟩ := h012_026 F hMne
  have hL := h012_L F hMne hx3
  have hc := hch.cham
  rw [h2] at hL
  refine no_h5_lt_h3_of_fr (a := Yf x 4 0) (b := Yf x 4 1) (c := Yf x 4 2) (d := Yf x 5 0)
    (e := Yf x 5 1) (f := Yf x 5 2) (s := s) (t := t) (r := Yf x 3 2) (o5 := omega5 x)
    (mu := mu012 x) hc.ps hc.pc5 hc.qc hfr hc.e5 hc.l025_4
    (h012_eq F hMne 4) (h012_eq F hMne 5) (by linarith)

/-- A361 item 3. -/
theorem g13N8b1_of_core {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hCR : CoreRestDomain x F s t) : G13N8b1 x F := by
  intro hf4 hf7 hfail
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have hfr : Yf x 5 2 ≤ Yf x 3 2 := by
    have := hch.noCell.1.2.2.2.2.1
    have hq := hch.cham.qc
    simp only [Minimality.NoCell24.cfgY, Minimality.NoCell24.Cfg.r] at this
    simp only [Yf]; linarith
  have hMne : M22_012 x ≠ 0 := by
    obtain ⟨_, _, hM22, _⟩ := v012_pos_of_ob1 F hO
    rw [M22_012_eq]; exact hM22.ne'
  obtain ⟨_, h2, h6⟩ := h012_026 F hMne
  obtain ⟨_, _, _, hmu⟩ := v012_pos_of_ob1 F hO
  have hmu_nn : 0 ≤ mu012 x := by rw [mu012_eq]; exact hmu
  have hk := no_h5_lt_h3_at F hMne hx3 hch hfr
  rw [lc012Fail_iff] at hfail
  simp only at hfail
  rcases hfail with ⟨a1, a2, a3, a4, a5, _⟩ | ⟨a1, a2, _⟩ | ⟨a1, a2, _⟩ | ⟨_, _, _, _, a5, hq⟩ |
    ⟨a1, a2, _⟩ | ⟨a1, a2, _⟩ | ⟨_, _, _, _, a5, _⟩ | ⟨a1, a2, _⟩
  · exact a5
  · linarith
  · linarith
  · exfalso
    rcases hq with ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩
    · rw [h2, h6] at q4; linarith
    · rw [h2] at q1; exact hk ⟨q1, q2⟩
  · linarith
  · linarith
  · exact a5
  · linarith

private theorem x6_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : v = 3 ∨ v = 4 ∨ v = 5) :
    0 < Yf x v 2 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE v
  rw [show Yf x v 2 = oblX6 x v by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := v) (by rcases hv with rfl | rfl | rfl <;> decide)

private theorem x2_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : v = 3 ∨ v = 4 ∨ v = 5) :
    0 < Yf x v 1 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE v
  rw [show Yf x v 1 = oblX2 x v by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X2_pos (v := v) (by rcases hv with rfl | rfl | rfl <;> decide)

private theorem x0_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : v = 3 ∨ v = 4 ∨ v = 5) :
    0 < Yf x v 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE v
  rw [show Yf x v 0 = oblX0 x v by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := v) (by rcases hv with rfl | rfl | rfl <;> decide)

/-- A361 item 4. -/
theorem boxL1b_fail_false {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x) (hL1b : BoxL1b x F) (hnT : ¬ LC012Tie x F)
    (hF : LC012Fail x F) (hfr : Yf x 5 2 ≤ Yf x 3 2) (hch : Chamber24 x s t) : False := by
  obtain ⟨hL1, hnot⟩ := hL1b
  obtain ⟨_hA, _hB, hM22, hmu⟩ := v012_pos_of_ob1 F hO
  have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM22
  have hMne : M22_012 x ≠ 0 := hMpos.ne'
  have hmu_nn : 0 ≤ mu012 x := by rw [mu012_eq]; exact hmu
  obtain ⟨h0, h2, h6⟩ := h012_026 F hMne
  have hL := h012_L F hMne hx3
  have hpa := x0_pos F 4 (by simp)
  have hpb := ViewA.b4_pos F
  have hpc := x6_pos F 4 (by simp)
  have hpp := x0_pos F 3 (by simp)
  have hpq := x2_pos F 3 (by simp)
  have hpr := x6_pos F 3 (by simp)
  have hf := x6_pos F 5 (by simp)
  have hh3 := h012_eq F hMne 3
  have hh4 := h012_eq F hMne 4
  have hh5 := h012_eq F hMne 5
  -- Step 1: `h4 < 1`
  have h4lt : h012 x 4 < 1 := by
    by_cases hab : Yf x 4 0 + Yf x 4 1 ≤ 1
    · have hle : h012 x 4 ≤ 1 := by rw [hh4]; nlinarith [mul_nonneg hmu_nn hpc.le]
      refine lt_of_le_of_ne hle (fun heq => hnT ?_)
      rw [lc012Tie_iff x F]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨4, by simp, 2, by simp, by decide, by rw [heq, h2]⟩))))
    · have hpq1 : Yf x 3 0 + Yf x 3 1 ≤ 1 := by
        by_contra hh
        exact hnot ⟨by linarith, by linarith⟩
      have hh3le : h012 x 3 ≤ 1 := by rw [hh3]; nlinarith [mul_nonneg hmu_nn hpr.le]
      have hid := (a341_id_h34 F ht hx3).2
      by_contra hge
      push Not at hge
      have e : Yf x 4 2 * (h012 x 3 - 1) - Yf x 3 2 * (h012 x 4 - 1) =
          Yf x 4 2 * (Yf x 3 0 + Yf x 3 1 - 1) - Yf x 3 2 * (Yf x 4 0 + Yf x 4 1 - 1) := by
        rw [hh3, hh4]; ring
      nlinarith [mul_nonneg hpr.le (sub_nonneg.mpr hge), mul_nonneg hpc.le (sub_nonneg.mpr hh3le)]
  have hr1 : h012 x 3 < h012 x 6 → 1 < Yf x 3 2 := by
    intro h
    rw [hh3, h6] at h
    by_contra hr
    push Not at hr
    nlinarith [mul_nonneg hmu_nn (sub_nonneg.mpr hr)]
  have hc1 : h012 x 4 < h012 x 6 → 1 < Yf x 4 2 := by
    intro h
    rw [hh4, h6] at h
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hmu_nn (sub_nonneg.mpr hc)]
  have hN8 : ∀ h : h012 x 3 < h012 x 6 ∧ h012 x 4 < h012 x 6, ⟪F.N 8, V012 x⟫ < 0 := fun h =>
    a348_n8_neg F hO hC hL1 (hr1 h.1) (hc1 h.2)
  have hk := no_h5_lt_h3_at F hMne hx3 hch hfr
  rw [lc012Fail_iff x F] at hF
  rcases hF with h | h | h | h | h | h | h | h
  · exact False.elim (not_lt.mpr hL1.1 h.2.1)
  · exact False.elim (not_lt.mpr hL1.2 h.2.2.2.1)
  · exact False.elim (not_lt.mpr hL1.2 h.2.2.2.1)
  · exact False.elim (not_lt.mpr hL1.1 h.2.1)
  · obtain ⟨_, _, _, _, hN8p, hq⟩ := h
    rcases hq with q | q
    · linarith [q.2.2.2]
    · exact absurd (hN8 ⟨q.2.1, q.2.2.1⟩) (not_lt.mpr hN8p.le)
  · obtain ⟨_, _, _, _, hN8p, hq⟩ := h
    rcases hq with (g | g) | (g | g) | (g | g)
    · exact hk ⟨by linarith [g.2.2.2], g.1⟩
    · exact absurd (hN8 ⟨g.2.1, g.2.2.1⟩) (not_lt.mpr hN8p.le)
    · linarith [g.2.2.2]
    · exact hk ⟨by linarith [g.1], g.2.1⟩
    · linarith [g.2.2.2]
    · exact absurd (hN8 ⟨g.2.1, g.2.2.1⟩) (not_lt.mpr hN8p.le)
  · exact False.elim (not_lt.mpr hL1.1 h.2.1)
  · exact False.elim (not_lt.mpr hL1.2 h.2.2.2.1)
/-- A361 item 4 from `CoreRestDomain`. -/
theorem boxL1b_fail_false_of_core {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hL1b : BoxL1b x F) (hnT : ¬ LC012Tie x F)
    (hF : LC012Fail x F) : False := by
  have hC : CbarIn x := cbarIn_of_coreRestDomain hCR
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have hfr : Yf x 5 2 ≤ Yf x 3 2 := by
    have := hch.noCell.1.2.2.2.2.1
    have hq := hch.cham.qc
    simp only [Minimality.NoCell24.cfgY, Minimality.NoCell24.Cfg.r] at this
    simp only [Yf]; linarith
  exact boxL1b_fail_false F ht hx3 hO hC hL1b hnT hF hfr hch

end Minimality.G13Kill
