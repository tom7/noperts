module

public import Minimality.Type24T2Cone

/-!
# Interior `T_0` cone leaves (`CA0CertAt`, `CB0CertAt`, Carbon A86 Section 0)

* `FT1`: interior views `uT0 x b gamma := capView x (-1) b gamma` (`b > 0, gamma > 0`) in
  `T_0 = {0, 1, 2, 3, 4 < 0}`, exact 5-active-facet `gamma` windows `(gamma_A0_lo, gamma_A0_hi)`
  and `(gamma_B0_lo, gamma_B0_hi)` (`iff CellAt`), automatic `HiddenInTriangles` for vertices
  `0` and `4` on `cA`, interior leaves `cA0_edgePlaneAny` / `cB0_edgePlaneAny`, `CA0CertAt`,
  `CB0CertAt`, hole facts, and `π_24` twins.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.DeepC

namespace Minimality.T24.TwoCone

/-! ## Interior `T_0` cells `(U_A0, D_A0)` and `(U_B0, D_B0)` -/

/-- Up facets `{5, 6, 7}` of `cA = ![1, 2, 5, 3, 6]`. -/
def U_A0 : Finset (Fin 9) := {5, 6, 7}

/-- Up facets `{5, 6, 7, 8}` of `cB = ![1, 2, 5, 3, 4, 6]`. -/
def U_B0 : Finset (Fin 9) := {5, 6, 7, 8}

/-- Interior `T_0` view `u_{T_0}(x, b, γ) := capView x (-1) b γ`. -/
noncomputable def uT0 (x : Fin 7 → ℝ³) (b gamma : ℝ) : ℝ³ :=
  capView x (-1) b gamma

/-! ## Pure-shape `γ` window `(gamma_A0_lo, gamma_A0_hi)` and `(gamma_B0_lo, gamma_B0_hi)` -/

noncomputable def t0_Delta_bc (x : Fin 7 → ℝ³) : ℝ :=
  oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5

noncomputable def t0_nB (x : Fin 7 → ℝ³) : ℝ :=
  (1 - oblX0 x 5) * oblX6 x 4 - (1 - oblX0 x 4) * oblX6 x 5

noncomputable def t0_nC (x : Fin 7 → ℝ³) : ℝ :=
  -(1 - oblX0 x 5) * oblX2 x 4 + (1 - oblX0 x 4) * oblX2 x 5

noncomputable def t0_d6 (x : Fin 7 → ℝ³) : ℝ :=
  oblX0 x 5 * oblX6 x 3 - oblX0 x 3 * oblX6 x 5

noncomputable def t0_d8 (x : Fin 7 → ℝ³) : ℝ :=
  oblX0 x 4 * oblX2 x 3 - oblX0 x 3 * oblX2 x 4

noncomputable def t0_s6 (x : Fin 7 → ℝ³) : ℝ :=
  oblX0 x 5 * (oblX2 x 3 - 1) - oblX0 x 3 * (oblX2 x 5 - 1)

noncomputable def t0_r6 (x : Fin 7 → ℝ³) (b : ℝ) : ℝ :=
  (oblX6 x 3 * (oblX2 x 5 - 1) - oblX6 x 5 * (oblX2 x 3 - 1)) + t0_d6 x * b

noncomputable def t0_gamma8 (x : Fin 7 → ℝ³) (b : ℝ) : ℝ :=
  ((oblX2 x 4 * (oblX6 x 3 - 1) - oblX2 x 3 * (oblX6 x 4 - 1)) +
    (oblX0 x 4 * (oblX6 x 3 - 1) - oblX0 x 3 * (oblX6 x 4 - 1)) * b) / t0_d8 x

noncomputable def gamma_T0_lo (x : Fin 7 → ℝ³) (b : ℝ) : ℝ :=
  max (max 0 ((b - 1) / omega5 x))
    (max (if t0_nC x < 0 then (t0_Delta_bc x - t0_nB x * b) / t0_nC x else 0)
      (if t0_s6 x < 0 then t0_r6 x b / t0_s6 x else 0))

noncomputable def gamma_T0_hi (x : Fin 7 → ℝ³) (b : ℝ) : ℝ :=
  min (1 + omega4 x * b)
    (min (if 0 < t0_nC x then (t0_Delta_bc x - t0_nB x * b) / t0_nC x else 1 + omega4 x * b)
      (if 0 < t0_s6 x then t0_r6 x b / t0_s6 x else 1 + omega4 x * b))

theorem t0_d6_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < t0_d6 x := by
  have T := type24OfFac F
  have e3 := fac_eval F 6 3
  have e5 := fac_eval F 6 5
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e3
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at e5
  have hf1 : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
  have hf6 : F.f 6 (x 6) < 0 := F.neg 6 6 (by decide)
  have hlt5 : F.f 7 (x 5) < 0 := F.neg 7 5 (by decide)
  have e75 := fac_eval F 7 5
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e75
  have e73 := fac_eval F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e73
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have h7f1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have hcomb : oblX0 x 3 * F.f 7 (x 5) =
      -(oblX0 x 5 * (oblX2 x 3 + oblX6 x 3 - 1) - oblX0 x 3 * (oblX2 x 5 + oblX6 x 5 - 1)) *
        (-F.f 7 (x 1)) := by
    linear_combination oblX0 x 3 * e75 - oblX0 x 5 * e73
  have hpos_num : 0 < oblX0 x 5 * (oblX2 x 3 + oblX6 x 3 - 1) -
      oblX0 x 3 * (oblX2 x 5 + oblX6 x 5 - 1) := by
    have hmul : oblX0 x 3 * F.f 7 (x 5) < 0 := mul_neg_of_pos_of_neg ha3 hlt5
    have hneg : 0 < -F.f 7 (x 1) := neg_pos.mpr h7f1
    nlinarith [hcomb]
  have hid6 : t0_d6 x * (-F.f 6 (x 6)) =
      (oblX0 x 5 * (oblX2 x 3 + oblX6 x 3 - 1) - oblX0 x 3 * (oblX2 x 5 + oblX6 x 5 - 1)) *
        (-F.f 6 (x 1)) := by
    unfold t0_d6
    linear_combination oblX0 x 5 * e3 - oblX0 x 3 * e5
  nlinarith [mul_pos hpos_num (neg_pos.mpr hf1)]

theorem t0_d8_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < t0_d8 x := by
  have T := type24OfFac F
  have e3 := fac_eval F 8 3
  have e4 := fac_eval F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  have hf1 : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have hf0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have hlt3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  have e43 := fac_eval F 4 3
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e43
  have e44 := fac_eval F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e44
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have h4f1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have hcomb : oblX2 x 4 * F.f 4 (x 3) =
      -(oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1) - oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1)) *
        (-F.f 4 (x 1)) := by
    linear_combination oblX2 x 4 * e43 - oblX2 x 3 * e44
  have hpos_num : 0 < oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1) -
      oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1) := by
    have hmul : oblX2 x 4 * F.f 4 (x 3) < 0 := mul_neg_of_pos_of_neg hb4 hlt3
    have hneg : 0 < -F.f 4 (x 1) := neg_pos.mpr h4f1
    nlinarith [hcomb]
  have hid8 : t0_d8 x * (-F.f 8 (x 0)) =
      (oblX2 x 3 * (oblX0 x 4 + oblX6 x 4 - 1) - oblX2 x 4 * (oblX0 x 3 + oblX6 x 3 - 1)) *
        (-F.f 8 (x 1)) := by
    unfold t0_d8
    linear_combination -oblX2 x 4 * e3 + oblX2 x 3 * e4
  nlinarith [mul_pos hpos_num (neg_pos.mpr hf1)]

theorem t0_Delta_bc_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < t0_Delta_bc x := by
  have T := type24OfFac F
  have e4 := fac_eval F 3 4
  have e5 := fac_eval F 3 5
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
  have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have hf2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have hlt4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have e24 := fac_eval F 2 4
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e24
  have e25 := fac_eval F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e25
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have h2f1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have hcomb : oblX6 x 5 * F.f 2 (x 4) =
      -(oblX6 x 4 * (oblX0 x 5 + oblX2 x 5 - 1) - oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - 1)) *
        (-F.f 2 (x 1)) := by
    linear_combination oblX6 x 5 * e24 - oblX6 x 4 * e25
  have hpos_num : 0 < oblX6 x 4 * (oblX0 x 5 + oblX2 x 5 - 1) -
      oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - 1) := by
    have hmul : oblX6 x 5 * F.f 2 (x 4) < 0 := mul_neg_of_pos_of_neg hc5 hlt4
    have hneg : 0 < -F.f 2 (x 1) := neg_pos.mpr h2f1
    nlinarith [hcomb]
  have hidbc : t0_Delta_bc x * (-F.f 3 (x 2)) =
      (oblX6 x 4 * (oblX0 x 5 + oblX2 x 5 - 1) - oblX6 x 5 * (oblX0 x 4 + oblX2 x 4 - 1)) *
        (-F.f 3 (x 1)) := by
    unfold t0_Delta_bc
    linear_combination oblX6 x 4 * e5 - oblX6 x 5 * e4
  nlinarith [mul_pos hpos_num (neg_pos.mpr hf1), neg_pos.mpr hf2]

private theorem uT0_active_facets_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {b gamma : ℝ} (_hb : 0 < b) (hgamma : 0 < gamma) :
    (⟪F.N 2, uT0 x b gamma⟫ < 0 ∧ ⟪F.N 3, uT0 x b gamma⟫ < 0 ∧
      ⟪F.N 4, uT0 x b gamma⟫ < 0 ∧ 0 < ⟪F.N 6, uT0 x b gamma⟫) ↔
    (gamma_T0_lo x b < gamma ∧ gamma < gamma_T0_hi x b ∧
      (t0_nC x = 0 → 0 < t0_Delta_bc x - t0_nB x * b) ∧
      (t0_s6 x = 0 → 0 < t0_r6 x b)) := by
  have T := type24OfFac F
  have h2_iff : ⟪F.N 2, uT0 x b gamma⟫ < 0 ↔ (b - 1) / omega5 x < gamma := by
    have e5 := fac_eval F 2 5
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e5
    have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
    have h5eq := eq5 F
    have hf61 : F.f 2 (x 6) - F.f 2 (x 1) = omega5 x * F.f 2 (x 1) := by
      have hmul : oblX6 x 5 * (F.f 2 (x 6) - F.f 2 (x 1)) =
          oblX6 x 5 * (omega5 x * F.f 2 (x 1)) := by
        linear_combination -e5 + F.f 2 (x 1) * h5eq
      exact mul_left_cancel₀ hc5.ne' hmul
    have hf1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
    have hw5 : 0 < omega5 x := hC.2.2.1
    rw [uT0, inner_cap, F.zero 2 0 (by decide), F.zero 2 2 (by decide), hf61]
    have heval : -1 * (0 - F.f 2 (x 1)) + b * (0 - F.f 2 (x 1)) +
        gamma * (omega5 x * F.f 2 (x 1)) = (1 - b + omega5 x * gamma) * F.f 2 (x 1) := by ring
    rw [heval, mul_neg_iff]
    constructor
    · intro h
      rcases h with ⟨hpos, _⟩ | ⟨hneg, hf1p⟩
      · exact (div_lt_iff₀ hw5).mpr (by linarith)
      · exact absurd hf1 (not_lt.mpr hf1p.le)
    · intro hg
      left
      have := (div_lt_iff₀ hw5).mp hg
      exact ⟨by linarith, hf1⟩
  have h4_iff : ⟪F.N 4, uT0 x b gamma⟫ < 0 ↔ gamma < 1 + omega4 x * b := by
    have e4 := fac_eval F 4 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
    have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
    have h4eq := eq4 F
    have hf21 : F.f 4 (x 2) - F.f 4 (x 1) = omega4 x * F.f 4 (x 1) := by
      have hmul : oblX2 x 4 * (F.f 4 (x 2) - F.f 4 (x 1)) =
          oblX2 x 4 * (omega4 x * F.f 4 (x 1)) := by
        linear_combination -e4 + F.f 4 (x 1) * h4eq
      exact mul_left_cancel₀ hb4.ne' hmul
    have hf1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
    rw [uT0, inner_cap, F.zero 4 0 (by decide), F.zero 4 6 (by decide), hf21]
    have heval : -1 * (0 - F.f 4 (x 1)) + b * (omega4 x * F.f 4 (x 1)) +
        gamma * (0 - F.f 4 (x 1)) = (1 + omega4 x * b - gamma) * F.f 4 (x 1) := by ring
    rw [heval, mul_neg_iff]
    constructor
    · intro h
      rcases h with ⟨hpos, _⟩ | ⟨_, hf1p⟩
      · linarith
      · exact absurd hf1 (not_lt.mpr hf1p.le)
    · intro hg
      exact Or.inl ⟨by linarith, hf1⟩
  have h3_iff : ⟪F.N 3, uT0 x b gamma⟫ < 0 ↔ 0 < t0_Delta_bc x - t0_nB x * b - t0_nC x * gamma := by
    have e4 := fac_eval F 3 4
    have e5 := fac_eval F 3 5
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
    rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
    have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
    have hDbc : 0 < t0_Delta_bc x := t0_Delta_bc_pos F
    have hmul : t0_Delta_bc x * ⟪F.N 3, uT0 x b gamma⟫ =
        (t0_Delta_bc x - t0_nB x * b - t0_nC x * gamma) * F.f 3 (x 1) := by
      rw [uT0, inner_cap, F.zero 3 0 (by decide)]
      unfold t0_Delta_bc t0_nB t0_nC
      linear_combination (b * oblX6 x 5 - gamma * oblX2 x 5) * e4 +
        (-b * oblX6 x 4 + gamma * oblX2 x 4) * e5
    constructor
    · intro h3n
      have hneg : (t0_Delta_bc x - t0_nB x * b - t0_nC x * gamma) * F.f 3 (x 1) < 0 := by
        rw [← hmul]; exact mul_neg_of_pos_of_neg hDbc h3n
      nlinarith
    · intro hpos
      have hneg : t0_Delta_bc x * ⟪F.N 3, uT0 x b gamma⟫ < 0 := by
        rw [hmul]; exact mul_neg_of_pos_of_neg hpos hf1
      nlinarith
  have h6_iff : 0 < ⟪F.N 6, uT0 x b gamma⟫ ↔ 0 < t0_r6 x b - t0_s6 x * gamma := by
    have e3 := fac_eval F 6 3
    have e5 := fac_eval F 6 5
    rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e3
    rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at e5
    have hf1 : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
    have hd6 : 0 < t0_d6 x := t0_d6_pos F
    have hmul : t0_d6 x * ⟪F.N 6, uT0 x b gamma⟫ =
        (t0_r6 x b - t0_s6 x * gamma) * (-F.f 6 (x 1)) := by
      rw [uT0, inner_cap, F.zero 6 2 (by decide)]
      unfold t0_r6 t0_s6 t0_d6
      linear_combination -(oblX6 x 5 + gamma * oblX0 x 5) * e3 -
        (-oblX6 x 3 - gamma * oblX0 x 3) * e5
    constructor
    · intro h6p
      have hpos : 0 < (t0_r6 x b - t0_s6 x * gamma) * (-F.f 6 (x 1)) := by
        rw [← hmul]; exact mul_pos hd6 h6p
      nlinarith
    · intro hpos
      have hpos' : 0 < t0_d6 x * ⟪F.N 6, uT0 x b gamma⟫ := by
        rw [hmul]; exact mul_pos hpos (neg_pos.mpr hf1)
      nlinarith
  rw [h2_iff, h3_iff, h4_iff, h6_iff]
  unfold gamma_T0_lo gamma_T0_hi
  simp only [lt_min_iff, max_lt_iff]
  constructor
  · rintro ⟨hg5, h3p, hg4, h6p⟩
    refine ⟨⟨⟨hgamma, hg5⟩, ?_, ?_⟩, ⟨hg4, ?_, ?_⟩, ?_, ?_⟩
    · split_ifs with hnC
      · exact (div_lt_iff_of_neg hnC).mpr (by linarith)
      · exact hgamma
    · split_ifs with hs6
      · exact (div_lt_iff_of_neg hs6).mpr (by linarith)
      · exact hgamma
    · split_ifs with hnC
      · exact (lt_div_iff₀ hnC).mpr (by linarith)
      · exact hg4
    · split_ifs with hs6
      · exact (lt_div_iff₀ hs6).mpr (by linarith)
      · exact hg4
    · intro hnC0; rw [hnC0, zero_mul, sub_zero] at h3p; exact h3p
    · intro hs60; rw [hs60, zero_mul, sub_zero] at h6p; exact h6p
  · rintro ⟨⟨⟨_, hg5⟩, h3lo, h6lo⟩, ⟨hg4, h3hi, h6hi⟩, hnC0, hs60⟩
    refine ⟨hg5, ?_, hg4, ?_⟩
    · rcases lt_trichotomy (t0_nC x) 0 with hn | hz | hp
      · simp only [hn, ↓reduceIte] at h3lo
        have := (div_lt_iff_of_neg hn).mp h3lo; linarith
      · have hpos := hnC0 hz; rw [hz, zero_mul, sub_zero]; exact hpos
      · simp only [hp, ↓reduceIte] at h3hi
        have := (lt_div_iff₀ hp).mp h3hi; linarith
    · rcases lt_trichotomy (t0_s6 x) 0 with hn | hz | hp
      · simp only [hn, ↓reduceIte] at h6lo
        have := (div_lt_iff_of_neg hn).mp h6lo; linarith
      · have hpos := hs60 hz; rw [hz, zero_mul, sub_zero]; exact hpos
      · simp only [hp, ↓reduceIte] at h6hi
        have := (lt_div_iff₀ hp).mp h6hi; linarith

private theorem uT0_facet8_lt_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (b gamma : ℝ) :
    ⟪F.N 8, uT0 x b gamma⟫ < 0 ↔ gamma < t0_gamma8 x b := by
  have e3 := fac_eval F 8 3
  have e4 := fac_eval F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  have hf1 : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have hd8 : 0 < t0_d8 x := t0_d8_pos F
  have hmul : t0_d8 x * ⟪F.N 8, uT0 x b gamma⟫ =
      (t0_d8 x * gamma - ((oblX2 x 4 * (oblX6 x 3 - 1) - oblX2 x 3 * (oblX6 x 4 - 1)) +
        (oblX0 x 4 * (oblX6 x 3 - 1) - oblX0 x 3 * (oblX6 x 4 - 1)) * b)) * (-F.f 8 (x 1)) := by
    rw [uT0, inner_cap, F.zero 8 6 (by decide)]
    unfold t0_d8
    linear_combination -(oblX2 x 4 + b * oblX0 x 4) * e3 -
      (-oblX2 x 3 - b * oblX0 x 3) * e4
  unfold t0_gamma8
  rw [lt_div_iff₀ hd8]
  constructor
  · intro h8n
    have hneg : t0_d8 x * ⟪F.N 8, uT0 x b gamma⟫ < 0 := mul_neg_of_pos_of_neg hd8 h8n
    rw [hmul] at hneg
    nlinarith
  · intro hlt
    have hneg : t0_d8 x * ⟪F.N 8, uT0 x b gamma⟫ < 0 := by
      rw [hmul]; exact mul_neg_of_neg_of_pos (by linarith) (neg_pos.mpr hf1)
    nlinarith

private theorem uT0_facet8_pos_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (b gamma : ℝ) :
    0 < ⟪F.N 8, uT0 x b gamma⟫ ↔ t0_gamma8 x b < gamma := by
  have e3 := fac_eval F 8 3
  have e4 := fac_eval F 8 4
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e4
  have hf1 : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have hd8 : 0 < t0_d8 x := t0_d8_pos F
  have hmul : t0_d8 x * ⟪F.N 8, uT0 x b gamma⟫ =
      (t0_d8 x * gamma - ((oblX2 x 4 * (oblX6 x 3 - 1) - oblX2 x 3 * (oblX6 x 4 - 1)) +
        (oblX0 x 4 * (oblX6 x 3 - 1) - oblX0 x 3 * (oblX6 x 4 - 1)) * b)) * (-F.f 8 (x 1)) := by
    rw [uT0, inner_cap, F.zero 8 6 (by decide)]
    unfold t0_d8
    linear_combination -(oblX2 x 4 + b * oblX0 x 4) * e3 -
      (-oblX2 x 3 - b * oblX0 x 3) * e4
  unfold t0_gamma8
  rw [div_lt_iff₀ hd8]
  constructor
  · intro h8p
    have hpos : 0 < t0_d8 x * ⟪F.N 8, uT0 x b gamma⟫ := mul_pos hd8 h8p
    rw [hmul] at hpos
    nlinarith
  · intro hgt
    have hpos : 0 < t0_d8 x * ⟪F.N 8, uT0 x b gamma⟫ := by
      rw [hmul]; exact mul_pos (by linarith) (neg_pos.mpr hf1)
    nlinarith

/-! ## Automatic `HiddenInTriangles` and interior `cA0 / cB0` leaves -/

end Minimality.T24.TwoCone
