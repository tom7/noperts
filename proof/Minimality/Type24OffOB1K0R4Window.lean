module

public import Minimality.Type24OffOB1K0G1Split
public import Minimality.Type24OffOB1K0FaceChordR4
public import Minimality.Type24OffOB1K0FaceChordR4b

/-!
# Type24OffOB1K0R4Window

K0 regime R4 window chain: frame lemmas k0R4_pq, k0r4w_fac2, k0R4_b1c1, oblique B2 identity k0r4w_B2; k0R4_window_gen (s < 1, b2 < 1 via k0fcR4_L4) and k0R4_window_S (s = 1, DK = 0, a1 < 1 via k0fcR4_L1), both Gen.AnyFaceChord in the K0Ch64 frame.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.T24.K0fc

namespace Minimality.T24.K0fc

variable {x : Fin 7 → ℝ³}

/-! ### Frame lemmas -/

theorem k0R4_pq (h3 : K0Orth3 x) (hα : 0 < ⟪x 0 - x 4, x 0 - x 4⟫)
    (hβ : 0 < ⟪x 3 - x 4, x 3 - x 4⟫) {s t p q : ℝ}
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht1 : 1 < t) (hs1 : s ≤ 1) :
    t * q = 1 ∧ t * p = s + t - 1 ∧ 0 < q ∧ q < 1 ∧ 0 < p ∧ p ≤ 1 ∧ 1 < p + q ∧
      (s < 1 → p < 1) ∧ (s = 1 → p = 1) := by
  have hd' : (x 3 - x 4) - (x 0 - x 4) = (-s + t * (p - 1)) • (x 0 - x 4) + (t * q) • (x 3 - x 4) := by
    have := hdec
    rw [show x 3 - x 0 = (x 3 - x 4) - (x 0 - x 4) by abel, show x 4 - x 0 = -(x 0 - x 4) by abel,
      show x 5 - x 0 = (x 5 - x 4) - (x 0 - x 4) by abel, hx5] at this
    rw [this]; module
  obtain ⟨c1, d1⟩ := k0ws_dec_coef _ _ h3.1 hα hβ _ _ hd'
  have ht0 : 0 < t := by linarith
  have e1 : t * p = s + t - 1 := by linarith
  have hq0 : 0 < q := (pos_iff_pos_of_mul_pos (by rw [d1]; norm_num : 0 < t * q)).1 ht0
  have hp0 : 0 < p := (pos_iff_pos_of_mul_pos (by rw [e1]; linarith : 0 < t * p)).1 ht0
  refine ⟨d1, e1, hq0, ?_, hp0, ?_, ?_, ?_, ?_⟩
  · by_contra h; push Not at h; nlinarith
  · by_contra h; push Not at h; nlinarith
  · by_contra h; push Not at h; nlinarith [mul_le_mul_of_nonneg_left h ht0.le]
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h
    have : t * p = t * 1 := by rw [e1, h]; ring
    exact mul_left_cancel₀ ht0.ne' this

theorem k0r4w_fac2 (F : S0xFac 9 s0x_S24 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) :
    0 < -a1 * g * q + a2 * c1 * q + b1 * g * p - b1 * g - b2 * c1 * p + b2 * c1 - c1 * q + g * q ∧
    0 < a1 * g * q - a1 * g - a2 * c1 * q + a2 * c1 - b1 * g * p + b2 * c1 * p - c1 * p + g * p := by
  have hx5' : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [hx5]; simp
  have hF04 := (k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5).1
  have hp := k0fc_coefA F 5 p q 0 hx5' (by decide)
  have hg := k0fc_coefC F 2 a2 b2 g hx2 (by decide)
  have m14 := F.neg 0 4 (by decide)
  have m15 := F.neg 0 5 (by decide)
  have K1 := k0fc_f_lin F 0 1 a1 b1 c1 hx1
  have K2 := k0fc_f_lin F 0 2 a2 b2 g hx2
  have K5 := k0fc_f_lin F 0 5 p q 0 hx5'
  rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide)] at K1
  rw [F.zero 0 2 (by decide), F.zero 0 0 (by decide)] at K2
  rw [F.zero 0 0 (by decide)] at K5
  have f3 : (b2 * c1 - b1 * g) * F.f 0 (x 3) =
      (-a1 * g + a2 * c1 - b1 * g + b2 * c1 - c1 + g) * F.f 0 (x 4) := by
    linear_combination g * K1 - c1 * K2
  have e5 : (b2 * c1 - b1 * g) * F.f 0 (x 5) =
      (-a1 * g * q + a2 * c1 * q + b1 * g * p - b1 * g - b2 * c1 * p + b2 * c1 - c1 * q + g * q)
        * F.f 0 (x 4) := by
    linear_combination (b2 * c1 - b1 * g) * K5 + q * f3
  have hF05 := k0ws_key hF04 m15 m14 e5
  have M1 := k0fc_f_lin F 6 1 a1 b1 c1 hx1
  have M2 := k0fc_f_lin F 6 2 a2 b2 g hx2
  have M5 := k0fc_f_lin F 6 5 p q 0 hx5'
  rw [F.zero 6 3 (by decide)] at M1
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at M2
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at M5
  have e1 : (p * g) * F.f 6 (x 1) = (a1 * g * q - a1 * g - a2 * c1 * q + a2 * c1 - b1 * g * p
      + b2 * c1 * p - c1 * p + g * p) * F.f 6 (x 4) := by
    linear_combination (p * g) * M1 - (c1 * p) * M2 + (c1 * a2 - a1 * g) * M5
  exact ⟨hF05, k0ws_key (mul_pos hp hg) (F.neg 6 1 (by decide)) (F.neg 6 4 (by decide)) e1⟩

theorem k0R4_b1c1 {a1 b1 c1 p q : ℝ} (hB2 : a1 * (1 - q) + p * (b1 + c1 - 1) < 0) (ha1 : 0 < a1)
    (hq : q < 1) (hp : 0 < p) : b1 + c1 < 1 := by
  by_contra h; push Not at h
  nlinarith [mul_pos ha1 (sub_pos.2 hq), mul_nonneg hp.le (sub_nonneg.2 h)]

/-! ### Oblique layer -/

theorem k0r4w_obl2 {x : Fin 7 → ℝ³} (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0)
    (a1 b1 c1 a2 b2 g : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (v : Fin 7) (A B C : ℝ)
    (hv : x v - x 4 = A • (x 0 - x 4) + B • (x 3 - x 4) + C • (x 6 - x 4)) :
    oblX2 x v = k0ws_cd (1 - a1) (-b1) (-c1) (A - a1) (B - b1) (C - c1) (-a1) (-b1) (1 - c1) /
        k0ws_cd (1 - a1) (-b1) (-c1) (a2 - a1) (b2 - b1) (g - c1) (-a1) (-b1) (1 - c1) := by
  have hvx : x v - x 1 = (A - a1) • (x 0 - x 4) + (B - b1) • (x 3 - x 4) + (C - c1) • (x 6 - x 4) := by
    rw [show x v - x 1 = (x v - x 4) - (x 1 - x 4) by abel, hv, hx1]; module
  have h2 : x 2 - x 1 = (a2 - a1) • (x 0 - x 4) + (b2 - b1) • (x 3 - x 4) + (g - c1) • (x 6 - x 4) := by
    rw [show x 2 - x 1 = (x 2 - x 4) - (x 1 - x 4) by abel, hx2, hx1]; module
  have h6 : x 6 - x 1 = (-a1) • (x 0 - x 4) + (-b1) • (x 3 - x 4) + (1 - c1) • (x 6 - x 4) := by
    rw [show x 6 - x 1 = (x 6 - x 4) - (x 1 - x 4) by abel, hx1]; module
  have h0 : x 0 - x 1 = (1 - a1) • (x 0 - x 4) + (-b1) • (x 3 - x 4) + (-c1) • (x 6 - x 4) := by
    rw [show x 0 - x 1 = (x 0 - x 4) - (x 1 - x 4) by abel, hx1]; module
  simp only [oblX2, det24, k0ws_vol3]
  rw [hvx, h2, h6, h0, k0ws_det3_coord, k0ws_det3_coord, mul_div_mul_left _ _ hD]

theorem k0r4w_B2 {x : Fin 7 → ℝ³} (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0)
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hF06 : 0 < a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) :
    oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 =
      -(a1 * (1 - q) + p * (b1 + c1 - 1)) / (a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) := by
  have o03 := (k0ws_obl_gen hD a1 b1 c1 a2 b2 g hx1 hx2 3 0 1 0 (by simp)).1
  have o05 := (k0ws_obl_gen hD a1 b1 c1 a2 b2 g hx1 hx2 5 p q 0 (by rw [hx5]; simp)).1
  have o23 := k0r4w_obl2 hD a1 b1 c1 a2 b2 g hx1 hx2 3 0 1 0 (by simp)
  have o25 := k0r4w_obl2 hD a1 b1 c1 a2 b2 g hx1 hx2 5 p q 0 (by rw [hx5]; simp)
  obtain ⟨F6, hF6⟩ : ∃ F6 : ℝ, F6 = a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2 := ⟨_, rfl⟩
  have hDe : k0ws_cd (1 - a1) (-b1) (-c1) (a2 - a1) (b2 - b1) (g - c1) (-a1) (-b1) (1 - c1) = -F6 := by
    rw [hF6]; simp only [k0ws_cd]; ring
  have hne : F6 ≠ 0 := by rw [hF6]; exact hF06.ne'
  rw [o03, o05, o23, o25, hDe, ← hF6]
  field_simp
  rw [hF6]
  simp only [k0ws_cd]
  ring

/-! ### Choice lemmas -/

theorem k0r4w_avoidL (lo hi : ℝ) (h : lo < hi) (l : List (ℝ × ℝ))
    (hl : ∀ cd ∈ l, cd.1 ≠ 0 ∨ cd.2 ≠ 0) :
    ∃ m : ℝ, lo < m ∧ m < hi ∧ ∀ cd ∈ l, cd.1 + cd.2 * m ≠ 0 := by
  have hB : ∀ cd ∈ l, {m : ℝ | cd.1 + cd.2 * m = 0}.Subsingleton := by
    intro cd hcd l' hl1 l'' hl2
    simp only [Set.mem_ofPred_eq] at hl1 hl2
    by_cases hd : cd.2 = 0
    · rcases hl cd hcd with hc | hd'
      · exact absurd (by simpa [hd] using hl1) hc
      · exact absurd hd hd'
    · have : cd.2 * (l' - l'') = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hd
      · linarith
  have hfin : (⋃ cd ∈ {cd | cd ∈ l}, {m : ℝ | cd.1 + cd.2 * m = 0}).Finite :=
    Set.Finite.biUnion l.finite_toSet (fun cd hcd => (hB cd hcd).finite)
  obtain ⟨m, hm, hmB⟩ := ((Set.Ioo_infinite h).sdiff hfin).nonempty
  refine ⟨m, hm.1, hm.2, fun cd hcd e => hmB ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨cd, hcd, e⟩

theorem k0r4w_avoid6 (lo hi : ℝ) (h : lo < hi) (c1 d1 c2 d2 c3 d3 c4 d4 c5 d5 c6 d6 : ℝ)
    (h1 : c1 ≠ 0 ∨ d1 ≠ 0) (h2 : c2 ≠ 0 ∨ d2 ≠ 0) (h3 : c3 ≠ 0 ∨ d3 ≠ 0)
    (h4 : c4 ≠ 0 ∨ d4 ≠ 0) (h5 : c5 ≠ 0 ∨ d5 ≠ 0) (h6 : c6 ≠ 0 ∨ d6 ≠ 0) :
    ∃ m : ℝ, lo < m ∧ m < hi ∧ c1 + d1 * m ≠ 0 ∧ c2 + d2 * m ≠ 0 ∧ c3 + d3 * m ≠ 0 ∧
      c4 + d4 * m ≠ 0 ∧ c5 + d5 * m ≠ 0 ∧ c6 + d6 * m ≠ 0 := by
  obtain ⟨m, hm1, hm2, hne⟩ := k0r4w_avoidL lo hi h [(c1, d1), (c2, d2), (c3, d3), (c4, d4), (c5, d5), (c6, d6)]
    (by
      intro cd hcd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcd
      rcases hcd with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  exact ⟨m, hm1, hm2, hne (c1, d1) (by simp), hne (c2, d2) (by simp), hne (c3, d3) (by simp),
    hne (c4, d4) (by simp), hne (c5, d5) (by simp), hne (c6, d6) (by simp)⟩

theorem k0r4w_ev (α β m0 : ℝ) (h : 0 < α + β * m0) :
    ∀ᶠ m in nhdsWithin m0 (Set.Ioi m0), 0 < α + β * m := by
  have hc : Continuous (fun m : ℝ => α + β * m) := by fun_prop
  exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds h))

/-! ### L4 window (s < 1) -/

theorem k0r4w_L4win (a1 b1 c1 a2 b2 g p q : ℝ) (ha1 : 0 < a1) (hb1 : 0 < b1) (hc1 : 0 < c1)
    (ha2 : 0 < a2) (hg : 0 < g) (hq0 : 0 < q) (hq1 : q < 1)
    (hb1c1 : b1 + c1 < 1) (hqb2 : q ≤ b2) (hb2l : b2 < 1)
    (hF05 : 0 < -a1 * g * q + a2 * c1 * q + b1 * g * p - b1 * g - b2 * c1 * p + b2 * c1 - c1 * q + g * q)
    (hF61 : 0 < a1 * g * q - a1 * g - a2 * c1 * q + a2 * c1 - b1 * g * p + b2 * c1 * p - c1 * p + g * p)
    (hF66 : 0 < -a2 * q + a2 + b2 * p + g * p - p) (hpq : 1 < p + q) :
    ∃ lo hi : ℝ, 0 ≤ lo ∧ lo < hi ∧ ∀ m : ℝ, lo < m → m < hi →
      0 < m ∧ q * (a1 - 1) - (p - 1) * b1 < q * c1 * m ∧
      q * (a2 - 1) - (p - 1) * b2 < q * g * m ∧
      a1 * (1 - q) - p * (1 - b1) < (1 - q) * c1 * m ∧
      a2 * (1 - q) - p * (1 - b2) < (1 - q) * g * m ∧
      (b1 + c1 - 1) * m < a1 ∧ (b2 + g - 1) * m < a2 := by
  have hq1' : 0 < 1 - q := sub_pos.2 hq1
  have hqq : 0 < (1 - q) * g := mul_pos hq1' hg
  have main : ∀ m : ℝ, max 0 ((a2 * (1 - q) - p * (1 - b2)) / ((1 - q) * g)) < m →
      0 < m ∧ q * (a1 - 1) - (p - 1) * b1 < q * c1 * m ∧
      q * (a2 - 1) - (p - 1) * b2 < q * g * m ∧
      a1 * (1 - q) - p * (1 - b1) < (1 - q) * c1 * m ∧
      a2 * (1 - q) - p * (1 - b2) < (1 - q) * g * m ∧ (b1 + c1 - 1) * m < a1 := by
    intro m hm
    have hm0 : 0 < m := lt_of_le_of_lt (le_max_left _ _) hm
    have h53 : (a2 * (1 - q)  - p * (1 - b2)) / ((1 - q) * g) < m := lt_of_le_of_lt (le_max_right _ _) hm
    have E53_2 : a2 * (1 - q) - p * (1 - b2) < (1 - q) * g * m := by
      have := (div_lt_iff₀ hqq).1 h53
      linarith
    have E05_2 : q * (a2 - 1) - (p - 1) * b2 < q * g * m := by
      have h1 : (q * (a2 - 1) - (p - 1) * b2) * (1 - q) =
          (a2 * (1 - q) - p * (1 - b2)) * q + (q - b2) * (p + q - 1) := by ring
      have h2 : (q - b2) * (p + q - 1) ≤ 0 := by nlinarith
      have h3 := mul_lt_mul_of_pos_right E53_2 hq0
      have : (q * (a2 - 1) - (p - 1) * b2) * (1 - q) < (q * g * m) * (1 - q) := by nlinarith
      exact lt_of_mul_lt_mul_right this hq1'.le
    refine ⟨hm0, ?_, E05_2, ?_, E53_2, ?_⟩
    · have hid : (q * (a1 - 1) - (p - 1) * b1) * g =
          (q * (a2 - 1) - (p - 1) * b2) * c1 - (-a1 * g * q + a2 * c1 * q + b1 * g * p - b1 * g
            - b2 * c1 * p + b2 * c1 - c1 * q + g * q) := by ring
      have h4 := mul_lt_mul_of_pos_left E05_2 hc1
      have : (q * (a1 - 1) - (p - 1) * b1) * g < (q * c1 * m) * g := by nlinarith
      exact lt_of_mul_lt_mul_right this hg.le
    · have hid : (a1 * (1 - q) - p * (1 - b1)) * g =
          (a2 * (1 - q) - p * (1 - b2)) * c1 - (a1 * g * q - a1 * g - a2 * c1 * q + a2 * c1
            - b1 * g * p + b2 * c1 * p - c1 * p + g * p) := by ring
      have h4 := mul_lt_mul_of_pos_right E53_2 hc1
      have : (a1 * (1 - q) - p * (1 - b1)) * g < ((1 - q) * c1 * m) * g := by nlinarith
      exact lt_of_mul_lt_mul_right this hg.le
    · nlinarith [mul_pos hm0 (sub_pos.2 hb1c1)]
  by_cases hbg : 0 < b2 + g - 1
  · refine ⟨max 0 ((a2 * (1 - q) - p * (1 - b2)) / ((1 - q) * g)), a2 / (b2 + g - 1),
      le_max_left _ _, ?_, ?_⟩
    · refine max_lt (div_pos ha2 hbg) ?_
      rw [div_lt_div_iff₀ hqq hbg]
      have e : (a2 * (1 - q) - p * (1 - b2)) * (b2 + g - 1) - a2 * ((1 - q) * g) =
          -((1 - b2) * (-a2 * q + a2 + b2 * p + g * p - p)) := by ring
      nlinarith [mul_pos (sub_pos.2 hb2l) hF66]
    · intro m hm1 hm2
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := main m hm1
      exact ⟨h1, h2, h3, h4, h5, h6, (lt_div_iff₀ hbg).1 hm2 |> fun h => by linarith⟩
  · refine ⟨max 0 ((a2 * (1 - q) - p * (1 - b2)) / ((1 - q) * g)),
      max 0 ((a2 * (1 - q) - p * (1 - b2)) / ((1 - q) * g)) + 1, le_max_left _ _, by linarith, ?_⟩
    intro m hm1 _
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := main m hm1
    refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hbg)) h1.le]

/-! ### The window theorem for s < 1 -/

set_option maxHeartbeats 1000000 in
theorem k0R4_window_gen (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht1 : 1 < t) (hs1 : s < 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hDK : k0DK x ≤ 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb2 : oblX0 x 4 < t * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)) :
    Gen.AnyFaceChord F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5⟩ := k0vb_coords F hc hRA hdec
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  have hγ := k0fc_pos_inner (sub_ne_zero.mpr (k0fc_ne_of_facet F 1 6 4 (by decide) (by decide)))
  obtain ⟨htq, htp, hq0, hq1, hp0, hp1, hpq, hps, hpS⟩ := k0R4_pq h3 hα hβ hx5 hdec hs ht1 hs1.le
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq'⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2, hb2'⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  have hmu : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2']; module
  have hDKe := k0_mu_DK F hmu
  obtain ⟨hF04, hF06, hF03, hF13, hF54, hF71, hF66⟩ := k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨hF05, hF61⟩ := k0r4w_fac2 F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have hmu1 : 1 ≤ mu := by
    by_contra h; push Not at h
    nlinarith [mul_pos (sub_pos.2 h) hB3]
  have hmuB : mu * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) = oblX0 x 4 := by
    unfold k0DK at hDKe; linear_combination hDKe
  have hmut : mu < t := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) hB3.le]
  have hb2lt : b2 < 1 := by
    rw [hb2']; nlinarith [mul_pos (sub_pos.2 hmut) hq0]
  have hqb2 : q ≤ b2 := by rw [hb2']; nlinarith [mul_nonneg (sub_nonneg.2 hmu1) hq0.le]
  have hB2' : 0 < -(a1 * (1 - q) + p * (b1 + c1 - 1)) / (a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) := by
    rw [← k0r4w_B2 hD a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hF06]; exact hB2
  have hnum : 0 < -(a1 * (1 - q) + p * (b1 + c1 - 1)) := by
    by_contra hneg; push Not at hneg
    have := div_nonpos_of_nonpos_of_nonneg hneg hF06.le
    linarith
  have hb1c1 : b1 + c1 < 1 := k0R4_b1c1 (by linarith) pa1 hq1 pp
  obtain ⟨lo, hi, hlo, hlohi, hW⟩ := k0r4w_L4win a1 b1 c1 a2 b2 g p q pa1 pb1 pc1 pa2 pg hq0
    hq1 hb1c1 hqb2 hb2lt hF05 hF61 hF66 hpq
  obtain ⟨m, hm1, hm2, t1, t2, -⟩ := k0fc4_avoid3 lo hi hlohi (-⟪x 6 - x 4, x 6 - x 4⟫)
    ⟪x 0 - x 4, x 0 - x 4⟫ (-⟪x 6 - x 4, x 6 - x 4⟫) (⟪x 0 - x 4, x 0 - x 4⟫ * p) 1 0
    (Or.inr hα.ne') (Or.inr (mul_ne_zero hα.ne' pp.ne')) (Or.inl one_ne_zero)
  obtain ⟨hm0, E05_1, E05_2, E53_1, E53_2, E36_1, E36_2⟩ := hW m hm1 hm2
  have hp1' : p < 1 := hps hs1
  exact k0fcR4_L4 F h3 hx1 hx2 hx5 hm0 hq1 hp1'.ne E05_1 E05_2 E53_1 E53_2 E36_1 E36_2
    (fun h => t1 (by linarith)) (fun h => t2 (by linarith))
    (fun h => absurd h (not_lt.2 hp1'.le))

/-! ### The window theorem for s = 1, DK = 0 -/

theorem k0r4w_S_choose (A B C a1 b1 c1 a2 b2 g p q : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hp : p = 1) (ha2 : a2 = 1) (hb2 : b2 = q) (ha1 : 0 < a1) (ha1' : a1 < 1) (hb1 : 0 < b1)
    (hq0 : 0 < q) (hq1 : q < 1) (hg : 0 < g) (hS : 0 < a1 + c1 - 1)
    (hF13 : 0 < a1 + b1 + c1 - 1) :
    ∃ m : ℝ, m < -1 ∧ 1 + c1 * m < 0 ∧ 0 < 1 + (1 - a1) * m ∧
      0 < 1 - p - q - ((1 - q) * (a1 - 1) + p * (b1 + c1)) * m ∧
      0 < q * (a2 + g - 1) - (p - 1) * b2 +
        (-q * (a1 - 1) * g + (p - 1) * b1 * g + c1 * (q * (a2 - 1) - (p - 1) * b2)) * m ∧
      0 < (1 - q) * (a2 + g) + p * (b2 - 1) +
        (-(1 - q) * (a1 - 1) * g - p * b1 * g + c1 * ((1 - q) * a2 + p * b2 - p)) * m ∧
      0 < 1 - a2 - b2 - g + ((b2 + g - 1) * (a1 - 1) - a2 * (b1 + c1)) * m ∧
      k0r4m_d0 A a1 m ≠ k0r4m_d5 A B a1 b1 p q m ∧
      k0r4m_d5 A B a1 b1 p q m ≠ k0r4m_d3 B b1 m ∧
      k0r4m_d3 B b1 m ≠ k0r4m_d6 C c1 m ∧
      k0r4m_d6 C c1 m ≠ k0r4m_d0 A a1 m ∧
      k0r4m_d0 A a1 m ≠ k0r4m_d3 B b1 m ∧
      k0r4m_d5 A B a1 b1 p q m ≠ k0r4m_d6 C c1 m ∧
      ¬ (max (k0r4m_d0 A a1 m) (k0r4m_d3 B b1 m) <
        min (k0r4m_d5 A B a1 b1 p q m) (k0r4m_d6 C c1 m)) ∧
      ¬ (max (k0r4m_d5 A B a1 b1 p q m) (k0r4m_d6 C c1 m) <
        min (k0r4m_d0 A a1 m) (k0r4m_d3 B b1 m)) := by
  subst hp; subst ha2
  have hb2' : q = b2 := hb2.symm
  subst hb2'
  have hr : 0 < 1 - a1 := by linarith
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℝ, m0 * (1 - a1) = -1 := ⟨-1 / (1 - a1), by field_simp⟩
  have pos : ∀ α β X : ℝ, α * (1 - a1) - β = X → 0 < X → 0 < α + β * m0 := by
    intro α β X hX hXp
    have h : (α + β * m0) * (1 - a1) = X := by linear_combination β * hm0 + hX
    exact (pos_iff_pos_of_mul_pos (by rw [h]; exact hXp : 0 < (α + β * m0) * (1 - a1))).2 hr
  have e1 := k0r4w_ev (-1) (-1) m0 (pos _ _ a1 (by ring) ha1)
  have e2 := k0r4w_ev (-1) (-c1) m0 (pos _ _ (a1 + c1 - 1) (by ring) hS)
  have e3 := k0r4w_ev (-q) (-((1 - q) * (a1 - 1) + (b1 + c1))) m0
    (pos _ _ (a1 + b1 + c1 - 1) (by ring) hF13)
  have e4 := k0r4w_ev ((1 - q) * g) (-(1 - q) * (a1 - 1) * g - b1 * g) m0
    (pos _ _ (b1 * g) (by ring) (mul_pos hb1 hg))
  have e5 := k0r4w_ev (-q - g) ((q + g - 1) * (a1 - 1) - (b1 + c1)) m0
    (pos _ _ (a1 + b1 + c1 - 1) (by ring) hF13)
  have e6 := k0r4w_ev (-A - C) (A * (a1 - 1) - C * c1) m0
    (pos _ _ (C * (a1 + c1 - 1)) (by ring) (mul_pos hC hS))
  have e7 := k0r4w_ev (-A) (A * (a1 - 1) + B * q * b1 - B * b1) m0
    (pos _ _ (B * b1 * (1 - q)) (by ring) (mul_pos (mul_pos hB hb1) (sub_pos.2 hq1)))
  have hev := e1.and (e2.and (e3.and (e4.and (e5.and (e6.and e7)))))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  obtain ⟨m, hm1, hm2, t1, t2, t3, t4, t5, t6⟩ := k0r4w_avoid6 m0 u hu
    0 (-(B * q * b1)) (-A) (A * (a1 - 1) - B * b1 * (1 - q)) (-C) (B * b1 - C * c1)
    (C + A) (C * c1 - A * (a1 - 1)) (-A) (A * (a1 - 1) - B * b1)
    (-A - C) (A * (a1 - 1) + B * q * b1 - C * c1)
    (Or.inr (neg_ne_zero.2 (by positivity))) (Or.inl (neg_ne_zero.2 hA.ne'))
    (Or.inl (neg_ne_zero.2 hC.ne')) (Or.inl (by positivity)) (Or.inl (neg_ne_zero.2 hA.ne'))
    (Or.inl (by intro h; linarith))
  have hh := hsub ⟨hm1, hm2⟩
  simp only [Set.mem_ofPred_eq] at hh
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hh
  have h436 : 0 < 1 + (1 - a1) * m := by nlinarith [mul_pos (sub_pos.2 hm1) hr]
  refine ⟨m, by linarith, by linarith, h436, by linarith, ?_, by linarith, by linarith, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · have := mul_pos (mul_pos hq0 hg) h436
    nlinarith
  · intro h; apply t1; simp only [k0r4m_d0, k0r4m_d5] at h; linarith
  · intro h; apply t2; simp only [k0r4m_d3, k0r4m_d5] at h; linarith
  · intro h; apply t3; simp only [k0r4m_d3, k0r4m_d6] at h; linarith
  · intro h; apply t4; simp only [k0r4m_d0, k0r4m_d6] at h; linarith
  · intro h; apply t5; simp only [k0r4m_d0, k0r4m_d3] at h; linarith
  · intro h; apply t6; simp only [k0r4m_d5, k0r4m_d6] at h; linarith
  · intro h
    have h2 := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) h) (min_le_right _ _)
    simp only [k0r4m_d0, k0r4m_d6] at h2
    linarith
  · intro h
    have h2 := lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) h) (min_le_right _ _)
    simp only [k0r4m_d5, k0r4m_d3] at h2
    linarith

theorem k0r4w_S_pos (a1 b1 c1 a2 b2 g q : ℝ) (ha2 : a2 = 1) (hb2 : b2 = q) (hq0 : 0 < q)
    (hb1 : 0 < b1) (hg : 0 < g) (hF06 : 0 < a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) :
    0 < a1 + c1 - 1 := by
  rw [ha2, hb2] at hF06
  have : 0 < q * (a1 + c1 - 1) := by nlinarith [mul_pos hb1 hg]
  exact (pos_iff_pos_of_mul_pos this).1 hq0

theorem k0r4w_S_a1 (a1 b1 c1 a2 b2 g q : ℝ) (ha2 : a2 = 1) (hb2 : b2 = q) (hq0 : 0 < q)
    (hlt : a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2 < b2 * c1 - b1 * g) : a1 < 1 := by
  rw [ha2, hb2] at hlt
  by_contra h; push Not at h
  nlinarith [mul_nonneg hq0.le (sub_nonneg.2 h)]

set_option maxHeartbeats 1000000 in
theorem k0R4_window_S (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht1 : 1 < t) (hs1 : s = 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hDK : k0DK x = 0)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hc4 : 1 < oblX6 x 4)
    (hoff : ∀ a1 b1 c1 : ℝ, x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4) →
      b1 * (1 / ⟪x 0 - x 4, x 0 - x 4⟫ + 1 / ⟪x 6 - x 4, x 6 - x 4⟫) ≠
        (a1 + c1 - 1) / ⟪x 3 - x 4, x 3 - x 4⟫) :
    Gen.AnyFaceChord F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5⟩ := k0vb_coords F hc hRA hdec
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  have hγ := k0fc_pos_inner (sub_ne_zero.mpr (k0fc_ne_of_facet F 1 6 4 (by decide) (by decide)))
  obtain ⟨htq, htp, hq0, hq1, hp0, hp1, hpq, hps, hpS⟩ :=
    k0R4_pq h3 hα hβ hx5 hdec (by rw [hs1]; norm_num) ht1 hs1.le
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq'⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2, hb2'⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  have hmu : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2']; module
  have hDKe := k0_mu_DK F hmu
  obtain ⟨hF04, hF06, hF03, hF13, hF54, hF71, hF66⟩ := k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have h0 : (1 - mu) * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) = 0 := by
    rw [← hDKe]; exact hDK
  have hmu1 : mu = 1 := by
    rcases mul_eq_zero.1 h0 with h | h
    · linarith
    · exact absurd h hB3.ne'
  have hp1' : p = 1 := hpS hs1
  have ha2' : a2 = 1 := by rw [ha2, hmu1, hp1']; ring
  have hb2'' : b2 = q := by rw [hb2', hmu1]; ring
  obtain ⟨-, -, v4', -⟩ := k0ws_obl_vals hD a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  rw [v4', one_lt_div hF06] at hc4
  have hS := k0r4w_S_pos a1 b1 c1 a2 b2 g q ha2' hb2'' hq0 pb1 pg hF06
  have ha1lt := k0r4w_S_a1 a1 b1 c1 a2 b2 g q ha2' hb2'' hq0 hc4
  obtain ⟨m, hm1, hc1', h436, hC536, h205, h253, h236, hD05, hD53, hD36, hD60, hD03, hD56, hAlt1,
    hAlt2⟩ := k0r4w_S_choose ⟪x 0 - x 4, x 0 - x 4⟫ ⟪x 3 - x 4, x 3 - x 4⟫ ⟪x 6 - x 4, x 6 - x 4⟫
      a1 b1 c1 a2 b2 g p q hα hβ hγ hp1' ha2' hb2'' pa1 ha1lt pb1 hq0 hq1 pg hS hF13
  have hfar : q * (a1 + c1 - 1) - (p - 1) * b1 < a1 + b1 + c1 - 1 := by
    rw [hp1']; nlinarith [mul_pos (sub_pos.2 hq1) hS]
  exact k0fcR4_L1 F h3 hx1 hx2 hx5 hm1 hc1' h436 hC536 h205 h253 h236 hfar (hoff a1 b1 c1 hx1)
    hD05 hD53 hD36 hD60 hD03 hD56 hAlt1 hAlt2

end Minimality.T24.K0fc
