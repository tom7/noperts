module

public import Minimality.ResS37
public import Minimality.A33Rows
public import Minimality.A31Red
public import Minimality.TailTauPos

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.TailK2Close Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.B17Bridge Minimality.ResS37 Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1
open Minimality.Crown38

namespace Minimality.A35

variable {x : Fin 7 → ℝ³}

example : pairsRU 5 [(2, 1), (3, 2), (4, 3), (4, 0)] = true := by decide
example : pairsRU 5 [(2, 1), (3, 2), (3, 4), (4, 0)] = true := by decide

theorem ll3 {b d e : ℝ³} {v w : Fin 7} (h0 : ⟪x v, b⟫ = ⟪x w, b⟫) (h1 : ⟪x v, d⟫ = ⟪x w, d⟫)
    (h2 : ⟪x v, e⟫ < ⟪x w, e⟫) : LL x b d e v w :=
  Or.inr ⟨by simpa [sub_eq_zero] using h0.symm, Or.inr ⟨by simpa [sub_eq_zero] using h1.symm, by simpa using h2⟩⟩

/-- the long rim `2,5,3,4,6` at a view with up `6,7,8`: pairs `3<5`, `4<3`, `6<2` and a 4-6 comparison -/
private theorem mmL_closer (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f6 : FU F b d e 6) (f7 : FU F b d e 7) (f8 : FU F b d e 8)
    (g2 : FD F b d e 2) (g3 : FD F b d e 3) (g4 : FD F b d e 4) (g5 : FD F b d e 5)
    (h35 : LL x b d e 3 5) (h43 : LL x b d e 4 3) (h62 : LL x b d e 6 2)
    (h46 : LL x b d e 6 4 ∨ LL x b d e 4 6) : Gen.LexAny F := by
  have key : ∀ prs : List (ℕ × ℕ), pairsRU 5 prs = true → (∀ p ∈ prs, LL x b d e (mmLong (p.1 : ℕ)) (mmLong (p.2 : ℕ))) →
      Gen.LexAny F := fun prs hok h =>
    gen_closer F mmLong (by norm_num) mmLong_inj _ _ mmLong_cyc b d e
      (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;> assumption)
      (by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> assumption) prs h hok
  have c0 : mmLong ((0 : ℕ) : ZMod 5) = 2 := by decide
  have c1 : mmLong ((1 : ℕ) : ZMod 5) = 5 := by decide
  have c2 : mmLong ((2 : ℕ) : ZMod 5) = 3 := by decide
  have c3 : mmLong ((3 : ℕ) : ZMod 5) = 4 := by decide
  have c4 : mmLong ((4 : ℕ) : ZMod 5) = 6 := by decide
  rcases h46 with h | h
  · refine key [(2, 1), (3, 2), (4, 3), (4, 0)] (by decide) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simp only [c1, c2]; exact h35
    · simp only [c2, c3]; exact h43
    · simp only [c3, c4]; exact h
    · simp only [c4, c0]; exact h62
  · refine key [(2, 1), (3, 2), (3, 4), (4, 0)] (by decide) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simp only [c1, c2]; exact h35
    · simp only [c2, c3]; exact h43
    · simp only [c3, c4]; exact h
    · simp only [c4, c0]; exact h62

/-- the view `(N, -A, D)`: facet signs -/
private theorem p9_view_facets (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hs : s < 1)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫) (e : ℝ³) :
    FU F (x 5 - x 0) (x 1 - x 0) e 6 ∧ FU F (x 5 - x 0) (x 1 - x 0) e 7 ∧ FU F (x 5 - x 0) (x 1 - x 0) e 8 ∧
    FD F (x 5 - x 0) (x 1 - x 0) e 2 ∧ FD F (x 5 - x 0) (x 1 - x 0) e 3 ∧ FD F (x 5 - x 0) (x 1 - x 0) e 4 ∧
    FD F (x 5 - x 0) (x 1 - x 0) e 5 := by
  refine ⟨lp_pos (f5_n6 F), lp_pos h7, lp_pos ((n8_F5_sign F hx3 ht).2.1 hs), ?_, ?_, lp_neg (f5_n4 F), lp_neg h5⟩
  · refine lp_tie (by rw [f5_n2 F, neg_zero]) ?_
    rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 1 (by decide)]
  · refine lp_tie (by rw [f5_n3 F, neg_zero]) ?_
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]

private theorem inner_D_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  exact real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))

/-- (A35 (7)) leaf (I): `d > 1`, `s < 1`, `b4 = b6` gives `Open38` -/
theorem p9_open38 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t) (hd : 1 < Yf x 5 0)
    (hs : s < 1) (hp : P9 x) : Open38 x := by
  by_contra hO
  have hCR := facts_dom hF
  have hr := facts_hr hF
  have hb2 := facts_hb2 hF
  obtain ⟨r3, r6⟩ := A33Rows.rows hCR hr
  have hb36 : ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫ := by
    by_contra h
    exact hO (A33Rows.open38_of_b3_le_b6 hCR hr hb2 (not_lt.1 h))
  have hb53 : ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    by_contra h
    have h' := not_lt.1 h
    exact hO (open38_of (le_trans h' r3) h')
  have hb46 := hp.2.1
  simp only [inner_sub_left] at hb36 hb53 hb46 r3 r6
  have hD := inner_D_pos F
  obtain ⟨f6, f7, f8, g2, g3, g4, g5⟩ := p9_view_facets F (facts_hx3 hF) (facts_ht hF) hs
    ((n5_F5_neg_iff F).2 hd) (facts_h7 hF) (x 4 - x 6)
  refine facts_hnl hF (mmL_closer F (x 5 - x 0) (x 1 - x 0) (x 4 - x 6) f6 f7 f8 g2 g3 g4 g5
    (ll_of_lt ?_) (ll_of_lt ?_) (ll_of_lt ?_) ?_)
  · simp only [inner_sub_left] at *; linarith
  · simp only [inner_sub_left] at *; linarith
  · simp only [inner_sub_left] at *; linarith
  · have hb : ⟪x 4, x 5 - x 0⟫ = ⟪x 6, x 5 - x 0⟫ := by simp only [inner_sub_left] at *; linarith
    rcases lt_trichotomy ⟪x 4, x 1 - x 0⟫ ⟪x 6, x 1 - x 0⟫ with h | h | h
    · exact Or.inr (ll_of_eq_lt hb h)
    · left
      refine ll3 hb.symm h.symm ?_
      have := inner_sub_left (x 4) (x 6) (x 4 - x 6) (𝕜 := ℝ); linarith
    · exact Or.inl (ll_of_eq_lt hb.symm h)

/-! ## cm facts, b4 positivity at n = 0, R.D > 0 -/

private theorem cm_facts {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hs : s ≤ 1) :
    1 < Yf x 4 2 ∧ Yf x 4 0 + Yf x 4 1 < o5_of x * (Yf x 4 2 - 1) := by
  have h8 : 0 ≤ ⟪F.N 8, x 5 - x 0⟫ := by
    obtain ⟨-, h2, h3⟩ := n8_F5_sign F (cf_hx3 hF) (cf_ht hF)
    rcases hs.lt_or_eq with h | h
    · exact (h2 h).le
    · exact (h3 h).ge
  exact c_m_of_n8E F (cf_hr hF) (m_r_gt F (cf_h2 hF)) (n8E_nonneg hF h8)

/-- depth at `D` relation: b4 > 0 when `b4 = b6` (n = 0), `d <= 1` -/
private theorem b4_pos_of_n0 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hd : Yf x 5 0 ≤ 1)
    (hn : ⟪x 5 - x 0, x 4 - x 6⟫ = 0) : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by
  have hb1 := b1_nonneg hF hd
  have hb16 := b16_of_b17 hF hd
  have hb2 := cf_hb2 hF
  have hxy : x 4 - x 1 = Yf x 4 0 • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := hxY F 4
  have hb : 0 < Yf x 4 1 := by
    rw [(yf_obl F 4).2.1]; exact (Minimality.T24.M4.type24OfFac F).X2_pos (v := 4) (by decide)
  have e46 : ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 6 - x 0, x 5 - x 0⟫ := by
    have : ⟪x 4 - x 6, x 5 - x 0⟫ = 0 := by rw [real_inner_comm]; exact hn
    rw [inner_sub_left] at this
    simp only [inner_sub_left] at *
    linarith
  -- z-coordinates at N
  set N := x 5 - x 0 with hN
  have c4 : ⟪x 4 - x 0, N⟫ = Yf x 4 0 * ⟪x 0 - x 1, N⟫ + Yf x 4 1 * ⟪x 2 - x 1, N⟫ + Yf x 4 2 * ⟪x 6 - x 1, N⟫
      - ⟪x 0 - x 1, N⟫ := by
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, hxy]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
  have c1 : ⟪x 1 - x 0, N⟫ = -⟪x 0 - x 1, N⟫ := by
    rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]
  have c6 : ⟪x 6 - x 0, N⟫ = ⟪x 6 - x 1, N⟫ - ⟪x 0 - x 1, N⟫ := by
    rw [show x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) by abel, inner_sub_left]
  have c2 : ⟪x 2 - x 0, N⟫ = ⟪x 2 - x 1, N⟫ - ⟪x 0 - x 1, N⟫ := by
    rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_left]
  have hb2' : 0 < ⟪x 2 - x 0, N⟫ := hb2
  by_contra hle
  push Not at hle
  -- zA = <A,N> <= 0, zC >= 0
  have zA : ⟪x 0 - x 1, N⟫ ≤ 0 := by linarith
  have zC : 0 ≤ ⟪x 6 - x 1, N⟫ := by linarith
  have h6 : ⟪x 6 - x 0, N⟫ ≤ 0 := by linarith
  have hzA : ⟪x 0 - x 1, N⟫ = 0 := by linarith
  have hzC : ⟪x 6 - x 1, N⟫ = 0 := by linarith
  have : 0 < ⟪x 4 - x 0, N⟫ := by
    rw [c4, hzA, hzC]
    have : 0 < ⟪x 2 - x 1, N⟫ := by linarith
    nlinarith only [hb, hb16, hb2, e46, c1, c2, hle]
  linarith

theorem w7_x4 (F : S0xFac 9 s0x_S24 x) :
    0 < omega3 x * Yf x 4 0 - Yf x 4 1 - Yf x 4 2 + 1 := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hwp := omega3_mul_X0 F
  have h3 := b17_frep F 7 3
  have h5 := b17_frep F 7 4
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at h3
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at h5
  have hu : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have h50 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have key : oblX0 x 3 * F.f 7 (x 4) =
      F.f 7 (x 1) * (oblX0 x 3 * (omega3 x * oblX0 x 4 - oblX2 x 4 - oblX6 x 4 + 1)) := by
    linear_combination (oblX0 x 3) * h5 - (oblX0 x 4) * h3 + (-(F.f 7 (x 1) * oblX0 x 4)) * hwp
  have : 0 < omega3 x * oblX0 x 4 - oblX2 x 4 - oblX6 x 4 + 1 := by
    by_contra hn
    push Not at hn
    linarith only [mul_nonneg hp.le (neg_nonneg.2 hn), mul_pos hp (neg_pos.2 hu),
      mul_nonneg (mul_nonneg hp.le (neg_nonneg.2 hn)) (neg_nonneg.2 hu.le),
      mul_pos hp (neg_pos.2 h50), key, hp, hn, hu, h50]
  obtain ⟨a0, a1, a2⟩ := yf_obl F 4
  rw [a0, a1, a2]; exact this

private theorem RD_alg (A B C : ℝ³) (p q r w a b c : ℝ) (hq : q ≤ 1) (hp : 0 < p) (hr : 1 < r)
    (ha : 0 < a) (hAB : ⟪A, B⟫ ≤ 0) (hBC : ⟪B, C⟫ ≤ 0)
    (hH : 0 ≤ ⟪p • A + (q - 1) • B + r • C, A + w • B⟫) (hC : 0 < ⟪C, p • A + (q - 1) • B + r • C⟫)
    (hb : b < w * a) (hc : 1 < c) :
    0 < ⟪p • A + (q - 1) • B + r • C, a • A + b • B + (c - 1) • C⟫ := by
  set R : ℝ³ := p • A + (q - 1) • B + r • C with hR
  have hBR : ⟪B, R⟫ ≤ 0 := by
    rw [hR]; simp only [inner_add_right, real_inner_smul_right]
    rw [real_inner_comm A B]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hp.le hAB,
      mul_nonpos_of_nonpos_of_nonneg (show q - 1 ≤ 0 by linarith) (real_inner_self_nonneg (x := B)),
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r by linarith) hBC, hp, hAB, hq, hr, hBC]
  have hH' : 0 ≤ ⟪R, A⟫ + w * ⟪R, B⟫ := by
    rw [inner_add_right, real_inner_smul_right] at hH; exact hH
  have e : ⟪R, a • A + b • B + (c - 1) • C⟫ = a * ⟪R, A⟫ + b * ⟪R, B⟫ + (c - 1) * ⟪R, C⟫ := by
    simp only [inner_add_right, real_inner_smul_right]
  have hRB : ⟪R, B⟫ ≤ 0 := by rw [real_inner_comm]; exact hBR
  have hRC : 0 < ⟪R, C⟫ := by rw [real_inner_comm]; exact hC
  rw [e]
  linarith only [mul_nonneg ha.le hH', mul_nonneg (sub_nonneg.2 hb.le) (neg_nonneg.2 hRB),
    mul_pos (sub_pos.2 hc) hRC, ha, hH', hb, hRB, hc, hRC]

private theorem RD_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hs : s ≤ 1) :
    0 < ⟪x 3 - x 2, x 4 - x 6⟫ := by
  have hCR := cf_dom hF
  have hr := cf_hr hF
  obtain ⟨hq0, hq0', hp, hH⟩ := A33Rows.crown_pack hCR hr
  have hO : OB1 x := hCR.1
  have hx := hxY F 3
  have eR : x 3 - x 2 = Yf x 3 0 • (x 0 - x 1) + (Yf x 3 1 - 1) • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, hx]; module
  have eD : x 4 - x 6 = Yf x 4 0 • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + (Yf x 4 2 - 1) • (x 6 - x 1) := by
    rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, hxY F 4]; module
  have hC := A33Rows.z6_pos hCR hr
  have hq : Yf x 3 1 ≤ 1 := cf_hq hF
  obtain ⟨hc, -⟩ := cm_facts hF hs
  have ha : 0 < Yf x 4 0 := by
    rw [(yf_obl F 4).1]; exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 4) (by decide)
  have hb : Yf x 4 1 < omega3 x * Yf x 4 0 := by linarith [w7_x4 F]
  rw [eR] at hH hC ⊢
  rw [eD]
  exact RD_alg _ _ _ _ _ _ _ _ _ _ hq hp hr ha hO.1 hO.2.2 hH hC hb hc

/-! ## the D view -/

example : pairsRU 5 [(1, 0), (2, 1), (3, 2), (4, 0)] = true := by decide
example : pairsRU 5 [(0, 1), (2, 1), (3, 2), (4, 0)] = true := by decide
example : pairsRU 4 [(1, 0), (2, 1), (3, 0)] = true := by decide
example : pairsRU 4 [(0, 1), (2, 1), (3, 0)] = true := by decide

private theorem dfac (F : S0xFac 9 s0x_S24 x) (hc : 1 < Yf x 4 2)
    (hmc : Yf x 4 0 + Yf x 4 1 < o5_of x * (Yf x 4 2 - 1)) :
    ⟪F.N 0, x 4 - x 6⟫ < 0 ∧ ⟪F.N 1, x 4 - x 6⟫ < 0 ∧ ⟪F.N 2, x 4 - x 6⟫ < 0 ∧
    ⟪F.N 5, x 4 - x 6⟫ < 0 ∧ ⟪F.N 7, x 4 - x 6⟫ < 0 ∧ 0 < ⟪F.N 3, x 4 - x 6⟫ ∧
    ⟪F.N 4, x 4 - x 6⟫ = 0 ∧ ⟪F.N 8, x 4 - x 6⟫ = 0 ∧ ⟪F.N 4, x 4 - x 0⟫ = 0 := by
  have hf0 : ⟪F.N 0, x 4 - x 6⟫ < 0 := by
    have e4 := b17_frep F 0 4
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e4
    obtain ⟨-, -, y2⟩ := yf_obl F 4
    rw [← y2] at e4
    have h6 := F.neg 0 6 (by decide)
    rw [F.inner_sub]
    linarith only [mul_pos (sub_pos.2 hc) (neg_pos.2 h6), e4, hc, h6]
  have hf1 : ⟪F.N 1, x 4 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 6 (by decide)]; linarith [F.neg 1 4 (by decide)]
  have hf5 : ⟪F.N 5, x 4 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 5 6 (by decide)]; linarith [F.neg 5 4 (by decide)]
  have hf7 : ⟪F.N 7, x 4 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 7 6 (by decide)]; linarith [F.neg 7 4 (by decide)]
  have hf3 : 0 < ⟪F.N 3, x 4 - x 6⟫ := by
    rw [F.inner_sub, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have hf4D : ⟪F.N 4, x 4 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 6 (by decide)]; ring
  have hf4M : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have hf8D : ⟪F.N 8, x 4 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring
  have hf2 : ⟪F.N 2, x 4 - x 6⟫ < 0 := by
    have e4 := b17_frep F 2 4
    have e5 := b17_frep F 2 5
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e4 e5
    rw [F.zero 2 5 (by decide)] at e5
    obtain ⟨a0, a1, a2⟩ := yf_obl F 4
    obtain ⟨d0, d1, d2⟩ := yf_obl F 5
    rw [← a0, ← a1, ← a2] at e4
    rw [← d0, ← d1, ← d2] at e5
    have ho := yf52_mul_o5 F
    have hk5 := yf52_pos' F
    have h1 := F.neg 2 1 (by decide)
    have h6 : F.f 2 (x 6) = (o5_of x + 1) * F.f 2 (x 1) := by
      apply mul_left_cancel₀ hk5.ne'
      linear_combination (-1 : ℝ) * e5 + (-F.f 2 (x 1)) * ho
    rw [h6] at e4
    have : F.f 2 (x 4) - F.f 2 (x 6) =
        F.f 2 (x 1) * (o5_of x * (Yf x 4 2 - 1) - (Yf x 4 0 + Yf x 4 1)) := by
      rw [h6]; linear_combination e4
    rw [F.inner_sub, this]
    exact mul_neg_of_neg_of_pos h1 (by linarith)
  exact ⟨hf0, hf1, hf2, hf5, hf7, hf3, hf4D, hf8D, hf4M⟩

/-- the D-view closer: `3 < 4`, `2 < 3`, `5 < 0` and either `4 < 0` or `0 < 4` (lex, at `(D, -M, N)`). -/
private theorem dclose (F : S0xFac 9 s0x_S24 x) (hc : 1 < Yf x 4 2)
    (hmc : Yf x 4 0 + Yf x 4 1 < o5_of x * (Yf x 4 2 - 1))
    (l34 : LL x (x 4 - x 6) (-(x 4 - x 0)) (x 5 - x 0) 3 4)
    (l23 : LL x (x 4 - x 6) (-(x 4 - x 0)) (x 5 - x 0) 2 3)
    (l50 : LL x (x 4 - x 6) (-(x 4 - x 0)) (x 5 - x 0) 5 0)
    (l04 : LL x (x 4 - x 6) (-(x 4 - x 0)) (x 5 - x 0) 4 0 ∨ LL x (x 4 - x 6) (-(x 4 - x 0)) (x 5 - x 0) 0 4) :
    Gen.LexAny F := by
  obtain ⟨hf0, hf1, hf2, hf5, hf7, hf3, hf4D, hf8D, hf4M⟩ := dfac F hc hmc
  have g4 : LexPos3 (-⟪F.N 4, x 4 - x 6⟫) (-⟪F.N 4, -(x 4 - x 0)⟫) (-⟪F.N 4, x 5 - x 0⟫) :=
    lp_tie2 (by rw [hf4D, neg_zero]) (by rw [inner_neg_right, hf4M]; simp) (neg_pos.2 (f5_n4 F))
  have g8 : LexPos3 (-⟪F.N 8, x 4 - x 6⟫) (-⟪F.N 8, -(x 4 - x 0)⟫) (-⟪F.N 8, x 5 - x 0⟫) :=
    lp_tie (by rw [hf8D, neg_zero]) (by rw [inner_neg_right, neg_neg]; exact n8_F4_pos F)
  have c0 : rimDa ((0 : ℕ) : ZMod 5) = 0 := by decide
  have c1 : rimDa ((1 : ℕ) : ZMod 5) = 4 := by decide
  have c2 : rimDa ((2 : ℕ) : ZMod 5) = 3 := by decide
  have c3 : rimDa ((3 : ℕ) : ZMod 5) = 2 := by decide
  have c4 : rimDa ((4 : ℕ) : ZMod 5) = 5 := by decide
  have d0 : rimDb ((0 : ℕ) : ZMod 4) = 0 := by decide
  have d1 : rimDb ((1 : ℕ) : ZMod 4) = 4 := by decide
  have d2 : rimDb ((2 : ℕ) : ZMod 4) = 3 := by decide
  have d3 : rimDb ((3 : ℕ) : ZMod 4) = 5 := by decide
  rcases lp_or (a := ⟪F.N 6, x 4 - x 6⟫) (b := ⟪F.N 6, -(x 4 - x 0)⟫) (f5_n6 F) with h6 | h6
  · have fU : ∀ t' ∈ ({3, 6} : Finset (Fin 9)), LexPos3 ⟪F.N t', x 4 - x 6⟫ ⟪F.N t', -(x 4 - x 0)⟫ ⟪F.N t', x 5 - x 0⟫ := by
      intro t' ht'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl
      · exact lp_pos hf3
      · exact h6
    have fD : ∀ t' ∈ ({0, 1, 2, 4, 5, 7, 8} : Finset (Fin 9)),
        LexPos3 (-⟪F.N t', x 4 - x 6⟫) (-⟪F.N t', -(x 4 - x 0)⟫) (-⟪F.N t', x 5 - x 0⟫) := by
      intro t' ht'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact lp_neg hf0
      · exact lp_neg hf1
      · exact lp_neg hf2
      · exact g4
      · exact lp_neg hf5
      · exact lp_neg hf7
      · exact g8
    rcases l04 with l | l
    · refine gen_closer F rimDa (by norm_num) rimDa_inj _ _ rimDa_cyc (x 4 - x 6) (-(x 4 - x 0)) (x 5 - x 0)
        fU fD [(1, 0), (2, 1), (3, 2), (4, 0)] ?_ (by decide)
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl
      · simp only [c1, c0]; exact l
      · simp only [c2, c1]; exact l34
      · simp only [c3, c2]; exact l23
      · simp only [c4, c0]; exact l50
    · refine gen_closer F rimDa (by norm_num) rimDa_inj _ _ rimDa_cyc (x 4 - x 6) (-(x 4 - x 0)) (x 5 - x 0)
        fU fD [(0, 1), (2, 1), (3, 2), (4, 0)] ?_ (by decide)
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl
      · simp only [c0, c1]; exact l
      · simp only [c2, c1]; exact l34
      · simp only [c3, c2]; exact l23
      · simp only [c4, c0]; exact l50
  · have fU : ∀ t' ∈ ({3} : Finset (Fin 9)), LexPos3 ⟪F.N t', x 4 - x 6⟫ ⟪F.N t', -(x 4 - x 0)⟫ ⟪F.N t', x 5 - x 0⟫ := by
      intro t' ht'
      simp only [Finset.mem_singleton] at ht'
      subst ht'
      exact lp_pos hf3
    have fD : ∀ t' ∈ ({0, 1, 2, 4, 5, 6, 7, 8} : Finset (Fin 9)),
        LexPos3 (-⟪F.N t', x 4 - x 6⟫) (-⟪F.N t', -(x 4 - x 0)⟫) (-⟪F.N t', x 5 - x 0⟫) := by
      intro t' ht'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact lp_neg hf0
      · exact lp_neg hf1
      · exact lp_neg hf2
      · exact g4
      · exact lp_neg hf5
      · exact h6
      · exact lp_neg hf7
      · exact g8
    rcases l04 with l | l
    · refine gen_closer F rimDb (by norm_num) rimDb_inj _ _ rimDb_cyc (x 4 - x 6) (-(x 4 - x 0)) (x 5 - x 0)
        fU fD [(1, 0), (2, 1), (3, 0)] ?_ (by decide)
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl
      · simp only [d1, d0]; exact l
      · simp only [d2, d1]; exact l34
      · simp only [d3, d0]; exact l50
    · refine gen_closer F rimDb (by norm_num) rimDb_inj _ _ rimDb_cyc (x 4 - x 6) (-(x 4 - x 0)) (x 5 - x 0)
        fU fD [(0, 1), (2, 1), (3, 0)] ?_ (by decide)
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl
      · simp only [d0, d1]; exact l
      · simp only [d2, d1]; exact l34
      · simp only [d3, d0]; exact l50

private theorem ipv (v w : Fin 7) (b : ℝ³) : ⟪x v - x w, b⟫ = ⟪x v, b⟫ - ⟪x w, b⟫ := inner_sub_left _ _ _

private theorem e34v {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
  have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
  rw [this, hx3, sub_smul, one_smul]; abel

/-- **A35 (3a)** the D view: `s < 1`, `F34 >= 0`, `h <= 0` -/
theorem dview_main {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hd : Yf x 5 0 ≤ 1)
    (hs : s ≤ 1) (hb : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫) :
    s < 1 ∧ 0 ≤ ⟪x 3 - x 4, x 4 - x 6⟫ ∧ ⟪x 4 - x 0, x 4 - x 6⟫ ≤ 0 := by
  obtain ⟨hc, hmc⟩ := cm_facts hF hs
  have hx3 := cf_hx3 hF
  have ht := cf_ht hF
  have hn : ⟪x 5 - x 0, x 4 - x 6⟫ ≤ 0 := by
    have e : x 4 - x 6 = (x 4 - x 0) - (x 6 - x 0) := by abel
    rw [e, inner_sub_right, real_inner_comm (x 4 - x 0) (x 5 - x 0), real_inner_comm (x 6 - x 0) (x 5 - x 0)]
    linarith
  have hF34 : ⟪x 3 - x 4, x 4 - x 6⟫ = (s - 1) * ⟪x 4 - x 0, x 4 - x 6⟫ + t * ⟪x 5 - x 0, x 4 - x 6⟫ := by
    rw [e34v hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hMM : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hRD := RD_pos hF hs
  have key : 0 ≤ ⟪x 3 - x 4, x 4 - x 6⟫ ∧ s ≠ 1 := by
    by_contra hcon
    have hcase : ⟪x 3 - x 4, x 4 - x 6⟫ < 0 ∨ s = 1 := by
      by_cases h1 : s = 1
      · exact Or.inr h1
      · left; by_contra h2; exact hcon ⟨not_lt.1 h2, h1⟩
    apply cf_hnl hF
    refine dclose F hc hmc ?_ ?_ ?_ ?_
    · -- 3 < 4
      rcases hcase with h | h1
      · exact ll_of_lt (by rw [ipv] at h; linarith [h])
      · by_cases hF0 : ⟪x 3 - x 4, x 4 - x 6⟫ < 0
        · exact ll_of_lt (by rw [ipv] at hF0; linarith)
        · have hF0' : 0 ≤ ⟪x 3 - x 4, x 4 - x 6⟫ := not_lt.1 hF0
          have hn0 : ⟪x 5 - x 0, x 4 - x 6⟫ = 0 := by
            subst h1
            nlinarith only [mul_nonneg ht.le (neg_nonneg.2 hn), hF0, hF34, ht, hn]
          have hb4 := b4_pos_of_n0 hF hd hn0
          refine ll_of_eq_lt ?_ ?_
          · have : ⟪x 3 - x 4, x 4 - x 6⟫ = 0 := by subst h1; rw [hF34, hn0]; ring
            rw [ipv] at this; linarith
          · have e : ⟪x 3 - x 4, -(x 4 - x 0)⟫ = -(t * ⟪x 4 - x 0, x 5 - x 0⟫) := by
              subst h1
              rw [e34v hx3, inner_neg_right, inner_add_left, real_inner_smul_left, real_inner_smul_left]
              rw [real_inner_comm (x 4 - x 0) (x 5 - x 0)]; ring
            rw [ipv] at e
            linarith only [mul_pos ht hb4, e, ht, hb4]
    · -- 2 < 3
      exact ll_of_lt (by rw [ipv] at hRD; linarith)
    · -- 5 < 0
      rcases hn.lt_or_eq with h | h
      · exact ll_of_lt (by rw [ipv] at h; linarith)
      · have hb4 := b4_pos_of_n0 hF hd h
        refine ll_of_eq_lt (by rw [ipv] at h; linarith) ?_
        have e : ⟪x 5 - x 0, -(x 4 - x 0)⟫ = -⟪x 4 - x 0, x 5 - x 0⟫ := by
          rw [inner_neg_right, real_inner_comm]
        rw [ipv] at e; linarith
    · -- 4 vs 0
      rcases lt_trichotomy ⟪x 4 - x 0, x 4 - x 6⟫ 0 with h | h | h
      · exact Or.inl (ll_of_lt (by rw [ipv] at h; linarith))
      · refine Or.inl (ll_of_eq_lt (by rw [ipv] at h; linarith) ?_)
        have e : ⟪x 4 - x 0, -(x 4 - x 0)⟫ = -⟪x 4 - x 0, x 4 - x 0⟫ := inner_neg_right _ _
        rw [ipv] at e; linarith
      · exact Or.inr (ll_of_lt (by rw [ipv] at h; linarith))
  have hs1 : s < 1 := lt_of_le_of_ne hs key.2
  refine ⟨hs1, key.1, ?_⟩
  by_contra hh
  push Not at hh
  linarith only [mul_pos (sub_pos.2 hs1) hh, mul_nonneg ht.le (neg_nonneg.2 hn), key.1, hF34, hs1,
    hh, ht, hn]

/-- **A35 (12)**: from `Surv35`: `b4 > 0` and `t < 1` -/
theorem b4_t1 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hs1 : s < 1)
    (hF34 : 0 ≤ ⟪x 3 - x 4, x 4 - x 6⟫) (hh : ⟪x 4 - x 0, x 4 - x 6⟫ ≤ 0)
    (hb53 : ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫) :
    0 < ⟪x 4 - x 0, x 5 - x 0⟫ ∧ t < 1 := by
  have hx3 := cf_hx3 hF
  have ht := cf_ht hF
  have hs0 := cf_hs hF
  have hDD : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hMM : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hS := cf_s35 hF
  have hv : x 3 - x 6 = (x 3 - x 4) + (x 4 - x 6) := by abel
  have hMv : 0 ≤ ⟪x 4 - x 0, x 3 - x 6⟫ := by
    rcases hS with h | h
    · exact h
    · exfalso
      have e : ⟪x 4 - x 0, x 3 - x 6⟫ - ⟪x 6 - x 0, x 3 - x 6⟫ = ⟪x 4 - x 6, x 3 - x 6⟫ := by
        rw [← inner_sub_left]; congr 1; abel
      have e2 : ⟪x 4 - x 6, x 3 - x 6⟫ = ⟪x 4 - x 6, x 3 - x 4⟫ + ⟪x 4 - x 6, x 4 - x 6⟫ := by
        rw [hv, inner_add_right]
      rw [real_inner_comm (x 3 - x 4) (x 4 - x 6)] at e2
      linarith
  have e3 : ⟪x 4 - x 0, x 3 - x 6⟫ = (s - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ + t * ⟪x 4 - x 0, x 5 - x 0⟫ +
      ⟪x 4 - x 0, x 4 - x 6⟫ := by
    rw [hv, inner_add_right, e34v hx3, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hb4 : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by
    by_contra h
    push Not at h
    linarith only [mul_pos (sub_pos.2 hs1) hMM, mul_nonneg ht.le (neg_nonneg.2 h), hh, hMv, e3,
      hs1, hMM, ht, h]
  refine ⟨hb4, ?_⟩
  have h3 := b3_eq hx3
  have h55 := inner_F5_pos F
  by_contra h
  push Not at h
  linarith only [mul_pos hs0 hb4, mul_le_mul_of_nonneg_right h h55.le, hb53, h3, hs0, hb4, h, h55]

/-! ## the final closers at `(T, -N, D)` -/

noncomputable def Tstar (x : Fin 7 → ℝ³) : ℝ³ :=
  ⟪x 5 - x 0, x 5 - x 0⟫ • (x 4 - x 0) - ⟪x 4 - x 0, x 5 - x 0⟫ • (x 5 - x 0)

def rimU1 : ZMod 4 → Fin 7 := ![0, 6, 2, 5]
def rimU2 : ZMod 5 → Fin 7 := ![0, 6, 1, 2, 5]
def rimU3 : ZMod 5 → Fin 7 := ![0, 1, 6, 2, 5]
def rimU4 : ZMod 4 → Fin 7 := ![0, 1, 2, 5]
private theorem rimU1_inj : Function.Injective rimU1 := by decide
private theorem rimU2_inj : Function.Injective rimU2 := by decide
private theorem rimU3_inj : Function.Injective rimU3 := by decide
private theorem rimU4_inj : Function.Injective rimU4 := by decide
private theorem rimU1_cyc : S0xCycUD s0x_S24 rimU1 {3, 4, 6, 7} {1, 2, 5} := by decide +kernel
private theorem rimU2_cyc : S0xCycUD s0x_S24 rimU2 {3, 4, 5, 6} {0, 1, 2} := by decide +kernel
private theorem rimU3_cyc : S0xCycUD s0x_S24 rimU3 {1, 3, 6, 7} {0, 2, 5} := by decide +kernel
private theorem rimU4_cyc : S0xCycUD s0x_S24 rimU4 {1, 3, 5, 6} {0, 2} := by decide +kernel
example : pairsRU 4 [(3, 0), (0, 1)] = true := by decide
example : pairsRU 5 [(4, 0), (0, 1), (2, 1), (3, 2)] = true := by decide
example : pairsRU 5 [(4, 0), (0, 1), (1, 2)] = true := by decide
example : pairsRU 4 [(3, 0), (0, 1)] = true := by decide

private theorem pos_comb (s t b4 b5 m κ : ℝ) (hs : 0 < s) (hκ : 0 < κ) (h : κ = s * m + t * κ)
    (hb : s * b4 + t * b5 < b5) : 0 < b5 * m - b4 * κ := by
  have e : s * (b5 * m - b4 * κ) = κ * (b5 - (s * b4 + t * b5)) := by linear_combination (-b5) * h
  have : 0 < s * (b5 * m - b4 * κ) := by rw [e]; exact mul_pos hκ (by linarith)
  exact pos_of_mul_pos_right this hs.le

private theorem pos_comb7 (s t b4 b5 m κ ν : ℝ) (hs : 0 < s) (hν : 0 < ν) (hνκ : ν < κ) (hb5 : 0 < b5)
    (h : κ = s * m + t * ν) (hb : s * b4 + t * b5 < b5) : 0 < b5 * m - b4 * ν := by
  have e : s * (b5 * m - b4 * ν) = b5 * κ - ν * (s * b4 + t * b5) := by linear_combination (-b5) * h
  have : 0 < s * (b5 * m - b4 * ν) := by
    rw [e]; nlinarith [mul_pos hν (sub_pos.2 hb), mul_pos hb5 (sub_pos.2 hνκ)]
  exact pos_of_mul_pos_right this hs.le

private theorem nTs (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, Tstar x⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ * ⟪F.N k, x 4 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ * ⟪F.N k, x 5 - x 0⟫ := by
  unfold Tstar; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]

private theorem lin3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (k : Fin 9) :
    ⟪F.N k, x 3 - x 0⟫ = s * ⟪F.N k, x 4 - x 0⟫ + t * ⟪F.N k, x 5 - x 0⟫ := by
  rw [hx3, inner_add_right, real_inner_smul_right, real_inner_smul_right]

private theorem N_T (x : Fin 7 → ℝ³) : ⟪x 5 - x 0, Tstar x⟫ = 0 := by
  unfold Tstar
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 5 - x 0) (x 4 - x 0)]
  ring

theorem final_closer {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hs1 : s ≤ 1)
    (hb4 : 0 < ⟪x 4 - x 0, x 5 - x 0⟫)
    (hb53 : ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫)
    (hA : ⟪x 0 - x 1, Tstar x⟫ < 0) (hB : ⟪x 2 - x 1, Tstar x⟫ < 0) (hC : 0 < ⟪x 6 - x 1, Tstar x⟫)
    (hN0 : ⟪F.N 0, Tstar x⟫ < 0) : Gen.LexAny F := by
  obtain ⟨hc, hmc⟩ := cm_facts hF hs1
  obtain ⟨hf0, hf1, hf2, hf5, hf7, hf3, hf4D, hf8D, hf4M⟩ := dfac F hc hmc
  have hx3 := cf_hx3 hF
  have hs0 := cf_hs hF
  have h55 := inner_F5_pos F
  have hb3 := b3_eq hx3
  have hbb : s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [← hb3]; exact hb53
  set T := Tstar x with hT
  set d : ℝ³ := -(x 5 - x 0) with hd
  set e : ℝ³ := x 4 - x 6 with he
  -- facet signs
  have f3 : FU F T d e 3 := by
    refine lp_tie2 ?_ ?_ hf3
    · rw [nTs, f4_n3 F, f5_n3 F]; ring
    · rw [hd, inner_neg_right, f5_n3 F, neg_zero]
  have f4 : FU F T d e 4 := by
    refine lp_pos ?_
    rw [nTs, hf4M]; linarith only [mul_pos hb4 (neg_pos.2 (f5_n4 F)), hb4]
  have f6 : FU F T d e 6 := by
    refine lp_pos ?_
    rw [nTs]
    have h := lin3 F hx3 6
    have e1 : ⟪F.N 6, x 3 - x 0⟫ = ⟪F.N 6, x 5 - x 0⟫ := by
      rw [F.inner_sub, F.inner_sub, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]
    rw [e1] at h
    exact pos_comb s t _ _ _ _ hs0 (f5_n6 F) h hbb
  have f7 : FU F T d e 7 := by
    refine lp_pos ?_
    rw [nTs]
    have h := lin3 F hx3 7
    have e1 : ⟪F.N 7, x 3 - x 0⟫ = -F.f 7 (x 0) := by
      rw [F.inner_sub, F.zero 7 3 (by decide)]; ring
    have e2 : ⟪F.N 7, x 5 - x 0⟫ = F.f 7 (x 5) - F.f 7 (x 0) := F.inner_sub 7 5 0
    have h5 := F.neg 7 5 (by decide)
    rw [e1] at h
    exact pos_comb7 s t _ _ _ _ _ hs0 (cf_h7 hF) (by rw [e2]; linarith) h55 h hbb
  have g2 : FD F T d e 2 := by
    refine lp_neg ?_
    rw [nTs, f5_n2 F]; linarith only [mul_neg_of_pos_of_neg h55 (f4_n2 F), h55]
  have g0 : FD F T d e 0 := lp_neg hN0
  have hdl : ∀ k : Fin 9, ⟪F.N k, d⟫ = -⟪F.N k, x 5 - x 0⟫ := fun k => by rw [hd, inner_neg_right]
  -- depth rows
  have l50 : LL x T d e 5 0 := by
    refine ll_of_eq_lt ?_ ?_
    · have := N_T x; rw [ipv] at this; linarith
    · rw [hd, inner_neg_right, inner_neg_right]
      have : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := h55
      rw [ipv] at this; linarith
  have l06 : LL x T d e 0 6 := ll_of_lt (by
    have e1 : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
    have : 0 < ⟪x 6 - x 0, T⟫ := by rw [e1, inner_sub_left]; linarith
    rw [ipv] at this; linarith)
  have l01 : LL x T d e 0 1 := ll_of_lt (by
    have e1 : x 1 - x 0 = -(x 0 - x 1) := by abel
    have : 0 < ⟪x 1 - x 0, T⟫ := by rw [e1, inner_neg_left]; linarith
    rw [ipv] at this; linarith)
  have l16 : LL x T d e 1 6 := ll_of_lt (by rw [ipv] at hC; linarith)
  have l21 : LL x T d e 2 1 := ll_of_lt (by rw [ipv] at hB; linarith)
  have c1 : ∀ (c : ZMod 4 → Fin 7) (i : ℕ), c ((i : ℕ) : ZMod 4) = c ((i : ℕ) : ZMod 4) := fun _ _ => rfl
  have r10 : rimU1 ((0 : ℕ) : ZMod 4) = 0 := by decide
  have r11 : rimU1 ((1 : ℕ) : ZMod 4) = 6 := by decide
  have r13 : rimU1 ((3 : ℕ) : ZMod 4) = 5 := by decide
  have r40 : rimU4 ((0 : ℕ) : ZMod 4) = 0 := by decide
  have r41 : rimU4 ((1 : ℕ) : ZMod 4) = 1 := by decide
  have r43 : rimU4 ((3 : ℕ) : ZMod 4) = 5 := by decide
  have r20 : rimU2 ((0 : ℕ) : ZMod 5) = 0 := by decide
  have r21 : rimU2 ((1 : ℕ) : ZMod 5) = 6 := by decide
  have r22 : rimU2 ((2 : ℕ) : ZMod 5) = 1 := by decide
  have r23 : rimU2 ((3 : ℕ) : ZMod 5) = 2 := by decide
  have r24 : rimU2 ((4 : ℕ) : ZMod 5) = 5 := by decide
  have r30 : rimU3 ((0 : ℕ) : ZMod 5) = 0 := by decide
  have r31 : rimU3 ((1 : ℕ) : ZMod 5) = 1 := by decide
  have r32 : rimU3 ((2 : ℕ) : ZMod 5) = 6 := by decide
  have r34 : rimU3 ((4 : ℕ) : ZMod 5) = 5 := by decide
  have hnd1 : 0 < -⟪F.N 1, e⟫ := neg_pos.2 hf1
  have hnd5 : 0 < -⟪F.N 5, e⟫ := neg_pos.2 hf5
  have o1 := lp_or (a := -⟪F.N 1, T⟫) (b := -⟪F.N 1, d⟫) hnd1
  have o5 := lp_or (a := -⟪F.N 5, T⟫) (b := -⟪F.N 5, d⟫) hnd5
  simp only [neg_neg] at o1 o5
  rcases o1 with g1 | u1 <;> rcases o5 with g5 | u5
  · -- 1 down, 5 down : rim 0625
    refine gen_closer F rimU1 (by norm_num) rimU1_inj _ _ rimU1_cyc T d e ?_ ?_ [(3, 0), (0, 1)] ?_ (by decide)
    · intro t' ht'; simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl | rfl <;> assumption
    · intro t' ht'; simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl <;> assumption
    · intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · simp only [r13, r10]; exact l50
      · simp only [r10, r11]; exact l06
  · -- 1 down, 5 up : rim 06125
    refine gen_closer F rimU2 (by norm_num) rimU2_inj _ _ rimU2_cyc T d e ?_ ?_ [(4, 0), (0, 1), (2, 1), (3, 2)] ?_ (by decide)
    · intro t' ht'; simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl | rfl <;> assumption
    · intro t' ht'; simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl <;> assumption
    · intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl
      · simp only [r24, r20]; exact l50
      · simp only [r20, r21]; exact l06
      · simp only [r22, r21]; exact l16
      · simp only [r23, r22]; exact l21
  · -- 1 up, 5 down : rim 01625
    refine gen_closer F rimU3 (by norm_num) rimU3_inj _ _ rimU3_cyc T d e ?_ ?_ [(4, 0), (0, 1), (1, 2)] ?_ (by decide)
    · intro t' ht'; simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl | rfl <;> assumption
    · intro t' ht'; simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl <;> assumption
    · intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl
      · simp only [r34, r30]; exact l50
      · simp only [r30, r31]; exact l01
      · simp only [r31, r32]; exact l16
  · -- 1 up, 5 up : rim 0125
    refine gen_closer F rimU4 (by norm_num) rimU4_inj _ _ rimU4_cyc T d e ?_ ?_ [(3, 0), (0, 1)] ?_ (by decide)
    · intro t' ht'; simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl | rfl | rfl <;> assumption
    · intro t' ht'; simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      rcases ht' with rfl | rfl <;> assumption
    · intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · simp only [r43, r40]; exact l50
      · simp only [r40, r41]; exact l01

end Minimality.A35

namespace Minimality.A35T

variable {x : Fin 7 → ℝ³}

/-! ## pure algebra -/

private theorem alg17 {s t b4 b5 h n : ℝ} (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (ht1 : t < 1) (hst : 1 < s + t)
    (hb4 : 0 < b4) (hb5 : 0 < b5) (hb : s * b4 + t * b5 < b5) (hh : h ≤ 0)
    (hF : 0 ≤ (s - 1) * h + t * n) : b5 * h - b4 * n ≤ 0 := by
  have h45 : b4 < b5 := by
    by_contra hc; push Not at hc
    nlinarith only [mul_le_mul_of_nonneg_left hc hs.le, mul_pos (sub_pos.2 ht1) hb5, hs, hb, hs1,
      ht1, hc, hst, hb4]
  have hf : 0 < t * b5 - (1 - s) * b4 := by
    linarith only [mul_nonneg (sub_pos.2 hs1).le (sub_pos.2 h45).le,
      mul_pos (show 0 < t - (1 - s) by linarith) hb5, hst, hs1, h45, hb5]
  have h1 : t * (b5 * h - b4 * n) ≤ h * (t * b5 - (1 - s) * b4) := by
    linarith only [mul_le_mul_of_nonneg_left (show (1 - s) * h ≤ t * n by linarith) hb4.le,
      hF, hb4]
  have h2 : h * (t * b5 - (1 - s) * b4) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hh hf.le
  by_contra hc; push Not at hc
  linarith only [mul_pos ht hc, h1, h2, ht, hc]

private theorem algA {a b c d e f A0 B0 C0 : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : d ≤ 1) (he : 0 < e)
    (hec : b * f < e * (c - 1)) (hN : (d - 1) * A0 + e * B0 + f * C0 = 0)
    (hDT : a * A0 + b * B0 + (c - 1) * C0 ≤ 0) (hMT : 0 < (a - 1) * A0 + b * B0 + c * C0) : A0 < 0 := by
  by_contra hA; push Not at hA
  have hCA : 0 < C0 - A0 := by linarith only [hDT, hMT]
  have hC : 0 < C0 := by linarith
  have key : e * (a * A0 + b * B0 + (c - 1) * C0) = (e * a + b * (1 - d)) * A0 + (e * (c - 1) - b * f) * C0 := by
    linear_combination b * hN
  have : 0 < (e * a + b * (1 - d)) * A0 + (e * (c - 1) - b * f) * C0 := by
    have h1 : 0 ≤ (e * a + b * (1 - d)) * A0 :=
      mul_nonneg (by linarith only [mul_pos he ha, mul_nonneg hb.le (sub_nonneg.2 hd), he, ha, hb, hd]) hA
    have h2 : 0 < (e * (c - 1) - b * f) * C0 := mul_pos (by linarith) hC
    linarith
  linarith only [mul_nonneg he.le (neg_nonneg.2 hDT), key, this, he, hDT]

private theorem algK {g i j k w Y : ℝ} (hg : 0 < g) (hw : 0 < w) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hGa : w * i + w * j + w ^ 2 * k ≤ g) (hmir : g + j ≤ w * (Y + j)) :
    w * (g * k + i * j) ≤ g * Y - j ^ 2 := by
  have hgj : 0 ≤ g - w * j := by linarith only [mul_nonneg hw.le hi, mul_nonneg (sq_nonneg w) hk, hGa, hw, hi, hk]
  have e : w * (g * Y - j ^ 2 - w * (g * k + i * j)) =
      g * (w * Y - g - j + w * j) + g * (g - w * i - w * j - w ^ 2 * k) + w * i * (g - w * j) + j * (g - w * j) := by
    ring
  have h1 : 0 ≤ g * (w * Y - g - j + w * j) := mul_nonneg hg.le (by linarith only [hmir])
  have h2 : 0 ≤ g * (g - w * i - w * j - w ^ 2 * k) := mul_nonneg hg.le (by linarith only [hGa])
  have h3 : 0 ≤ w * i * (g - w * j) := mul_nonneg (mul_nonneg hw.le hi) hgj
  have h4 : 0 ≤ j * (g - w * j) := mul_nonneg hj hgj
  have : 0 ≤ w * (g * Y - j ^ 2 - w * (g * k + i * j)) := by rw [e]; linarith
  have := nonneg_of_mul_nonneg_right this hw
  linarith

private theorem algGa {g ab ac bb bc w p q r : ℝ} (hr : 0 < r) (hq : q ≤ 1) (hw : 0 < w) (hwp : w * p = q + r - 1)
    (hH : 0 ≤ p * (g + w * ab) + (q - 1) * (ab + w * bb) + r * (ac + w * bc))
    (hH2 : 0 ≤ g + 2 * w * ab + w ^ 2 * bb) :
    w * (-ab) + w * (-ac) + w ^ 2 * (-bc) ≤ g := by
  have e : w * (p * (g + w * ab) + (q - 1) * (ab + w * bb) + r * (ac + w * bc)) =
      r * (g - w * (-ab) - w * (-ac) - w ^ 2 * (-bc)) - (1 - q) * (g + 2 * w * ab + w ^ 2 * bb) := by
    linear_combination (g + w * ab) * hwp
  have h1 : 0 ≤ r * (g - w * (-ab) - w * (-ac) - w ^ 2 * (-bc)) := by
    have := mul_nonneg hw.le hH
    have := mul_nonneg (sub_nonneg.2 hq) hH2
    nlinarith
  have := nonneg_of_mul_nonneg_right h1 hr
  linarith

private theorem algC {g i j k w Y α β γ A0 C0 : ℝ} (hg : 0 < g) (hY : 0 < Y) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hk : 0 ≤ k) (hK : w * (g * k + i * j) ≤ g * Y - j ^ 2) (hγ : 0 < γ) (hβ : β < w * γ)
    (hA0 : A0 = g * α - i * β - j * γ) (hC0 : C0 = -j * α - k * β + Y * γ) (hA : A0 < 0) : 0 < C0 := by
  have e : g * C0 = (g * Y - j ^ 2) * γ - (g * k + i * j) * β - j * A0 := by
    rw [hC0, hA0]; ring
  have hq : 0 ≤ g * k + i * j := by positivity
  have hmain : 0 < (g * Y - j ^ 2) * γ - (g * k + i * j) * β - j * A0 := by
    rcases hj.lt_or_eq with hj' | hj'
    · linarith only [mul_nonneg (sub_nonneg.2 hK) hγ.le, mul_nonneg hq (sub_pos.2 hβ).le, mul_pos hj' (neg_pos.2 hA), hK, hγ, hq, hβ, hj', hA]
    · subst hj'
      rcases hq.lt_or_eq with hq' | hq'
      · linarith only [mul_nonneg (sub_nonneg.2 hK) hγ.le, mul_pos hq' (sub_pos.2 hβ), hK, hγ, hq', hβ]
      · have h0 : g * k + i * 0 = 0 := hq'.symm
        rw [h0]; linarith only [mul_pos (mul_pos hg hY) hγ, hg, hY, hγ]
  have : 0 < g * C0 := by rw [e]; exact hmain
  exact pos_of_mul_pos_right this hg.le

private theorem algGam {s t b4 b5 c f r : ℝ} (hs : 0 < s) (hb5 : 0 < b5) (hf : 0 < f) (hb : s * b4 + t * b5 < b5)
    (hrf : f ≤ r) (hr : r = s * c + t * f) : 0 < b5 * c - b4 * f := by
  have h1 : (1 - t) * f ≤ s * c := by linarith
  have h2 : 0 < f * ((1 - t) * b5 - s * b4) := mul_pos hf (by linarith)
  have : 0 < s * (b5 * c - b4 * f) := by
    linarith only [mul_le_mul_of_nonneg_left h1 hb5.le, h2, h1, hb5]
  exact pos_of_mul_pos_right this hs.le

private theorem algBeta {w a b c e f b4 b5 : ℝ} (hw : 0 < w) (ha : a < 1) (hc : 1 < c) (he : 0 < e)
    (hb4 : 0 < b4) (hec : b * f < e * (c - 1)) (hb7 : b < w * a - (c - 1)) (hγ : 0 < b5 * c - b4 * f) :
    b5 * b - b4 * e < w * (b5 * c - b4 * f) := by
  have hbw : b < w * c := by nlinarith only [hc, hb7, hw, ha]
  have h1 : c * (b5 * b - b4 * e) < b * (b5 * c - b4 * f) := by
    linarith only [mul_pos hb4 (show 0 < e * c - b * f by nlinarith), he, hec, hb4]
  have h2 : b * (b5 * c - b4 * f) < c * (w * (b5 * c - b4 * f)) := by nlinarith [mul_pos (sub_pos.2 hbw) hγ]
  have : c * (b5 * b - b4 * e) < c * (w * (b5 * c - b4 * f)) := by linarith
  exact lt_of_mul_lt_mul_left this (by linarith)

/-! ## abstract-vector core -/

private theorem ipf (A B C : ℝ³) (p q r u v z : ℝ) :
    ⟪p • A + q • B + r • C, u • A + v • B + z • C⟫ = p * u * ⟪A, A⟫ + (p * v + q * u) * ⟪A, B⟫ +
      (p * z + r * u) * ⟪A, C⟫ + q * v * ⟪B, B⟫ + (q * z + r * v) * ⟪B, C⟫ + r * z * ⟪C, C⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm A B, real_inner_comm A C, real_inner_comm B C]
  ring

private theorem core (A B C M N D T : ℝ³) {a b c d e f p q r w s t b4 b5 : ℝ}
    (hM : M = (a - 1) • A + b • B + c • C) (hN : N = (d - 1) • A + e • B + f • C)
    (hD : D = a • A + b • B + (c - 1) • C) (hT : T = b5 • M - b4 • N)
    (hb4e : b4 = ⟪M, N⟫) (hb5e : b5 = ⟪N, N⟫)
    (ha : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hc : 1 < c) (hd : d ≤ 1) (he : 0 < e) (hf : 0 < f)
    (hec : b * f < e * (c - 1)) (hb7 : b < w * a - (c - 1)) (hw : 0 < w)
    (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (ht1 : t < 1) (hst : 1 < s + t) (hrf : f ≤ r)
    (hr3 : r = s * c + t * f)
    (hb4 : 0 < b4) (hb5 : 0 < b5) (hb : s * b4 + t * b5 < b5)
    (hh : ⟪M, D⟫ ≤ 0) (hF34 : 0 ≤ (s - 1) * ⟪M, D⟫ + t * ⟪N, D⟫)
    (hT0 : T ≠ 0)
    (hab : ⟪A, B⟫ ≤ 0) (hac : ⟪A, C⟫ ≤ 0) (hbc : ⟪B, C⟫ ≤ 0) (hg : 0 < ⟪A, A⟫) (hY : 0 < ⟪C, C⟫)
    (hmir : ⟪A, A⟫ - ⟪A, C⟫ ≤ w * (⟪C, C⟫ - ⟪A, C⟫))
    (hRH : 0 ≤ ⟪p • A + (q - 1) • B + r • C, A + w • B⟫) (hwp : w * p = q + r - 1) (hq : q ≤ 1)
    (hr : 0 < r) :
    ⟪A, T⟫ < 0 ∧ ⟪B, T⟫ < 0 ∧ 0 < ⟪C, T⟫ ∧ ⟪N, T⟫ = 0 ∧ 0 < ⟪M, T⟫ := by
  have hNT : ⟪N, T⟫ = 0 := by
    rw [hT, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm M N, ← hb4e,
      ← hb5e]; ring
  have hTT : ⟪T, T⟫ = b5 * ⟪M, T⟫ := by
    have : ⟪T, T⟫ = b5 * ⟪M, T⟫ - b4 * ⟪N, T⟫ := by
      have h : ⟪b5 • M - b4 • N, T⟫ = b5 * ⟪M, T⟫ - b4 * ⟪N, T⟫ := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
      rw [← hT] at h; exact h
    rw [this, hNT]; ring
  have hMT : 0 < ⟪M, T⟫ := by
    have := real_inner_self_pos.2 hT0
    rw [hTT] at this
    exact pos_of_mul_pos_right this hb5.le
  have hDT : ⟪D, T⟫ = b5 * ⟪M, D⟫ - b4 * ⟪N, D⟫ := by
    rw [hT, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm M D,
      real_inner_comm N D]
  have hDTle : ⟪D, T⟫ ≤ 0 := by rw [hDT]; exact alg17 hs hs1 ht ht1 hst hb4 hb5 hb hh hF34
  -- coordinates of T
  have hTc : T = (b5 * (a - 1) - b4 * (d - 1)) • A + (b5 * b - b4 * e) • B + (b5 * c - b4 * f) • C := by
    rw [hT, hM, hN]; module
  have hA0 : ⟪A, T⟫ = ⟪A, A⟫ * (b5 * (a - 1) - b4 * (d - 1)) + ⟪A, B⟫ * (b5 * b - b4 * e) +
      ⟪A, C⟫ * (b5 * c - b4 * f) := by
    have h := ipf A B C 1 0 0 (b5 * (a - 1) - b4 * (d - 1)) (b5 * b - b4 * e) (b5 * c - b4 * f)
    simp only [one_smul, zero_smul, add_zero] at h
    rw [hTc]; linear_combination h
  have hC0 : ⟪C, T⟫ = ⟪A, C⟫ * (b5 * (a - 1) - b4 * (d - 1)) + ⟪B, C⟫ * (b5 * b - b4 * e) +
      ⟪C, C⟫ * (b5 * c - b4 * f) := by
    have h := ipf A B C 0 0 1 (b5 * (a - 1) - b4 * (d - 1)) (b5 * b - b4 * e) (b5 * c - b4 * f)
    simp only [one_smul, zero_smul, zero_add, add_zero] at h
    rw [hTc]; linear_combination h
  have hNr : ⟪N, T⟫ = (d - 1) * ⟪A, T⟫ + e * ⟪B, T⟫ + f * ⟪C, T⟫ := by
    conv_lhs => rw [hN]
    simp only [inner_add_left, real_inner_smul_left]
  have hDr : ⟪D, T⟫ = a * ⟪A, T⟫ + b * ⟪B, T⟫ + (c - 1) * ⟪C, T⟫ := by
    conv_lhs => rw [hD]
    simp only [inner_add_left, real_inner_smul_left]
  have hMr : ⟪M, T⟫ = (a - 1) * ⟪A, T⟫ + b * ⟪B, T⟫ + c * ⟪C, T⟫ := by
    conv_lhs => rw [hM]
    simp only [inner_add_left, real_inner_smul_left]
  have hA : ⟪A, T⟫ < 0 :=
    algA ha hb0 hd he hec (by rw [← hNr]; exact hNT) (by rw [← hDr]; exact hDTle) (by rw [← hMr]; exact hMT)
  -- Gram inequalities
  have hH2 : 0 ≤ ⟪A, A⟫ + 2 * w * ⟪A, B⟫ + w ^ 2 * ⟪B, B⟫ := by
    have := real_inner_self_nonneg (x := A + w • B)
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm A B] at this
    linarith
  have hRH' : 0 ≤ p * (⟪A, A⟫ + w * ⟪A, B⟫) + (q - 1) * (⟪A, B⟫ + w * ⟪B, B⟫) + r * (⟪A, C⟫ + w * ⟪B, C⟫) := by
    have h := ipf A B C p (q - 1) r 1 w 0
    simp only [one_smul, zero_smul, add_zero] at h
    rw [h] at hRH
    linarith
  have hGa := algGa hr hq hw hwp hRH' hH2
  have hK := algK (g := ⟪A, A⟫) (i := -⟪A, B⟫) (j := -⟪A, C⟫) (k := -⟪B, C⟫) (w := w) (Y := ⟪C, C⟫) hg hw
    (by linarith only [hab, hac, hbc, hGa, hmir]) (by linarith only [hab, hac, hbc, hGa, hmir]) (by linarith only [hab, hac, hbc, hGa, hmir]) (by linarith only [hab, hac, hbc, hGa, hmir]) (by linarith only [hab, hac, hbc, hGa, hmir])
  have hγ := algGam hs hb5 hf hb hrf hr3
  have hβ := algBeta hw ha1 hc he hb4 hec hb7 hγ
  have hC := algC (g := ⟪A, A⟫) (i := -⟪A, B⟫) (j := -⟪A, C⟫) (k := -⟪B, C⟫) (w := w) (Y := ⟪C, C⟫)
    (α := b5 * (a - 1) - b4 * (d - 1)) (β := b5 * b - b4 * e) (γ := b5 * c - b4 * f)
    (A0 := ⟪A, T⟫) (C0 := ⟪C, T⟫) hg hY (by linarith only [hab, hac, hbc]) (by linarith only [hab, hac, hbc]) (by linarith only [hab, hac, hbc]) hK hγ hβ
    (by rw [hA0]; ring) (by rw [hC0]; ring) hA
  have hB : ⟪B, T⟫ < 0 := by
    have h1 : e * ⟪B, T⟫ = (1 - d) * ⟪A, T⟫ - f * ⟪C, T⟫ := by
      have := hNT; rw [hNr] at this; linarith
    have h2 : e * ⟪B, T⟫ < 0 := by
      rw [h1]
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hd) hA.le
      have := mul_pos hf hC
      linarith
    exact neg_of_mul_neg_right h2 he.le
  exact ⟨hA, hB, hC, hNT, hMT⟩

/-! ## geometry -/

private theorem f7_support (F : S0xFac 9 s0x_S24 x) :
    Yf x 4 1 < omega3 x * Yf x 4 0 - (Yf x 4 2 - 1) := by
  have hp : 0 < Yf x 3 0 := B17Bridge.p_pos F
  have hwp := B17Bridge.w_mul_p F
  have i3 : ⟪F.N 7, x 3 - x 1⟫ = Yf x 3 0 * ⟪F.N 7, x 0 - x 1⟫ + Yf x 3 1 * ⟪F.N 7, x 2 - x 1⟫ +
      Yf x 3 2 * ⟪F.N 7, x 6 - x 1⟫ := by
    rw [hxY F 3]; simp only [inner_add_right, real_inner_smul_right]
  have i4 : ⟪F.N 7, x 4 - x 1⟫ = Yf x 4 0 * ⟪F.N 7, x 0 - x 1⟫ + Yf x 4 1 * ⟪F.N 7, x 2 - x 1⟫ +
      Yf x 4 2 * ⟪F.N 7, x 6 - x 1⟫ := by
    rw [hxY F 4]; simp only [inner_add_right, real_inner_smul_right]
  simp only [A33Rows.nv F 7] at i3 i4
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at i3
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at i4
  have hα : F.f 7 (x 0) - F.f 7 (x 1) = omega3 x * F.f 7 (x 1) := by
    have : Yf x 3 0 * ((F.f 7 (x 0) - F.f 7 (x 1)) - omega3 x * F.f 7 (x 1)) = 0 := by
      linear_combination (-1) * i3 - F.f 7 (x 1) * hwp
    have := (mul_eq_zero.1 this).resolve_left hp.ne'
    linarith
  have h1 := F.neg 7 1 (by decide)
  have h4 := F.neg 7 4 (by decide)
  have e : F.f 7 (x 4) = F.f 7 (x 1) * (1 + omega3 x * Yf x 4 0 - Yf x 4 1 - Yf x 4 2) := by
    linear_combination i4 + Yf x 4 0 * hα
  rw [e] at h4
  by_contra hc; push Not at hc
  linarith only [mul_nonneg_of_nonpos_of_nonpos h1.le (show 1 + omega3 x * Yf x 4 0 - Yf x 4 1 - Yf x 4 2 ≤ 0 by linarith),
    hc, h4, h1]

/-- the rescaled perpendicular view `T* = b5 M - b4 N` -/
noncomputable def Tv (x : Fin 7 → ℝ³) : ℝ³ :=
  ⟪x 5 - x 0, x 5 - x 0⟫ • (x 4 - x 0) - ⟪x 4 - x 0, x 5 - x 0⟫ • (x 5 - x 0)

private theorem T_all {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hd : Yf x 5 0 ≤ 1) (hs1 : s < 1)
    (ha1 : Yf x 4 0 < 1) (hb4 : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) (ht1 : t < 1)
    (hb53 : ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫)
    (hh : ⟪x 4 - x 0, x 4 - x 6⟫ ≤ 0)
    (hF34 : 0 ≤ ⟪x 3 - x 4, x 4 - x 6⟫) :
    ⟪x 0 - x 1, Tv x⟫ < 0 ∧ ⟪x 2 - x 1, Tv x⟫ < 0 ∧ 0 < ⟪x 6 - x 1, Tv x⟫ ∧ ⟪x 5 - x 0, Tv x⟫ = 0 ∧
      0 < ⟪x 4 - x 0, Tv x⟫ ∧ ⟪F.N 0, Tv x⟫ < 0 := by
  have hCR := cf_dom hF
  have hO : OB1 x := hCR.1
  have hs := cf_hs hF
  have ht := cf_ht hF
  have hx3 := cf_hx3 hF
  have hr := cf_hr hF
  have hq := cf_hq hF
  have hst := B17.hst_of_fac F hx3 hs ht
  have hw := w_pos hCR
  obtain ⟨-, -, hp, hH⟩ := A33Rows.crown_pack hCR hr
  have hwp := w_mul_p F
  have hT := Minimality.T24.M4.type24OfFac F
  obtain ⟨a0, a1, a2⟩ := yf_obl F 4
  obtain ⟨d0, d1, d2⟩ := yf_obl F 5
  have ha : 0 < Yf x 4 0 := by rw [a0]; exact hT.X0_pos (v := 4) (by decide)
  have hb0 : 0 < Yf x 4 1 := by rw [a1]; exact hT.X2_pos (v := 4) (by decide)
  have he : 0 < Yf x 5 1 := by rw [d1]; exact hT.X2_pos (v := 5) (by decide)
  have hf : 0 < Yf x 5 2 := by rw [d2]; exact hT.X6_pos (v := 5) (by decide)
  have h8 : 0 ≤ ⟪F.N 8, x 5 - x 0⟫ := ((n8_F5_sign F hx3 ht).2.1 hs1).le
  obtain ⟨hc, hm⟩ := c_m_of_n8E F hr (B17.m_r_gt F (cf_h2 hF)) (n8E_nonneg hF h8)
  have ho := yf52_mul_o5 F
  have hec : Yf x 4 1 * Yf x 5 2 < Yf x 5 1 * (Yf x 4 2 - 1) := by
    have h1 : Yf x 5 2 * (Yf x 4 0 + Yf x 4 1) < Yf x 5 2 * (o5_of x * (Yf x 4 2 - 1)) :=
      mul_lt_mul_of_pos_left hm hf
    have h2 : Yf x 5 2 * (o5_of x * (Yf x 4 2 - 1)) = (Yf x 5 0 + Yf x 5 1 - 1) * (Yf x 4 2 - 1) := by
      rw [← ho]; ring
    have h3 : (Yf x 5 0 + Yf x 5 1 - 1) * (Yf x 4 2 - 1) ≤ Yf x 5 1 * (Yf x 4 2 - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith only [mul_pos ha hf, h1, h2, h3, ha, hf]
  have hb7 := f7_support F
  have hFCF : ¬ T24.Z0.FacetCellF F := hCR.2.1.1.2.1
  obtain ⟨-, hfr⟩ := C2Asm.nocell_bq_fr F hs ht hx3 hFCF
  have hrf : Yf x 5 2 ≤ Yf x 3 2 := by rw [d2, (yf_obl F 3).2.2]; exact hfr
  have hr3 : Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
    have := (Minimality.TailTauPos.frame_eqs F hs ht hx3).2.2
    have e : t * Yf x 5 2 = Yf x 3 2 - s * Yf x 4 2 := this
    linarith
  have hb3 := b3_eq hx3
  have hb5 := inner_F5_pos F
  have hb : s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [← hb3]; exact hb53
  have vM : x 4 - x 0 = (Yf x 4 0 - 1) • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, hxY F 4]; module
  have vN : x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, hxY F 5]; module
  have vD : x 4 - x 6 = Yf x 4 0 • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + (Yf x 4 2 - 1) • (x 6 - x 1) := by
    rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, hxY F 4]; module
  have vR : x 3 - x 2 = Yf x 3 0 • (x 0 - x 1) + (Yf x 3 1 - 1) • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, hxY F 3]; module
  have hxinj := Minimality.H24.SAT.inj_of_fac F
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hxinj.ne (by decide)))
  have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hxinj.ne (by decide)))
  have hmir := (mirror_rows hCR hq).1
  have hF34' : 0 ≤ (s - 1) * ⟪x 4 - x 0, x 4 - x 6⟫ + t * ⟪x 5 - x 0, x 4 - x 6⟫ := by
    have e : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
      have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
      rw [this, hx3, sub_smul, one_smul]; abel
    rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hF34
    exact hF34
  have hT0 : Tv x ≠ 0 := by
    intro h0
    have h4M : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
      rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
    have e : ⟪F.N 4, Tv x⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ * ⟪F.N 4, x 4 - x 0⟫ -
        ⟪x 4 - x 0, x 5 - x 0⟫ * ⟪F.N 4, x 5 - x 0⟫ := by
      unfold Tv; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    rw [h0, inner_zero_right, h4M] at e
    linarith only [mul_pos hb4 (neg_pos.2 (f5_n4 F)), e, hb4]
  have key := core (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (x 4 - x 0) (x 5 - x 0) (x 4 - x 6) (Tv x)
    (b4 := ⟪x 4 - x 0, x 5 - x 0⟫) (b5 := ⟪x 5 - x 0, x 5 - x 0⟫) (w := omega3 x) (r := Yf x 3 2)
    (p := Yf x 3 0) (q := Yf x 3 1) (s := s) (t := t)
    vM vN vD rfl rfl rfl ha ha1 hb0 hc hd he hf hec hb7 hw hs hs1 ht ht1 hst hrf hr3 hb4 hb5 hb hh hF34' hT0
    hO.1 hO.2.1 hO.2.2 hg hY hmir (by rw [← vR]; exact hH) hwp hq (by linarith)
  obtain ⟨k1, k2, k3, k4, k5⟩ := key
  refine ⟨k1, k2, k3, k4, k5, ?_⟩
  -- facet 0
  have hγ := algGam hs hb5 hf hb hrf hr3
  have e4 := b17_frep F 0 4
  have e5 := b17_frep F 0 5
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e4 e5
  rw [← a2] at e4
  rw [← d2] at e5
  have n0M : ⟪F.N 0, x 4 - x 0⟫ = Yf x 4 2 * F.f 0 (x 6) := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith
  have n0N : ⟪F.N 0, x 5 - x 0⟫ = Yf x 5 2 * F.f 0 (x 6) := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith only [e5]
  have h6 := F.neg 0 6 (by decide)
  have : ⟪F.N 0, Tv x⟫ = (⟪x 5 - x 0, x 5 - x 0⟫ * Yf x 4 2 - ⟪x 4 - x 0, x 5 - x 0⟫ * Yf x 5 2) * F.f 0 (x 6) := by
    simp only [Tv, inner_sub_right, real_inner_smul_right, n0M, n0N]; ring
  rw [this]
  exact mul_neg_of_pos_of_neg hγ h6

theorem T_signs {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hd : Yf x 5 0 ≤ 1) (hs1 : s < 1)
    (ha1 : Yf x 4 0 < 1) (hb4 : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) (ht1 : t < 1)
    (hb53 : ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫)
    (hh : ⟪x 4 - x 0, x 4 - x 6⟫ ≤ 0)
    (hF34 : 0 ≤ ⟪x 3 - x 4, x 4 - x 6⟫) :
    ⟪x 0 - x 1, Tv x⟫ < 0 ∧ ⟪x 2 - x 1, Tv x⟫ < 0 ∧ 0 < ⟪x 6 - x 1, Tv x⟫ ∧ ⟪x 5 - x 0, Tv x⟫ = 0 ∧
      0 < ⟪x 4 - x 0, Tv x⟫ := by
  obtain ⟨a, b, c, d, e, -⟩ := T_all hF hd hs1 ha1 hb4 ht1 hb53 hh hF34
  exact ⟨a, b, c, d, e⟩

theorem T_n0 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hd : Yf x 5 0 ≤ 1) (hs1 : s < 1)
    (ha1 : Yf x 4 0 < 1) (hb4 : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) (ht1 : t < 1)
    (hb53 : ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫)
    (hh : ⟪x 4 - x 0, x 4 - x 6⟫ ≤ 0)
    (hF34 : 0 ≤ ⟪x 3 - x 4, x 4 - x 6⟫) : ⟪F.N 0, Tv x⟫ < 0 :=
  (T_all hF hd hs1 ha1 hb4 ht1 hb53 hh hF34).2.2.2.2.2

end Minimality.A35T

namespace Minimality.A35M

variable {x : Fin 7 → ℝ³}

example : pairsRU 5 [(0, 1), (1, 2), (4, 3), (0, 4)] = true := by decide
example : pairsRU 5 [(0, 4), (4, 3), (3, 2), (2, 1)] = true := by decide

private theorem llz {b d e : ℝ³} {w : Fin 7} (h : 0 < ⟪x w - x 0, b⟫) : LL x b d e 0 w := by
  refine llb x ?_
  rw [sub_self, inner_zero_left]; exact h

private theorem ll_tie2 {b d e : ℝ³} {v w : Fin 7} (h0 : ⟪x v - x 0, b⟫ = ⟪x w - x 0, b⟫)
    (h1 : ⟪x v - x 0, d⟫ < ⟪x w - x 0, d⟫) : LL x b d e v w :=
  ll_of_eq_lt (by simp only [inner_sub_left] at h0; linarith) (by simp only [inner_sub_left] at h1; linarith)

/-- `n6(M), n7(M) > 0` for `t < 1` -/
private theorem n67_M (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht1 : t < 1) (ht : 0 < t) :
    0 < ⟪F.N 6, x 4 - x 0⟫ ∧ 0 < ⟪F.N 7, x 4 - x 0⟫ := by
  have e := congrArg (fun y => ⟪F.N 6, y⟫) hx3
  have e' := congrArg (fun y => ⟪F.N 7, y⟫) hx3
  simp only [inner_add_right, real_inner_smul_right] at e e'
  rw [F.inner_sub, F.zero 6 3 (by decide)] at e
  rw [F.inner_sub, F.zero 7 3 (by decide)] at e'
  have i65 : ⟪F.N 6, x 5 - x 0⟫ = -F.f 6 (x 0) := by
    rw [F.inner_sub, F.zero 6 5 (by decide)]; ring
  have i75 : ⟪F.N 7, x 5 - x 0⟫ = F.f 7 (x 5) - F.f 7 (x 0) := F.inner_sub 7 5 0
  rw [i65] at e
  rw [i75] at e'
  have h60 := F.neg 6 0 (by decide)
  have h70 := F.neg 7 0 (by decide)
  have h75 := F.neg 7 5 (by decide)
  constructor
  · by_contra hc; push Not at hc
    linarith only [mul_nonneg hs.le (neg_nonneg.2 hc), mul_pos (sub_pos.2 ht1) (neg_pos.2 h60), e,
      hs, hc, ht1, h60]
  · by_contra hc; push Not at hc
    linarith only [mul_nonneg hs.le (neg_nonneg.2 hc), mul_pos (sub_pos.2 ht1) (neg_pos.2 h70),
      mul_pos ht (neg_pos.2 h75), e', hs, hc, ht1, h70, ht, h75]

private theorem n5_M (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, x 4 - x 0⟫ = (Yf x 4 0 - 1) * F.f 5 (x 0) := by
  have e := b17_frep F 5 4
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  obtain ⟨y0, y1, y2⟩ := yf_obl F 4
  rw [← y0, ← y1, ← y2] at e
  rw [F.inner_sub]; linear_combination e

/-- facet signs of the view `(M, D, N)`, `a >= 1`, `t < 1` -/
private theorem M_view_facets (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1)
    (ha : 1 ≤ Yf x 4 0) :
    (∀ t' ∈ ({3, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N t', x 4 - x 0⟫ ⟪F.N t', x 4 - x 6⟫ ⟪F.N t', x 5 - x 0⟫) ∧
    (∀ t' ∈ ({0, 1, 2, 4, 5} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t', x 4 - x 0⟫) (-⟪F.N t', x 4 - x 6⟫) (-⟪F.N t', x 5 - x 0⟫)) := by
  obtain ⟨h6, h7⟩ := n67_M F hx3 hs ht1 ht
  have hf3 : 0 < ⟪F.N 3, x 4 - x 6⟫ := by
    rw [F.inner_sub, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have hf5 : ⟪F.N 5, x 4 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 5 6 (by decide)]; linarith [F.neg 5 4 (by decide)]
  have hf4D : ⟪F.N 4, x 4 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 6 (by decide)]; ring
  have hf4M : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have hf3M : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have hf0 : ⟪F.N 0, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 4 (by decide)]
  have hf1 : ⟪F.N 1, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 4 (by decide)]
  constructor
  · intro t' ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl
    · exact lp_tie hf3M hf3
    · exact lp_pos h6
    · exact lp_pos h7
    · exact lp_pos (n8_F4_pos F)
  · intro t' ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg hf0
    · exact lp_neg hf1
    · exact lp_neg (f4_n2 F)
    · exact lp_tie2 (by rw [hf4M, neg_zero]) (by rw [hf4D, neg_zero]) (neg_pos.2 (f5_n4 F))
    · have e := n5_M F
      have h50 := F.neg 5 0 (by decide)
      rcases ha.lt_or_eq with h | h
      · exact lp_pos (by rw [e]; linarith only [mul_pos (sub_pos.2 h) (neg_pos.2 h50), h, h50])
      · refine lp_tie (by rw [e, ← h]; ring) ?_
        linarith

/-- (14): `<x5 - x0, M> < <x2 - x0, M>` -/
private theorem m52 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t)
    (hb4 : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) :
    ⟪x 5 - x 0, x 4 - x 0⟫ < ⟪x 2 - x 0, x 4 - x 0⟫ := by
  have hCR := cf_dom hF
  have hO : OB1 x := hCR.1
  have hb2 := cf_hb2 hF
  have hr := cf_hr hF
  -- e_rows_strict data
  obtain ⟨hq, hk, h2, hA, hs⟩ := A11.crown_data_of_rgt1 hCR hr
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hlt := cf_e52 hF
  have hEE : ⟪x 5 - x 0, x 2 - x 0⟫ < ⟪x 2 - x 0, x 2 - x 0⟫ := by
    simp only [inner_sub_left] at hlt ⊢; linarith
  have hE0 : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  -- decomposition
  set lam : ℝ := ⟪x 2 - x 0, x 5 - x 0⟫ / ⟪x 2 - x 0, x 2 - x 0⟫ with hlam
  have hl0 : 0 < lam := div_pos hb2 hE0
  have hl1 : lam < 1 := by
    rw [hlam, div_lt_one hE0, real_inner_comm]; exact hEE
  have hN2E : ⟪F.N 2, x 2 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  have hW2 : ⟪F.N 2, Wn x⟫ = 0 := by
    rw [Wn, real_inner_smul_right, n2_V025_zero F, mul_zero]
  have hWE : ⟪x 2 - x 0, Wn x⟫ = 0 := by
    rw [Wn, real_inner_smul_right, inner_neg_right, v025_perp_20', neg_zero, mul_zero]
  have hW3 := cf_ws3 hF
  have hWne : Wn x ≠ 0 := fun h => by rw [h, inner_zero_right] at hW3; exact lt_irrefl _ hW3
  have hN2ne : F.N 2 ≠ 0 := fun h => by
    have := nn24 F 2; rw [h, inner_zero_left] at this; exact lt_irrefl _ this
  have hEne : x 2 - x 0 ≠ 0 := sub_ne_zero.2 ((Minimality.H24.SAT.inj_of_fac F).ne (by decide))
  have hEZ : ⟪x 2 - x 0, (x 5 - x 0) - lam • (x 2 - x 0)⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hlam]; field_simp; ring
  have h2Z : ⟪F.N 2, (x 5 - x 0) - lam • (x 2 - x 0)⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hN2E, f5_n2 F]; ring
  have hEN2 : ⟪x 2 - x 0, F.N 2⟫ = 0 := by rw [real_inner_comm]; exact hN2E
  have hZ := A31Red.p9_orth3 hEne hN2ne hWne hEN2 hWE hW2 hEZ h2Z
  set κ : ℝ := ⟪Wn x, (x 5 - x 0) - lam • (x 2 - x 0)⟫ / ⟪Wn x, Wn x⟫ with hκ
  have hn3 : ⟪F.N 3, (x 5 - x 0) - lam • (x 2 - x 0)⟫ = κ * ⟪F.N 3, Wn x⟫ := by
    conv_lhs => rw [hZ]
    rw [real_inner_smul_right]
  have hN3E : ⟪F.N 3, x 2 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)]
  have hn3' : 0 < ⟪F.N 3, (x 5 - x 0) - lam • (x 2 - x 0)⟫ := by
    rw [inner_sub_right, real_inner_smul_right, f5_n3 F]; nlinarith only [hl0, hN3E]
  have hκ0 : 0 < κ := by
    rw [hn3] at hn3'
    by_contra hc; push Not at hc
    linarith only [mul_nonneg (neg_nonneg.2 hc) hW3.le, hn3', hc, hW3]
  have hMZ : ⟪x 4 - x 0, x 5 - x 0⟫ = κ * ⟪x 4 - x 0, Wn x⟫ + lam * ⟪x 4 - x 0, x 2 - x 0⟫ := by
    have e : x 5 - x 0 = κ • Wn x + lam • (x 2 - x 0) := by
      have : (x 5 - x 0) - lam • (x 2 - x 0) = κ • Wn x := hZ
      rw [← this]; abel
    rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hM := cf_mW hF
  have hME : 0 < ⟪x 4 - x 0, x 2 - x 0⟫ := by
    by_contra hc; push Not at hc
    linarith only [mul_nonneg hκ0.le (neg_nonneg.2 hM), mul_nonneg hl0.le (neg_nonneg.2 hc), hb4,
      hMZ, hκ0, hM, hl0, hc]
  have c1 := real_inner_comm (x 4 - x 0) (x 5 - x 0)
  have c2 := real_inner_comm (x 4 - x 0) (x 2 - x 0)
  linarith only [mul_nonneg hκ0.le (neg_nonneg.2 hM), mul_pos (sub_pos.2 hl1) hME, hMZ, c1, c2,
    hκ0, hM, hl1, hME]

private theorem m62 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (h9 : P9 x) :
    ⟪x 2 - x 0, x 4 - x 0⟫ < ⟪x 6 - x 0, x 4 - x 0⟫ := by
  obtain ⟨α, β, γ, hα, hβ, hγ, H⟩ := A31Red.p9_18 hF h9
  have e := (H (x 6 - x 2)).2.1
  have h8 : 0 < ⟪F.N 8, x 6 - x 2⟫ := by
    rw [F.inner_sub, F.zero 8 6 (by decide)]; linarith [F.neg 8 2 (by decide)]
  have e2 : ⟪x 6 - x 2, x 4 - x 0⟫ = ⟪x 6 - x 0, x 4 - x 0⟫ - ⟪x 2 - x 0, x 4 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  rw [real_inner_comm] at e
  linarith only [mul_pos hβ h8, e, e2, hβ, h8]

theorem a_lt_one {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t)
    (hs1 : s < 1) (hb4 : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) (ht1 : t < 1)
    (hh : ⟪x 4 - x 0, x 4 - x 6⟫ ≤ 0) (hn : ⟪x 5 - x 0, x 4 - x 6⟫ ≤ 0)
    (hF34 : 0 ≤ ⟪x 3 - x 4, x 4 - x 6⟫) : Yf x 4 0 < 1 := by
  by_contra ha; push Not at ha
  have hx3 := cf_hx3 hF
  have hs := cf_hs hF
  have ht := cf_ht hF
  obtain ⟨hfU, hfD⟩ := M_view_facets F hx3 hs ht ht1 ha
  have c0 : rimN ((0 : ℕ) : ZMod 5) = 0 := by decide
  have c1 : rimN ((1 : ℕ) : ZMod 5) = 4 := by decide
  have c2 : rimN ((2 : ℕ) : ZMod 5) = 6 := by decide
  have c3 : rimN ((3 : ℕ) : ZMod 5) = 2 := by decide
  have c4 : rimN ((4 : ℕ) : ZMod 5) = 5 := by decide
  have hMM : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hDD : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have h52 := m52 hF hb4
  have hb4' : 0 < ⟪x 5 - x 0, x 4 - x 0⟫ := by rw [real_inner_comm]; exact hb4
  have hx6 : x 6 - x 0 = (x 4 - x 0) - (x 4 - x 6) := by abel
  have hhc : ⟪x 4 - x 6, x 4 - x 0⟫ = ⟪x 4 - x 0, x 4 - x 6⟫ := real_inner_comm _ _
  rcases hh.lt_or_eq with hlt | heq
  · refine cf_hnl hF (gen_closer F rimN (by norm_num) rimN_inj _ _ rimN_cyc (x 4 - x 0) (x 4 - x 6)
      (x 5 - x 0) hfU hfD [(0, 1), (1, 2), (4, 3), (0, 4)] ?_ (by decide))
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simp only [c0, c1]; exact llz hMM
    · simp only [c1, c2]; refine llb x ?_
      rw [hx6, inner_sub_left (x 4 - x 0) (x 4 - x 6)]; linarith
    · simp only [c4, c3]; exact llb x h52
    · simp only [c0, c4]; exact llz hb4'
  · -- h = 0
    have hDM : ⟪x 4 - x 6, x 4 - x 0⟫ = 0 := by rw [hhc]; exact heq
    have e34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
      have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
      rw [this, hx3, sub_smul, one_smul]; abel
    have hF34' : 0 ≤ t * ⟪x 5 - x 0, x 4 - x 6⟫ := by
      rw [e34, inner_add_left, real_inner_smul_left, real_inner_smul_left, heq] at hF34
      linarith
    have hn0 : ⟪x 5 - x 0, x 4 - x 6⟫ = 0 := by
      by_contra hc
      have : ⟪x 5 - x 0, x 4 - x 6⟫ < 0 := lt_of_le_of_ne hn hc
      linarith only [mul_pos ht (neg_pos.2 this), hF34', ht, this]
    have hDN : ⟪x 4 - x 6, x 5 - x 0⟫ = 0 := by rw [real_inner_comm]; exact hn0
    have h9 := h0_reduce hF hs1.le ((n8_F5_sign F hx3 ht).2.1 hs1).le hDM hDN
    have h62 := m62 hF h9
    refine cf_hnl hF (gen_closer F rimN (by norm_num) rimN_inj _ _ rimN_cyc (x 4 - x 0) (x 4 - x 6)
      (x 5 - x 0) hfU hfD [(0, 4), (4, 3), (3, 2), (2, 1)] ?_ (by decide))
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simp only [c0, c4]; exact llz hb4'
    · simp only [c4, c3]; exact llb x h52
    · simp only [c3, c2]; exact llb x h62
    · simp only [c2, c1]
      refine ll_tie2 ?_ ?_
      · rw [hx6, inner_sub_left (x 4 - x 0) (x 4 - x 6), hhc, heq]; ring
      · rw [hx6, inner_sub_left (x 4 - x 0) (x 4 - x 6)]; linarith

end Minimality.A35M

namespace Minimality.A35

variable {x : Fin 7 → ℝ³}

/-! ## assembly -/

theorem d1res_open38 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : CrownFacts x F s t) (hd : Yf x 5 0 ≤ 1)
    (hs : s ≤ 1) (hb : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫) : Open38 x := by
  by_contra hO
  have hCR := cf_dom hF
  obtain ⟨r3, -⟩ := A33Rows.rows hCR (cf_hr hF)
  have hb53 : ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    by_contra h
    have h' := not_lt.1 h
    exact hO (open38_of (le_trans h' r3) h')
  obtain ⟨hs1, hF34, hh⟩ := dview_main hF hd hs hb
  obtain ⟨hb4, ht1⟩ := b4_t1 hF hs1 hF34 hh hb53
  have hn : ⟪x 5 - x 0, x 4 - x 6⟫ ≤ 0 := by
    have e : x 4 - x 6 = (x 4 - x 0) - (x 6 - x 0) := by abel
    rw [e, inner_sub_right, real_inner_comm (x 4 - x 0) (x 5 - x 0), real_inner_comm (x 6 - x 0) (x 5 - x 0)]
    linarith
  have ha1 := A35M.a_lt_one hF hs1 hb4 ht1 hh hn hF34
  obtain ⟨hA, hB, hC, -, -⟩ := A35T.T_signs hF hd hs1 ha1 hb4 ht1 hb53 hh hF34
  have hN0 := A35T.T_n0 hF hd hs1 ha1 hb4 ht1 hb53 hh hF34
  have eT : Tstar x = A35T.Tv x := rfl
  rw [← eT] at hA hB hC hN0
  exact cf_hnl hF (final_closer hF hs hb4 hb53 hA hB hC hN0)

/-! ## wrappers in the root leaf shapes -/

theorem leafP9 (h38 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResOpen38 x F s t) :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), B17Facts x F s t → 1 < Yf x 5 0 → s < 1 →
      P9 x → False :=
  fun x F s t hF hd hs hp => h38 x F s t hF (p9_open38 hF hd hs hp)

theorem leafD1 (h38 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), ResOpen38 x F s t) :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), B17Facts x F s t → Yf x 5 0 ≤ 1 →
      D1Exc x F s → s ≤ 1 → ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫ → False :=
  fun x F s t hF hd _ hs hb => h38 x F s t hF (d1res_open38 (crownFacts_of_b17 hF) hd hs hb)

end Minimality.A35
