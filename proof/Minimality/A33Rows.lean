module

public import Minimality.Edge02
public import Minimality.A31Red

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37
open Minimality.Crown38

namespace Minimality.A33Rows

variable {x : Fin 7 → ℝ³}

/-! ## (1a) key fact (2): `(x3 - x6) . R > 0` -/

theorem key2_alg (A B C : ℝ³) (p q r w : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 1) (hr : 1 < r) (hw : 0 < w)
    (hwp : w * p = q + r - 1) (hp : 0 < p)
    (hAB : ⟪A, B⟫ ≤ 0) (hBC : ⟪B, C⟫ ≤ 0)
    (hH : 0 ≤ ⟪p • A + (q - 1) • B + r • C, A + w • B⟫)
    (hC : 0 < ⟪C, p • A + (q - 1) • B + r • C⟫) :
    0 < ⟪p • A + q • B + (r - 1) • C, p • A + (q - 1) • B + r • C⟫ := by
  set R : ℝ³ := p • A + (q - 1) • B + r • C with hR
  have hBR : ⟪B, R⟫ ≤ 0 := by
    rw [hR]; simp only [inner_add_right, real_inner_smul_right]
    rw [real_inner_comm A B]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hp.le hAB,
      mul_nonpos_of_nonpos_of_nonneg (show q - 1 ≤ 0 by linarith) (real_inner_self_nonneg (x := B)),
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r by linarith) hBC, hp, hAB, hq, hr, hBC]
  have hH' : 0 ≤ ⟪R, A⟫ + w * ⟪R, B⟫ := by
    rw [inner_add_right, real_inner_smul_right] at hH; exact hH
  have hAR : 0 ≤ ⟪A, R⟫ := by
    have c1 := real_inner_comm R A
    have c2 := real_inner_comm B R
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hw.le hBR, hH', c1, hw, hBR, c2]
  have hP : 0 < ⟪A + w • C, R⟫ := by
    rw [inner_add_left, real_inner_smul_left]
    linarith only [mul_pos hw hC, hAR, hw, hC]
  have hv : w • (p • A + q • B + (r - 1) • C) = q • (A + w • B) + (r - 1) • (A + w • C) := by
    linear_combination (norm := module) hwp • A
  have e : w * ⟪p • A + q • B + (r - 1) • C, R⟫ = q * ⟪A + w • B, R⟫ + (r - 1) * ⟪A + w • C, R⟫ := by
    rw [← real_inner_smul_left, hv, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hH2 : 0 ≤ ⟪A + w • B, R⟫ := by rw [real_inner_comm]; exact hH
  have : 0 < w * ⟪p • A + q • B + (r - 1) • C, R⟫ := by
    rw [e]; linarith only [mul_nonneg hq0 hH2, mul_pos (sub_pos.2 hr) hP, hq0, hH2, hr, hP]
  exact pos_of_mul_pos_right this hw.le

/-- the crown data used throughout. -/
theorem crown_pack {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : 1 < Yf x 3 2) :
    oblX2 x 3 ≤ 1 ∧ 0 < oblX2 x 3 ∧ 0 < Yf x 3 0 ∧
    0 ≤ ⟪x 3 - x 2, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ := by
  obtain ⟨hq, -, -, hA, -⟩ := Minimality.A11.crown_data_of_rgt1 hCR hr
  have h31 := (yf_obl F 3).2.1
  refine ⟨by rw [← h31]; exact hq, by rw [← h31]; rw [h31]; exact (Minimality.T24.M4.type24OfFac F).X2_pos (v := 3) (by decide), p_pos F, ?_⟩
  have h := hA.2.1
  have e : (x 0 - x 1) + omega3 x • (x 2 - x 1) = bE9 x := by simp [bE9, capView]
  rw [e, inner_sub_left]; linarith

theorem z6_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : 1 < Yf x 3 2) :
    0 < ⟪x 6 - x 1, x 3 - x 2⟫ := by
  obtain ⟨hq, -, -, -⟩ := crown_pack hCR hr
  have hq' : Yf x 3 1 ≤ 1 := by rw [Wire60.yq F]; exact hq
  exact Edge02.z6u_pos_of_row F hCR.1 hq (mirror_rows hCR hq').1

theorem key_z36 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : 1 < Yf x 3 2) :
    0 < ⟪x 3 - x 6, x 3 - x 2⟫ := by
  obtain ⟨hq, hq0, hp, hH⟩ := crown_pack hCR hr
  have hq' : Yf x 3 1 ≤ 1 := by rw [Wire60.yq F]; exact hq
  have hO : OB1 x := hCR.1
  have h31 := (yf_obl F 3).2.1
  have hx := hxY F 3
  have eR : x 3 - x 2 = Yf x 3 0 • (x 0 - x 1) + (Yf x 3 1 - 1) • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, hx]; module
  have eT : x 3 - x 6 = Yf x 3 0 • (x 0 - x 1) + Yf x 3 1 • (x 2 - x 1) + (Yf x 3 2 - 1) • (x 6 - x 1) := by
    rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, hx]; module
  have hC := z6_pos hCR hr
  rw [eR] at hH hC ⊢
  rw [eT]
  exact key2_alg _ _ _ _ _ _ _ (by rw [Wire60.yq F]; exact hq0.le) hq' hr (w_pos hCR) (w_mul_p F) hp hO.1 hO.2.2 hH hC

/-! ## (1b) the closer at the view `(x3 - x2, x6 - x2, x0 - x2)`, rim `1-0-5-3-6` -/

theorem nv (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (a b : Fin 7) :
    ⟪F.N t, x a - x b⟫ = F.f t (x a) - F.f t (x b) := (F.hN t _ _).symm

theorem e23_closer (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1)
    (h05 : LL x (x 3 - x 2) (x 6 - x 2) (x 0 - x 2) 0 5)
    (h16 : ⟪x 1, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫) (h63 : ⟪x 6, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫) :
    Gen.LexAny F := by
  have l16 : LL x (x 3 - x 2) (x 6 - x 2) (x 0 - x 2) 1 6 := ll_of_lt h16
  have l63 : LL x (x 3 - x 2) (x 6 - x 2) (x 0 - x 2) 6 3 := ll_of_lt h63
  refine gen_closer F U36.c10536 (by norm_num) U36.c10536_inj _ _ U36.c10536_cyc (x 3 - x 2) (x 6 - x 2)
    (x 0 - x 2) ?_ ?_ [(1, 2), (0, 4), (4, 3)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · have h2 := F.neg 1 2 (by decide)
      rcases hq.lt_or_eq with hq | hq
      · exact Or.inl (by rw [U36.n1_eq]; exact mul_pos (by linarith) (by linarith))
      · refine Or.inr ⟨by rw [U36.n1_eq, hq]; ring, Or.inl ?_⟩
        rw [nv, F.zero 1 6 (by decide)]; linarith
    · exact Or.inl (U36.n3_pos F)
    · exact Or.inl (U36.n8_pos F)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 (U36.n0_neg F))
    · exact Or.inl (neg_pos.2 (U36.n2_neg F))
    · exact Or.inl (neg_pos.2 (U36.n5_neg F))
    · refine Or.inr ⟨by rw [U36.nb_eq, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]; ring, Or.inl ?_⟩
      rw [nv, F.zero 6 2 (by decide)]; linarith [F.neg 6 6 (by decide)]
    · refine Or.inr ⟨by rw [U36.nb_eq, F.zero 7 3 (by decide), F.zero 7 2 (by decide)]; ring,
        Or.inr ⟨by rw [nv, F.zero 7 6 (by decide), F.zero 7 2 (by decide)]; ring, ?_⟩⟩
      rw [U36.nd_eq, F.zero 7 2 (by decide)]; linarith [F.neg 7 0 (by decide)]
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> assumption

/-! ## (2) rows (5) -/

private theorem diff_id {F : S0xFac 9 s0x_S24 x} :
    ⟪x 5 - x 0, x 3 - x 2⟫ = Yf x 3 0 * ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ +
      (1 - Yf x 3 1) * ⟪x 5 - x 0, x 6 - x 2⟫ := by
  have := Edge02.b3_sub_b2_eq F (x := x)
  rw [(yf_obl F 3).1, (yf_obl F 3).2.1]; exact this

theorem rows_N {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : 1 < Yf x 3 2) :
    ⟪x 5 - x 0, x 3 - x 2⟫ ≤ 0 ∧ ⟪x 5 - x 0, x 6 - x 2⟫ ≤ 0 := by
  have hnl : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  obtain ⟨hq, hq0, hp, -⟩ := crown_pack hCR hr
  have hq' : Yf x 3 1 ≤ 1 := by rw [Wire60.yq F]; exact hq
  have hcap := (mirror_rows hCR hq').2
  have h16 : ⟪x 1, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫ := by
    have := z6_pos hCR hr; rw [inner_sub_left] at this; linarith
  have h63 : ⟪x 6, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by
    have := key_z36 hCR hr; rw [inner_sub_left] at this; linarith
  have h1 : ⟪x 5 - x 0, x 3 - x 2⟫ ≤ 0 := by
    by_contra h
    push Not at h
    refine hnl (e23_closer F hq (ll_of_lt ?_) h16 h63)
    have := inner_sub_left (x 5) (x 0) (x 3 - x 2) (𝕜 := ℝ)
    linarith
  refine ⟨h1, ?_⟩
  by_contra h
  push Not at h
  have e := diff_id (F := F) (x := x)
  have hN0 : ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := by
    have := mul_nonneg hp.le hcap
    have := mul_nonneg (sub_nonneg.2 hq') h.le
    exact le_antisymm h1 (by rw [e]; linarith)
  refine hnl (e23_closer F hq (ll_of_eq_lt ?_ ?_) h16 h63)
  · have := inner_sub_left (x 5) (x 0) (x 3 - x 2) (𝕜 := ℝ)
    linarith
  · have := inner_sub_left (x 5) (x 0) (x 6 - x 2) (𝕜 := ℝ)
    linarith

theorem d_eq (a b : Fin 7) (N : ℝ³) :
    ⟪N, x a - x b⟫ = ⟪x a - x 0, N⟫ - ⟪x b - x 0, N⟫ := by
  rw [real_inner_comm (x a - x b) N, ← inner_sub_left]; congr 1; abel

/-- **(5)**: `CoreRestDomain ∧ r > 1 ⟹ b3 ≤ b2 ∧ b6 ≤ b2` (`b_k = (x_k - x0).(x5 - x0)`). -/
theorem rows {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : 1 < Yf x 3 2) :
    ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ := by
  obtain ⟨h1, h2⟩ := rows_N hCR hr
  rw [d_eq 3 2] at h1
  rw [d_eq 6 2] at h2
  constructor <;> linarith

/-- **(6)** equality addendum: `b6 = b2`, `b2 > 0` give `b5 < b2 = b3`. -/
theorem eq_add {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : 1 < Yf x 3 2)
    (hb2 : 0 < ⟪x 2 - x 0, x 5 - x 0⟫) (h : ⟪x 6 - x 0, x 5 - x 0⟫ = ⟪x 2 - x 0, x 5 - x 0⟫) :
    ⟪x 5 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 3 - x 0, x 5 - x 0⟫ = ⟪x 2 - x 0, x 5 - x 0⟫ := by
  obtain ⟨hq, hq0, hp, hcap⟩ := crown_pack hCR hr
  have hq' : Yf x 3 1 ≤ 1 := by rw [Wire60.yq F]; exact hq
  have hw := w_pos hCR
  have hcap' := (mirror_rows hCR hq').2
  obtain ⟨h1, -⟩ := rows_N hCR hr
  have e := diff_id (F := F) (x := x)
  have h62 : ⟪x 5 - x 0, x 6 - x 2⟫ = 0 := by rw [d_eq 6 2]; linarith
  rw [h62, mul_zero, add_zero] at e
  have hX : ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ = 0 := by
    have : Yf x 3 0 * ⟪x 5 - x 0, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ = 0 :=
      le_antisymm (by linarith) (mul_nonneg hp.le hcap')
    exact (mul_eq_zero.1 this).resolve_left hp.ne'
  have hR0 : ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := by rw [e, hX, mul_zero]
  refine ⟨?_, ?_⟩
  swap
  · rw [d_eq 3 2] at hR0; linarith
  -- b5 < b2
  have iA : ⟪x 5 - x 0, x 0 - x 1⟫ = -(omega3 x) * ⟪x 5 - x 0, x 6 - x 1⟫ := by
    rw [inner_add_right, real_inner_smul_right] at hX; linarith
  have iB : ⟪x 5 - x 0, x 2 - x 1⟫ = ⟪x 5 - x 0, x 6 - x 1⟫ := by
    have e2 : ⟪x 5 - x 0, x 2 - x 0⟫ = ⟪x 5 - x 0, x 6 - x 0⟫ := by
      rw [real_inner_comm (x 2 - x 0), real_inner_comm (x 6 - x 0)]; exact h.symm
    have s2 : ⟪x 5 - x 0, x 2 - x 0⟫ = ⟪x 5 - x 0, x 2 - x 1⟫ - ⟪x 5 - x 0, x 0 - x 1⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    have s6 : ⟪x 5 - x 0, x 6 - x 0⟫ = ⟪x 5 - x 0, x 6 - x 1⟫ - ⟪x 5 - x 0, x 0 - x 1⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    linarith
  set c := ⟪x 5 - x 0, x 6 - x 1⟫ with hc
  have hb2' : ⟪x 2 - x 0, x 5 - x 0⟫ = (1 + omega3 x) * c := by
    rw [← real_inner_comm (x 2 - x 0) (x 5 - x 0)]
    have a1 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
    rw [a1, inner_sub_right, iA, iB]; ring
  have hcpos : 0 < c := by
    rw [hb2'] at hb2
    exact pos_of_mul_pos_right hb2 (by linarith)
  -- facet 7
  have z2 := F.zero 7 2 (by decide)
  have z3 := F.zero 7 3 (by decide)
  have z6 := F.zero 7 6 (by decide)
  have n1 := F.neg 7 1 (by decide)
  have n5 := F.neg 7 5 (by decide)
  have i3 : ⟪F.N 7, x 3 - x 1⟫ = Yf x 3 0 * ⟪F.N 7, x 0 - x 1⟫ + Yf x 3 1 * ⟪F.N 7, x 2 - x 1⟫ +
      Yf x 3 2 * ⟪F.N 7, x 6 - x 1⟫ := by
    rw [hxY F 3]; simp only [inner_add_right, real_inner_smul_right]
  have i5 : ⟪F.N 7, x 5 - x 1⟫ = Yf x 5 0 * ⟪F.N 7, x 0 - x 1⟫ + Yf x 5 1 * ⟪F.N 7, x 2 - x 1⟫ +
      Yf x 5 2 * ⟪F.N 7, x 6 - x 1⟫ := by
    rw [hxY F 5]; simp only [inner_add_right, real_inner_smul_right]
  simp only [nv F 7] at i3 i5
  rw [z2, z3, z6] at *
  have hwp := w_mul_p F
  have hα : F.f 7 (x 0) - F.f 7 (x 1) = omega3 x * F.f 7 (x 1) := by
    have : Yf x 3 0 * ((F.f 7 (x 0) - F.f 7 (x 1)) - omega3 x * F.f 7 (x 1)) = 0 := by
      linear_combination (-1) * i3 - F.f 7 (x 1) * hwp
    have := (mul_eq_zero.1 this).resolve_left hp.ne'
    linarith
  rw [hα] at i5
  have hu : (-(omega3 x) * Yf x 5 0 + Yf x 5 1 + Yf x 5 2) < 1 := by
    by_contra hu; push Not at hu
    linarith only [mul_nonneg (sub_nonneg.2 hu) (neg_nonneg.2 n1.le), n5, i5, hu, n1]
  have b5e : ⟪x 5 - x 0, x 5 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 1⟫ - ⟪x 5 - x 0, x 0 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  have b5f : ⟪x 5 - x 0, x 5 - x 1⟫ = Yf x 5 0 * ⟪x 5 - x 0, x 0 - x 1⟫ + Yf x 5 1 * ⟪x 5 - x 0, x 2 - x 1⟫ +
      Yf x 5 2 * ⟪x 5 - x 0, x 6 - x 1⟫ := by
    rw [hxY F 5]; simp only [inner_add_right, real_inner_smul_right]
  rw [b5e, b5f, iA, iB, hb2']
  linarith only [mul_pos hcpos (sub_pos.2 hu), hcpos, hu]

private theorem d_eq2 (a b : Fin 7) (N : ℝ³) :
    ⟪x a - x b, N⟫ = ⟪x a - x 0, N⟫ - ⟪x b - x 0, N⟫ := by
  rw [← inner_sub_left]; congr 1; abel

/-- **(8)**: on either crown (`CoreRestDomain`, `r > 1`), `b2 > 0`: `b3 ≤ b6 ⟹ b5 < b2 = b3 = b6`. -/
private theorem eight {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : 1 < Yf x 3 2)
    (hb2 : 0 < ⟪x 2 - x 0, x 5 - x 0⟫) (h : ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫) :
    ⟪x 5 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 3 - x 0, x 5 - x 0⟫ = ⟪x 2 - x 0, x 5 - x 0⟫ ∧
      ⟪x 6 - x 0, x 5 - x 0⟫ = ⟪x 2 - x 0, x 5 - x 0⟫ := by
  obtain ⟨hq, hq0, hp, -⟩ := crown_pack hCR hr
  have hq' : Yf x 3 1 ≤ 1 := by rw [Wire60.yq F]; exact hq
  have hcap' := (mirror_rows hCR hq').2
  obtain ⟨r3, r6⟩ := rows hCR hr
  have e := diff_id (F := F) (x := x)
  rw [d_eq 3 2, d_eq 6 2] at e
  have h6 : ⟪x 6 - x 0, x 5 - x 0⟫ = ⟪x 2 - x 0, x 5 - x 0⟫ := by
    have hq1 : 0 < Yf x 3 1 := by rw [Wire60.yq F]; exact hq0
    have h1 := mul_nonneg hp.le hcap'
    have h2 := mul_nonneg hq1.le (sub_nonneg.2 r6)
    have h3 : Yf x 3 1 * (⟪x 2 - x 0, x 5 - x 0⟫ - ⟪x 6 - x 0, x 5 - x 0⟫) = 0 := by linarith only [h2, h, e, h1]
    have := (mul_eq_zero.1 h3).resolve_left hq1.ne'
    linarith
  obtain ⟨a, b⟩ := eq_add hCR hr hb2 h6
  exact ⟨a, b, h6⟩

theorem open38_of_b3_le_b6 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : 1 < Yf x 3 2) (hb2 : 0 < ⟪x 2 - x 0, x 5 - x 0⟫)
    (h : ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫) : Open38 x := by
  obtain ⟨a, b, -⟩ := eight hCR hr hb2 h
  refine ⟨?_, ?_⟩
  · rw [d_eq2 5 2]; linarith
  · rw [d_eq2 3 5]; linarith

/-! ## (3) P8 and P11 are impossible -/

theorem p8_false {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t) (h : P8 x) : False := by
  obtain ⟨-, -, h6, h5⟩ := h
  have := (eq_add (facts_dom hF) (facts_hr hF) (facts_hb2 hF) h6).1
  linarith

theorem p11_false {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t) (h : P11 x) : False := by
  obtain ⟨-, h6, h5, -⟩ := h
  have := (eq_add (facts_dom hF) (facts_hr hF) (facts_hb2 hF) h6).1
  linarith

/-! ## (4) `d ≤ 1`, `s > 1` gives `Open38` -/

theorem d1_s_gt_open38 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t) (hd : Yf x 5 0 ≤ 1)
    (hs : 1 < s) : Open38 x := by
  by_cases hb : ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫
  · exact d1_gt_of_b17 hF hd hs hb
  · exact open38_of_b3_le_b6 (facts_dom hF) (facts_hr hF) (facts_hb2 hF) (not_lt.1 hb)

/-! ## wrappers for the root leaves -/

/-- `d > 1`, `s = 1`: `P11 ∨ P8 ∨ P9` is impossible outright. -/
theorem leaf_s1_full {F : S0xFac 9 s0x_S24 x} {s t : ℝ} :
    B17Facts x F s t → 1 < Yf x 5 0 → s = 1 → P11 x ∨ P8 x ∨ P9 x → False := by
  intro hF _ hs h
  rcases h with h | h | h
  · exact p11_false hF h
  · exact p8_false hF h
  · exact A31Red.p9_s1_false (crownFacts_of_b17 hF) h hs

/-- `d > 1`, `s < 1`: `P8 ∨ P9` reduces to `P9` alone. -/
theorem leaf_lt_P9 {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hP9 : B17Facts x F s t → 1 < Yf x 5 0 → s < 1 → P9 x → False) :
    B17Facts x F s t → 1 < Yf x 5 0 → s < 1 → P8 x ∨ P9 x → False := by
  intro hF hd hs h
  rcases h with h | h
  · exact p8_false hF h
  · exact hP9 hF hd hs h

/-- `D1Exc` without its `s > 1` part and without the `s = 1 ∧ n8.E < 0` part. -/
theorem d1exc_le {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : B17Facts x F s t) (hd : Yf x 5 0 ≤ 1)
    (h : D1Exc x F s) : Open38 x ∨ (s ≤ 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫) := by
  rcases A31Red.d1exc_two hF h with ⟨hs, _⟩ | h2
  · exact Or.inl (d1_s_gt_open38 hF hd hs)
  · exact Or.inr h2

end Minimality.A33Rows
