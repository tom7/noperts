module

public import Minimality.Type29.Row18

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.P1A205
open Minimality.H29.Row18

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

set_option maxHeartbeats 4000000 in
/-- Row18.rim036415 with f1, f5 lex and z36 lex. -/
private theorem rim036415L (N : NF29 x) {q q2 q3 : ℝ³}
    (f0 : 0 < ⟪(s0x_fac29 N.facets).N 0, q⟫)
    (f1 : 0 < ⟪(s0x_fac29 N.facets).N 1, q⟫ ∨
      (⟪(s0x_fac29 N.facets).N 1, q⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N 1, q2⟫))
    (f2 : ⟪(s0x_fac29 N.facets).N 2, q⟫ = 0) (f2' : 0 < ⟪(s0x_fac29 N.facets).N 2, q2⟫)
    (f3 : ⟪(s0x_fac29 N.facets).N 3, q⟫ < 0)
    (f4 : 0 < ⟪(s0x_fac29 N.facets).N 4, q⟫)
    (f5 : ⟪(s0x_fac29 N.facets).N 5, q⟫ = 0) (f5' : ⟪(s0x_fac29 N.facets).N 5, q2⟫ = 0)
    (f5'' : ⟪(s0x_fac29 N.facets).N 5, q3⟫ < 0)
    (f6 : 0 < ⟪(s0x_fac29 N.facets).N 6, q⟫)
    (f7 : 0 < ⟪(s0x_fac29 N.facets).N 7, q⟫ ∨
      (⟪(s0x_fac29 N.facets).N 7, q⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N 7, q2⟫))
    (f8 : ⟪(s0x_fac29 N.facets).N 8, q⟫ < 0)
    (z03 : ⟪x 0, q⟫ < ⟪x 3, q⟫)
    (z36 : ⟪x 3, q⟫ < ⟪x 6, q⟫ ∨ (⟪x 3, q⟫ = ⟪x 6, q⟫ ∧ ⟪x 3, q2⟫ < ⟪x 6, q2⟫))
    (z64 : ⟪x 6, q⟫ < ⟪x 4, q⟫)
    (z51 : ⟪x 5, q⟫ < ⟪x 1, q⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr6, hc⟩ := exists_sep F hn (k := 6) (by norm_num)
    (c := (![0, 3, 6, 4, 1, 5] : ZMod 6 → Fin 7))
    (by have h : Function.Injective (![0, 3, 6, 4, 1, 5] : Fin 6 → Fin 7) := by decide
        exact h) (U := {0, 1, 2, 4, 6, 7}) (Dn := {3, 5, 8})
    (by unfold S0xCycUD; decide) q q2 q3
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl f0
        | (rcases f1 with h1 | ⟨h1, h1'⟩
           · exact Or.inl h1
           · exact Or.inr ⟨h1, Or.inl h1'⟩)
        | exact Or.inr ⟨f2, Or.inl f2'⟩
        | exact Or.inl f4
        | exact Or.inl f6
        | (rcases f7 with h7 | ⟨h7, h7'⟩
           · exact Or.inl h7
           · exact Or.inr ⟨h7, Or.inl h7'⟩))
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl (neg_pos.2 f3)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact f5, Or.inr ⟨by rw [neg_eq_zero]; exact f5', neg_pos.2 f5''⟩⟩
        | exact Or.inl (neg_pos.2 f8))
  have hcase :
      (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 5) ∨ (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 5) ∨ (i = 0 ∧ j = 1 ∧ l = 4 ∧ r = 5) ∨
      (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 5) ∨
      (i = 0 ∧ j = 2 ∧ l = 4 ∧ r = 5) ∨ (i = 0 ∧ j = 3 ∧ l = 4 ∧ r = 5) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨ (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 5) ∨
      (i = 1 ∧ j = 2 ∧ l = 4 ∧ r = 5) ∨ (i = 1 ∧ j = 3 ∧ l = 4 ∧ r = 5) ∨
      (i = 2 ∧ j = 3 ∧ l = 4 ∧ r = 5) := by
    interval_cases r <;> interval_cases l <;> interval_cases j <;> interval_cases i <;> simp_all
  rcases hcase with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have b1 := key_base m1; have b2 := key_base m2; have b3 := key_base m3; have b4 := key_base m4
      have t1 := key_tilt m1; have t2 := key_tilt m2; have t3 := key_tilt m3; have t4 := key_tilt m4
      simp at b1 b2 b3 b4 t1 t2 t3 t4
      rcases z36 with z36 | ⟨z36, z36'⟩
      · linarith only [z64, b4, b3, z36, z03, b1, z51]
      · first | linarith only [z64, b4, z03, b1, b3, z36, z51] | (rcases b1.lt_or_eq with e1 | e1 <;> rcases b2.lt_or_eq with e2 | e2 <;>
        rcases b3.lt_or_eq with e3 | e3 <;> rcases b4.lt_or_eq with e4 | e4 <;>
        (try have u1 := t1 e1) <;> (try have u2 := t2 e2) <;> (try have u3 := t3 e3) <;>
        (try have u4 := t4 e4) <;> linarith)


set_option maxHeartbeats 1600000 in
/-- `row12_0`: `(O-Z)Y <= 0` at `q = 0` (A205 3a), by rim `036415` at the lex view `(-Y, -X, Z)`. -/
theorem row12_0 (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hs1 : 1 < s) (ht1 : t < 1) (hhk : h < k) (hk1 : k < 1)
    (hq0 : a * (1 - k) = c * (1 - h))
    (hUY : 0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫)
    (hUB : ⟪x 3 - x 6, x 4 - x 6⟫ < 0) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ < 0) :
    ⟪x 0 - x 3, x 5 - x 1⟫ ≤ 0 := by
  by_contra hcon
  push Not at hcon
  have hD : 0 < N.D ^ 2 := stageG_D2pos N
  have hn : ¬ LexAny29 (s0x_fac29 N.facets) := fun hlex => hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj hlex)
  have hS_pos : 0 < s + t - 1 := by linarith [H.hst]
  have hsm1 : 0 < s - 1 := sub_pos.2 hs1
  have hg : 0 < 1 + c - k := by linarith [H.hc]
  have hp : 0 < b * (1 - k) + e * (1 - h) := by
    have := mul_pos H.hb (sub_pos.2 hk1)
    have := mul_pos H.he (show 0 < 1 - h by linarith)
    linarith
  have eqY : -(x 5 - x 1) = Y N 0 1 0 := by
    simp only [Y]; rw [N.x1, N.x5]; simp only [nfP]; module
  have eqX : -(x 4 - x 1) = Y N 1 0 0 := by
    simp only [Y]; rw [N.x1, N.x4]; simp only [nfP]; module
  have eqZ : x 3 - x 1 = -(Y N 0 0 1) := by
    simp only [Y]; rw [N.x1, N.x3]; simp only [nfP]; module
  have FY : ∀ i, ⟪(s0x_fac29 N.facets).N i, -(x 5 - x 1)⟫ = N.D ^ 2 * ffp a b h c e k s t 0 1 0 i := by
    intro i; rw [eqY, inner_N_Y L 0 1 0 i]
  have FX : ∀ i, ⟪(s0x_fac29 N.facets).N i, -(x 4 - x 1)⟫ = N.D ^ 2 * ffp a b h c e k s t 1 0 0 i := by
    intro i; rw [eqX, inner_N_Y L 1 0 0 i]
  have FZ : ∀ i, ⟪(s0x_fac29 N.facets).N i, x 3 - x 1⟫ = -(N.D ^ 2) * ffp a b h c e k s t 0 0 1 i := by
    intro i; rw [eqZ, inner_neg_right, inner_N_Y L 0 0 1 i]; ring
  have hf0 : 0 < ⟪(s0x_fac29 N.facets).N 0, -(x 5 - x 1)⟫ := by
    rw [FY 0, ffp_0]; refine mul_pos hD ?_; linarith only [H.x0F4]
  have hf1 : ⟪(s0x_fac29 N.facets).N 1, -(x 5 - x 1)⟫ = 0 := by rw [FY 1, ffp_1]; ring
  have hf1' : 0 < ⟪(s0x_fac29 N.facets).N 1, -(x 4 - x 1)⟫ := by
    rw [FX 1, ffp_1]; refine mul_pos hD ?_; linarith only [H.hh]
  have hf2 : ⟪(s0x_fac29 N.facets).N 2, -(x 5 - x 1)⟫ = 0 := by
    rw [FY 2, ffp_2]; nlinarith only [hq0]
  have hf2' : 0 < ⟪(s0x_fac29 N.facets).N 2, -(x 4 - x 1)⟫ := by
    rw [FX 2, ffp_2]; refine mul_pos hD ?_; linarith only [hp]
  have hf3 : ⟪(s0x_fac29 N.facets).N 3, -(x 5 - x 1)⟫ < 0 := by
    rw [FY 3, ffp_3]; refine mul_neg_of_pos_of_neg hD ?_; linarith only [H.ha]
  have hf4 : 0 < ⟪(s0x_fac29 N.facets).N 4, -(x 5 - x 1)⟫ := by
    rw [FY 4, ffp_4]; refine mul_pos hD ?_; linarith only [H.hk]
  have hf5 : ⟪(s0x_fac29 N.facets).N 5, -(x 5 - x 1)⟫ = 0 := by rw [FY 5, ffp_5]; ring
  have hf5' : ⟪(s0x_fac29 N.facets).N 5, -(x 4 - x 1)⟫ = 0 := by rw [FX 5, ffp_5]; ring
  have hf5'' : ⟪(s0x_fac29 N.facets).N 5, x 3 - x 1⟫ < 0 := by
    rw [FZ 5, ffp_5]; linarith only [hD]
  have hf6 : 0 < ⟪(s0x_fac29 N.facets).N 6, -(x 5 - x 1)⟫ := by
    rw [FY 6, ffp_6]; refine mul_pos hD ?_; linarith only [hg]
  have hf7 : 0 < ⟪(s0x_fac29 N.facets).N 7, -(x 5 - x 1)⟫ := by
    rw [FY 7, ffp_7]; refine mul_pos hD ?_; linarith only [hsm1, hs1]
  have hf8 : ⟪(s0x_fac29 N.facets).N 8, -(x 5 - x 1)⟫ < 0 := by
    rw [FY 8, ffp_8]; refine mul_neg_of_pos_of_neg hD ?_; linarith only [H.hs, hs1]
  have hB_eq : x 4 - x 6 = (1 - s) • (x 4 - x 1) - t • (x 5 - x 1) := by
    rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
    rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hYY : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hBY : ⟪x 4 - x 6, x 5 - x 1⟫ < 0 := by
    have hSY : (s + t - 1) • (x 5 - x 1) = (-s) • (x 4 - x 6) + (s - 1) • (x 5 - x 6) := by
      rw [hB_eq, hC_eq]; module
    have hd := congrArg (fun v => ⟪x 4 - x 6, v⟫) hSY
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hd
    have h1' : 0 < s * ⟪x 4 - x 6, x 4 - x 6⟫ := mul_pos H.hs hBB
    have h2' : (s - 1) * ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsm1.le hOB.2.2
    have : (s + t - 1) * ⟪x 4 - x 6, x 5 - x 1⟫ < 0 := by linarith
    exact neg_of_mul_neg_right this hS_pos.le
  have hUX : 0 < ⟪x 3 - x 6, x 4 - x 1⟫ := by
    have hSX : (s + t - 1) • (x 4 - x 1) = (-(1 - t)) • (x 4 - x 6) + (-t) • (x 5 - x 6) := by
      rw [hB_eq, hC_eq]; module
    have hd := congrArg (fun v => ⟪x 3 - x 6, v⟫) hSX
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hd
    have h1 : 0 < (1 - t) * ⟪x 3 - x 6, x 4 - x 6⟫ * (-1) := by nlinarith only [sub_pos.2 ht1, ht1, hUB]
    have h2 : 0 < t * ⟪x 3 - x 6, x 5 - x 6⟫ * (-1) := by nlinarith only [H.ht, hUC]
    have : 0 < (s + t - 1) * ⟪x 3 - x 6, x 4 - x 1⟫ := by linarith
    exact pos_of_mul_pos_right this hS_pos.le
  refine hn (rim036415L N (q := -(x 5 - x 1)) (q2 := -(x 4 - x 1)) (q3 := x 3 - x 1)
    hf0 (Or.inr ⟨hf1, hf1'⟩) hf2 hf2' hf3 hf4 hf5 hf5' hf5'' hf6 (Or.inl hf7) hf8 ?_ ?_ ?_ ?_)
  · simp only [inner_neg_right]; rw [inner_sub_left] at hcon; linarith
  · rcases lt_or_eq_of_le hUY with h | h
    · left; simp only [inner_neg_right]; rw [inner_sub_left] at h; linarith
    · right; constructor
      · simp only [inner_neg_right]; rw [inner_sub_left] at h; linarith
      · simp only [inner_neg_right]; rw [inner_sub_left] at hUX; linarith
  · simp only [inner_neg_right]; rw [inner_sub_left] at hBY; linarith
  · simp only [inner_neg_right]; rw [inner_sub_left] at hYY; linarith

end Minimality.H29.P1A205
