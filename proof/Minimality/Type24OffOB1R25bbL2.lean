module

public import Minimality.Type24OffOB1R25bbL

/-!
# Type 24 off-`OB1`: derived letters of `R25bbLet_A5` / `R25bbLet_A7` (job R25BBL-LEAN2)

nopert229 notes/R25BBL-SPEC.md, sections 7.1 / 7.4.  One pairing formula `r25bbl_core` (reciprocal basis
`r25bbl_expand_u` in the frame `x4 - x0, x5 - x0, x6 - x4`) makes every roof letter the sign of two end minors.
* `r25bbl_A5_of_R25bb'`: `R25bbLet_A5` from the R25bb equations, `Q > 0`, prem, and only the metric letters
  (depths 3 < 2, 3 < 6, 2 ≠ 6, hoff);
* `r25bbl_A7_of_R25bb'`: `R25bbLet_A7` from `Q < 0`, 016 up, depths 0 < 2, 0 < 6, 2 ≠ 6, hoff (no prem).
-/

@[expose] public section


/-!
# R25bbL2: the derivable letters of `R25bbLet_A5` / `R25bbLet_A7` (job R25BBL-LEAN2)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.OSpec

open Minimality.T24.Mer

variable {x : Fin 7 → ℝ³}

/-- Reciprocal-basis expansion in the frame `g8, g6, v` (`v ⟂ g8, g6`), paired with `u`. -/
theorem r25bbl_expand_u (g8 g6 v w y u : ℝ³) (a b c : ℝ) (ha : a = ⟪g8, g8⟫) (hb : b = ⟪g6, g6⟫)
    (hc : c = ⟪g8, g6⟫) (hg8 : g8 ≠ 0) (hv : v ≠ 0)
    (hv8 : ⟪v, g8⟫ = 0) (hv6 : ⟪v, g6⟫ = 0) (hw8 : ⟪w, g8⟫ = 0) (hw6 : ⟪w, g6⟫ ≠ 0) :
    (a * b - c ^ 2) * ⟪y, u⟫ = ((a * b - c ^ 2) * ⟪y, v⟫ / ⟪v, v⟫) * ⟪v, u⟫
      + (b * ⟪y, g8⟫ - c * ⟪y, g6⟫) * ⟪g8, u⟫ + (a * ⟪y, g6⟫ - c * ⟪y, g8⟫) * ⟪g6, u⟫ := by
  have hV : 0 < ⟪v, v⟫ := real_inner_self_pos.mpr hv
  have c18 : ⟪g6, g8⟫ = c := by rw [real_inner_comm]; exact hc.symm
  have g8v : ⟪g8, v⟫ = 0 := by rw [real_inner_comm]; exact hv8
  have g6v : ⟪g6, v⟫ = 0 := by rw [real_inner_comm]; exact hv6
  have z8 : ⟪(a * b - c ^ 2) • y - (((a * b - c ^ 2) * ⟪y, v⟫ / ⟪v, v⟫) • v
      + (b * ⟪y, g8⟫ - c * ⟪y, g6⟫) • g8 + (a * ⟪y, g6⟫ - c * ⟪y, g8⟫) • g6), g8⟫ = 0 := by
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hv8, ← ha, c18]
    ring
  have z6 : ⟪(a * b - c ^ 2) • y - (((a * b - c ^ 2) * ⟪y, v⟫ / ⟪v, v⟫) • v
      + (b * ⟪y, g8⟫ - c * ⟪y, g6⟫) • g8 + (a * ⟪y, g6⟫ - c * ⟪y, g8⟫) • g6), g6⟫ = 0 := by
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hv6, ← hb, ← hc]
    ring
  have zv : ⟪(a * b - c ^ 2) • y - (((a * b - c ^ 2) * ⟪y, v⟫ / ⟪v, v⟫) • v
      + (b * ⟪y, g8⟫ - c * ⟪y, g6⟫) • g8 + (a * ⟪y, g6⟫ - c * ⟪y, g8⟫) • g6), v⟫ = 0 := by
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, g8v, g6v]
    field_simp; ring
  obtain ⟨r, hr⟩ := parallel_of_perp g8 g6 v _ w hg8 hv hv8 hv6 z8 z6 hw8 hw6
  have hr0 : r = 0 := by
    rw [hr, real_inner_smul_left] at zv
    rcases mul_eq_zero.mp zv with h | h
    · exact h
    · exact absurd h hV.ne'
  rw [hr0, zero_smul] at hr
  have hy := sub_eq_zero.mp hr
  have := congrArg (fun z => ⟪z, u⟫) hy
  simp only [inner_add_left, real_inner_smul_left] at this
  exact this

theorem r25bbl_sgn_neg {a P R : ℝ} (h : a * P = R) (hP : 0 < P) (hR : R < 0) : a < 0 := by
  by_contra hc; push Not at hc; nlinarith [mul_nonneg hc hP.le]

theorem r25bbl_sgn_pos {a P R : ℝ} (h : a * P = R) (hP : 0 < P) (hR : 0 < R) : 0 < a := by
  by_contra hc; push Not at hc; nlinarith [mul_nonneg (neg_nonneg.mpr hc) hP.le]

theorem r25bbl_c1 {A B C D s t mu : ℝ} (hA : 0 < A) (hB : 0 < B) (hmu : 0 < mu) (ht : 0 < t)
    (hD : 0 < D) (hDd : D = A * B - C ^ 2) (E1 : (1 - s) * A = t * C) :
    0 < (t + mu) * B - (1 - s) * C := by
  have h : A * ((t + mu) * B - (1 - s) * C) = t * D + mu * A * B := by
    rw [hDd]; linear_combination (-C) * E1
  by_contra hc; push Not at hc
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hA.le hc, mul_pos ht hD, mul_pos (mul_pos hmu hA) hB]

set_option maxHeartbeats 3200000 in
/-- The shared core: pairing formula `⟨n, u⟩` through the end minors, signs of `s, t, L, C`. -/
theorem r25bbl_core (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (n0 u : ℝ³) (s0 mu : ℝ) (hmu : 0 < mu)
    (hu : u = s0 • cross n0 ((x 4 - x 3) - mu • (x 5 - x 0)))
    (hN4 : ⟪F.N 4, u⟫ < 0) :
    ∃ s t L A B C : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧
      x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ 0 < A ∧ 0 < B ∧
      (1 - s) * A = t * C ∧ (1 - t) * B = s * C ∧ 0 < A * B - C ^ 2 ∧
      (0 < ⟪x 3 - x 4, x 3 - x 5⟫ → 1 < s ∧ 1 < t ∧ L < 0 ∧ C < 0) ∧
      (⟪x 3 - x 4, x 3 - x 5⟫ < 0 → s < 1 ∧ t < 1 ∧ 0 < L ∧ 0 < C) ∧
      (∀ n : ℝ³, ⟪n, u⟫ * (⟪n0, x 6 - x 4⟫ * (A * B - C ^ 2)) =
        L * (((t + mu) * B - (1 - s) * C) *
            (⟪n, x 6 - x 4⟫ * ⟪n0, x 4 - x 0⟫ - ⟪n0, x 6 - x 4⟫ * ⟪n, x 4 - x 0⟫)
          - mu * C * (⟪n, x 6 - x 4⟫ * ⟪n0, x 5 - x 0⟫ - ⟪n0, x 6 - x 4⟫ * ⟪n, x 5 - x 0⟫))) := by
  have ne := fun {a b : Fin 7} (h : a ≠ b) => ViewGen.sub_ne_zero_of_ne F h
  obtain ⟨v1, v2⟩ := offbb_vert F h4 h5
  have o4_30 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hra
  have o5_30 : ⟪x 3 - x 5, x 0 - x 5⟫ = 0 := by rw [real_inner_comm]; exact hr5
  obtain ⟨s, t, hs, ht, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hg8ne : x 4 - x 0 ≠ 0 := ne (by decide)
  have hg6ne : x 5 - x 0 ≠ 0 := ne (by decide)
  have hvne : x 6 - x 4 ≠ 0 := ne (by decide)
  have hA : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.mpr hg8ne
  have hB : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.mpr hg6ne
  have v43 : x 4 - x 3 = (1 - s) • (x 4 - x 0) + (-t) • (x 5 - x 0) := by
    rw [show x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) by abel, hdec]; module
  have v53 : x 5 - x 3 = (-s) • (x 4 - x 0) + (1 - t) • (x 5 - x 0) := by
    rw [show x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) by abel, hdec]; module
  have hk : (x 4 - x 3) - mu • (x 5 - x 0) = (1 - s) • (x 4 - x 0) + (-(t + mu)) • (x 5 - x 0) := by
    rw [v43]; module
  set L := s0 * ⟪x 4 - x 0, cross n0 (x 5 - x 0)⟫ with hL
  have ip : ∀ p q : ℝ, ⟪p • (x 4 - x 0) + q • (x 5 - x 0), u⟫ = (p * (-(t + mu)) - q * (1 - s)) * L := by
    intro p q
    rw [hu, hk, real_inner_smul_right, r25bbl_inner_comb]; ring
  have g8u : ⟪x 4 - x 0, u⟫ = -(t + mu) * L := by
    have := ip 1 0
    simp only [one_smul, zero_smul, add_zero] at this
    rw [this]; ring
  have g6u : ⟪x 5 - x 0, u⟫ = -((1 - s) * L) := by
    have := ip 0 1
    simp only [one_smul, zero_smul, zero_add] at this
    rw [this]; ring
  have g4u : ⟪x 4 - x 3, u⟫ = -(mu * ((1 - s) * L)) := by
    rw [v43, ip]; ring
  -- N4 is a positive multiple of x4 - x3
  have o4_36 : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := v1
  have o4_06 : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left, real_inner_comm, h4, neg_zero]
  obtain ⟨n4, p4⟩ := Minimality.CSLCorner.edge_par F (EdgeViewLink.inj_of_fac24 F) 4 3 0 6 4 (by decide)
    (by decide) o4_36 o4_30 o4_06 (by decide) (by decide) (by decide) (by decide)
  have pos : ∀ a b : Fin 7, a ≠ b → 0 < ⟪x a - x b, x a - x b⟫ := fun a b h =>
    real_inner_self_pos.mpr (ne h)
  obtain ⟨c4, hc4, q4⟩ := r25bbl_par_pos n4 (pos 3 4 (by decide)) p4
  have i43 : ⟪u, x 3 - x 4⟫ = -⟪x 4 - x 3, u⟫ := by
    rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_right, real_inner_comm]
  have eN4 : ⟪F.N 4, u⟫ = c4 * ⟪x 4 - x 3, u⟫ := by
    rw [q4 u, i43]; ring
  have E1 : (1 - s) * ⟪x 4 - x 0, x 4 - x 0⟫ - t * ⟪x 4 - x 0, x 5 - x 0⟫ = 0 := by
    have : ⟪x 0 - x 4, x 3 - x 4⟫ = ⟪(-1 : ℝ) • (x 4 - x 0) + (0 : ℝ) • (x 5 - x 0),
        (-(1 - s)) • (x 4 - x 0) + t • (x 5 - x 0)⟫ := by
      congr 1
      · module
      · rw [show x 3 - x 4 = -(x 4 - x 3) by abel, v43]; module
    rw [this, r25bbl_inner_comb2] at hra
    linarith
  have E2 : (1 - t) * ⟪x 5 - x 0, x 5 - x 0⟫ - s * ⟪x 4 - x 0, x 5 - x 0⟫ = 0 := by
    have : ⟪x 0 - x 5, x 3 - x 5⟫ = ⟪(0 : ℝ) • (x 4 - x 0) + (-1 : ℝ) • (x 5 - x 0),
        s • (x 4 - x 0) + (-(1 - t)) • (x 5 - x 0)⟫ := by
      congr 1
      · module
      · rw [show x 3 - x 5 = -(x 5 - x 3) by abel, v53]; module
    rw [this, r25bbl_inner_comb2] at hr5
    linarith
  have hQ : ⟪x 3 - x 4, x 3 - x 5⟫ = ⟪(-(1 - s)) • (x 4 - x 0) + t • (x 5 - x 0),
      s • (x 4 - x 0) + (-(1 - t)) • (x 5 - x 0)⟫ := by
    congr 1
    · rw [show x 3 - x 4 = -(x 4 - x 3) by abel, v43]; module
    · rw [show x 3 - x 5 = -(x 5 - x 3) by abel, v53]; module
  have hQC : ⟪x 3 - x 4, x 3 - x 5⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ * (1 - s - t) := by
    rw [hQ, r25bbl_inner_comb2]
    linear_combination (-s) * E1 + (-t) * E2
  have hQt : t * ⟪x 3 - x 4, x 3 - x 5⟫ = (1 - s) * ⟪x 4 - x 0, x 4 - x 0⟫ * (1 - s - t) := by
    rw [hQC]; linear_combination (1 - s - t) * (-1 : ℝ) * E1
  have key := r25bbl_alg hs ht hst hmu hA hQt hc4 (by rw [eN4, g4u] at hN4; exact hN4)
  obtain ⟨hM, hQne, hpos, hneg⟩ := key
  have hDst : s * t * (⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2) =
      ⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ * (s + t - 1) := by
    linear_combination ((1 - t) * ⟪x 5 - x 0, x 5 - x 0⟫) * E1 + (t * ⟪x 4 - x 0, x 5 - x 0⟫) * E2
  have hD : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2 := by
    have h1 : 0 < s * t * (⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ -
        ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2) := by
      rw [hDst]; exact mul_pos (mul_pos hA hB) (by linarith)
    by_contra hc; push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hs ht).le hc]
  have hw6 : ⟪x 3 - x 4, x 5 - x 0⟫ ≠ 0 := by
    have e : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
      rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hdec]; module
    have h1 : ⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 3 - x 4, x 5 - x 0⟫ =
        t * (⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2) := by
      rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linear_combination (-⟪x 4 - x 0, x 5 - x 0⟫) * E1
    intro h0
    rw [h0, mul_zero] at h1
    have := mul_pos ht hD
    linarith
  have hw8 : ⟪x 3 - x 4, x 4 - x 0⟫ = 0 := by
    rw [show x 4 - x 0 = -(x 0 - x 4) by abel, inner_neg_right, o4_30, neg_zero]
  have hn0u : ⟪n0, u⟫ = 0 := by
    rw [hu, real_inner_smul_right, real_inner_comm, inner_cross_left, mul_zero]
  have E1' : (1 - s) * ⟪x 4 - x 0, x 4 - x 0⟫ = t * ⟪x 4 - x 0, x 5 - x 0⟫ := by linarith
  have E2' : (1 - t) * ⟪x 5 - x 0, x 5 - x 0⟫ = s * ⟪x 4 - x 0, x 5 - x 0⟫ := by linarith
  refine ⟨s, t, L, _, _, ⟪x 4 - x 0, x 5 - x 0⟫, hs, ht, hst, hdec, hA, hB, E1', E2', hD, ?_, ?_, ?_⟩
  · intro hq
    obtain ⟨a1, -⟩ := hpos hq
    have hLn : L < 0 := by
      by_contra hc; push Not at hc; nlinarith [mul_nonneg (add_pos ht hmu).le hc]
    have hs1 : 1 < s := by
      by_contra hc; push Not at hc; nlinarith [mul_nonneg (sub_nonneg.mpr hc) (neg_nonneg.mpr hLn.le)]
    have hC : ⟪x 4 - x 0, x 5 - x 0⟫ < 0 := by
      by_contra hc; push Not at hc
      rw [hQC] at hq; nlinarith [mul_nonneg hc (by linarith : (0 : ℝ) ≤ s + t - 1)]
    have ht1 : 1 < t := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) hB.le, mul_neg_of_pos_of_neg hs hC]
    exact ⟨hs1, ht1, hLn, hC⟩
  · intro hq
    obtain ⟨a1, -⟩ := hneg hq
    have hLp : 0 < L := by
      by_contra hc; push Not at hc; nlinarith [mul_nonneg (add_pos ht hmu).le (neg_nonneg.mpr hc)]
    have hs1 : s < 1 := by
      by_contra hc; push Not at hc; nlinarith [mul_nonneg (sub_nonneg.mpr hc) hLp.le]
    have hC : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by
      by_contra hc; push Not at hc
      rw [hQC] at hq; nlinarith [mul_nonneg (neg_nonneg.mpr hc) (by linarith : (0 : ℝ) ≤ s + t - 1)]
    have ht1 : t < 1 := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) hB.le, mul_pos hs hC]
    exact ⟨hs1, ht1, hLp, hC⟩
  · intro n
    have hn := r25bbl_expand_u (x 4 - x 0) (x 5 - x 0) (x 6 - x 4) (x 3 - x 4) n u _ _ _ rfl rfl rfl
      hg8ne hvne h4 h5 hw8 hw6
    have h0 := r25bbl_expand_u (x 4 - x 0) (x 5 - x 0) (x 6 - x 4) (x 3 - x 4) n0 u _ _ _ rfl rfl rfl
      hg8ne hvne h4 h5 hw8 hw6
    rw [hn0u, g8u, g6u] at h0
    rw [g8u, g6u] at hn
    linear_combination (⟪n0, x 6 - x 4⟫) * hn - (⟪n, x 6 - x 4⟫) * h0 +
      (L * (⟪n, x 6 - x 4⟫ * ⟪n0, x 5 - x 0⟫ - ⟪n0, x 6 - x 4⟫ * ⟪n, x 5 - x 0⟫)) * E1'

theorem r25bbl_keyM {s t ρ F0 F3 F4 F5 G0 G4 G5 : ℝ} (hF5 : F5 = ρ * F4)
    (hF3 : F3 = F0 + s * (F4 - F0) + t * (F5 - F0)) (hG5 : G5 = ρ * G4)
    (hG3 : G0 + s * (G4 - G0) + t * (G5 - G0) = 0) :
    (s + t - 1) * (G4 * F0 - F4 * G0) = -(G4 * F3) := by
  subst hF5 hG5 hF3
  have hEG : (s + t - 1) * G0 = G4 * (s + t * ρ) := by linear_combination (-1 : ℝ) * hG3
  linear_combination (-F4) * hEG

theorem r25bbl_Yneg {c1 mu C p q : ℝ} (hc1 : 0 < c1) (hmu : 0 < mu) (hC : C < 0) (hp : p ≤ 0)
    (hq : q ≤ 0) (hs : p < 0 ∨ q < 0) : c1 * p - mu * C * q < 0 := by
  have h1 : 0 ≤ mu * (-C) * (-q) := mul_nonneg (mul_nonneg hmu.le (neg_nonneg.mpr hC.le)) (neg_nonneg.mpr hq)
  rcases hs with h | h
  · nlinarith [mul_neg_of_pos_of_neg hc1 h]
  · have h2 : 0 < mu * (-C) * (-q) := mul_pos (mul_pos hmu (neg_pos.mpr hC)) (neg_pos.mpr h)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hc1.le hp]

theorem r25bbl_frel (F : S0xFac 9 s0x_S24 x) {s t ρ : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hr : x 2 - x 5 = ρ • (x 6 - x 4))
    (k : Fin 9) :
    F.f k (x 3) = F.f k (x 0) + s * (F.f k (x 4) - F.f k (x 0)) + t * (F.f k (x 5) - F.f k (x 0)) ∧
    F.f k (x 2) = F.f k (x 5) + ρ * (F.f k (x 6) - F.f k (x 4)) := by
  constructor
  · have e := F.inner_sub k 3 0
    rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub k 4 0,
      F.inner_sub k 5 0] at e
    linarith
  · have e := F.inner_sub k 2 5
    rw [hr, real_inner_smul_right, F.inner_sub k 6 4] at e
    linarith

set_option maxHeartbeats 3200000 in
/-- **A5 with the derivable letters dropped.**  On `R25bb` with `Q > 0` and the premise `prem`
(`1 ≤ oblX0 4, 5`, one strict): `0345` down, `236` up, `012`, `016` down and `f_126(x3) < f_126(x4)`
follow.  Remaining hypotheses: normalisation `<N4,u> < 0`, the depth letters `3 < 2`, `3 < 6`,
`2 ≠ 6` and `hoff`. -/
theorem r25bbl_A5_of_R25bb' (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : 0 < ⟪x 3 - x 4, x 3 - x 5⟫) (ha4 : 1 ≤ oblX0 x 4) (ha5 : 1 ≤ oblX0 x 5)
    (hstr : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) (s0 mu : ℝ) (hmu : 0 < mu)
    (hN4 : ⟪F.N 4, r25bbl_u F 5 s0 mu⟫ < 0)
    (d32 : ⟪x 3, r25bbl_u F 5 s0 mu⟫ < ⟪x 2, r25bbl_u F 5 s0 mu⟫)
    (d36 : ⟪x 3, r25bbl_u F 5 s0 mu⟫ < ⟪x 6, r25bbl_u F 5 s0 mu⟫)
    (d26 : ⟪x 2, r25bbl_u F 5 s0 mu⟫ ≠ ⟪x 6, r25bbl_u F 5 s0 mu⟫)
    (hoff : r25bbl_hoff F 5 2 6 3) : R25bbLet_A5 F := by
  obtain ⟨a, b, -, d, -, -⟩ := r25bbl_signs_u F h4 h5 hra hb he hr5 5 s0 mu hmu hN4
  obtain ⟨r, hr⟩ := offv_bb_par F h4 h5 hra hb he
  have e25 : x 2 - x 5 = (1 + r) • (x 6 - x 4) := by rw [add_smul, one_smul, ← hr]; abel
  generalize hu : r25bbl_u F 5 s0 mu = u at *
  obtain ⟨s, t, L, A, B, C, hs, ht, hst, hdec, hA, hB, E1, E2, hD, hc1, hc2, hform⟩ :=
    r25bbl_core F h4 h5 hra hr5 (F.N 5) u s0 mu hmu (by rw [← hu]; rfl) hN4
  obtain ⟨hs1, ht1, hL, hC⟩ := hc1 hQ
  obtain ⟨fx3, fx2⟩ := r25bbl_frel F hdec e25 5
  rw [F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at fx2
  have n0 := F.neg 5 0 (by decide)
  have n3 := F.neg 5 3 (by decide)
  have n4 := F.neg 5 4 (by decide)
  have n5 := F.neg 5 5 (by decide)
  have hρ : 0 < 1 + r := by
    by_contra hc; push Not at hc; nlinarith [mul_nonneg (neg_nonneg.mpr hc) (neg_nonneg.mpr n4.le)]
  have hF5 : F.f 5 (x 5) = (1 + r) * F.f 5 (x 4) := by linarith
  have e4 := j64e5_ev5 F 4
  have e5 := j64e5_ev5 F 5
  have hp : F.f 5 (x 4) - F.f 5 (x 0) ≤ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha4) (neg_nonneg.mpr n0.le)]
  have hq : F.f 5 (x 5) - F.f 5 (x 0) ≤ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha5) (neg_nonneg.mpr n0.le)]
  have hstrict : F.f 5 (x 4) - F.f 5 (x 0) < 0 ∨ F.f 5 (x 5) - F.f 5 (x 0) < 0 := by
    rcases hstr with h | h
    · left; nlinarith [mul_pos (sub_pos.mpr h) (neg_pos.mpr n0)]
    · right; nlinarith [mul_pos (sub_pos.mpr h) (neg_pos.mpr n0)]
  have eP5 : ⟪F.N 5, x 6 - x 4⟫ = -F.f 5 (x 4) := by
    rw [F.inner_sub 5 6 4, F.zero 5 6 (by decide)]; ring
  have ep5 : ⟪F.N 5, x 4 - x 0⟫ = F.f 5 (x 4) - F.f 5 (x 0) := F.inner_sub 5 4 0
  have eq5 : ⟪F.N 5, x 5 - x 0⟫ = F.f 5 (x 5) - F.f 5 (x 0) := F.inner_sub 5 5 0
  have hpos5 : 0 < (-F.f 5 (x 4)) * (A * B - C ^ 2) := mul_pos (by linarith) hD
  have hc1p : 0 < (t + mu) * B - (1 - s) * C := r25bbl_c1 hA hB hmu ht hD rfl E1
  have hmuC : 0 < -(mu * C) := by nlinarith [mul_pos hmu (neg_pos.mpr hC)]
  -- 0345 down
  have hN3 : ⟪F.N 3, u⟫ < 0 := by
    have hf := hform (F.N 3)
    have z8 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
      rw [F.inner_sub 3 4 0, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
    have z6 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
      rw [F.inner_sub 3 5 0, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
    have p3 : ⟪F.N 3, x 6 - x 4⟫ = F.f 3 (x 6) := by
      rw [F.inner_sub 3 6 4, F.zero 3 4 (by decide)]; ring
    have m3 := F.neg 3 6 (by decide)
    rw [z8, z6, p3, eP5, ep5, eq5] at hf
    have hY := r25bbl_Yneg hc1p hmu hC hp hq hstrict
    have hf' : ⟪F.N 3, u⟫ * ((-F.f 5 (x 4)) * (A * B - C ^ 2)) =
        L * F.f 3 (x 6) * (((t + mu) * B - (1 - s) * C) * (F.f 5 (x 4) - F.f 5 (x 0)) -
          mu * C * (F.f 5 (x 5) - F.f 5 (x 0))) := by linear_combination hf
    exact r25bbl_sgn_neg hf' hpos5 (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hL m3) hY)
  -- 236 up
  have hN7 : 0 < ⟪F.N 7, u⟫ := by
    have hf := hform (F.N 7)
    have P7 : ⟪F.N 7, x 6 - x 4⟫ = -F.f 7 (x 4) := by
      rw [F.inner_sub 7 6 4, F.zero 7 6 (by decide)]; ring
    have p7 : ⟪F.N 7, x 4 - x 0⟫ = F.f 7 (x 4) - F.f 7 (x 0) := F.inner_sub 7 4 0
    have q7 : ⟪F.N 7, x 5 - x 0⟫ = F.f 7 (x 5) - F.f 7 (x 0) := F.inner_sub 7 5 0
    rw [P7, p7, q7, eP5, ep5, eq5] at hf
    obtain ⟨gx3, gx2⟩ := r25bbl_frel F hdec e25 7
    rw [F.zero 7 3 (by decide)] at gx3
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at gx2
    have hG5 : F.f 7 (x 5) = (1 + r) * F.f 7 (x 4) := by linarith
    have g4 := F.neg 7 4 (by decide)
    have key := r25bbl_keyM hF5 fx3 hG5 gx3.symm
    have hM : F.f 7 (x 4) * F.f 5 (x 0) - F.f 5 (x 4) * F.f 7 (x 0) < 0 := by
      have h1 := mul_pos_of_neg_of_neg g4 n3
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + t - 1) hc]
    rw [hF5, hG5] at hf
    have hf' : ⟪F.N 7, u⟫ * ((-F.f 5 (x 4)) * (A * B - C ^ 2)) =
        L * (F.f 7 (x 4) * F.f 5 (x 0) - F.f 5 (x 4) * F.f 7 (x 0)) *
          (((t + mu) * B - (1 - s) * C) - mu * C) := by linear_combination hf
    exact r25bbl_sgn_pos hf' hpos5 (mul_pos (mul_pos_of_neg_of_neg hL hM) (by linarith))
  -- 012 down
  have hN0 : ⟪F.N 0, u⟫ < 0 := by
    have hf := hform (F.N 0)
    have P0 : ⟪F.N 0, x 6 - x 4⟫ = F.f 0 (x 6) - F.f 0 (x 4) := F.inner_sub 0 6 4
    have p0 : ⟪F.N 0, x 4 - x 0⟫ = F.f 0 (x 4) := by
      rw [F.inner_sub 0 4 0, F.zero 0 0 (by decide)]; ring
    have q0 : ⟪F.N 0, x 5 - x 0⟫ = F.f 0 (x 5) := by
      rw [F.inner_sub 0 5 0, F.zero 0 0 (by decide)]; ring
    rw [P0, p0, q0, eP5, ep5, eq5] at hf
    obtain ⟨-, hx2⟩ := r25bbl_frel F hdec e25 0
    rw [F.zero 0 2 (by decide)] at hx2
    have a4 := F.neg 0 4 (by decide)
    have a5 := F.neg 0 5 (by decide)
    have a6 := F.neg 0 6 (by decide)
    have hP0 : 0 < F.f 0 (x 6) - F.f 0 (x 4) := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg hρ.le (neg_nonneg.mpr hc)]
    have hm6 : (F.f 0 (x 6) - F.f 0 (x 4)) * (F.f 5 (x 5) - F.f 5 (x 0)) -
        (-F.f 5 (x 4)) * F.f 0 (x 5) = (F.f 0 (x 6) - F.f 0 (x 4)) * (-F.f 5 (x 0)) := by
      rw [hF5]; linear_combination (-F.f 5 (x 4)) * hx2
    have hm6p : 0 < (F.f 0 (x 6) - F.f 0 (x 4)) * (-F.f 5 (x 0)) := mul_pos hP0 (neg_pos.mpr n0)
    have hm8 : 0 < (F.f 0 (x 6) - F.f 0 (x 4)) * (F.f 5 (x 4) - F.f 5 (x 0)) -
        (-F.f 5 (x 4)) * F.f 0 (x 4) := by
      have e : (F.f 0 (x 6) - F.f 0 (x 4)) * (F.f 5 (x 4) - F.f 5 (x 0)) -
          (-F.f 5 (x 4)) * F.f 0 (x 4) = F.f 0 (x 6) * (F.f 5 (x 4) - F.f 5 (x 0)) +
            F.f 0 (x 4) * F.f 5 (x 0) := by ring
      rw [e]
      nlinarith [mul_nonneg (neg_nonneg.mpr a6.le) (neg_nonneg.mpr hp), mul_pos_of_neg_of_neg a4 n0]
    rw [hm6] at hf
    have hbr : 0 < ((t + mu) * B - (1 - s) * C) * ((F.f 0 (x 6) - F.f 0 (x 4)) *
        (F.f 5 (x 4) - F.f 5 (x 0)) - (-F.f 5 (x 4)) * F.f 0 (x 4)) -
        mu * C * ((F.f 0 (x 6) - F.f 0 (x 4)) * (-F.f 5 (x 0))) := by
      nlinarith [mul_pos hc1p hm8, mul_pos hmuC hm6p]
    exact r25bbl_sgn_neg hf hpos5 (mul_neg_of_neg_of_pos hL hbr)
  -- 016 down
  have hN1 : ⟪F.N 1, u⟫ < 0 := by
    have hf := hform (F.N 1)
    have P1 : ⟪F.N 1, x 6 - x 4⟫ = -F.f 1 (x 4) := by
      rw [F.inner_sub 1 6 4, F.zero 1 6 (by decide)]; ring
    have p1 : ⟪F.N 1, x 4 - x 0⟫ = F.f 1 (x 4) := by
      rw [F.inner_sub 1 4 0, F.zero 1 0 (by decide)]; ring
    have q1 : ⟪F.N 1, x 5 - x 0⟫ = F.f 1 (x 5) := by
      rw [F.inner_sub 1 5 0, F.zero 1 0 (by decide)]; ring
    rw [P1, p1, q1, eP5, ep5, eq5] at hf
    obtain ⟨-, hx2⟩ := r25bbl_frel F hdec e25 1
    rw [F.zero 1 6 (by decide)] at hx2
    have b4 := F.neg 1 4 (by decide)
    have b2 := F.neg 1 2 (by decide)
    have hm6 : (-F.f 1 (x 4)) * (F.f 5 (x 5) - F.f 5 (x 0)) - (-F.f 5 (x 4)) * F.f 1 (x 5) =
        F.f 1 (x 4) * F.f 5 (x 0) + F.f 5 (x 4) * F.f 1 (x 2) := by
      rw [hF5]; linear_combination (-F.f 5 (x 4)) * hx2
    have hm6p : 0 < F.f 1 (x 4) * F.f 5 (x 0) + F.f 5 (x 4) * F.f 1 (x 2) := by
      nlinarith [mul_pos_of_neg_of_neg b4 n0, mul_pos_of_neg_of_neg n4 b2]
    have hm8 : (-F.f 1 (x 4)) * (F.f 5 (x 4) - F.f 5 (x 0)) - (-F.f 5 (x 4)) * F.f 1 (x 4) =
        F.f 1 (x 4) * F.f 5 (x 0) := by ring
    have hm8p : 0 < F.f 1 (x 4) * F.f 5 (x 0) := mul_pos_of_neg_of_neg b4 n0
    rw [hm6, hm8] at hf
    have hbr : 0 < ((t + mu) * B - (1 - s) * C) * (F.f 1 (x 4) * F.f 5 (x 0)) -
        mu * C * (F.f 1 (x 4) * F.f 5 (x 0) + F.f 5 (x 4) * F.f 1 (x 2)) := by
      nlinarith [mul_pos hc1p hm8p, mul_pos hmuC hm6p]
    exact r25bbl_sgn_neg hf hpos5 (mul_neg_of_neg_of_pos hL hbr)
  -- f_126(x3) < f_126(x4)
  have hfl : F.f 5 (x 3) < F.f 5 (x 4) := by
    have e : F.f 5 (x 3) - F.f 5 (x 4) = (s - 1) * (F.f 5 (x 4) - F.f 5 (x 0)) +
        t * (F.f 5 (x 5) - F.f 5 (x 0)) := by linear_combination fx3
    have h1 : (s - 1) * (F.f 5 (x 4) - F.f 5 (x 0)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hp
    have h2 : t * (F.f 5 (x 5) - F.f 5 (x 0)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le hq
    rcases hstrict with h | h
    · nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hs1) h]
    · nlinarith [mul_neg_of_pos_of_neg ht h]
  subst hu
  exact ⟨s0, mu, hmu, hN4, a, (d hQ).1, hN3, hN7, hN0, hN1, b, d32, d36, d26, hfl, hoff⟩

set_option maxHeartbeats 3200000 in
/-- **A7 with the derivable letters dropped.**  On `R25bb` with `Q < 0`: `0345` down, `126 ≠ 0` and
`f_236(x0) < f_236(x5)` follow.  Remaining hypotheses: normalisation `<N4,u> < 0`, `016` up, the depth
letters `0 < 2`, `0 < 6`, `2 ≠ 6` and `hoff` (no `prem` needed). -/
theorem r25bbl_A7_of_R25bb' (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : ⟪x 3 - x 4, x 3 - x 5⟫ < 0) (s0 mu : ℝ) (hmu : 0 < mu)
    (hN4 : ⟪F.N 4, r25bbl_u F 7 s0 mu⟫ < 0) (hN1 : 0 < ⟪F.N 1, r25bbl_u F 7 s0 mu⟫)
    (d02 : ⟪x 0, r25bbl_u F 7 s0 mu⟫ < ⟪x 2, r25bbl_u F 7 s0 mu⟫)
    (d06 : ⟪x 0, r25bbl_u F 7 s0 mu⟫ < ⟪x 6, r25bbl_u F 7 s0 mu⟫)
    (d26 : ⟪x 2, r25bbl_u F 7 s0 mu⟫ ≠ ⟪x 6, r25bbl_u F 7 s0 mu⟫)
    (hoff : r25bbl_hoff F 7 6 2 0) : R25bbLet_A7 F := by
  obtain ⟨a, -, c, -, e, -⟩ := r25bbl_signs_u F h4 h5 hra hb he hr5 7 s0 mu hmu hN4
  obtain ⟨e1, e2⟩ := e hQ
  obtain ⟨r, hr⟩ := offv_bb_par F h4 h5 hra hb he
  have e25 : x 2 - x 5 = (1 + r) • (x 6 - x 4) := by rw [add_smul, one_smul, ← hr]; abel
  generalize hu : r25bbl_u F 7 s0 mu = u at *
  obtain ⟨s, t, L, A, B, C, hs, ht, hst, hdec, hA, hB, E1, E2, hD, hc1, hc2, hform⟩ :=
    r25bbl_core F h4 h5 hra hr5 (F.N 7) u s0 mu hmu (by rw [← hu]; rfl) hN4
  obtain ⟨hs1, ht1, hL, hC⟩ := hc2 hQ
  obtain ⟨gx3, gx2⟩ := r25bbl_frel F hdec e25 7
  rw [F.zero 7 3 (by decide)] at gx3
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at gx2
  have g0 := F.neg 7 0 (by decide)
  have g4 := F.neg 7 4 (by decide)
  have g5 := F.neg 7 5 (by decide)
  have hρ : 0 < 1 + r := by
    by_contra hc; push Not at hc; nlinarith [mul_nonneg (neg_nonneg.mpr hc) (neg_nonneg.mpr g4.le)]
  have hG5 : F.f 7 (x 5) = (1 + r) * F.f 7 (x 4) := by linarith
  have hG3 : F.f 7 (x 0) + s * (F.f 7 (x 4) - F.f 7 (x 0)) +
      t * (F.f 7 (x 5) - F.f 7 (x 0)) = 0 := gx3.symm
  have hEG : (s + t - 1) * F.f 7 (x 0) = F.f 7 (x 4) * (s + t * (1 + r)) := by
    rw [hG5] at hG3; linear_combination (-1 : ℝ) * hG3
  have hp7 : 0 < F.f 7 (x 4) - F.f 7 (x 0) := by
    have h : (s + t - 1) * (F.f 7 (x 4) - F.f 7 (x 0)) =
        -F.f 7 (x 4) * ((1 - t) + t * (1 + r)) := by linear_combination (-1 : ℝ) * hEG
    have h2 : 0 < -F.f 7 (x 4) * ((1 - t) + t * (1 + r)) :=
      mul_pos (by linarith) (by nlinarith [mul_pos ht hρ])
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + t - 1) (neg_nonneg.mpr hc)]
  have hq7 : 0 < F.f 7 (x 5) - F.f 7 (x 0) := by
    have h : (s + t - 1) * (F.f 7 (x 5) - F.f 7 (x 0)) =
        -F.f 7 (x 4) * (s + (1 + r) * (1 - s)) := by
      rw [hG5]; linear_combination (-1 : ℝ) * hEG
    have h2 : 0 < -F.f 7 (x 4) * (s + (1 + r) * (1 - s)) :=
      mul_pos (by linarith) (by nlinarith [mul_pos hρ (sub_pos.mpr hs1)])
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + t - 1) (neg_nonneg.mpr hc)]
  have hK : 0 < B * (F.f 7 (x 4) - F.f 7 (x 0)) - C * (F.f 7 (x 5) - F.f 7 (x 0)) := by
    have h : s * (B * (F.f 7 (x 4) - F.f 7 (x 0)) - C * (F.f 7 (x 5) - F.f 7 (x 0))) =
        -B * F.f 7 (x 5) := by
      linear_combination B * hG3 + (F.f 7 (x 5) - F.f 7 (x 0)) * E2
    have h2 : 0 < -B * F.f 7 (x 5) := mul_pos_of_neg_of_neg (by linarith) g5
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hs.le (neg_nonneg.mpr hc)]
  have eP7 : ⟪F.N 7, x 6 - x 4⟫ = -F.f 7 (x 4) := by
    rw [F.inner_sub 7 6 4, F.zero 7 6 (by decide)]; ring
  have ep7 : ⟪F.N 7, x 4 - x 0⟫ = F.f 7 (x 4) - F.f 7 (x 0) := F.inner_sub 7 4 0
  have eq7 : ⟪F.N 7, x 5 - x 0⟫ = F.f 7 (x 5) - F.f 7 (x 0) := F.inner_sub 7 5 0
  have hpos7 : 0 < (-F.f 7 (x 4)) * (A * B - C ^ 2) := mul_pos (by linarith) hD
  have hc1p : 0 < (t + mu) * B - (1 - s) * C := r25bbl_c1 hA hB hmu ht hD rfl E1
  -- 0345 down
  have hN3 : ⟪F.N 3, u⟫ < 0 := by
    have hf := hform (F.N 3)
    have z8 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
      rw [F.inner_sub 3 4 0, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
    have z6 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
      rw [F.inner_sub 3 5 0, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
    have p3 : ⟪F.N 3, x 6 - x 4⟫ = F.f 3 (x 6) := by
      rw [F.inner_sub 3 6 4, F.zero 3 4 (by decide)]; ring
    have m3 := F.neg 3 6 (by decide)
    rw [z8, z6, p3, eP7, ep7, eq7] at hf
    have hZ : 0 < ((t + mu) * B - (1 - s) * C) * (F.f 7 (x 4) - F.f 7 (x 0)) -
        mu * C * (F.f 7 (x 5) - F.f 7 (x 0)) := by
      have h : A * (((t + mu) * B - (1 - s) * C) * (F.f 7 (x 4) - F.f 7 (x 0)) -
          mu * C * (F.f 7 (x 5) - F.f 7 (x 0))) =
          t * (A * B - C ^ 2) * (F.f 7 (x 4) - F.f 7 (x 0)) + mu * A * (B * (F.f 7 (x 4) - F.f 7 (x 0)) -
            C * (F.f 7 (x 5) - F.f 7 (x 0))) := by
        linear_combination (-C * (F.f 7 (x 4) - F.f 7 (x 0))) * E1
      have h2 : 0 < A * (((t + mu) * B - (1 - s) * C) * (F.f 7 (x 4) - F.f 7 (x 0)) -
          mu * C * (F.f 7 (x 5) - F.f 7 (x 0))) := by
        rw [h]; exact add_pos (mul_pos (mul_pos ht hD) hp7) (mul_pos (mul_pos hmu hA) hK)
      by_contra hc; push Not at hc
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hA.le hc]
    have hf' : ⟪F.N 3, u⟫ * ((-F.f 7 (x 4)) * (A * B - C ^ 2)) =
        L * F.f 3 (x 6) * (((t + mu) * B - (1 - s) * C) * (F.f 7 (x 4) - F.f 7 (x 0)) -
          mu * C * (F.f 7 (x 5) - F.f 7 (x 0))) := by linear_combination hf
    exact r25bbl_sgn_neg hf' hpos7 (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hL m3) hZ)
  -- 126 nonzero
  have hN5 : ⟪F.N 5, u⟫ ≠ 0 := by
    have hf := hform (F.N 5)
    have P5 : ⟪F.N 5, x 6 - x 4⟫ = -F.f 5 (x 4) := by
      rw [F.inner_sub 5 6 4, F.zero 5 6 (by decide)]; ring
    have p5 : ⟪F.N 5, x 4 - x 0⟫ = F.f 5 (x 4) - F.f 5 (x 0) := F.inner_sub 5 4 0
    have q5 : ⟪F.N 5, x 5 - x 0⟫ = F.f 5 (x 5) - F.f 5 (x 0) := F.inner_sub 5 5 0
    rw [P5, p5, q5, eP7, ep7, eq7] at hf
    obtain ⟨fx3, fx2⟩ := r25bbl_frel F hdec e25 5
    rw [F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at fx2
    have n3 := F.neg 5 3 (by decide)
    have n4 := F.neg 5 4 (by decide)
    have n5 := F.neg 5 5 (by decide)
    have hF5 : F.f 5 (x 5) = (1 + r) * F.f 5 (x 4) := by linarith
    have key := r25bbl_keyM hF5 fx3 hG5 hG3
    have hM : 0 < -(F.f 7 (x 4) * F.f 5 (x 0) - F.f 5 (x 4) * F.f 7 (x 0)) := by
      have h1 := mul_pos_of_neg_of_neg g4 n3
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s + t - 1) (neg_nonneg.mpr hc)]
    have hBC : 0 < B - C := by
      have h : (1 - t) * (B - C) = C * (s + t - 1) := by linear_combination E2
      have h2 : 0 < C * (s + t - 1) := mul_pos hC (by linarith)
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1.le) (neg_nonneg.mpr hc)]
    have hbr : 0 < ((t + mu) * B - (1 - s) * C) - mu * C := by
      have h : A * (((t + mu) * B - (1 - s) * C) - mu * C) = t * (A * B - C ^ 2) + mu * A * (B - C) := by
        linear_combination (-C) * E1
      have h2 : 0 < A * (((t + mu) * B - (1 - s) * C) - mu * C) := by
        rw [h]; exact add_pos (mul_pos ht hD) (mul_pos (mul_pos hmu hA) hBC)
      by_contra hc; push Not at hc
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hA.le hc]
    rw [hF5, hG5] at hf
    have hf' : ⟪F.N 5, u⟫ * ((-F.f 7 (x 4)) * (A * B - C ^ 2)) =
        L * (-(F.f 7 (x 4) * F.f 5 (x 0) - F.f 5 (x 4) * F.f 7 (x 0))) *
          (((t + mu) * B - (1 - s) * C) - mu * C) := by linear_combination hf
    exact (r25bbl_sgn_pos hf' hpos7 (mul_pos (mul_pos hL hM) hbr)).ne'
  have hfl : F.f 7 (x 0) < F.f 7 (x 5) := by linarith
  subst hu
  exact ⟨s0, mu, hmu, hN4, a, e1, e2, hN3, hN1, hN5, c, d02, d06, d26, hfl, hoff⟩

end Minimality.T24.OSpec
