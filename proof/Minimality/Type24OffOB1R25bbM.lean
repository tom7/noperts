module

public import Minimality.Type24OffOB1R25bbB57

/-!
# Type 24 off-`OB1`: on R25bb with `Q > 0`, `L20 < 0` gives `M025Let3` (job R25BB-M025)

nopert229 notes/R25BBL-SPEC.md, sections 14-15b.
* `r25bbl_base5`: frame facts on R25bb with `Q > 0` (`x2 - x5 = ρ (x6 - x4)`, `⟪x4 - x0, x5 - x0⟫ < 0`, normals 8 and 2);
* `r25bbl_nm_literals`: the M025 view literals (all but facet 236 need no metric letter; `Nm7 = ρ L20`);
* `r25bbl_M025Let3_of_L20`: R25bb, `Q > 0`, `L20 < 0` give `M025Let3` (no prem needed);
* `r25bbl_C1`: b3's facet-046 letter for `L20 ≥ 0` from one affine hypothesis `hA` (not yet derived).
-/

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.OSpec

open Minimality.T24.Mer

variable {x : Fin 7 → ℝ³}

/-- Base facts on `R25bb` with `Q > 0`: vertical parallelism `x2 - x5 = ρ (x6 - x4)`, `ρ > 0`, the
coordinates `x3 - x0 = s g8 + t g6`, `m = <g8,g6> < 0`, and the facets `346`, `235` parallel to edges. -/
theorem r25bbl_base5 (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : 0 < ⟪x 3 - x 4, x 3 - x 5⟫) :
    ∃ ρ s t c8 c2 : ℝ, 0 < ρ ∧ x 2 - x 5 = ρ • (x 6 - x 4) ∧ 0 < s ∧ 0 < t ∧
      x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧
      ⟪x 4 - x 0, x 5 - x 0⟫ < 0 ∧ (1 - t) * ⟪x 5 - x 0, x 5 - x 0⟫ = s * ⟪x 4 - x 0, x 5 - x 0⟫ ∧
      0 < c8 ∧ (∀ y : ℝ³, ⟪F.N 8, y⟫ = c8 * ⟪x 4 - x 0, y⟫) ∧
      0 < c2 ∧ (∀ y : ℝ³, ⟪F.N 2, y⟫ = c2 * ⟪x 5 - x 3, y⟫) := by
  have hx := EdgeViewLink.inj_of_fac24 F
  obtain ⟨v1, v2⟩ := offbb_vert F h4 h5
  obtain ⟨r, hr⟩ := Minimality.T24.OSpec.offv_bb_par F h4 h5 hra hb he
  have e25 : x 2 - x 5 = (1 + r) • (x 6 - x 4) := by
    rw [add_smul, one_smul, ← hr]; abel
  obtain ⟨s, t, hs, ht, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  obtain ⟨fx3, fx2⟩ := r25bbl_frel F hdec e25 3
  rw [F.zero 3 5 (by decide), F.zero 3 4 (by decide)] at fx2
  have hρ : 0 < 1 + r := by
    have n6 := F.neg 3 6 (by decide)
    have n2 := F.neg 3 2 (by decide)
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.mpr hc) (neg_nonneg.mpr n6.le)]
  have o4_06 : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left, real_inner_comm, h4, neg_zero]
  have o4_36 : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := v1
  have o5_32 : ⟪x 3 - x 5, x 2 - x 5⟫ = 0 := by rw [e25, real_inner_smul_right, v2, mul_zero]
  have o5_02 : ⟪x 0 - x 5, x 2 - x 5⟫ = 0 := by
    rw [e25, real_inner_smul_right, show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_left,
      real_inner_comm, h5, neg_zero, mul_zero]
  have o5_30 : ⟪x 3 - x 5, x 0 - x 5⟫ = 0 := by rw [real_inner_comm]; exact hr5
  obtain ⟨n8, p8⟩ := Minimality.CSLCorner.edge_par F hx 4 0 3 6 8 (by decide) (by decide) o4_06 hra o4_36
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨n2, p2⟩ := Minimality.CSLCorner.edge_par F hx 5 3 0 2 2 (by decide) (by decide) o5_32 o5_30 o5_02
    (by decide) (by decide) (by decide) (by decide)
  have pos : ∀ a b : Fin 7, a ≠ b → 0 < ⟪x a - x b, x a - x b⟫ := fun a b h =>
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F h)
  obtain ⟨c8, hc8, q8⟩ := r25bbl_par_pos n8 (pos 0 4 (by decide)) p8
  obtain ⟨c2, hc2, q2⟩ := r25bbl_par_pos n2 (pos 3 5 (by decide)) p2
  have hP := pos 4 0 (by decide)
  have hR := pos 5 0 (by decide)
  set g8 := x 4 - x 0 with hg8
  set g6 := x 5 - x 0 with hg6
  have v43 : x 4 - x 3 = (1 - s) • g8 + (-t) • g6 := by
    rw [show x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) by abel, hdec]; module
  have v53 : x 5 - x 3 = (-s) • g8 + (1 - t) • g6 := by
    rw [show x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) by abel, hdec]; module
  have E1 : (1 - s) * ⟪g8, g8⟫ - t * ⟪g8, g6⟫ = 0 := by
    have : ⟪x 0 - x 4, x 3 - x 4⟫ = ⟪(-1 : ℝ) • g8 + (0 : ℝ) • g6, (-(1 - s)) • g8 + t • g6⟫ := by
      congr 1
      · rw [hg8]; module
      · rw [show x 3 - x 4 = -(x 4 - x 3) by abel, v43]; module
    rw [this, r25bbl_inner_comb2] at hra
    linarith
  have E2 : (1 - t) * ⟪g6, g6⟫ - s * ⟪g8, g6⟫ = 0 := by
    have : ⟪x 0 - x 5, x 3 - x 5⟫ = ⟪(0 : ℝ) • g8 + (-1 : ℝ) • g6, s • g8 + (-(1 - t)) • g6⟫ := by
      congr 1
      · rw [hg6]; module
      · rw [show x 3 - x 5 = -(x 5 - x 3) by abel, v53]; module
    rw [this, r25bbl_inner_comb2] at hr5
    linarith
  have hQe : ⟪x 3 - x 4, x 3 - x 5⟫ = ⟪(-(1 - s)) • g8 + t • g6, s • g8 + (-(1 - t)) • g6⟫ := by
    congr 1
    · rw [show x 3 - x 4 = -(x 4 - x 3) by abel, v43]; module
    · rw [show x 3 - x 5 = -(x 5 - x 3) by abel, v53]; module
  have hQt : t * ⟪x 3 - x 4, x 3 - x 5⟫ = (1 - s) * ⟪g8, g8⟫ * (1 - s - t) := by
    rw [hQe, r25bbl_inner_comb2]
    linear_combination (s + t - s * t - 1) * E1 - t ^ 2 * E2
  have hs1 : 1 < s := by
    by_contra hc; push Not at hc
    have h1 : 0 ≤ (1 - s) * ⟪g8, g8⟫ := mul_nonneg (by linarith) hP.le
    nlinarith [mul_pos ht hQ, mul_nonneg h1 (by linarith : (0:ℝ) ≤ s + t - 1)]
  have hm : ⟪g8, g6⟫ < 0 := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg ht.le hc, mul_pos (by linarith : (0:ℝ) < s - 1) hP]
  refine ⟨1 + r, s, t, c8, c2, hρ, e25, hs, ht, hdec, hm, by linarith, hc8, ?_, hc2, ?_⟩
  · intro y
    rw [q8 y, real_inner_comm, show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left]; ring
  · intro y
    rw [q2 y, show x 3 - x 5 = -(x 5 - x 3) by abel, inner_neg_right, real_inner_comm]; ring


/-- The letter `L20` of the spec (14.3 / 15b): `N7`-value of the M025 view `nm`, up to the factor `ρ > 0`. -/
noncomputable def r25bbl_L20 (F : S0xFac 9 s0x_S24 x) : ℝ :=
  (F.f 7 (x 2) - F.f 7 (x 4)) * ⟪x 0 - x 2, x 2 - x 0⟫ - (F.f 7 (x 2) - F.f 7 (x 0)) * ⟪x 0 - x 2, x 6 - x 4⟫

set_option maxHeartbeats 1600000 in
/-- **All the M025 literals of piece 4 on `R25bb`, `Q > 0`, `prem`** (prem is not needed).  With
`ρ = |x2 - x5| / |x6 - x4|`: `<N7, nm> = ρ * L20`, and the other literals hold unconditionally.
Depth letters: `<x_i - x0, nm> = <x_i - x0, x5 - x0> |x2 - x5|^2`. -/
theorem r25bbl_nm_literals (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : 0 < ⟪x 3 - x 4, x 3 - x 5⟫) :
    0 < ⟪F.N 3, m025_n x⟫ ∧ 0 < ⟪F.N 6, m025_n x⟫ ∧ ⟪F.N 4, m025_n x⟫ < 0 ∧ ⟪F.N 8, m025_n x⟫ < 0 ∧
      ⟪x 0, m025_n x⟫ < ⟪x 3, m025_n x⟫ ∧ ⟪x 4, m025_n x⟫ < ⟪x 0, m025_n x⟫ ∧
      F.f 2 (x 3) ≠ F.f 2 (x 4) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ⟪F.N 7, m025_n x⟫ = ρ * r25bbl_L20 F := by
  obtain ⟨ρ, s, t, c8, c2, hρ, e25, hs, ht, hdec, hm, E2, hc8, q8, hc2, q2⟩ :=
    r25bbl_base5 F h4 h5 hra hb he hr5 hQ
  have pos : ∀ a b : Fin 7, a ≠ b → 0 < ⟪x a - x b, x a - x b⟫ := fun a b h =>
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F h)
  have hW := pos 6 4 (by decide)
  have hR := pos 5 0 (by decide)
  have hg8w : ⟪x 4 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h4
  have hg6w : ⟪x 5 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h5
  have hex : x 2 - x 0 = (x 5 - x 0) + ρ • (x 6 - x 4) := by
    rw [← e25]; abel
  have hbe : ⟪x 5 - x 0, x 2 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hex, inner_add_right, real_inner_smul_right, hg6w]; ring
  have hee : ⟪x 2 - x 0, x 2 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ + ρ ^ 2 * ⟪x 6 - x 4, x 6 - x 4⟫ := by
    rw [hex, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hg6w, h5]
    ring
  have hew : ⟪x 2 - x 0, x 6 - x 4⟫ = ρ * ⟪x 6 - x 4, x 6 - x 4⟫ := by
    rw [hex, inner_add_left, real_inner_smul_left, hg6w]; ring
  set W := ⟪x 6 - x 4, x 6 - x 4⟫ with hWdef
  set R := ⟪x 5 - x 0, x 5 - x 0⟫ with hRdef
  set m := ⟪x 4 - x 0, x 5 - x 0⟫ with hmdef
  have hnm : m025_n x = (ρ ^ 2 * W) • (x 5 - x 0) - (R * ρ) • (x 6 - x 4) := by
    unfold m025_n
    rw [hee, hbe, hex]
    module
  have g6n : ⟪x 5 - x 0, m025_n x⟫ = ρ ^ 2 * W * R := by
    rw [hnm, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hg6w]; ring
  have g8n : ⟪x 4 - x 0, m025_n x⟫ = ρ ^ 2 * W * m := by
    rw [hnm, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hg8w]; ring
  have Nn : ∀ k : Fin 9, ⟪F.N k, m025_n x⟫ =
      ρ ^ 2 * W * (F.f k (x 5) - F.f k (x 0)) - R * ρ * (F.f k (x 6) - F.f k (x 4)) := by
    intro k
    rw [hnm, inner_sub_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub k 5 0,
      F.inner_sub k 6 4]
  have fr : ∀ k : Fin 9, F.f k (x 2) = F.f k (x 5) + ρ * (F.f k (x 6) - F.f k (x 4)) := fun k =>
    (r25bbl_frel F hdec e25 k).2
  have hρW : 0 < ρ ^ 2 * W := mul_pos (pow_pos hρ 2) hW
  have hRρ : 0 < R * ρ := mul_pos hR hρ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ρ, hρ, ?_⟩
  · rw [Nn 3, F.zero 3 5 (by decide), F.zero 3 0 (by decide), F.zero 3 4 (by decide)]
    have := F.neg 3 6 (by decide)
    nlinarith
  · rw [Nn 6]
    have a := fr 6
    rw [F.zero 6 2 (by decide), F.zero 6 5 (by decide)] at a
    have h64 : F.f 6 (x 6) - F.f 6 (x 4) = 0 := by
      have : ρ * (F.f 6 (x 6) - F.f 6 (x 4)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hρ.ne'
      · exact h
    rw [h64, F.zero 6 5 (by decide)]
    have := F.neg 6 0 (by decide)
    nlinarith
  · rw [Nn 4]
    rw [F.zero 4 6 (by decide), F.zero 4 4 (by decide), F.zero 4 0 (by decide)]
    have := mul_neg_of_pos_of_neg hρW (F.neg 4 5 (by decide))
    linarith
  · rw [Nn 8, F.zero 8 6 (by decide), F.zero 8 4 (by decide)]
    have e : F.f 8 (x 5) - F.f 8 (x 0) = c8 * m := by
      rw [← F.inner_sub 8 5 0, q8]
    rw [e]
    have := mul_neg_of_pos_of_neg (mul_pos hρW hc8) hm
    linarith
  · have e : ⟪x 3 - x 0, m025_n x⟫ = ρ ^ 2 * W * R := by
      rw [hdec, inner_add_left, real_inner_smul_left, real_inner_smul_left, g8n, g6n]
      linear_combination (ρ ^ 2 * W) * (-(E2))
    have := inner_sub_left (𝕜 := ℝ) (x 3) (x 0) (m025_n x)
    have := mul_pos hρW hR
    linarith
  · have := inner_sub_left (𝕜 := ℝ) (x 4) (x 0) (m025_n x)
    have := mul_neg_of_pos_of_neg hρW hm
    linarith
  · intro h
    have e : F.f 2 (x 3) - F.f 2 (x 4) = -(c2 * ⟪x 3 - x 4, x 3 - x 5⟫) := by
      rw [← F.inner_sub 2 3 4, q2]
      have : ⟪x 5 - x 3, x 3 - x 4⟫ = -⟪x 3 - x 4, x 3 - x 5⟫ := by
        rw [real_inner_comm, ← inner_neg_right]; congr 1; abel
      rw [this]; ring
    have := mul_pos hc2 hQ
    linarith
  · rw [Nn 7]
    have a := fr 7
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at a
    have i1 : ⟪x 0 - x 2, x 2 - x 0⟫ = -(R + ρ ^ 2 * W) := by
      rw [show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_left, hee]
    have i2 : ⟪x 0 - x 2, x 6 - x 4⟫ = -(ρ * W) := by
      rw [show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_left, hew]
    unfold r25bbl_L20
    rw [i1, i2, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
    linear_combination (-(ρ ^ 2 * W)) * a


/-- **Imp 1**: on `R25bb` with `Q > 0` (prem is not needed) and `L20 < 0`, `M025Let3` holds
(second alternative of `M025Let2`: rim `0 2 3 4`). -/
theorem r25bbl_M025Let3_of_L20 (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : 0 < ⟪x 3 - x 4, x 3 - x 5⟫) (hL : r25bbl_L20 F < 0) : M025Let3 F := by
  obtain ⟨d3, d6, a4, a8, h03, h40, f34, ρ, hρ, h7⟩ := r25bbl_nm_literals F h4 h5 hra hb he hr5 hQ
  have a7 : ⟪F.N 7, m025_n x⟫ < 0 := by rw [h7]; exact mul_neg_of_pos_of_neg hρ hL
  exact Or.inl (Or.inr ⟨⟨d3, d6⟩, Or.inr ⟨a7, a8, a4, h03, h40, f34⟩⟩)

/-- Pure-real core of **Imp 2 (C1)**.  `u0 = -f7(x0)`, `u4 = -f7(x4)`, `x1 - x0 = α g8 + β g6 + γ w`.
`hL` is `L20 ≥ 0`, `hA` the affine residual. -/
theorem r25bbl_C1_core {ρ W m R s t α β γ u0 u4 : ℝ} (hρ : 0 < ρ) (hW : 0 < W) (hm : m < 0) (hR : 0 < R)
    (hs : 0 < s) (hu4 : 0 < u4) (E2 : (1 - t) * R = s * m)
    (hL : 0 ≤ ρ * W * u0 - (R + ρ ^ 2 * W) * u4)
    (hA : s * u4 * (ρ * β - γ) + max α 0 * ((t - 1) * (u0 - ρ * u4)) < 0) :
    ρ * W * (ρ * β - γ) - α * m < 0 := by
  have ht1 : 0 < t - 1 := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos hs (neg_pos.mpr hm), mul_nonneg hR.le (neg_nonneg.mpr hc)]
  have hsm : R * (t - 1) = -(s * m) := by linarith
  have hρW : 0 < ρ * W := mul_pos hρ hW
  have hsu : 0 < s * u4 := mul_pos hs hu4
  rcases le_or_gt 0 α with ha | ha
  · rw [max_eq_left ha] at hA
    have h1 : R * u4 ≤ ρ * W * (u0 - ρ * u4) := by nlinarith
    have h2 : α * (t - 1) * (R * u4) ≤ α * (t - 1) * (ρ * W * (u0 - ρ * u4)) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg ha ht1.le)
    have h3 : s * u4 * (ρ * W * (ρ * β - γ) - α * m) < 0 := by
      have : s * u4 * (ρ * W * (ρ * β - γ) - α * m) ≤ ρ * W * (s * u4 * (ρ * β - γ) +
          α * ((t - 1) * (u0 - ρ * u4))) := by
        have e : s * u4 * (ρ * W * (ρ * β - γ) - α * m) =
            ρ * W * (s * u4 * (ρ * β - γ)) + α * (t - 1) * (R * u4) := by
          linear_combination (-(α * u4)) * hsm
        rw [e]; nlinarith [h2]
      have h4 := mul_neg_of_pos_of_neg hρW hA
      linarith
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hsu.le hc]
  · rw [max_eq_right ha.le] at hA
    have : ρ * β - γ < 0 := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg hsu.le hc]
    nlinarith [mul_pos hρW (neg_pos.mpr this), mul_pos_of_neg_of_neg ha hm]


set_option maxHeartbeats 1600000 in
/-- **Imp 2 (C1), reduction.**  `R25bb`, `Q > 0`, `L20 ≥ 0` give `N4 > 0` for the b3 view `bn` (the facet-046
letter of `b3`) from the affine residual `hA` (`x1 - x0 = α g8 + β g6 + γ w`, `u0 = -f7(x0)`, `u4 = -f7(x4)`):
`s u4 (ρβ - γ) + max(α,0) (t-1)(u0 - ρ u4) < 0`.  `prem` enters only through `hA` (not derived here). -/
theorem r25bbl_C1 (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : 0 < ⟪x 3 - x 4, x 3 - x 5⟫) (hL : 0 ≤ r25bbl_L20 F) (α β γ : ℝ)
    (hx1 : x 1 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + γ • (x 6 - x 4))
    (hA : ∀ ρ s t : ℝ, x 2 - x 5 = ρ • (x 6 - x 4) →
      x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) →
      s * (-F.f 7 (x 4)) * (ρ * β - γ) +
        max α 0 * ((t - 1) * ((-F.f 7 (x 0)) - ρ * (-F.f 7 (x 4)))) < 0) :
    0 < (F.f 4 (x 1) - F.f 4 (x 0)) * ⟪x 2 - x 0, x 2 - x 0⟫ -
      (F.f 4 (x 2) - F.f 4 (x 0)) * ⟪x 1 - x 0, x 2 - x 0⟫ := by
  obtain ⟨ρ, s, t, c8, c2, hρ, e25, hs, ht, hdec, hm, E2, hc8, q8, hc2, q2⟩ :=
    r25bbl_base5 F h4 h5 hra hb he hr5 hQ
  have hA' := hA ρ s t e25 hdec
  have pos : ∀ a b : Fin 7, a ≠ b → 0 < ⟪x a - x b, x a - x b⟫ := fun a b h =>
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F h)
  have hW := pos 6 4 (by decide)
  have hR := pos 5 0 (by decide)
  have hg8w : ⟪x 4 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h4
  have hg6w : ⟪x 5 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h5
  have hex : x 2 - x 0 = (x 5 - x 0) + ρ • (x 6 - x 4) := by rw [← e25]; abel
  have hee : ⟪x 2 - x 0, x 2 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ + ρ ^ 2 * ⟪x 6 - x 4, x 6 - x 4⟫ := by
    rw [hex, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, hg6w, h5]
    ring
  have hew : ⟪x 2 - x 0, x 6 - x 4⟫ = ρ * ⟪x 6 - x 4, x 6 - x 4⟫ := by
    rw [hex, inner_add_left, real_inner_smul_left, hg6w]; ring
  have hme : ⟪x 1 - x 0, x 2 - x 0⟫ = α * ⟪x 4 - x 0, x 5 - x 0⟫ + β * ⟪x 5 - x 0, x 5 - x 0⟫ +
      γ * (ρ * ⟪x 6 - x 4, x 6 - x 4⟫) := by
    rw [hx1, hex]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [hg6w, hg8w, real_inner_comm (x 5 - x 0) (x 4 - x 0), h5]
    ring
  have hf1 : F.f 4 (x 1) - F.f 4 (x 0) = β * F.f 4 (x 5) := by
    rw [← F.inner_sub 4 1 0, hx1]
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub 4 4 0, F.inner_sub 4 5 0,
      F.inner_sub 4 6 4]
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)]; ring
  have hf2 : F.f 4 (x 2) - F.f 4 (x 0) = F.f 4 (x 5) := by
    have := (r25bbl_frel F hdec e25 4).2
    rw [F.zero 4 6 (by decide), F.zero 4 4 (by decide), F.zero 4 0 (by decide)] at *
    linarith
  have hL20 : r25bbl_L20 F = ρ * ⟪x 6 - x 4, x 6 - x 4⟫ * (-F.f 7 (x 0)) -
      (⟪x 5 - x 0, x 5 - x 0⟫ + ρ ^ 2 * ⟪x 6 - x 4, x 6 - x 4⟫) * (-F.f 7 (x 4)) := by
    have i1 : ⟪x 0 - x 2, x 2 - x 0⟫ = -(⟪x 5 - x 0, x 5 - x 0⟫ + ρ ^ 2 * ⟪x 6 - x 4, x 6 - x 4⟫) := by
      rw [show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_left, hee]
    have i2 : ⟪x 0 - x 2, x 6 - x 4⟫ = -(ρ * ⟪x 6 - x 4, x 6 - x 4⟫) := by
      rw [show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_left, hew]
    unfold r25bbl_L20
    rw [i1, i2, F.zero 7 2 (by decide)]
    ring
  have core := r25bbl_C1_core (ρ := ρ) (W := ⟪x 6 - x 4, x 6 - x 4⟫) (m := ⟪x 4 - x 0, x 5 - x 0⟫)
    (R := ⟪x 5 - x 0, x 5 - x 0⟫) (s := s) (t := t) (α := α) (β := β) (γ := γ)
    (u0 := -F.f 7 (x 0)) (u4 := -F.f 7 (x 4)) hρ hW hm hR hs
    (by linarith [F.neg 7 4 (by decide)]) E2 (by rw [← hL20]; exact hL) hA'
  rw [hf1, hf2, hme, hee]
  have := mul_pos_of_neg_of_neg (F.neg 4 5 (by decide)) core
  nlinarith [this]

end Minimality.T24.OSpec
