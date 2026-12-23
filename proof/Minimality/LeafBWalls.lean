module

public import Minimality.LeafBUV
public import Minimality.LeafBP4c
public import Minimality.LeafBP7
public import Minimality.A81
public import Minimality.A66
public import Minimality.A48b
public import Minimality.A11
public import Minimality.A61

@[expose] public section

set_option autoImplicit false

/-!
# LeafBWalls: `Part11b_Walls` (Astra A136 sec. 3): the `U = 0` wall, shifted view `R = N + eta (B - A)`.
-/

namespace Minimality.LeafB

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72 Minimality.A80

variable {x : Fin 7 → ℝ³}

theorem wall_small1 {a : ℝ} (b : ℝ) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ a / (|b| + 1)) :
    0 < a + η * b := by
  have hb : 0 < |b| + 1 := by positivity
  have h2 : η * (|b| + 1) ≤ a := (le_div_iff₀ hb).1 h1
  nlinarith [mul_nonneg h0.le (abs_nonneg b), mul_le_mul_of_nonneg_left (neg_abs_le b) h0.le]

theorem wall_Dpos_scalar {g Y i j k e f β : ℝ} (hg : 0 < g) (hY : 0 < Y) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (he : 0 < e) (hf : 0 < f) (hβ : 0 < β)
    (hcap : e * ((Y + j) * i + (g + j) * k) ≤ (f - β) * (g * Y - j ^ 2)) :
    0 < f * Y + β * j - e * k := by
  by_contra h
  push Not at h
  have h1 : (g + j) * (f * Y + β * j) ≤ (g + j) * (e * k) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith only [mul_nonneg he.le (mul_nonneg (show 0 ≤ Y + j by linarith) hi),
    mul_pos hβ (mul_pos hg hY), mul_nonneg hf.le (mul_nonneg hj hY.le),
    mul_nonneg hβ.le (mul_nonneg hg.le hj), mul_nonneg hf.le (sq_nonneg j), hY, hj, hcap, h1, he,
    hi, hβ, hg, hf]

theorem wall_V {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : UVCtx x F s t) (hU : Uq F = 0) :
    ∃ V : ℝ, 0 < V ∧ V < 1 ∧ oblX0 x 4 = 1 - V * oblX6 x 4 ∧ oblX0 x 5 = 1 - V * oblX6 x 5 ∧
      oblX0 x 3 = 1 - V * oblX6 x 3 ∧ oblX6 x 3 ≤ oblX6 x 4 := by
  have hL := h.1
  have Tt := M4.type24OfFac F
  have r0 : 0 < oblX6 x 3 := Tt.X6_pos (v := 3) (by decide)
  have hnA : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
  have hnB : ⟪F.N 3, x 2 - x 1⟫ = 0 := by
    unfold Uq at hU
    rcases div_eq_zero_iff.1 hU with h | h
    · exact h
    · exact absurd h hnA.ne'
  have hC : ⟪F.N 3, x 6 - x 1⟫ = Vq F * ⟪F.N 3, x 0 - x 1⟫ := by
    unfold Vq; field_simp
  have key : ∀ v : Fin 7, v ∈ s0x_S24 3 → oblX0 x v + Vq F * oblX6 x v = 1 := by
    intro v hv
    have E := P4c.n3_frame_eqs F v hv
    rw [hnB, hC] at E
    apply mul_right_cancel₀ hnA.ne'
    linear_combination E
  have e3 := key 3 (by decide)
  have e4 := key 4 (by decide)
  have e5 := key 5 (by decide)
  have hp1 : oblX0 x 3 < 1 := hL.p1
  have hV0 : 0 < Vq F := by
    by_contra hV; push Not at hV
    nlinarith [mul_nonneg (neg_nonneg.2 hV) r0.le]
  have hgt := (A11.pq_pr_gt hL.cr hL.q1 hL.r1).2
  have y := TailK1aClose.yf_obl F 3
  rw [y.1, y.2.2] at hgt
  have hV1 : Vq F < 1 := by
    by_contra hV; push Not at hV
    linarith only [mul_nonneg (sub_nonneg.2 hV) r0.le, e3, hgt, hV, r0]
  have hJ : 0 ≤ A59.J8 F := by
    unfold A59.J8
    exact div_nonneg hL.j8 (neg_pos.2 (F.neg 8 1 (by decide))).le
  have K := A61.k8_nonpos F hJ
  unfold A59.K8 at K
  refine ⟨Vq F, hV0, hV1, by linarith, by linarith, by linarith, ?_⟩
  by_contra hlt; push Not at hlt
  have hp : oblX0 x 3 = 1 - Vq F * oblX6 x 3 := by linarith
  have ha : oblX0 x 4 = 1 - Vq F * oblX6 x 4 := by linarith
  rw [hp, ha] at K
  linarith only [mul_pos (sub_pos.2 hV1) (sub_pos.2 hlt), K, hV1, hlt]

theorem wall_Dpos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hβ : 0 < 1 - oblX0 x 5) :
    0 < ⟪x 6 - x 1, x 5 - x 0⟫ := by
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, -⟩ := A81.ingredients F hCR hq hr
  have Tt := M4.type24OfFac F
  have he : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  obtain ⟨c00, c01, c02, c11, c12, c22⟩ := A81.gm_in x
  have hY : 0 < Gm x 2 2 := by
    rw [c22]; exact real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have hcap := cap5v hCR hq
  have hn5 : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, coord_eq F 5]; module
  have hC : x 6 - x 1 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) := by module
  have hDD : ⟪x 6 - x 1, x 5 - x 0⟫ = oblX6 x 5 * Gm x 2 2 + (1 - oblX0 x 5) * (-Gm x 0 2) - oblX2 x 5 * (-Gm x 1 2) := by
    conv_lhs => rw [hC, hn5]
    rw [inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22]; ring
  rw [hDD]
  refine wall_Dpos_scalar (g := Gm x 0 0) (Y := Gm x 2 2) (i := -Gm x 0 1) (j := -Gm x 0 2)
    (k := -Gm x 1 2) (e := oblX2 x 5) (f := oblX6 x 5) (β := 1 - oblX0 x 5) g00 hY i0 j0 he hf hβ ?_
  have : Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2 = Gm x 0 0 * Gm x 2 2 - (-Gm x 0 2) ^ 2 := by ring
  linarith only [hcap]


/-- `(x3 - x2) . (x2 - x0) < 0` (the `key` of `A81.z32_lt`). -/
theorem wall_key32 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) : ⟪x 3 - x 2, x 2 - x 0⟫ < 0 := by
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3, -, -, h3a, h3b, -⟩ := A81.ingredients F hCR hq hr
  have h1 := A46.cap_first hCR hq hr (w := omega3 x) e3
  have hw : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have y := TailK1aClose.yf_obl F 3
  obtain ⟨c00, c01, c02, c11, c12, c22⟩ := A81.gm_in x
  have cm1 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
  have cm2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
  have cm3 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  have hv : x 3 - x 2 = oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 - 1) • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, coord_eq F 3]; module
  have hb : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have P := A81.pure_vBA (p := oblX0 x 3) (q := oblX2 x 3) (r := oblX6 x 3) (w := omega3 x)
    (g := Gm x 0 0) (X := Gm x 1 1) (i := -Gm x 0 1) (j := -Gm x 0 2) (k := -Gm x 1 2)
    (by rw [← y.1]; exact hp) (by rw [← y.2.1]; exact hq) i0 k0 hw (by rw [← y.1, ← y.2.1, ← y.2.2]; exact e3)
    h1 h3a
  have eq : ⟪x 3 - x 2, x 2 - x 0⟫ = oblX0 x 3 * (⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 0 - x 1⟫) +
      (oblX2 x 3 - 1) * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) +
      oblX6 x 3 * (⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫) := by
    rw [hv, hb, A81.inner_vBA]
  rw [c00, c01, c02, c11, c12] at P
  rw [eq]
  linarith only [P]

set_option maxHeartbeats 3200000 in
theorem part11b_proof : Part11b_Walls := by
  intro x F s t h hU hD hN
  obtain ⟨V, hV0, hV1, ha, hd, hp, hrc⟩ := wall_V h hU
  have hLH := h.1
  have hCR := hLH.cr
  have Tt := M4.type24OfFac F
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  have hst := TailHinge.s_add_t_gt_one F hx3
  obtain ⟨hq1, hq2, hq3⟩ := A61.quad_obl F hs ht hx3
  have hs1 := hLH.s1
  have c0 : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have f0 : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have e0 : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hcf : oblX6 x 5 < oblX6 x 4 := by
    by_contra hle; push Not at hle
    linarith only [hrc, hq3, mul_pos (sub_pos.2 hst) f0, mul_nonneg (sub_nonneg.2 hs1.le) (sub_nonneg.2 hle)]
  have hrf : oblX6 x 5 < oblX6 x 3 := by
    linarith only [hq3, mul_pos hs (sub_pos.2 hcf), mul_pos (sub_pos.2 hst) f0]
  have hβ : 0 < 1 - oblX0 x 5 := by rw [hd]; linarith only [mul_pos hV0 f0]
  have hDD := wall_Dpos hCR hLH.q1 hLH.r1 hβ
  have hD1 : 0 < ⟪x 4 - x 1, x 5 - x 0⟫ := by
    have e : x 4 - x 1 = (x 4 - x 6) + (x 6 - x 1) := by abel
    rw [e, inner_add_left]; unfold Dg4 at hD; linarith only [hDD, hD]
  have hN' : 0 < ⟪x 5 - x 4, x 5 - x 0⟫ := by
    have e : x 5 - x 4 = (x 5 - x 0) - (x 4 - x 0) := by abel
    rw [e, inner_sub_left]; unfold Ng2 Pg at hN; linarith only [hN]
  have hD' : 0 < ⟪x 4 - x 6, x 5 - x 0⟫ := hD
  have n8N : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
    have hq := hx3
    have c := congrArg (fun v => ⟪F.N 8, v⟫) hq
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at c
    rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at c
    have h80 := F.neg 8 0 (by decide)
    by_contra hle; push Not at hle
    rw [F.inner_sub] at hle
    linarith only [c, mul_nonneg ht.le (neg_nonneg.2 hle), mul_pos (sub_pos.2 hs1) (neg_pos.2 h80)]
  -- small eta
  have hS46 : 0 < oblX6 x 5 * (1 - V) := mul_pos f0 (sub_pos.2 hV1)
  obtain ⟨η, hη, e1, e2, e3, e4, e5⟩ : ∃ η : ℝ, 0 < η ∧
      η ≤ ⟪F.N 8, x 5 - x 0⟫ / (|⟪F.N 8, x 2 - x 0⟫| + 1) ∧
      η ≤ ⟪x 4 - x 6, x 5 - x 0⟫ / (|⟪x 4 - x 6, x 2 - x 0⟫| + 1) ∧
      η ≤ ⟪x 4 - x 1, x 5 - x 0⟫ / (|⟪x 4 - x 1, x 2 - x 0⟫| + 1) ∧
      η ≤ ⟪x 5 - x 4, x 5 - x 0⟫ / (|⟪x 5 - x 4, x 2 - x 0⟫| + 1) ∧
      η ≤ oblX6 x 5 * (1 - V) / (|oblX6 x 4 - 1| + 1) := by
    have p1 : 0 < ⟪F.N 8, x 5 - x 0⟫ / (|⟪F.N 8, x 2 - x 0⟫| + 1) := div_pos n8N (by positivity)
    have p2 : 0 < ⟪x 4 - x 6, x 5 - x 0⟫ / (|⟪x 4 - x 6, x 2 - x 0⟫| + 1) := div_pos hD' (by positivity)
    have p3 : 0 < ⟪x 4 - x 1, x 5 - x 0⟫ / (|⟪x 4 - x 1, x 2 - x 0⟫| + 1) := div_pos hD1 (by positivity)
    have p4 : 0 < ⟪x 5 - x 4, x 5 - x 0⟫ / (|⟪x 5 - x 4, x 2 - x 0⟫| + 1) := div_pos hN' (by positivity)
    have p5 : 0 < oblX6 x 5 * (1 - V) / (|oblX6 x 4 - 1| + 1) := div_pos hS46 (by positivity)
    refine ⟨min (min (min _ _) (min _ _)) _, lt_min (lt_min (lt_min p1 p2) (lt_min p3 p4)) p5, ?_, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    · exact min_le_right _ _
  obtain ⟨R, hRN⟩ : ∃ R : ℝ³, R = (x 5 - x 0) + η • (x 2 - x 0) := ⟨_, rfl⟩
  obtain ⟨xs, hxs⟩ : ∃ xs : ℝ, xs = (1 - oblX0 x 5) + η := ⟨_, rfl⟩
  have xs0 : 0 < xs := by rw [hxs]; exact add_pos hβ hη
  have hy := add_pos e0 hη
  have hR : R = -xs • (x 0 - x 1) + (oblX2 x 5 + η) • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [hRN, hxs, show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel,
      show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, coord_eq F 5]
    module
  have iR : ∀ v : ℝ³, ⟪v, R⟫ = ⟪v, x 5 - x 0⟫ + η * ⟪v, x 2 - x 0⟫ := by
    intro v; rw [hRN, inner_add_right, real_inner_smul_right]
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F xs0 hy f0 (A581.n7_tilt F (B17Bridge.w_pos hCR)) hR
  have n3 : ⟪F.N 3, R⟫ < 0 := by
    rw [iR, F.inner_sub, F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]
    linarith only [mul_pos hη (neg_pos.2 (F.neg 3 2 (by decide)))]
  have n4 : ⟪F.N 4, R⟫ < 0 := by
    rw [iR, F.inner_sub, F.inner_sub, F.zero 4 0 (by decide)]
    linarith only [mul_pos hη (neg_pos.2 (F.neg 4 2 (by decide))), F.neg 4 5 (by decide)]
  have n6 : 0 < ⟪F.N 6, R⟫ := by
    rw [iR, F.inner_sub, F.inner_sub, F.zero 6 5 (by decide), F.zero 6 2 (by decide)]
    linarith only [F.neg 6 0 (by decide), mul_pos hη (neg_pos.2 (F.neg 6 0 (by decide)))]
  have n8 : 0 < ⟪F.N 8, R⟫ := by rw [iR]; exact wall_small1 _ hη e1
  have n2 : LexPos3 (-⟪F.N 2, R⟫) (-⟪F.N 2, -(x 0 - x 1)⟫) 0 := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [iR, F.inner_sub, F.inner_sub, F.zero 2 5 (by decide), F.zero 2 2 (by decide),
        F.zero 2 0 (by decide)]; ring
    · rw [inner_neg_right, F.inner_sub, F.zero 2 0 (by decide)]
      linarith only [F.neg 2 1 (by decide)]
  have z6 : 0 < ⟪x 4 - x 6, R⟫ := by rw [iR]; exact wall_small1 _ hη e2
  have z1 : 0 < ⟪x 4 - x 1, R⟫ := by rw [iR]; exact wall_small1 _ hη e3
  have z5 : 0 < ⟪x 5 - x 4, R⟫ := by rw [iR]; exact wall_small1 _ hη e4
  have h0 := z0_neg F hCR xs0 hy.le f0.le hR
  have z3 := z3_gt_z4 F hCR R h0 z1 z5
  have z32 : ⟪x 3 - x 2, R⟫ < 0 := by
    have key := wall_key32 F hCR hLH.q1 hLH.r1
    rw [iR]
    have hP5 : ⟪x 3 - x 2, x 5 - x 0⟫ ≤ 0 := by
      have := hLH.p5
      unfold Res236K.P5 at this
      rwa [real_inner_comm] at this
    linarith only [hP5, mul_pos hη (neg_pos.2 key)]
  have z2 : 0 < ⟪x 2 - x 4, R⟫ := by
    have : x 2 - x 4 = -(x 3 - x 2) + (x 3 - x 4) := by abel
    rw [this, inner_add_left, inner_neg_left]; exact add_pos (neg_pos.2 z32) z3
  -- determinant data
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have hdd := det3_e026_ne F
  have hdd2 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 hdd
  have E53 : x 3 - x 5 = (oblX0 x 3 - oblX0 x 5) • (x 0 - x 1) + (oblX2 x 3 - oblX2 x 5) • (x 2 - x 1) +
      (oblX6 x 3 - oblX6 x 5) • (x 6 - x 1) := by
    rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, coord_eq F 3, coord_eq F 5]; module
  have E34 : x 4 - x 3 = (oblX0 x 4 - oblX0 x 3) • (x 0 - x 1) + (oblX2 x 4 - oblX2 x 3) • (x 2 - x 1) +
      (oblX6 x 4 - oblX6 x 3) • (x 6 - x 1) := by
    rw [show x 4 - x 3 = (x 4 - x 1) - (x 3 - x 1) by abel, coord_eq F 3, coord_eq F 4]; module
  have E46 : x 6 - x 4 = (-oblX0 x 4) • (x 0 - x 1) + (-oblX2 x 4) • (x 2 - x 1) +
      (1 - oblX6 x 4) • (x 6 - x 1) := by
    rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, coord_eq F 4]; module
  set dd := det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) with hdd'
  have ee : ∀ X : ℝ, dd * (X * dd) = X * (dd * dd) := fun X => by ring
  have S53 : (oblX0 x 3 - oblX0 x 5) * oblX6 x 5 + (oblX6 x 3 - oblX6 x 5) * xs =
      (oblX6 x 3 - oblX6 x 5) * η := by rw [hxs, hp, hd]; ring
  have S34 : (oblX0 x 4 - oblX0 x 3) * oblX6 x 5 + (oblX6 x 4 - oblX6 x 3) * xs =
      (oblX6 x 4 - oblX6 x 3) * η := by rw [hxs, hp, hd, ha]; ring
  have S46 : -oblX0 x 4 * oblX6 x 5 + (1 - oblX6 x 4) * xs =
      -(oblX6 x 5 * (1 - V) + η * (oblX6 x 4 - 1)) := by rw [hxs, hd, ha]; ring
  have S46n : 0 < oblX6 x 5 * (1 - V) + η * (oblX6 x 4 - 1) := by
    have := wall_small1 (a := oblX6 x 5 * (1 - V)) (oblX6 x 4 - 1) hη e5
    exact this
  have g53 : 0 < dd * det3 (x 3 - x 5) (x 2 - x 1) R := by
    rw [det3_cc E53 hB hR, ee]
    exact mul_pos (by linarith only [S53, mul_pos (sub_pos.2 hrf) hη]) hdd2
  have g46 : dd * det3 (x 6 - x 4) (x 2 - x 1) R < 0 := by
    rw [det3_cc E46 hB hR, ee]
    exact mul_neg_of_neg_of_pos (by linarith only [S46, S46n]) hdd2
  rcases hrc.lt_or_eq with hlt | heq
  · -- strict: the shifted split
    have g34 : LexPos3 (dd * det3 (x 4 - x 3) (x 2 - x 1) R)
        (dd * det3 (x 4 - x 3) (x 2 - x 1) (-(x 0 - x 1))) 0 := by
      refine Or.inl ?_
      rw [det3_cc E34 hB hR, ee]
      exact mul_pos (by linarith only [S34, mul_pos (sub_pos.2 hlt) hη]) hdd2
    have hsp := A81.shiftSplitLex F hCR xs0 hy f0 hR n2 n3 n4 n6 n8 g53 g34 g46 z6 z1 z2 z5
    exact A48b.noSplit_of_dom F hCR hsp
  · -- c = r: parallel edge `34`, edge-plane view
    have hfac : ∀ t : Fin 9,
        LexPos3 (if patU t then ⟪F.N t, R⟫ else -⟪F.N t, R⟫)
          (if patU t then ⟪F.N t, -(x 0 - x 1)⟫ else -⟪F.N t, -(x 0 - x 1)⟫)
          (if patU t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫) := by
      intro t
      fin_cases t
      · exact Or.inl (by simp [patU]; linarith only [n0])
      · exact Or.inl (by simp [patU]; linarith only [n1])
      · simpa [patU] using n2
      · exact Or.inl (by simp [patU]; linarith only [n3])
      · exact Or.inl (by simp [patU]; linarith only [n4])
      · exact Or.inl (by simp [patU]; linarith only [n5])
      · exact Or.inl (by simp [patU]; linarith only [n6])
      · exact Or.inl (by simp [patU]; linarith only [n7])
      · exact Or.inl (by simp [patU]; linarith only [n8])
    obtain ⟨d25, d61⟩ := auto_dets F xs0 f0 hR
    have dep2 : LexPos3 (1 * ⟪x 2 - x 4, R⟫) (1 * ⟪x 2 - x 4, -(x 0 - x 1)⟫) (1 * ⟪x 2 - x 4, (0 : ℝ³)⟫) :=
      Or.inl (by rw [one_mul]; exact z2)
    have dep5 : LexPos3 (1 * ⟪x 5 - x 4, R⟫) (1 * ⟪x 5 - x 4, -(x 0 - x 1)⟫) (1 * ⟪x 5 - x 4, (0 : ℝ³)⟫) :=
      Or.inl (by rw [one_mul]; exact z5)
    have dep3 : LexPos3 (1 * ⟪x 3 - x 4, R⟫) (1 * ⟪x 3 - x 4, -(x 0 - x 1)⟫) (1 * ⟪x 3 - x 4, (0 : ℝ³)⟫) :=
      Or.inl (by rw [one_mul]; exact z3)
    have dep6 : LexPos3 (-1 * ⟪x 6 - x 4, R⟫) (-1 * ⟪x 6 - x 4, -(x 0 - x 1)⟫) (-1 * ⟪x 6 - x 4, (0 : ℝ³)⟫) :=
      Or.inl (by
        have : ⟪x 6 - x 4, R⟫ = -⟪x 4 - x 6, R⟫ := by rw [← inner_neg_left, neg_sub]
        rw [this]; linarith only [z6])
    have dep1 : LexPos3 (-1 * ⟪x 1 - x 4, R⟫) (-1 * ⟪x 1 - x 4, -(x 0 - x 1)⟫) (-1 * ⟪x 1 - x 4, (0 : ℝ³)⟫) :=
      Or.inl (by
        have : ⟪x 1 - x 4, R⟫ = -⟪x 4 - x 1, R⟫ := by rw [← inner_neg_left, neg_sub]
        rw [this]; linarith only [z1])
    have det25 : LexPos3 (dd * 1 * det3 (x 5 - x 2) (x 2 - x 1) R)
        (dd * 1 * det3 (x 5 - x 2) (x 2 - x 1) (-(x 0 - x 1))) (dd * 1 * det3 (x 5 - x 2) (x 2 - x 1) (0 : ℝ³)) :=
      Or.inl (by rw [mul_one]; exact d25)
    have det53 : LexPos3 (dd * 1 * det3 (x 3 - x 5) (x 2 - x 1) R)
        (dd * 1 * det3 (x 3 - x 5) (x 2 - x 1) (-(x 0 - x 1))) (dd * 1 * det3 (x 3 - x 5) (x 2 - x 1) (0 : ℝ³)) :=
      Or.inl (by rw [mul_one]; exact g53)
    have det46 : LexPos3 (dd * -1 * det3 (x 6 - x 4) (x 2 - x 1) R)
        (dd * -1 * det3 (x 6 - x 4) (x 2 - x 1) (-(x 0 - x 1))) (dd * -1 * det3 (x 6 - x 4) (x 2 - x 1) (0 : ℝ³)) :=
      Or.inl (by linarith only [g46])
    have det61 : LexPos3 (dd * -1 * det3 (x 1 - x 6) (x 2 - x 1) R)
        (dd * -1 * det3 (x 1 - x 6) (x 2 - x 1) (-(x 0 - x 1))) (dd * -1 * det3 (x 1 - x 6) (x 2 - x 1) (0 : ℝ³)) :=
      Or.inl d61
    have ha' : oblX0 x 4 - oblX0 x 3 = 0 := by rw [ha, hp, heq]; ring
    have hc' : oblX6 x 4 - oblX6 x 3 = 0 := by rw [heq]; ring
    have hpar : x 4 - x 3 = (oblX2 x 4 - oblX2 x 3) • (x 2 - x 1) := by
      rw [E34, ha', hc']
      module
    have hep : Gen.EdgePlaneAny x := by
      refine Minimality.Split.EV.epAny_of_lex3Ex F (Minimality.H24.SAT.inj_of_fac F) (by decide) (by norm_num)
        rim6 rim6_inj patU rim6_patU R (-(x 0 - x 1)) 0 hfac
        0 4 (by decide) (by decide) dd 3 (Or.inl (by decide)) (oblX2 x 4 - oblX2 x 3) hpar ?_
      intro i hi hii j hj hjc
      rcases rows6' i j hi hii hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Minimality.A50.row_mk3 _ _ _ _ dd 1 dep2 det25
      · exact Minimality.A50.row_mk3 _ _ _ _ dd 1 dep5 det25
      · exact Minimality.A50.row_mk3 _ _ _ _ dd 1 dep5 det53
      · exact Minimality.A50.row_mk3 _ _ _ _ dd 1 dep3 det53
      · exact Minimality.A50.row_mk3 _ _ _ _ dd (-1) dep6 det46
      · exact Minimality.A50.row_mk3 _ _ _ _ dd (-1) dep6 det61
      · exact Minimality.A50.row_mk3 _ _ _ _ dd (-1) dep1 det61
    exact hCR.2.2.2.1 (Gen.freeAny_of_edgePlaneAny hep)

end Minimality.LeafB
