module

public import Minimality.A81

@[expose] public section

set_option autoImplicit false

namespace Minimality.A85

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72 Minimality.A80 Minimality.A81

variable {x : Fin 7 → ℝ³}

/-- W > 0 forces `a < 1` and `a < p` (Astra A81 sec. 1b), given `p < 1`, `K8 <= 0`, `d + f >= 1`, `p + r > 1`. -/
theorem pureW {s t a d c f p r : ℝ} (hs : 0 < s) (ht : 0 < t) (hs1 : s < 1)
    (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hr : r = s * c + t * f)
    (p0 : 0 < p) (c0 : 0 < c) (f0 : 0 < f) (hdf : 1 ≤ d + f) (hpr : 1 < p + r) (hr1 : r ≤ 1)
    (hK : p * (1 - c) - a * (1 - r) ≤ 0) (hW : 0 < (1 - a) * f - (1 - d) * c) (hp1 : p < 1) :
    a < 1 ∧ a < p := by
  have hα : a < 1 := by
    by_contra h; push Not at h
    have hβ : 1 - d < 0 := by nlinarith [mul_nonneg (sub_nonneg.2 h) f0.le, mul_pos c0 c0]
    nlinarith [mul_nonneg (sub_nonneg.2 h) hs.le, mul_pos ht (neg_pos.2 hβ)]
  refine ⟨hα, ?_⟩
  have hq : f * (p - a) - (1 - d) * (c - r) = (1 - s) * ((1 - a) * f - (1 - d) * c) := by
    subst hp hr; ring
  have hpa : p - a = (1 - a) * (1 - s) - t * (1 - d) := by subst hp; ring
  by_contra hle; push Not at hle
  rcases le_or_gt (1 - d) 0 with hb | hb
  · nlinarith [mul_pos (sub_pos.2 hα) (sub_pos.2 hs1), mul_nonneg ht.le (neg_nonneg.2 hb)]
  · have h5 : (p - a) * (1 - r) ≤ p * (c - r) := by nlinarith
    have h1 := mul_pos p0 (mul_pos (sub_pos.2 hs1) hW)
    have h2 : 0 ≤ (a - p) * (p * f - (1 - d) * (1 - r)) := by
      apply mul_nonneg (by linarith)
      nlinarith [mul_pos hb (show 0 < p + r - 1 by linarith), mul_nonneg hb.le (show 0 ≤ f - (1 - d) by linarith),
        mul_nonneg p0.le (show 0 ≤ f - (1 - d) by linarith)]
    nlinarith [mul_nonneg hb.le (sub_nonneg.2 h5)]

set_option maxHeartbeats 800000 in
theorem recipSplitW (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hJ : 0 ≤ A59.J8 F) (hP5 : Res236K.P5 x ≤ 0)
    (hs1 : s < 1) (hp1 : oblX0 x 3 < 1)
    (hW : 0 < (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4)
    (hLu : 0 < ⟪x 3 - x 0, x 3 - x 6⟫) (hD13 : ¬ A61.Depth13 x)
    -- rows (8) at `R*`
    (z5 : 0 < ⟪x 5 - x 4, Rst x⟫) (z1 : 0 < ⟪x 4 - x 1, Rst x⟫) (z6 : 0 < ⟪x 4 - x 6, Rst x⟫) :
    Gen.SplitAny F := by
  have Tt := M4.type24OfFac F
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  have hst := TailHinge.s_add_t_gt_one F hx3
  obtain ⟨hq1, hq2, hq3⟩ := A61.quad_obl F hs ht hx3
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have p0 : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have a0 : 0 < oblX0 x 4 := Tt.X0_pos (v := 4) (by decide)
  have c0 : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have e0 : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have f0 : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hp : oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by linarith
  have hpa' := pure_pa hp
  have hpa : oblX0 x 4 < oblX0 x 3 := by
    have hK8' := A61.k8_nonpos F hJ
    unfold A59.K8 at hK8'
    have hdf := A601.df_ge_one hCR hq
    have hpr := (A11.pq_pr_gt hCR hq hr).2
    obtain ⟨y40, -, y42⟩ := TailK1aClose.yf_obl F 3
    have hdf' : 1 ≤ oblX0 x 5 + oblX6 x 5 := by
      obtain ⟨z0, -, z2⟩ := TailK1aClose.yf_obl F 5; rw [z0, z2] at hdf; exact hdf
    have hpr' : 1 < oblX0 x 3 + oblX6 x 3 := by rw [← y40, ← y42]; exact hpr
    exact (pureW hs ht hs1 hp hq3 p0 c0 f0 hdf' hpr' hr' hK8' hW hp1).2
  have hZ := A61.zstar_ge F hJ hpa
  have hcross := A61.zstar_cross (x := x) hpa
  have h0 : 0 ≤ (1 - oblX6 x 3) / oblX0 x 3 := div_nonneg (sub_nonneg.2 hr') p0.le
  -- K < 0 and z* > h
  have hzh : (1 - oblX6 x 3) / oblX0 x 3 < A61.zstar x := by
    have h := hD13; unfold A61.Depth13 at h
    rw [A61.inner_TZ, not_lt] at h
    by_contra hle; push Not at hle
    have e : A61.zstar x - (1 - oblX6 x 3) / oblX0 x 3 = 0 := le_antisymm (by linarith) (by linarith)
    rw [e, zero_mul, add_zero] at h
    linarith only [h, mul_pos (one_div_pos.2 p0) hLu]
  have zs0 : 0 < A61.zstar x := lt_of_le_of_lt h0 hzh
  have cr : 0 < oblX6 x 4 - oblX6 x 3 := by rw [← hcross]; exact mul_pos (sub_pos.2 hpa) zs0
  set xs := oblX6 x 5 / A61.zstar x with hxs
  have xs0 : 0 < xs := div_pos f0 zs0
  have hxc : xs * (oblX6 x 4 - oblX6 x 3) = oblX6 x 5 * (oblX0 x 3 - oblX0 x 4) := by
    rw [← hcross, hxs]; field_simp
  have hηe := pure_eta (t := t) hp hq3.symm.symm rfl hxc
  have hη : 0 < etaS x := by
    have : (etaS x) * (oblX6 x 4 - oblX6 x 3) = (1 - s) * ((1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4) := hηe
    by_contra hle; push Not at hle
    linarith only [this, mul_nonneg (neg_nonneg.2 hle) cr.le, mul_pos (sub_pos.2 hs1) hW]
  have hy := add_pos e0 hη
  have hR := Rst_coord F
  -- the K8 sign (strict)
  have hK8 : oblX0 x 3 * (1 - oblX6 x 4) - oblX0 x 4 * (1 - oblX6 x 3) < 0 := by
    have h1 : 1 - oblX6 x 3 < oblX0 x 3 * A61.zstar x := by
      rwa [div_lt_iff₀ p0, mul_comm] at hzh
    have h2 := mul_lt_mul_of_pos_left h1 (sub_pos.2 hpa)
    have e2 : (oblX0 x 3 - oblX0 x 4) * (oblX0 x 3 * A61.zstar x) = oblX0 x 3 * (oblX6 x 4 - oblX6 x 3) := by
      rw [← hcross]; ring
    linarith only [h2, e2]
  -- facets
  have n3 : ⟪F.N 3, Rst x⟫ < 0 := by
    rw [inner_Rst, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]
    linarith only [mul_pos hη (neg_pos.2 (F.neg 3 2 (by decide)))]
  have n4 : ⟪F.N 4, Rst x⟫ < 0 := by
    rw [inner_Rst, F.zero 4 0 (by decide)]
    linarith only [mul_pos hη (neg_pos.2 (F.neg 4 2 (by decide))), F.neg 4 5 (by decide)]
  have n6 : 0 < ⟪F.N 6, Rst x⟫ := by
    rw [inner_Rst, F.zero 6 5 (by decide), F.zero 6 2 (by decide)]
    linarith only [F.neg 6 0 (by decide), mul_pos hη (neg_pos.2 (F.neg 6 0 (by decide)))]
  have hxz : xs * A61.zstar x = oblX6 x 5 := by rw [hxs]; field_simp
  have n8 : 0 < ⟪F.N 8, Rst x⟫ := by
    have hκ : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
    have hB8 : 0 ≤ F.f 8 (x 2) - F.f 8 (x 1) := by
      have : 0 ≤ ⟪F.N 8, x 2 - x 1⟫ := by
        by_contra h; push Not at h; exact absurd ((A59.j8_neg_iff F).2 h) (not_lt.2 hJ)
      rwa [F.inner_sub] at this
    have c3 := congrArg (fun v => ⟪F.N 8, v⟫) (coord_eq F 3)
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at c3
    rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at c3
    have hrr := hr'
    rw [hR]
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub]
    rw [F.zero 8 6 (by decide)]
    have h1 : 1 - oblX6 x 3 < oblX0 x 3 * A61.zstar x := by
      rwa [div_lt_iff₀ p0, mul_comm] at hzh
    have hα : F.f 8 (x 0) - F.f 8 (x 1) < -F.f 8 (x 1) * A61.zstar x := by
      by_contra hge; push Not at hge
      have q0 : 0 < oblX2 x 3 := by
        have := Tt.X2_pos (v := 3) (by decide); exact this
      linarith only [c3, mul_nonneg q0.le hB8, mul_pos hκ (sub_pos.2 h1), mul_nonneg p0.le (sub_nonneg.2 hge)]
    linarith only [congrArg ((-F.f 8 (x 1)) * ·) hxz, mul_lt_mul_of_pos_left hα xs0, mul_nonneg hy.le hB8]
  have n2 : LexPos3 (-⟪F.N 2, Rst x⟫) (-⟪F.N 2, -(x 0 - x 1)⟫) 0 := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [inner_Rst, F.zero 2 5 (by decide), F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
    · rw [inner_neg_right, F.inner_sub, F.zero 2 0 (by decide)]
      linarith only [F.neg 2 1 (by decide)]
  -- determinant rises
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have hdd := det3_e026_ne F
  have hdd2 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 hdd
  have hRc : Rst x = (-xs) • (x 0 - x 1) + (oblX2 x 5 + etaS x) • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := hR
  have hnA : -(x 0 - x 1) = (-1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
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
  have S53 : 0 < (oblX0 x 3 - oblX0 x 5) * oblX6 x 5 + (oblX6 x 3 - oblX6 x 5) * xs := by
    have p53 := pure_53 (s := s) (t := t) (a := oblX0 x 4) (d := oblX0 x 5) (c := oblX6 x 4)
      (f := oblX6 x 5) hp hq3 rfl
    have : ((oblX0 x 3 - oblX0 x 5) * oblX6 x 5 + (oblX6 x 3 - oblX6 x 5) * xs) * (oblX6 x 4 - oblX6 x 3) =
        oblX6 x 5 * ((s + t - 1) * ((1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4)) := by
      linear_combination (oblX6 x 3 - oblX6 x 5) * hxc + oblX6 x 5 * p53
    by_contra hle; push Not at hle
    linarith only [this, mul_nonneg (neg_nonneg.2 hle) cr.le, mul_pos f0 (mul_pos (sub_pos.2 hst) hW)]
  have S34 : (oblX0 x 4 - oblX0 x 3) * oblX6 x 5 + (oblX6 x 4 - oblX6 x 3) * xs = 0 := by
    linear_combination hxc
  have S46 : -oblX0 x 4 * oblX6 x 5 + (1 - oblX6 x 4) * xs < 0 := by
    have : (-oblX0 x 4 * oblX6 x 5 + (1 - oblX6 x 4) * xs) * (oblX6 x 4 - oblX6 x 3) =
        oblX6 x 5 * (oblX0 x 3 * (1 - oblX6 x 4) - oblX0 x 4 * (1 - oblX6 x 3)) := by
      linear_combination (1 - oblX6 x 4) * hxc
    by_contra hle; push Not at hle
    have h1 := mul_nonneg hle cr.le
    rw [this] at h1
    linarith only [h1, mul_pos f0 (neg_pos.2 hK8)]
  have ee : ∀ X : ℝ, dd * (X * dd) = X * (dd * dd) := fun X => by ring
  have g53 : 0 < dd * det3 (x 3 - x 5) (x 2 - x 1) (Rst x) := by
    rw [det3_cc E53 hB hRc, ee]
    exact mul_pos (by linarith only [S53]) hdd2
  have g46 : dd * det3 (x 6 - x 4) (x 2 - x 1) (Rst x) < 0 := by
    rw [det3_cc E46 hB hRc, ee]
    exact mul_neg_of_neg_of_pos (by linarith only [S46]) hdd2
  have g34 : LexPos3 (dd * det3 (x 4 - x 3) (x 2 - x 1) (Rst x))
      (dd * det3 (x 4 - x 3) (x 2 - x 1) (-(x 0 - x 1))) 0 := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [det3_cc E34 hB hRc, ee]
      have h0' : ∀ X : ℝ, X = 0 → X * (dd * dd) = 0 := fun X h => by rw [h, zero_mul]
      exact h0' _ (by linarith [S34])
    · rw [det3_cc E34 hB hnA, ee]
      exact mul_pos (by linarith [cr]) hdd2
  -- depth rows
  have h0 := z0_neg F hCR xs0 hy.le f0.le hR
  have z3 := z3_gt_z4 F hCR (Rst x) h0 z1 z5
  have z32 := z32_lt F hCR hq hr hP5 hη
  have z2 : 0 < ⟪x 2 - x 4, Rst x⟫ := by
    have : x 2 - x 4 = -(x 3 - x 2) + (x 3 - x 4) := by abel
    rw [this, inner_add_left, inner_neg_left]; linarith
  exact shiftSplitLex F hCR xs0 hy f0 hR n2 n3 n4 n6 n8 g53 g34 g46 z6 z1 z2 z5

end Minimality.A85
