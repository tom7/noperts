module

public import Minimality.A85
public import Minimality.A79

@[expose] public section

set_option autoImplicit false

namespace Minimality.A86

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72 Minimality.A80 Minimality.A81
open Minimality.A85

variable {x : Fin 7 → ℝ³}

/-- `J8 > 0` gives `K8 < 0` (strict form of `A61.k8_nonpos`). -/
theorem k8_neg (F : S0xFac 9 s0x_S24 x) (hJ : 0 < A59.J8 F) : A59.K8 x < 0 := by
  have hk : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  have hB : 0 < ⟪F.N 8, x 2 - x 1⟫ := by
    by_contra h; push Not at h
    have : A59.J8 F ≤ 0 := by
      unfold A59.J8; exact div_nonpos_of_nonpos_of_nonneg h hk.le
    linarith
  have h1 : 0 < -(oblX0 x 3 * (1 - oblX6 x 4) - oblX0 x 4 * (1 - oblX6 x 3)) * (-F.f 8 (x 1)) :=
    A585.nk_id F ▸ mul_pos (A585.aqbp_pos F) hB
  unfold A59.K8
  by_contra h; push Not at h; nlinarith [mul_nonneg h hk.le]

/-- `J8 > 0`, `a < p` give `h < z*` (Astra A83 (5)). -/
theorem zstar_gt_h (F : S0xFac 9 s0x_S24 x) (hJ : 0 < A59.J8 F) (hpa : oblX0 x 4 < oblX0 x 3) :
    (1 - oblX6 x 3) / oblX0 x 3 < A61.zstar x := by
  have hp : 0 < oblX0 x 3 := (T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hK := k8_neg F hJ
  unfold A59.K8 at hK
  unfold A61.zstar
  rw [div_lt_div_iff₀ hp (sub_pos.2 hpa)]
  nlinarith

set_option maxHeartbeats 800000 in
theorem recipSplitWJ (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hJ : 0 < A59.J8 F) (hP5 : Res236K.P5 x ≤ 0)
    (hs1 : s < 1) (hp1 : oblX0 x 3 < 1)
    (hW : 0 < (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4)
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
    have hK8' := A61.k8_nonpos F hJ.le
    unfold A59.K8 at hK8'
    have hdf := A601.df_ge_one hCR hq
    have hpr := (A11.pq_pr_gt hCR hq hr).2
    obtain ⟨y40, -, y42⟩ := TailK1aClose.yf_obl F 3
    have hdf' : 1 ≤ oblX0 x 5 + oblX6 x 5 := by
      obtain ⟨z0, -, z2⟩ := TailK1aClose.yf_obl F 5; rw [z0, z2] at hdf; exact hdf
    have hpr' : 1 < oblX0 x 3 + oblX6 x 3 := by rw [← y40, ← y42]; exact hpr
    exact (pureW hs ht hs1 hp hq3 p0 c0 f0 hdf' hpr' hr' hK8' hW hp1).2
  have hZ := A61.zstar_ge F hJ.le hpa
  have hcross := A61.zstar_cross (x := x) hpa
  have h0 : 0 ≤ (1 - oblX6 x 3) / oblX0 x 3 := div_nonneg (sub_nonneg.2 hr') p0.le
  -- K < 0 and z* > h
  have hzh : (1 - oblX6 x 3) / oblX0 x 3 < A61.zstar x := zstar_gt_h F hJ hpa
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
        by_contra h; push Not at h; exact absurd ((A59.j8_neg_iff F).2 h) (not_lt.2 hJ.le)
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


/-- The lex-view shifted-edge split on rim `1-2-5-3-6` (base `12`, corner `6`): view `(R, -A)`, where
`n2`, `n8`, and the `36` determinant may tie at level 1. -/
theorem shiftSplitLex12536 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {xs y f : ℝ}
    (hx : 0 < xs) (hy : 0 < y) (hf : 0 < f) {R : ℝ³}
    (hR : R = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1))
    (n2 : LexPos3 (-⟪F.N 2, R⟫) (-⟪F.N 2, -(x 0 - x 1)⟫) 0)
    (n3 : ⟪F.N 3, R⟫ < 0) (n4 : ⟪F.N 4, R⟫ < 0)
    (n6 : 0 < ⟪F.N 6, R⟫)
    (n8 : LexPos3 (-⟪F.N 8, R⟫) (-⟪F.N 8, -(x 0 - x 1)⟫) 0)
    (g53 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 2 - x 1) R)
    (g36 : LexPos3 (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) R)
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) (-(x 0 - x 1))) 0)
    (z2 : 0 < ⟪x 2 - x 6, R⟫) (z5 : 0 < ⟪x 5 - x 6, R⟫) (z3 : 0 < ⟪x 3 - x 6, R⟫)
    (z1 : 0 < ⟪x 6 - x 1, R⟫) : Gen.SplitAny F := by
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F hx hy hf (A581.n7_tilt F (B17Bridge.w_pos hCR)) hR
  obtain ⟨d25, d61⟩ := auto_dets F hx hf hR
  have hfac : ∀ t : Fin 9,
      LexPos3 (if A79.patA79 t then ⟪F.N t, R⟫ else -⟪F.N t, R⟫)
        (if A79.patA79 t then ⟪F.N t, -(x 0 - x 1)⟫ else -⟪F.N t, -(x 0 - x 1)⟫)
        (if A79.patA79 t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫) := by
    intro t
    fin_cases t
    · exact Or.inl (by simp [A79.patA79]; linarith)
    · exact Or.inl (by simp [A79.patA79]; linarith)
    · simpa [A79.patA79] using n2
    · exact Or.inl (by simp [A79.patA79]; linarith)
    · exact Or.inl (by simp [A79.patA79]; linarith)
    · exact Or.inl (by simp [A79.patA79]; linarith)
    · exact Or.inl (by simp [A79.patA79]; linarith)
    · exact Or.inl (by simp [A79.patA79]; linarith)
    · simpa [A79.patA79] using n8
  refine Gen.splitAny_of_lex3 F (by norm_num) A79.rimN12536 A79.rimN12536_inj A79.patA79
    (A79.rimN12536_ok _ (by decide) (by decide) (by decide) (by decide) (by decide)) R (-(x 0 - x 1)) 0 hfac
    0 4 (by decide) (by decide) (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) ?_
  intro i hi j hj hjc
  rcases A79.rows12536 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact ⟨1, Or.inl (by simp [A79.rimN12536, inner_sub_left] at z2 ⊢; linarith),
      Or.inl (by show 0 < _ * 1 * det3 (x 5 - x 2) (x 2 - x 1) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [A79.rimN12536, inner_sub_left] at z5 ⊢; linarith),
      Or.inl (by show 0 < _ * 1 * det3 (x 5 - x 2) (x 2 - x 1) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [A79.rimN12536, inner_sub_left] at z5 ⊢; linarith),
      Or.inl (by show 0 < _ * 1 * det3 (x 3 - x 5) (x 2 - x 1) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [A79.rimN12536, inner_sub_left] at z3 ⊢; linarith),
      Or.inl (by show 0 < _ * 1 * det3 (x 3 - x 5) (x 2 - x 1) R; linarith)⟩
  · refine ⟨1, Or.inl (by simp [A79.rimN12536, inner_sub_left] at z3 ⊢; linarith), ?_⟩
    show LexPos3 (_ * 1 * det3 (x 6 - x 3) (x 2 - x 1) R)
      (_ * 1 * det3 (x 6 - x 3) (x 2 - x 1) (-(x 0 - x 1))) (_ * 1 * det3 (x 6 - x 3) (x 2 - x 1) 0)
    exact lex_cong g36 (by ring) (by ring) (by simp [det3_z])
  · exact ⟨-1, Or.inl (by simp [A79.rimN12536, inner_sub_left] at z1 ⊢; linarith),
      Or.inl (by show 0 < _ * -1 * det3 (x 1 - x 6) (x 2 - x 1) R; linarith)⟩


set_option maxHeartbeats 800000 in
/-- The `J8 = 0` boundary (Astra A83 1d): `z* = h`, view `(R*, -A)`, rim `1-2-5-3-6`. -/
theorem recipSplitJ0 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hrlt : oblX6 x 3 < 1) (hJ : A59.J8 F = 0)
    (hP5 : Res236K.P5 x ≤ 0)
    (hs1 : s < 1) (hp1 : oblX0 x 3 < 1)
    (hW : 0 < (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4)
    (z5 : 0 < ⟪x 5 - x 4, Rst x⟫) (z1 : 0 < ⟪x 4 - x 1, Rst x⟫) (z6 : 0 < ⟪x 4 - x 6, Rst x⟫)
    (zc : 0 < ⟪x 6 - x 1, Rst x⟫) :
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
    have hK8' := A61.k8_nonpos F hJ.ge
    unfold A59.K8 at hK8'
    have hdf := A601.df_ge_one hCR hq
    have hpr := (A11.pq_pr_gt hCR hq hr).2
    obtain ⟨y40, -, y42⟩ := TailK1aClose.yf_obl F 3
    have hdf' : 1 ≤ oblX0 x 5 + oblX6 x 5 := by
      obtain ⟨z0, -, z2⟩ := TailK1aClose.yf_obl F 5; rw [z0, z2] at hdf; exact hdf
    have hpr' : 1 < oblX0 x 3 + oblX6 x 3 := by rw [← y40, ← y42]; exact hpr
    exact (pureW hs ht hs1 hp hq3 p0 c0 f0 hdf' hpr' hr' hK8' hW hp1).2
  have hZ := A61.zstar_ge F hJ.ge hpa
  have hcross := A61.zstar_cross (x := x) hpa
  have h0 : 0 ≤ (1 - oblX6 x 3) / oblX0 x 3 := div_nonneg (sub_nonneg.2 hr') p0.le
  -- K < 0 and z* > h
  have hκ : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  have hB8z : F.f 8 (x 2) - F.f 8 (x 1) = 0 := by
    rw [← F.inner_sub]
    unfold A59.J8 at hJ
    rcases div_eq_zero_iff.1 hJ with h | h
    · exact h
    · exact absurd h hκ.ne'
  have hK0 : oblX0 x 3 * (1 - oblX6 x 4) - oblX0 x 4 * (1 - oblX6 x 3) = 0 := by
    have h := A585.nk_id F
    rw [F.inner_sub, hB8z, mul_zero] at h
    have h2 : -(oblX0 x 3 * (1 - oblX6 x 4) - oblX0 x 4 * (1 - oblX6 x 3)) = 0 := by
      rcases mul_eq_zero.1 h.symm with h | h
      · exact h
      · exact absurd h hκ.ne'
    linarith
  have hzp : oblX0 x 3 * A61.zstar x = 1 - oblX6 x 3 := by
    apply mul_left_cancel₀ (sub_pos.2 hpa).ne'
    linear_combination oblX0 x 3 * hcross - hK0
  have zs0 : 0 < A61.zstar x := by
    by_contra h; push Not at h
    linarith only [hzp, hrlt, mul_nonneg p0.le (neg_nonneg.2 h)]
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
  have hy : 0 < oblX2 x 5 + etaS x := by linarith
  have hR := Rst_coord F
  -- the K8 sign (strict)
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
  have n2 : LexPos3 (-⟪F.N 2, Rst x⟫) (-⟪F.N 2, -(x 0 - x 1)⟫) 0 := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [inner_Rst, F.zero 2 5 (by decide), F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
    · rw [inner_neg_right, F.inner_sub, F.zero 2 0 (by decide)]
      linarith only [F.neg 2 1 (by decide)]
  have n8 : LexPos3 (-⟪F.N 8, Rst x⟫) (-⟪F.N 8, -(x 0 - x 1)⟫) 0 := by
    have c3 := congrArg (fun v => ⟪F.N 8, v⟫) (coord_eq F 3)
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at c3
    rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide), hB8z] at c3
    have A8eq : oblX0 x 3 * (F.f 8 (x 0) - F.f 8 (x 1)) = -F.f 8 (x 1) * (1 - oblX6 x 3) := by
      linarith
    have S36' : (1 - oblX6 x 3) * xs = oblX0 x 3 * oblX6 x 5 := by
      linear_combination xs * (-hzp) + oblX0 x 3 * hxz
    have xsA : xs * (F.f 8 (x 0) - F.f 8 (x 1)) = -F.f 8 (x 1) * oblX6 x 5 := by
      apply mul_left_cancel₀ p0.ne'
      linear_combination xs * A8eq + (-F.f 8 (x 1)) * S36'
    have A8pos : 0 < F.f 8 (x 0) - F.f 8 (x 1) := by
      by_contra h; push Not at h
      linarith only [A8eq, mul_nonneg p0.le (neg_nonneg.2 h), mul_pos hκ (sub_pos.2 hrlt)]
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [hR]
      simp only [inner_add_right, real_inner_smul_right, F.inner_sub]
      rw [F.zero 8 6 (by decide), hB8z]
      linarith
    · rw [inner_neg_right, F.inner_sub]; linarith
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
  have ee : ∀ X : ℝ, dd * (X * dd) = X * (dd * dd) := fun X => by ring
  have g53 : 0 < dd * det3 (x 3 - x 5) (x 2 - x 1) (Rst x) := by
    rw [det3_cc E53 hB hRc, ee]
    exact mul_pos (by linarith only [S53]) hdd2
  have E36 : x 6 - x 3 = (-oblX0 x 3) • (x 0 - x 1) + (-oblX2 x 3) • (x 2 - x 1) +
      (1 - oblX6 x 3) • (x 6 - x 1) := by
    rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, coord_eq F 3]; module
  have g36 : LexPos3 (dd * det3 (x 6 - x 3) (x 2 - x 1) (Rst x))
      (dd * det3 (x 6 - x 3) (x 2 - x 1) (-(x 0 - x 1))) 0 := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [det3_cc E36 hB hRc, ee]
      have h0' : ∀ X : ℝ, X = 0 → X * (dd * dd) = 0 := fun X h => by rw [h, zero_mul]
      exact h0' _ (by linear_combination oblX0 x 3 * hxz - xs * hzp)
    · rw [det3_cc E36 hB hnA, ee]
      exact mul_pos (by linarith) hdd2
  -- depth rows
  have h0 := z0_neg F hCR xs0 hy.le f0.le hR
  have z3 := z3_gt_z4 F hCR (Rst x) h0 z1 z5
  have z32 := z32_lt F hCR hq hr hP5 hη
  have z2 : 0 < ⟪x 2 - x 4, Rst x⟫ := by
    have : x 2 - x 4 = -(x 3 - x 2) + (x 3 - x 4) := by abel
    rw [this, inner_add_left, inner_neg_left]; linarith
  have z2' : 0 < ⟪x 2 - x 6, Rst x⟫ := by simp only [inner_sub_left] at z2 z6 ⊢; linarith
  have z5' : 0 < ⟪x 5 - x 6, Rst x⟫ := by simp only [inner_sub_left] at z5 z6 ⊢; linarith
  have z3' : 0 < ⟪x 3 - x 6, Rst x⟫ := by simp only [inner_sub_left] at z3 z6 ⊢; linarith
  exact shiftSplitLex12536 F hCR xs0 hy f0 hR n2 n3 n4 n6 n8 g53 g36 z2' z5' z3' zc

end Minimality.A86
