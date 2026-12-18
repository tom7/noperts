module

public import Minimality.LeafB
public import Minimality.A86
public import Minimality.A48b
public import Minimality.LeafBP0

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafBP6

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72 Minimality.A80 Minimality.A81
open Minimality.A85 Minimality.A86

variable {x : Fin 7 → ℝ³}

set_option maxHeartbeats 800000 in
/-- `A86.recipSplitJ0` with the `z4` rows replaced by the `z6`-rows `z6 < z5`, `z6 < z3` (A127 (15)-(16), A128 3c). -/
theorem recipSplitJ0z6 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hrlt : oblX6 x 3 < 1) (hJ : A59.J8 F = 0)
    (hP5 : Res236K.P5 x ≤ 0)
    (hs1 : s < 1) (hp1 : oblX0 x 3 < 1)
    (hW : 0 < (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4)
    (z5' : 0 < ⟪x 5 - x 6, Rst x⟫) (z3' : 0 < ⟪x 3 - x 6, Rst x⟫)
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
    nlinarith [mul_nonneg p0.le (neg_nonneg.2 h)]
  have cr : 0 < oblX6 x 4 - oblX6 x 3 := by rw [← hcross]; exact mul_pos (sub_pos.2 hpa) zs0
  set xs := oblX6 x 5 / A61.zstar x with hxs
  have xs0 : 0 < xs := div_pos f0 zs0
  have hxc : xs * (oblX6 x 4 - oblX6 x 3) = oblX6 x 5 * (oblX0 x 3 - oblX0 x 4) := by
    rw [← hcross, hxs]; field_simp
  have hηe := pure_eta (t := t) hp hq3.symm.symm rfl hxc
  have hη : 0 < etaS x := by
    have : (etaS x) * (oblX6 x 4 - oblX6 x 3) = (1 - s) * ((1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4) := hηe
    by_contra hle; push Not at hle
    nlinarith [mul_nonneg (neg_nonneg.2 hle) cr.le, mul_pos (sub_pos.2 hs1) hW]
  have hy : 0 < oblX2 x 5 + etaS x := by linarith
  have hR := Rst_coord F
  -- the K8 sign (strict)
  have n3 : ⟪F.N 3, Rst x⟫ < 0 := by
    rw [inner_Rst, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]
    linarith [mul_pos hη (neg_pos.2 (F.neg 3 2 (by decide)))]
  have n4 : ⟪F.N 4, Rst x⟫ < 0 := by
    rw [inner_Rst, F.zero 4 0 (by decide)]
    linarith [mul_pos hη (neg_pos.2 (F.neg 4 2 (by decide))), F.neg 4 5 (by decide)]
  have n6 : 0 < ⟪F.N 6, Rst x⟫ := by
    rw [inner_Rst, F.zero 6 5 (by decide), F.zero 6 2 (by decide)]
    linarith [F.neg 6 0 (by decide), mul_pos hη (neg_pos.2 (F.neg 6 0 (by decide)))]
  have hxz : xs * A61.zstar x = oblX6 x 5 := by rw [hxs]; field_simp
  have n2 : LexPos3 (-⟪F.N 2, Rst x⟫) (-⟪F.N 2, -(x 0 - x 1)⟫) 0 := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [inner_Rst, F.zero 2 5 (by decide), F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
    · rw [inner_neg_right, F.inner_sub, F.zero 2 0 (by decide)]
      linarith [F.neg 2 1 (by decide)]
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
      nlinarith [mul_nonneg p0.le (neg_nonneg.2 h), mul_pos hκ (sub_pos.2 hrlt)]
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
    nlinarith [mul_nonneg (neg_nonneg.2 hle) cr.le, mul_pos f0 (mul_pos (sub_pos.2 hst) hW)]
  have ee : ∀ X : ℝ, dd * (X * dd) = X * (dd * dd) := fun X => by ring
  have g53 : 0 < dd * det3 (x 3 - x 5) (x 2 - x 1) (Rst x) := by
    rw [det3_cc E53 hB hRc, ee]
    exact mul_pos (by linarith [S53]) hdd2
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
  have z32 := z32_lt F hCR hq hr hP5 hη
  have z2' : 0 < ⟪x 2 - x 6, Rst x⟫ := by
    have : x 2 - x 6 = (x 2 - x 3) + (x 3 - x 6) := by abel
    rw [this, inner_add_left]; simp only [inner_sub_left] at z32 z3' ⊢; linarith
  exact shiftSplitLex12536 F hCR xs0 hy f0 hR n2 n3 n4 n6 n8 g53 g36 z2' z5' z3' zc

/-- The `z6 > 0` core of Part 6: at `R`, `z6 < z5` and `z6 < z3`. -/
def Z6Cmp : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), LeafB.PW x F s t → LeafB.EndRows x →
    A59.J8 F = 0 → Gm x 1 2 ≤ Gm x 0 2 → 0 < LeafB.zR x 6 →
      0 < ⟪x 5 - x 6, Rst x⟫ ∧ 0 < ⟪x 3 - x 6, Rst x⟫

theorem part6_of_cmp (hC : Z6Cmp) : LeafB.Part6_J8Zero := by
  intro x F s t h hE hJ hjk hz
  have hr1 : oblX6 x 3 < 1 := LeafB.r_lt_one_PW h
  obtain ⟨z5, z3⟩ := hC x F s t h hE hJ hjk hz
  have hzc : 0 < ⟪x 6 - x 1, Rst x⟫ := hz
  exact A48b.noSplit_of_dom F h.cr
    (recipSplitJ0z6 F h.cr h.q1 h.r1 hr1 hJ h.p5 h.s1 h.p1 h.W z5 z3 hzc)

end Minimality.LeafBP6
