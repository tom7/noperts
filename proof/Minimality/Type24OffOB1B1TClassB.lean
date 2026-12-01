module

public import Minimality.Type24OffOB1B1TX2d
public import Minimality.Type24OffOB1B1TClassA
public import Minimality.Type24OffOB1GLc
public import Minimality.Type24OffOB1Spine4

/-!
# Type 24 off-`OB1`: B1T `S3` class B, the derived letters (job B1T-CLASSB-LEAN)

nopert229 notes/B1TX2-SPEC.md section 15.  On the `S3` corner (`f3 x2 = f3 x6`) with the `e5`-tie and
`f3 x6 < f3 x1` (class B), with the open-region premises `f5 x4 <= f5 x0` and `f5 x5 <= f5 x0`
(`1 <= oblX0 x 4`, `1 <= oblX0 x 5`):

* `b1tx2cb_kappa`: `x6 - x2 = kappa * w`, `kappa > 0`, `w = |e5|^2 e4 - <e4,e5> e5`, `e4 = x4 - x0`, `e5 = x5 - x0`;
* corollaries `b1tx2cb_lx2`, `b1tx2cb_z60`, `b1tx2cb_z63`; `b1tx2cb_z16` (`z1 < z6`), `b1tx2cb_f5` (the argmin of
  `f5` on `{0, 3, 5}` is `3`), `b1tx2cb_sep` (`B1TX2CSep` is a theorem here), `b1tx2cb_far`;
* `B1TX2CLet'`: the three letters of `B1TX2CLet` that are not derivable (`t10`, `t13`, foot of `3`);
* `b1tx2cb_viewC`: view C (`FaceChordView F 5`) under `B1TX2CLet'` alone.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT
  Minimality.T24.Q45 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- `w = |e5|^2 e4 - <e4,e5> e5` (`e4 = x4 - x0`, `e5 = x5 - x0`). -/
noncomputable def cbW (x : Fin 7 → ℝ³) : ℝ³ :=
  ⟪x 5 - x 0, x 5 - x 0⟫ • (x 4 - x 0) - ⟪x 4 - x 0, x 5 - x 0⟫ • (x 5 - x 0)

theorem cb_ww_gen (e4 e5 : ℝ³) :
    ⟪⟪e5, e5⟫ • e4 - ⟪e4, e5⟫ • e5, ⟪e5, e5⟫ • e4 - ⟪e4, e5⟫ • e5⟫ =
      ⟪e5, e5⟫ * (⟪e4, e4⟫ * ⟪e5, e5⟫ - ⟪e4, e5⟫ ^ 2) := by
  have c' : ⟪e5, e4⟫ = ⟪e4, e5⟫ := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, c']
  ring

theorem cb_we4_gen (e4 e5 : ℝ³) :
    ⟪⟪e5, e5⟫ • e4 - ⟪e4, e5⟫ • e5, e4⟫ = ⟪e4, e4⟫ * ⟪e5, e5⟫ - ⟪e4, e5⟫ ^ 2 := by
  have c' : ⟪e5, e4⟫ = ⟪e4, e5⟫ := real_inner_comm _ _
  simp only [inner_sub_left, real_inner_smul_left, c']
  ring

theorem cb_we5_gen (e4 e5 : ℝ³) :
    ⟪⟪e5, e5⟫ • e4 - ⟪e4, e5⟫ • e5, e5⟫ = 0 := by
  simp only [inner_sub_left, real_inner_smul_left]
  ring

theorem cb_g5_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ :=
  real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))

theorem cb_w_N2 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, cbW x⟫ < 0 := by
  have i4 : ⟪F.N 2, x 4 - x 0⟫ = F.f 2 (x 4) - F.f 2 (x 0) := F.inner_sub 2 4 0
  have i5 : ⟪F.N 2, x 5 - x 0⟫ = F.f 2 (x 5) - F.f 2 (x 0) := F.inner_sub 2 5 0
  have hn5 := cb_g5_pos F
  have f4 := F.neg 2 4 (by decide)
  unfold cbW
  rw [inner_sub_right, inner_smul_right, inner_smul_right, i4, i5, F.zero 2 0 (by decide),
    F.zero 2 5 (by decide)]
  nlinarith [mul_pos hn5 (neg_pos.mpr f4)]

theorem cb_w_ne (F : S0xFac 9 s0x_S24 x) : cbW x ≠ 0 := fun h => by
  have := cb_w_N2 F
  rw [h, inner_zero_right] at this
  exact lt_irrefl _ this

/-- `G = |e4|^2 |e5|^2 - <e4,e5>^2 > 0`. -/
theorem cb_G (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2 := by
  have hw := real_inner_self_pos.mpr (cb_w_ne F)
  have hn5 := cb_g5_pos F
  unfold cbW at hw
  rw [cb_ww_gen] at hw
  by_contra h
  push Not at h
  nlinarith [mul_nonneg hn5.le (neg_nonneg.mpr h)]

theorem cb_N3_ne (F : S0xFac 9 s0x_S24 x) : F.N 3 ≠ 0 := by
  intro h
  have h1 := F.neg 3 2 (by decide)
  have h2 := F.inner_sub 3 2 0
  rw [h, inner_zero_left, F.zero 3 0 (by decide)] at h2
  linarith

theorem cb_N3e4 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
  rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring

theorem cb_N3e5 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
  rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring

theorem cb_N3w (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, cbW x⟫ = 0 := by
  unfold cbW
  rw [inner_sub_right, inner_smul_right, inner_smul_right, cb_N3e4, cb_N3e5]; ring

theorem cb_e5w (x : Fin 7 → ℝ³) : ⟪x 5 - x 0, cbW x⟫ = 0 := by
  rw [real_inner_comm]; unfold cbW; exact cb_we5_gen _ _

/-- Every vector is `p N3 + q e5 + r w`. -/
theorem cb_orth (F : S0xFac 9 s0x_S24 x) (y : ℝ³) :
    ∃ p q r : ℝ, y = p • F.N 3 + q • (x 5 - x 0) + r • cbW x :=
  glc_orth3 (F.N 3) (x 5 - x 0) (cbW x) y (cb_N3_ne F) (ViewGen.sub_ne_zero_of_ne F (by decide))
    (cb_w_ne F) (cb_N3e5 F) (cb_N3w F) (cb_e5w x)

theorem cb_dvI {k : ℝ} (hk : x 6 - x 2 = k • cbW x) (v : ℝ³) :
    ⟪v, x 6 - x 2⟫ = k * (⟪x 5 - x 0, x 5 - x 0⟫ * ⟪v, x 4 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ * ⟪v, x 5 - x 0⟫) := by
  rw [hk, real_inner_smul_right]; unfold cbW
  rw [inner_sub_right, inner_smul_right, inner_smul_right]

theorem cb_tie (hT : Q45TieLocusB1 x) (a b : Fin 7) (ha : a = 2 ∨ a = 4 ∨ a = 6) (hb : b = 2 ∨ b = 4 ∨ b = 6) :
    ⟪x a - x b, x 5 - x 0⟫ = 0 := by
  rw [inner_sub_left]
  have := hT.1; have := hT.2
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> linarith

/-- `pi = <x6 - x4, e4> >= 0` (`not HlexB1`). -/
theorem cb_pi (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x) : 0 ≤ ⟪x 6 - x 4, x 4 - x 0⟫ := by
  by_contra hc
  push Not at hc
  apply hnH
  refine ⟨4, by simp, 6, by simp, Or.inr ⟨cb_tie hT 4 6 (by simp) (by simp), ?_⟩⟩
  have : x 4 - x 6 = -(x 6 - x 4) := by abel
  rw [this, inner_neg_left]; linarith

theorem cb_x62e4 {k : ℝ} (hk : x 6 - x 2 = k • cbW x) :
    ⟪x 6 - x 2, x 4 - x 0⟫ = k * (⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2) := by
  rw [hk, real_inner_smul_left]; unfold cbW; rw [cb_we4_gen]

/-- **kappa**: on `S3` with the tie, `x6 - x2 = kappa w`, `kappa > 0`. -/
theorem b1tx2cb_kappa (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) : ∃ k : ℝ, 0 < k ∧ x 6 - x 2 = k • cbW x := by
  obtain ⟨p, q, r, hy⟩ := cb_orth F (x 6 - x 2)
  have hN3dv : ⟪F.N 3, x 6 - x 2⟫ = 0 := by rw [F.inner_sub]; linarith
  have he5dv : ⟪x 5 - x 0, x 6 - x 2⟫ = 0 := b1tx2_e5 hT
  have n3n3 : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.mpr (cb_N3_ne F)
  have hn5 := cb_g5_pos F
  have heu' : ⟪x 5 - x 0, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact cb_N3e5 F
  have hp : p = 0 := by
    have h := hN3dv
    rw [hy] at h
    simp only [inner_add_right, real_inner_smul_right, cb_N3e5 F, cb_N3w F, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right n3n3.ne'
  have hq : q = 0 := by
    have h := he5dv
    rw [hy] at h
    simp only [inner_add_right, real_inner_smul_right, heu', cb_e5w x, mul_zero, add_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hn5.ne'
  have hdv : x 6 - x 2 = r • cbW x := by rw [hy, hp, hq]; simp
  have hG := cb_G F
  have hle : ⟪x 2 - x 6, x 4 - x 0⟫ ≤ 0 := by
    by_contra hc
    push Not at hc
    exact hnH ⟨2, by simp, 6, by simp, Or.inr ⟨cb_tie hT 2 6 (by simp) (by simp), hc⟩⟩
  have hx := cb_x62e4 hdv
  have h26 : x 2 - x 6 = -(x 6 - x 2) := by abel
  rw [h26, inner_neg_left, hx] at hle
  have hr0 : 0 ≤ r := by
    by_contra h
    push Not at h
    nlinarith [mul_pos (neg_pos.mpr h) hG]
  refine ⟨r, lt_of_le_of_ne hr0 ?_, hdv⟩
  intro h0
  rw [← h0, zero_smul] at hdv
  exact Minimality.T24.Cell.pt7_x2_ne_x6 F (sub_eq_zero.mp hdv).symm

theorem b1tx2cb_lx2 (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) : ⟪x 2 - x 6, x 4 - x 0⟫ ≠ 0 := by
  obtain ⟨k, hk, hkw⟩ := b1tx2cb_kappa F hnH hT hS3
  have hG := cb_G F
  have h26 : x 2 - x 6 = -(x 6 - x 2) := by abel
  rw [h26, inner_neg_left, cb_x62e4 hkw]
  have := mul_pos hk hG
  linarith

theorem cb_z60_eq {k : ℝ} (hT : Q45TieLocusB1 x) (hk : x 6 - x 2 = k • cbW x) :
    ⟪x 6 - x 0, x 6 - x 2⟫ = k * (⟪x 5 - x 0, x 5 - x 0⟫ * ⟪x 6 - x 4, x 4 - x 0⟫ +
      (⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2)) := by
  rw [cb_dvI hk]
  have h1 : ⟪x 6 - x 0, x 4 - x 0⟫ = ⟪x 6 - x 4, x 4 - x 0⟫ + ⟪x 4 - x 0, x 4 - x 0⟫ := by
    rw [← inner_add_left]; congr 1; abel
  have h2 : ⟪x 6 - x 0, x 5 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := by
    simp only [inner_sub_left]; linarith [hT.1, hT.2]
  rw [h1, h2]; ring

theorem b1tx2cb_z60 (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) : 0 < ⟪x 6 - x 0, x 6 - x 2⟫ := by
  obtain ⟨k, hk, hkw⟩ := b1tx2cb_kappa F hnH hT hS3
  rw [cb_z60_eq hT hkw]
  have hpi := cb_pi hnH hT
  have hn5 := cb_g5_pos F
  have := mul_nonneg hn5.le hpi
  have := cb_G F
  exact mul_pos hk (by linarith)

theorem cb_z63_eq {s t k : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusB1 x)
    (hkw : x 6 - x 2 = k • cbW x) :
    ⟪x 3 - x 6, x 6 - x 2⟫ = -(k * (⟪x 5 - x 0, x 5 - x 0⟫ * ⟪x 6 - x 4, x 4 - x 0⟫ +
      (1 - s) * (⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2))) := by
  rw [cb_dvI hkw]
  have h1 : ⟪x 6 - x 0, x 4 - x 0⟫ = ⟪x 6 - x 4, x 4 - x 0⟫ + ⟪x 4 - x 0, x 4 - x 0⟫ := by
    rw [← inner_add_left]; congr 1; abel
  have h2 : ⟪x 6 - x 0, x 5 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := by
    simp only [inner_sub_left]; linarith [hT.1, hT.2]
  have h3e4 : ⟪x 3 - x 0, x 4 - x 0⟫ = s * ⟪x 4 - x 0, x 4 - x 0⟫ + t * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    have c' : ⟪x 5 - x 0, x 4 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := real_inner_comm _ _
    rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left, c']
  have h3e5 : ⟪x 3 - x 0, x 5 - x 0⟫ = s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h4 : ⟪x 3 - x 6, x 4 - x 0⟫ = ⟪x 3 - x 0, x 4 - x 0⟫ - ⟪x 6 - x 0, x 4 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have h5 : ⟪x 3 - x 6, x 5 - x 0⟫ = ⟪x 3 - x 0, x 5 - x 0⟫ - ⟪x 6 - x 0, x 5 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  rw [h4, h5, h3e4, h3e5, h1, h2]
  ring

theorem b1tx2cb_z63 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) : ⟪x 3 - x 6, x 6 - x 2⟫ < 0 := by
  obtain ⟨k, hk, hkw⟩ := b1tx2cb_kappa F hnH hT hS3
  rw [cb_z63_eq hd hT hkw]
  have hpi := cb_pi hnH hT
  have hn5 := cb_g5_pos F
  have := mul_nonneg hn5.le hpi
  have := cb_G F
  have := mul_pos (sub_pos.mpr hs1) this
  have := mul_pos hk (show 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * ⟪x 6 - x 4, x 4 - x 0⟫ +
      (1 - s) * (⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2) by
    nlinarith [mul_nonneg hn5.le hpi, mul_pos (sub_pos.mpr hs1) (cb_G F)])
  linarith

set_option maxHeartbeats 1000000 in
/-- **z16**: `z1 < z6` along `u0 = x6 - x2` (needs `a4 = oblX0 x 4 >= 1`, i.e. `f5 x4 <= f5 x0`). -/
theorem b1tx2cb_z16 (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : F.f 5 (x 4) ≤ F.f 5 (x 0)) :
    ⟪x 1 - x 6, x 6 - x 2⟫ < 0 := by
  obtain ⟨k, hk, hkw⟩ := b1tx2cb_kappa F hnH hT hS3
  obtain ⟨a, b, d, h1⟩ := b1tx2_span F (x 1 - x 0)
  have n42 := F.neg 4 2 (by decide)
  have n41 := F.neg 4 1 (by decide)
  have n12 := F.neg 1 2 (by decide)
  have n14 := F.neg 1 4 (by decide)
  have n50 := F.neg 5 0 (by decide)
  have n54 := F.neg 5 4 (by decide)
  have e4 := congrArg (fun v => ⟪F.N 4, v⟫) h1
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 4 0 (by decide), F.zero 4 6 (by decide), F.zero 4 4 (by decide), sub_zero, mul_zero,
    add_zero] at e4
  have e1 := congrArg (fun v => ⟪F.N 1, v⟫) h1
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 1 0 (by decide), F.zero 1 6 (by decide), F.zero 1 1 (by decide), sub_zero, mul_zero,
    add_zero] at e1
  have e5 := congrArg (fun v => ⟪F.N 5, v⟫) h1
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e5
  have ha : 0 < a := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hc n42.le]
  have hd' : d < 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos_of_neg_of_neg n12 (neg_neg_of_pos ha) , mul_nonneg hc (neg_nonneg.mpr n14.le)]
  have h5 : -(F.f 5 (x 0)) * (1 - a - b - d) = d * F.f 5 (x 4) := by linarith
  have hw0 : 0 < 1 - a - b - d := by
    have : 0 < d * F.f 5 (x 4) := mul_pos_of_neg_of_neg hd' n54
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.mpr n50.le) (neg_nonneg.mpr hc)]
  have hwd : 0 ≤ 1 - a - b - d + d := by
    have : 0 ≤ (1 - a - b - d + d) * (-(F.f 5 (x 0))) := by
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hd'.le (sub_nonpos.mpr h4)]
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (neg_pos.mpr hc) (neg_pos.mpr n50)]
  have hdec : x 1 - x 6 = (-a) • (x 6 - x 2) - (1 - a - b - d) • (x 6 - x 0) + d • (x 4 - x 6) := by
    have h1' : x 1 = x 0 + (a • (x 2 - x 0) + b • (x 6 - x 0) + d • (x 4 - x 0)) := by
      rw [← h1]; abel
    rw [h1']; module
  have hne : x 6 - x 2 ≠ 0 := sub_ne_zero.mpr (Minimality.T24.Cell.pt7_x2_ne_x6 F).symm
  have hdd := real_inner_self_pos.mpr hne
  have h46 : ⟪x 4 - x 6, x 6 - x 2⟫ = -(k * (⟪x 5 - x 0, x 5 - x 0⟫ * ⟪x 6 - x 4, x 4 - x 0⟫)) := by
    rw [cb_dvI hkw]
    have : ⟪x 4 - x 6, x 4 - x 0⟫ = -⟪x 6 - x 4, x 4 - x 0⟫ := by
      rw [← inner_neg_left]; congr 1; abel
    rw [this, cb_tie hT 4 6 (by simp) (by simp)]; ring
  rw [hdec, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, h46, cb_z60_eq hT hkw]
  have hpi := cb_pi hnH hT
  have hn5 := cb_g5_pos F
  have hG := cb_G F
  have t1 := mul_pos ha hdd
  have t2 := mul_pos (mul_pos hw0 hk) hG
  have t3 := mul_nonneg (mul_nonneg (mul_nonneg hk.le hn5.le) hpi) hwd
  nlinarith [t1, t2, t3]

/-- The open-region premise `1 <= oblX0 x v` as `f5 xv <= f5 x0`. -/
theorem cb_obl (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (h : 1 ≤ oblX0 x v) : F.f 5 (x v) ≤ F.f 5 (x 0) := by
  have ev := Minimality.T24.M4.fac_eval F 5 v
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at ev
  have n50 := F.neg 5 0 (by decide)
  have hm : F.f 5 (x v) - F.f 5 (x 0) = (oblX0 x v - 1) * F.f 5 (x 0) := by rw [ev]; ring
  have hh : 0 ≤ (oblX0 x v - 1) * (-F.f 5 (x 0)) := mul_nonneg (sub_nonneg.mpr h) (neg_nonneg.mpr n50.le)
  nlinarith [hh]

set_option maxHeartbeats 1000000 in
/-- **argmin of `f5` on `{0, 3, 5}` is `3`, strictly** (spec 15.2; needs `f5 x5 <= f5 x0`, class B). -/
theorem b1tx2cb_f5 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (hC : F.f 3 (x 6) < F.f 3 (x 1))
    (h5 : F.f 5 (x 5) ≤ F.f 5 (x 0)) :
    F.f 5 (x 3) < F.f 5 (x 5) ∧ F.f 5 (x 5) < F.f 5 (x 0) ∧ F.f 5 (x 3) < F.f 5 (x 0) := by
  obtain ⟨k, hk, hkw⟩ := b1tx2cb_kappa F hnH hT hS3
  have hs := sp4_s_pos F hd
  have ht := sp4_t_pos F hd
  have hc := sp4_c_pos F hnH
  have hg5 := cb_g5_pos F
  have i4 : ⟪F.N 5, x 4 - x 0⟫ = F.f 5 (x 4) - F.f 5 (x 0) := F.inner_sub 5 4 0
  have i5 : ⟪F.N 5, x 5 - x 0⟫ = F.f 5 (x 5) - F.f 5 (x 0) := F.inner_sub 5 5 0
  have i3 : ⟪F.N 5, x 3 - x 0⟫ = F.f 5 (x 3) - F.f 5 (x 0) := F.inner_sub 5 3 0
  have perp : ∀ j : Fin 9, F.f j (x 6) = 0 → F.f j (x 2) = 0 →
      ⟪x 5 - x 0, x 5 - x 0⟫ * ⟪F.N j, x 4 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ * ⟪F.N j, x 5 - x 0⟫ := by
    intro j h6 h2
    have h := cb_dvI hkw (F.N j)
    have h0 : ⟪F.N j, x 6 - x 2⟫ = 0 := by rw [F.inner_sub, h6, h2]; ring
    rw [h0] at h
    have := (mul_eq_zero.mp h.symm).resolve_left hk.ne'
    linarith
  have hi := perp 5 (F.zero 5 6 (by decide)) (F.zero 5 2 (by decide))
  have n5ne : ⟪F.N 5, x 5 - x 0⟫ ≠ 0 := by
    intro h0
    have h4z : ⟪F.N 5, x 4 - x 0⟫ = 0 := by
      rw [h0, mul_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left hg5.ne'
    obtain ⟨p, q, r, hy⟩ := cb_orth F (F.N 5)
    have hww := real_inner_self_pos.mpr (cb_w_ne F)
    have hwe5 : ⟪cbW x, x 5 - x 0⟫ = 0 := by rw [real_inner_comm]; exact cb_e5w x
    have hNw : ⟪F.N 5, cbW x⟫ = 0 := by
      unfold cbW
      rw [inner_sub_right, inner_smul_right, inner_smul_right, h4z, h0]; ring
    have hq : q = 0 := by
      have h := h0
      rw [hy] at h
      simp only [inner_add_left, real_inner_smul_left, cb_N3e5 F, hwe5, mul_zero, add_zero,
        zero_add] at h
      exact (mul_eq_zero.mp h).resolve_right hg5.ne'
    have hr : r = 0 := by
      have h := hNw
      rw [hy] at h
      simp only [inner_add_left, real_inner_smul_left, cb_N3w F, cb_e5w x, mul_zero, zero_add,
        add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hww.ne'
    have hN5p : F.N 5 = p • F.N 3 := by rw [hy, hq, hr]; simp
    have h12 : ⟪F.N 5, x 1 - x 2⟫ = 0 := by
      rw [F.inner_sub, F.zero 5 1 (by decide), F.zero 5 2 (by decide)]; ring
    have h12' : 0 < ⟪F.N 3, x 1 - x 2⟫ := by rw [F.inner_sub]; linarith
    rw [hN5p, real_inner_smul_left] at h12
    have hp : p = 0 := (mul_eq_zero.mp h12).resolve_right h12'.ne'
    have h36 : ⟪F.N 5, x 3 - x 6⟫ < 0 := by
      rw [F.inner_sub, F.zero 5 6 (by decide)]; linarith [F.neg 5 3 (by decide)]
    rw [hN5p, hp, zero_smul, inner_zero_left] at h36
    exact lt_irrefl _ h36
  have n5neg : ⟪F.N 5, x 5 - x 0⟫ < 0 := lt_of_le_of_ne (by rw [i5]; linarith) n5ne
  have h3 : ⟪F.N 5, x 3 - x 0⟫ = s * ⟪F.N 5, x 4 - x 0⟫ + t * ⟪F.N 5, x 5 - x 0⟫ := by
    rw [hd, inner_add_right, inner_smul_right, inner_smul_right]
  have hi7 := perp 7 (F.zero 7 6 (by decide)) (F.zero 7 2 (by decide))
  have h3' : ⟪F.N 7, x 3 - x 0⟫ = s * ⟪F.N 7, x 4 - x 0⟫ + t * ⟪F.N 7, x 5 - x 0⟫ := by
    rw [hd, inner_add_right, inner_smul_right, inner_smul_right]
  have h37 : ⟪F.N 7, x 3 - x 0⟫ = -F.f 7 (x 0) := by
    rw [F.inner_sub, F.zero 7 3 (by decide)]; ring
  have i75 : ⟪F.N 7, x 5 - x 0⟫ = F.f 7 (x 5) - F.f 7 (x 0) := F.inner_sub 7 5 0
  have n70 := F.neg 7 0 (by decide)
  have n75 := F.neg 7 5 (by decide)
  have hA : ⟪x 5 - x 0, x 5 - x 0⟫ * (-F.f 7 (x 0)) =
      (s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫) * ⟪F.N 7, x 5 - x 0⟫ := by
    rw [← h37, h3']; linear_combination s * hi7
  have hLpos : 0 < s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ := by positivity
  have hm5 : 0 < ⟪F.N 7, x 5 - x 0⟫ := by
    by_contra hh
    push Not at hh
    nlinarith [mul_pos hg5 (neg_pos.mpr n70), mul_nonneg hLpos.le (neg_nonneg.mpr hh)]
  have hLg : ⟪x 5 - x 0, x 5 - x 0⟫ < s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    by_contra hh
    push Not at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) hm5.le, mul_pos hg5 (show 0 < -F.f 7 (x 0) - ⟪F.N 7, x 5 - x 0⟫ by linarith)]
  have e : ⟪x 5 - x 0, x 5 - x 0⟫ * ⟪F.N 5, x 3 - x 0⟫ =
      (s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫) * ⟪F.N 5, x 5 - x 0⟫ := by
    rw [h3]; linear_combination s * hi
  have key : ⟪F.N 5, x 3 - x 0⟫ < ⟪F.N 5, x 5 - x 0⟫ := by
    by_contra hh
    push Not at hh
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hLg) n5neg, mul_nonneg hg5.le (sub_nonneg.mpr hh)]
  rw [i3, i5] at key
  rw [i5] at n5neg
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **`B1TX2CSep` is a theorem on class B** (spec 15.2, "CSep"). -/
theorem b1tx2cb_sep (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (hC : F.f 3 (x 6) < F.f 3 (x 1))
    (h5 : F.f 5 (x 5) ≤ F.f 5 (x 0)) : B1TX2CSep F := by
  intro hneg
  have hA35 := b1tx2fc5_hA35 F hd hnH hT (b1tx2cb_lx2 F hnH hT hS3)
  have hA30' : 0 < ⟪x 3 - x 0, x 6 - x 2⟫ := by
    have : x 3 - x 0 = (x 3 - x 5) + (x 5 - x 0) := by abel
    rw [this, inner_add_left, b1tx2_e5 hT]; linarith
  obtain ⟨f1, f2, f3⟩ := b1tx2cb_f5 F hd hnH hT hS3 hC h5
  refine ⟨?_, b1tx2cb_z63 F hd hs1 hnH hT hS3, f3, f1⟩
  have : x 1 - x 3 = (x 1 - x 0) - (x 3 - x 0) := by abel
  rw [this, inner_sub_left]; linarith

theorem b1tx2cb_far (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (hC : F.f 3 (x 6) < F.f 3 (x 1))
    (h5 : F.f 5 (x 5) ≤ F.f 5 (x 0)) :
    ∃ w ∈ ({0, 3, 5} : Finset (Fin 7)), ∀ m ∈ ({0, 3, 5} : Finset (Fin 7)), m ≠ w →
      F.f 5 (x w) < F.f 5 (x m) := by
  obtain ⟨f1, f2, f3⟩ := b1tx2cb_f5 F hd hnH hT hS3 hC h5
  refine ⟨3, by simp, fun m hm hm3 => ?_⟩
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact f3
  · exact absurd rfl hm3
  · exact f1

/-- The three letters of `B1TX2CLet` that are not derivable on class B (spec 15.0): `t10`, `t13` and the foot
of the far vertex `3` on the chord `[6, 1]`. -/
def B1TX2CLet' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 1 - x 0, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 1 - x 3, x 6 - x 2⟫ ≠ 0 ∧ b1tx2fc5FootC F 3

set_option maxHeartbeats 1000000 in
/-- View C (`b1tx2dg_viewC`) with its letters as separate hypotheses, the far vertex fixed to `3`, and the
unused letters `t21, t20, t23` dropped. -/
theorem b1tx2cb_viewC_core (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hX2 : F.f 3 (x 2) ≤ F.f 3 (x 6))
    (l10 : ⟪x 1 - x 0, x 6 - x 2⟫ ≠ 0) (l13 : ⟪x 1 - x 3, x 6 - x 2⟫ ≠ 0)
    (l16 : ⟪x 1 - x 6, x 6 - x 2⟫ ≠ 0) (l63 : ⟪x 6 - x 3, x 6 - x 2⟫ ≠ 0)
    (l60 : ⟪x 6 - x 0, x 6 - x 2⟫ ≠ 0) (lx2 : ⟪x 2 - x 6, x 4 - x 0⟫ ≠ 0)
    (hw3 : ∀ m ∈ ({0, 3, 5} : Finset (Fin 7)), m ≠ 3 → F.f 5 (x 3) < F.f 5 (x m))
    (hft : b1tx2fc5FootC F 3)
    (hC : F.f 3 (x 6) < F.f 3 (x 1)) (hSep : B1TX2CSep F) : FaceChordView F 5 := by
  have hA35 := b1tx2fc5_hA35 F hd hnH hT lx2
  have h1c := b1tx2fc5_h1c F hnH hT
  have hZ1 := b1tx2_Z1w F hd hs1 hnH hT hX2
  have l65 := b1tx2fc5_tie5 hT 6 l60
  have l15 := b1tx2fc5_tie5 hT 1 l10
  have fN7 := b1tx2fc5_N7 F
  obtain ⟨_, _, _, _, _, _, _, _, _, fN7a, _, _⟩ := b1tx2_facets' F hX2
  have hS3' : 0 < 1 * (F.f 3 (x 1) - F.f 3 (x 6)) ∨ F.f 3 (x 2) < F.f 3 (x 6) :=
    Or.inl (by linarith)
  have hev := b1tx2fc5_ev F 1 hX2 hS3' hA35
  have hA30' : 0 < ⟪x 3 - x 0, x 6 - x 2⟫ := by
    have : x 3 - x 0 = (x 3 - x 5) + (x 5 - x 0) := by abel
    rw [this, inner_add_left, b1tx2_e5 hT]; linarith
  have hA30 := hA30'.ne'
  obtain ⟨_, hfin⟩ := (show ∀ᶠ μ in 𝓝[>] (0 : ℝ), FaceChordView F 5 from by
    filter_upwards [hev, b1tx2fc5_ev_pair x 1 1 0 l10, b1tx2fc5_ev_pair x 1 1 3 l13,
      b1tx2fc5_ev_pair x 1 1 6 l16, b1tx2fc5_ev_pair x 1 6 3 l63,
      b1tx2fc5_ev_pair x 1 6 0 l60,
      b1tx2fc5_ev_pair x 1 1 5 l15, b1tx2fc5_ev_pair x 1 6 5 l65,
      b1tx2fc5_ev_pair x 1 3 0 hA30] with μ hq p10 p13 p16 p63 p60 p15
      p65 p30
    obtain ⟨⟨hμ0, hμ1⟩, hN0, hN1, hN2, hN3, hN4, hN5, hN6, hN8, hz35⟩ := hq
    set u := b1tx2fc5U x (1 * μ) with hu
    have hN7 : ⟪F.N 7, u⟫ < 0 := by
      rw [hu, b1tx2fc5_inner', fN7a]; nlinarith
    have hz50 : ⟪x 5, u⟫ < ⟪x 0, u⟫ := by
      have := b1tx2fc5_z50 hT (1 * μ)
      rw [inner_sub_left] at this
      nlinarith
    have hz35' : ⟪x 5, u⟫ < ⟪x 3, u⟫ := by
      rw [inner_sub_left] at hz35; linarith
    have n10 := b1tx2fc5_ne l10 p10.1 p10.2
    have n13 := b1tx2fc5_ne l13 p13.1 p13.2
    have n16 := b1tx2fc5_ne l16 p16.1 p16.2
    have n63 := b1tx2fc5_ne l63 p63.1 p63.2
    have n60 := b1tx2fc5_ne l60 p60.1 p60.2
    have n15 := b1tx2fc5_ne l15 p15.1 p15.2
    have n65 := b1tx2fc5_ne l65 p65.1 p65.2
    have z03 : ⟪x 0, u⟫ < ⟪x 3, u⟫ := p30.2 hA30'
    have r0 : b1tx2fc5RimC 0 = 6 := rfl
    have r1 : b1tx2fc5RimC 1 = 1 := rfl
    have r2 : b1tx2fc5RimC 2 = 0 := rfl
    have r3 : b1tx2fc5RimC 3 = 5 := rfl
    have r4 : b1tx2fc5RimC 4 = 3 := rfl
    have a01 : (0 : ZMod 5) + 1 = 1 := rfl
    have c5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    have hinj : Function.Injective fun i : ZMod 5 => ⟪x (b1tx2fc5RimC i), u⟫ := by
      intro i j hij
      simp only at hij
      rcases c5 i with rfl | rfl | rfl | rfl | rfl <;> rcases c5 j with rfl | rfl | rfl | rfl | rfl
      all_goals simp only [r0, r1, r2, r3, r4] at hij
      all_goals first | rfl | (exfalso; linarith) | exact absurd hij n10 | exact absurd hij.symm n10 |
        exact absurd hij n13 | exact absurd hij.symm n13 | exact absurd hij n16 |
        exact absurd hij.symm n16 | exact absurd hij n63 | exact absurd hij.symm n63 |
        exact absurd hij n60 | exact absurd hij.symm n60 | exact absurd hij n15 |
        exact absurd hij.symm n15 | exact absurd hij n65 | exact absurd hij.symm n65
    have hcr : cross u (x (b1tx2fc5RimC (0 + 1)) - x (b1tx2fc5RimC 0)) ≠ 0 := by
      rw [a01, r0, r1]
      exact cross_ne_zero_of_facet_signs F u 7 0 6 1 (by decide) (by decide) (by decide)
        (by decide) (mul_pos_of_neg_of_neg hN7 hN0)
    have hz : UniOrSep (fun i : ZMod 5 => x (b1tx2fc5RimC i)) u := by
      rcases le_or_gt 0 ⟪x 1 - x 0, x 6 - x 2⟫ with hG' | hneg
      · have z01 : ⟪x 0, u⟫ < ⟪x 1, u⟫ := p10.2 (lt_of_le_of_ne hG' (Ne.symm l10))
        have hZ : ⟪x 1, u⟫ < ⟪x 6, u⟫ ∨ ⟪x 3, u⟫ < ⟪x 6, u⟫ := by
          rcases hZ1 with h | h | h
          · exact absurd h (not_lt.mpr hG')
          · exact Or.inl (p16.1 h)
          · refine Or.inr (p63.2 ?_)
            rw [← neg_sub, inner_neg_left]; linarith
        exact Or.inl (b1tx2fc5_su5C _ hz50 hz35' z01 n16.symm n63.symm hZ)
      · obtain ⟨s13, s36, w30, w35⟩ := hSep hneg
        have z13 : ⟪x 1, u⟫ < ⟪x 3, u⟫ := p13.1 s13
        have z36 : ⟪x 3, u⟫ < ⟪x 6, u⟫ := p63.2 (by rw [← neg_sub, inner_neg_left]; linarith)
        have hN50 : F.N 5 ≠ 0 := by
          intro h0
          have h1 := F.neg 5 0 (by decide)
          have h2 := F.zero 5 1 (by decide)
          have h3 := F.hN 5 (x 0) (x 1)
          rw [h0, inner_zero_left] at h3
          linarith
        obtain ⟨κ, hκ, hκe⟩ := Minimality.RimFromSigns.det3_edgeOn_facet F 5 6 1 (by decide) (by decide) u hN5 (by
          rw [a01, r0, r1] at hcr; exact hcr) hN50
        refine Or.inr ⟨0, 4, ?_, Or.inl ⟨?_, ?_⟩⟩
        · intro j hj
          have e1 : ∀ y : ℝ³, det3 (x (b1tx2fc5RimC (0 + 1)) - x (b1tx2fc5RimC 0))
              (y - x (b1tx2fc5RimC 4)) u = κ * F.f 5 y - κ * F.f 5 (x 3) := by
            intro y
            have := hκe y; have h2 := hκe (x 3)
            rw [a01, r0, r1, r4]
            have hlin : det3 (x 1 - x 6) (y - x 3) u =
                det3 (x 1 - x 6) (y - x 6) u - det3 (x 1 - x 6) (x 3 - x 6) u := by
              simp only [det3_expand, PiLp.sub_apply]; ring
            rw [hlin, this, h2]
          have e2 : det3 (x (b1tx2fc5RimC (0 + 1)) - x (b1tx2fc5RimC 0))
              (x (b1tx2fc5RimC 4) - x (b1tx2fc5RimC 0)) u = κ * F.f 5 (x 3) := by
            have := hκe (x 3)
            rw [a01, r0, r1, r4]; exact this
          have n3 : F.f 5 (x 3) < 0 := F.neg 5 3 (by decide)
          rw [e1, e2]
          have hκ2 : 0 < κ ^ 2 := sq_pos_of_ne_zero hκ
          have key : 0 < F.f 5 (x (b1tx2fc5RimC j)) - F.f 5 (x 3) := by
            rcases c5 j with rfl | rfl | rfl | rfl | rfl
            · rw [r0, F.zero 5 6 (by decide)]; linarith
            · rw [r1, F.zero 5 1 (by decide)]; linarith
            · rw [r2]; linarith [F.neg 5 0 (by decide)]
            · rw [r3]; linarith
            · exact absurd rfl hj
          have : (κ * F.f 5 (x (b1tx2fc5RimC j)) - κ * F.f 5 (x 3)) * (κ * F.f 5 (x 3)) =
              κ ^ 2 * ((F.f 5 (x (b1tx2fc5RimC j)) - F.f 5 (x 3)) * F.f 5 (x 3)) := by ring
          rw [this]
          exact mul_neg_of_pos_of_neg hκ2 (mul_neg_of_pos_of_neg key n3)
        · intro s h1 h2
          have hv : ((0 : ZMod 5) - 4).val = 1 := by decide
          rw [hv] at h2
          have : s = 1 := by omega
          subst this
          have : b1tx2fc5RimC (4 + ((1 : ℕ) : ZMod 5)) = 6 := by decide
          show ⟪x (b1tx2fc5RimC 4), u⟫ < ⟪x (b1tx2fc5RimC (4 + ((1 : ℕ) : ZMod 5))), u⟫
          rw [this, r4]; exact z36
        · intro s h1 h2
          have hv : ((0 : ZMod 5) - 4).val = 1 := by decide
          rw [hv] at h1
          have : s = 2 ∨ s = 3 ∨ s = 4 := by omega
          rcases this with rfl | rfl | rfl
          · have : b1tx2fc5RimC (4 + ((2 : ℕ) : ZMod 5)) = 1 := by decide
            show ⟪x (b1tx2fc5RimC (4 + ((2 : ℕ) : ZMod 5))), u⟫ < ⟪x (b1tx2fc5RimC 4), u⟫
            rw [this, r4]; exact z13
          · have : b1tx2fc5RimC (4 + ((3 : ℕ) : ZMod 5)) = 0 := by decide
            show ⟪x (b1tx2fc5RimC (4 + ((3 : ℕ) : ZMod 5))), u⟫ < ⟪x (b1tx2fc5RimC 4), u⟫
            rw [this, r4]; exact z03
          · have : b1tx2fc5RimC (4 + ((4 : ℕ) : ZMod 5)) = 5 := by decide
            show ⟪x (b1tx2fc5RimC (4 + ((4 : ℕ) : ZMod 5))), u⟫ < ⟪x (b1tx2fc5RimC 4), u⟫
            rw [this, r4]; exact hz35'
    refine faceChordView_of_rimCert_cr (k := 5) (by norm_num) F 5 u b1tx2fc5RimC 0 b1tx2fc5TnC
      b1tx2fc5TpC b1tx2fc5SpC b1tx2fc5_certC hN5 ?_ hcr ?_ hinj hz ?_
    · intro i hi
      rcases c5 i with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hi
      · exact ⟨hN0, hN1⟩
      · exact ⟨hN2, hN3⟩
      · exact ⟨hN6, hN3⟩
      · exact ⟨hN7, hN8⟩
    · intro q hq hqr
      rw [a01, r0, r1]
      fin_cases q <;> first
        | exact absurd hq (by decide)
        | exact absurd rfl (hqr 0)
        | exact absurd rfl (hqr 1)
        | exact ⟨μ, -1, hμ0, hμ1, by norm_num, b1tx2fc5_midC μ⟩
    · refine ⟨4, by rw [r4]; decide, fun m hm hmS => ?_, ?_⟩
      · fin_cases m <;> first | exact absurd hmS (by decide) | exact absurd rfl hm |
          exact hw3 0 (by simp) (by decide) | exact hw3 5 (by simp) (by decide)
      · rw [a01, r0, r1, r4]; exact hft).exists
  exact hfin

/-- **View C on class B** under the three named letters `B1TX2CLet'` alone (spec 15.4). -/
theorem b1tx2cb_viewC (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (hL : B1TX2CLet' F)
    (hC : F.f 3 (x 6) < F.f 3 (x 1)) (h4 : F.f 5 (x 4) ≤ F.f 5 (x 0))
    (h5 : F.f 5 (x 5) ≤ F.f 5 (x 0)) : FaceChordView F 5 := by
  obtain ⟨l10, l13, hft⟩ := hL
  obtain ⟨f1, f2, f3⟩ := b1tx2cb_f5 F hd hnH hT hS3 hC h5
  have hw3 : ∀ m ∈ ({0, 3, 5} : Finset (Fin 7)), m ≠ 3 → F.f 5 (x 3) < F.f 5 (x m) := by
    intro m hm hm3
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact f3
    · exact absurd rfl hm3
    · exact f1
  have l63 : ⟪x 6 - x 3, x 6 - x 2⟫ ≠ 0 := by
    have h := (b1tx2cb_z63 F hd hs1 hnH hT hS3).ne
    have e : x 6 - x 3 = -(x 3 - x 6) := by abel
    rw [e, inner_neg_left]; intro h0; exact h (by linarith)
  exact b1tx2cb_viewC_core F hd hs1 hnH hT hS3.le l10 l13 (b1tx2cb_z16 F hnH hT hS3 h4).ne l63
    (b1tx2cb_z60 F hnH hT hS3).ne' (b1tx2cb_lx2 F hnH hT hS3) hw3 hft hC
    (b1tx2cb_sep F hd hs1 hnH hT hS3 hC h5)

end Minimality.T24.OSpec
