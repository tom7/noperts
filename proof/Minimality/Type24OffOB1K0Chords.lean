module

public import Minimality.Type24OffOB1K0Branch2a

/-!
# Type 24 `K0`: Branch 2a on every admissible `S2` chord (job K0MAIN part 3, 2026-12-01)

`k0p3_dec`: any nonzero `q ⟂ x4 - x0, x5 - x0` with `det3 e45 q (x6 - x4) = 0` gives the decomposition of `x6 - x4` along `e45` and
`N 3` (as `k0_decomp62`).  `lexAny_of_v4603_2a_dec` is Branch 2a with that decomposition as hypothesis; corollaries for the chords
65 and 42 (62 is `lexAny_of_v4603_2a62'`).  Chords 64 and 52 are not stated: there `th6 = 0` resp. `th2 = 1`, so Regime I
(`th6 > 0`, `th2 > 1`) is empty.  Proofs by a Haiku agent (Lean-MCP batching protocol).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

theorem k0p3_ne (F : S0xFac 9 s0x_S24 x) (i j : Fin 7) (h : i ≠ j) : x i - x j ≠ 0 :=
  sub_ne_zero.mpr (fun e => h (Minimality.EdgeViewLink.inj_of_fac24 F e))

set_option maxHeartbeats 1000000 in
/-- Generic decomposition: any `q ≠ 0` orthogonal to `x4 - x0`, `x5 - x0` with `det(e45, q, w) = 0`. -/
theorem k0p3_dec (F : S0xFac 9 s0x_S24 x) (q : ℝ³) (hq : q ≠ 0)
    (hqa : ⟪q, x 4 - x 0⟫ = 0) (hqb : ⟪q, x 5 - x 0⟫ = 0)
    (hdet : det3 (x 5 - x 4) q (x 6 - x 4) = 0) :
    (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3 := by
  have hinj := Minimality.EdgeViewLink.inj_of_fac24 F
  have z30 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have z34 : F.f 3 (x 4) = 0 := F.zero 3 4 (by decide)
  have z35 : F.f 3 (x 5) = 0 := F.zero 3 5 (by decide)
  have z36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have z20 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
  have z25 : F.f 2 (x 5) = 0 := F.zero 2 5 (by decide)
  have z24 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have hn0 : F.N 3 ≠ 0 := by
    intro h
    have h1 := F.hN 3 (x 6) (x 0)
    rw [h, inner_zero_left] at h1
    linarith
  have hNN : F.N 3 0 * F.N 3 0 + F.N 3 1 * F.N 3 1 + F.N 3 2 * F.N 3 2 ≠ 0 := by
    have h2 : ⟪F.N 3, F.N 3⟫ ≠ 0 := inner_self_ne_zero.mpr hn0
    rwa [k0s3_inner] at h2
  have hne50 : x 5 - x 0 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hinj h) (by decide))
  have hbb : (x 5 0 - x 0 0) * (x 5 0 - x 0 0) + (x 5 1 - x 0 1) * (x 5 1 - x 0 1)
      + (x 5 2 - x 0 2) * (x 5 2 - x 0 2) ≠ 0 := by
    have := k0d_sq (x 5 - x 0) hne50
    simpa only [PiLp.sub_apply] using this
  have hqq : q 0 * q 0 + q 1 * q 1 + q 2 * q 2 ≠ 0 := k0d_sq q hq
  have hk := hdet
  unfold det3 at hk
  rw [k0s3_inner] at hk
  simp [cross, PiLp.sub_apply] at hk
  have hk40 := k0d_hN F 3 4 0
  have hk50 := k0d_hN F 3 5 0
  have hk64 := k0d_hN F 3 6 4
  have hm40 := k0d_hN F 2 4 0
  have hm50 := k0d_hN F 2 5 0
  have hna : F.N 3 0 * (x 4 0 - x 0 0) + F.N 3 1 * (x 4 1 - x 0 1) + F.N 3 2 * (x 4 2 - x 0 2) = 0 := by
    linear_combination (-1 : ℝ) * hk40 + z34 - z30
  have hnb : F.N 3 0 * (x 5 0 - x 0 0) + F.N 3 1 * (x 5 1 - x 0 1) + F.N 3 2 * (x 5 2 - x 0 2) = 0 := by
    linear_combination (-1 : ℝ) * hk50 + z35 - z30
  have hnw : F.N 3 0 * (x 6 0 - x 4 0) + F.N 3 1 * (x 6 1 - x 4 1) + F.N 3 2 * (x 6 2 - x 4 2)
      = F.f 3 (x 6) := by
    linear_combination (-1 : ℝ) * hk64 - z34
  have hqa' : q 0 * (x 4 0 - x 0 0) + q 1 * (x 4 1 - x 0 1) + q 2 * (x 4 2 - x 0 2) = 0 := by
    have := hqa
    rw [k0s3_inner] at this
    simp only [PiLp.sub_apply] at this
    linear_combination this
  have hqb' : q 0 * (x 5 0 - x 0 0) + q 1 * (x 5 1 - x 0 1) + q 2 * (x 5 2 - x 0 2) = 0 := by
    have := hqb
    rw [k0s3_inner] at this
    simp only [PiLp.sub_apply] at this
    linear_combination this
  have hma : F.N 2 0 * (x 4 0 - x 0 0) + F.N 2 1 * (x 4 1 - x 0 1) + F.N 2 2 * (x 4 2 - x 0 2) ≠ 0 := by
    intro h
    linarith
  have hmb : F.N 2 0 * (x 5 0 - x 0 0) + F.N 2 1 * (x 5 1 - x 0 1) + F.N 2 2 * (x 5 2 - x 0 2) = 0 := by
    linear_combination (-1 : ℝ) * hm50 + z25 - z20
  obtain ⟨K0, K1, K2⟩ := k0d_core (F.N 3 0) (F.N 3 1) (F.N 3 2)
    (x 4 0 - x 0 0) (x 4 1 - x 0 1) (x 4 2 - x 0 2)
    (x 5 0 - x 0 0) (x 5 1 - x 0 1) (x 5 2 - x 0 2)
    (q 0) (q 1) (q 2)
    (x 6 0 - x 4 0) (x 6 1 - x 4 1) (x 6 2 - x 4 2)
    (F.N 2 0) (F.N 2 1) (F.N 2 2) (F.f 3 (x 6))
    hna hnb hnw hqa' hqb' hma hmb hbb hqq (by linear_combination hk)
  rw [← real_inner_self_eq_norm_sq]
  simp only [k0s3_inner]
  apply k0d_vec
  · simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination K0
  · simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination K1
  · simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    linear_combination K2

/-- Coplanarity of `{2,4,5,6}` in determinant form, for the chord `4 - 2`, `5 - 2`, `6 - 2` etc. -/
theorem k0p3_det_42 (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    det3 (x 5 - x 4) (x 4 - x 2) (x 6 - x 4) = 0 := by
  have hk := hkJ
  unfold det3 at hk ⊢
  rw [k0s3_inner] at hk ⊢
  simp [cross, PiLp.sub_apply] at hk ⊢
  linear_combination hk

theorem k0p3_det_62 (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    det3 (x 5 - x 4) (x 6 - x 2) (x 6 - x 4) = 0 := by
  have hk := hkJ
  unfold det3 at hk ⊢
  rw [k0s3_inner] at hk ⊢
  simp [cross, PiLp.sub_apply] at hk ⊢
  linear_combination hk

theorem k0p3_det_65 : det3 (x 5 - x 4) (x 6 - x 5) (x 6 - x 4) = 0 := by
  unfold det3
  rw [k0s3_inner]
  simp [cross, PiLp.sub_apply]
  ring

theorem k0p3_decomp_inner (F : S0xFac 9 s0x_S24 x)
    (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    (v : ℝ³) :
    ‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫ * ⟪x 6 - x 4, v⟫ =
      ⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫ * ⟪x 5 - x 4, v⟫
        + ‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6) * ⟪F.N 3, v⟫ := by
  have h := congrArg (fun y => ⟪y, v⟫) hdecK
  simp only [inner_add_left, real_inner_smul_left] at h
  linarith

theorem k0p3_pos_a (F : S0xFac 9 s0x_S24 x)
    (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (u : Fin 7) (hu : u = 0 ∨ u = 3)
    (hb : 0 < ⟪x 5 - x 4, x u - x 4⟫) : 0 < ⟪x 6 - x 4, x u - x 4⟫ := by
  have h := k0p3_decomp_inner F hdecK (x u - x 4)
  rw [k0p2_facet3_zero F u hu, mul_zero, add_zero] at h
  have hL := k0p2_L_pos x hth6
  have hNN := k0p2_NN_pos F
  by_contra hc
  push_neg at hc
  nlinarith [mul_le_mul_of_nonneg_left hc (mul_pos hL hNN).le, mul_pos (mul_pos hth6 hNN) hb]

theorem k0p3_a_lt_c (F : S0xFac 9 s0x_S24 x)
    (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (u : Fin 7) (hu : u = 0 ∨ u = 3)
    (hb : ⟪x 5 - x 4, x u - x 4⟫ < ‖x 5 - x 4‖ ^ 2) :
    ⟪x 6 - x 4, x u - x 4⟫ < ⟪x 6 - x 4, x 5 - x 4⟫ := by
  have h := k0p3_decomp_inner F hdecK (x u - x 4)
  rw [k0p2_facet3_zero F u hu, mul_zero, add_zero] at h
  have hL := k0p2_L_pos x hth6
  have hNN := k0p2_NN_pos F
  by_contra hc
  push_neg at hc
  nlinarith [mul_le_mul_of_nonneg_left hc (mul_pos hL hNN).le,
    mul_lt_mul_of_pos_left hb (mul_pos hth6 hNN)]

theorem k0p3_c_lt_a2 (F : S0xFac 9 s0x_S24 x)
    (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫)
    (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫) :
    ⟪x 6 - x 4, x 5 - x 4⟫ < ⟪x 6 - x 4, x 2 - x 4⟫ := by
  have hth2' : ‖x 5 - x 4‖ ^ 2 < ⟪x 5 - x 4, x 2 - x 4⟫ := by
    rw [real_inner_comm (x 2 - x 4) (x 5 - x 4)]; exact hth2
  have h := k0p3_decomp_inner F hdecK (x 2 - x 4)
  rw [k0p2_facet3_two_eq F] at h
  have hL := k0p2_L_pos x hth6
  have hNN := k0p2_NN_pos F
  have hf := mul_pos_of_neg_of_neg (k0p2_facet3_six_neg F) (k0p2_facet3_two_neg F)
  by_contra hc
  push_neg at hc
  nlinarith [mul_le_mul_of_nonneg_left hc (mul_pos hL hNN).le,
    mul_lt_mul_of_pos_left hth2' (mul_pos hth6 hNN), mul_pos hL hf]

theorem k0p3_hA0_lem (F : S0xFac 9 s0x_S24 x)
    (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫)
    (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫) :
    ⟪x 0 - x 2, x 6 - x 4⟫ < 0 ∨ ⟪x 3 - x 2, x 6 - x 4⟫ < 0 := by
  have hr := k0p2_radon_e x s t hdec (x 5 - x 4)
  have hp := (k0p2_radon_real s t _ _ _ _ hs ht hst hr (k0p2_e_lt x hth6)).1
  have hc := k0p3_c_lt_a2 F hdecK hth6 hth2
  rcases hp with h | h
  · left
    have ha := k0p3_a_lt_c F hdecK hth6 0 (Or.inl rfl)
      (by rw [k0p2_b_form]; linarith [k0p2_e_eq x])
    rw [k0p2_diff_comm]; linarith
  · right
    have ha := k0p3_a_lt_c F hdecK hth6 3 (Or.inr rfl)
      (by rw [k0p2_b_form]; linarith [k0p2_e_eq x])
    rw [k0p2_diff_comm]; linarith

theorem k0p3_hB0_lem (F : S0xFac 9 s0x_S24 x)
    (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) :
    0 < ⟪x 0 - x 4, x 6 - x 4⟫ ∨ 0 < ⟪x 3 - x 4, x 6 - x 4⟫ := by
  have hr := k0p2_radon_e x s t hdec (x 5 - x 4)
  have hp := (k0p2_radon_real s t _ _ _ _ hs ht hst hr (k0p2_e_lt x hth6)).2
  rcases hp with h | h
  · left
    rw [← real_inner_comm]
    exact k0p3_pos_a F hdecK hth6 0 (Or.inl rfl) (by rw [k0p2_b_form]; linarith)
  · right
    rw [← real_inner_comm]
    exact k0p3_pos_a F hdecK hth6 3 (Or.inr rfl) (by rw [k0p2_b_form]; linarith)

/-- Branch 2a view lemma with the decomposition as a hypothesis (replaces `h4 h5` of `lexAny_of_v4603_2a62'`). -/
theorem lexAny_of_v4603_2a_dec (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdecK : (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3)
    (s t : ℝ) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hD : k0DK x < 0) (hc4 : 1 < oblX6 x 4)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫)
    (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫) : Gen.LexAny F :=
  lexAny_of_v4603_2a62 F hkJ hD hc4
    (k0p3_hA0_lem F hdecK s t hs ht hst hdec hth6 hth2)
    (k0p3_hB0_lem F hdecK s t hs ht hst hdec hth6)

theorem lexAny_of_v4603_2a65 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : ⟪x 6 - x 5, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 5, x 5 - x 0⟫ = 0)
    (s t : ℝ) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hD : k0DK x < 0) (hc4 : 1 < oblX6 x 4)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫)
    (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫) : Gen.LexAny F :=
  lexAny_of_v4603_2a_dec F hkJ
    (k0p3_dec F (x 6 - x 5) (k0p3_ne F 6 5 (by decide)) h4 h5 k0p3_det_65)
    s t hdec hs ht hst hD hc4 hth6 hth2

theorem lexAny_of_v4603_2a42 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : ⟪x 4 - x 2, x 4 - x 0⟫ = 0) (h5 : ⟪x 4 - x 2, x 5 - x 0⟫ = 0)
    (s t : ℝ) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hD : k0DK x < 0) (hc4 : 1 < oblX6 x 4)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫)
    (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫) : Gen.LexAny F :=
  lexAny_of_v4603_2a_dec F hkJ
    (k0p3_dec F (x 4 - x 2) (k0p3_ne F 4 2 (by decide)) h4 h5 (k0p3_det_42 hkJ))
    s t hdec hs ht hst hD hc4 hth6 hth2

end Minimality.T24.OSpec
