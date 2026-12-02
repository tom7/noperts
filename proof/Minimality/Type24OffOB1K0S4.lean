module

public import Minimality.Type24OffOB1K0Branch2b2

/-!
# Type 24 `K0`: the decomposition on the S4 locus (job K0MAIN part 6, 2026-12-01)

`k0_decK_of_S4`: `kJ = 0` and `Q45S4LocusJ0` (only its plane condition `⟪N3, e × (x_r - x4)⟫ = 0`; the two order conditions are
not needed) give the K0 decomposition of `x6 - x4` along `e45` and `N 3`.  Case `r = 6` is `k0p3_dec` with `q = N3`; case `r = 2`
decomposes `x2 - x4` first and transfers through `kJ = 0`.  Corollaries: Branches 2a, 2b1 (A / B) and 2b2 on S4.  Proofs by a Haiku agent.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

theorem k0p6_perm (a b c : ℝ³) : det3 a b c = -det3 a c b := by
  unfold det3
  rw [k0s3_inner, k0s3_inner]
  simp [cross]
  ring

/-- Pure coordinates: the decomposition of `y` along `e` and `N`, from `N ⟂ e` and `det(e,y,N) = 0`. -/
theorem k0p6_core (e0 e1 e2 N0 N1 N2 y0 y1 y2 : ℝ)
    (hen : e0*N0 + e1*N1 + e2*N2 = 0)
    (hdy : (e1*y2 - e2*y1)*N0 + (e2*y0 - e0*y2)*N1 + (e0*y1 - e1*y0)*N2 = 0)
    (hLne : e0*e0 + e1*e1 + e2*e2 ≠ 0) (hPne : N0*N0 + N1*N1 + N2*N2 ≠ 0) :
    (e0*e0 + e1*e1 + e2*e2)*(N0*N0 + N1*N1 + N2*N2)*y0
        = ((y0*e0 + y1*e1 + y2*e2)*(N0*N0 + N1*N1 + N2*N2))*e0
          + ((e0*e0 + e1*e1 + e2*e2)*(N0*y0 + N1*y1 + N2*y2))*N0 ∧
    (e0*e0 + e1*e1 + e2*e2)*(N0*N0 + N1*N1 + N2*N2)*y1
        = ((y0*e0 + y1*e1 + y2*e2)*(N0*N0 + N1*N1 + N2*N2))*e1
          + ((e0*e0 + e1*e1 + e2*e2)*(N0*y0 + N1*y1 + N2*y2))*N1 ∧
    (e0*e0 + e1*e1 + e2*e2)*(N0*N0 + N1*N1 + N2*N2)*y2
        = ((y0*e0 + y1*e1 + y2*e2)*(N0*N0 + N1*N1 + N2*N2))*e2
          + ((e0*e0 + e1*e1 + e2*e2)*(N0*y0 + N1*y1 + N2*y2))*N2 := by
  obtain ⟨a, b, c⟩ := k0p5_core e0 e1 e2 N0 N1 N2 y0 y1 y2 N0 N1 N2
    (e0*e0 + e1*e1 + e2*e2) (N0*N0 + N1*N1 + N2*N2) (N0*N0 + N1*N1 + N2*N2)
    (N0*e0 + N1*e1 + N2*e2) (y0*e0 + y1*e1 + y2*e2) (N0*y0 + N1*y1 + N2*y2)
    rfl rfl rfl rfl rfl rfl (by linear_combination hen) hLne hPne hdy
    (by linear_combination (-((N0*N0 + N1*N1 + N2*N2)*e0)) * hen)
    (by linear_combination (-((N0*N0 + N1*N1 + N2*N2)*e1)) * hen)
    (by linear_combination (-((N0*N0 + N1*N1 + N2*N2)*e2)) * hen)
  exact ⟨a, b, c⟩

/-- Pure algebra: `L G det(e,N,w) = L P det(e,y,w) - ...`, with the decomposition of `y`. -/
theorem k0p6_w_alg (e0 e1 e2 N0 N1 N2 y0 y1 y2 w0 w1 w2 L P G yE : ℝ)
    (hy0 : L*P*y0 = yE*P*e0 + L*G*N0) (hy1 : L*P*y1 = yE*P*e1 + L*G*N1)
    (hy2 : L*P*y2 = yE*P*e2 + L*G*N2)
    (hdw : (e1*y2 - e2*y1)*w0 + (e2*y0 - e0*y2)*w1 + (e0*y1 - e1*y0)*w2 = 0)
    (hLG : L*G ≠ 0) :
    (e1*N2 - e2*N1)*w0 + (e2*N0 - e0*N2)*w1 + (e0*N1 - e1*N0)*w2 = 0 := by
  have h : (L*G) * ((e1*N2 - e2*N1)*w0 + (e2*N0 - e0*N2)*w1 + (e0*N1 - e1*N0)*w2) = 0 := by
    linear_combination (L*P)*hdw - (w1*e2 - w2*e1)*hy0 - (w2*e0 - w0*e2)*hy1
      - (w0*e1 - w1*e0)*hy2
  exact (mul_eq_zero.1 h).resolve_left hLG

theorem k0p6_coord (e0 e1 e2 N0 N1 N2 y0 y1 y2 w0 w1 w2 : ℝ)
    (hen : e0*N0 + e1*N1 + e2*N2 = 0)
    (hdy : (e1*y2 - e2*y1)*N0 + (e2*y0 - e0*y2)*N1 + (e0*y1 - e1*y0)*N2 = 0)
    (hdw : (e1*y2 - e2*y1)*w0 + (e2*y0 - e0*y2)*w1 + (e0*y1 - e1*y0)*w2 = 0)
    (hLne : e0*e0 + e1*e1 + e2*e2 ≠ 0) (hPne : N0*N0 + N1*N1 + N2*N2 ≠ 0)
    (hGne : N0*y0 + N1*y1 + N2*y2 ≠ 0) :
    (e1*N2 - e2*N1)*w0 + (e2*N0 - e0*N2)*w1 + (e0*N1 - e1*N0)*w2 = 0 := by
  obtain ⟨h0, h1, h2⟩ := k0p6_core e0 e1 e2 N0 N1 N2 y0 y1 y2 hen hdy hLne hPne
  exact k0p6_w_alg e0 e1 e2 N0 N1 N2 y0 y1 y2 w0 w1 w2 _ _ _ _ h0 h1 h2 hdw
    (mul_ne_zero hLne hGne)

/-- The K0 decomposition of `x6 - x4` on the S4 locus (only the first disjunct of `Q45S4LocusJ0`
is used; the order conditions are not needed). -/
theorem k0_decK_of_S4 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS4 : Q45S4LocusJ0 F) :
    (‖x 5 - x 4‖ ^ 2 * ⟪F.N 3, F.N 3⟫) • (x 6 - x 4) =
      (⟪x 6 - x 4, x 5 - x 4⟫ * ⟪F.N 3, F.N 3⟫) • (x 5 - x 4) + (‖x 5 - x 4‖ ^ 2 * F.f 3 (x 6)) • F.N 3 := by
  have z30 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have z36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have hn0 : F.N 3 ≠ 0 := by
    intro h
    have h1 := F.hN 3 (x 6) (x 0)
    rw [h, inner_zero_left] at h1
    linarith
  have hqa : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    linarith [F.hN 3 (x 4) (x 0), F.zero 3 4 (by decide), F.zero 3 0 (by decide)]
  have hqb : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    linarith [F.hN 3 (x 5) (x 0), F.zero 3 5 (by decide), F.zero 3 0 (by decide)]
  have hD : det3 (x 5 - x 4) (F.N 3) (x 6 - x 4) = 0 := by
    unfold Q45S4LocusJ0 at hS4
    split_ifs at hS4 with hlt
    · have hA : ⟪F.N 3, cross (x 5 - x 4) (x 2 - x 4)⟫ = 0 := by
        by_contra h
        exact hS4 (Or.inl h)
      have hy : det3 (x 5 - x 4) (x 2 - x 4) (F.N 3) = 0 := by
        unfold det3
        rw [real_inner_comm]
        exact hA
      have hdetc : det3 (x 5 - x 4) (x 2 - x 4) (x 6 - x 4) = 0 := by
        unfold det3 at hkJ ⊢
        rw [k0s3_inner] at hkJ ⊢
        simp [cross, PiLp.sub_apply] at hkJ ⊢
        linear_combination -hkJ
      have hG : ⟪F.N 3, x 2 - x 4⟫ < 0 := by
        rw [k0p2_facet3_two_eq F]
        exact k0p2_facet3_two_neg F
      have hNN := k0p2_NN_pos F
      have hLpos : 0 < ⟪x 5 - x 4, x 5 - x 4⟫ :=
        real_inner_self_pos.2 (k0p3_ne F 5 4 (by decide))
      have hLc : (x 5 0 - x 4 0) * (x 5 0 - x 4 0) + (x 5 1 - x 4 1) * (x 5 1 - x 4 1)
          + (x 5 2 - x 4 2) * (x 5 2 - x 4 2) ≠ 0 := by
        have h := hLpos
        simp only [k0s3_inner, PiLp.sub_apply] at h
        exact h.ne'
      have hPc : F.N 3 0 * F.N 3 0 + F.N 3 1 * F.N 3 1 + F.N 3 2 * F.N 3 2 ≠ 0 := by
        have h := hNN
        simp only [k0s3_inner] at h
        exact h.ne'
      have hGc : F.N 3 0 * (x 2 0 - x 4 0) + F.N 3 1 * (x 2 1 - x 4 1)
          + F.N 3 2 * (x 2 2 - x 4 2) ≠ 0 := by
        have h := hG
        simp only [k0s3_inner, PiLp.sub_apply] at h
        exact h.ne
      have hen : (x 5 0 - x 4 0) * F.N 3 0 + (x 5 1 - x 4 1) * F.N 3 1
          + (x 5 2 - x 4 2) * F.N 3 2 = 0 := by
        have h := k0p5_N3e F
        simp only [k0s3_inner, PiLp.sub_apply] at h
        linear_combination h
      have hy' := hy
      unfold det3 at hy'
      simp [k0s3_inner, cross, PiLp.sub_apply] at hy'
      have hdw' := hdetc
      unfold det3 at hdw'
      simp [k0s3_inner, cross, PiLp.sub_apply] at hdw'
      have hcoord := k0p6_coord (x 5 0 - x 4 0) (x 5 1 - x 4 1) (x 5 2 - x 4 2)
        (F.N 3 0) (F.N 3 1) (F.N 3 2) (x 2 0 - x 4 0) (x 2 1 - x 4 1) (x 2 2 - x 4 2)
        (x 6 0 - x 4 0) (x 6 1 - x 4 1) (x 6 2 - x 4 2) hen (by linear_combination hy')
        (by linear_combination hdw') hLc hPc hGc
      unfold det3
      simp [k0s3_inner, cross, PiLp.sub_apply]
      linear_combination hcoord
    · have hA : ⟪F.N 3, cross (x 5 - x 4) (x 6 - x 4)⟫ = 0 := by
        by_contra h
        exact hS4 (Or.inl h)
      have hy : det3 (x 5 - x 4) (x 6 - x 4) (F.N 3) = 0 := by
        unfold det3
        rw [real_inner_comm]
        exact hA
      rw [k0p6_perm, hy, neg_zero]
  exact k0p3_dec F (F.N 3) hn0 hqa hqb hD

theorem lexAny_of_v4603_2aS4 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS4 : Q45S4LocusJ0 F)
    (s t : ℝ) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hD : k0DK x < 0) (hc4 : 1 < oblX6 x 4)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫)
    (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫) : Gen.LexAny F :=
  lexAny_of_v4603_2a_dec F hkJ (k0_decK_of_S4 F hkJ hS4) s t hdec hs ht hst hD hc4 hth6 hth2

theorem lexAny_of_v4603_2b1AS4 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS4 : Q45S4LocusJ0 F)
    (s t : ℝ) (ht : 0 < t) (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hD : k0DK x < 0) (hc4 : oblX6 x 4 < 1)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (hw0 : ⟪x 0 - x 4, x 5 - x 4⟫ ≤ 0)
    (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫)
    (hw3 : ⟪x 3, x 5 - x 4⟫ ≤ ⟪x 5, x 5 - x 4⟫) : Gen.LexAny F :=
  lexAny_of_v4603_2b1A_dec' F hkJ (k0_decK_of_S4 F hkJ hS4) s t ht hst hdec hD hc4 hth6 hw0 hth2 hw3

theorem lexAny_of_v4603_2b1BS4 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS4 : Q45S4LocusJ0 F)
    (hD : k0DK x < 0) (hc4 : oblX6 x 4 < 1)
    (hth6 : 0 < ⟪x 6 - x 4, x 5 - x 4⟫) (hw : 0 < ⟪x 0 - x 4, x 5 - x 4⟫)
    (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫)
    (hw3 : ⟪x 3, x 5 - x 4⟫ ≤ ⟪x 5, x 5 - x 4⟫)
    (hw0 : ⟪x 0, x 5 - x 4⟫ ≤ ⟪x 5, x 5 - x 4⟫)
    (h4 : 1 ≤ oblX0 x 4) : Gen.LexAny F :=
  lexAny_of_v4603_2b1B_dec' F hkJ (k0_decK_of_S4 F hkJ hS4) hD hc4 hth6 hw hth2 hw3 hw0 h4

theorem lexAny_of_v5203_2b2S4 {s t : ℝ} (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS4 : Q45S4LocusJ0 F)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (hst : 1 < s + t)
    (hD : k0DK x < 0) (hb5 : 1 < oblX2 x 5)
    (hth2 : ‖x 5 - x 4‖ ^ 2 < ⟪x 2 - x 4, x 5 - x 4⟫)
    (hmax : ⟪x 5, x 5 - x 4⟫ < ⟪x 0, x 5 - x 4⟫ ∨ ⟪x 5, x 5 - x 4⟫ < ⟪x 3, x 5 - x 4⟫) :
    Gen.LexAny F :=
  lexAny_of_v5203_2b2 F hkJ (k0_decK_of_S4 F hkJ hS4) hdec hs hst hD hb5 hth2 hmax

end Minimality.T24.OSpec
