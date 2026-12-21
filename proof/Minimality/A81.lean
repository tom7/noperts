module

public import Minimality.A76
public import Minimality.A80
public import Minimality.A46b
public import Minimality.A59
public import Minimality.A61
public import Minimality.Type24CollarA2S

@[expose] public section

set_option autoImplicit false

/-!
# A81: lex version of the shifted-edge split (view `(R, -A)`), then the reciprocal split for leaf b
-/

namespace Minimality.A81

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72 Minimality.A80

variable {x : Fin 7 → ℝ³}


/-- The lex-view shifted-edge split: view `(R, -A)`, `n2` and `g34` may tie at level 1 (decided by `-A`). -/
theorem shiftSplitLex (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {xs y f : ℝ}
    (hx : 0 < xs) (hy : 0 < y) (hf : 0 < f) {R : ℝ³}
    (hR : R = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1))
    (n2 : LexPos3 (-⟪F.N 2, R⟫) (-⟪F.N 2, -(x 0 - x 1)⟫) 0)
    (n3 : ⟪F.N 3, R⟫ < 0) (n4 : ⟪F.N 4, R⟫ < 0)
    (n6 : 0 < ⟪F.N 6, R⟫) (n8 : 0 < ⟪F.N 8, R⟫)
    (g53 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 2 - x 1) R)
    (g34 : LexPos3 (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 3) (x 2 - x 1) R)
      (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 3) (x 2 - x 1) (-(x 0 - x 1))) 0)
    (g46 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 2 - x 1) R < 0)
    (z6 : 0 < ⟪x 4 - x 6, R⟫) (z1 : 0 < ⟪x 4 - x 1, R⟫) (z2 : 0 < ⟪x 2 - x 4, R⟫)
    (z5 : 0 < ⟪x 5 - x 4, R⟫) : Gen.SplitAny F := by
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F hx hy hf (A581.n7_tilt F (B17Bridge.w_pos hCR)) hR
  obtain ⟨d25, d61⟩ := auto_dets F hx hf hR
  have h0 := z0_neg F hCR hx hy.le hf.le hR
  have z3 := z3_gt_z4 F hCR R h0 z1 z5
  have hfac : ∀ t : Fin 9,
      LexPos3 (if patU t then ⟪F.N t, R⟫ else -⟪F.N t, R⟫)
        (if patU t then ⟪F.N t, -(x 0 - x 1)⟫ else -⟪F.N t, -(x 0 - x 1)⟫)
        (if patU t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫) := by
    intro t
    fin_cases t
    · exact Or.inl (by simp [patU]; linarith)
    · exact Or.inl (by simp [patU]; linarith)
    · simpa [patU] using n2
    · exact Or.inl (by simp [patU]; linarith)
    · exact Or.inl (by simp [patU]; linarith)
    · exact Or.inl (by simp [patU]; linarith)
    · exact Or.inl (by simp [patU]; linarith)
    · exact Or.inl (by simp [patU]; linarith)
    · exact Or.inl (by simp [patU]; linarith)
  refine Gen.splitAny_of_lex3 F (by norm_num) rim6 rim6_inj patU rim6_patU R (-(x 0 - x 1)) 0 hfac
    0 4 (by decide) (by decide) (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) ?_
  intro i hi j hj hjc
  rcases rows6 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨1, Or.inl (by simp [rim6, inner_sub_left] at z2 ⊢; linarith), Or.inl (by show 0 < _ * 1 * det3 (x 5 - x 2) (x 2 - x 1) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [rim6, inner_sub_left] at z5 ⊢; linarith), Or.inl (by show 0 < _ * 1 * det3 (x 5 - x 2) (x 2 - x 1) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [rim6, inner_sub_left] at z5 ⊢; linarith), Or.inl (by show 0 < _ * 1 * det3 (x 3 - x 5) (x 2 - x 1) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [rim6, inner_sub_left] at z3 ⊢; linarith), Or.inl (by show 0 < _ * 1 * det3 (x 3 - x 5) (x 2 - x 1) R; linarith)⟩
  · refine ⟨1, Or.inl (by simp [rim6, inner_sub_left] at z3 ⊢; linarith), lex_cong g34 ?_ ?_ ?_⟩ <;>
      simp only [a80r0, a80r1, a80r2, a80r3, a80r4, a80r5, a80s0, a80s1, a80s2, a80s3, a80s4, a80s5, inner_sub_left, inner_zero_right, det3_z] <;> first | rfl | ring
  · exact ⟨-1, Or.inl (by simp [rim6, inner_sub_left] at z6 ⊢; linarith), Or.inl (by show 0 < _ * -1 * det3 (x 6 - x 4) (x 2 - x 1) R; linarith)⟩
  · exact ⟨-1, Or.inl (by simp [rim6, inner_sub_left] at z6 ⊢; linarith), Or.inl (by show 0 < _ * -1 * det3 (x 1 - x 6) (x 2 - x 1) R; linarith)⟩
  · exact ⟨-1, Or.inl (by simp [rim6, inner_sub_left] at z1 ⊢; linarith), Or.inl (by show 0 < _ * -1 * det3 (x 1 - x 6) (x 2 - x 1) R; linarith)⟩

/-! ## Stage 2 -/

theorem pure_ineqs {p q r G X i j k w : ℝ} (hp : 0 < p) (hr1 : r ≤ 1) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hpw : p * w = q + r - 1) (h1 : w * i < G) (h2 : G + i ≤ w * (X + i))
    (h3 : j < X + i) :
    i < w * X ∧ (1 - r) * (X + k) < q * X - p * i + (1 - r) * k ∧
      -((1 - r) * i) < p * G - q * i + (1 - r) * j ∧
      (1 - r) * (X + i + k - j) ≤
        (q * X - p * i + (1 - r) * k) - (p * G - q * i + (1 - r) * j) := by
  have hH : 0 ≤ 1 - r := by linarith
  have a : i < w * X := by nlinarith
  have e : p * w * X = (q - (1 - r)) * X := by rw [hpw]; ring
  refine ⟨a, ?_, ?_, ?_⟩
  · nlinarith [mul_lt_mul_of_pos_left a hp]
  · nlinarith [mul_lt_mul_of_pos_left h1 hp]
  · have := mul_le_mul_of_nonneg_left h2 hp.le
    nlinarith [mul_nonneg hH (show 0 ≤ X + i - j by linarith)]

/-! ## Ingredients from `CoreRestDomain` -/

theorem ingredients (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) :
    0 < Yf x 3 0 ∧ 0 ≤ Yf x 3 2 ∧ 0 < Gm x 1 1 ∧ 0 < Gm x 0 0 ∧ 0 ≤ -Gm x 0 1 ∧ 0 ≤ -Gm x 0 2 ∧
      0 ≤ -Gm x 1 2 ∧ Yf x 3 0 * omega3 x = Yf x 3 1 + Yf x 3 2 - 1 ∧
      omega3 x * (-Gm x 0 1) < Gm x 0 0 ∧ Gm x 0 0 + -Gm x 0 1 ≤ omega3 x * (Gm x 1 1 + -Gm x 0 1) ∧
      -Gm x 0 2 < Gm x 1 1 + -Gm x 0 1 ∧ -Gm x 0 1 < Gm x 2 2 + -Gm x 0 2 ∧
      1 < Yf x 3 0 + Yf x 3 1 := by
  have hO : OB1 x := hCR.1
  obtain ⟨g11, g00, g01, g02, g12⟩ := A46.a46_gram F hO
  have y := TailK1aClose.yf_obl F 3
  have hp : 0 < Yf x 3 0 := by rw [y.1]; exact p3_pos F
  have hr0 : 0 ≤ Yf x 3 2 := by
    rw [y.2.2]; exact ((M4.type24OfFac F).X6_pos (v := 3) (by decide)).le
  have hw : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have e3 : Yf x 3 0 * omega3 x = Yf x 3 1 + Yf x 3 2 - 1 := by
    rw [y.1, y.2.1, y.2.2]; linarith [(M4.type24OfFac F).eq3]
  have HR := Wire60.holeRows_of_qr hCR hq hr
  have h1 := A46.cap_second hCR hq hr (w := omega3 x) e3
  have h2 := HR.1
  have h3 := (A46b.gram_strict F hCR hq hr)
  have P := (A8.pkg2 hCR hr).2.2.1
  obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hO
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM.ne'
  rw [h012_eq F hM22] at P
  have hmu : 0 ≤ mu012 x := by
    rw [mu012_eq]
    apply div_nonneg _ hM.le
    nlinarith [mul_nonneg (show 0 ≤ Gm x 1 1 - Gm x 0 1 by linarith) (show 0 ≤ -Gm x 0 2 by linarith),
      mul_nonneg (show 0 ≤ Gm x 0 0 - Gm x 0 1 by linarith) (show 0 ≤ -Gm x 1 2 by linarith)]
  have := mul_nonneg hr0 hmu
  refine ⟨hp, hr0, g11, g00, by linarith, by linarith, by linarith, e3, h1, ?_, h3.1, h3.2, ?_⟩
  · nlinarith [h2]
  · linarith


theorem pure_53 {s t a d c f p r W : ℝ} (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hr : r = s * c + t * f)
    (hW : W = (1 - a) * f - (1 - d) * c) :
    (p - d) * (c - r) + (p - a) * (r - f) = (s + t - 1) * W := by subst hp hr hW; ring

theorem pure_eta {s t a d c f p r W xs : ℝ} (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hr : r = s * c + t * f)
    (hW : W = (1 - a) * f - (1 - d) * c) (hx : xs * (c - r) = f * (p - a)) :
    (xs - (1 - d)) * (c - r) = (1 - s) * W := by subst hp hr hW; linear_combination hx

theorem pure_pa {s t a d p : ℝ} (hp : p = 1 + s * (a - 1) + t * (d - 1)) :
    p - a = (1 - a) * (1 - s) - t * (1 - d) := by subst hp; ring

theorem pure_vBA {p q r w g X i j k : ℝ} (hp : 0 < p) (hq : q ≤ 1) (hi : 0 ≤ i) (hk : 0 ≤ k) (hw : 0 < w)
    (hpw : p * w = q + r - 1) (h1 : w * j < g) (h3 : j < X + i) :
    -p * (g + i) - (1 - q) * (X + i) + r * (j - k) < 0 := by
  have e : r = 1 - q + p * w := by linarith
  subst e
  nlinarith [mul_pos hp (show 0 < g - w * j + i + w * k by nlinarith [mul_nonneg hw.le hk]),
    mul_nonneg (sub_nonneg.2 hq) (show 0 ≤ X + i - j + k by linarith)]

/-- The reciprocal view `R* = N + η (B - A)`, `N = x5 - x0`, `η = x* - β`, `x* = f / z*`. -/
noncomputable def etaS (x : Fin 7 → ℝ³) : ℝ := oblX6 x 5 / A61.zstar x - (1 - oblX0 x 5)
noncomputable def Rst (x : Fin 7 → ℝ³) : ℝ³ := (x 5 - x 0) + etaS x • (x 2 - x 0)

theorem inner_Rst (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, Rst x⟫ = (F.f k (x 5) - F.f k (x 0)) + etaS x * (F.f k (x 2) - F.f k (x 0)) := by
  unfold Rst
  rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

theorem Rst_coord (F : S0xFac 9 s0x_S24 x) :
    Rst x = -(oblX6 x 5 / A61.zstar x) • (x 0 - x 1) + (oblX2 x 5 + etaS x) • (x 2 - x 1) +
      oblX6 x 5 • (x 6 - x 1) := by
  unfold Rst
  rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel,
    show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, coord_eq F 5]
  have h : etaS x = oblX6 x 5 / A61.zstar x - (1 - oblX0 x 5) := rfl
  match_scalars <;> (try rw [h]) <;> ring

theorem inner_vBA (A B C : ℝ³) (p q' r : ℝ) :
    ⟪p • A + q' • B + r • C, B - A⟫ = p * (⟪A, B⟫ - ⟪A, A⟫) + q' * (⟪B, B⟫ - ⟪A, B⟫) +
      r * (⟪B, C⟫ - ⟪A, C⟫) := by
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left]
  rw [real_inner_comm A B, real_inner_comm B C, real_inner_comm A C]; ring

theorem gm_in (x : Fin 7 → ℝ³) :
    Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ ∧ Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ ∧
    Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ ∧ Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ ∧
    Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ ∧ Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := by
  simp [Gm, frameGram]

/-- `z3 < z2` at `R*`: `P5 <= 0` and `(x3 - x2) . (x2 - x0) < 0`. -/
theorem z32_lt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hP5 : Res236K.P5 x ≤ 0) (hη : 0 < etaS x) :
    ⟪x 3 - x 2, Rst x⟫ < 0 := by
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3, -, -, h3a, h3b, -⟩ := ingredients F hCR hq hr
  have h1 := A46.cap_first hCR hq hr (w := omega3 x) e3
  have hw : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have y := TailK1aClose.yf_obl F 3
  obtain ⟨c00, c01, c02, c11, c12, c22⟩ := gm_in x
  have cm1 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
  have cm2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
  have cm3 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  have hv : x 3 - x 2 = oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 - 1) • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, coord_eq F 3]; module
  have hb : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have key : ⟪x 3 - x 2, x 2 - x 0⟫ < 0 := by
    have P := pure_vBA (p := oblX0 x 3) (q := oblX2 x 3) (r := oblX6 x 3) (w := omega3 x)
      (g := Gm x 0 0) (X := Gm x 1 1) (i := -Gm x 0 1) (j := -Gm x 0 2) (k := -Gm x 1 2)
      (by rw [← y.1]; exact hp) (by rw [← y.2.1]; exact hq) i0 k0 hw (by rw [← y.1, ← y.2.1, ← y.2.2]; exact e3)
      h1 h3a
    have eq : ⟪x 3 - x 2, x 2 - x 0⟫ = oblX0 x 3 * (⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 0 - x 1⟫) +
        (oblX2 x 3 - 1) * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) +
        oblX6 x 3 * (⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫) := by
      rw [hv, hb, inner_vBA]
    rw [c00, c01, c02, c11, c12] at P
    rw [eq]
    nlinarith [P]
  have e : ⟪x 3 - x 2, Rst x⟫ = Res236K.P5 x + etaS x * ⟪x 3 - x 2, x 2 - x 0⟫ := by
    unfold Rst Res236K.P5; rw [inner_add_right, real_inner_smul_right, real_inner_comm]
  rw [e]; nlinarith [mul_pos hη (neg_pos.2 key)]

/-! ## The reciprocal split -/

set_option maxHeartbeats 800000 in
theorem recipSplit (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hJ : 0 ≤ A59.J8 F) (hP5 : Res236K.P5 x ≤ 0)
    (hs1 : s < 1) (ha : oblX0 x 4 < 1) (hd : 1 ≤ oblX0 x 5)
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
    linarith only [hp, mul_pos (sub_pos.2 ha) (sub_pos.2 hs1), mul_nonneg ht.le (sub_nonneg.2 hd)]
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
  have hW : 0 < (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4 := by
    linarith only [mul_pos (sub_pos.2 ha) f0, mul_nonneg (sub_nonneg.2 hd) c0.le]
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

end Minimality.A81
