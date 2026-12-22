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
      simp only [a80r0, a80r3, a80s0, a80s3, det3_z] <;> ring
  · exact ⟨-1, Or.inl (by simp [rim6, inner_sub_left] at z6 ⊢; linarith), Or.inl (by show 0 < _ * -1 * det3 (x 6 - x 4) (x 2 - x 1) R; linarith)⟩
  · exact ⟨-1, Or.inl (by simp [rim6, inner_sub_left] at z6 ⊢; linarith), Or.inl (by show 0 < _ * -1 * det3 (x 1 - x 6) (x 2 - x 1) R; linarith)⟩
  · exact ⟨-1, Or.inl (by simp [rim6, inner_sub_left] at z1 ⊢; linarith), Or.inl (by show 0 < _ * -1 * det3 (x 1 - x 6) (x 2 - x 1) R; linarith)⟩

/-! ## Stage 2 -/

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

/-! ## The reciprocal split -/

end Minimality.A81
