module

public import Minimality.Type24OffOB1K0FaceChordR4

/-!
# Type24OffOB1K0FaceChordR4b

K0 regime R4 face-chord letter k0fcR4_L1: facet 1, rim (0 5 3 6), chord 6-0, w = x3, view (x6 - x0) + m (x1 - x0); stratum s = 1, DK = 0. Closed-form window hypotheses; extra ties d0 = d3, d5 = d6 are explicit.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.T24.K0fc


namespace Minimality.T24.K0fc

attribute [local simp] k0fc_z4m k0fc_z5m k0fc_z4a k0fc_z4b k0fc_z4c k0fc_z4d k0fc_z4e k0fc_z4f k0fc_z4g k0fc_z4h

/-- Coefficients of the view `u = (x6 - x0) + m (x1 - x0)` in the frame `e0 e3 e6`. -/
def k0r4m_U0 (a1 m : ℝ) : ℝ := -1 + m * (a1 - 1)
def k0r4m_U1 (b1 m : ℝ) : ℝ := m * b1
def k0r4m_U2 (c1 m : ℝ) : ℝ := 1 + c1 * m

/-- Depth increments (over the depth of `x 4`) at the rim vertices 0, 5, 3, 6. -/
def k0r4m_d0 (A a1 m : ℝ) : ℝ := A * (-1 + m * (a1 - 1))
def k0r4m_d5 (A B a1 b1 p q m : ℝ) : ℝ := A * p * (-1 + m * (a1 - 1)) + B * q * b1 * m
def k0r4m_d3 (B b1 m : ℝ) : ℝ := B * b1 * m
def k0r4m_d6 (C c1 m : ℝ) : ℝ := C * (1 + c1 * m)

theorem k0r4m_det_u (e0 e3 e6 : ℝ³) (A1 B1 C1 A2 B2 C2 U0 U1 U2 : ℝ) :
    det3 (A1 • e0 + B1 • e3 + C1 • e6) (A2 • e0 + B2 • e3 + C2 • e6) (U0 • e0 + U1 • e3 + U2 • e6) =
      det3 e0 e3 e6 * ((A1 * B2 - B1 * A2) * U2 - (A1 * C2 - C1 * A2) * U1
        + (B1 * C2 - C1 * B2) * U0) := by
  simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem k0r4m_tri_pos {x : Fin 7 → ℝ³} (cA cB cC : Fin 7 → ℝ)
    (hv : ∀ i, x i - x 4 = cA i • (x 0 - x 4) + cB i • (x 3 - x 4) + cC i • (x 6 - x 4))
    (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0) (U0 U1 U2 : ℝ) (u : ℝ³)
    (hu : u = U0 • (x 0 - x 4) + U1 • (x 3 - x 4) + U2 • (x 6 - x 4)) (p q s : Fin 7)
    (h : 0 < -(((cA q - cA p) * (cB s - cB p) - (cB q - cB p) * (cA s - cA p)) * U2
        - ((cA q - cA p) * (cC s - cC p) - (cC q - cC p) * (cA s - cA p)) * U1
        + ((cB q - cB p) * (cC s - cC p) - (cC q - cC p) * (cB s - cB p)) * U0)) :
    0 < -det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * det3 (x q - x p) (x s - x p) u := by
  have key : ∀ q p : Fin 7, x q - x p = (cA q - cA p) • (x 0 - x 4) + (cB q - cB p) • (x 3 - x 4)
      + (cC q - cC p) • (x 6 - x 4) := by
    intro q p
    rw [show x q - x p = (x q - x 4) - (x p - x 4) by abel, hv q, hv p]
    module
  rw [key q p, key s p, hu, k0r4m_det_u]
  have hD2 : 0 < det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) :=
    mul_self_pos.mpr hD
  have := mul_pos hD2 h
  linarith

theorem k0r4m_depth {x : Fin 7 → ℝ³} (cA cB cC : Fin 7 → ℝ)
    (hv : ∀ i, x i - x 4 = cA i • (x 0 - x 4) + cB i • (x 3 - x 4) + cC i • (x 6 - x 4))
    (h3 : K0Orth3 x) (U0 U1 U2 : ℝ) (u : ℝ³)
    (hu : u = U0 • (x 0 - x 4) + U1 • (x 3 - x 4) + U2 • (x 6 - x 4)) (q : Fin 7) :
    ⟪x q, u⟫ = ⟪x 4, u⟫ + ⟪x 0 - x 4, x 0 - x 4⟫ * cA q * U0 + ⟪x 3 - x 4, x 3 - x 4⟫ * cB q * U1
      + ⟪x 6 - x 4, x 6 - x 4⟫ * cC q * U2 := by
  obtain ⟨h03, h06, h36⟩ := h3
  have h30 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h03
  have h60 : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h06
  have h63 : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h36
  have e1 : ⟪x q, u⟫ = ⟪x 4, u⟫ + ⟪x q - x 4, u⟫ := by
    rw [← inner_add_left]; congr 1; abel
  rw [e1, hv q, hu]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h03, h06,
    h36, h30, h60, h63]
  ring

/-- `det * <N, (e0 - e6) x (e3 - e6)>` in the orthogonal frame. -/
theorem k0r4m_hoff_expand (N e0 e3 e6 : ℝ³) (h03 : ⟪e0, e3⟫ = 0) (h06 : ⟪e0, e6⟫ = 0)
    (h36 : ⟪e3, e6⟫ = 0) :
    det3 e0 e3 e6 * ⟪N, cross (e0 - e6) (e3 - e6)⟫ =
      ⟪N, e0⟫ * (⟪e3, e3⟫ * ⟪e6, e6⟫) + ⟪N, e3⟫ * (⟪e0, e0⟫ * ⟪e6, e6⟫)
        + ⟪N, e6⟫ * (⟪e0, e0⟫ * ⟪e3, e3⟫) := by
  rw [k0fc_sum_expand]
  have h30 : ⟪e3, e0⟫ = 0 := by rw [real_inner_comm]; exact h03
  have h60 : ⟪e6, e0⟫ = 0 := by rw [real_inner_comm]; exact h06
  have h63 : ⟪e6, e3⟫ = 0 := by rw [real_inner_comm]; exact h36
  rw [k0fc_lagrange, k0fc_lagrange, k0fc_lagrange]
  simp only [inner_sub_right, h03, h06, h36, h30, h60, h63]
  ring

/-- Facet-1 sign: for a vertex off facet 1 with frame coordinates `(A, B, C)`. -/
theorem k0r4m_K {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {a1 b1 c1 A B C : ℝ} {v : Fin 7}
    (h1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hv : x v - x 4 = A • (x 0 - x 4) + B • (x 3 - x 4) + C • (x 6 - x 4))
    (hb1 : 0 < b1) (hvS : v ∉ s0x_S24 1) :
    b1 * (A + C - 1) - B * (a1 + c1 - 1) < 0 := by
  have l1 := k0fc_f_lin F 1 1 a1 b1 c1 h1
  have lv := k0fc_f_lin F 1 v A B C hv
  rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at l1
  rw [F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at lv
  have h4 := F.neg 1 4 (by decide)
  have hn := F.neg 1 v hvS
  have e : b1 * F.f 1 (x v) = -F.f 1 (x 4) * (b1 * (A + C - 1) - B * (a1 + c1 - 1)) := by
    linear_combination b1 * lv - B * l1
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg (neg_nonneg.mpr h4.le) hc, mul_pos hb1 (neg_pos.mpr hn)]

theorem k0r4m_cases1 : ∀ q' : Fin 7, q' ∉ s0x_S24 1 → (∀ j, q' ≠ k0r4l_rim j) → q' = 2 ∨ q' = 4 := by
  decide

theorem k0r4m_cases1m : ∀ q' : Fin 7, q' ∈ s0x_S24 1 → (∀ j, q' ≠ k0r4l_rim j) → q' = 1 := by
  decide

theorem k0r4m_su4 (z0 z1 z2 z3 : ℝ) (h01 : z0 ≠ z1) (h12 : z1 ≠ z2) (h23 : z2 ≠ z3) (h30 : z3 ≠ z0)
    (hA1 : ¬ (max z0 z2 < min z1 z3)) (hA2 : ¬ (max z1 z3 < min z0 z2)) :
    StrictUnimodal (k0fc_v4 z0 z1 z2 z3) := by
  refine ⟨?_, ?_⟩
  · intro i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl
    · simpa using h01
    · simpa using h12
    · simpa using h23
    · simpa using h30
  · rw [max_lt_iff, lt_min_iff, lt_min_iff] at hA1
    rw [max_lt_iff, lt_min_iff, lt_min_iff] at hA2
    rw [Finset.card_eq_one]
    rcases lt_or_gt_of_ne h01 with a | a <;> rcases lt_or_gt_of_ne h12 with b | b <;>
      rcases lt_or_gt_of_ne h23 with c | c <;> rcases lt_or_gt_of_ne h30 with d | d <;>
      first
      | (exfalso; first | exact hA1 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
                        | exact hA2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
      | (refine ⟨0, ?_⟩
         ext i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) <;> first | (constructor <;> linarith) | (intros; linarith))
      | (refine ⟨1, ?_⟩
         ext i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) <;> first | (constructor <;> linarith) | (intros; linarith))
      | (refine ⟨2, ?_⟩
         ext i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) <;> first | (constructor <;> linarith) | (intros; linarith))
      | (refine ⟨3, ?_⟩
         ext i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) <;> first | (constructor <;> linarith) | (intros; linarith))

set_option maxHeartbeats 1000000 in
theorem k0fcR4_L1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x)
    {a1 b1 c1 a2 b2 g p q m : ℝ}
    (h1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (h2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (h5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hm1 : m < -1) (hc1 : 1 + c1 * m < 0) (h436 : 0 < 1 + (1 - a1) * m)
    (hC536 : 0 < 1 - p - q - ((1 - q) * (a1 - 1) + p * (b1 + c1)) * m)
    (h205 : 0 < q * (a2 + g - 1) - (p - 1) * b2 +
      (-q * (a1 - 1) * g + (p - 1) * b1 * g + c1 * (q * (a2 - 1) - (p - 1) * b2)) * m)
    (h253 : 0 < (1 - q) * (a2 + g) + p * (b2 - 1) +
      (-(1 - q) * (a1 - 1) * g - p * b1 * g + c1 * ((1 - q) * a2 + p * b2 - p)) * m)
    (h236 : 0 < 1 - a2 - b2 - g + ((b2 + g - 1) * (a1 - 1) - a2 * (b1 + c1)) * m)
    (hfar : q * (a1 + c1 - 1) - (p - 1) * b1 < a1 + b1 + c1 - 1)
    (hoff : b1 * (1 / ⟪x 0 - x 4, x 0 - x 4⟫ + 1 / ⟪x 6 - x 4, x 6 - x 4⟫) ≠
      (a1 + c1 - 1) / ⟪x 3 - x 4, x 3 - x 4⟫)
    (hD05 : k0r4m_d0 ⟪x 0 - x 4, x 0 - x 4⟫ a1 m ≠
      k0r4m_d5 ⟪x 0 - x 4, x 0 - x 4⟫ ⟪x 3 - x 4, x 3 - x 4⟫ a1 b1 p q m)
    (hD53 : k0r4m_d5 ⟪x 0 - x 4, x 0 - x 4⟫ ⟪x 3 - x 4, x 3 - x 4⟫ a1 b1 p q m ≠
      k0r4m_d3 ⟪x 3 - x 4, x 3 - x 4⟫ b1 m)
    (hD36 : k0r4m_d3 ⟪x 3 - x 4, x 3 - x 4⟫ b1 m ≠ k0r4m_d6 ⟪x 6 - x 4, x 6 - x 4⟫ c1 m)
    (hD60 : k0r4m_d6 ⟪x 6 - x 4, x 6 - x 4⟫ c1 m ≠ k0r4m_d0 ⟪x 0 - x 4, x 0 - x 4⟫ a1 m)
    (hD03 : k0r4m_d0 ⟪x 0 - x 4, x 0 - x 4⟫ a1 m ≠ k0r4m_d3 ⟪x 3 - x 4, x 3 - x 4⟫ b1 m)
    (hD56 : k0r4m_d5 ⟪x 0 - x 4, x 0 - x 4⟫ ⟪x 3 - x 4, x 3 - x 4⟫ a1 b1 p q m ≠
      k0r4m_d6 ⟪x 6 - x 4, x 6 - x 4⟫ c1 m)
    (hAlt1 : ¬ (max (k0r4m_d0 ⟪x 0 - x 4, x 0 - x 4⟫ a1 m) (k0r4m_d3 ⟪x 3 - x 4, x 3 - x 4⟫ b1 m) <
      min (k0r4m_d5 ⟪x 0 - x 4, x 0 - x 4⟫ ⟪x 3 - x 4, x 3 - x 4⟫ a1 b1 p q m)
        (k0r4m_d6 ⟪x 6 - x 4, x 6 - x 4⟫ c1 m)))
    (hAlt2 : ¬ (max (k0r4m_d5 ⟪x 0 - x 4, x 0 - x 4⟫ ⟪x 3 - x 4, x 3 - x 4⟫ a1 b1 p q m)
        (k0r4m_d6 ⟪x 6 - x 4, x 6 - x 4⟫ c1 m) <
      min (k0r4m_d0 ⟪x 0 - x 4, x 0 - x 4⟫ a1 m) (k0r4m_d3 ⟪x 3 - x 4, x 3 - x 4⟫ b1 m))) :
    Gen.AnyFaceChord F := by
  refine ⟨1, ?_⟩
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  have hγ := k0fc_pos_inner (sub_ne_zero.mpr (k0fc_ne_of_facet F 1 6 4 (by decide) (by decide)))
  have h3' := h3
  obtain ⟨h03, h06, h36⟩ := h3
  have hv := k0fc_hv_all (x := x) a1 b1 c1 a2 b2 g p q h1 h2 h5
  have hx5' : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [h5]; simp
  have hx3' : x 3 - x 4 = (0 : ℝ) • (x 0 - x 4) + (1 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    simp
  have hx4' : x 4 - x 4 = (0 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    simp
  have hb1 := k0fc_coefB F 1 a1 b1 c1 h1 (by decide)
  have hp := k0fc_coefA F 5 p q 0 hx5' (by decide)
  have hq0 := k0fc_coefB F 5 p q 0 hx5' (by decide)
  have hpq : 1 < p + q := by
    have := k0fc_f_lin F 6 5 p q 0 hx5'
    rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at this
    have ha := F.neg 6 4 (by decide)
    have hb := F.neg 6 0 (by decide)
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.mpr ha.le) (sub_nonneg.mpr hc), mul_pos hp (neg_pos.mpr hb)]
  have hmneg : m < 0 := by linarith
  have K2 := k0r4m_K F h1 h2 hb1 (by decide : (2 : Fin 7) ∉ s0x_S24 1)
  have K3 := k0r4m_K F h1 hx3' hb1 (by decide : (3 : Fin 7) ∉ s0x_S24 1)
  have K4 := k0r4m_K F h1 hx4' hb1 (by decide : (4 : Fin 7) ∉ s0x_S24 1)
  have K5 := k0r4m_K F h1 hx5' hb1 (by decide : (5 : Fin 7) ∉ s0x_S24 1)
  have P2 := mul_pos_of_neg_of_neg K2 hmneg
  have P3 := mul_pos_of_neg_of_neg K3 hmneg
  have P4 := mul_pos_of_neg_of_neg K4 hmneg
  have P5 := mul_pos_of_neg_of_neg K5 hmneg
  have Pa := mul_pos_of_neg_of_neg (show 1 - p - q < 0 by linarith) hc1
  have Pq := mul_pos_of_neg_of_neg (show -q < 0 by linarith) hc1
  have Pp := mul_pos_of_neg_of_neg (show -p < 0 by linarith) hc1
  -- facet-1 values
  have hφ4 := F.neg 1 4 (by decide)
  have hφ3 := F.neg 1 3 (by decide)
  have l1 := k0fc_f_lin F 1 1 a1 b1 c1 h1
  have l5 := k0fc_f_lin F 1 5 p q 0 hx5'
  rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at l1
  rw [F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at l5
  have hN0 : ⟪F.N 1, x 0 - x 4⟫ = -F.f 1 (x 4) := by
    rw [F.inner_sub, F.zero 1 0 (by decide)]; ring
  have hN6 : ⟪F.N 1, x 6 - x 4⟫ = -F.f 1 (x 4) := by
    rw [F.inner_sub, F.zero 1 6 (by decide)]; ring
  have hN3 : ⟪F.N 1, x 3 - x 4⟫ = F.f 1 (x 3) - F.f 1 (x 4) := F.inner_sub 1 3 4
  set A := ⟪x 0 - x 4, x 0 - x 4⟫ with hAd
  set B := ⟪x 3 - x 4, x 3 - x 4⟫ with hBd
  set C := ⟪x 6 - x 4, x 6 - x 4⟫ with hCd
  obtain ⟨u, hu⟩ : ∃ u : ℝ³, u = (x 6 - x 0) + m • (x 1 - x 0) := ⟨_, rfl⟩
  have hu' : u = k0r4m_U0 a1 m • (x 0 - x 4) + k0r4m_U1 b1 m • (x 3 - x 4)
      + k0r4m_U2 c1 m • (x 6 - x 4) := by
    rw [hu, show x 6 - x 0 = (x 6 - x 4) - (x 0 - x 4) by abel,
      show x 1 - x 0 = (x 1 - x 4) - (x 0 - x 4) by abel, h1]
    simp only [k0r4m_U0, k0r4m_U1, k0r4m_U2]; module
  obtain ⟨c, hc⟩ : ∃ c, c = ⟪x 4, u⟫ := ⟨_, rfl⟩
  have dq : ∀ w : Fin 7, ⟪x w, u⟫ = c + A * k0fc_cA a1 a2 p w * k0r4m_U0 a1 m
      + B * k0fc_cB b1 b2 q w * k0r4m_U1 b1 m + C * k0fc_cC c1 g w * k0r4m_U2 c1 m := by
    intro w
    rw [hc]; exact k0r4m_depth _ _ _ hv h3' _ _ _ u hu' w
  have d0 : ⟪x 0, u⟫ = c + k0r4m_d0 A a1 m := by
    simp [dq 0, k0fc_cA, k0fc_cB, k0fc_cC, k0r4m_d0, k0r4m_U0]
  have d1 : ⟪x 5, u⟫ = c + k0r4m_d5 A B a1 b1 p q m := by
    rw [dq 5]; simp only [k0fc_cA, k0fc_cB, k0fc_cC, k0r4m_d5, k0r4m_U0, k0r4m_U1]
    simp; ring
  have d2 : ⟪x 3, u⟫ = c + k0r4m_d3 B b1 m := by
    rw [dq 3]; simp only [k0fc_cA, k0fc_cB, k0fc_cC, k0r4m_d3, k0r4m_U1]
    simp; ring
  have d3 : ⟪x 6, u⟫ = c + k0r4m_d6 C c1 m := by
    rw [dq 6]; simp only [k0fc_cA, k0fc_cB, k0fc_cC, k0r4m_d6, k0r4m_U2]
    simp
  have key : ∀ P Q R : Fin 7,
      0 < -(((k0fc_cA a1 a2 p Q - k0fc_cA a1 a2 p P) * (k0fc_cB b1 b2 q R - k0fc_cB b1 b2 q P)
            - (k0fc_cB b1 b2 q Q - k0fc_cB b1 b2 q P) * (k0fc_cA a1 a2 p R - k0fc_cA a1 a2 p P))
              * k0r4m_U2 c1 m
        - ((k0fc_cA a1 a2 p Q - k0fc_cA a1 a2 p P) * (k0fc_cC c1 g R - k0fc_cC c1 g P)
            - (k0fc_cC c1 g Q - k0fc_cC c1 g P) * (k0fc_cA a1 a2 p R - k0fc_cA a1 a2 p P))
              * k0r4m_U1 b1 m
        + ((k0fc_cB b1 b2 q Q - k0fc_cB b1 b2 q P) * (k0fc_cC c1 g R - k0fc_cC c1 g P)
            - (k0fc_cC c1 g Q - k0fc_cC c1 g P) * (k0fc_cB b1 b2 q R - k0fc_cB b1 b2 q P))
              * k0r4m_U0 a1 m) →
      0 < -det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * det3 (x Q - x P) (x R - x P) u := by
    intro P Q R h
    exact k0r4m_tri_pos _ _ _ hv hD _ _ _ u hu' P Q R h
  have hfun : (fun i => ⟪x (k0r4l_rim i), u⟫) = k0fc_v4 (⟪x 0, u⟫) (⟪x 5, u⟫) (⟪x 3, u⟫) (⟪x 6, u⟫) := by
    funext i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> rfl
  have hn01 : c + k0r4m_d0 A a1 m ≠ c + k0r4m_d5 A B a1 b1 p q m := fun e => hD05 (by linarith)
  have hn12 : c + k0r4m_d5 A B a1 b1 p q m ≠ c + k0r4m_d3 B b1 m := fun e => hD53 (by linarith)
  have hn23 : c + k0r4m_d3 B b1 m ≠ c + k0r4m_d6 C c1 m := fun e => hD36 (by linarith)
  have hn30 : c + k0r4m_d6 C c1 m ≠ c + k0r4m_d0 A a1 m := fun e => hD60 (by linarith)
  have hn02 : c + k0r4m_d0 A a1 m ≠ c + k0r4m_d3 B b1 m := fun e => hD03 (by linarith)
  have hn13 : c + k0r4m_d5 A B a1 b1 p q m ≠ c + k0r4m_d6 C c1 m := fun e => hD56 (by linarith)
  refine ⟨u, 4, inferInstance, k0r4l_rim, 3, 2, -det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4), ?_, by decide,
    by decide, by decide, neg_ne_zero.mpr hD, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · rw [hu, inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 1 6 (by decide), F.zero 1 0 (by decide), F.zero 1 1 (by decide)]; simp
  · intro i j h1' h2'
    rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> rcases k0fc_zcases4 j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl h1'
      | exact absurd (by decide) h2'
      | (refine key _ _ _ ?_
         simp [k0r4l_rim, k0fc_cA, k0fc_cB, k0fc_cC, k0r4m_U0, k0r4m_U1, k0r4m_U2]
         first | linarith | nlinarith)
  · intro q' hqS hqr i
    have h12 : q' = 2 ∨ q' = 4 := k0r4m_cases1 q' hqS hqr
    rcases h12 with rfl | rfl <;>
      rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;>
      (refine key _ _ _ ?_
       simp [k0r4l_rim, k0fc_cA, k0fc_cB, k0fc_cC, k0r4m_U0, k0r4m_U1, k0r4m_U2]
       linarith)
  · intro q' hqS hqr
    have h4 : q' = 1 := k0r4m_cases1m q' hqS hqr
    subst h4
    have e3 : k0r4l_rim 3 = 6 := by decide
    have e4 : k0r4l_rim (3 + 1) = 0 := by decide
    rw [e3, e4]
    have hm0 : m ≠ 0 := hmneg.ne
    have hneg : 1 / m < 0 := by rw [one_div]; exact inv_lt_zero.mpr hmneg
    refine ⟨1 + 1 / m, 1 / m, ?_, by linarith, one_div_ne_zero hm0, ?_⟩
    · have e : 1 + 1 / m = (m + 1) / m := by field_simp
      rw [e]; exact div_pos_of_neg_of_neg (by linarith) hmneg
    · rw [hu]; ext i; simp; field_simp; ring
  · rw [hfun, d0, d1, d2, d3]
    exact k0fc_inj4 _ _ _ _ hn01 hn02 (fun e => hn30 e.symm) hn12 hn13 hn23
  · left
    show StrictUnimodal (fun i => ⟪x (k0r4l_rim i), u⟫)
    rw [hfun, d0, d1, d2, d3]
    refine k0r4m_su4 _ _ _ _ hn01 hn12 hn23 hn30 ?_ ?_
    · intro h; apply hAlt1
      simp only [max_lt_iff, lt_min_iff] at h ⊢; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
    · intro h; apply hAlt2
      simp only [max_lt_iff, lt_min_iff] at h ⊢; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
  · intro m' hmw hmS
    rcases k0fc_zcases4 m' with rfl | rfl | rfl | rfl
    · exact absurd (by decide) hmS
    · show F.f 1 (x 3) < F.f 1 (x 5)
      have hφ3eq : b1 * F.f 1 (x 3) = F.f 1 (x 4) * (a1 + b1 + c1 - 1) := by
        linear_combination (-1) * l1
      have hf5 : F.f 1 (x 5) = F.f 1 (x 4) * (1 - p - q) + q * F.f 1 (x 3) := by linarith [l5]
      have X : 0 < (a1 + b1 + c1 - 1) * (1 - q) - b1 * (1 - p - q) := by linarith
      have e : b1 * (F.f 1 (x 3) - F.f 1 (x 5)) =
          F.f 1 (x 4) * ((a1 + b1 + c1 - 1) * (1 - q) - b1 * (1 - p - q)) := by
        rw [hf5]; linear_combination (1 - q) * hφ3eq
      have hneg := mul_neg_of_neg_of_pos hφ4 X
      by_contra hh; push Not at hh
      nlinarith [mul_nonneg hb1.le (sub_nonneg.mpr hh)]
    · exact absurd rfl hmw
    · exact absurd (by decide) hmS
  · left
    show ⟪F.N 1, cross (x (k0r4l_rim (3 + 1)) - x (k0r4l_rim 3)) (x (k0r4l_rim 2) - x (k0r4l_rim 3))⟫ ≠ 0
    have e3 : k0r4l_rim 3 = 6 := by decide
    have e4 : k0r4l_rim (3 + 1) = 0 := by decide
    have e2 : k0r4l_rim 2 = 3 := by decide
    rw [e3, e4, e2]
    have ea : x 0 - x 6 = (x 0 - x 4) - (x 6 - x 4) := by abel
    have eb : x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) := by abel
    rw [ea, eb]
    intro hX
    have hE := k0r4m_hoff_expand (F.N 1) _ _ _ h03 h06 h36
    rw [hX, mul_zero, hN0, hN3, hN6] at hE
    have hφ3eq : b1 * F.f 1 (x 3) = F.f 1 (x 4) * (a1 + b1 + c1 - 1) := by
      linear_combination (-1) * l1
    have E2 : F.f 1 (x 4) * ((a1 + c1 - 1) * A * C - b1 * B * (A + C)) = 0 := by
      linear_combination (-b1) * hE - (A * C) * hφ3eq
    have E3 : (a1 + c1 - 1) * A * C - b1 * B * (A + C) = 0 := by
      rcases mul_eq_zero.mp E2 with h | h
      · exact absurd h hφ4.ne
      · exact h
    apply hoff
    field_simp
    linarith

end Minimality.T24.K0fc
