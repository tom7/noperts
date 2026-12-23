module

public import Minimality.Type24OffOB1K0FaceChord4

/-!
# Type24OffOB1K0FaceChordR4

K0 regime R4 free-view face-chord letter k0fcR4_L4: facet 4, view u = e6 + m e0, rim (0 5 3 6), chord 6-0, w = x3; metric-free except two tie points and the depth hypothesis hU. Window hypotheses E05/E53/E36 are the closed-form bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.T24.K0fc

namespace Minimality.T24.K0fc

attribute [local simp] k0fc_z4m k0fc_z5m k0fc_z4a k0fc_z4b k0fc_z4c k0fc_z4d k0fc_z4e k0fc_z4f k0fc_z4g k0fc_z4h

private theorem k0r4l_detU_coord (e0 e3 e6 : ℝ³) (m A1 B1 C1 A2 B2 C2 : ℝ) :
    det3 (A1 • e0 + B1 • e3 + C1 • e6) (A2 • e0 + B2 • e3 + C2 • e6) (e6 + m • e0) =
      det3 e0 e3 e6 * ((A1 * B2 - B1 * A2) + m * (B1 * C2 - B2 * C1)) := by
  simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private theorem k0r4l_tri_det {x : Fin 7 → ℝ³} (cA cB cC : Fin 7 → ℝ)
    (hv : ∀ i, x i - x 4 = cA i • (x 0 - x 4) + cB i • (x 3 - x 4) + cC i • (x 6 - x 4))
    (m : ℝ) (p q s : Fin 7) :
    det3 (x q - x p) (x s - x p) ((x 6 - x 4) + m • (x 0 - x 4)) =
      det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) *
        (((cA q - cA p) * (cB s - cB p) - (cB q - cB p) * (cA s - cA p)) +
          m * ((cB q - cB p) * (cC s - cC p) - (cB s - cB p) * (cC q - cC p))) := by
  have key : ∀ q p : Fin 7, x q - x p = (cA q - cA p) • (x 0 - x 4) + (cB q - cB p) • (x 3 - x 4)
      + (cC q - cC p) • (x 6 - x 4) := by
    intro q p
    rw [show x q - x p = (x q - x 4) - (x p - x 4) by abel, hv q, hv p]
    module
  rw [key q p, key s p, k0r4l_detU_coord]

private theorem k0r4l_tri_pos {x : Fin 7 → ℝ³} (cA cB cC : Fin 7 → ℝ)
    (hv : ∀ i, x i - x 4 = cA i • (x 0 - x 4) + cB i • (x 3 - x 4) + cC i • (x 6 - x 4))
    (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0) (m : ℝ) (p q s : Fin 7)
    (h : 0 < ((cA q - cA p) * (cB s - cB p) - (cB q - cB p) * (cA s - cA p)) +
          m * ((cB q - cB p) * (cC s - cC p) - (cB s - cB p) * (cC q - cC p))) :
    0 < det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) *
      det3 (x q - x p) (x s - x p) ((x 6 - x 4) + m • (x 0 - x 4)) := by
  rw [k0r4l_tri_det cA cB cC hv]
  have hD2 : 0 < det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) :=
    mul_self_pos.mpr hD
  have := mul_pos hD2 h
  linarith

private theorem k0r4l_depth {x : Fin 7 → ℝ³} (cA cB cC : Fin 7 → ℝ)
    (hv : ∀ i, x i - x 4 = cA i • (x 0 - x 4) + cB i • (x 3 - x 4) + cC i • (x 6 - x 4))
    (h3 : K0Orth3 x) (m : ℝ) (q : Fin 7) :
    ⟪x q, (x 6 - x 4) + m • (x 0 - x 4)⟫ =
      ⟪x 4, (x 6 - x 4) + m • (x 0 - x 4)⟫ + ⟪x 6 - x 4, x 6 - x 4⟫ * cC q
        + m * ⟪x 0 - x 4, x 0 - x 4⟫ * cA q := by
  obtain ⟨h03, h06, h36⟩ := h3
  have h30 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h03
  have h60 : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h06
  have h63 : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h36
  have e1 : ⟪x q, (x 6 - x 4) + m • (x 0 - x 4)⟫
      = ⟪x 4, (x 6 - x 4) + m • (x 0 - x 4)⟫ + ⟪x q - x 4, (x 6 - x 4) + m • (x 0 - x 4)⟫ := by
    rw [← inner_add_left]; congr 1; abel
  rw [e1, hv q]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h06,
    h36, h30, h60]
  ring

private theorem k0r4l_hoff (N e0 e3 e6 : ℝ³) (h03 : ⟪e0, e3⟫ = 0) (h06 : ⟪e0, e6⟫ = 0) (h36 : ⟪e3, e6⟫ = 0)
    (hN0 : ⟪N, e0⟫ = 0) (hN6 : ⟪N, e6⟫ = 0) (hN3 : ⟪N, e3⟫ ≠ 0)
    (hα : ⟪e0, e0⟫ ≠ 0) (hγ : ⟪e6, e6⟫ ≠ 0) :
    ⟪N, cross (e0 - e6) (e3 - e6)⟫ ≠ 0 := by
  intro h0
  have h := k0fc_sum_expand N (cross (e0 - e6) (e3 - e6)) e0 e3 e6
  rw [h0, mul_zero, hN0, hN6, zero_mul, zero_mul, zero_add, add_zero] at h
  rw [k0fc_lagrange] at h
  have h30 : ⟪e3, e0⟫ = 0 := by rw [real_inner_comm]; exact h03
  have h60 : ⟪e6, e0⟫ = 0 := by rw [real_inner_comm]; exact h06
  have h63 : ⟪e6, e3⟫ = 0 := by rw [real_inner_comm]; exact h36
  simp only [inner_sub_right, h03, h06, h60,
    h63] at h
  have : ⟪N, e3⟫ * (⟪e0, e0⟫ * ⟪e6, e6⟫) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hN3 h1
  · exact mul_ne_zero hα hγ h1

def k0r4l_rim : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

private theorem k0r4l_su4 (z0 z1 z2 z3 : ℝ) (h21 : z2 < z1) (h23 : z2 < z3) (h01 : z0 ≠ z1)
    (h03 : z0 ≠ z3) (hU : z0 < z3 → z1 < z0) : StrictUnimodal (k0fc_v4 z0 z1 z2 z3) := by
  refine ⟨?_, ?_⟩
  · intro i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl
    · simpa using h01
    · simpa using h21.ne'
    · simpa using h23.ne
    · simpa using h03.symm
  · rw [Finset.card_eq_one]
    rcases lt_or_gt_of_ne h03 with h | h
    · have h1 := hU h
      refine ⟨3, ?_⟩
      ext i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) <;> first | (constructor <;> linarith) | (intros; linarith)
    · rcases lt_or_gt_of_ne h01 with h1 | h1
      · refine ⟨1, ?_⟩
        ext i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) <;> first | (constructor <;> linarith) | (intros; linarith)
      · refine ⟨0, ?_⟩
        ext i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) <;> first | (constructor <;> linarith) | (intros; linarith)

private theorem k0r4l_cases4 : ∀ q' : Fin 7, q' ∈ s0x_S24 4 → (∀ j, q' ≠ k0r4l_rim j) → q' = 4 := by
  decide

private theorem k0r4l_cases : ∀ q' : Fin 7, q' ∉ s0x_S24 4 → (∀ j, q' ≠ k0r4l_rim j) → q' = 1 ∨ q' = 2 := by
  decide

set_option maxHeartbeats 1000000 in
theorem k0fcR4_L4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x)
    {a1 b1 c1 a2 b2 g p q m : ℝ}
    (h1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (h2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (h5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) (hm : 0 < m) (hq : q < 1) (hp1 : p ≠ 1)
    (E05_1 : q * (a1 - 1) - (p - 1) * b1 < q * c1 * m)
    (E05_2 : q * (a2 - 1) - (p - 1) * b2 < q * g * m)
    (E53_1 : a1 * (1 - q) - p * (1 - b1) < (1 - q) * c1 * m)
    (E53_2 : a2 * (1 - q) - p * (1 - b2) < (1 - q) * g * m)
    (E36_1 : (b1 + c1 - 1) * m < a1) (E36_2 : (b2 + g - 1) * m < a2)
    (hD06 : ⟪x 0 - x 4, x 0 - x 4⟫ * m ≠ ⟪x 6 - x 4, x 6 - x 4⟫)
    (hD56 : ⟪x 0 - x 4, x 0 - x 4⟫ * m * p ≠ ⟪x 6 - x 4, x 6 - x 4⟫)
    (hU : 1 < p → ⟪x 6 - x 4, x 6 - x 4⟫ < ⟪x 0 - x 4, x 0 - x 4⟫ * m) :
    Gen.AnyFaceChord F := by
  refine ⟨4, ?_⟩
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  have hγ := k0fc_pos_inner (sub_ne_zero.mpr (k0fc_ne_of_facet F 1 6 4 (by decide) (by decide)))
  have h3' := h3
  obtain ⟨h03, h06, h36⟩ := h3
  have hv := k0fc_hv_all (x := x) a1 b1 c1 a2 b2 g p q h1 h2 h5
  have hx5' : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [h5]; simp
  have hb1 := k0fc_coefB F 1 a1 b1 c1 h1 (by decide)
  have hb2 := k0fc_coefB F 2 a2 b2 g h2 (by decide)
  have hp := k0fc_coefA F 5 p q 0 hx5' (by decide)
  have hq0 := k0fc_coefB F 5 p q 0 hx5' (by decide)
  have hpq : 1 < p + q := by
    have := k0fc_f_lin F 6 5 p q 0 hx5'
    rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at this
    have ha := F.neg 6 4 (by decide)
    have hb := F.neg 6 0 (by decide)
    by_contra hc; push Not at hc
    nlinarith only [this, mul_nonneg (neg_nonneg.mpr ha.le) (sub_nonneg.mpr hc), mul_pos hp (neg_pos.mpr hb)]
  have hφ := F.neg 4 3 (by decide)
  have hf5 : F.f 4 (x 5) = q * F.f 4 (x 3) := by
    have := k0fc_f_lin F 4 5 p q 0 hx5'
    rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide)] at this
    linarith
  have hN0 : ⟪F.N 4, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; simp
  have hN6 : ⟪F.N 4, x 6 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 6 (by decide), F.zero 4 4 (by decide)]; simp
  have hN3 : ⟪F.N 4, x 3 - x 4⟫ = F.f 4 (x 3) := by
    rw [F.inner_sub, F.zero 4 4 (by decide)]; simp
  set α := ⟪x 0 - x 4, x 0 - x 4⟫ with hαd
  set γ := ⟪x 6 - x 4, x 6 - x 4⟫ with hγd
  set u : ℝ³ := (x 6 - x 4) + m • (x 0 - x 4) with hu
  obtain ⟨c, hc⟩ : ∃ c, c = ⟪x 4, u⟫ := ⟨_, rfl⟩
  have dq : ∀ w : Fin 7, ⟪x w, u⟫ = c + γ * k0fc_cC c1 g w + m * α * k0fc_cA a1 a2 p w := by
    intro w
    rw [hc]; exact k0r4l_depth _ _ _ hv h3' m w
  have d0 : ⟪x 0, u⟫ = c + m * α := by simpa [k0fc_cA, k0fc_cC] using dq 0
  have d1 : ⟪x 5, u⟫ = c + m * α * p := by simpa [k0fc_cA, k0fc_cC] using dq 5
  have d2 : ⟪x 3, u⟫ = c := by simpa [k0fc_cA, k0fc_cC] using dq 3
  have d3 : ⟪x 6, u⟫ = c + γ := by simpa [k0fc_cA, k0fc_cC] using dq 6
  have key : ∀ P Q R : Fin 7,
      0 < ((k0fc_cA a1 a2 p Q - k0fc_cA a1 a2 p P) * (k0fc_cB b1 b2 q R - k0fc_cB b1 b2 q P)
            - (k0fc_cB b1 b2 q Q - k0fc_cB b1 b2 q P) * (k0fc_cA a1 a2 p R - k0fc_cA a1 a2 p P)) +
          m * ((k0fc_cB b1 b2 q Q - k0fc_cB b1 b2 q P) * (k0fc_cC c1 g R - k0fc_cC c1 g P)
            - (k0fc_cB b1 b2 q R - k0fc_cB b1 b2 q P) * (k0fc_cC c1 g Q - k0fc_cC c1 g P)) →
      0 < det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * det3 (x Q - x P) (x R - x P) u := by
    intro P Q R h
    exact k0r4l_tri_pos _ _ _ hv hD m P Q R h
  have hfun : (fun i => ⟪x (k0r4l_rim i), u⟫) = k0fc_v4 (⟪x 0, u⟫) (⟪x 5, u⟫) (⟪x 3, u⟫) (⟪x 6, u⟫) := by
    funext i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> rfl
  have hmα : 0 < m * α := mul_pos hm hα
  have hmαp : 0 < m * α * p := mul_pos hmα hp
  have hmq : 0 < m * (1 - q) := mul_pos hm (sub_pos.mpr hq)
  have hq1 : 0 < 1 - q := sub_pos.mpr hq
  have hn01 : c + m * α ≠ c + m * α * p := by
    intro e; apply hp1
    have := mul_left_cancel₀ hmα.ne' (show m * α * 1 = m * α * p by linarith)
    linarith
  have hn03 : c + m * α ≠ c + γ := by intro e; apply hD06; linarith
  have hn13 : c + m * α * p ≠ c + γ := by intro e; apply hD56; linarith
  have hUn : c + m * α < c + γ → c + m * α * p < c + m * α := by
    intro hlt
    have hlt' : m * α < γ := by linarith
    have hp2 : p < 1 := by
      by_contra hc'; push Not at hc'
      have hp3 : 1 < p := lt_of_le_of_ne hc' (Ne.symm hp1)
      have := hU hp3
      linarith only [hlt, this]
    nlinarith only [hmα, hp2]
  refine ⟨u, 4, inferInstance, k0r4l_rim, 3, 2, det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4), ?_, by decide,
    by decide, by decide, hD, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · rw [hu, inner_add_right, real_inner_smul_right, hN0, hN6]; simp
  · intro i j h1' h2'
    rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> rcases k0fc_zcases4 j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl h1'
      | exact absurd (by decide) h2'
      | (refine key _ _ _ ?_; simp [k0r4l_rim, k0fc_cA, k0fc_cB, k0fc_cC]; first | linarith only [hpq, hq1, hmq, hq0, hq, hm] | nlinarith only [hmq, hq0, hq1])
  · intro q' hqS hqr i
    have h12 : q' = 1 ∨ q' = 2 := k0r4l_cases q' hqS hqr
    rcases h12 with rfl | rfl <;>
      rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;>
      (refine key _ _ _ ?_; simp [k0r4l_rim, k0fc_cA, k0fc_cB, k0fc_cC]; first | linarith only [E05_1, E53_1, E36_1, hb1, hm, E05_2, E53_2, E36_2, hb2] | nlinarith only [hb1, hb2, hm])
  · intro q' hqS hqr
    have h4 : q' = 4 := k0r4l_cases4 q' hqS hqr
    subst h4
    have e3 : k0r4l_rim 3 = 6 := by decide
    have e4 : k0r4l_rim (3 + 1) = 0 := by decide
    rw [e3, e4]
    have h1m : 0 < 1 + m := by linarith
    refine ⟨m / (1 + m), -(1 / (1 + m)), by positivity, ?_, ?_, ?_⟩
    · rw [div_lt_one h1m]; linarith
    · simp only [ne_eq, neg_eq_zero]; positivity
    · have e : x 6 + (m / (1 + m)) • (x 0 - x 6) + (-(1 / (1 + m))) • ((x 6 - x 4) + m • (x 0 - x 4))
          = x 4 + (1 - m / (1 + m) + -(1 / (1 + m))) • (x 6 - x 4)
            + (m / (1 + m) + -(1 / (1 + m)) * m) • (x 0 - x 4) := by module
      have c1' : 1 - m / (1 + m) + -(1 / (1 + m)) = 0 := by field_simp; ring
      have c2' : m / (1 + m) + -(1 / (1 + m)) * m = 0 := by field_simp; ring
      rw [e, c1', c2']; simp
  · rw [hfun, d0, d1, d2, d3]
    exact k0fc_inj4 _ _ _ _ hn01 (by intro e; linarith) hn03 (by intro e; linarith) hn13
      (by intro e; linarith)
  · left
    show StrictUnimodal (fun i => ⟪x (k0r4l_rim i), u⟫)
    rw [hfun, d0, d1, d2, d3]
    exact k0r4l_su4 _ _ _ _ (by linarith) (by linarith) hn01 hn03 hUn
  · intro m' hmw hmS
    rcases k0fc_zcases4 m' with rfl | rfl | rfl | rfl
    · exact absurd (by decide) hmS
    · show F.f 4 (x 3) < F.f 4 (x 5)
      rw [hf5]; nlinarith only [mul_neg_of_pos_of_neg hq1 hφ]
    · exact absurd rfl hmw
    · exact absurd (by decide) hmS
  · left
    show ⟪F.N 4, cross (x (k0r4l_rim (3 + 1)) - x (k0r4l_rim 3)) (x (k0r4l_rim 2) - x (k0r4l_rim 3))⟫ ≠ 0
    have e3 : k0r4l_rim 3 = 6 := by decide
    have e4 : k0r4l_rim (3 + 1) = 0 := by decide
    have e2 : k0r4l_rim 2 = 3 := by decide
    rw [e3, e4, e2]
    have ea : x 0 - x 6 = (x 0 - x 4) - (x 6 - x 4) := by abel
    have eb : x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) := by abel
    rw [ea, eb]
    exact k0r4l_hoff _ _ _ _ h03 h06 h36 hN0 hN6 (by rw [hN3]; exact hφ.ne) hα.ne' hγ.ne'

end Minimality.T24.K0fc
