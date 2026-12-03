module

public import Minimality.Type24OffOB1K0FaceChord3

/-!
# Type24OffOB1K0FaceChord4

Free-parameter versions of the K0 facet-3 face-chord letter k0fcG1_R1: view u = e0 + (lam al/be) e3 (lam in (0,1): k0fcG1_R1lam, lam = 1/2 gives k0fcG1_R1 back via k0fcG1_R1_of_lam; lam > 1: k0fcG1_R1lam_hi, depth hypothesis hU), and k0fc4_avoid3 (an interval point avoiding three affine zeros).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.T24.K0fc

namespace Minimality.T24.K0fc

attribute [local simp] k0fc_z4m k0fc_z5m k0fc_z4a k0fc_z4b k0fc_z4c k0fc_z4d k0fc_z4e k0fc_z4f k0fc_z4g k0fc_z4h k0fc_z5a k0fc_z5b k0fc_z5c k0fc_z5d k0fc_z5e k0fc_z5f k0fc_z5g k0fc_z5h k0fc_z5i k0fc_z5j

theorem k0fc4_tri_pos {x : Fin 7 → ℝ³} (k0fc_cA k0fc_cB k0fc_cC : Fin 7 → ℝ)
    (hv : ∀ i, x i - x 4 = k0fc_cA i • (x 0 - x 4) + k0fc_cB i • (x 3 - x 4) + k0fc_cC i • (x 6 - x 4))
    (lam α β : ℝ) (hβ : 0 < β) (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0) (p q s : Fin 7)
    (h : β * ((k0fc_cB q - k0fc_cB p) * (k0fc_cC s - k0fc_cC p) - (k0fc_cC q - k0fc_cC p) * (k0fc_cB s - k0fc_cB p))
      - lam * α * ((k0fc_cA q - k0fc_cA p) * (k0fc_cC s - k0fc_cC p) - (k0fc_cC q - k0fc_cC p) * (k0fc_cA s - k0fc_cA p)) < 0) :
    0 < (-det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4)) *
      det3 (x q - x p) (x s - x p) ((x 0 - x 4) + (lam * α / β) • (x 3 - x 4)) := by
  rw [k0fc_tri_det k0fc_cA k0fc_cB k0fc_cC hv]
  set K0 := (k0fc_cB q - k0fc_cB p) * (k0fc_cC s - k0fc_cC p) - (k0fc_cC q - k0fc_cC p) * (k0fc_cB s - k0fc_cB p)
  set K1 := (k0fc_cA q - k0fc_cA p) * (k0fc_cC s - k0fc_cC p) - (k0fc_cC q - k0fc_cC p) * (k0fc_cA s - k0fc_cA p)
  set D := det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4)
  have hE : K0 - lam * α / β * K1 < 0 := by
    have : K0 - lam * α / β * K1 = (β * K0 - lam * α * K1) / β := by field_simp
    rw [this]; exact div_neg_of_neg_of_pos h hβ
  have hD2 : 0 < D * D := mul_self_pos.mpr hD
  nlinarith [mul_pos hD2 (neg_pos.mpr hE)]

theorem k0fc4_depth_eq {x : Fin 7 → ℝ³} (lam : ℝ) (k0fc_cA k0fc_cB k0fc_cC : Fin 7 → ℝ)
    (hv : ∀ i, x i - x 4 = k0fc_cA i • (x 0 - x 4) + k0fc_cB i • (x 3 - x 4) + k0fc_cC i • (x 6 - x 4))
    (h3 : K0Orth3 x) (hβ : 0 < ⟪x 3 - x 4, x 3 - x 4⟫) (q : Fin 7) :
    ⟪x q, (x 0 - x 4) + (lam * ⟪x 0 - x 4, x 0 - x 4⟫ / ⟪x 3 - x 4, x 3 - x 4⟫) • (x 3 - x 4)⟫ =
      ⟪x 4, (x 0 - x 4) + (lam * ⟪x 0 - x 4, x 0 - x 4⟫ / ⟪x 3 - x 4, x 3 - x 4⟫) • (x 3 - x 4)⟫
      + ⟪x 0 - x 4, x 0 - x 4⟫ * (k0fc_cA q + lam * k0fc_cB q) := by
  obtain ⟨h03, h06, h36⟩ := h3
  have h30 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h03
  have h60 : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h06
  have h63 : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h36
  have e1 : ⟪x q, (x 0 - x 4) + (lam * ⟪x 0 - x 4, x 0 - x 4⟫ / ⟪x 3 - x 4, x 3 - x 4⟫) • (x 3 - x 4)⟫
      = ⟪x 4, (x 0 - x 4) + (lam * ⟪x 0 - x 4, x 0 - x 4⟫ / ⟪x 3 - x 4, x 3 - x 4⟫) • (x 3 - x 4)⟫
      + ⟪x q - x 4, (x 0 - x 4) + (lam * ⟪x 0 - x 4, x 0 - x 4⟫ / ⟪x 3 - x 4, x 3 - x 4⟫) • (x 3 - x 4)⟫ := by
    rw [← inner_add_left]; congr 1; abel
  rw [e1, hv q]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h03, h06,
    h36, h30, h60, h63]
  field_simp
  ring

theorem k0fc4_mid_pair {x : Fin 7 → ℝ³} (lam : ℝ) (a1 b1 c1 a2 b2 g p q α β : ℝ)
    (hv : ∀ i, x i - x 4 = k0fc_cA a1 a2 p i • (x 0 - x 4) + k0fc_cB b1 b2 q i • (x 3 - x 4)
      + k0fc_cC c1 g i • (x 6 - x 4)) (hβ : 0 < β) (hα : 0 < α) (hpq : 1 < p + q) (hl0 : 0 < lam)
    (W5a : β * (q - 1) < lam * α * p) (W5b : lam * α * (p - 1) < β * q) :
    (∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧ x 4 = x 3 + s • (x 0 - x 3) +
        δ • ((x 0 - x 4) + (lam * α / β) • (x 3 - x 4))) ∧
    (∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧ x 5 = x 3 + s • (x 0 - x 3) +
        δ • ((x 0 - x 4) + (lam * α / β) • (x 3 - x 4))) := by
  obtain ⟨ν, hν⟩ : ∃ ν, ν = lam * α / β := ⟨_, rfl⟩
  rw [← hν]
  have hνpos : 0 < ν := by rw [hν]; positivity
  have hν2 : β * ν = lam * α := by rw [hν]; field_simp
  have h1ν : 0 < 1 + ν := by linarith
  refine ⟨⟨1 / (1 + ν), -(1 / (1 + ν)), by positivity, ?_, ?_, ?_⟩,
    ⟨(1 + ν * p - q) / (1 + ν), (p + q - 1) / (1 + ν), ?_, ?_, ?_, ?_⟩⟩
  · rw [div_lt_one h1ν]; linarith
  · simp only [ne_eq, neg_eq_zero]; positivity
  · refine k0fc_mid_of (x 4) (x 0) (x 3) (x 4) _ _ _ _ _ ν (by simp [k0fc_cC]) (x 6) (hv 4) ?_ ?_
    · simp [k0fc_cA]
    · simp [k0fc_cB]; field_simp; ring
  · apply div_pos _ h1ν
    have e : β * (1 + ν * p - q) = β + lam * α * p - β * q := by linear_combination p * hν2
    have : 0 < β * (1 + ν * p - q) := by rw [e]; linarith
    exact (pos_iff_pos_of_mul_pos this).mp hβ
  · rw [div_lt_one h1ν]
    have : 0 < q - ν * (p - 1) := by
      have e : β * (q - ν * (p - 1)) = β * q - lam * α * (p - 1) := by
        linear_combination (-(p - 1)) * hν2
      have h : 0 < β * (q - ν * (p - 1)) := by rw [e]; linarith
      exact (pos_iff_pos_of_mul_pos h).mp hβ
    linarith
  · exact div_ne_zero (by linarith) h1ν.ne'
  · refine k0fc_mid_of (x 4) (x 0) (x 3) (x 5) _ _ _ _ _ ν (by simp [k0fc_cC]) (x 6) (hv 5) ?_ ?_
    · simp [k0fc_cA]; field_simp; ring
    · simp [k0fc_cB]; field_simp; ring

set_option maxHeartbeats 1000000 in
theorem k0fcG1_R1lam {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x)
    (lam : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1)
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hpq : 1 < p + q)
    (hfar : c1 < g)
    (hD1 : 1 < a1 + lam * b1)
    (hD2a : a2 + lam * b2 ≠ a1 + lam * b1) (hD2b : a2 + lam * b2 ≠ 1) (hD2c : a2 + lam * b2 ≠ lam)
    (hoff : a2 + b2 ≠ 1)
    (W016 : ⟪x 3 - x 4, x 3 - x 4⟫ * b1 < lam * ⟪x 0 - x 4, x 0 - x 4⟫ * (a1 + c1 - 1))
    (W126 : ⟪x 3 - x 4, x 3 - x 4⟫ * ((1 - c1) * b2 + (g - 1) * b1) <
      lam * ⟪x 0 - x 4, x 0 - x 4⟫ * ((1 - c1) * a2 + (g - 1) * a1))
    (W7 : lam * ⟪x 0 - x 4, x 0 - x 4⟫ * a2 < ⟪x 3 - x 4, x 3 - x 4⟫ * (b2 + g - 1))
    (W5a : ⟪x 3 - x 4, x 3 - x 4⟫ * (q - 1) < lam * ⟪x 0 - x 4, x 0 - x 4⟫ * p)
    (W5b : lam * ⟪x 0 - x 4, x 0 - x 4⟫ * (p - 1) < ⟪x 3 - x 4, x 3 - x 4⟫ * q)
    (W012 : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ * (c1 * b2 - g * b1) +
      lam * ⟪x 0 - x 4, x 0 - x 4⟫ * (g * (a1 - 1) - c1 * (a2 - 1)))
    (W123 : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ * (c1 * b2 + g - c1 - g * b1) +
      lam * ⟪x 0 - x 4, x 0 - x 4⟫ * (g * a1 - c1 * a2)) :
    Gen.AnyFaceChord F := by
  refine ⟨3, ?_⟩
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  have h3' := h3
  obtain ⟨h03, h06, h36⟩ := h3
  have hv := k0fc_hv_all (x := x) a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have hx5' : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [hx5]; simp
  have hc1 := k0fc_coefC F 1 a1 b1 c1 hx1 (by decide)
  have hg := k0fc_coefC F 2 a2 b2 g hx2 (by decide)
  have ha1 := k0fc_coefA F 1 a1 b1 c1 hx1 (by decide)
  have hb1 := k0fc_coefB F 1 a1 b1 c1 hx1 (by decide)
  have ha2 := k0fc_coefA F 2 a2 b2 g hx2 (by decide)
  have hb2 := k0fc_coefB F 2 a2 b2 g hx2 (by decide)
  have hp := k0fc_coefA F 5 p q 0 hx5' (by decide)
  have hq := k0fc_coefB F 5 p q 0 hx5' (by decide)
  have hφ := F.neg 3 6 (by decide)
  have hf1 : F.f 3 (x 1) = c1 * F.f 3 (x 6) := by
    have := k0fc_f_lin F 3 1 a1 b1 c1 hx1
    rw [F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)] at this
    linarith
  have hf2 : F.f 3 (x 2) = g * F.f 3 (x 6) := by
    have := k0fc_f_lin F 3 2 a2 b2 g hx2
    rw [F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)] at this
    linarith
  set α := ⟪x 0 - x 4, x 0 - x 4⟫ with hαd
  set β := ⟪x 3 - x 4, x 3 - x 4⟫ with hβd
  set u : ℝ³ := (x 0 - x 4) + (lam * α / β) • (x 3 - x 4) with hu
  have hN0 : ⟪F.N 3, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]; simp
  have hN3 : ⟪F.N 3, x 3 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 4 (by decide)]; simp
  have hN6 : ⟪F.N 3, x 6 - x 4⟫ = F.f 3 (x 6) := by
    rw [F.inner_sub, F.zero 3 4 (by decide)]; simp
  obtain ⟨c, hc⟩ : ∃ c, c = ⟪x 4, u⟫ := ⟨_, rfl⟩
  have dq : ∀ w : Fin 7, ⟪x w, u⟫ = c + α * (k0fc_cA a1 a2 p w + lam * k0fc_cB b1 b2 q w) := by
    intro w
    rw [hc]; exact k0fc4_depth_eq lam _ _ _ hv h3' hβ w
  have d0 : ⟪x 0, u⟫ = c + α * 1 := by simpa [k0fc_cA, k0fc_cB] using dq 0
  have d1 : ⟪x 1, u⟫ = c + α * (a1 + lam * b1) := by simpa [k0fc_cA, k0fc_cB] using dq 1
  have d2 : ⟪x 2, u⟫ = c + α * (a2 + lam * b2) := by simpa [k0fc_cA, k0fc_cB] using dq 2
  have d3 : ⟪x 3, u⟫ = c + α * lam := by simpa [k0fc_cA, k0fc_cB] using dq 3
  have key : ∀ P Q R : Fin 7,
      β * ((k0fc_cB b1 b2 q Q - k0fc_cB b1 b2 q P) * (k0fc_cC c1 g R - k0fc_cC c1 g P)
        - (k0fc_cC c1 g Q - k0fc_cC c1 g P) * (k0fc_cB b1 b2 q R - k0fc_cB b1 b2 q P))
      - lam * α * ((k0fc_cA a1 a2 p Q - k0fc_cA a1 a2 p P) * (k0fc_cC c1 g R - k0fc_cC c1 g P)
        - (k0fc_cC c1 g Q - k0fc_cC c1 g P) * (k0fc_cA a1 a2 p R - k0fc_cA a1 a2 p P)) < 0 →
      0 < (-det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4)) * det3 (x Q - x P) (x R - x P) u := by
    intro P Q R h
    exact k0fc4_tri_pos _ _ _ hv lam α β hβ hD P Q R h
  have hfun : (fun i => ⟪x (k0fc_rimR1 i), u⟫) = k0fc_v4 (⟪x 0, u⟫) (⟪x 1, u⟫) (⟪x 2, u⟫) (⟪x 3, u⟫) := by
    funext i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> rfl
  have hpr1 := mul_pos hα hc1
  have hpr2 := mul_pos hβ hc1
  have hpr3 := mul_pos hα hg
  have hpr4 := mul_pos hβ hg
  have hpr5 := mul_pos (mul_pos hl0 hα) hc1
  have hpr6 := mul_pos (mul_pos hl0 hα) hg
  refine ⟨u, 4, inferInstance, k0fc_rimR1, 3, 2, -det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4), ?_, by decide,
    by decide, by decide, neg_ne_zero.mpr hD, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · rw [hu, inner_add_right, real_inner_smul_right, hN0, hN3]; simp
  · intro i j h1 h2
    rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> rcases k0fc_zcases4 j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl h1
      | exact absurd (by decide) h2
      | (refine key _ _ _ ?_; simp [k0fc_rimR1, k0fc_cA, k0fc_cB, k0fc_cC]; linarith)
  · intro q' hqS hqr i
    have h6 : q' = 6 := by
      fin_cases q' <;> first
        | rfl
        | exact absurd (by decide) hqS
        | exact (hqr 0 rfl).elim
        | exact (hqr 1 rfl).elim
        | exact (hqr 2 rfl).elim
        | exact (hqr 3 rfl).elim
    subst h6
    rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;>
      (refine key _ _ _ ?_; simp [k0fc_rimR1, k0fc_cA, k0fc_cB, k0fc_cC]; linarith)
  · intro q' hqS hqr
    have h45 : q' = 4 ∨ q' = 5 := by
      fin_cases q' <;> first
        | exact Or.inl rfl
        | exact Or.inr rfl
        | exact absurd hqS (by decide)
        | exact (hqr 0 rfl).elim
        | exact (hqr 1 rfl).elim
        | exact (hqr 2 rfl).elim
        | exact (hqr 3 rfl).elim
    obtain ⟨m4, m5⟩ := k0fc4_mid_pair lam a1 b1 c1 a2 b2 g p q α β hv hβ hα hpq hl0 W5a W5b
    rcases h45 with rfl | rfl
    · exact m4
    · exact m5
  · rw [hfun]
    exact k0fc_inj4 _ _ _ _
      (by rw [d0, d1]; exact (k0fc_dlt hα hD1).ne)
      (by rw [d0, d2]; exact k0fc_dne hα (Ne.symm hD2b))
      (by rw [d0, d3]; exact (k0fc_dlt hα hl1).ne')
      (by rw [d1, d2]; exact k0fc_dne hα (Ne.symm hD2a))
      (by rw [d1, d3]; exact (k0fc_dlt hα (by linarith : lam < a1 + lam * b1)).ne')
      (by rw [d2, d3]; exact k0fc_dne hα hD2c)
  · left
    show StrictUnimodal (fun i => ⟪x (k0fc_rimR1 i), u⟫)
    rw [hfun]
    exact k0fc_su4 _ _ _ _
      (by rw [d3, d0]; exact k0fc_dlt hα hl1)
      (by rw [d0, d1]; exact k0fc_dlt hα hD1)
      (by rw [d1, d2]; exact k0fc_dne hα (Ne.symm hD2a))
      (by rw [d2, d3]; exact k0fc_dne hα hD2c)
  · intro m hmw hmS
    rcases k0fc_zcases4 m with rfl | rfl | rfl | rfl
    · exact absurd (by decide) hmS
    · show F.f 3 (x 2) < F.f 3 (x 1)
      rw [hf1, hf2]; nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hfar) hφ]
    · exact absurd rfl hmw
    · exact absurd (by decide) hmS
  · left
    show ⟪F.N 3, cross (x 0 - x 3) (x 2 - x 3)⟫ ≠ 0
    have e1 : x 0 - x 3 = (x 0 - x 4) - (x 3 - x 4) := by abel
    have e2 : x 2 - x 3 = a2 • (x 0 - x 4) + (b2 - 1) • (x 3 - x 4) + g • (x 6 - x 4) := by
      rw [show x 2 - x 3 = (x 2 - x 4) - (x 3 - x 4) by abel, hx2]; module
    rw [e1, e2]
    exact k0fc_hoff_lem _ _ _ _ h03 h06 h36 hN0 hN3 (by rw [hN6]; exact hφ.ne) hα.ne' hβ.ne' _ _ _
      (by intro h; apply hoff; linarith)

theorem k0fc4_su4hi (z0 z1 z2 z3 : ℝ) (h03 : z0 < z3) (h01 : z0 ≠ z1) (h12 : z1 ≠ z2) (h23 : z2 ≠ z3)
    (hU : (z2 < z3 ∧ (z1 < z0 ∨ z1 < z2)) ∨ (z3 < z2 ∧ z1 < z2)) :
    StrictUnimodal (k0fc_v4 z0 z1 z2 z3) := by
  refine ⟨?_, ?_⟩
  · intro i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl
    · simpa using h01
    · simpa using h12
    · simpa using h23
    · simp; exact h03.ne'
  · rw [Finset.card_eq_one]
    rcases hU with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
    · refine ⟨3, ?_⟩
      ext i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) <;> first | (constructor <;> linarith) | (intros; linarith)
    · refine ⟨3, ?_⟩
      ext i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) <;> first | (constructor <;> linarith) | (intros; linarith)
    · refine ⟨2, ?_⟩
      ext i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) <;> first | (constructor <;> linarith) | (intros; linarith)

set_option maxHeartbeats 1000000 in
theorem k0fcG1_R1lam_hi {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x)
    (lam : ℝ) (hl1 : 1 < lam)
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hpq : 1 < p + q)
    (hfar : c1 < g)
    (hD1a : a1 + lam * b1 ≠ 1) (hD1b : a1 + lam * b1 ≠ lam)
    (hD2a : a2 + lam * b2 ≠ a1 + lam * b1) (hD2b : a2 + lam * b2 ≠ 1) (hD2c : a2 + lam * b2 ≠ lam)
    (hU : (a2 + lam * b2 < lam ∧ (a1 + lam * b1 < 1 ∨ a1 + lam * b1 < a2 + lam * b2)) ∨
      (lam < a2 + lam * b2 ∧ a1 + lam * b1 < a2 + lam * b2))
    (hoff : a2 + b2 ≠ 1)
    (W016 : ⟪x 3 - x 4, x 3 - x 4⟫ * b1 < lam * ⟪x 0 - x 4, x 0 - x 4⟫ * (a1 + c1 - 1))
    (W126 : ⟪x 3 - x 4, x 3 - x 4⟫ * ((1 - c1) * b2 + (g - 1) * b1) <
      lam * ⟪x 0 - x 4, x 0 - x 4⟫ * ((1 - c1) * a2 + (g - 1) * a1))
    (W7 : lam * ⟪x 0 - x 4, x 0 - x 4⟫ * a2 < ⟪x 3 - x 4, x 3 - x 4⟫ * (b2 + g - 1))
    (W5a : ⟪x 3 - x 4, x 3 - x 4⟫ * (q - 1) < lam * ⟪x 0 - x 4, x 0 - x 4⟫ * p)
    (W5b : lam * ⟪x 0 - x 4, x 0 - x 4⟫ * (p - 1) < ⟪x 3 - x 4, x 3 - x 4⟫ * q)
    (W012 : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ * (c1 * b2 - g * b1) +
      lam * ⟪x 0 - x 4, x 0 - x 4⟫ * (g * (a1 - 1) - c1 * (a2 - 1)))
    (W123 : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ * (c1 * b2 + g - c1 - g * b1) +
      lam * ⟪x 0 - x 4, x 0 - x 4⟫ * (g * a1 - c1 * a2)) :
    Gen.AnyFaceChord F := by
  have hl0 : 0 < lam := by linarith
  refine ⟨3, ?_⟩
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  have h3' := h3
  obtain ⟨h03, h06, h36⟩ := h3
  have hv := k0fc_hv_all (x := x) a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have hx5' : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [hx5]; simp
  have hc1 := k0fc_coefC F 1 a1 b1 c1 hx1 (by decide)
  have hg := k0fc_coefC F 2 a2 b2 g hx2 (by decide)
  have ha1 := k0fc_coefA F 1 a1 b1 c1 hx1 (by decide)
  have hb1 := k0fc_coefB F 1 a1 b1 c1 hx1 (by decide)
  have ha2 := k0fc_coefA F 2 a2 b2 g hx2 (by decide)
  have hb2 := k0fc_coefB F 2 a2 b2 g hx2 (by decide)
  have hp := k0fc_coefA F 5 p q 0 hx5' (by decide)
  have hq := k0fc_coefB F 5 p q 0 hx5' (by decide)
  have hφ := F.neg 3 6 (by decide)
  have hf1 : F.f 3 (x 1) = c1 * F.f 3 (x 6) := by
    have := k0fc_f_lin F 3 1 a1 b1 c1 hx1
    rw [F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)] at this
    linarith
  have hf2 : F.f 3 (x 2) = g * F.f 3 (x 6) := by
    have := k0fc_f_lin F 3 2 a2 b2 g hx2
    rw [F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)] at this
    linarith
  set α := ⟪x 0 - x 4, x 0 - x 4⟫ with hαd
  set β := ⟪x 3 - x 4, x 3 - x 4⟫ with hβd
  set u : ℝ³ := (x 0 - x 4) + (lam * α / β) • (x 3 - x 4) with hu
  have hN0 : ⟪F.N 3, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]; simp
  have hN3 : ⟪F.N 3, x 3 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 4 (by decide)]; simp
  have hN6 : ⟪F.N 3, x 6 - x 4⟫ = F.f 3 (x 6) := by
    rw [F.inner_sub, F.zero 3 4 (by decide)]; simp
  obtain ⟨c, hc⟩ : ∃ c, c = ⟪x 4, u⟫ := ⟨_, rfl⟩
  have dq : ∀ w : Fin 7, ⟪x w, u⟫ = c + α * (k0fc_cA a1 a2 p w + lam * k0fc_cB b1 b2 q w) := by
    intro w
    rw [hc]; exact k0fc4_depth_eq lam _ _ _ hv h3' hβ w
  have d0 : ⟪x 0, u⟫ = c + α * 1 := by simpa [k0fc_cA, k0fc_cB] using dq 0
  have d1 : ⟪x 1, u⟫ = c + α * (a1 + lam * b1) := by simpa [k0fc_cA, k0fc_cB] using dq 1
  have d2 : ⟪x 2, u⟫ = c + α * (a2 + lam * b2) := by simpa [k0fc_cA, k0fc_cB] using dq 2
  have d3 : ⟪x 3, u⟫ = c + α * lam := by simpa [k0fc_cA, k0fc_cB] using dq 3
  have key : ∀ P Q R : Fin 7,
      β * ((k0fc_cB b1 b2 q Q - k0fc_cB b1 b2 q P) * (k0fc_cC c1 g R - k0fc_cC c1 g P)
        - (k0fc_cC c1 g Q - k0fc_cC c1 g P) * (k0fc_cB b1 b2 q R - k0fc_cB b1 b2 q P))
      - lam * α * ((k0fc_cA a1 a2 p Q - k0fc_cA a1 a2 p P) * (k0fc_cC c1 g R - k0fc_cC c1 g P)
        - (k0fc_cC c1 g Q - k0fc_cC c1 g P) * (k0fc_cA a1 a2 p R - k0fc_cA a1 a2 p P)) < 0 →
      0 < (-det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4)) * det3 (x Q - x P) (x R - x P) u := by
    intro P Q R h
    exact k0fc4_tri_pos _ _ _ hv lam α β hβ hD P Q R h
  have hfun : (fun i => ⟪x (k0fc_rimR1 i), u⟫) = k0fc_v4 (⟪x 0, u⟫) (⟪x 1, u⟫) (⟪x 2, u⟫) (⟪x 3, u⟫) := by
    funext i; rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> rfl
  have hpr1 := mul_pos hα hc1
  have hpr2 := mul_pos hβ hc1
  have hpr3 := mul_pos hα hg
  have hpr4 := mul_pos hβ hg
  have hpr5 := mul_pos (mul_pos hl0 hα) hc1
  have hpr6 := mul_pos (mul_pos hl0 hα) hg
  refine ⟨u, 4, inferInstance, k0fc_rimR1, 3, 2, -det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4), ?_, by decide,
    by decide, by decide, neg_ne_zero.mpr hD, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩
  · rw [hu, inner_add_right, real_inner_smul_right, hN0, hN3]; simp
  · intro i j h1 h2
    rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;> rcases k0fc_zcases4 j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl h1
      | exact absurd (by decide) h2
      | (refine key _ _ _ ?_; simp [k0fc_rimR1, k0fc_cA, k0fc_cB, k0fc_cC]; linarith)
  · intro q' hqS hqr i
    have h6 : q' = 6 := by
      fin_cases q' <;> first
        | rfl
        | exact absurd (by decide) hqS
        | exact (hqr 0 rfl).elim
        | exact (hqr 1 rfl).elim
        | exact (hqr 2 rfl).elim
        | exact (hqr 3 rfl).elim
    subst h6
    rcases k0fc_zcases4 i with rfl | rfl | rfl | rfl <;>
      (refine key _ _ _ ?_; simp [k0fc_rimR1, k0fc_cA, k0fc_cB, k0fc_cC]; linarith)
  · intro q' hqS hqr
    have h45 : q' = 4 ∨ q' = 5 := by
      fin_cases q' <;> first
        | exact Or.inl rfl
        | exact Or.inr rfl
        | exact absurd hqS (by decide)
        | exact (hqr 0 rfl).elim
        | exact (hqr 1 rfl).elim
        | exact (hqr 2 rfl).elim
        | exact (hqr 3 rfl).elim
    obtain ⟨m4, m5⟩ := k0fc4_mid_pair lam a1 b1 c1 a2 b2 g p q α β hv hβ hα hpq hl0 W5a W5b
    rcases h45 with rfl | rfl
    · exact m4
    · exact m5
  · rw [hfun]
    exact k0fc_inj4 _ _ _ _
      (by rw [d0, d1]; exact k0fc_dne hα (Ne.symm hD1a))
      (by rw [d0, d2]; exact k0fc_dne hα (Ne.symm hD2b))
      (by rw [d0, d3]; exact (k0fc_dlt hα hl1).ne)
      (by rw [d1, d2]; exact k0fc_dne hα (Ne.symm hD2a))
      (by rw [d1, d3]; exact k0fc_dne hα hD1b)
      (by rw [d2, d3]; exact k0fc_dne hα hD2c)
  · left
    show StrictUnimodal (fun i => ⟪x (k0fc_rimR1 i), u⟫)
    rw [hfun]
    refine k0fc4_su4hi _ _ _ _ (by rw [d0, d3]; exact k0fc_dlt hα hl1)
      (by rw [d0, d1]; exact k0fc_dne hα (Ne.symm hD1a))
      (by rw [d1, d2]; exact k0fc_dne hα (Ne.symm hD2a))
      (by rw [d2, d3]; exact k0fc_dne hα hD2c) ?_
    rw [d0, d1, d2, d3]
    rcases hU with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨k0fc_dlt hα h1, Or.inl (k0fc_dlt hα h2)⟩
    · left; exact ⟨k0fc_dlt hα h1, Or.inr (k0fc_dlt hα h2)⟩
    · right; exact ⟨k0fc_dlt hα h1, k0fc_dlt hα h2⟩
  · intro m hmw hmS
    rcases k0fc_zcases4 m with rfl | rfl | rfl | rfl
    · exact absurd (by decide) hmS
    · show F.f 3 (x 2) < F.f 3 (x 1)
      rw [hf1, hf2]; nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hfar) hφ]
    · exact absurd rfl hmw
    · exact absurd (by decide) hmS
  · left
    show ⟪F.N 3, cross (x 0 - x 3) (x 2 - x 3)⟫ ≠ 0
    have e1 : x 0 - x 3 = (x 0 - x 4) - (x 3 - x 4) := by abel
    have e2 : x 2 - x 3 = a2 • (x 0 - x 4) + (b2 - 1) • (x 3 - x 4) + g • (x 6 - x 4) := by
      rw [show x 2 - x 3 = (x 2 - x 4) - (x 3 - x 4) by abel, hx2]; module
    rw [e1, e2]
    exact k0fc_hoff_lem _ _ _ _ h03 h06 h36 hN0 hN3 (by rw [hN6]; exact hφ.ne) hα.ne' hβ.ne' _ _ _
      (by intro h; apply hoff; linarith)

theorem k0fcG1_R1_of_lam {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x)
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hpq : 1 < p + q) (hfar : c1 < g) (hD1 : 1 < a1 + b1 / 2)
    (hD2a : a2 + b2 / 2 ≠ a1 + b1 / 2) (hD2b : a2 + b2 / 2 ≠ 1) (hD2c : a2 + b2 / 2 ≠ 1 / 2)
    (hoff : a2 + b2 ≠ 1)
    (W016 : 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * b1 < ⟪x 0 - x 4, x 0 - x 4⟫ * (a1 + c1 - 1))
    (W126 : 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * ((1 - c1) * b2 + (g - 1) * b1) <
      ⟪x 0 - x 4, x 0 - x 4⟫ * ((1 - c1) * a2 + (g - 1) * a1))
    (W7 : ⟪x 0 - x 4, x 0 - x 4⟫ * a2 < 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * (b2 + g - 1))
    (W5a : 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * (q - 1) < ⟪x 0 - x 4, x 0 - x 4⟫ * p)
    (W5b : ⟪x 0 - x 4, x 0 - x 4⟫ * (p - 1) < 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * q)
    (W012 : 0 < 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * (c1 * b2 - g * b1) +
      ⟪x 0 - x 4, x 0 - x 4⟫ * (g * (a1 - 1) - c1 * (a2 - 1)))
    (W123 : 0 < 2 * ⟪x 3 - x 4, x 3 - x 4⟫ * (c1 * b2 + g - c1 - g * b1) +
      ⟪x 0 - x 4, x 0 - x 4⟫ * (g * a1 - c1 * a2)) :
    Gen.AnyFaceChord F :=
  k0fcG1_R1lam F h3 (1 / 2) (by norm_num) (by norm_num) a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hpq hfar
    (by linarith [hD1]) (by intro h; apply hD2a; linarith) (by intro h; apply hD2b; linarith)
    (by intro h; apply hD2c; linarith) hoff (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)

theorem k0fc4_avoid3 (lo hi : ℝ) (h : lo < hi) (c1 d1 c2 d2 c3 d3 : ℝ)
    (h1 : c1 ≠ 0 ∨ d1 ≠ 0) (h2 : c2 ≠ 0 ∨ d2 ≠ 0) (h3 : c3 ≠ 0 ∨ d3 ≠ 0) :
    ∃ lam : ℝ, lo < lam ∧ lam < hi ∧ c1 + d1 * lam ≠ 0 ∧ c2 + d2 * lam ≠ 0 ∧ c3 + d3 * lam ≠ 0 := by
  classical
  -- bad set is finite (at most 3 points)
  let bad : ℝ → Finset ℝ := fun _ => ∅
  have hfin : (Set.Ioo lo hi).Infinite := Set.Ioo_infinite h
  let B : Set ℝ := {l | c1 + d1 * l = 0 ∨ c2 + d2 * l = 0 ∨ c3 + d3 * l = 0}
  have hB : ∀ c d : ℝ, (c ≠ 0 ∨ d ≠ 0) → {l : ℝ | c + d * l = 0}.Subsingleton := by
    intro c d hcd l hl l' hl'
    simp only [Set.mem_ofPred_eq] at hl hl'
    by_cases hd : d = 0
    · rcases hcd with hc | hd'
      · exact absurd (by simpa [hd] using hl) hc
      · exact absurd hd hd'
    · have : d * (l - l') = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hd
      · linarith
  have hBfin : B.Finite := by
    have : B = {l | c1 + d1 * l = 0} ∪ {l | c2 + d2 * l = 0} ∪ {l | c3 + d3 * l = 0} := by
      ext l; simp [B, or_assoc]
    rw [this]
    exact (((hB _ _ h1).finite.union (hB _ _ h2).finite).union (hB _ _ h3).finite)
  obtain ⟨l, hl, hlB⟩ := (hfin.sdiff hBfin).nonempty
  refine ⟨l, hl.1, hl.2, ?_, ?_, ?_⟩ <;> intro e <;> exact hlB (by simp [B, e])

end Minimality.T24.K0fc
