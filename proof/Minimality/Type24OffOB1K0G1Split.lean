module

public import Minimality.Type24OffOB1K0G1Window
public import Minimality.Type24OffOB1K0VS
public import Minimality.Type24OffOB1Res44
public import Minimality.Type24OffOB1E26L
public import Minimality.Type24OffOB1K0Main
public import Minimality.Type24OffOB1K0VmAC

/-!
# Type24OffOB1K0G1Split

K0 G1 VBC5 cone dispatch: vbU_split splits the V_BC level-1 vector into (C/2) w - r e6; the ten cone signs (k0vb_f0, k0vb_f1w, k0vb_f15e, k0vb_f2, k0vb_f5w, k0vb_f6) give lexAny_of_vbc5_cone; identities k0_mu_DK, k0vb_mu_B3, k0_c4_gt1_of_c5; corner lemmas k0_g_ge1, k0_a2_ge1; k0G1_split: window (k0G1_window_sub) or VBC5 cone off the strata r = 1, g = 1, S.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.T24.K0fc

namespace Minimality.T24.K0fc

variable {x : Fin 7 → ℝ³}

/-- `w = 2 (x3 - x4) - (x6 - x4)`. -/
noncomputable def k0vb_w (x : Fin 7 → ℝ³) : ℝ³ := (2 : ℝ) • (x 3 - x 4) - (x 6 - x 4)

theorem vbU_split (hB : vmB x ≠ 0) (hGa : vmGa x ≠ 0) :
    vbU x = (vmC x / 2) • k0vb_w x - (vmB x * vmBe x / (2 * vmGa x)) • (x 6 - x 4) := by
  unfold vbU vbLam k0vb_w
  have h : (vmBe x / vmGa x + vmC x / vmB x) / 2 * vmB x = vmC x / 2 + vmB x * vmBe x / (2 * vmGa x) := by
    field_simp
    ring
  rw [h]; module

theorem k0vb_inner_vbU (hB : vmB x ≠ 0) (hGa : vmGa x ≠ 0) (N : ℝ³) :
    ⟪N, vbU x⟫ = vmC x / 2 * ⟪N, k0vb_w x⟫ - vmB x * vmBe x / (2 * vmGa x) * ⟪N, x 6 - x 4⟫ := by
  rw [vbU_split hB hGa, inner_sub_right, real_inner_smul_right, real_inner_smul_right]

theorem lexAny_of_vbc5_cone (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hBe : 0 < vmBe x) (hGa : 0 < vmGa x)
    (E0 : 0 < ⟪F.N 0, x 6 - x 4⟫) (W0 : ⟪F.N 0, k0vb_w x⟫ ≤ 0)
    (E1 : 0 < ⟪F.N 1, x 6 - x 4⟫) (W1 : ⟪F.N 1, k0vb_w x⟫ ≤ 0)
    (E5 : 0 < ⟪F.N 5, x 6 - x 4⟫) (W5 : ⟪F.N 5, k0vb_w x⟫ ≤ 0)
    (E2 : ⟪F.N 2, x 6 - x 4⟫ ≤ 0) (W2 : 0 ≤ ⟪F.N 2, k0vb_w x⟫)
    (hn2 : ⟪F.N 2, x 6 - x 4⟫ < 0 ∨ 0 < ⟪F.N 2, k0vb_w x⟫)
    (E6 : ⟪F.N 6, x 6 - x 4⟫ ≤ 0) (W6 : 0 < ⟪F.N 6, k0vb_w x⟫)
    (hne : vmC x / vmB x ≠ vmBe x / vmGa x) : Gen.LexAny F := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have hr : 0 < vmB x * vmBe x / (2 * vmGa x) := by positivity
  have hC2 : 0 < vmC x / 2 := half_pos hC
  refine lexAny_of_vbc5_g F hc hRA hdec ?_ ?_ ?_ ?_ ?_ hne
  · rw [k0vb_inner_vbU hB.ne' hGa.ne']
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hC2.le W0, mul_pos hr E0]
  · rw [k0vb_inner_vbU hB.ne' hGa.ne']
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hC2.le W1, mul_pos hr E1]
  · rw [k0vb_inner_vbU hB.ne' hGa.ne']
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hC2.le W5, mul_pos hr E5]
  · rw [k0vb_inner_vbU hB.ne' hGa.ne']
    rcases hn2 with h | h
    · nlinarith [mul_nonneg hC2.le W2, mul_pos hr (neg_pos.2 h)]
    · nlinarith [mul_pos hC2 h, mul_nonneg hr.le (neg_nonneg.2 E2)]
  · rw [k0vb_inner_vbU hB.ne' hGa.ne']
    nlinarith [mul_pos hC2 W6, mul_nonneg hr.le (neg_nonneg.2 E6)]

theorem k0vb_E (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, x 6 - x 4⟫ = F.f k (x 6) - F.f k (x 4) := F.inner_sub k 6 4

theorem k0vb_W (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, k0vb_w x⟫ = 2 * (F.f k (x 3) - F.f k (x 4)) - (F.f k (x 6) - F.f k (x 4)) := by
  unfold k0vb_w
  rw [inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

theorem k0vb_f15e (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 1, x 6 - x 4⟫ ∧ 0 < ⟪F.N 5, x 6 - x 4⟫ := by
  constructor
  · rw [k0vb_E, F.zero 1 6 (by decide)]; linarith [F.neg 1 4 (by decide)]
  · rw [k0vb_E, F.zero 5 6 (by decide)]; linarith [F.neg 5 4 (by decide)]

theorem k0vb_f6 (F : S0xFac 9 s0x_S24 x) {mu g : ℝ} (hg : 0 < g) (hmu1 : 1 ≤ mu)
    (hmu : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4)) :
    ⟪F.N 6, x 6 - x 4⟫ ≤ 0 ∧ 0 < ⟪F.N 6, k0vb_w x⟫ := by
  have e := congrArg (fun w => ⟪F.N 6, w⟫) hmu
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [F.inner_sub, F.inner_sub, F.inner_sub] at e
  rw [F.zero 6 2 (by decide), F.zero 6 5 (by decide)] at e
  have n4 := F.neg 6 4 (by decide)
  have n6 := F.neg 6 6 (by decide)
  refine ⟨?_, ?_⟩
  · rw [k0vb_E]
    by_contra h; push Not at h
    nlinarith [mul_pos hg h, mul_nonneg (sub_nonneg.2 hmu1) (neg_nonneg.2 n4.le)]
  · rw [k0vb_W, F.zero 6 3 (by decide)]
    linarith

theorem k0vb_f2 (F : S0xFac 9 s0x_S24 x) {s t mu g : ℝ} (hg : 0 < g) (hmu1 : 1 ≤ mu) (hs1 : s ≤ 1)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hmu : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4)) :
    ⟪F.N 2, x 6 - x 4⟫ ≤ 0 ∧ 0 ≤ ⟪F.N 2, k0vb_w x⟫ ∧
      (s < 1 ∨ 1 < mu → 0 < ⟪F.N 2, k0vb_w x⟫) := by
  have e := congrArg (fun w => ⟪F.N 2, w⟫) hmu
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [F.inner_sub, F.inner_sub, F.inner_sub] at e
  rw [F.zero 2 2 (by decide), F.zero 2 5 (by decide)] at e
  have d := congrArg (fun w => ⟪F.N 2, w⟫) hdec
  simp only [inner_add_right, real_inner_smul_right] at d
  rw [F.inner_sub, F.inner_sub, F.inner_sub] at d
  rw [F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at d
  have n4 := F.neg 2 4 (by decide)
  have hE : F.f 2 (x 6) - F.f 2 (x 4) ≤ 0 := by
    by_contra h; push Not at h
    nlinarith [mul_pos hg h, mul_nonneg (sub_nonneg.2 hmu1) (neg_nonneg.2 n4.le)]
  refine ⟨by rw [k0vb_E]; exact hE, ?_, ?_⟩
  · rw [k0vb_W]
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 n4.le)]
  · intro h
    rw [k0vb_W]
    rcases h with h | h
    · nlinarith [mul_pos (sub_pos.2 h) (neg_pos.2 n4)]
    · have hE' : F.f 2 (x 6) - F.f 2 (x 4) < 0 := by
        by_contra h'; push Not at h'
        nlinarith [mul_nonneg hg.le h', mul_pos (sub_pos.2 h) (neg_pos.2 n4)]
      nlinarith [mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 n4.le)]

/-! ### K0 coordinate layer -/

theorem k0vb_pos (F : S0xFac 9 s0x_S24 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) :
    0 < a1 ∧ 0 < b1 ∧ 0 < c1 ∧ 0 < a2 ∧ 0 < b2 ∧ 0 < g ∧ 0 < p ∧ 0 < q := by
  have hx5' : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [hx5]; simp
  exact ⟨k0fc_coefA F 1 a1 b1 c1 hx1 (by decide), k0fc_coefB F 1 a1 b1 c1 hx1 (by decide),
    k0fc_coefC F 1 a1 b1 c1 hx1 (by decide), k0fc_coefA F 2 a2 b2 g hx2 (by decide),
    k0fc_coefB F 2 a2 b2 g hx2 (by decide), k0fc_coefC F 2 a2 b2 g hx2 (by decide),
    k0fc_coefA F 5 p q 0 hx5' (by decide), k0fc_coefB F 5 p q 0 hx5' (by decide)⟩

theorem k0vb_coords (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ∃ a1 b1 c1 a2 b2 g p q : ℝ,
      x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4) ∧
      x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4) ∧
      x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) := by
  have s1 := vm_span F hc hRA hdec (x 1 - x 4)
  have s2 := vm_span F hc hRA hdec (x 2 - x 4)
  have s5 := vm_span F hc hRA hdec (x 5 - x 4)
  have ha := hc.1
  have hb := hc.2
  rw [real_inner_comm] at ha hb
  have h56 : ⟪x 5 - x 4, x 6 - x 4⟫ = 0 := by
    have e : x 5 - x 4 = (x 5 - x 0) - (x 4 - x 0) := by abel
    rw [e, inner_sub_left, hb, ha]; ring
  rw [h56, zero_div, zero_smul, add_zero] at s5
  exact ⟨_, _, _, _, _, _, _, _, s1, s2, s5⟩

theorem k0vb_A4 (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) (h4 : 1 ≤ oblX0 x 4) :
    0 ≤ (1 - c1) * b2 + (g - 1) * b1 := by
  obtain ⟨-, -, hD⟩ := k0fc_frame_facts F h3
  obtain ⟨-, hF06, -⟩ := k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨v4, -, -, -⟩ := k0ws_obl_vals hD a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  exact k0ws_a4 a1 b1 c1 a2 b2 g hF06 (by rw [← v4]; exact h4)

theorem k0vb_vm (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a2 b2 g : ℝ)
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4)) :
    vmGa x = g ∧ vmBe x = b2 := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨h03, h06, h36⟩ := h3
  have h60 : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h06
  have h63 : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h36
  have h30 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h03
  have e6 : ⟪x 2 - x 4, x 6 - x 4⟫ = g * vmC x := by
    rw [hx2]; simp only [inner_add_left, real_inner_smul_left, h06, h36]; unfold vmC; ring
  have e3 : ⟪x 2 - x 4, x 3 - x 4⟫ = b2 * vmB x := by
    rw [hx2]; simp only [inner_add_left, real_inner_smul_left, h03, h63]; unfold vmB; ring
  constructor
  · unfold vmGa; rw [e6]; field_simp
  · unfold vmBe; rw [e3]; field_simp

theorem k0vb_mu_of_kJ (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a2 b2 g p q : ℝ)
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) (hp : 0 < p)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    ∃ mu : ℝ, a2 = mu * p ∧ b2 = mu * q := by
  obtain ⟨-, -, hD⟩ := k0fc_frame_facts F h3
  have h5 : x 5 - x 6 = p • (x 0 - x 4) + q • (x 3 - x 4) + (-1 : ℝ) • (x 6 - x 4) := by
    rw [show x 5 - x 6 = (x 5 - x 4) - (x 6 - x 4) by abel, hx5]; module
  have h2 : x 2 - x 6 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + (g - 1) • (x 6 - x 4) := by
    rw [show x 2 - x 6 = (x 2 - x 4) - (x 6 - x 4) by abel, hx2]; module
  have h4 : x 4 - x 6 = (0 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (-1 : ℝ) • (x 6 - x 4) := by
    rw [show x 4 - x 6 = -(x 6 - x 4) by abel]; module
  rw [h5, h2, h4, k0ws_det3_coord] at hkJ
  have hcd := (mul_eq_zero.1 hkJ).resolve_left hD
  simp only [k0ws_cd] at hcd
  have hpb : p * b2 = q * a2 := by nlinarith [hcd]
  refine ⟨a2 / p, ?_, ?_⟩
  · field_simp
  · field_simp; linarith

/-! ### Corner lemmas -/

theorem k0vb_inner_all (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) (i : Fin 7) :
    ⟪x i - x 4, x 0 - x 4⟫ = k0fc_cA a1 a2 p i * ⟪x 0 - x 4, x 0 - x 4⟫ ∧
    ⟪x i - x 4, x 3 - x 4⟫ = k0fc_cB b1 b2 q i * ⟪x 3 - x 4, x 3 - x 4⟫ ∧
    ⟪x i - x 4, x 6 - x 4⟫ = k0fc_cC c1 g i * ⟪x 6 - x 4, x 6 - x 4⟫ := by
  obtain ⟨h03, h06, h36⟩ := h3
  have h30 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h03
  have h60 : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h06
  have h63 : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h36
  rw [k0fc_hv_all a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 i]
  simp only [inner_add_left, real_inner_smul_left, h03, h06, h30, h36, h60, h63]
  refine ⟨by ring, by ring, by ring⟩

theorem k0vb_cA_nn {a1 a2 p : ℝ} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ p) (i : Fin 7) :
    0 ≤ k0fc_cA a1 a2 p i := by
  fin_cases i <;> simp [k0fc_cA] <;> assumption

theorem k0vb_cB_nn {b1 b2 q : ℝ} (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ q) (i : Fin 7) :
    0 ≤ k0fc_cB b1 b2 q i := by
  fin_cases i <;> simp [k0fc_cB] <;> assumption

theorem k0vb_cC_nn {c1 g : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ g) (i : Fin 7) :
    0 ≤ k0fc_cC c1 g i := by
  fin_cases i <;> simp [k0fc_cC] <;> assumption

theorem k0vb_cA_lt {a1 a2 p : ℝ} (h1 : a1 < 1) (h2 : a2 < 1) (h3 : p < 1) (i : Fin 7) (hi : i ≠ 0) :
    k0fc_cA a1 a2 p i < 1 := by
  fin_cases i <;> simp [k0fc_cA] at hi ⊢ <;> assumption

theorem k0vb_cC_lt {c1 g : ℝ} (h1 : c1 < 1) (h2 : g < 1) (i : Fin 7) (hi : i ≠ 6) :
    k0fc_cC c1 g i < 1 := by
  fin_cases i <;> simp [k0fc_cC] at hi ⊢ <;> assumption

theorem k0vb_cA_pos {a1 a2 p : ℝ} (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < p) (i : Fin 7)
    (hi4 : i ≠ 4) (hi6 : i ≠ 6) (hi3 : i ≠ 3) : 0 < k0fc_cA a1 a2 p i := by
  fin_cases i <;> simp [k0fc_cA] at hi4 hi6 hi3 ⊢ <;> assumption

theorem k0vb_cB_pos {b1 b2 q : ℝ} (h1 : 0 < b1) (h2 : 0 < b2) (h3 : 0 < q) (i : Fin 7)
    (hi4 : i ≠ 4) (hi0 : i ≠ 0) (hi6 : i ≠ 6) : 0 < k0fc_cB b1 b2 q i := by
  fin_cases i <;> simp [k0fc_cB] at hi4 hi0 hi6 ⊢ <;> assumption

theorem k0vb_cornA (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hc1 : c1 < 1) (hg : g < 1) (hq : 1 < q) : K0CornA x := by
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨hα, hβ, -⟩ := k0fc_frame_facts F h3
  have hγ : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := (vm_ABC_pos F).2.2
  have I := k0vb_inner_all h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi4 hi6 hi3
    rw [(I i).1]
    exact mul_pos (k0vb_cA_pos pa1 pa2 pp i hi4 hi6 hi3) hα
  · intro i
    rw [(I i).2.2, (I i).2.1]
    exact ⟨mul_nonneg (k0vb_cC_nn pc1.le pg.le i) hγ.le, mul_nonneg (k0vb_cB_nn pb1.le pb2.le pq.le i) hβ.le⟩
  · intro i hi
    rw [(I i).2.2]
    have := k0vb_cC_lt hc1 hg i hi
    nlinarith
  · refine ⟨5, ?_⟩
    rw [(I 5).2.1]
    have : k0fc_cB b1 b2 q 5 = q := by simp [k0fc_cB]
    rw [this]; nlinarith

theorem k0vb_cornB (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (ha1 : a1 < 1) (ha2 : a2 < 1) (hp : p < 1) (hg : 1 < g) : K0CornB x := by
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨hα, hβ, -⟩ := k0fc_frame_facts F h3
  have hγ : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := (vm_ABC_pos F).2.2
  have I := k0vb_inner_all h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi4 hi0 hi6
    rw [(I i).2.1]
    exact mul_pos (k0vb_cB_pos pb1 pb2 pq i hi4 hi0 hi6) hβ
  · intro i
    rw [(I i).1, (I i).2.2]
    exact ⟨mul_nonneg (k0vb_cA_nn pa1.le pa2.le pp.le i) hα.le, mul_nonneg (k0vb_cC_nn pc1.le pg.le i) hγ.le⟩
  · intro i hi
    rw [(I i).1]
    have := k0vb_cA_lt ha1 ha2 hp i hi
    nlinarith
  · refine ⟨2, ?_⟩
    rw [(I 2).2.2]
    have : k0fc_cC c1 g 2 = g := by simp [k0fc_cC]
    rw [this]; nlinarith

theorem k0_g_ge1 (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hq : 1 < q) (h4 : 1 ≤ oblX0 x 4) (hA : ¬ K0CornA x) : 1 ≤ g := by
  by_contra hg; push Not at hg
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have hA4 := k0vb_A4 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 h4
  have hc1 : 1 ≤ c1 := by
    by_contra hc; push Not at hc
    exact hA (k0vb_cornA F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hc hg hq)
  nlinarith [mul_nonneg (sub_nonneg.2 hc1) pb2.le, mul_pos (sub_pos.2 hg) pb1]

theorem k0_a2_ge1 (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q mu : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (ha1 : a1 < 1) (hg : 1 < g) (hB : ¬ K0CornB x) (hmu : 1 ≤ mu) (hp1 : p ≤ 1)
    (ha2 : a2 = mu * p) : 1 ≤ a2 := by
  by_contra h; push Not at h
  have hp : 1 ≤ p := by
    by_contra hp; push Not at hp
    exact hB (k0vb_cornB F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 ha1 h hp hg)
  have : p = 1 := le_antisymm hp1 hp
  rw [this] at ha2
  linarith

/-! ### Identities in the oblique frame at `x 1` -/

theorem k0vb_mu_B3 (F : S0xFac 9 s0x_S24 x) {mu g : ℝ}
    (hmu : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4)) :
    mu * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) = oblX0 x 4 := by
  have ev := fun (k : Fin 9) (v : Fin 7) => Minimality.T24.M4.fac_eval F k v
  have e5 := congrArg (fun w => ⟪F.N 5, w⟫) hmu
  simp only [inner_add_right, real_inner_smul_right] at e5
  rw [F.inner_sub, F.inner_sub, F.inner_sub] at e5
  rw [ev 5 4, ev 5 5, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e5
  have e1 := congrArg (fun w => ⟪F.N 1, w⟫) hmu
  simp only [inner_add_right, real_inner_smul_right] at e1
  rw [F.inner_sub, F.inner_sub, F.inner_sub] at e1
  rw [ev 1 4, ev 1 5, F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e1
  have hφ : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have hψ : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  have Ea : -oblX0 x 4 = mu * (oblX0 x 5 - oblX0 x 4) - g * oblX0 x 4 := by
    apply mul_left_cancel₀ hφ.ne
    linear_combination e5
  have Eb : 1 - oblX2 x 4 = mu * (oblX2 x 5 - oblX2 x 4) - g * oblX2 x 4 := by
    apply mul_left_cancel₀ hψ.ne
    linear_combination e1
  linear_combination (-(oblX0 x 4)) * Eb + oblX2 x 4 * Ea

theorem k0_mu_DK (F : S0xFac 9 s0x_S24 x) {mu g : ℝ}
    (hmu : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4)) :
    k0DK x = (1 - mu) * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) := by
  have := k0vb_mu_B3 F hmu
  unfold k0DK; linear_combination this

theorem k0_c4_gt1_of_c5 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (ht1 : t < 1) (hst : 1 < s + t)
    (hB1 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hc : oblX6 x 3 ≤ oblX6 x 5) : 1 < oblX6 x 4 := by
  obtain ⟨-, -, hc3⟩ := e26L_coords F hdec
  have hK := k0_Kaff_zero F hkJ
  unfold k0Kaff at hK
  have ha4 := vm_a4_pos F
  have hc4 : 0 < oblX6 x 4 := (Minimality.T24.M4.type24OfFac F).X6_pos (v := 4) (by decide)
  by_contra h; push Not at h
  have id : oblX0 x 4 * (oblX6 x 5 - oblX6 x 3) =
      -oblX6 x 4 * oblX0 x 4 * (s + t - 1) - (1 - oblX6 x 4) * (1 - t) *
        (oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) -
      oblX6 x 4 * (1 - t) * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) := by
    rw [hc3]
    linear_combination (-(1 - t) * oblX6 x 4) * hK
  have t1 : 0 < oblX6 x 4 * oblX0 x 4 * (s + t - 1) := mul_pos (mul_pos hc4 ha4) (by linarith)
  have t2 : 0 ≤ (1 - oblX6 x 4) * (1 - t) * (oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hB1.le
  have t3 : 0 < oblX6 x 4 * (1 - t) * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) :=
    mul_pos (mul_pos hc4 (by linarith)) hB3
  nlinarith [mul_nonneg ha4.le (sub_nonneg.2 hc)]

/-! ### Facet signs in the K0 frame -/

theorem k0vb_f1w (F : S0xFac 9 s0x_S24 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) (hg : 1 ≤ g) :
    ⟪F.N 1, k0vb_w x⟫ < 0 := by
  obtain ⟨hF04, hF06, hF03, hF13, hF54, hF71, hF66⟩ := k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have L1 := k0fc_f_lin F 1 1 a1 b1 c1 hx1
  rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at L1
  have n4 := F.neg 1 4 (by decide)
  have key : 0 < b2 * (a1 + c1 - 1) := by
    have : b2 * (a1 + c1 - 1) = (a1 * b2 - a2 * b1 - b1 * g + b1 + b2 * c1 - b2) + b1 * (a2 + g - 1) := by ring
    rw [this]; nlinarith [mul_pos pb1 pa2, mul_nonneg pb1.le (sub_nonneg.2 hg)]
  have hs : 0 < a1 + c1 - 1 := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg pb2.le (neg_nonneg.2 h)]
  rw [k0vb_W, F.zero 1 6 (by decide)]
  by_contra hG; push Not at hG
  nlinarith [mul_neg_of_neg_of_pos n4 (by linarith : (0 : ℝ) < 2 * (a1 + c1 - 1) + b1),
    mul_nonneg pb1.le hG]

theorem k0vb_f5w (F : S0xFac 9 s0x_S24 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hA4 : 0 ≤ (1 - c1) * b2 + (g - 1) * b1) (hg : 1 ≤ g) :
    ⟪F.N 5, k0vb_w x⟫ < 0 := by
  obtain ⟨hF04, hF06, hF03, hF13, hF54, hF71, hF66⟩ := k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have L1 := k0fc_f_lin F 5 1 a1 b1 c1 hx1
  have L2 := k0fc_f_lin F 5 2 a2 b2 g hx2
  rw [F.zero 5 1 (by decide), F.zero 5 6 (by decide)] at L1
  rw [F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at L2
  have n4 := F.neg 5 4 (by decide)
  have hy : 0 ≤ (1 - c1) * a2 + (g - 1) * a1 := by
    by_cases hc : c1 ≤ 1
    · nlinarith [mul_nonneg (sub_nonneg.2 hc) pa2.le, mul_nonneg (sub_nonneg.2 hg) pa1.le]
    · push Not at hc
      have : b1 * ((1 - c1) * a2 + (g - 1) * a1) =
          a1 * ((1 - c1) * b2 + (g - 1) * b1) + (c1 - 1) * (a1 * b2 - a2 * b1) := by ring
      have h2 : 0 ≤ b1 * ((1 - c1) * a2 + (g - 1) * a1) := by
        rw [this]; nlinarith [mul_nonneg pa1.le hA4, mul_pos (sub_pos.2 hc) hF54]
      by_contra h; push Not at h
      nlinarith [mul_neg_of_pos_of_neg pb1 h]
  rw [k0vb_W, F.zero 5 6 (by decide)]
  by_contra hG; push Not at hG
  -- F54 * W = -m (2 y + F54), m = -f4
  have key : (a1 * b2 - a2 * b1) * (2 * (F.f 5 (x 3) - F.f 5 (x 4)) - (0 - F.f 5 (x 4))) =
      F.f 5 (x 4) * (2 * ((1 - c1) * a2 + (g - 1) * a1) + (a1 * b2 - a2 * b1)) := by
    linear_combination (-2 * a1) * L2 + (2 * a2) * L1
  nlinarith [mul_neg_of_neg_of_pos n4 (by linarith : (0 : ℝ) < 2 * ((1 - c1) * a2 + (g - 1) * a1) + (a1 * b2 - a2 * b1)),
    mul_nonneg hF54.le hG]

theorem k0vb_f0 (F : S0xFac 9 s0x_S24 x) (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0)
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (h : (a1 < 1 ∧ 1 ≤ a2) ∨ (1 < oblX6 x 4 ∧ oblX6 x 4 < oblX6 x 3)) :
    0 < ⟪F.N 0, x 6 - x 4⟫ ∧ ⟪F.N 0, k0vb_w x⟫ < 0 := by
  obtain ⟨hF04, hF06, hF03, hF13, hF54, hF71, hF66⟩ := k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have L1 := k0fc_f_lin F 0 1 a1 b1 c1 hx1
  have L2 := k0fc_f_lin F 0 2 a2 b2 g hx2
  rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide)] at L1
  rw [F.zero 0 2 (by decide), F.zero 0 0 (by decide)] at L2
  have n4 := F.neg 0 4 (by decide)
  have hXY : 0 < b2 * (1 - a1) + b1 * (a2 - 1) ∧ 0 ≤ g * (1 - a1) + c1 * (a2 - 1) := by
    rcases h with ⟨ha1, ha2⟩ | ⟨hc4, hc43⟩
    · constructor
      · nlinarith [mul_pos pb2 (sub_pos.2 ha1), mul_nonneg pb1.le (sub_nonneg.2 ha2)]
      · nlinarith [mul_pos pg (sub_pos.2 ha1), mul_nonneg pc1.le (sub_nonneg.2 ha2)]
    · obtain ⟨-, v3, v4, -⟩ := k0ws_obl_vals hD a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
      rw [v4, lt_div_iff₀ hF06] at hc4
      rw [v4, v3, div_lt_div_iff_of_pos_right hF06] at hc43
      constructor <;> nlinarith
  obtain ⟨hX, hY⟩ := hXY
  have e6 : (b2 * c1 - b1 * g) * (F.f 0 (x 6) - F.f 0 (x 4)) =
      (-F.f 0 (x 4)) * (b2 * (1 - a1) + b1 * (a2 - 1)) := by
    linear_combination (-b2) * L1 + b1 * L2
  have e3 : (b2 * c1 - b1 * g) * (F.f 0 (x 3) - F.f 0 (x 4)) =
      F.f 0 (x 4) * (g * (1 - a1) + c1 * (a2 - 1)) := by
    linear_combination g * L1 - c1 * L2
  refine ⟨?_, ?_⟩
  · rw [k0vb_E]
    by_contra hE; push Not at hE
    nlinarith [mul_pos (neg_pos.2 n4) hX, mul_nonneg hF04.le (neg_nonneg.2 hE)]
  · rw [k0vb_W]
    by_contra hG; push Not at hG
    nlinarith [mul_neg_of_neg_of_pos n4 (by linarith : (0 : ℝ) < 2 * (g * (1 - a1) + c1 * (a2 - 1)) + (b2 * (1 - a1) + b1 * (a2 - 1))),
      mul_nonneg hF04.le hG]

/-! ### The dispatch -/

theorem k0G1_split (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1) (hst : 1 < s + t)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : 1 ≤ oblX0 x 4) (hDK : k0DK x ≤ 0)
    (hB1 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hcorner : ¬ K0CornerOK x) (hg1 : vmGa x ≠ 1) (hS : ¬ (s = 1 ∧ k0DK x = 0))
    (hne : vmC x / vmB x ≠ vmBe x / vmGa x) : Gen.LexAny F ∨ Gen.AnyFaceChord F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5⟩ := k0vb_coords F hc hRA hdec
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  obtain ⟨hq1, hp1, hpq⟩ := k0ws_pq h3 hα hβ hx5 hdec hs ht ht1 hs1
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq'⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2, hb2⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  have hmu : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2]; module
  obtain ⟨hGa, hBe⟩ := k0vb_vm F h3 a2 b2 g hx2
  have hDKe := k0_mu_DK F hmu
  have hmu1 : 1 ≤ mu := by
    by_contra h; push Not at h
    nlinarith [mul_pos (sub_pos.2 h) hB3]
  have hA : ¬ K0CornA x := fun h => hcorner (Or.inl ⟨h3, Or.inl h⟩)
  have hB : ¬ K0CornB x := fun h => hcorner (Or.inl ⟨h3, Or.inr (Or.inl h)⟩)
  have hg1' : 1 ≤ g := k0_g_ge1 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hq1 h4 hA
  have hgne : g ≠ 1 := by rw [← hGa]; exact hg1
  have hg2 : 1 < g := lt_of_le_of_ne hg1' (Ne.symm hgne)
  by_cases hsub : 1 ≤ a1 ∧ (oblX6 x 3 ≤ oblX6 x 4 ∨ oblX6 x 5 < oblX6 x 3)
  · right
    exact k0G1_window_sub F h3 hdec hs ht ht1 hs1 h4 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hsub.1 hg2 hsub.2
  · left
    have hf0 : 0 < ⟪F.N 0, x 6 - x 4⟫ ∧ ⟪F.N 0, k0vb_w x⟫ < 0 := by
      refine k0vb_f0 F hD a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 ?_
      by_cases ha1 : a1 < 1
      · exact Or.inl ⟨ha1, k0_a2_ge1 F h3 a1 b1 c1 a2 b2 g p q mu hx1 hx2 hx5 ha1 hg2 hB hmu1 hp1 ha2⟩
      · right
        push Not at ha1
        have hP : ¬ (oblX6 x 3 ≤ oblX6 x 4 ∨ oblX6 x 5 < oblX6 x 3) := fun h => hsub ⟨ha1, h⟩
        push Not at hP
        exact ⟨k0_c4_gt1_of_c5 F hdec hkJ ht1 hst hB1 hB3 hP.2, hP.1⟩
    have hA4 := k0vb_A4 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 h4
    obtain ⟨hE1, hE5⟩ := k0vb_f15e F
    have hW1 := k0vb_f1w F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hg1'
    have hW5 := k0vb_f5w F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hA4 hg1'
    obtain ⟨hE2, hW2, hS2⟩ := k0vb_f2 F pg hmu1 hs1 hdec hmu
    obtain ⟨hE6, hW6⟩ := k0vb_f6 F pg hmu1 hmu
    have hs2 : s < 1 ∨ 1 < mu := by
      by_cases hs' : s < 1
      · exact Or.inl hs'
      · right
        have hs'' : s = 1 := le_antisymm hs1 (not_lt.1 hs')
        have hne0 : k0DK x ≠ 0 := fun h => hS ⟨hs'', h⟩
        have hlt : k0DK x < 0 := lt_of_le_of_ne hDK hne0
        by_contra h; push Not at h
        nlinarith [mul_nonneg (sub_nonneg.2 h) hB3.le]
    have hW2' := hS2 hs2
    refine lexAny_of_vbc5_cone F hc hRA hdec (by rw [hBe]; exact pb2) (by rw [hGa]; exact pg)
      hf0.1 hf0.2.le hE1 hW1.le hE5 hW5.le hE2 hW2 (Or.inr hW2') hE6 hW6 hne
