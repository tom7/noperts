module

public import Minimality.Type24OffOB1K0W

/-!
# Type24OffOB1K0VBC

Right-angle chord-64 residue of ResK0K: Carbon A125 V_BC cell theorem (nopert229 notes/RISK-OFFOB1-1201.md A125 CHECK: 1655 cell points + ~70000 extreme fresh points, every step EXACT).  On the cell c3 > c4 > 1, b3 > b4, a3 > a4, s <= 1, Delta_K < 0 (K_aff = 0, right angle), off the tie C/B = beta_2/gamma_2 (hne), the metric-weighted view V_BC = lex(C e_B - lambda_* B e_C, -+e_A, +e_B), lambda_* = (beta_2/gamma_2 + C/B)/2, closes with rim 0,4,6,2 (C/B > beta_2/gamma_2) or 0,2,3,4 (C/B < beta_2/gamma_2).  lexAny_of_vbc_gt, lexAny_of_vbc_lt, lexAny_of_vbc.  Lint: hs, ht0, hst, hB3 unused (kept: target statement).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- `lambda_* = (1/2)(beta_2/gamma_2 + C/B)` of the view `V_BC` (A125 Section 1C). -/
noncomputable def vbLam (x : Fin 7 → ℝ³) : ℝ := (vmBe x / vmGa x + vmC x / vmB x) / 2
/-- Level-1 vector `C e_B - lambda_* B e_C` of `V_BC` (`e_B = x3 - x4`, `e_C = x6 - x4`). -/
noncomputable def vbU (x : Fin 7 → ℝ³) : ℝ³ := vmC x • (x 3 - x 4) - (vbLam x * vmB x) • (x 6 - x 4)
/-- Levels of `V_BC` with `sig = -1`: `lex(vbU, -e_A, +e_B)`. -/
def vbL1 : Fin 3 → Lev := ![.free, .pair 4 0, .pair 3 4]
/-- Levels of `V_BC` with `sig = +1`: `lex(vbU, +e_A, +e_B)`. -/
def vbL2 : Fin 3 → Lev := ![.free, .pair 0 4, .pair 3 4]
noncomputable def vbFr (x : Fin 7 → ℝ³) : Fin 3 → ℝ³ := ![vbU x, 0, 0]
/-- Rim of case `C/B > beta_2/gamma_2` (4-cycle `0, 4, 6, 2`). -/
def vbRim1 : ZMod 4 → Fin 7 := ![0, 4, 6, 2]
/-- Rim of case `C/B < beta_2/gamma_2` (4-cycle `0, 2, 3, 4`). -/
def vbRim2 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]


theorem vb_pair (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, vbU x⟫ = vmC x * (F.f k (x 3) - F.f k (x 4)) - vbLam x * vmB x * (F.f k (x 6) - F.f k (x 4)) := by
  unfold vbU
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

theorem vb_be_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < vmBe x := by
  have e4 := vm_expand F hc hRA hdec 4 2
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
  have f4x3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  have f4x2 : F.f 4 (x 2) < 0 := F.neg 4 2 (by decide)
  have hb : vmBe x = ⟪x 2 - x 4, x 3 - x 4⟫ / vmB x := rfl
  rw [← hb] at e4
  by_contra hn
  nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (neg_nonneg.2 f4x3.le)]

theorem vb_lam_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < vbLam x := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have := vm_gamma_pos F hc hRA hdec
  have := vb_be_pos F hc hRA hdec
  unfold vbLam; positivity

theorem vb_lam_lt (hg : vmBe x / vmGa x < vmC x / vmB x) :
    vmBe x / vmGa x < vbLam x ∧ vbLam x < vmC x / vmB x := by
  unfold vbLam; constructor <;> linarith

theorem vb_lam_gt (hl : vmC x / vmB x < vmBe x / vmGa x) :
    vmC x / vmB x < vbLam x ∧ vbLam x < vmBe x / vmGa x := by
  unfold vbLam; constructor <;> linarith

theorem vb_f0 (F : S0xFac 9 s0x_S24 x) (hl0 : 0 < vbLam x) (hc4 : 1 < oblX6 x 4)
    (hc34 : oblX6 x 4 < oblX6 x 3) : ⟪F.N 0, vbU x⟫ < 0 := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have e4 := fac_eval F 0 4
  have e3 := fac_eval F 0 3
  rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e4 e3
  have f6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  rw [vb_pair, e3, e4]
  have hp : 0 < vmC x * (oblX6 x 3 - oblX6 x 4) + vbLam x * vmB x * (oblX6 x 4 - 1) := by
    nlinarith [mul_pos hC (sub_pos.2 hc34), mul_pos (mul_pos hl0 hB) (sub_pos.2 hc4)]
  nlinarith [mul_pos (neg_pos.2 f6) hp]

theorem vb_f1 (F : S0xFac 9 s0x_S24 x) (hl0 : 0 < vbLam x) (hb34 : oblX2 x 4 < oblX2 x 3) :
    ⟪F.N 1, vbU x⟫ < 0 := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have e4 := fac_eval F 1 4
  have e3 := fac_eval F 1 3
  rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e4 e3
  have f2 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  have f4 : F.f 1 (x 4) < 0 := F.neg 1 4 (by decide)
  have hb4 : 0 < oblX2 x 4 := by
    by_contra hn
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (neg_nonneg.2 f2.le)]
  rw [vb_pair, e3, e4, F.zero 1 6 (by decide)]
  have hp : 0 < vmC x * (oblX2 x 3 - oblX2 x 4) + vbLam x * vmB x * oblX2 x 4 := by
    nlinarith [mul_pos hC (sub_pos.2 hb34), mul_pos (mul_pos hl0 hB) hb4]
  nlinarith [mul_pos (neg_pos.2 f2) hp]

theorem vb_f5 (F : S0xFac 9 s0x_S24 x) (hl0 : 0 < vbLam x) (ha34 : oblX0 x 4 < oblX0 x 3) :
    ⟪F.N 5, vbU x⟫ < 0 := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have e4 := fac_eval F 5 4
  have e3 := fac_eval F 5 3
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e4 e3
  have f0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have ha4 := vm_a4_pos F
  rw [vb_pair, e3, e4, F.zero 5 6 (by decide)]
  have hp : 0 < vmC x * (oblX0 x 3 - oblX0 x 4) + vbLam x * vmB x * oblX0 x 4 := by
    nlinarith [mul_pos hC (sub_pos.2 ha34), mul_pos (mul_pos hl0 hB) ha4]
  nlinarith [mul_pos (neg_pos.2 f0) hp]

theorem vb_f2_g (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hDK : k0DK x ≤ 0) (hl0 : 0 < vbLam x) (hs1 : s ≤ 1)
    (hstr : s < 1 ∨ k0DK x < 0) : 0 < ⟪F.N 2, vbU x⟫ := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have f6 : F.f 2 (x 6) < 0 := F.neg 2 6 (by decide)
  have S := k0_S48_2 F hkJ
  have hcn : F.f 2 (x 6) - F.f 2 (x 4) ≤ 0 := by
    rw [← F.inner_sub]
    by_contra hn
    nlinarith [mul_pos (vm_a5_pos F) (not_le.1 hn), mul_nonneg (neg_nonneg.2 hDK) (neg_pos.2 f6).le]
  have h := congrArg (fun w => ⟪F.N 2, w⟫) hdec
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
  rw [F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at h
  have e3 : F.f 2 (x 3) = s * F.f 2 (x 4) := by linarith
  rw [vb_pair, e3]
  rcases hstr with h1 | h1
  · nlinarith [mul_pos (sub_pos.2 h1) (neg_pos.2 f4), mul_pos hC (mul_pos (sub_pos.2 h1) (neg_pos.2 f4)),
      mul_nonneg (mul_pos hl0 hB).le (neg_nonneg.2 hcn)]
  · have hcn' : F.f 2 (x 6) - F.f 2 (x 4) < 0 := by
      rw [← F.inner_sub]
      by_contra hn
      nlinarith [mul_nonneg (vm_a5_pos F).le (not_lt.1 hn), mul_pos (neg_pos.2 h1) (neg_pos.2 f6)]
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 f4.le), mul_nonneg hC.le (mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 f4.le)),
      mul_pos (mul_pos hl0 hB) (neg_pos.2 hcn')]

theorem vb_f2 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hDK : k0DK x < 0) (hl0 : 0 < vbLam x) (hs1 : s ≤ 1) : 0 < ⟪F.N 2, vbU x⟫ :=
  vb_f2_g F hkJ hdec hDK.le hl0 hs1 (Or.inr hDK)

theorem vb_f3 (F : S0xFac 9 s0x_S24 x) (hl0 : 0 < vbLam x) : 0 < ⟪F.N 3, vbU x⟫ := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have f6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  rw [vb_pair, F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
  nlinarith [mul_pos (mul_pos hl0 hB) (neg_pos.2 f6)]

theorem vb_f4 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, vbU x⟫ < 0 := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  rw [vb_pair, F.zero 4 4 (by decide), F.zero 4 6 (by decide)]
  nlinarith [mul_pos hC (neg_pos.2 f3)]

theorem vb_f6_g (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hDK : k0DK x ≤ 0) (hl0 : 0 < vbLam x) : 0 < ⟪F.N 6, vbU x⟫ := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have f6 : F.f 6 (x 6) < 0 := F.neg 6 6 (by decide)
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have S := k0_S48_6 F hkJ
  have hcn : F.f 6 (x 6) - F.f 6 (x 4) ≤ 0 := by
    rw [← F.inner_sub]
    by_contra hn
    nlinarith [mul_pos (vm_a5_pos F) (not_le.1 hn), mul_nonneg (neg_nonneg.2 hDK) (neg_pos.2 f6).le]
  rw [vb_pair, F.zero 6 3 (by decide)]
  nlinarith [mul_pos hC (neg_pos.2 f4), mul_nonneg (mul_pos hl0 hB).le (neg_nonneg.2 hcn)]

theorem vb_f6 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hDK : k0DK x < 0) (hl0 : 0 < vbLam x) : 0 < ⟪F.N 6, vbU x⟫ :=
  vb_f6_g F hkJ hDK.le hl0

/-- `f7` of `V_BC` has the sign of `C - lambda B`. -/
theorem vb_f7 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, vbU x⟫ = (-F.f 7 (x 4)) * (vmC x - vbLam x * vmB x) := by
  rw [vb_pair, F.zero 7 3 (by decide), F.zero 7 6 (by decide)]; ring

theorem vb_f8 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, vbU x⟫ = 0 := by
  rw [vb_pair, F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring

theorem vb_f7_pos (F : S0xFac 9 s0x_S24 x) (hlC : vbLam x < vmC x / vmB x) : 0 < ⟪F.N 7, vbU x⟫ := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have : vbLam x * vmB x < vmC x := by rwa [lt_div_iff₀ hB] at hlC
  rw [vb_f7]; exact mul_pos (neg_pos.2 f4) (by linarith)

theorem vb_f7_neg (F : S0xFac 9 s0x_S24 x) (hlC : vmC x / vmB x < vbLam x) : ⟪F.N 7, vbU x⟫ < 0 := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have : vmC x < vbLam x * vmB x := by rwa [div_lt_iff₀ hB] at hlC
  rw [vb_f7]; exact mul_neg_of_pos_of_neg (neg_pos.2 f4) (by linarith)

/-! ### Depth pairings -/

theorem vb_orth (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 0 - x 4, vbU x⟫ = 0 ∧ ⟪x 3 - x 4, vbU x⟫ = vmC x * vmB x ∧
      ⟪x 6 - x 4, vbU x⟫ = -(vbLam x * vmB x * vmC x) ∧
      ⟪x 2 - x 4, vbU x⟫ = vmB x * vmC x * (vmBe x - vbLam x * vmGa x) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have hBA : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hRA
  have hb : vmBe x * vmB x = ⟪x 2 - x 4, x 3 - x 4⟫ := by unfold vmBe; field_simp
  have hg : vmGa x * vmC x = ⟪x 2 - x 4, x 6 - x 4⟫ := by unfold vmGa; field_simp
  have hB' : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have hC' : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x := rfl
  have key : ∀ y, ⟪y, vbU x⟫ = vmC x * ⟪y, x 3 - x 4⟫ - vbLam x * vmB x * ⟪y, x 6 - x 4⟫ := by
    intro y; unfold vbU; rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [key, hRA, hAC]; ring
  · rw [key, hB', hBC]; ring
  · rw [key, hCB, hC']; ring
  · rw [key, ← hb, ← hg]; ring

/-- Case 1 depths: `z0 < z4`, `z2 < z0`, `z6 < z0` (levels `vbL1`). -/
theorem vb_lex1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hl : vmBe x / vmGa x < vbLam x) :
    LexLt3 (lexZ F vbL1 (vbFr x) 0) (lexZ F vbL1 (vbFr x) 4) ∧
    LexLt3 (lexZ F vbL1 (vbFr x) 2) (lexZ F vbL1 (vbFr x) 0) ∧
    LexLt3 (lexZ F vbL1 (vbFr x) 6) (lexZ F vbL1 (vbFr x) 0) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨o0, o3, o6, o2⟩ := vb_orth F hc hRA hdec
  have hga := vm_gamma_pos F hc hRA hdec
  have hlam := vb_lam_pos F hc hRA hdec
  have hz2 : ⟪x 2 - x 4, vbU x⟫ < 0 := by
    rw [o2]
    have : vmBe x < vbLam x * vmGa x := by rwa [div_lt_iff₀ hga] at hl
    nlinarith [mul_pos hB hC, mul_pos (mul_pos hB hC) (sub_pos.2 this)]
  have hz6 : ⟪x 6 - x 4, vbU x⟫ < 0 := by
    rw [o6]; nlinarith [mul_pos (mul_pos hlam hB) hC]
  have s0 : ⟪x 0, vbU x⟫ - ⟪x 4, vbU x⟫ = 0 := by rw [← inner_sub_left]; exact o0
  have s2 : ⟪x 2, vbU x⟫ - ⟪x 4, vbU x⟫ < 0 := by rw [← inner_sub_left]; exact hz2
  have s6 : ⟪x 6, vbU x⟫ - ⟪x 4, vbU x⟫ < 0 := by rw [← inner_sub_left]; exact hz6
  have aa : 0 < ⟪x 4, x 4 - x 0⟫ - ⟪x 0, x 4 - x 0⟫ := by
    rw [← inner_sub_left]; exact real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  refine ⟨?_, ?_, ?_⟩
  · show LexLt3 (⟪x 0, vbU x⟫, ⟪x 0, x 4 - x 0⟫, ⟪x 0, x 3 - x 4⟫)
      (⟪x 4, vbU x⟫, ⟪x 4, x 4 - x 0⟫, ⟪x 4, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · show LexLt3 (⟪x 2, vbU x⟫, ⟪x 2, x 4 - x 0⟫, ⟪x 2, x 3 - x 4⟫)
      (⟪x 0, vbU x⟫, ⟪x 0, x 4 - x 0⟫, ⟪x 0, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left; linarith
  · show LexLt3 (⟪x 6, vbU x⟫, ⟪x 6, x 4 - x 0⟫, ⟪x 6, x 3 - x 4⟫)
      (⟪x 0, vbU x⟫, ⟪x 0, x 4 - x 0⟫, ⟪x 0, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left; linarith

/-- Case 2 depths: `z4 < z0`, `z0 < z2`, `z0 < z3` (levels `vbL2`). -/
theorem vb_lex2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hl : vbLam x < vmBe x / vmGa x) :
    LexLt3 (lexZ F vbL2 (vbFr x) 4) (lexZ F vbL2 (vbFr x) 0) ∧
    LexLt3 (lexZ F vbL2 (vbFr x) 0) (lexZ F vbL2 (vbFr x) 2) ∧
    LexLt3 (lexZ F vbL2 (vbFr x) 0) (lexZ F vbL2 (vbFr x) 3) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨o0, o3, o6, o2⟩ := vb_orth F hc hRA hdec
  have hga := vm_gamma_pos F hc hRA hdec
  have hz2 : 0 < ⟪x 2 - x 4, vbU x⟫ := by
    rw [o2]
    have : vbLam x * vmGa x < vmBe x := by rwa [lt_div_iff₀ hga] at hl
    nlinarith [mul_pos hB hC, mul_pos (mul_pos hB hC) (sub_pos.2 this)]
  have hz3 : 0 < ⟪x 3 - x 4, vbU x⟫ := by rw [o3]; exact mul_pos hC hB
  have s0 : ⟪x 0, vbU x⟫ - ⟪x 4, vbU x⟫ = 0 := by rw [← inner_sub_left]; exact o0
  have s2 : 0 < ⟪x 2, vbU x⟫ - ⟪x 4, vbU x⟫ := by rw [← inner_sub_left]; exact hz2
  have s3 : 0 < ⟪x 3, vbU x⟫ - ⟪x 4, vbU x⟫ := by rw [← inner_sub_left]; exact hz3
  have aa : 0 < ⟪x 0, x 0 - x 4⟫ - ⟪x 4, x 0 - x 4⟫ := by
    rw [← inner_sub_left]; exact real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  refine ⟨?_, ?_, ?_⟩
  · show LexLt3 (⟪x 4, vbU x⟫, ⟪x 4, x 0 - x 4⟫, ⟪x 4, x 3 - x 4⟫)
      (⟪x 0, vbU x⟫, ⟪x 0, x 0 - x 4⟫, ⟪x 0, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · show LexLt3 (⟪x 0, vbU x⟫, ⟪x 0, x 0 - x 4⟫, ⟪x 0, x 3 - x 4⟫)
      (⟪x 2, vbU x⟫, ⟪x 2, x 0 - x 4⟫, ⟪x 2, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left; linarith
  · show LexLt3 (⟪x 0, vbU x⟫, ⟪x 0, x 0 - x 4⟫, ⟪x 0, x 3 - x 4⟫)
      (⟪x 3, vbU x⟫, ⟪x 3, x 0 - x 4⟫, ⟪x 3, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left; linarith


theorem lexAny_of_vbc_gt_g (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hDK : k0DK x ≤ 0)
    (hs1 : s ≤ 1) (hstr : s < 1 ∨ k0DK x < 0) (hc4 : 1 < oblX6 x 4) (hc34 : oblX6 x 4 < oblX6 x 3)
    (hb34 : oblX2 x 4 < oblX2 x 3) (ha34 : oblX0 x 4 < oblX0 x 3)
    (hg : vmBe x / vmGa x < vmC x / vmB x) : Gen.LexAny F := by
  have hl0 := vb_lam_pos F hc hRA hdec
  obtain ⟨hlg, hlC⟩ := vb_lam_lt hg
  obtain ⟨l04, l20, l60⟩ := vb_lex1 F hc hRA hdec hlg
  refine lexAny_of_view F vbL1 (vbFr x) vbRim1 ({2, 3, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 4, 5} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .pos), (3, 0, .pos), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos),
      (7, 0, .pos), (8, 0, .zero), (8, 1, .pos)]
    ⟨vb_f0 F hl0 hc4 hc34, vb_f1 F hl0 hb34, vb_f2_g F hkJ hdec hDK hl0 hs1 hstr, vb_f3 F hl0, vb_f4 F,
      vb_f5 F hl0 ha34, vb_f6_g F hkJ hDK hl0, vb_f7_pos F hlC, vb_f8 F, ?_⟩
    [] trivial [] trivial [[(0, 4)], [(2, 0)], [(6, 0)]] ⟨l04, l20, l60⟩ (by decide)
  show 0 < ⟪F.N 8, x 4 - x 0⟫
  rw [F.inner_sub, F.zero 8 4 (by decide)]
  have : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  linarith

theorem lexAny_of_vbc_lt_g (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hDK : k0DK x ≤ 0)
    (hs1 : s ≤ 1) (hstr : s < 1 ∨ k0DK x < 0) (hc4 : 1 < oblX6 x 4) (hc34 : oblX6 x 4 < oblX6 x 3)
    (hb34 : oblX2 x 4 < oblX2 x 3) (ha34 : oblX0 x 4 < oblX0 x 3)
    (hl : vmC x / vmB x < vmBe x / vmGa x) : Gen.LexAny F := by
  have hl0 := vb_lam_pos F hc hRA hdec
  obtain ⟨hlC, hlg⟩ := vb_lam_gt hl
  obtain ⟨l40, l02, l03⟩ := vb_lex2 F hc hRA hdec hlg
  refine lexAny_of_view F vbL2 (vbFr x) vbRim2 ({2, 3, 6} : Finset (Fin 9)) ({0, 1, 4, 5, 7, 8} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .pos), (3, 0, .pos), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos),
      (7, 0, .neg), (8, 0, .zero), (8, 1, .neg)]
    ⟨vb_f0 F hl0 hc4 hc34, vb_f1 F hl0 hb34, vb_f2_g F hkJ hdec hDK hl0 hs1 hstr, vb_f3 F hl0, vb_f4 F,
      vb_f5 F hl0 ha34, vb_f6_g F hkJ hDK hl0, vb_f7_neg F hlC, vb_f8 F, ?_⟩
    [] trivial [] trivial [[(4, 0)], [(0, 2)], [(0, 3)]] ⟨l40, l02, l03⟩ (by decide)
  show ⟪F.N 8, x 0 - x 4⟫ < 0
  rw [F.inner_sub, F.zero 8 4 (by decide)]
  have : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  linarith

theorem lexAny_of_vbc_g (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hDK : k0DK x ≤ 0)
    (hs1 : s ≤ 1) (hstr : s < 1 ∨ k0DK x < 0) (hc4 : 1 < oblX6 x 4) (hc34 : oblX6 x 4 < oblX6 x 3)
    (hb34 : oblX2 x 4 < oblX2 x 3) (ha34 : oblX0 x 4 < oblX0 x 3)
    (hne : vmC x / vmB x ≠ vmBe x / vmGa x) : Gen.LexAny F := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact lexAny_of_vbc_lt_g F hkJ hc hRA hdec hDK hs1 hstr hc4 hc34 hb34 ha34 h
  · exact lexAny_of_vbc_gt_g F hkJ hc hRA hdec hDK hs1 hstr hc4 hc34 hb34 ha34 h


theorem lexAny_of_vbc_gt (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hs1 : s ≤ 1) (hc4 : 1 < oblX6 x 4) (hc34 : oblX6 x 4 < oblX6 x 3)
    (hb34 : oblX2 x 4 < oblX2 x 3) (ha34 : oblX0 x 4 < oblX0 x 3)
    (hg : vmBe x / vmGa x < vmC x / vmB x) : Gen.LexAny F :=
  lexAny_of_vbc_gt_g F hkJ hc hRA hdec hDK.le hs1 (Or.inr hDK) hc4 hc34 hb34 ha34 hg

theorem lexAny_of_vbc_lt (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hs1 : s ≤ 1) (hc4 : 1 < oblX6 x 4) (hc34 : oblX6 x 4 < oblX6 x 3)
    (hb34 : oblX2 x 4 < oblX2 x 3) (ha34 : oblX0 x 4 < oblX0 x 3)
    (hl : vmC x / vmB x < vmBe x / vmGa x) : Gen.LexAny F :=
  lexAny_of_vbc_lt_g F hkJ hc hRA hdec hDK.le hs1 (Or.inr hDK) hc4 hc34 hb34 ha34 hl

theorem lexAny_of_vbc (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hs1 : s ≤ 1) (hc4 : 1 < oblX6 x 4) (hc34 : oblX6 x 4 < oblX6 x 3)
    (hb34 : oblX2 x 4 < oblX2 x 3) (ha34 : oblX0 x 4 < oblX0 x 3)
    (hne : vmC x / vmB x ≠ vmBe x / vmGa x) : Gen.LexAny F :=
  lexAny_of_vbc_g F hkJ hc hRA hdec hDK.le hs1 (Or.inr hDK) hc4 hc34 hb34 ha34 hne

end Minimality.T24.OSpec
