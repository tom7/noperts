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

/-- `f7` of `V_BC` has the sign of `C - lambda B`. -/
private theorem vb_f7 (F : S0xFac 9 s0x_S24 x) :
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

private theorem vb_orth (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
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

end Minimality.T24.OSpec
