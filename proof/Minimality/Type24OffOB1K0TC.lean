module

public import MathlibSubset
public import Minimality.Type24OffOB1K0QDefs
public import Minimality.Type24OffOB1K0VBC

/-!
# Type24OffOB1K0TC

Right-angle chord-64 residue of ResK0K, Carbon A126 items 3-4 (exact-checked: nopert229 notes/RISK-OFFOB1-1201.md A126 CHECK 2, 0 failures on 575k points): lexAny_of_tcb_gt1, lexAny_of_tcb_le1, lexAny_of_Wtie. tcb_gt1: view lex(tcU, +e_A, +e_B) on rim (0,2,3,4) via vbL2/vbRim2; tie facts tc_ortho, tc_z2; f7 level 2 from tc_P7 (alpha_2 P = -(alpha_2 kappa_7) Q). tcb_le1: same rim with level 2 = e_A + eta e_B, eta = (A(1-alpha_2)/(B beta_2) + kappa_7)/2; hCA gives tw_hX. Wtie: view lex(wV1, +e_B, +e_A) on 5-rim (0,4,6,2,5); strict X from Delta24 > 0 (tw_X via tw_bridge) feeds tw_k6 (tie version of w_k6real, hreg equality); f7 level 1 zero by tw_f7z. (workflow ra-q-ties-v5: haiku:PROVED).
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

private theorem tc_pair (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, tcU x⟫ = vmC x * (F.f k (x 3) - F.f k (x 6)) := by
  unfold tcU
  rw [real_inner_smul_right, F.inner_sub]

private theorem tc_key (y : ℝ³) :
    ⟪y, tcU x⟫ = vmC x * (⟪y, x 3 - x 4⟫ - ⟪y, x 6 - x 4⟫) := by
  unfold tcU
  rw [show x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) by abel, real_inner_smul_right, inner_sub_right]

private theorem tc_ortho (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 0 - x 4, tcU x⟫ = 0 ∧ ⟪x 3 - x 4, tcU x⟫ = vmC x * vmB x := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hCA' : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact (vm_orth hc hdec).1
  have hCB' : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact (vm_orth hc hdec).2
  refine ⟨?_, ?_⟩
  · rw [tc_key, hRA, hCA']; ring
  · rw [tc_key, hCB']; unfold vmB; ring

private theorem tc_z2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (htie : vmC x / vmB x = vmBe x / vmGa x) : ⟪x 2 - x 4, tcU x⟫ = 0 := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc hRA hdec
  have hb : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by unfold vmBe; field_simp
  have hg : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by unfold vmGa; field_simp
  have h2 := (div_eq_div_iff hB.ne' hga.ne').1 htie
  rw [tc_key, hb, hg]
  linear_combination (-vmC x) * h2

private theorem tc_f3 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, tcU x⟫ := by
  obtain ⟨-, -, hC⟩ := vm_ABC_pos F
  have f6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  rw [tc_pair, F.zero 3 3 (by decide)]
  nlinarith [mul_pos hC (neg_pos.2 f6)]

private theorem tc_f4 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, tcU x⟫ < 0 := by
  obtain ⟨-, -, hC⟩ := vm_ABC_pos F
  have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  rw [tc_pair, F.zero 4 6 (by decide)]
  nlinarith [mul_pos hC (neg_pos.2 f3)]

private theorem tc_f7z (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, tcU x⟫ = 0 := by
  rw [tc_pair, F.zero 7 3 (by decide), F.zero 7 6 (by decide)]; ring

private theorem tc_f8z (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, tcU x⟫ = 0 := by
  rw [tc_pair, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]; ring

private theorem tc_f8l (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, x 0 - x 4⟫ < 0 := by
  rw [F.inner_sub, F.zero 8 4 (by decide)]
  have := F.neg 8 0 (by decide)
  linarith

theorem tc_P7 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪F.N 7, x 0 - x 4⟫ = -wKap7 x * (-F.f 7 (x 4)) := by
  have hal := vm_alpha_pos F hc hRA hdec
  have hal0 : vmAl x ≠ 0 := hal.ne'
  have e := vm_expand F hc hRA hdec 7 2
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e
  have hw : vmAl x * wKap7 x = vmBe x + vmGa x - 1 := by unfold wKap7; field_simp
  have e' : -F.f 7 (x 4) = vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) + (vmBe x + vmGa x) * (-F.f 7 (x 4)) := by
    unfold vmAl vmBe vmGa; linear_combination e
  have key : vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) = -(vmAl x * wKap7 x) * (-F.f 7 (x 4)) := by
    linear_combination (-1 : ℝ) * e' + (-F.f 7 (x 4)) * hw
  rw [F.inner_sub]
  apply mul_left_cancel₀ hal0
  linear_combination key

noncomputable def tcEta (x : Fin 7 → ℝ³) : ℝ :=
  (vmA x * (1 - vmAl x) / (vmB x * vmBe x) + wKap7 x) / 2

noncomputable def tcW (x : Fin 7 → ℝ³) : ℝ³ := (x 0 - x 4) + tcEta x • (x 3 - x 4)

def tcL2 : Fin 3 → Lev := ![.free, .free, .pair 3 4]

noncomputable def tcFr2 (x : Fin 7 → ℝ³) : Fin 3 → ℝ³ := ![tcU x, tcW x, 0]

private theorem tc_w (v : Fin 7) : ⟪x v, tcW x⟫ = ⟪x v, x 0 - x 4⟫ + tcEta x * ⟪x v, x 3 - x 4⟫ := by
  unfold tcW; rw [inner_add_right, real_inner_smul_right]

private theorem tc_hid (hB : 0 < vmB x) (hbe : 0 < vmBe x) :
    tcEta x * (vmBe x * vmB x) = (vmA x * (1 - vmAl x) + wKap7 x * (vmBe x * vmB x)) / 2 := by
  have h1 := hB.ne'
  have h2 := hbe.ne'
  unfold tcEta
  field_simp

private theorem tc_hX (hA : 0 < vmA x) (hB : 0 < vmB x) (hga : 0 < vmGa x)
    (htie : vmC x / vmB x = vmBe x / vmGa x) (hk7 : 0 < wKap7 x)
    (hCA : (1 - vmAl x) / (vmGa x * wKap7 x) < vmC x / vmA x) :
    (1 - vmAl x) * vmA x < wKap7 x * (vmBe x * vmB x) := by
  have hgk : 0 < vmGa x * wKap7 x := mul_pos hga hk7
  have h := hCA
  rw [div_lt_div_iff₀ hgk hA] at h
  have h2 := (div_eq_div_iff hB.ne' hga.ne').1 htie
  have e2 : vmC x * (vmGa x * wKap7 x) = wKap7 x * (vmBe x * vmB x) := by
    linear_combination wKap7 x * h2
  linarith

private theorem tc_f7w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (htie : vmC x / vmB x = vmBe x / vmGa x) (hk7 : 0 < wKap7 x)
    (hCA : (1 - vmAl x) / (vmGa x * wKap7 x) < vmC x / vmA x) : ⟪F.N 7, tcW x⟫ < 0 := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc hRA hdec
  have hbe := vb_be_pos F hc hRA hdec
  have hX := tc_hX hA hB hga htie hk7 hCA
  have hηid := tc_hid hB hbe
  have hbB : 0 ≤ vmBe x * vmB x := (mul_pos hbe hB).le
  have hlt : tcEta x < wKap7 x := by
    refine lt_of_mul_lt_mul_right ?_ hbB
    rw [hηid]; linarith [hX]
  have h37 : ⟪F.N 7, x 3 - x 4⟫ = -F.f 7 (x 4) := by
    rw [F.inner_sub, F.zero 7 3 (by decide)]; ring
  have hQ : 0 < -F.f 7 (x 4) := neg_pos.2 (F.neg 7 4 (by decide))
  unfold tcW
  rw [inner_add_right, real_inner_smul_right, h37, tc_P7 F hc hRA hdec]
  nlinarith [mul_pos (sub_pos.2 hlt) hQ]

private theorem tc_f8w (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, tcW x⟫ < 0 := by
  have h38 : ⟪F.N 8, x 3 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 3 (by decide), F.zero 8 4 (by decide)]; ring
  unfold tcW
  rw [inner_add_right, real_inner_smul_right, h38, mul_zero, add_zero]
  exact tc_f8l F

private theorem tc_lex2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (htie : vmC x / vmB x = vmBe x / vmGa x) (hk7 : 0 < wKap7 x)
    (hCA : (1 - vmAl x) / (vmGa x * wKap7 x) < vmC x / vmA x) :
    LexLt3 (lexZ F tcL2 (tcFr2 x) 4) (lexZ F tcL2 (tcFr2 x) 0) ∧
    LexLt3 (lexZ F tcL2 (tcFr2 x) 0) (lexZ F tcL2 (tcFr2 x) 2) ∧
    LexLt3 (lexZ F tcL2 (tcFr2 x) 0) (lexZ F tcL2 (tcFr2 x) 3) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc hRA hdec
  have hbe := vb_be_pos F hc hRA hdec
  obtain ⟨o0, o3⟩ := tc_ortho F hc hRA hdec
  have z2 := tc_z2 F hc hRA hdec htie
  have hX := tc_hX hA hB hga htie hk7 hCA
  have hηid := tc_hid hB hbe
  have hA2 : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x := by unfold vmAl; field_simp
  have hb2 : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by unfold vmBe; field_simp
  have hRA' : ⟪x 0, x 3 - x 4⟫ - ⟪x 4, x 3 - x 4⟫ = 0 := by rw [← inner_sub_left]; exact hRA
  have hb2' : ⟪x 2, x 3 - x 4⟫ - ⟪x 4, x 3 - x 4⟫ = vmBe x * vmB x := by
    rw [← inner_sub_left]; exact hb2
  have s0 : ⟪x 0, tcU x⟫ - ⟪x 4, tcU x⟫ = 0 := by rw [← inner_sub_left]; exact o0
  have s2 : ⟪x 2, tcU x⟫ - ⟪x 4, tcU x⟫ = 0 := by rw [← inner_sub_left]; exact z2
  have s3 : ⟪x 3, tcU x⟫ - ⟪x 4, tcU x⟫ = vmC x * vmB x := by rw [← inner_sub_left]; exact o3
  have a0 : ⟪x 0, x 0 - x 4⟫ - ⟪x 4, x 0 - x 4⟫ = vmA x := by rw [← inner_sub_left]; rfl
  have a2 : ⟪x 2, x 0 - x 4⟫ - ⟪x 0, x 0 - x 4⟫ = (vmAl x - 1) * vmA x := by
    rw [← inner_sub_left, show x 2 - x 0 = (x 2 - x 4) - (x 0 - x 4) by abel, inner_sub_left, hA2]
    unfold vmA; ring
  have d4 : ⟪x 0, tcW x⟫ - ⟪x 4, tcW x⟫ = vmA x := by
    rw [tc_w, tc_w]; linear_combination a0 + tcEta x * hRA'
  have d2 : ⟪x 2, tcW x⟫ - ⟪x 0, tcW x⟫ = (vmAl x - 1) * vmA x + tcEta x * (vmBe x * vmB x) := by
    rw [tc_w, tc_w]; linear_combination a2 + tcEta x * (hb2' - hRA')
  have hpos2 : 0 < (vmAl x - 1) * vmA x + tcEta x * (vmBe x * vmB x) := by
    rw [hηid]; linarith [hX]
  have hp3 : 0 < vmC x * vmB x := mul_pos hC hB
  refine ⟨?_, ?_, ?_⟩
  · show LexLt3 (⟪x 4, tcU x⟫, ⟪x 4, tcW x⟫, ⟪x 4, x 3 - x 4⟫)
      (⟪x 0, tcU x⟫, ⟪x 0, tcW x⟫, ⟪x 0, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · show LexLt3 (⟪x 0, tcU x⟫, ⟪x 0, tcW x⟫, ⟪x 0, x 3 - x 4⟫)
      (⟪x 2, tcU x⟫, ⟪x 2, tcW x⟫, ⟪x 2, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · show LexLt3 (⟪x 0, tcU x⟫, ⟪x 0, tcW x⟫, ⟪x 0, x 3 - x 4⟫)
      (⟪x 3, tcU x⟫, ⟪x 3, tcW x⟫, ⟪x 3, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    linarith

/-- General form of the former wide wrapper `lexAny_of_tcb_le1`: drops the unused hypotheses `hkJ hs ht0 hst hDK hB3 hal`. -/
theorem lexAny_of_tcb_le1_g
    (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hk7 : 0 < wKap7 x)
    (htie : vmC x / vmB x = vmBe x / vmGa x)
    (h0 : ⟪F.N 0, tcU x⟫ < 0)
    (h1 : ⟪F.N 1, tcU x⟫ < 0)
    (h5 : ⟪F.N 5, tcU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, tcU x⟫)
    (h6 : 0 < ⟪F.N 6, tcU x⟫)
    (hCA : (1 - vmAl x) / (vmGa x * wKap7 x) < vmC x / vmA x)
    : Gen.LexAny F := by
  obtain ⟨l40, l02, l03⟩ := tc_lex2 F hc hRA hdec htie hk7 hCA
  refine lexAny_of_view F tcL2 (tcFr2 x) vbRim2 ({2, 3, 6} : Finset (Fin 9)) ({0, 1, 4, 5, 7, 8} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .pos), (3, 0, .pos), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos),
      (7, 0, .zero), (7, 1, .neg), (8, 0, .zero), (8, 1, .neg)]
    ⟨h0, h1, h2, tc_f3 F, tc_f4 F, h5, h6, tc_f7z F, tc_f7w F hc hRA hdec htie hk7 hCA, tc_f8z F, ?_⟩
    [] trivial [] trivial [[(4, 0)], [(0, 2)], [(0, 3)]] ⟨l40, l02, l03⟩ (by decide)
  exact tc_f8w F

theorem tw_f7z (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (htie : vmA x = wKap7 x * vmC x) (hk7 : 0 < wKap7 x) : ⟪F.N 7, wV1 x⟫ = 0 := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have h6 : ⟪F.N 7, x 6 - x 4⟫ = -F.f 7 (x 4) := by
    rw [F.inner_sub, F.zero 7 6 (by decide)]; ring
  unfold wV1
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, tc_P7 F hc hRA hdec, h6, htie]
  have hk0 : wKap7 x ≠ 0 := hk7.ne'
  have hC0 : vmC x ≠ 0 := hC.ne'
  field_simp
  ring

theorem tw_f7p (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 7, x 3 - x 4⟫ := by
  rw [F.inner_sub, F.zero 7 3 (by decide)]
  have := F.neg 7 4 (by decide)
  linarith

theorem tw_lt1 {a1 a2 a3 b1 b2 b3 : ℝ} (h : a1 < b1) : LexLt3 (a1, a2, a3) (b1, b2, b3) := by
  unfold LexLt3 LexPos3; dsimp only; left; linarith

theorem tw_lt3 {a1 a2 a3 b1 b2 b3 : ℝ} (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 < b3) :
    LexLt3 (a1, a2, a3) (b1, b2, b3) := by
  unfold LexLt3 LexPos3; dsimp only; right; exact ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

/-- Levels of the W tie view `lex(wV1, +e_B, +e_A)`. -/
def tvL : Fin 3 → Lev := ![.free, .pair 3 4, .pair 0 4]
/-- Rim of the W tie view: the 5-cycle `0, 4, 6, 2, 5`. -/
def tvRim : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]

end Minimality.T24.OSpec
