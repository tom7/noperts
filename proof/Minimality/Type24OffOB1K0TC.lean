module

public import Minimality.Type24OffOB1K0QDefs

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

/-- Level-1 frame of the tie closers: `tcU` then zeros (levels `vbL2 = (free, +e_A, +e_B)`). -/
noncomputable def tcFr (x : Fin 7 → ℝ³) : Fin 3 → ℝ³ := ![tcU x, 0, 0]

theorem tc_pair (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, tcU x⟫ = vmC x * (F.f k (x 3) - F.f k (x 6)) := by
  unfold tcU
  rw [real_inner_smul_right, F.inner_sub]

theorem tc_key (y : ℝ³) :
    ⟪y, tcU x⟫ = vmC x * (⟪y, x 3 - x 4⟫ - ⟪y, x 6 - x 4⟫) := by
  unfold tcU
  rw [show x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) by abel, real_inner_smul_right, inner_sub_right]

theorem tc_ortho (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 0 - x 4, tcU x⟫ = 0 ∧ ⟪x 3 - x 4, tcU x⟫ = vmC x * vmB x := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hCA' : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact (vm_orth hc hdec).1
  have hCB' : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact (vm_orth hc hdec).2
  refine ⟨?_, ?_⟩
  · rw [tc_key, hRA, hCA']; ring
  · rw [tc_key, hCB']; unfold vmB; ring

theorem tc_z2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (htie : vmC x / vmB x = vmBe x / vmGa x) : ⟪x 2 - x 4, tcU x⟫ = 0 := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc hRA hdec
  have hb : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by unfold vmBe; field_simp
  have hg : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by unfold vmGa; field_simp
  have h2 := (div_eq_div_iff hB.ne' hga.ne').1 htie
  rw [tc_key, hb, hg]
  linear_combination (-vmC x) * h2

theorem tc_f3 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, tcU x⟫ := by
  obtain ⟨-, -, hC⟩ := vm_ABC_pos F
  have f6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  rw [tc_pair, F.zero 3 3 (by decide)]
  nlinarith [mul_pos hC (neg_pos.2 f6)]

theorem tc_f4 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, tcU x⟫ < 0 := by
  obtain ⟨-, -, hC⟩ := vm_ABC_pos F
  have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  rw [tc_pair, F.zero 4 6 (by decide)]
  nlinarith [mul_pos hC (neg_pos.2 f3)]

theorem tc_f7z (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, tcU x⟫ = 0 := by
  rw [tc_pair, F.zero 7 3 (by decide), F.zero 7 6 (by decide)]; ring

theorem tc_f8z (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, tcU x⟫ = 0 := by
  rw [tc_pair, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]; ring

/-- Facet 7 at level 2 (`+e_A`): `n_{A,7} < 0`, from `alpha_2 P = -(alpha_2 kappa_7) Q` with `Q = -f7(x4) > 0`. -/
theorem tc_f7l (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hk7 : 0 < wKap7 x) : ⟪F.N 7, x 0 - x 4⟫ < 0 := by
  have hal := vm_alpha_pos F hc hRA hdec
  have hal0 : vmAl x ≠ 0 := hal.ne'
  have e := vm_expand F hc hRA hdec 7 2
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e
  have hw : vmAl x * wKap7 x = vmBe x + vmGa x - 1 := by unfold wKap7; field_simp
  have e' : -F.f 7 (x 4) = vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) + (vmBe x + vmGa x) * (-F.f 7 (x 4)) := by
    unfold vmAl vmBe vmGa; linear_combination e
  have hQ : 0 < -F.f 7 (x 4) := neg_pos.2 (F.neg 7 4 (by decide))
  have key : vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) = -(vmAl x * wKap7 x) * (-F.f 7 (x 4)) := by
    linear_combination (-1 : ℝ) * e' + (-F.f 7 (x 4)) * hw
  have hpos : 0 < vmAl x * wKap7 x := mul_pos hal hk7
  have hneg : vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) < 0 := by
    rw [key]; nlinarith [mul_pos hpos hQ]
  rw [F.inner_sub]
  by_contra hn
  push_neg at hn
  nlinarith [mul_nonneg hal.le (sub_nonneg.2 hn)]

theorem tc_f8l (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, x 0 - x 4⟫ < 0 := by
  rw [F.inner_sub, F.zero 8 4 (by decide)]
  have := F.neg 8 0 (by decide)
  linarith

/-- Depths of the tie view `lex(tcU, +e_A, +e_B)` (tie `C/B = beta_2/gamma_2`, `alpha_2 > 1`). -/
theorem tc_lex (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (htie : vmC x / vmB x = vmBe x / vmGa x) (hal : 1 < vmAl x) :
    LexLt3 (lexZ F vbL2 (tcFr x) 4) (lexZ F vbL2 (tcFr x) 0) ∧
    LexLt3 (lexZ F vbL2 (tcFr x) 0) (lexZ F vbL2 (tcFr x) 2) ∧
    LexLt3 (lexZ F vbL2 (tcFr x) 0) (lexZ F vbL2 (tcFr x) 3) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨o0, o3⟩ := tc_ortho F hc hRA hdec
  have z2 := tc_z2 F hc hRA hdec htie
  have hA2 : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x := by unfold vmAl; field_simp
  have s0 : ⟪x 0, tcU x⟫ - ⟪x 4, tcU x⟫ = 0 := by rw [← inner_sub_left]; exact o0
  have s2 : ⟪x 2, tcU x⟫ - ⟪x 4, tcU x⟫ = 0 := by rw [← inner_sub_left]; exact z2
  have s3 : ⟪x 3, tcU x⟫ - ⟪x 4, tcU x⟫ = vmC x * vmB x := by rw [← inner_sub_left]; exact o3
  have a0 : ⟪x 0, x 0 - x 4⟫ - ⟪x 4, x 0 - x 4⟫ = vmA x := by rw [← inner_sub_left]; rfl
  have a2 : ⟪x 2, x 0 - x 4⟫ - ⟪x 0, x 0 - x 4⟫ = (vmAl x - 1) * vmA x := by
    rw [← inner_sub_left, show x 2 - x 0 = (x 2 - x 4) - (x 0 - x 4) by abel, inner_sub_left, hA2]
    unfold vmA; ring
  have hp2 : 0 < (vmAl x - 1) * vmA x := mul_pos (sub_pos.2 hal) hA
  have hp3 : 0 < vmC x * vmB x := mul_pos hC hB
  refine ⟨?_, ?_, ?_⟩
  · show LexLt3 (⟪x 4, tcU x⟫, ⟪x 4, x 0 - x 4⟫, ⟪x 4, x 3 - x 4⟫)
      (⟪x 0, tcU x⟫, ⟪x 0, x 0 - x 4⟫, ⟪x 0, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · show LexLt3 (⟪x 0, tcU x⟫, ⟪x 0, x 0 - x 4⟫, ⟪x 0, x 3 - x 4⟫)
      (⟪x 2, tcU x⟫, ⟪x 2, x 0 - x 4⟫, ⟪x 2, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · show LexLt3 (⟪x 0, tcU x⟫, ⟪x 0, x 0 - x 4⟫, ⟪x 0, x 3 - x 4⟫)
      (⟪x 3, tcU x⟫, ⟪x 3, x 0 - x 4⟫, ⟪x 3, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    linarith

/-- General form of `lexAny_of_tcb_gt1`: drops the unused hypotheses `hkJ hs ht0 hst hDK hB3`. -/
theorem lexAny_of_tcb_gt1_g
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
    (hal : 1 < vmAl x)
    : Gen.LexAny F := by
  obtain ⟨l40, l02, l03⟩ := tc_lex F hc hRA hdec htie hal
  refine lexAny_of_view F vbL2 (tcFr x) vbRim2 ({2, 3, 6} : Finset (Fin 9)) ({0, 1, 4, 5, 7, 8} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .pos), (3, 0, .pos), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos),
      (7, 0, .zero), (7, 1, .neg), (8, 0, .zero), (8, 1, .neg)]
    ⟨h0, h1, h2, tc_f3 F, tc_f4 F, h5, h6, tc_f7z F, tc_f7l F hc hRA hdec hk7, tc_f8z F, ?_⟩
    [] trivial [] trivial [[(4, 0)], [(0, 2)], [(0, 3)]] ⟨l40, l02, l03⟩ (by decide)
  exact tc_f8l F

theorem lexAny_of_tcb_gt1 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hk7 : 0 < wKap7 x)
    (htie : vmC x / vmB x = vmBe x / vmGa x)
    (h0 : ⟪F.N 0, tcU x⟫ < 0) (h1 : ⟪F.N 1, tcU x⟫ < 0) (h5 : ⟪F.N 5, tcU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, tcU x⟫) (h6 : 0 < ⟪F.N 6, tcU x⟫)
    (hal : 1 < vmAl x) : Gen.LexAny F :=
  lexAny_of_tcb_gt1_g F hc hRA hdec hk7 htie h0 h1 h5 h2 h6 hal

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

theorem tc_w (v : Fin 7) : ⟪x v, tcW x⟫ = ⟪x v, x 0 - x 4⟫ + tcEta x * ⟪x v, x 3 - x 4⟫ := by
  unfold tcW; rw [inner_add_right, real_inner_smul_right]

theorem tc_hid (hB : 0 < vmB x) (hbe : 0 < vmBe x) :
    tcEta x * (vmBe x * vmB x) = (vmA x * (1 - vmAl x) + wKap7 x * (vmBe x * vmB x)) / 2 := by
  have h1 := hB.ne'
  have h2 := hbe.ne'
  unfold tcEta
  field_simp

theorem tc_hX (hA : 0 < vmA x) (hB : 0 < vmB x) (hga : 0 < vmGa x)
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

theorem tc_f7w (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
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

theorem tc_f8w (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, tcW x⟫ < 0 := by
  have h38 : ⟪F.N 8, x 3 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 3 (by decide), F.zero 8 4 (by decide)]; ring
  unfold tcW
  rw [inner_add_right, real_inner_smul_right, h38, mul_zero, add_zero]
  exact tc_f8l F

theorem tc_lex2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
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

/-- General form of `lexAny_of_tcb_le1`: drops the unused hypotheses `hkJ hs ht0 hst hDK hB3 hal`. -/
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

theorem lexAny_of_tcb_le1 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hk7 : 0 < wKap7 x)
    (htie : vmC x / vmB x = vmBe x / vmGa x)
    (h0 : ⟪F.N 0, tcU x⟫ < 0) (h1 : ⟪F.N 1, tcU x⟫ < 0) (h5 : ⟪F.N 5, tcU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, tcU x⟫) (h6 : 0 < ⟪F.N 6, tcU x⟫)
    (hal : vmAl x ≤ 1) (hCA : (1 - vmAl x) / (vmGa x * wKap7 x) < vmC x / vmA x) : Gen.LexAny F :=
  lexAny_of_tcb_le1_g F hc hRA hdec hk7 htie h0 h1 h5 h2 h6 hCA

/-! ### Wtie: the W tie closer -/

theorem tw_bridge {a3 b3 c3 a4 b4 c4 a5 b5 c5 s t : ℝ}
    (ha3 : a3 = 1 + s * (a4 - 1) + t * (a5 - 1)) (hb3 : b3 = s * b4 + t * b5) (hc3 : c3 = s * c4 + t * c5)
    (hK : a5 * (b4 + c4 - 1) - a4 * (b5 + c5 - 1) = 0) (ha4 : 0 < a4) (ha5 : 0 < a5)
    (hS4 : 0 < a4 + b4 + c4 - 1) (hP : 0 < wP a3 b3 c3 a4 b4 c4 a5 b5 c5) :
    0 < (a5 * c4 - a4 * c5) * (s + t - 1) * a4 + (a4 * (b5 - 1) - a5 * b4) * ((1 - t) * a4 + t * a5) := by
  have hc4 : c4 = (a4 * (b5 + c5 - 1) - a5 * (b4 - 1)) / a5 := by field_simp; linarith
  have key : a4 ^ 2 * wP a3 b3 c3 a4 b4 c4 a5 b5 c5 =
      (a4 + b4 + c4 - 1) ^ 2 * ((a5 * c4 - a4 * c5) * (s + t - 1) * a4 +
        (a4 * (b5 - 1) - a5 * b4) * ((1 - t) * a4 + t * a5)) := by
    subst ha3 hb3 hc3
    subst hc4
    unfold wP
    field_simp
    ring
  have h2 : 0 < (a4 + b4 + c4 - 1) ^ 2 * ((a5 * c4 - a4 * c5) * (s + t - 1) * a4 +
        (a4 * (b5 - 1) - a5 * b4) * ((1 - t) * a4 + t * a5)) := by
    rw [← key]; exact mul_pos (pow_pos ha4 2) hP
  exact (mul_pos_iff_of_pos_left (pow_pos hS4 2)).1 h2

theorem tw_X (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1)
    (hΔ : 0 < Delta24 x) :
    0 < k0c6 x * (s + t - 1) * oblX0 x 4 + k0DK x * ((1 - t) * oblX0 x 4 + t * oblX0 x 5) := by
  have T := type24OfFac F
  have hk := k0_Kaff_zero F hkJ
  unfold k0Kaff at hk
  obtain ⟨ha, hb, hc⟩ := e26L_coords F hdec
  have a3pos : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have b4pos : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have c5pos : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have a4pos : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have a5pos : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hS4 := w_S4 F hkJ hdec hm
  have hP : 0 < wP (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4) (oblX0 x 5)
      (oblX2 x 5) (oblX6 x 5) := by
    rw [← w_delta F]; exact mul_pos (mul_pos (mul_pos a3pos b4pos) c5pos) hΔ
  have := tw_bridge (a3 := oblX0 x 3) (b3 := oblX2 x 3) (c3 := oblX6 x 3) (a4 := oblX0 x 4)
    (b4 := oblX2 x 4) (c4 := oblX6 x 4) (a5 := oblX0 x 5) (b5 := oblX2 x 5) (c5 := oblX6 x 5)
    (s := s) (t := t) (by linarith) hb hc hk a4pos a5pos hS4 hP
  unfold k0c6 k0DK
  exact this

/-- Tie version of `w_k6real`: strict `X > 0` and the equality `A alpha = C (beta + gamma - 1)`. -/
theorem tw_k6 {A C α β γ m t a4 a5 c2 c6 DK : ℝ} (hA : 0 < A) (hC : 0 < C) (ht : 0 < t)
    (hα0 : 0 < α) (hγ : 0 < γ) (hα : c2 * α * t = a4 * m) (hβ : c2 * β * t = a4)
    (hγ' : c2 * γ = c6) (hc2 : 0 < c2) (hc2d : c2 = a4 + DK) (hc6 : c6 = c2 + a5 - a4) (hDK : DK < 0)
    (hX : 0 < c6 * m * a4 + DK * ((1 - t) * a4 + t * a5)) (hreg : A * α = C * (β + γ - 1)) :
    α = m * β ∧ 1 < t * β ∧ 0 < β + γ - 1 ∧ A * (t * β - 1) < C * γ := by
  have hct : 0 < c2 * t := mul_pos hc2 ht
  have h1 : α = m * β := by
    apply mul_left_cancel₀ hct.ne'
    linear_combination hα - m * hβ
  have h2 : 1 < t * β := by
    have : c2 * (t * β - 1) = -DK := by linear_combination hβ - hc2d
    by_contra hn
    nlinarith [mul_nonneg hc2.le (sub_nonneg.2 (not_lt.1 hn))]
  have h3 : 0 < β + γ - 1 := by
    have : 0 < A * α := mul_pos hA hα0
    by_contra hn
    nlinarith [mul_nonneg hC.le (neg_nonneg.2 (not_lt.1 hn))]
  refine ⟨h1, h2, h3, ?_⟩
  have hβ' : β = a4 / (t * c2) := by field_simp; linarith
  have hγ'' : γ = c6 / c2 := by field_simp; linarith
  have hα' : α = m * a4 / (t * c2) := by field_simp; linarith
  have G : t * c2 ^ 2 * (γ * α - (t * β - 1) * (β + γ - 1)) =
      c6 * m * a4 + DK * ((1 - t) * a4 + t * a5) := by
    rw [hβ', hγ'', hα']
    have hc6' : c6 = a5 + DK := by linarith
    have hc2' : c2 = a4 + DK := hc2d
    field_simp
    rw [hc6']
    rw [hc2'] at *
    ring
  have G1 : 0 < γ * α - (t * β - 1) * (β + γ - 1) := by
    have : 0 < t * c2 ^ 2 * (γ * α - (t * β - 1) * (β + γ - 1)) := by rw [G]; exact hX
    exact (mul_pos_iff_of_pos_left (by positivity)).1 this
  by_contra hn
  have hn' := not_lt.1 hn
  nlinarith [mul_le_mul_of_nonneg_right hn' h3.le, mul_pos hA G1, congrArg (fun z => γ * z) hreg]

/-- Tie version of `w_k6real_g` (`DK <= 0`): strict `X > 0` and the equality `A alpha = C (beta + gamma - 1)`. -/
theorem tw_k6_g {A C α β γ m t a4 a5 c2 c6 DK : ℝ} (hA : 0 < A) (hC : 0 < C) (ht : 0 < t)
    (hα0 : 0 < α) (hγ : 0 < γ) (hα : c2 * α * t = a4 * m) (hβ : c2 * β * t = a4)
    (hγ' : c2 * γ = c6) (hc2 : 0 < c2) (hc2d : c2 = a4 + DK) (hc6 : c6 = c2 + a5 - a4) (hDK : DK ≤ 0)
    (hX : 0 < c6 * m * a4 + DK * ((1 - t) * a4 + t * a5)) (hreg : A * α = C * (β + γ - 1)) :
    α = m * β ∧ 1 ≤ t * β ∧ 0 < β + γ - 1 ∧ A * (t * β - 1) < C * γ := by
  have hct : 0 < c2 * t := mul_pos hc2 ht
  have h1 : α = m * β := by
    apply mul_left_cancel₀ hct.ne'
    linear_combination hα - m * hβ
  have h2 : 1 ≤ t * β := by
    have : c2 * (t * β - 1) = -DK := by linear_combination hβ - hc2d
    by_contra hn
    nlinarith [mul_pos hc2 (sub_pos.2 (not_le.1 hn))]
  have h3 : 0 < β + γ - 1 := by
    have : 0 < A * α := mul_pos hA hα0
    by_contra hn
    nlinarith [mul_nonneg hC.le (neg_nonneg.2 (not_lt.1 hn))]
  refine ⟨h1, h2, h3, ?_⟩
  have hβ' : β = a4 / (t * c2) := by field_simp; linarith
  have hγ'' : γ = c6 / c2 := by field_simp; linarith
  have hα' : α = m * a4 / (t * c2) := by field_simp; linarith
  have G : t * c2 ^ 2 * (γ * α - (t * β - 1) * (β + γ - 1)) =
      c6 * m * a4 + DK * ((1 - t) * a4 + t * a5) := by
    rw [hβ', hγ'', hα']
    have hc6' : c6 = a5 + DK := by linarith
    have hc2' : c2 = a4 + DK := hc2d
    field_simp
    rw [hc6']
    rw [hc2'] at *
    ring
  have G1 : 0 < γ * α - (t * β - 1) * (β + γ - 1) := by
    have : 0 < t * c2 ^ 2 * (γ * α - (t * β - 1) * (β + γ - 1)) := by rw [G]; exact hX
    exact (mul_pos_iff_of_pos_left (by positivity)).1 this
  by_contra hn
  have hn' := not_lt.1 hn
  nlinarith [mul_le_mul_of_nonneg_right hn' h3.le, mul_pos hA G1, congrArg (fun z => γ * z) hreg]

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

set_option maxHeartbeats 3200000 in
theorem lexAny_of_Wtie_g (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hs1 : 1 < s)
    (hDK : k0DK x ≤ 0) (hΔ : 0 < Delta24 x) (h4 : 1 ≤ oblX0 x 4)
    (htie : vmA x = wKap7 x * vmC x)
    (ht : (t ≤ 1 ∧ (t < 1 ∨ k0DK x < 0)) ∨ (t - 1) * vmC x < (s + t - 1) * wKap6 x t * vmA x) : Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hm : 0 < s + t - 1 := by linarith
  have hal0 := vm_alpha_pos F hc hRA hdec
  have hga := vm_gamma_pos F hc hRA hdec
  have hbe := vb_be_pos F hc hRA hdec
  have hk7 : 0 < wKap7 x := by
    have h := hA
    rw [htie] at h
    exact (mul_pos_iff_of_pos_right hC).1 h
  have hκ : wKap7 x * vmAl x = vmBe x + vmGa x - 1 := by unfold wKap7; field_simp
  have hreg : vmA x * vmAl x = vmC x * (vmBe x + vmGa x - 1) := by
    rw [htie]; linear_combination vmC x * hκ
  have hX := tw_X F hkJ hdec hm hΔ
  have hc2 := w_pos_c2 F hkJ hc hRA hdec ht0 hm
  obtain ⟨r1, r2, r3⟩ := w_rel F hkJ hc hRA hdec ht0
  have hc2d : k0c2 x = oblX0 x 4 + k0DK x := by unfold k0c2 k0DK; ring
  have hc6 : k0c6 x = k0c2 x + oblX0 x 5 - oblX0 x 4 := by
    have := k0_R2 x; have hk := k0_Kaff_zero F hkJ; linarith
  obtain ⟨h_al, h_tb, h_bg, hk6⟩ := tw_k6_g hA hC ht0 hal0 hga r1 r2 r3 hc2 hc2d hc6 hDK hX hreg
  have e1 : k0c2 x * (t * vmBe x - 1) = -k0DK x := by linear_combination r2 - hc2d
  have hDKC : vmA x * (-k0DK x) < vmC x * k0c6 x := by
    have h := mul_lt_mul_of_pos_left hk6 hc2
    nlinarith [h, congrArg (fun z => vmA x * z) e1, congrArg (fun z => vmC x * z) r3]
  have hc4 := w_c4 F hkJ hDKC
  have himp : k0DK x < 0 → 1 < t * vmBe x := fun hd => by
    by_contra hn
    nlinarith [mul_nonneg hc2.le (sub_nonneg.2 (not_lt.1 hn))]
  have ht' : (t ≤ 1 ∧ (t < 1 ∨ 1 < t * vmBe x)) ∨ (t - 1) * vmC x * vmGa x < (s + t - 1) * (t * vmBe x - 1) * vmA x := by
    rcases ht with ⟨h, h'⟩ | h
    · exact Or.inl ⟨h, h'.imp id himp⟩
    · right
      have h' := mul_lt_mul_of_pos_right h hga
      have e : (s + t - 1) * wKap6 x t * vmA x * vmGa x = (s + t - 1) * (t * vmBe x - 1) * vmA x := by
        unfold wKap6; field_simp
      rw [e] at h'; linarith
  obtain ⟨vA, vC, vB, v2, v5⟩ := w_vals F hc hRA hdec
  have hal1 : 1 < vmAl x := by
    rw [h_al]; nlinarith [mul_pos (sub_pos.2 hs1) hbe, h_tb]
  have e0 : ⟪x 0, wV1 x⟫ - ⟪x 4, wV1 x⟫ = -1 := by rw [← inner_sub_left]; exact vA
  have e6 : ⟪x 6, wV1 x⟫ - ⟪x 4, wV1 x⟫ = -1 := by rw [← inner_sub_left]; exact vC
  have e2 : ⟪x 2, wV1 x⟫ - ⟪x 4, wV1 x⟫ = -(vmAl x + vmGa x) := by rw [← inner_sub_left]; exact v2
  have hy5 : t * (⟪x 5, wV1 x⟫ - ⟪x 4, wV1 x⟫) = -(s + t - 1) := by rw [← inner_sub_left]; exact v5
  have hq5 : (⟪x 5, wV1 x⟫ - ⟪x 4, wV1 x⟫) + 1 < 0 := by
    have h : t * ((⟪x 5, wV1 x⟫ - ⟪x 4, wV1 x⟫) + 1) = -(s - 1) := by linear_combination hy5
    by_contra hn
    push_neg at hn
    have := mul_nonneg ht0.le hn
    linarith only [this, h, hs1]
  have m0 : 0 < ⟪x 5, wV1 x⟫ - ⟪x 2, wV1 x⟫ := by
    have h1 : 0 < t * ((⟪x 5, wV1 x⟫ - ⟪x 4, wV1 x⟫) - (⟪x 2, wV1 x⟫ - ⟪x 4, wV1 x⟫)) := by
      have : t * ((⟪x 5, wV1 x⟫ - ⟪x 4, wV1 x⟫) - (⟪x 2, wV1 x⟫ - ⟪x 4, wV1 x⟫)) =
          -(s + t - 1) + t * vmAl x + t * vmGa x := by linear_combination hy5 - t * e2
      rw [this, h_al]
      nlinarith [mul_nonneg hm.le (sub_nonneg.2 h_tb), mul_pos ht0 hga]
    have h2 := (mul_pos_iff_of_pos_left ht0).1 h1
    linarith
  have hs6A : ⟪x 6, x 0 - x 4⟫ - ⟪x 4, x 0 - x 4⟫ = 0 := by
    rw [← inner_sub_left]; exact (vm_orth hc hdec).1
  have hs6B : ⟪x 6, x 3 - x 4⟫ - ⟪x 4, x 3 - x 4⟫ = 0 := by
    rw [← inner_sub_left]; exact (vm_orth hc hdec).2
  have hs0B : ⟪x 0, x 3 - x 4⟫ - ⟪x 4, x 3 - x 4⟫ = 0 := by
    rw [← inner_sub_left]; exact hRA
  have a0 : ⟪x 0, x 0 - x 4⟫ - ⟪x 4, x 0 - x 4⟫ = vmA x := by rw [← inner_sub_left]; rfl
  have l25 : LexLt3 (⟪x 2, wV1 x⟫, ⟪x 2, x 3 - x 4⟫, ⟪x 2, x 0 - x 4⟫) (⟪x 5, wV1 x⟫, ⟪x 5, x 3 - x 4⟫, ⟪x 5, x 0 - x 4⟫) := tw_lt1 (by linarith)
  have l50 : LexLt3 (⟪x 5, wV1 x⟫, ⟪x 5, x 3 - x 4⟫, ⟪x 5, x 0 - x 4⟫) (⟪x 0, wV1 x⟫, ⟪x 0, x 3 - x 4⟫, ⟪x 0, x 0 - x 4⟫) := tw_lt1 (by linarith)
  have l60 : LexLt3 (⟪x 6, wV1 x⟫, ⟪x 6, x 3 - x 4⟫, ⟪x 6, x 0 - x 4⟫) (⟪x 0, wV1 x⟫, ⟪x 0, x 3 - x 4⟫, ⟪x 0, x 0 - x 4⟫) :=
    tw_lt3 (by linarith) (by linarith) (by linarith)
  have l04 : LexLt3 (⟪x 0, wV1 x⟫, ⟪x 0, x 3 - x 4⟫, ⟪x 0, x 0 - x 4⟫) (⟪x 4, wV1 x⟫, ⟪x 4, x 3 - x 4⟫, ⟪x 4, x 0 - x 4⟫) := tw_lt1 (by linarith)
  have l64 : LexLt3 (⟪x 6, wV1 x⟫, ⟪x 6, x 3 - x 4⟫, ⟪x 6, x 0 - x 4⟫) (⟪x 4, wV1 x⟫, ⟪x 4, x 3 - x 4⟫, ⟪x 4, x 0 - x 4⟫) := tw_lt1 (by linarith)
  have l20 : LexLt3 (⟪x 2, wV1 x⟫, ⟪x 2, x 3 - x 4⟫, ⟪x 2, x 0 - x 4⟫) (⟪x 0, wV1 x⟫, ⟪x 0, x 3 - x 4⟫, ⟪x 0, x 0 - x 4⟫) := tw_lt1 (by linarith)
  have l26 : LexLt3 (⟪x 2, wV1 x⟫, ⟪x 2, x 3 - x 4⟫, ⟪x 2, x 0 - x 4⟫) (⟪x 6, wV1 x⟫, ⟪x 6, x 3 - x 4⟫, ⟪x 6, x 0 - x 4⟫) := tw_lt1 (by linarith)
  have l24 : LexLt3 (⟪x 2, wV1 x⟫, ⟪x 2, x 3 - x 4⟫, ⟪x 2, x 0 - x 4⟫) (⟪x 4, wV1 x⟫, ⟪x 4, x 3 - x 4⟫, ⟪x 4, x 0 - x 4⟫) := tw_lt1 (by linarith)
  refine lexAny_of_view F tvL (wFr x) tvRim ({3, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 4, 5} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (3, 0, .pos), (4, 0, .zero), (4, 1, .neg), (5, 0, .neg),
      (6, 0, .pos), (7, 0, .zero), (7, 1, .pos), (8, 0, .pos)]
    ⟨w_f0 F hc4, w_f1 F, w_f2 F hc hRA hdec hga h_al hk6, w_f3 F, w_f4 F, vm_f4b F, w_f5 F h4,
      w_f6_g F hc hRA hdec hm hga h_al h_tb ht', tw_f7z F hc hRA hdec htie hk7, tw_f7p F, ?_⟩
    [] trivial [] trivial [[(2, 5)], [(5, 0)], [(6, 0)], [(0, 4)], [(6, 4)], [(2, 0)], [(2, 6)], [(2, 4)]]
    ⟨l25, l50, l60, l04, l64, l20, l26, l24⟩ (by decide)
  exact w_f8 F


theorem lexAny_of_Wtie (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hs1 : 1 < s)
    (hDK : k0DK x < 0) (hΔ : 0 < Delta24 x) (h4 : 1 ≤ oblX0 x 4)
    (htie : vmA x = wKap7 x * vmC x)
    (ht : t ≤ 1 ∨ (t - 1) * vmC x < (s + t - 1) * wKap6 x t * vmA x) : Gen.LexAny F :=
  lexAny_of_Wtie_g F hkJ hc hRA hdec ht0 hs1 hDK.le hΔ h4 htie (by
    rcases ht with h | h
    · exact Or.inl ⟨h, Or.inr hDK⟩
    · exact Or.inr h)

end Minimality.T24.OSpec
