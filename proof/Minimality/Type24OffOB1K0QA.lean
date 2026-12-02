module

public import Minimality.Type24OffOB1K0QDefs

/-!
# Type24OffOB1K0QA

Right-angle chord-64 residue of ResK0K, Carbon A126 items 3-4 (exact-checked: nopert229 notes/RISK-OFFOB1-1201.md A126 CHECK 2, 0 failures on 575k points): lexAny_of_Q_57, lexAny_of_Q_157, lexAny_of_Q_0157, lexAny_of_Q_012567. Each Q theorem goes through lexAny_of_view with levels qL and frame qFr. The signs of the facets 0, 1, 2, 5, 6 are the hypotheses h0, h1, h2, h5, h6. The other facets are derived from the pairing identity <N k, qU> = -(1/B)(f_k x3 - f_k x4) - (1/C)(f_k x6 - f_k x4). That gives f3 > 0 and f4 > 0, f7 < 0, and f8 = 0 at level 1, f8 = 0 at level 2 and f8 > 0 at level 3. The rim cycles are 1,2,3,6 (cell 57), 0,1,2,3,6 (cell 157), 0,2,3,6 (cell 0157) and 0,5,3,6 (cell 012567). Each rim is certified by a consecutive chain: z2<z3<z6<z0, or z3<z6<z0 for cell 012567. The depth facts come from qa_orth, which uses the orthogonal frame (vm_orth, hRA). The only non-trivial input is z2<z3, which follows from hk7 together with vm_alpha_pos (beta2+gamma2>1). z3<z6 is decided by the level-2 term C>0. viewOK is closed by decide for all four cells. qBG is not needed in these four cells. (workflow ra-q-ties-v5: haiku:PARTIAL -> sonnet:PROVED).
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



theorem qa_pair (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, qU x⟫ = -(1 / vmB x) * (F.f k (x 3) - F.f k (x 4)) - (1 / vmC x) * (F.f k (x 6) - F.f k (x 4)) := by
  unfold qU
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub]; ring

theorem qa_f3 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, qU x⟫ := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have f6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  rw [qa_pair, F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
  nlinarith [mul_pos (one_div_pos.2 hC) (neg_pos.2 f6)]

theorem qa_f4 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 4, qU x⟫ := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  rw [qa_pair, F.zero 4 4 (by decide), F.zero 4 6 (by decide)]
  nlinarith [mul_pos (one_div_pos.2 hB) (neg_pos.2 f3)]

theorem qa_f7 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, qU x⟫ < 0 := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  rw [qa_pair, F.zero 7 3 (by decide), F.zero 7 6 (by decide)]
  nlinarith [mul_pos (one_div_pos.2 hB) (neg_pos.2 f4), mul_pos (one_div_pos.2 hC) (neg_pos.2 f4)]

theorem qa_f8 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, qU x⟫ = 0 := by
  rw [qa_pair, F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring

theorem qa_f8b (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, x 6 - x 4⟫ = 0 := by
  rw [F.inner_sub, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring

theorem qa_f8c (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
  rw [F.inner_sub, F.zero 8 4 (by decide)]
  have : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  linarith

theorem qa_orth (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 0 - x 4, qU x⟫ = 0 ∧ ⟪x 3 - x 4, qU x⟫ = -1 ∧ ⟪x 6 - x 4, qU x⟫ = -1 ∧
      ⟪x 2 - x 4, qU x⟫ = -(vmBe x + vmGa x) ∧ ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x ∧
      ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hB0 := hB.ne'
  have hC0 := hC.ne'
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have hb : vmBe x * vmB x = ⟪x 2 - x 4, x 3 - x 4⟫ := by unfold vmBe; field_simp <;> ring
  have hg : vmGa x * vmC x = ⟪x 2 - x 4, x 6 - x 4⟫ := by unfold vmGa; field_simp <;> ring
  have hB' : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have hC' : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x := rfl
  have key : ∀ y, ⟪y, qU x⟫ = -(1 / vmB x) * ⟪y, x 3 - x 4⟫ - (1 / vmC x) * ⟪y, x 6 - x 4⟫ := by
    intro y; unfold qU; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  refine ⟨?_, ?_, ?_, ?_, hC', hBC⟩
  · rw [key, hRA, hAC]; ring
  · rw [key, hB', hBC]; field_simp <;> ring
  · rw [key, hCB, hC']; field_simp <;> ring
  · rw [key, ← hb, ← hg]; field_simp <;> ring

theorem qa_lex (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hk7 : 0 < wKap7 x) :
    LexLt3 (lexZ F qL (qFr x) 2) (lexZ F qL (qFr x) 3) ∧
    LexLt3 (lexZ F qL (qFr x) 3) (lexZ F qL (qFr x) 6) ∧
    LexLt3 (lexZ F qL (qFr x) 6) (lexZ F qL (qFr x) 0) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨o0, o3, o6, o2, oC, oBC⟩ := qa_orth F hc hRA hdec
  have hal := vm_alpha_pos F hc hRA hdec
  have hk : 1 < vmBe x + vmGa x := by
    have h := mul_pos hk7 hal
    unfold wKap7 at h
    rw [div_mul_cancel₀ _ hal.ne'] at h
    linarith
  have s0 : ⟪x 0, qU x⟫ - ⟪x 4, qU x⟫ = 0 := by rw [← inner_sub_left]; exact o0
  have s3 : ⟪x 3, qU x⟫ - ⟪x 4, qU x⟫ = -1 := by rw [← inner_sub_left]; exact o3
  have s6 : ⟪x 6, qU x⟫ - ⟪x 4, qU x⟫ = -1 := by rw [← inner_sub_left]; exact o6
  have s2 : ⟪x 2, qU x⟫ - ⟪x 4, qU x⟫ = -(vmBe x + vmGa x) := by rw [← inner_sub_left]; exact o2
  have d36 : ⟪x 6, x 6 - x 4⟫ - ⟪x 3, x 6 - x 4⟫ = vmC x := by
    rw [← inner_sub_left, show x 6 - x 3 = (x 6 - x 4) - (x 3 - x 4) by abel, inner_sub_left, oC, oBC]; ring
  refine ⟨?_, ?_, ?_⟩
  · show LexLt3 (⟪x 2, qU x⟫, ⟪x 2, x 6 - x 4⟫, ⟪x 2, x 4 - x 0⟫) (⟪x 3, qU x⟫, ⟪x 3, x 6 - x 4⟫, ⟪x 3, x 4 - x 0⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left; linarith
  · show LexLt3 (⟪x 3, qU x⟫, ⟪x 3, x 6 - x 4⟫, ⟪x 3, x 4 - x 0⟫) (⟪x 6, qU x⟫, ⟪x 6, x 6 - x 4⟫, ⟪x 6, x 4 - x 0⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    exact ⟨by linarith, Or.inl (by linarith)⟩
  · show LexLt3 (⟪x 6, qU x⟫, ⟪x 6, x 6 - x 4⟫, ⟪x 6, x 4 - x 0⟫) (⟪x 0, qU x⟫, ⟪x 0, x 6 - x 4⟫, ⟪x 0, x 4 - x 0⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left; linarith


def qaRim57 : ZMod 4 → Fin 7 := ![1, 2, 3, 6]
example : cycOK qaRim57 ({0, 1, 2, 3, 4, 6, 8} : Finset (Fin 9)) ({5, 7} : Finset (Fin 9)) = true := by
  unfold qaRim57; decide
/-- General form of `lexAny_of_Q_57`: drops the unused hypotheses `hkJ hs ht0 hst hDK hB3`. -/
theorem lexAny_of_Q_57_g
    (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hk7 : 0 < wKap7 x)
    (h0 : 0 < ⟪F.N 0, qU x⟫)
    (h1 : 0 < ⟪F.N 1, qU x⟫)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : 0 < ⟪F.N 6, qU x⟫)
    : Gen.LexAny F := by
  obtain ⟨l23, l36, l60⟩ := qa_lex F hc hRA hdec hk7
  exact lexAny_of_view F qL (qFr x) qaRim57 ({0, 1, 2, 3, 4, 6, 8} : Finset (Fin 9)) ({5, 7} : Finset (Fin 9))
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .pos), (3, 0, .pos), (4, 0, .pos), (5, 0, .neg), (6, 0, .pos), (7, 0, .neg), (8, 0, .zero), (8, 1, .zero), (8, 2, .pos)]
    ⟨h0, h1, h2, qa_f3 F, qa_f4 F, h5, h6, qa_f7 F, qa_f8 F, qa_f8b F, qa_f8c F⟩
    [] trivial [] trivial [[(2, 3)], [(3, 6)]] ⟨l23, l36⟩ (by decide)

theorem lexAny_of_Q_57 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hk7 : 0 < wKap7 x)
    (h0 : 0 < ⟪F.N 0, qU x⟫)
    (h1 : 0 < ⟪F.N 1, qU x⟫)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : 0 < ⟪F.N 6, qU x⟫) : Gen.LexAny F :=
  lexAny_of_Q_57_g F hc hRA hdec hk7 h0 h1 h2 h5 h6

def qaRim157 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 6]
example : cycOK qaRim157 ({0, 2, 3, 4, 6, 8} : Finset (Fin 9)) ({1, 5, 7} : Finset (Fin 9)) = true := by
  unfold qaRim157; decide
/-- General form of `lexAny_of_Q_157`: drops the unused hypotheses `hkJ hs ht0 hst hDK hB3`. -/
theorem lexAny_of_Q_157_g
    (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hk7 : 0 < wKap7 x)
    (h0 : 0 < ⟪F.N 0, qU x⟫)
    (h1 : ⟪F.N 1, qU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : 0 < ⟪F.N 6, qU x⟫)
    : Gen.LexAny F := by
  obtain ⟨l23, l36, l60⟩ := qa_lex F hc hRA hdec hk7
  exact lexAny_of_view F qL (qFr x) qaRim157 ({0, 2, 3, 4, 6, 8} : Finset (Fin 9)) ({1, 5, 7} : Finset (Fin 9))
    [(0, 0, .pos), (1, 0, .neg), (2, 0, .pos), (3, 0, .pos), (4, 0, .pos), (5, 0, .neg), (6, 0, .pos), (7, 0, .neg), (8, 0, .zero), (8, 1, .zero), (8, 2, .pos)]
    ⟨h0, h1, h2, qa_f3 F, qa_f4 F, h5, h6, qa_f7 F, qa_f8 F, qa_f8b F, qa_f8c F⟩
    [] trivial [] trivial [[(2, 3)], [(3, 6)], [(6, 0)]] ⟨l23, l36, l60⟩ (by decide)

theorem lexAny_of_Q_157 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hk7 : 0 < wKap7 x)
    (h0 : 0 < ⟪F.N 0, qU x⟫)
    (h1 : ⟪F.N 1, qU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : 0 < ⟪F.N 6, qU x⟫) : Gen.LexAny F :=
  lexAny_of_Q_157_g F hc hRA hdec hk7 h0 h1 h2 h5 h6

def qaRim0157 : ZMod 4 → Fin 7 := ![0, 2, 3, 6]
example : cycOK qaRim0157 ({2, 3, 4, 6, 8} : Finset (Fin 9)) ({0, 1, 5, 7} : Finset (Fin 9)) = true := by
  unfold qaRim0157; decide
/-- General form of `lexAny_of_Q_0157`: drops the unused hypotheses `hkJ hs ht0 hst hDK hB3`. -/
theorem lexAny_of_Q_0157_g
    (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hk7 : 0 < wKap7 x)
    (h0 : ⟪F.N 0, qU x⟫ < 0)
    (h1 : ⟪F.N 1, qU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : 0 < ⟪F.N 6, qU x⟫)
    : Gen.LexAny F := by
  obtain ⟨l23, l36, l60⟩ := qa_lex F hc hRA hdec hk7
  exact lexAny_of_view F qL (qFr x) qaRim0157 ({2, 3, 4, 6, 8} : Finset (Fin 9)) ({0, 1, 5, 7} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .pos), (3, 0, .pos), (4, 0, .pos), (5, 0, .neg), (6, 0, .pos), (7, 0, .neg), (8, 0, .zero), (8, 1, .zero), (8, 2, .pos)]
    ⟨h0, h1, h2, qa_f3 F, qa_f4 F, h5, h6, qa_f7 F, qa_f8 F, qa_f8b F, qa_f8c F⟩
    [] trivial [] trivial [[(2, 3)], [(3, 6)], [(6, 0)]] ⟨l23, l36, l60⟩ (by decide)

theorem lexAny_of_Q_0157 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hk7 : 0 < wKap7 x)
    (h0 : ⟪F.N 0, qU x⟫ < 0)
    (h1 : ⟪F.N 1, qU x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, qU x⟫)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : 0 < ⟪F.N 6, qU x⟫) : Gen.LexAny F :=
  lexAny_of_Q_0157_g F hc hRA hdec hk7 h0 h1 h2 h5 h6

def qaRim012567 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]
example : cycOK qaRim012567 ({3, 4, 8} : Finset (Fin 9)) ({0, 1, 2, 5, 6, 7} : Finset (Fin 9)) = true := by
  unfold qaRim012567; decide
/-- General form of `lexAny_of_Q_012567`: drops the unused hypotheses `hkJ hs ht0 hst hDK hB3`. -/
theorem lexAny_of_Q_012567_g
    (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hk7 : 0 < wKap7 x)
    (h0 : ⟪F.N 0, qU x⟫ < 0)
    (h1 : ⟪F.N 1, qU x⟫ < 0)
    (h2 : ⟪F.N 2, qU x⟫ < 0)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : ⟪F.N 6, qU x⟫ < 0)
    : Gen.LexAny F := by
  obtain ⟨l23, l36, l60⟩ := qa_lex F hc hRA hdec hk7
  exact lexAny_of_view F qL (qFr x) qaRim012567 ({3, 4, 8} : Finset (Fin 9)) ({0, 1, 2, 5, 6, 7} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (3, 0, .pos), (4, 0, .pos), (5, 0, .neg), (6, 0, .neg), (7, 0, .neg), (8, 0, .zero), (8, 1, .zero), (8, 2, .pos)]
    ⟨h0, h1, h2, qa_f3 F, qa_f4 F, h5, h6, qa_f7 F, qa_f8 F, qa_f8b F, qa_f8c F⟩
    [] trivial [] trivial [[(3, 6)], [(6, 0)]] ⟨l36, l60⟩ (by decide)

theorem lexAny_of_Q_012567 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hk7 : 0 < wKap7 x)
    (h0 : ⟪F.N 0, qU x⟫ < 0)
    (h1 : ⟪F.N 1, qU x⟫ < 0)
    (h2 : ⟪F.N 2, qU x⟫ < 0)
    (h5 : ⟪F.N 5, qU x⟫ < 0)
    (h6 : ⟪F.N 6, qU x⟫ < 0) : Gen.LexAny F :=
  lexAny_of_Q_012567_g F hc hRA hdec hk7 h0 h1 h2 h5 h6

end Minimality.T24.OSpec
