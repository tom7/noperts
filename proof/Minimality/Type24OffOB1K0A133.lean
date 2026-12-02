module

public import Minimality.Type24OffOB1K0VBC
public import Minimality.Type24OffOB1K0VS
public import Minimality.Type24OffOB1K0QDefs
public import Minimality.Type24OffOB1K0Close3
public import Minimality.Type24OffOB1K0W
public import Minimality.Type24OffOB1K0VmAC

/-!
# Type24OffOB1K0A133

Carbon A133 letters on K0OpenRAr: V_BC f0 = + branch, V_BC / Q tie forms, V_05^- (metric-free facet signs) and V_25346 (a3 = a4 stratum; closes the four NOPOOL points). Checked in A133 CHECK K (RISK-OFFOB1-1201). (workflow lean-tiered: haiku 5/6; sonnet r1 PROVED -> 6/6; Haiku proved a133_VBCn, a133_VBCs_gt, a133_VBCs_lt, a133_Q57_tie, a133_V05m).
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
/-- Lex-positive / lex-negative triple of reals: first nonzero entry is positive / negative.  A lex facet sign
`f(l1) , f(l2), f(l3)` of a view `lex(l1, l2, l3)` (strict sign is the case `a ≠ 0`). -/
def lexPos3 (a b c : ℝ) : Prop := 0 < a ∨ (a = 0 ∧ 0 < b) ∨ (a = 0 ∧ b = 0 ∧ 0 < c)
def lexNeg3 (a b c : ℝ) : Prop := a < 0 ∨ (a = 0 ∧ b < 0) ∨ (a = 0 ∧ b = 0 ∧ c < 0)

-- from h_a133_VBCn_1.lean
/-- A lex-positive triple (`lexPos3`) is `LexPos3`. -/
theorem a133_VBCn_lp {a b c : ℝ} (h : lexPos3 a b c) : LexPos3 a b c := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, Or.inl h2⟩
  · exact Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩

/-- A lex-negative triple (`lexNeg3`) negates to a `LexPos3` triple. -/
theorem a133_VBCn_ln {a b c : ℝ} (h : lexNeg3 a b c) : LexPos3 (-a) (-b) (-c) := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by simp [h1], Or.inl (by linarith)⟩
  · exact Or.inr ⟨by simp [h1], Or.inr ⟨by simp [h2], by linarith⟩⟩

/-- The rim `0, 1, 2, 6, 4` of the 5-rim view. -/
def a133_VBCn_rim : ZMod 5 → Fin 7 := ![0, 1, 2, 6, 4]

/-- Level-0 strict comparison of two vertices on the `vbL1` view. -/
theorem a133_VBCn_lt0 (F : S0xFac 9 s0x_S24 x) (v w : Fin 7)
    (h : ⟪x v - x 4, vbU x⟫ < ⟪x w - x 4, vbU x⟫) :
    LexLt3 (lexZ F vbL1 (vbFr x) v) (lexZ F vbL1 (vbFr x) w) := by
  rw [inner_sub_left, inner_sub_left] at h
  show LexPos3 (⟪x w, vbU x⟫ - ⟪x v, vbU x⟫) (⟪x w, x 4 - x 0⟫ - ⟪x v, x 4 - x 0⟫)
    (⟪x w, x 3 - x 4⟫ - ⟪x v, x 3 - x 4⟫)
  exact Or.inl (by linarith)

/-- The rim comparison `z1 < z4` on the `vbL1` view, from the level-0 strict or the tie case. -/
theorem a133_VBCn_lt14 (F : S0xFac 9 s0x_S24 x)
    (h : ⟪x 1 - x 4, vbU x⟫ < 0 ∨ (⟪x 1 - x 4, vbU x⟫ = 0 ∧ 1 < vsAl1 x)) :
    LexLt3 (lexZ F vbL1 (vbFr x) 1) (lexZ F vbL1 (vbFr x) 4) := by
  show LexPos3 (⟪x 4, vbU x⟫ - ⟪x 1, vbU x⟫) (⟪x 4, x 4 - x 0⟫ - ⟪x 1, x 4 - x 0⟫)
    (⟪x 4, x 3 - x 4⟫ - ⟪x 1, x 3 - x 4⟫)
  rcases h with h | ⟨h0, h⟩
  · rw [inner_sub_left] at h
    exact Or.inl (by linarith)
  · have hA := (vm_ABC_pos F).1
    have h' := (one_lt_div hA).1 h
    have key : ⟪x 4, x 4 - x 0⟫ - ⟪x 1, x 4 - x 0⟫ = ⟪x 1 - x 4, x 0 - x 4⟫ := by
      rw [← inner_sub_left, show x 4 - x 1 = -(x 1 - x 4) from (neg_sub _ _).symm,
        show x 4 - x 0 = -(x 0 - x 4) from (neg_sub _ _).symm, inner_neg_left, inner_neg_right, neg_neg]
    rw [inner_sub_left] at h0
    refine Or.inr ⟨by linarith, Or.inl ?_⟩
    linarith

/-- Comparison `z1 < z0` on the `vbL1` view (level 0 of `z0` is zero; tie case uses `vsAl1 > 1`). -/
theorem a133_VBCn_lt10 (F : S0xFac 9 s0x_S24 x) (hz0 : ⟪x 0 - x 4, vbU x⟫ = 0)
    (h : ⟪x 1 - x 4, vbU x⟫ < 0 ∨ (⟪x 1 - x 4, vbU x⟫ = 0 ∧ 1 < vsAl1 x)) :
    LexLt3 (lexZ F vbL1 (vbFr x) 1) (lexZ F vbL1 (vbFr x) 0) := by
  show LexPos3 (⟪x 0, vbU x⟫ - ⟪x 1, vbU x⟫) (⟪x 0, x 4 - x 0⟫ - ⟪x 1, x 4 - x 0⟫)
    (⟪x 0, x 3 - x 4⟫ - ⟪x 1, x 3 - x 4⟫)
  rw [inner_sub_left] at hz0
  rcases h with h | ⟨h0, h⟩
  · rw [inner_sub_left] at h
    exact Or.inl (by linarith)
  · rw [inner_sub_left] at h0
    have hA : 0 < vmA x := (vm_ABC_pos F).1
    have h' := (one_lt_div hA).1 h
    have key : ⟪x 0 - x 1, x 4 - x 0⟫ = ⟪x 1 - x 4, x 0 - x 4⟫ - vmA x := by
      rw [show x 0 - x 1 = (x 0 - x 4) - (x 1 - x 4) by abel, show x 4 - x 0 = -(x 0 - x 4) by abel]
      simp only [inner_sub_left, inner_neg_right, vmA]
      ring
    refine Or.inr ⟨by linarith, Or.inl ?_⟩
    rw [← inner_sub_left, key]
    linarith

theorem a133_VBCn (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hy : vmBe x / vmGa x < vmC x / vmB x)
    (h0 : lexPos3 ⟪F.N 0, vbU x⟫ ⟪F.N 0, -(x 0 - x 4)⟫ ⟪F.N 0, x 3 - x 4⟫)
    (h1 : lexNeg3 ⟪F.N 1, vbU x⟫ ⟪F.N 1, -(x 0 - x 4)⟫ ⟪F.N 1, x 3 - x 4⟫)
    (h5 : lexNeg3 ⟪F.N 5, vbU x⟫ ⟪F.N 5, -(x 0 - x 4)⟫ ⟪F.N 5, x 3 - x 4⟫)
    (h2 : lexPos3 ⟪F.N 2, vbU x⟫ ⟪F.N 2, -(x 0 - x 4)⟫ ⟪F.N 2, x 3 - x 4⟫)
    (h6 : lexPos3 ⟪F.N 6, vbU x⟫ ⟪F.N 6, -(x 0 - x 4)⟫ ⟪F.N 6, x 3 - x 4⟫)
    (hzA : ⟪x 1 - x 4, vbU x⟫ < 0 ∨ (⟪x 1 - x 4, vbU x⟫ = 0 ∧ 1 < vsAl1 x))
    (hzB : ⟪x 2 - x 4, vbU x⟫ < ⟪x 1 - x 4, vbU x⟫ ∨ ⟪x 2 - x 4, vbU x⟫ < ⟪x 6 - x 4, vbU x⟫) : Gen.LexAny F := by
  have hl0 := vb_lam_pos F hc hRA hdec
  have hlC := (vb_lam_lt hy).2
  obtain ⟨l04, l20, l60⟩ := vb_lex1 F hc hRA hdec (vb_lam_lt hy).1
  have hz1 := a133_VBCn_lt14 F hzA
  have o0 := (vb_orth F hc hRA hdec).1
  have hz10 := a133_VBCn_lt10 F o0 hzA
  have hz : LexLt3 (lexZ F vbL1 (vbFr x) 2) (lexZ F vbL1 (vbFr x) 1) ∨
      LexLt3 (lexZ F vbL1 (vbFr x) 2) (lexZ F vbL1 (vbFr x) 6) :=
    hzB.imp (a133_VBCn_lt0 F 2 1) (a133_VBCn_lt0 F 2 6)
  rw [neg_sub] at h0 h1 h5 h2 h6
  have p0 := a133_VBCn_lp h0
  have p1 := a133_VBCn_ln h1
  have p5 := a133_VBCn_ln h5
  have p2 := a133_VBCn_lp h2
  have p6 := a133_VBCn_lp h6
  have p4 : LexPos3 (-⟪F.N 4, vbU x⟫) (-⟪F.N 4, x 4 - x 0⟫) (-⟪F.N 4, x 3 - x 4⟫) :=
    Or.inl (neg_pos.2 (vb_f4 F))
  refine lexAny_of_view F vbL1 (vbFr x) a133_VBCn_rim ({0, 2, 3, 6, 7, 8} : Finset (Fin 9))
    ({1, 4, 5} : Finset (Fin 9))
    [(3, 0, .pos), (7, 0, .pos), (8, 0, .zero), (8, 1, .pos)]
    ⟨vb_f3 F hl0, vb_f7_pos F hlC, vb_f8 F, ?_⟩
    [] trivial
    [(0, true), (2, true), (6, true), (1, false), (4, false), (5, false)]
    ⟨p0, p2, p6, p1, p4, p5⟩
    [[(0, 4)], [(1, 0)], [(2, 0)], [(6, 0)], [(2, 1), (2, 6)]]
    ⟨l04, hz10, l20, l60, hz⟩ (by decide)
  show 0 < ⟪F.N 8, x 4 - x 0⟫
  rw [F.inner_sub, F.zero 8 4 (by decide)]
  have : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  linarith

-- END BASE

-- from h_a133_VBCs_gt_1.lean
/-- Lex-negative triple gives the negated lex-positive triple (the facet letter `FacLex _ _ _ t false`). -/
theorem a133_VBCs_gt_neg (a b c : ℝ) (h : lexNeg3 a b c) :
    Minimality.LexCell.LexPos3 (-a) (-b) (-c) := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl (neg_pos.mpr h)
  · exact Or.inr ⟨neg_eq_zero.mpr h1, Or.inl (neg_pos.mpr h2)⟩
  · exact Or.inr ⟨neg_eq_zero.mpr h1, Or.inr ⟨neg_eq_zero.mpr h2, neg_pos.mpr h3⟩⟩

/-- Lex-positive triple gives the lex-positive triple (the facet letter `FacLex _ _ _ t true`). -/
theorem a133_VBCs_gt_pos (a b c : ℝ) (h : lexPos3 a b c) :
    Minimality.LexCell.LexPos3 a b c := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, Or.inl h2⟩
  · exact Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩

theorem a133_VBCs_gt (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hy : vmBe x / vmGa x < vmC x / vmB x)
    (h0 : lexNeg3 ⟪F.N 0, vbU x⟫ ⟪F.N 0, -(x 0 - x 4)⟫ ⟪F.N 0, x 3 - x 4⟫)
    (h1 : lexNeg3 ⟪F.N 1, vbU x⟫ ⟪F.N 1, -(x 0 - x 4)⟫ ⟪F.N 1, x 3 - x 4⟫)
    (h5 : lexNeg3 ⟪F.N 5, vbU x⟫ ⟪F.N 5, -(x 0 - x 4)⟫ ⟪F.N 5, x 3 - x 4⟫)
    (h2 : lexPos3 ⟪F.N 2, vbU x⟫ ⟪F.N 2, -(x 0 - x 4)⟫ ⟪F.N 2, x 3 - x 4⟫)
    (h6 : lexPos3 ⟪F.N 6, vbU x⟫ ⟪F.N 6, -(x 0 - x 4)⟫ ⟪F.N 6, x 3 - x 4⟫) : Gen.LexAny F := by
  have hl0 := vb_lam_pos F hc hRA hdec
  obtain ⟨hlg, hlC⟩ := vb_lam_lt hy
  obtain ⟨l04, l20, l60⟩ := vb_lex1 F hc hRA hdec hlg
  rw [neg_sub] at h0 h1 h5 h2 h6
  have k0 : FacLex F vbL1 (vbFr x) 0 false := by
    show Minimality.LexCell.LexPos3 (-⟪F.N 0, vbU x⟫) (-⟪F.N 0, x 4 - x 0⟫) (-⟪F.N 0, x 3 - x 4⟫)
    exact a133_VBCs_gt_neg _ _ _ h0
  have k1 : FacLex F vbL1 (vbFr x) 1 false := by
    show Minimality.LexCell.LexPos3 (-⟪F.N 1, vbU x⟫) (-⟪F.N 1, x 4 - x 0⟫) (-⟪F.N 1, x 3 - x 4⟫)
    exact a133_VBCs_gt_neg _ _ _ h1
  have k5 : FacLex F vbL1 (vbFr x) 5 false := by
    show Minimality.LexCell.LexPos3 (-⟪F.N 5, vbU x⟫) (-⟪F.N 5, x 4 - x 0⟫) (-⟪F.N 5, x 3 - x 4⟫)
    exact a133_VBCs_gt_neg _ _ _ h5
  have k2 : FacLex F vbL1 (vbFr x) 2 true := by
    show Minimality.LexCell.LexPos3 ⟪F.N 2, vbU x⟫ ⟪F.N 2, x 4 - x 0⟫ ⟪F.N 2, x 3 - x 4⟫
    exact a133_VBCs_gt_pos _ _ _ h2
  have k6 : FacLex F vbL1 (vbFr x) 6 true := by
    show Minimality.LexCell.LexPos3 ⟪F.N 6, vbU x⟫ ⟪F.N 6, x 4 - x 0⟫ ⟪F.N 6, x 3 - x 4⟫
    exact a133_VBCs_gt_pos _ _ _ h6
  refine lexAny_of_view F vbL1 (vbFr x) vbRim1 ({2, 3, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 4, 5} : Finset (Fin 9))
    [(3, 0, .pos), (4, 0, .neg), (7, 0, .pos), (8, 0, .zero), (8, 1, .pos)]
    ⟨vb_f3 F hl0, vb_f4 F, vb_f7_pos F hlC, vb_f8 F, ?_⟩
    [] trivial [(0, false), (1, false), (5, false), (2, true), (6, true)] ⟨k0, k1, k5, k2, k6⟩
    [[(0, 4)], [(2, 0)], [(6, 0)]] ⟨l04, l20, l60⟩ (by decide)
  show 0 < ⟪F.N 8, x 4 - x 0⟫
  rw [F.inner_sub, F.zero 8 4 (by decide)]
  have : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  linarith

-- from h_a133_VBCs_lt_1.lean
theorem a133_VBCs_lt_neg_to (a b c : ℝ) (h : lexNeg3 a b c) : LexPos3 (-a) (-b) (-c) := by
  unfold lexNeg3 at h
  unfold LexPos3
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨neg_eq_zero.mpr h1, Or.inl (by linarith)⟩
  · exact Or.inr ⟨neg_eq_zero.mpr h1, Or.inr ⟨neg_eq_zero.mpr h2, by linarith⟩⟩

theorem a133_VBCs_lt_pos_to (a b c : ℝ) (h : lexPos3 a b c) : LexPos3 a b c := by
  unfold lexPos3 at h
  unfold LexPos3
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, Or.inl h2⟩
  · exact Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩


theorem a133_VBCs_lt (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hy : vmC x / vmB x < vmBe x / vmGa x)
    (h0 : lexNeg3 ⟪F.N 0, vbU x⟫ ⟪F.N 0, x 0 - x 4⟫ ⟪F.N 0, x 3 - x 4⟫)
    (h1 : lexNeg3 ⟪F.N 1, vbU x⟫ ⟪F.N 1, x 0 - x 4⟫ ⟪F.N 1, x 3 - x 4⟫)
    (h5 : lexNeg3 ⟪F.N 5, vbU x⟫ ⟪F.N 5, x 0 - x 4⟫ ⟪F.N 5, x 3 - x 4⟫)
    (h2 : lexPos3 ⟪F.N 2, vbU x⟫ ⟪F.N 2, x 0 - x 4⟫ ⟪F.N 2, x 3 - x 4⟫)
    (h6 : lexPos3 ⟪F.N 6, vbU x⟫ ⟪F.N 6, x 0 - x 4⟫ ⟪F.N 6, x 3 - x 4⟫) : Gen.LexAny F := by
  have hl0 := vb_lam_pos F hc hRA hdec
  obtain ⟨hlC, hlg⟩ := vb_lam_gt hy
  obtain ⟨l40, l02, l03⟩ := vb_lex2 F hc hRA hdec hlg
  refine lexAny_of_view F vbL2 (vbFr x) vbRim2 ({2, 3, 6} : Finset (Fin 9)) ({0, 1, 4, 5, 7, 8} : Finset (Fin 9))
    [(3, 0, .pos), (4, 0, .neg), (7, 0, .neg), (8, 0, .zero), (8, 1, .neg)]
    ⟨vb_f3 F hl0, vb_f4 F, vb_f7_neg F hlC, vb_f8 F, ?_⟩
    [] trivial [(0, false), (1, false), (5, false), (2, true), (6, true)]
    ⟨a133_VBCs_lt_neg_to _ _ _ h0, a133_VBCs_lt_neg_to _ _ _ h1, a133_VBCs_lt_neg_to _ _ _ h5,
      a133_VBCs_lt_pos_to _ _ _ h2, a133_VBCs_lt_pos_to _ _ _ h6⟩
    [[(4, 0)], [(0, 2)], [(0, 3)]] ⟨l40, l02, l03⟩ (by decide)
  show ⟪F.N 8, x 0 - x 4⟫ < 0
  rw [F.inner_sub, F.zero 8 4 (by decide)]
  have : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  linarith

-- from h_a133_Q57_tie_1.lean
theorem a133_Q57_tie_qa_pair (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, qU x⟫ = -(1 / vmB x) * (F.f k (x 3) - F.f k (x 4)) - (1 / vmC x) * (F.f k (x 6) - F.f k (x 4)) := by
  unfold qU
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub]; ring

theorem a133_Q57_tie_qa_f3 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, qU x⟫ := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have f6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  rw [a133_Q57_tie_qa_pair, F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
  nlinarith [mul_pos (one_div_pos.2 hC) (neg_pos.2 f6)]

theorem a133_Q57_tie_qa_f4 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 4, qU x⟫ := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  rw [a133_Q57_tie_qa_pair, F.zero 4 4 (by decide), F.zero 4 6 (by decide)]
  nlinarith [mul_pos (one_div_pos.2 hB) (neg_pos.2 f3)]

theorem a133_Q57_tie_qa_f7 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, qU x⟫ < 0 := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  rw [a133_Q57_tie_qa_pair, F.zero 7 3 (by decide), F.zero 7 6 (by decide)]
  nlinarith [mul_pos (one_div_pos.2 hB) (neg_pos.2 f4), mul_pos (one_div_pos.2 hC) (neg_pos.2 f4)]

theorem a133_Q57_tie_qa_f8 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, qU x⟫ = 0 := by
  rw [a133_Q57_tie_qa_pair, F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring

theorem a133_Q57_tie_qa_f8b (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, x 6 - x 4⟫ = 0 := by
  rw [F.inner_sub, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring

theorem a133_Q57_tie_qa_f8c (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
  rw [F.inner_sub, F.zero 8 4 (by decide)]
  have : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  linarith

theorem a133_Q57_tie_qa_orth (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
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

theorem a133_Q57_tie_qa_lex (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hk7 : 0 < wKap7 x) :
    LexLt3 (lexZ F qL (qFr x) 2) (lexZ F qL (qFr x) 3) ∧
    LexLt3 (lexZ F qL (qFr x) 3) (lexZ F qL (qFr x) 6) ∧
    LexLt3 (lexZ F qL (qFr x) 6) (lexZ F qL (qFr x) 0) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨o0, o3, o6, o2, oC, oBC⟩ := a133_Q57_tie_qa_orth F hc hRA hdec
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


def a133_Q57_tie_qaRim57 : ZMod 4 → Fin 7 := ![1, 2, 3, 6]
example : cycOK a133_Q57_tie_qaRim57 ({0, 1, 2, 3, 4, 6, 8} : Finset (Fin 9)) ({5, 7} : Finset (Fin 9)) = true := by
  unfold a133_Q57_tie_qaRim57; decide

theorem a133_Q57_tie_posL (a b c : ℝ) (h : lexPos3 a b c) : LexPos3 a b c := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, Or.inl h2⟩
  · exact Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩

theorem a133_Q57_tie_negL (a b c : ℝ) (h : lexNeg3 a b c) : LexPos3 (-a) (-b) (-c) := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
  · exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

theorem a133_Q57_tie_e (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, x 4 - x 0⟫ = ⟪F.N k, -(x 0 - x 4)⟫ := by
  rw [neg_sub]

theorem a133_Q57_tie_up (F : S0xFac 9 s0x_S24 x) (k : Fin 9)
    (h : lexPos3 ⟪F.N k, qU x⟫ ⟪F.N k, x 6 - x 4⟫ ⟪F.N k, -(x 0 - x 4)⟫) :
    LexPos3 ⟪F.N k, qU x⟫ ⟪F.N k, x 6 - x 4⟫ ⟪F.N k, x 4 - x 0⟫ := by
  rw [a133_Q57_tie_e F k]
  exact a133_Q57_tie_posL _ _ _ h

theorem a133_Q57_tie_dn (F : S0xFac 9 s0x_S24 x) (k : Fin 9)
    (h : lexNeg3 ⟪F.N k, qU x⟫ ⟪F.N k, x 6 - x 4⟫ ⟪F.N k, -(x 0 - x 4)⟫) :
    LexPos3 (-⟪F.N k, qU x⟫) (-⟪F.N k, x 6 - x 4⟫) (-⟪F.N k, x 4 - x 0⟫) := by
  rw [a133_Q57_tie_e F k]
  exact a133_Q57_tie_negL _ _ _ h

theorem a133_Q57_tie (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hk7 : 0 < wKap7 x)
    (h0 : lexPos3 ⟪F.N 0, qU x⟫ ⟪F.N 0, x 6 - x 4⟫ ⟪F.N 0, -(x 0 - x 4)⟫)
    (h1 : lexPos3 ⟪F.N 1, qU x⟫ ⟪F.N 1, x 6 - x 4⟫ ⟪F.N 1, -(x 0 - x 4)⟫)
    (h2 : lexPos3 ⟪F.N 2, qU x⟫ ⟪F.N 2, x 6 - x 4⟫ ⟪F.N 2, -(x 0 - x 4)⟫)
    (h5 : lexNeg3 ⟪F.N 5, qU x⟫ ⟪F.N 5, x 6 - x 4⟫ ⟪F.N 5, -(x 0 - x 4)⟫)
    (h6 : lexPos3 ⟪F.N 6, qU x⟫ ⟪F.N 6, x 6 - x 4⟫ ⟪F.N 6, -(x 0 - x 4)⟫) : Gen.LexAny F := by
  obtain ⟨l23, l36, l60⟩ := a133_Q57_tie_qa_lex F hc hRA hdec hk7
  exact lexAny_of_view F qL (qFr x) a133_Q57_tie_qaRim57 ({0, 1, 2, 3, 4, 6, 8} : Finset (Fin 9))
    ({5, 7} : Finset (Fin 9))
    [(3, 0, .pos), (4, 0, .pos), (7, 0, .neg), (8, 0, .zero), (8, 1, .zero), (8, 2, .pos)]
    ⟨a133_Q57_tie_qa_f3 F, a133_Q57_tie_qa_f4 F, a133_Q57_tie_qa_f7 F, a133_Q57_tie_qa_f8 F,
      a133_Q57_tie_qa_f8b F, a133_Q57_tie_qa_f8c F⟩
    [] trivial [(0, true), (1, true), (2, true), (5, false), (6, true)]
    ⟨a133_Q57_tie_up F 0 h0, a133_Q57_tie_up F 1 h1, a133_Q57_tie_up F 2 h2,
      a133_Q57_tie_dn F 5 h5, a133_Q57_tie_up F 6 h6⟩
    [[(2, 3)], [(3, 6)]] ⟨l23, l36⟩ (by decide)

-- from h_a133_V05m_2.lean
/-- The levels of the K2-A view: `lex(x0 - x5, x4 - x6, x0 - x4)`. -/
def a133L : Fin 3 → Lev := ![.pair 0 5, .pair 4 6, .pair 0 4]
/-- The 5-cycle `2, 5, 3, 4, 6` (rim of K2-A). -/
def a133c : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
def a133U : Finset (Fin 9) := {0, 1, 2, 3, 4, 5}
def a133Dn : Finset (Fin 9) := {6, 7, 8}
def a133ff : List FacFact := [(5, 0, .pos), (7, 0, .neg), (8, 0, .neg)]
def a133lf : List (Fin 9 × Bool) := [(2, true)]
def a133lr : List (List (Fin 7 × Fin 7)) := [[(2, 5)], [(5, 3)], [(3, 6)], [(6, 4)]]

/-- The K2-A ambient identity `t (x0 - x5) = (1 - s) e_A - e_B`. -/
theorem a133_V05m_ident {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    t • (x 0 - x 5) = (1 - s) • (x 0 - x 4) - (x 3 - x 4) := by
  rw [show x 3 - x 4 = (x 3 - x 0) + (x 0 - x 4) by abel, hdec]
  module

/-- Facet 5 at level 1 (`a5 > 1`). -/
theorem a133_V05m_f5 (F : S0xFac 9 s0x_S24 x) (h5 : 1 < oblX0 x 5) :
    0 < ⟪F.N 5, x 0 - x 5⟫ := by
  have e := fac_eval F 5 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  have f0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have e' : F.f 5 (x 5) = oblX0 x 5 * F.f 5 (x 0) := by rw [e]; ring
  have hi := F.inner_sub 5 0 5
  rw [hi, e']
  nlinarith [mul_pos (neg_pos.2 f0) (sub_pos.2 h5)]

/-- Facet 7 at level 1. -/
theorem a133_V05m_f7 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (hs1 : s < 1) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪F.N 7, x 0 - x 5⟫ < 0 := by
  have key : t * ⟪F.N 7, x 0 - x 5⟫ = (1 - s) * ⟪F.N 7, x 0 - x 4⟫ - ⟪F.N 7, x 3 - x 4⟫ := by
    rw [← real_inner_smul_right, a133_V05m_ident hdec, inner_sub_right, real_inner_smul_right]
  have h1 := F.inner_sub 7 0 5
  have h2 := F.inner_sub 7 0 4
  have h3 := F.inner_sub 7 3 4
  have z3 : F.f 7 (x 3) = 0 := F.zero 7 3 (by decide)
  have f0 : F.f 7 (x 0) < 0 := F.neg 7 0 (by decide)
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have hneg : (1 - s) * F.f 7 (x 0) + s * F.f 7 (x 4) < 0 := by
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hs1) f0, mul_neg_of_pos_of_neg hs f4]
  rw [h1, h2, h3, z3] at key
  rw [h1]
  by_contra h
  push_neg at h
  nlinarith [mul_nonneg ht0.le h]

/-- Facet 8 at level 1. -/
theorem a133_V05m_f8 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs1 : s < 1) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪F.N 8, x 0 - x 5⟫ < 0 := by
  have key : t * ⟪F.N 8, x 0 - x 5⟫ = (1 - s) * ⟪F.N 8, x 0 - x 4⟫ - ⟪F.N 8, x 3 - x 4⟫ := by
    rw [← real_inner_smul_right, a133_V05m_ident hdec, inner_sub_right, real_inner_smul_right]
  have h1 := F.inner_sub 8 0 5
  have h2 := F.inner_sub 8 0 4
  have h3 := F.inner_sub 8 3 4
  have z3 : F.f 8 (x 3) = 0 := F.zero 8 3 (by decide)
  have z4 : F.f 8 (x 4) = 0 := F.zero 8 4 (by decide)
  have f0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have hneg : (1 - s) * F.f 8 (x 0) < 0 := mul_neg_of_pos_of_neg (sub_pos.2 hs1) f0
  rw [h1, h2, h3, z3, z4] at key
  rw [h1]
  by_contra h
  push_neg at h
  nlinarith [mul_nonneg ht0.le h]

/-- Facet 2 on the K2-A levels (whole-facet letter): `LexPos3` of `(0, ⟪N2,x4-x6⟫, ⟪N2,x0-x4⟫)`. -/
theorem a133_V05m_f2 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hDK : k0DK x ≤ 0) :
    LexPos3 ⟪F.N 2, x 0 - x 5⟫ ⟪F.N 2, x 4 - x 6⟫ ⟪F.N 2, x 0 - x 4⟫ := by
  have S := k0_S48_2 F hkJ
  have a5 := vm_a5_pos F
  have f6 : F.f 2 (x 6) < 0 := F.neg 2 6 (by decide)
  have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have hz : ⟪F.N 2, x 0 - x 5⟫ = 0 := by
    have h1 := F.inner_sub 2 0 5
    have z0 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
    have z5 : F.f 2 (x 5) = 0 := F.zero 2 5 (by decide)
    linarith
  have hc : ⟪F.N 2, x 6 - x 4⟫ ≤ 0 := by
    by_contra hn
    push_neg at hn
    nlinarith [mul_pos a5 hn, mul_nonneg (neg_nonneg.2 hDK) (neg_pos.2 f6).le]
  have e46 : x 4 - x 6 = -(x 6 - x 4) := (neg_sub _ _).symm
  have hb : 0 ≤ ⟪F.N 2, x 4 - x 6⟫ := by
    rw [e46, inner_neg_right]; linarith
  have hc3 : ⟪F.N 2, x 0 - x 4⟫ = - F.f 2 (x 4) := by
    have h1 := F.inner_sub 2 0 4
    have z0 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
    linarith
  unfold LexPos3
  rw [hz]
  by_cases hb0 : ⟪F.N 2, x 4 - x 6⟫ = 0
  · exact Or.inr ⟨rfl, Or.inr ⟨hb0, by rw [hc3]; linarith⟩⟩
  · exact Or.inr ⟨rfl, Or.inl (lt_of_le_of_ne hb (Ne.symm hb0))⟩

/-- Rim atom `z6 < z4` of the K2-A view (lex). -/
theorem a133_V05m_lex64 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    LexLt3 (lexZ F a133L (fun _ => 0) 6) (lexZ F a133L (fun _ => 0) 4) := by
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hC := (vm_ABC_pos F).2.2
  have h0 : ⟪x 6 - x 4, x 0 - x 5⟫ = 0 := by
    have e : t * ⟪x 6 - x 4, x 0 - x 5⟫ = 0 := by
      rw [← real_inner_smul_right, a133_V05m_ident hdec, inner_sub_right, real_inner_smul_right, hCA, hCB]
      ring
    rcases mul_eq_zero.1 e with h | h
    · linarith
    · exact h
  show LexPos3 (⟪x 4, x 0 - x 5⟫ - ⟪x 6, x 0 - x 5⟫) (⟪x 4, x 4 - x 6⟫ - ⟪x 6, x 4 - x 6⟫)
    (⟪x 4, x 0 - x 4⟫ - ⟪x 6, x 0 - x 4⟫)
  unfold LexPos3
  refine Or.inr ⟨?_, Or.inl ?_⟩
  · rw [← inner_sub_left, show x 4 - x 6 = -(x 6 - x 4) by abel, inner_neg_left, h0, neg_zero]
  · rw [← inner_sub_left, show x 4 - x 6 = -(x 6 - x 4) by abel, inner_neg_left, inner_neg_right, neg_neg]
    exact hC

/-- Rim atom `z3 < z6` of the K2-A view (lex). -/
theorem a133_V05m_lex36 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    LexLt3 (lexZ F a133L (fun _ => 0) 3) (lexZ F a133L (fun _ => 0) 6) := by
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hB := (vm_ABC_pos F).2.1
  have hRA' : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hRA
  have hBB : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have h0 : ⟪x 6 - x 4, x 0 - x 5⟫ = 0 := by
    have e : t * ⟪x 6 - x 4, x 0 - x 5⟫ = 0 := by
      rw [← real_inner_smul_right, a133_V05m_ident hdec, inner_sub_right, real_inner_smul_right, hCA, hCB]
      ring
    rcases mul_eq_zero.1 e with h | h
    · linarith
    · exact h
  have e3 : t * ⟪x 3 - x 4, x 0 - x 5⟫ = - vmB x := by
    rw [← real_inner_smul_right, a133_V05m_ident hdec, inner_sub_right, real_inner_smul_right, hRA', hBB]
    ring
  have hX : ⟪x 3 - x 4, x 0 - x 5⟫ < 0 := by
    by_contra hn
    push_neg at hn
    nlinarith [mul_nonneg ht0.le hn]
  have a3 : ⟪x 6, x 0 - x 5⟫ - ⟪x 3, x 0 - x 5⟫ = ⟪x 6 - x 4, x 0 - x 5⟫ - ⟪x 3 - x 4, x 0 - x 5⟫ := by
    rw [← inner_sub_left, ← inner_sub_left]
    congr 1
    abel
  show LexPos3 (⟪x 6, x 0 - x 5⟫ - ⟪x 3, x 0 - x 5⟫) (⟪x 6, x 4 - x 6⟫ - ⟪x 3, x 4 - x 6⟫)
    (⟪x 6, x 0 - x 4⟫ - ⟪x 3, x 0 - x 4⟫)
  unfold LexPos3
  left
  linarith

/-! ### Helpers for the two open rim atoms (K2-A) -/

/-- `det3 (x5-x6) (x2-x6) (x4-x6) = - det3 (x5-x4) (x2-x4) (x6-x4)`. -/
theorem a133_V05m_det_neg (x : Fin 7 → ℝ³) :
    det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = -det3 (x 5 - x 4) (x 2 - x 4) (x 6 - x 4) := by
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp
  ring

/-- Gram identity of the coordinate triple product. -/
theorem a133_V05m_gram (u v w : ℝ³) :
    det3 u v w ^ 2 = ⟪u, u⟫ * ⟪v, v⟫ * ⟪w, w⟫ + 2 * ⟪u, v⟫ * ⟪v, w⟫ * ⟪w, u⟫
      - ⟪u, u⟫ * ⟪v, w⟫ ^ 2 - ⟪v, v⟫ * ⟪w, u⟫ ^ 2 - ⟪w, w⟫ * ⟪u, v⟫ ^ 2 := by
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp
  ring

/-- The plane condition in the frame: `det3 (x5-x4) (x2-x4) (x6-x4) = 0`. -/
theorem a133_V05m_aff {x : Fin 7 → ℝ³} (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    det3 (x 5 - x 4) (x 2 - x 4) (x 6 - x 4) = 0 := by
  rw [a133_V05m_det_neg x] at hkJ
  linarith

/-- `t (x5 - x4) = (x3 - x4) + (s + t - 1) (x0 - x4)`. -/
theorem a133_V05m_dvec {x : Fin 7 → ℝ³} {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    t • (x 5 - x 4) = (x 3 - x 4) + (s + t - 1) • (x 0 - x 4) := by
  rw [show x 3 - x 4 = (x 3 - x 0) + (x 0 - x 4) by abel, hdec]
  module

theorem a133_V05m_tA (a eA eB : ℝ³) (t m : ℝ) (hB : t • a = eB + m • eA)
    (h : ⟪eB, eA⟫ = 0) : t * ⟪a, eA⟫ = m * ⟪eA, eA⟫ := by
  have e := congrArg (fun w => ⟪w, eA⟫) hB
  simp only [real_inner_smul_left, inner_add_left, h, zero_add] at e
  exact e

theorem a133_V05m_tB (a eA eB : ℝ³) (t m : ℝ) (hB : t • a = eB + m • eA)
    (h : ⟪eA, eB⟫ = 0) : t * ⟪a, eB⟫ = ⟪eB, eB⟫ := by
  have e := congrArg (fun w => ⟪w, eB⟫) hB
  simp only [real_inner_smul_left, inner_add_left, h, mul_zero, add_zero] at e
  exact e

/-- Nondegeneracy: `det3 a eA c ≠ 0` for an orthogonal frame with `t a = eB + m eA`. -/
theorem a133_V05m_knz (a eA eB c : ℝ³) (t m : ℝ) (hB : t • a = eB + m • eA)
    (h1 : ⟪eB, eA⟫ = 0) (h2 : ⟪eA, c⟫ = 0) (h3 : ⟪c, eB⟫ = 0)
    (hA : 0 < ⟪eA, eA⟫) (hBB : 0 < ⟪eB, eB⟫) (hC : 0 < ⟪c, c⟫) : det3 a eA c ≠ 0 := by
  intro h0
  have hsub : eB = t • a - m • eA := eq_sub_of_add_eq hB.symm
  have hd : det3 eB eA c = t * det3 a eA c := by
    rw [hsub]
    simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    simp
    ring
  have hg := a133_V05m_gram eB eA c
  rw [h1, h2, h3, hd, h0, mul_zero] at hg
  nlinarith [mul_pos (mul_pos hBB hA) hC]

/-- Coefficient identity: if `p = α eA + β eB + γ c` and `det3 a p c = 0`, then `α = m β`. -/
theorem a133_V05m_alg (a eA eB c p : ℝ³) (α β γ t m : ℝ) (hB : t • a = eB + m • eA)
    (hp : p = α • eA + β • eB + γ • c) (hdet : det3 a p c = 0) (hK : det3 a eA c ≠ 0) :
    α = m * β := by
  have hsub : eB = t • a - m • eA := eq_sub_of_add_eq hB.symm
  have key : det3 a (α • eA + β • (t • a - m • eA) + γ • c) c = (α - m * β) * det3 a eA c := by
    simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    simp
    ring
  have h2 : (α - m * β) * det3 a eA c = 0 := by
    rw [← key]
    rw [hp, hsub] at hdet
    exact hdet
  have h3 := (mul_eq_zero.1 h2).resolve_right hK
  linarith

/-- K_aff: `vmAl = (s + t - 1) * vmBe` on the plane `kJ = 0`. -/
theorem a133_V05m_kaff (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht : t ≠ 0) : vmAl x = (s + t - 1) * vmBe x := by
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hp := vm_span F hc hRA hdec (x 2 - x 4)
  have hK := a133_V05m_knz (x 5 - x 4) (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) t (s + t - 1)
    (a133_V05m_dvec hdec) ((real_inner_comm _ _).trans hRA) ((real_inner_comm _ _).trans hCA) hCB
    hA hB hC
  unfold vmAl vmBe
  exact a133_V05m_alg (x 5 - x 4) (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) (x 2 - x 4) _ _ _ t (s + t - 1)
    (a133_V05m_dvec hdec) hp (a133_V05m_aff hkJ) hK

/-- `t^2 * ⟪x5 - x2, x0 - x5⟫ = (1 - t vmBe) * N` with `N = (1-s) m A - B`. -/
theorem a133_V05m_D1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht : t ≠ 0) :
    t ^ 2 * ⟪x 5 - x 2, x 0 - x 5⟫ = (1 - t * vmBe x) * ((1 - s) * ((s + t - 1) * vmA x) - vmB x) := by
  have hA := (vm_ABC_pos F).1
  have hB := (vm_ABC_pos F).2.1
  have kaff := a133_V05m_kaff F hkJ hc hRA hdec ht
  have hB' := a133_V05m_dvec hdec
  have eX : t * ⟪x 5 - x 4, x 0 - x 4⟫ = (s + t - 1) * vmA x :=
    a133_V05m_tA _ _ _ t (s + t - 1) hB' ((real_inner_comm _ _).trans hRA)
  have eY : t * ⟪x 5 - x 4, x 3 - x 4⟫ = vmB x :=
    a133_V05m_tB _ _ _ t (s + t - 1) hB' hRA
  have eP : ⟪x 2 - x 4, x 0 - x 4⟫ = (s + t - 1) * vmBe x * vmA x := by
    rw [← kaff]; unfold vmAl; rw [div_mul_cancel₀ _ hA.ne']
  have eQ : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by
    unfold vmBe; rw [div_mul_cancel₀ _ hB.ne']
  have hI : t * ⟪x 5 - x 2, x 0 - x 5⟫ = (1 - s) * ⟪x 5 - x 2, x 0 - x 4⟫ - ⟪x 5 - x 2, x 3 - x 4⟫ := by
    rw [← real_inner_smul_right, a133_V05m_ident hdec, inner_sub_right, real_inner_smul_right]
  have s1 : ⟪x 5 - x 2, x 0 - x 4⟫ = ⟪x 5 - x 4, x 0 - x 4⟫ - ⟪x 2 - x 4, x 0 - x 4⟫ := by
    rw [show x 5 - x 2 = (x 5 - x 4) - (x 2 - x 4) by abel, inner_sub_left]
  have s2 : ⟪x 5 - x 2, x 3 - x 4⟫ = ⟪x 5 - x 4, x 3 - x 4⟫ - ⟪x 2 - x 4, x 3 - x 4⟫ := by
    rw [show x 5 - x 2 = (x 5 - x 4) - (x 2 - x 4) by abel, inner_sub_left]
  linear_combination t * hI + t * (1 - s) * s1 - t * s2 + (1 - s) * eX - (1 - s) * t * eP - eY
    + t * eQ

/-- `⟪x5 - x2, x4 - x6⟫ = vmGa * vmC`. -/
theorem a133_V05m_D2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 5 - x 2, x 4 - x 6⟫ = vmGa x * vmC x := by
  obtain ⟨hCA, -⟩ := vm_orth hc hdec
  have hac : ⟪x 6 - x 4, x 5 - x 4⟫ = 0 := by
    rw [show x 5 - x 4 = (x 5 - x 0) + (x 0 - x 4) by abel, inner_add_right, hc.2, hCA, add_zero]
  have hac' : ⟪x 5 - x 4, x 6 - x 4⟫ = 0 := (real_inner_comm _ _).trans hac
  have hp : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by
    unfold vmGa; rw [div_mul_cancel₀ _ (vm_ABC_pos F).2.2.ne']
  rw [show x 5 - x 2 = (x 5 - x 4) - (x 2 - x 4) by abel, show x 4 - x 6 = -(x 6 - x 4) by abel,
    inner_sub_left, inner_neg_right, inner_neg_right, hac', hp]
  ring

theorem a133_V05m_qb (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t)
    (hDK : k0DK x ≤ 0) : 1 ≤ t * vmBe x := by
  have ha4 := vm_a4_pos F
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have e4 := vm_expand F hc hRA hdec 4 2
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
  have f4x3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  have f4x2 : F.f 4 (x 2) < 0 := F.neg 4 2 (by decide)
  have f4x5 : F.f 4 (x 5) < 0 := F.neg 4 5 (by decide)
  have hrel : F.f 4 (x 3) = t * F.f 4 (x 5) := by
    have h := congrArg (fun w => ⟪F.N 4, w⟫) (v4063_vec1 (x := x) hdec)
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide)] at h
    simp only [sub_zero] at h
    linarith
  set be := ⟪x 2 - x 4, x 3 - x 4⟫ / vmB x with hbe
  have e4' : F.f 4 (x 2) = be * F.f 4 (x 3) := by
    simp only [sub_zero, mul_zero, add_zero] at e4; linarith
  have S := k0_S48_4 F hkJ
  rw [F.inner_sub] at S
  have hS : F.f 4 (x 2) - F.f 4 (x 5) ≤ 0 := by
    have : oblX0 x 4 * (F.f 4 (x 2) - F.f 4 (x 5)) ≤ 0 := by
      rw [S]; nlinarith [mul_nonneg (neg_nonneg.2 hDK) (neg_nonneg.2 f4x2.le)]
    by_contra hn
    nlinarith [mul_pos ha4 (not_le.1 hn)]
  have hb1 : 1 ≤ t * be := by
    by_contra hn
    have := not_le.1 hn
    nlinarith [mul_pos ht (neg_pos.2 f4x3)]
  exact hb1


/-- Rim atom `z2 < z5` of the K2-A view (lex). -/
theorem a133_V05m_z25 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) (hDK : k0DK x ≤ 0)
    (hreg : (s + t - 1) * (1 - s) * vmA x < (1 - t) * vmB x) :
    LexLt3 (lexZ F a133L (fun _ => 0) 2) (lexZ F a133L (fun _ => 0) 5) := by
  have ht : t ≠ 0 := ht0.ne'
  have hq := a133_V05m_qb F hkJ hc hRA hdec ht0 hDK
  have hD := a133_V05m_D1 F hkJ hc hRA hdec ht
  have hD2 := a133_V05m_D2 F hc hRA hdec
  have hgam := vm_gamma_pos F hc hRA hdec
  have hC := (vm_ABC_pos F).2.2
  have hBp := (vm_ABC_pos F).2.1
  have hN : (1 - s) * ((s + t - 1) * vmA x) - vmB x < 0 := by
    nlinarith [hreg, mul_pos ht0 hBp]
  show LexPos3 (⟪x 5, x 0 - x 5⟫ - ⟪x 2, x 0 - x 5⟫) (⟪x 5, x 4 - x 6⟫ - ⟪x 2, x 4 - x 6⟫)
    (⟪x 5, x 0 - x 4⟫ - ⟪x 2, x 0 - x 4⟫)
  have e1 : ⟪x 5, x 0 - x 5⟫ - ⟪x 2, x 0 - x 5⟫ = ⟪x 5 - x 2, x 0 - x 5⟫ := by
    rw [inner_sub_left]
  have e2 : ⟪x 5, x 4 - x 6⟫ - ⟪x 2, x 4 - x 6⟫ = vmGa x * vmC x := by
    rw [← inner_sub_left]; exact hD2
  rw [e1, e2]
  unfold LexPos3
  rcases eq_or_lt_of_le hq with h | h
  · refine Or.inr ⟨?_, Or.inl (mul_pos hgam hC)⟩
    have h0 : t ^ 2 * ⟪x 5 - x 2, x 0 - x 5⟫ = 0 := by
      rw [hD, ← h]; ring
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero 2 ht)
  · refine Or.inl ?_
    have hpos : 0 < t ^ 2 * ⟪x 5 - x 2, x 0 - x 5⟫ := by
      rw [hD]; exact mul_pos_of_neg_of_neg (by linarith) hN
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_nonneg (sq_nonneg t) (neg_nonneg.2 hneg)]

/-- Rim atom `z5 < z3` of the K2-A view (lex). -/
theorem a133_V05m_z53 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hreg : (s + t - 1) * (1 - s) * vmA x < (1 - t) * vmB x) :
    LexLt3 (lexZ F a133L (fun _ => 0) 5) (lexZ F a133L (fun _ => 0) 3) := by
  have hB' := a133_V05m_dvec hdec
  have eX : t * ⟪x 5 - x 4, x 0 - x 4⟫ = (s + t - 1) * vmA x :=
    a133_V05m_tA _ _ _ t (s + t - 1) hB' ((real_inner_comm _ _).trans hRA)
  have eY : t * ⟪x 5 - x 4, x 3 - x 4⟫ = vmB x :=
    a133_V05m_tB _ _ _ t (s + t - 1) hB' hRA
  have hI : t * ⟪x 3 - x 5, x 0 - x 5⟫ = (1 - s) * ⟪x 3 - x 5, x 0 - x 4⟫ - ⟪x 3 - x 5, x 3 - x 4⟫ := by
    rw [← real_inner_smul_right, a133_V05m_ident hdec, inner_sub_right, real_inner_smul_right]
  have s1 : ⟪x 3 - x 5, x 0 - x 4⟫ = - ⟪x 5 - x 4, x 0 - x 4⟫ := by
    have hRA' : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := (real_inner_comm _ _).trans hRA
    rw [show x 3 - x 5 = (x 3 - x 4) - (x 5 - x 4) by abel, inner_sub_left, hRA']
    ring
  have s2 : ⟪x 3 - x 5, x 3 - x 4⟫ = vmB x - ⟪x 5 - x 4, x 3 - x 4⟫ := by
    rw [show x 3 - x 5 = (x 3 - x 4) - (x 5 - x 4) by abel, inner_sub_left]
    rfl
  have hD3 : t ^ 2 * ⟪x 3 - x 5, x 0 - x 5⟫
      = (1 - t) * vmB x - (1 - s) * ((s + t - 1) * vmA x) := by
    linear_combination t * hI - (1 - s) * eX + eY + t * (1 - s) * s1 - t * s2
  have hpos : 0 < t ^ 2 * ⟪x 3 - x 5, x 0 - x 5⟫ := by
    rw [hD3]; linarith
  have hD' : 0 < ⟪x 3 - x 5, x 0 - x 5⟫ := by
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_nonneg (sq_nonneg t) (neg_nonneg.2 hneg)]
  show LexPos3 (⟪x 3, x 0 - x 5⟫ - ⟪x 5, x 0 - x 5⟫) (⟪x 3, x 4 - x 6⟫ - ⟪x 5, x 4 - x 6⟫)
    (⟪x 3, x 0 - x 4⟫ - ⟪x 5, x 0 - x 4⟫)
  have e1 : ⟪x 3, x 0 - x 5⟫ - ⟪x 5, x 0 - x 5⟫ = ⟪x 3 - x 5, x 0 - x 5⟫ := by
    rw [inner_sub_left]
  rw [e1]
  unfold LexPos3
  left
  exact hD'

/-- Assembly: the K2-A view. -/
theorem a133_V05m (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hs1 : s < 1) (ht1 : t < 1) (h5 : 1 < oblX0 x 5)
    (hreg : (s + t - 1) * (1 - s) * vmA x < (1 - t) * vmB x) : Gen.LexAny F :=
  lexAny_of_view F a133L (fun _ => 0) a133c a133U a133Dn a133ff
    ⟨a133_V05m_f5 F h5, a133_V05m_f7 F hs hs1 ht0 hdec, a133_V05m_f8 F hs1 ht0 hdec⟩ []
    trivial a133lf (a133_V05m_f2 F hkJ hDK) a133lr
    ⟨a133_V05m_z25 F hkJ hc hRA hdec ht0 hDK hreg, a133_V05m_z53 F hRA hdec hreg,
      a133_V05m_lex36 F hc hRA ht0 hdec, a133_V05m_lex64 F hc ht0 hdec⟩
    (by decide)

example : cellOK a133L a133c a133U a133Dn a133ff a133lf = true := by decide
example : rimOK a133L a133c [] a133lr = true := by decide


theorem a133_V25346_inner (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (ρ τ : ℝ) :
    ⟪F.N t, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ =
      ρ * (F.f t (x 0) - F.f t (x 4)) - (F.f t (x 3) - F.f t (x 4)) - τ * (F.f t (x 6) - F.f t (x 4)) := by
  rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    ← F.hN t (x 0) (x 4), ← F.hN t (x 3) (x 4), ← F.hN t (x 6) (x 4)]

/-- Facet 0 of the view `lex(w, x4 - x6, x0 - x4)`, from the window bound `hf0`. -/
theorem a133_V25346_s0 (F : S0xFac 9 s0x_S24 x) {ρ τ : ℝ}
    (hf0 : 0 < oblX6 x 3 - oblX6 x 4 + ρ * oblX6 x 4 - τ * (oblX6 x 4 - 1)) :
    0 < ⟪F.N 0, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ := by
  have f6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have e3 : F.f 0 (x 3) = oblX6 x 3 * F.f 0 (x 6) := by
    rw [fac_eval F 0 3, F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)]; ring
  have e4 : F.f 0 (x 4) = oblX6 x 4 * F.f 0 (x 6) := by
    rw [fac_eval F 0 4, F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)]; ring
  rw [a133_V25346_inner, F.zero 0 0 (by decide), e3, e4]
  nlinarith [mul_pos (neg_pos.2 f6) hf0]

/-- Facet 1 of the view, from the window bound `hf1`. -/
theorem a133_V25346_s1 (F : S0xFac 9 s0x_S24 x) {ρ τ : ℝ}
    (hf1 : (1 + τ - ρ) * oblX2 x 4 < oblX2 x 3) :
    0 < ⟪F.N 1, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ := by
  have f2 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  have e3 : F.f 1 (x 3) = oblX2 x 3 * F.f 1 (x 2) := by
    rw [fac_eval F 1 3, F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)]; ring
  have e4 : F.f 1 (x 4) = oblX2 x 4 * F.f 1 (x 2) := by
    rw [fac_eval F 1 4, F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)]; ring
  rw [a133_V25346_inner, F.zero 1 0 (by decide), F.zero 1 6 (by decide), e3, e4]
  nlinarith [mul_pos_of_neg_of_neg f2 (sub_neg.2 hf1)]

/-- Facet 3 of the view: the value is `-tau * f3(x6)`. -/
theorem a133_V25346_s3 (F : S0xFac 9 s0x_S24 x) {ρ τ : ℝ} (hτ0 : 0 < τ) :
    0 < ⟪F.N 3, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ := by
  have f6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  rw [a133_V25346_inner, F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
  nlinarith [mul_pos hτ0 (neg_pos.2 f6)]

/-- Facet 4 of the view: the value is `-f4(x3) > 0`. -/
theorem a133_V25346_s4 (F : S0xFac 9 s0x_S24 x) {ρ τ : ℝ} :
    0 < ⟪F.N 4, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ := by
  have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  rw [a133_V25346_inner, F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)]
  nlinarith [f3]

/-- Facet 5 of the view, from `oblX0 x 3 = oblX0 x 4` and the strict bound on `tau`. -/
theorem a133_V25346_s5 (F : S0xFac 9 s0x_S24 x) {ρ τ : ℝ} (h34 : oblX0 x 3 = oblX0 x 4)
    (hτ : τ * oblX0 x 4 < (oblX0 x 4 - 1) * ρ) :
    0 < ⟪F.N 5, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ := by
  have hg : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have e3 : F.f 5 (x 3) = oblX0 x 3 * F.f 5 (x 0) := by
    rw [fac_eval F 5 3, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]; ring
  have e4 : F.f 5 (x 4) = oblX0 x 4 * F.f 5 (x 0) := by
    rw [fac_eval F 5 4, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]; ring
  have hbr : ρ * (1 - oblX0 x 4) + τ * oblX0 x 4 < 0 := by nlinarith [hτ]
  rw [a133_V25346_inner, F.zero 5 6 (by decide), e3, e4, h34]
  nlinarith [mul_pos_of_neg_of_neg hg hbr]

/-- Facet 8 of the view: the value is `rho * f8(x0) < 0`. -/
theorem a133_V25346_s8 (F : S0xFac 9 s0x_S24 x) {ρ τ : ℝ} (hρ0 : 0 < ρ) :
    ⟪F.N 8, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ < 0 := by
  have f0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  rw [a133_V25346_inner, F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)]
  nlinarith [mul_neg_of_pos_of_neg hρ0 f0]

/-- The bound `tau < ((a4 - 1)/a4) rho` from `tlo < thi` and `thi <= ((a4-1)/a4) rho`. -/
theorem a133_V25346_tau_lt {ρ τ tlo thi a4 k6 : ℝ} (h4 : 1 < a4) (hτ : τ = (tlo + thi) / 2)
    (hw3 : tlo < thi) (hthi : thi = min (((a4 - 1) / a4) * ρ) (1 / k6)) :
    τ * a4 < (a4 - 1) * ρ := by
  have ha0 : 0 < a4 := by linarith
  have hne : a4 ≠ 0 := ha0.ne'
  have hle : thi ≤ ((a4 - 1) / a4) * ρ := by rw [hthi]; exact min_le_left _ _
  have hlt : τ < ((a4 - 1) / a4) * ρ := by rw [hτ]; linarith
  have key : τ * a4 < (((a4 - 1) / a4) * ρ) * a4 := mul_lt_mul_of_pos_right hlt ha0
  have e : ((a4 - 1) / a4) * ρ * a4 = (a4 - 1) * ρ := by field_simp
  rw [e] at key
  exact key


/-! ### K2-B window, facets 2, 6, 7, rim -/

theorem a133_V25346_win {s t a4 k A B ρ τ rmin rmax tlo thi : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (ht1 : t < 1) (hst : 1 < s + t) (h4 : 1 < a4) (hk : 0 < k)
    (hA : 0 < A) (hB : 0 < B)
    (hrmin : rmin = (1 - s) / (1 + ((a4 - 1) / a4) * k)) (hrmax : rmax = (1 - t) * B / ((s + t - 1) * A))
    (hρ : ρ = (rmin + rmax) / 2) (htlo : tlo = (1 - s - ρ) / k)
    (hthi : thi = min (((a4 - 1) / a4) * ρ) (1 / k)) (hτ : τ = (tlo + thi) / 2)
    (hw1 : rmin < rmax) (hw2 : rmax ≤ 1 - s) (hw3 : tlo < thi) :
    0 < ρ ∧ ρ < 1 ∧ ρ * ((s + t - 1) * A) < (1 - t) * B ∧ 0 < τ ∧ τ * k < 1 ∧ 1 - s - ρ < τ * k := by
  have hq : 0 < (a4 - 1) / a4 := div_pos (by linarith) (by linarith)
  have hqk := mul_pos hq hk
  have hmin : 0 < rmin := by rw [hrmin]; exact div_pos (by linarith) (by linarith)
  have hm : 0 < s + t - 1 := by linarith
  have hmax : 0 < rmax := by rw [hrmax]; exact div_pos (mul_pos (by linarith) hB) (mul_pos hm hA)
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hρr : ρ < rmax := by rw [hρ]; linarith
  have hρ1 : ρ < 1 := by linarith
  have e : rmax * ((s + t - 1) * A) = (1 - t) * B := by
    rw [hrmax]; field_simp
  have hrm : ρ * ((s + t - 1) * A) < (1 - t) * B := by
    rw [← e]; exact mul_lt_mul_of_pos_right hρr (mul_pos hm hA)
  have htlo0 : 0 < tlo := by rw [htlo]; exact div_pos (by linarith) hk
  have hthi0 : 0 < thi := by rw [hthi]; exact lt_min (mul_pos hq hρ0) (one_div_pos.2 hk)
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  have hthi1 : thi ≤ 1 / k := by rw [hthi]; exact min_le_right _ _
  have hτk : τ * k < 1 := by
    have : τ < 1 / k := by rw [hτ]; linarith
    have := (lt_div_iff₀ hk).1 this
    linarith
  have hτl : tlo < τ := by rw [hτ]; linarith
  have h5 : 1 - s - ρ < τ * k := by
    have := (div_lt_iff₀ hk).1 (htlo ▸ hτl)
    linarith
  exact ⟨hρ0, hρ1, hrm, hτ0, hτk, h5⟩

theorem a133_V25346_hal (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hDK : k0DK x < 0) :
    vmAl x = (s + t - 1) * vmBe x ∧ 1 < t * vmBe x := by
  have hc2 : 0 < k0c2 x := hB3
  obtain ⟨r1, r2, -⟩ := w_rel F hkJ hc hRA hdec ht0
  have hc2d : k0c2 x = oblX0 x 4 + k0DK x := by unfold k0c2 k0DK; ring
  refine ⟨?_, ?_⟩
  · apply mul_left_cancel₀ (mul_pos hc2 ht0).ne'
    linear_combination r1 - (s + t - 1) * r2
  · have e1 : k0c2 x * (t * vmBe x - 1) = -k0DK x := by linear_combination r2 - hc2d
    by_contra hn
    nlinarith [mul_nonneg hc2.le (sub_nonneg.2 (not_lt.1 hn))]

theorem a133_V25346_kC (F : S0xFac 9 s0x_S24 x) (k : Fin 9) {t m k6 : ℝ} {α β γ f0 f3 f4 f6 nA : ℝ}
    (hga : 0 < γ) (hal : α = m * β) (hk : k6 * γ = t * β - 1) (e2 : -f4 = α * nA + β * (f3 - f4) + γ * (f6 - f4))
    (h3 : m * nA = (1 - t) * f4 ∧ f3 = 0) : f6 - f4 = f4 * k6 := by
  obtain ⟨hnA, hf3⟩ := h3
  subst hf3
  apply mul_left_cancel₀ hga.ne'
  linear_combination (-1) * e2 - β * hnA - nA * hal - f4 * hk

/-- Facet 2 of the view. -/
theorem a133_V25346_s2 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t ρ τ : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hga : 0 < vmGa x)
    (hal : vmAl x = (s + t - 1) * vmBe x)
    (hwin : 1 - s - ρ < τ * wKap6 x t) :
    0 < ⟪F.N 2, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ := by
  have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have e5 := w_e5 F hdec 2
  have e2 := w_e2 F hc hRA hdec 2
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide)] at e5
  rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at e2
  have hk : wKap6 x t * vmGa x = t * vmBe x - 1 := by unfold wKap6; field_simp
  have h3 : F.f 2 (x 3) - F.f 2 (x 4) = (s - 1) * F.f 2 (x 4) := by linear_combination (-1) * e5
  have hC : F.f 2 (x 6) - F.f 2 (x 4) = F.f 2 (x 4) * wKap6 x t := by
    apply mul_left_cancel₀ hga.ne'
    linear_combination (-1) * e2 - vmBe x * h3 + F.f 2 (x 4) * hal - F.f 2 (x 4) * hk
  rw [a133_V25346_inner, F.zero 2 0 (by decide), h3, hC]
  nlinarith [mul_pos (neg_pos.2 f4) (show 0 < ρ + (s - 1) + τ * wKap6 x t by linarith)]

/-- Facet 6 of the view. -/
theorem a133_V25346_s6 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t ρ τ : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hga : 0 < vmGa x)
    (hal : vmAl x = (s + t - 1) * vmBe x) (hm : 0 < s + t - 1) (ht1 : t < 1) (hρ0 : 0 < ρ)
    (hτk : τ * wKap6 x t < 1) :
    ⟪F.N 6, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ < 0 := by
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have e5 := w_e5 F hdec 6
  have e2 := w_e2 F hc hRA hdec 6
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
  have hk : wKap6 x t * vmGa x = t * vmBe x - 1 := by unfold wKap6; field_simp
  have hnA : (s + t - 1) * (F.f 6 (x 0) - F.f 6 (x 4)) = (1 - t) * F.f 6 (x 4) := by
    linear_combination (-1) * e5
  have hC : F.f 6 (x 6) - F.f 6 (x 4) = F.f 6 (x 4) * wKap6 x t := by
    apply mul_left_cancel₀ hga.ne'
    linear_combination (-1) * e2 - vmBe x * hnA - (F.f 6 (x 0) - F.f 6 (x 4)) * hal - F.f 6 (x 4) * hk
  have hneg : F.f 6 (x 0) - F.f 6 (x 4) < 0 := by
    by_contra hn
    nlinarith [mul_nonneg hm.le (not_lt.1 hn), mul_neg_of_pos_of_neg (sub_pos.2 ht1) f4]
  rw [a133_V25346_inner, F.zero 6 3 (by decide), hC]
  nlinarith [mul_neg_of_pos_of_neg hρ0 hneg, mul_neg_of_neg_of_pos f4 (sub_pos.2 hτk)]

/-- Facet 7 of the view. -/
theorem a133_V25346_s7 (F : S0xFac 9 s0x_S24 x) {ρ τ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτ0 : 0 < τ) :
    ⟪F.N 7, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ < 0 := by
  have f0 : F.f 7 (x 0) < 0 := F.neg 7 0 (by decide)
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  rw [a133_V25346_inner, F.zero 7 3 (by decide), F.zero 7 6 (by decide)]
  nlinarith [mul_neg_of_pos_of_neg hρ0 f0, mul_neg_of_pos_of_neg (show 0 < 1 + τ - ρ by linarith) f4]

/-! ### Rim -/

def a2L : Fin 3 → Lev := ![.free, .pair 4 6, .pair 0 4]
def a2U : Finset (Fin 9) := {0, 1, 2, 3, 4, 5}
def a2Dn : Finset (Fin 9) := {6, 7, 8}
def a2ff : List FacFact := [(0, 0, .pos), (1, 0, .pos), (2, 0, .pos), (3, 0, .pos), (4, 0, .pos), (5, 0, .pos),
  (6, 0, .neg), (7, 0, .neg), (8, 0, .neg)]
def a2lr : List (List (Fin 7 × Fin 7)) := [[(2, 5)], [(5, 3)], [(3, 4)], [(6, 4)]]

example : viewOK a2L a133c a2U a2Dn a2ff [] [] a2lr = true := by decide

theorem a133_V25346_lt (F : S0xFac 9 s0x_S24 x) (w : ℝ³) (u v : Fin 7)
    (h : ⟪x u - x 4, w⟫ < ⟪x v - x 4, w⟫) :
    LexLt3 (lexZ F a2L ![w, 0, 0] u) (lexZ F a2L ![w, 0, 0] v) := by
  show LexPos3 (⟪x v, w⟫ - ⟪x u, w⟫) (⟪x v, x 4 - x 6⟫ - ⟪x u, x 4 - x 6⟫)
    (⟪x v, x 0 - x 4⟫ - ⟪x u, x 0 - x 4⟫)
  unfold LexPos3
  left
  have e : ⟪x v, w⟫ - ⟪x u, w⟫ = ⟪x v - x 4, w⟫ - ⟪x u - x 4, w⟫ := by
    rw [inner_sub_left, inner_sub_left]; ring
  rw [e]; linarith

theorem a133_V25346_vals (F : S0xFac 9 s0x_S24 x) {s t ρ τ : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 3 - x 4, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ = -vmB x ∧
    ⟪x 6 - x 4, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ = -τ * vmC x ∧
    t * ⟪x 5 - x 4, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ = -vmB x + (s + t - 1) * (ρ * vmA x) ∧
    ⟪x 2 - x 4, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ =
      vmAl x * (ρ * vmA x) + vmBe x * (-vmB x) + vmGa x * (-τ * vmC x) := by
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBA : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hRA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have hA' : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have hB' : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have hC' : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x := rfl
  have vA : ⟪x 0 - x 4, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ = ρ * vmA x := by
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hRA, hAC, hA']; ring
  have vB : ⟪x 3 - x 4, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ = -vmB x := by
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hBA, hBC, hB']; ring
  have vC : ⟪x 6 - x 4, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ = -τ * vmC x := by
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hCA, hCB, hC']; ring
  refine ⟨vB, vC, ?_, ?_⟩
  · have e := congrArg (fun u => ⟪u, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫) (w_t5 hdec)
    simp only [inner_add_left, real_inner_smul_left] at e
    rw [vA, vB] at e; linarith
  · have e := congrArg (fun u => ⟪u, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫)
      (vm_span F hc hRA hdec (x 2 - x 4))
    simp only [inner_add_left, real_inner_smul_left] at e
    rw [vA, vB, vC] at e
    exact e

/-- The rim atoms (first coordinate) of the K2-B view. -/
theorem a133_V25346_rim (F : S0xFac 9 s0x_S24 x) {s t ρ τ : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) (hm : 0 < s + t - 1) (hga : 0 < vmGa x) (hal : vmAl x = (s + t - 1) * vmBe x)
    (hbe : 1 < t * vmBe x) (hτ0 : 0 < τ) (hrm : ρ * ((s + t - 1) * vmA x) < (1 - t) * vmB x) :
    LexLt3 (lexZ F a2L ![ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4), 0, 0] 2)
      (lexZ F a2L ![ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4), 0, 0] 5) ∧
    LexLt3 (lexZ F a2L ![ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4), 0, 0] 5)
      (lexZ F a2L ![ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4), 0, 0] 3) ∧
    LexLt3 (lexZ F a2L ![ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4), 0, 0] 3)
      (lexZ F a2L ![ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4), 0, 0] 4) ∧
    LexLt3 (lexZ F a2L ![ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4), 0, 0] 6)
      (lexZ F a2L ![ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4), 0, 0] 4) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨v3, v6, v5, v2⟩ := a133_V25346_vals F (ρ := ρ) (τ := τ) hc hRA hdec
  have z4 : ⟪x 4 - x 4, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ = 0 := by simp
  have d5 : t * ⟪x 5 - x 4, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ < -t * vmB x := by
    rw [v5]; nlinarith
  have d5n : ⟪x 5 - x 4, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ < -vmB x := by
    by_contra hn
    nlinarith [mul_nonneg ht0.le (sub_nonneg.2 (not_lt.1 hn))]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply a133_V25346_lt F
    rw [v2]
    have hQ : t * ⟪x 5 - x 4, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ < 0 := by nlinarith
    have key : t * (vmAl x * (ρ * vmA x) + vmBe x * (-vmB x) + vmGa x * (-τ * vmC x)) <
        t * ⟪x 5 - x 4, ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4)⟫ := by
      rw [hal]
      nlinarith [mul_pos (mul_pos ht0 hga) (mul_pos hτ0 hC), mul_pos (sub_pos.2 hbe) (neg_pos.2 hQ)]
    exact lt_of_mul_lt_mul_left key ht0.le
  · exact a133_V25346_lt F _ _ _ (by linarith)
  · exact a133_V25346_lt F _ _ _ (by rw [v3, z4]; linarith)
  · exact a133_V25346_lt F _ _ _ (by rw [v6, z4]; nlinarith [mul_pos hτ0 hC])

theorem a133_V25346 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hs1 : s < 1) (ht1 : t < 1) (h34 : oblX0 x 3 = oblX0 x 4) (h4 : 1 < oblX0 x 4)
    (rmin rmax ρ tlo thi τ : ℝ)
    (hrmin : rmin = (1 - s) / (1 + ((oblX0 x 4 - 1) / oblX0 x 4) * wKap6 x t))
    (hrmax : rmax = (1 - t) * vmB x / ((s + t - 1) * vmA x))
    (hρ : ρ = (rmin + rmax) / 2) (htlo : tlo = (1 - s - ρ) / wKap6 x t)
    (hthi : thi = min (((oblX0 x 4 - 1) / oblX0 x 4) * ρ) (1 / wKap6 x t)) (hτ : τ = (tlo + thi) / 2)
    (hw1 : rmin < rmax) (hw2 : rmax ≤ 1 - s) (hw3 : tlo < thi)
    (hf1 : (1 + τ - ρ) * oblX2 x 4 < oblX2 x 3)
    (hf0 : 0 < oblX6 x 3 - oblX6 x 4 + ρ * oblX6 x 4 - τ * (oblX6 x 4 - 1)) : Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hm : 0 < s + t - 1 := by linarith
  have hga := vm_gamma_pos F hc hRA hdec
  obtain ⟨hal, hbe⟩ := a133_V25346_hal F hkJ hc hRA hdec ht0 hB3 hDK
  have hk6 : 0 < wKap6 x t := div_pos (by linarith) hga
  obtain ⟨hρ0, hρ1, hrm, hτ0, hτk, hwin⟩ := a133_V25346_win hs hs1 ht1 hst h4 hk6 hA hB hrmin hrmax hρ htlo
    hthi hτ hw1 hw2 hw3
  have hta := a133_V25346_tau_lt h4 hτ hw3 hthi
  obtain ⟨l25, l53, l34, l64⟩ := a133_V25346_rim F hc hRA hdec ht0 hm hga hal hbe hτ0 hrm
  refine lexAny_of_view F a2L ![ρ • (x 0 - x 4) - (x 3 - x 4) - τ • (x 6 - x 4), 0, 0] a133c a2U a2Dn a2ff
    ⟨a133_V25346_s0 F hf0, a133_V25346_s1 F hf1, a133_V25346_s2 F hc hRA hdec hga hal hwin,
      a133_V25346_s3 F hτ0, a133_V25346_s4 F, a133_V25346_s5 F h34 hta,
      a133_V25346_s6 F hc hRA hdec hga hal hm ht1 hρ0 hτk, a133_V25346_s7 F hρ0 hρ1 hτ0,
      a133_V25346_s8 F hρ0⟩ [] trivial [] trivial a2lr ⟨l25, l53, l34, l64⟩ (by decide)

end Minimality.T24.OSpec
