module

public import Minimality.Type24OffOB1K0QDefs

/-!
# Type24OffOB1K0C34

The c3 = c4 = 1 corner of the right-angle chord-64 residue (nopert229 notes/RISK-OFFOB1-1201.md C34 CORNER: facets 0 and 8 parallel; the edge-(3,6) view lex(x6 - x3, x1 - x6, x4 - x6) closes iff z0 <lex z2, 0 exceptions on 62000 exact points): lexAny_of_c34_V1gt (C gamma_2 > B beta_2) and lexAny_of_c34_V1tie (tie, beta_1 + gamma_1 > 1). (workflow lean-batch: haiku PROVED in 44 turns; verified and landed by hand.)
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

/-- C34 view V1 = lex(x6-x3, x1-x6, x4-x6). -/
def c34L : Fin 3 → Lev := ![.pair 6 3, .pair 1 6, .pair 4 6]
def c34fr : Fin 3 → ℝ³ := fun _ => 0
def c34Rim : ZMod 4 → Fin 7 := ![0, 2, 6, 4]

theorem c34_key (a b : ℝ³) :
    ⟪a - b, (x 6 - x 4) - (x 3 - x 4)⟫ =
      ⟪a, x 6 - x 4⟫ - ⟪a, x 3 - x 4⟫ - (⟪b, x 6 - x 4⟫ - ⟪b, x 3 - x 4⟫) := by
  simp only [inner_sub_left, inner_sub_right]; ring

theorem c34_f0_3 (F : S0xFac 9 s0x_S24 x) (hc3 : oblX6 x 3 = 1) : F.f 0 (x 3) = F.f 0 (x 6) := by
  have e := fac_eval F 0 3
  rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e
  rw [e, hc3]; ring

theorem c34_lf0 (F : S0xFac 9 s0x_S24 x) (hc3 : oblX6 x 3 = 1) : FacLex F c34L c34fr 0 true := by
  show LexPos3 ⟪F.N 0, x 6 - x 3⟫ ⟪F.N 0, x 1 - x 6⟫ ⟪F.N 0, x 4 - x 6⟫
  have h1 : ⟪F.N 0, x 6 - x 3⟫ = 0 := by rw [F.inner_sub, c34_f0_3 F hc3, sub_self]
  have h2 : 0 < ⟪F.N 0, x 1 - x 6⟫ := by
    rw [F.inner_sub, F.zero 0 1 (by decide)]; linarith [F.neg 0 6 (by decide)]
  exact Or.inr ⟨h1, Or.inl h2⟩

theorem c34_lf7 (F : S0xFac 9 s0x_S24 x) : FacLex F c34L c34fr 7 false := by
  show LexPos3 (-⟪F.N 7, x 6 - x 3⟫) (-⟪F.N 7, x 1 - x 6⟫) (-⟪F.N 7, x 4 - x 6⟫)
  have h1 : -⟪F.N 7, x 6 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 6 (by decide), F.zero 7 3 (by decide), sub_self, neg_zero]
  have h2 : 0 < -⟪F.N 7, x 1 - x 6⟫ := by
    rw [F.inner_sub, F.zero 7 6 (by decide), sub_zero, neg_pos]; exact F.neg 7 1 (by decide)
  exact Or.inr ⟨h1, Or.inl h2⟩

theorem c34_lf8 (F : S0xFac 9 s0x_S24 x) : FacLex F c34L c34fr 8 false := by
  show LexPos3 (-⟪F.N 8, x 6 - x 3⟫) (-⟪F.N 8, x 1 - x 6⟫) (-⟪F.N 8, x 4 - x 6⟫)
  have h1 : -⟪F.N 8, x 6 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 6 (by decide), F.zero 8 3 (by decide), sub_self, neg_zero]
  have h2 : 0 < -⟪F.N 8, x 1 - x 6⟫ := by
    rw [F.inner_sub, F.zero 8 6 (by decide), sub_zero, neg_pos]; exact F.neg 8 1 (by decide)
  exact Or.inr ⟨h1, Or.inl h2⟩

theorem c34_f2 (F : S0xFac 9 s0x_S24 x) (hc3 : oblX6 x 3 = 1) : ⟪F.N 2, x 6 - x 3⟫ < 0 := by
  have a3 : 0 < oblX0 x 3 := (type24OfFac F).X0_pos (v := 3) (by decide)
  have e2 := fac_eval F 2 3
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), hc3] at e2
  have e7 := fac_eval F 7 3
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide), F.zero 7 3 (by decide), hc3] at e7
  have P2 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have Q7 : F.f 7 (x 0) < 0 := F.neg 7 0 (by decide)
  have P7 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have key : (oblX0 x 3 + oblX2 x 3) * F.f 7 (x 1) = oblX0 x 3 * F.f 7 (x 0) := by
    linear_combination e7
  have hA : 0 < oblX0 x 3 + oblX2 x 3 := by
    by_contra h
    have h := not_lt.1 h
    nlinarith [mul_nonneg (neg_nonneg.2 h) (neg_nonneg.2 P7.le), mul_neg_of_pos_of_neg a3 Q7]
  rw [F.inner_sub]
  nlinarith [mul_neg_of_pos_of_neg hA P2, e2]

theorem c34_zlt (F : S0xFac 9 s0x_S24 x) (a b : Fin 7) (h : 0 < ⟪x b - x a, x 6 - x 3⟫) :
    LexLt3 (lexZ F c34L c34fr a) (lexZ F c34L c34fr b) := by
  show LexLt3 (⟪x a, x 6 - x 3⟫, ⟪x a, x 1 - x 6⟫, ⟪x a, x 4 - x 6⟫)
    (⟪x b, x 6 - x 3⟫, ⟪x b, x 1 - x 6⟫, ⟪x b, x 4 - x 6⟫)
  unfold LexLt3 LexPos3
  dsimp only
  left
  rw [← inner_sub_left]; exact h

theorem c34_z02 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 2 - x 0, x 6 - x 3⟫ = vmGa x * vmC x - vmBe x * vmB x := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hg : vmGa x * vmC x = ⟪x 2 - x 4, x 6 - x 4⟫ := by unfold vmGa; field_simp
  have hb : vmBe x * vmB x = ⟪x 2 - x 4, x 3 - x 4⟫ := by unfold vmBe; field_simp
  have hCA' : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  rw [show x 2 - x 0 = (x 2 - x 4) - (x 0 - x 4) by abel,
    show x 6 - x 3 = (x 6 - x 4) - (x 3 - x 4) by abel, c34_key, hg, hb, hCA', hRA]
  ring

theorem c34_z06 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < ⟪x 6 - x 0, x 6 - x 3⟫ := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  rw [show x 6 - x 0 = (x 6 - x 4) - (x 0 - x 4) by abel,
    show x 6 - x 3 = (x 6 - x 4) - (x 3 - x 4) by abel, c34_key]
  have hCA' : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have e : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x := rfl
  rw [hCB, hCA', hRA, e]; linarith

theorem c34_z46 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < ⟪x 6 - x 4, x 6 - x 3⟫ := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  rw [show x 6 - x 3 = (x 6 - x 4) - (x 3 - x 4) by abel, inner_sub_right, hCB, sub_zero]
  exact hC

/-- General form of `lexAny_of_c34_V1gt`: drops the unused hypotheses `hkJ hs ht0 hst hDK hB3 hc4`. -/
theorem lexAny_of_c34_V1gt_g
    (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hc3 : oblX6 x 3 = 1)
    (hz : vmB x * vmBe x < vmC x * vmGa x)
    : Gen.LexAny F := by
  have h02 : 0 < ⟪x 2 - x 0, x 6 - x 3⟫ := by
    rw [c34_z02 F hc hRA hdec]; linarith
  refine lexAny_of_view F c34L c34fr c34Rim ({0, 1, 4, 5} : Finset (Fin 9))
    ({2, 3, 6, 7, 8} : Finset (Fin 9)) [(2, 0, .neg)] (c34_f2 F hc3) [] trivial
    [(0, true), (7, false), (8, false)] ⟨c34_lf0 F hc3, c34_lf7 F, c34_lf8 F⟩
    [[(0, 2)], [(0, 6)], [(4, 6)]]
    ⟨c34_zlt F 0 2 h02, c34_zlt F 0 6 (c34_z06 F hc hRA hdec), c34_zlt F 4 6 (c34_z46 F hc hdec)⟩
    (by decide)

theorem lexAny_of_c34_V1gt (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hc3 : oblX6 x 3 = 1) (hc4 : oblX6 x 4 = 1)
    (hz : vmB x * vmBe x < vmC x * vmGa x) : Gen.LexAny F :=
  lexAny_of_c34_V1gt_g F hc hRA hdec hc3 hz

theorem c34_f0_4 (F : S0xFac 9 s0x_S24 x) (hc4 : oblX6 x 4 = 1) : F.f 0 (x 4) = F.f 0 (x 6) := by
  have e := fac_eval F 0 4
  rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e
  rw [e, hc4]; ring

theorem c34_be_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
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

theorem c34_alpha2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hc3 : oblX6 x 3 = 1) (hc4 : oblX6 x 4 = 1) : ⟪x 2 - x 0, x 0 - x 4⟫ = 0 := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have e := vm_expand F hc hRA hdec 0 2
  have h3 : F.f 0 (x 3) - F.f 0 (x 4) = 0 := by rw [c34_f0_3 F hc3, c34_f0_4 F hc4, sub_self]
  have h6 : F.f 0 (x 6) - F.f 0 (x 4) = 0 := by rw [c34_f0_4 F hc4, sub_self]
  have hneg : F.f 0 (x 4) < 0 := by rw [c34_f0_4 F hc4]; exact F.neg 0 6 (by decide)
  rw [h3, h6, mul_zero, mul_zero, add_zero, add_zero, F.zero 0 2 (by decide),
    F.zero 0 0 (by decide)] at e
  have hm : (⟪x 2 - x 4, x 0 - x 4⟫ / vmA x - 1) * F.f 0 (x 4) = 0 := by linear_combination e
  have hq : ⟪x 2 - x 4, x 0 - x 4⟫ / vmA x = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (ne_of_lt hneg))
  have hq' : ⟪x 2 - x 4, x 0 - x 4⟫ = vmA x := (div_eq_one_iff_eq hA.ne').mp hq
  have hAA : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  rw [show x 2 - x 0 = (x 2 - x 4) - (x 0 - x 4) by abel, inner_sub_left, hq', hAA, sub_self]

theorem c34_span2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hα2 : ⟪x 2 - x 0, x 0 - x 4⟫ = 0) :
    ⟪x 2 - x 0, x 1 - x 6⟫ = (⟪x 1 - x 4, x 3 - x 4⟫ / vmB x) * (vmBe x * vmB x)
      + (⟪x 1 - x 4, x 6 - x 4⟫ / vmC x) * (vmGa x * vmC x) - vmGa x * vmC x := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hCA' : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hg : vmGa x * vmC x = ⟪x 2 - x 4, x 6 - x 4⟫ := by unfold vmGa; field_simp
  have hb : vmBe x * vmB x = ⟪x 2 - x 4, x 3 - x 4⟫ := by unfold vmBe; field_simp
  have hz3 : ⟪x 2 - x 0, x 3 - x 4⟫ = vmBe x * vmB x := by
    rw [show x 2 - x 0 = (x 2 - x 4) - (x 0 - x 4) by abel, inner_sub_left, hRA, hb]; ring
  have hz6 : ⟪x 2 - x 0, x 6 - x 4⟫ = vmGa x * vmC x := by
    rw [show x 2 - x 0 = (x 2 - x 4) - (x 0 - x 4) by abel, inner_sub_left, hCA', hg]; ring
  have hs := congrArg (fun w => ⟪x 2 - x 0, w⟫) (vm_span F hc hRA hdec (x 1 - x 4))
  simp only [inner_add_right, real_inner_smul_right] at hs
  rw [hz3, hz6, hα2] at hs
  rw [show x 1 - x 6 = (x 1 - x 4) - (x 6 - x 4) by abel, inner_sub_right, hs, hz6]
  ring

theorem c34_zlt2 (F : S0xFac 9 s0x_S24 x) (a b : Fin 7) (h1 : ⟪x b - x a, x 6 - x 3⟫ = 0)
    (h2 : 0 < ⟪x b - x a, x 1 - x 6⟫) :
    LexLt3 (lexZ F c34L c34fr a) (lexZ F c34L c34fr b) := by
  show LexLt3 (⟪x a, x 6 - x 3⟫, ⟪x a, x 1 - x 6⟫, ⟪x a, x 4 - x 6⟫)
    (⟪x b, x 6 - x 3⟫, ⟪x b, x 1 - x 6⟫, ⟪x b, x 4 - x 6⟫)
  unfold LexLt3 LexPos3
  dsimp only
  right
  refine ⟨?_, Or.inl ?_⟩
  · rw [← inner_sub_left]; exact h1
  · rw [← inner_sub_left]; exact h2

/-- General form of `lexAny_of_c34_V1tie`: drops the unused hypotheses `hkJ hs ht0 hst hDK hB3`. -/
theorem lexAny_of_c34_V1tie_g
    (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hc3 : oblX6 x 3 = 1)
    (hc4 : oblX6 x 4 = 1)
    (hz : vmC x * vmGa x = vmB x * vmBe x)
    (hbg : 1 < qBG x)
    : Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hK : 0 < vmBe x * vmB x := mul_pos (c34_be_pos F hc hRA hdec) hB
  have hgK : vmGa x * vmC x = vmBe x * vmB x := by
    linarith [hz, mul_comm (vmC x) (vmGa x), mul_comm (vmB x) (vmBe x)]
  have h02 : ⟪x 2 - x 0, x 6 - x 3⟫ = 0 := by rw [c34_z02 F hc hRA hdec]; linarith
  have hQ : 0 < ⟪x 2 - x 0, x 1 - x 6⟫ := by
    rw [c34_span2 F hc hRA hdec (c34_alpha2 F hc hRA hdec hc3 hc4), hgK]
    have hq : (1 : ℝ) < ⟪x 1 - x 4, x 3 - x 4⟫ / vmB x + ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x := hbg
    nlinarith [mul_pos hK (sub_pos.2 hq)]
  refine lexAny_of_view F c34L c34fr c34Rim ({0, 1, 4, 5} : Finset (Fin 9))
    ({2, 3, 6, 7, 8} : Finset (Fin 9)) [(2, 0, .neg)] (c34_f2 F hc3) [] trivial
    [(0, true), (7, false), (8, false)] ⟨c34_lf0 F hc3, c34_lf7 F, c34_lf8 F⟩
    [[(0, 2)], [(0, 6)], [(4, 6)]]
    ⟨c34_zlt2 F 0 2 h02 hQ, c34_zlt F 0 6 (c34_z06 F hc hRA hdec), c34_zlt F 4 6 (c34_z46 F hc hdec)⟩
    (by decide)

theorem lexAny_of_c34_V1tie (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hc3 : oblX6 x 3 = 1) (hc4 : oblX6 x 4 = 1)
    (hz : vmC x * vmGa x = vmB x * vmBe x) (hbg : 1 < qBG x) : Gen.LexAny F :=
  lexAny_of_c34_V1tie_g F hc hRA hdec hc3 hc4 hz hbg

end Minimality.T24.OSpec
