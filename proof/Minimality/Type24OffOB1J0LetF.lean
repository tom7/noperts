module

public import Minimality.Type24OffOB1J0AsmII

/-!
# Type24OffOB1J0LetF

J0 letters of Carbon A134 part 3 for the regime II residue J0AsmRestII (W^-, D23^- for beta_2 < 1 and for beta_2 > 1 / b3 < 1, V_BC^- off ok6, the widened D20) and their identities (x6 <= x7 iff beta_2 <= 1, x7 > x2, n_C6 < 0); EXACT per face on the residue (RISK-OFFOB1-1201 A134 PART 3 CHECK). (workflow lean-tiered: haiku 9/10; sonnet r1 PARTIAL -> 9/10; sonnet r2 PROVED -> 10/10; Haiku proved j0r2_x6x7, j0r2_x7x2, j0r2_x7gt2_le1, j0r2_W_empty_le1, j0r2_nC6neg, a134_Wm, a134_D23m_b, a134_VBCm_nok6, a134_D20w).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! A134 PART 3 CHECK (2026-12-02, scratch spec; nopert229/notes/RISK-OFFOB1-1201.md, last section).
Frame `J64RA64w`: e_A = x0 - x4, e_B = x3 - x4, e_C = x6 - x4 orthogonal; A, B, C = vmA, vmB, vmC; (alpha, beta, gamma) = (vmAl, vmBe, vmGa);
m = s + t - 1; x = C/A; x2 = -nC2/gamma, x6 = -nC6/((t-1) gamma), x7 = alpha/(beta + gamma - 1).  Depths of the D20 / D23 views are `<x v, w>` (w = x2 - x0, x2 - x3).
Group 1 (identities): j0r2_x6x7, j0r2_x7x2, j0r2_x7gt2_le1, j0r2_W_empty_le1, j0r2_nC6neg.  Group 2 (letters): a134_Wm, a134_D23m_a, a134_D23m_b, a134_VBCm_nok6, a134_D20w
(a132_D35p_w and a131_VBCm_4rim are landed).  Group 3: regions, J0AsmRestII2, j0asm_restII (imports 1, 2). -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

-- END BASE

theorem j0r2_x7x2 (s : ℝ) :
    vmAl x * vmGa x + a131nC2 x s * (vmBe x + vmGa x - 1) =
      vmGa x + (vmAl x - 1) * (1 - vmBe x) + (s - 1) * vmBe x * (vmBe x + vmGa x - 1) := by
  unfold a131nC2
  ring

theorem j0r2_x6x7 (s t : ℝ) :
    (t - 1) * vmGa x * vmAl x + a131nC6 x s t * (vmBe x + vmGa x - 1) =
      (1 - vmBe x) * ((t - 1) * vmAl x + (s + t - 1) * (vmBe x + vmGa x - 1)) := by
  unfold a131nC6
  ring



lemma j0r2_x7gt2_le1_beta_pos {t : ℝ} (ht0 : 0 < t) (htb : 1 ≤ t * vmBe x) : 0 < vmBe x := by
  by_contra h
  have h := not_lt.mp h
  nlinarith [mul_nonneg ht0.le (neg_nonneg.2 h)]

lemma j0r2_x7gt2_le1_alpha_gt_one {s t : ℝ} (ht0 : 0 < t) (hs1 : 1 < s)
    (hD : (s + t - 1) * vmBe x < vmAl x) (htb : 1 ≤ t * vmBe x) : 1 < vmAl x := by
  have h1 : 0 < vmBe x := j0r2_x7gt2_le1_beta_pos ht0 htb
  nlinarith [mul_pos (sub_pos.2 hs1) h1]

lemma j0r2_x7gt2_le1_id (s : ℝ) :
    vmAl x * vmGa x + a131nC2 x s * (vmBe x + vmGa x - 1)
      = vmGa x + (vmAl x - 1) * (1 - vmBe x) + (s - 1) * vmBe x * (vmBe x + vmGa x - 1) := by
  unfold a131nC2
  ring

theorem j0r2_x7gt2_le1 {s t : ℝ} (ht0 : 0 < t) (hst : 1 < s + t) (hs1 : 1 < s)
    (hD : (s + t - 1) * vmBe x < vmAl x) (htb : 1 ≤ t * vmBe x) (hga : 0 < vmGa x) (hbg : 1 < vmBe x + vmGa x)
    (hbe : vmBe x ≤ 1) : 0 < vmAl x * vmGa x + a131nC2 x s * (vmBe x + vmGa x - 1) := by
  have hb : 0 < vmBe x := j0r2_x7gt2_le1_beta_pos ht0 htb
  have ha : 1 < vmAl x := j0r2_x7gt2_le1_alpha_gt_one ht0 hs1 hD htb
  rw [j0r2_x7gt2_le1_id s]
  have h2 : 0 ≤ (vmAl x - 1) * (1 - vmBe x) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (s - 1) * vmBe x * (vmBe x + vmGa x - 1) :=
    mul_nonneg (mul_nonneg (by linarith) hb.le) (by linarith)
  linarith



theorem j0r2_W_empty_le1_core (a b g A C s t : ℝ) (ht1 : 1 < t) (hal : 0 < a) (hga : 0 < g)
    (hs1 : 1 < s) (hbg : 1 < b + g) (hbe : b ≤ 1) (hx7 : a * A ≤ C * (b + g - 1)) (hA : 0 < A) :
    ¬ (C * ((t - 1) * g) < -((s + t - 1) * (1 - b) + (1 - t) * a) * A) := by
  intro h
  have hu : 0 < t - 1 := by linarith
  have hm : 0 < s + t - 1 := by linarith
  have hK : 0 < b + g - 1 := by linarith
  have hP : 0 ≤ (t - 1) * a + (s + t - 1) * (b + g - 1) :=
    add_nonneg (mul_nonneg hu.le hal.le) (mul_nonneg hm.le hK.le)
  have hid : (t - 1) * g * a + ((s + t - 1) * (1 - b) + (1 - t) * a) * (b + g - 1)
      = (1 - b) * ((t - 1) * a + (s + t - 1) * (b + g - 1)) := by ring
  have h1 : -((s + t - 1) * (1 - b) + (1 - t) * a) * (b + g - 1) ≤ (t - 1) * g * a := by
    nlinarith [mul_nonneg (sub_nonneg.2 hbe) hP, hid]
  have h2 : C * ((t - 1) * g) * (b + g - 1)
      < -((s + t - 1) * (1 - b) + (1 - t) * a) * A * (b + g - 1) :=
    mul_lt_mul_of_pos_right h hK
  have h3 : -((s + t - 1) * (1 - b) + (1 - t) * a) * (b + g - 1) * A ≤ (t - 1) * g * a * A :=
    mul_le_mul_of_nonneg_right h1 hA.le
  have h4 : (t - 1) * g * (a * A) ≤ (t - 1) * g * (C * (b + g - 1)) :=
    mul_le_mul_of_nonneg_left hx7 (mul_nonneg hu.le hga.le)
  nlinarith [h2, h3, h4]

theorem j0r2_W_empty_le1 {s t : ℝ} (ht1 : 1 < t) (hal : 0 < vmAl x) (hga : 0 < vmGa x) (hs1 : 1 < s) (hbg : 1 < vmBe x + vmGa x)
    (hbe : vmBe x ≤ 1) (hx7 : vmAl x * vmA x ≤ vmC x * (vmBe x + vmGa x - 1)) (hA : 0 < vmA x) :
    ¬ (vmC x * ((t - 1) * vmGa x) < -a131nC6 x s t * vmA x) := by
  unfold a131nC6
  exact j0r2_W_empty_le1_core (vmAl x) (vmBe x) (vmGa x) (vmA x) (vmC x) s t ht1 hal hga hs1 hbg hbe hx7 hA


theorem j0r2_nC6neg {s t : ℝ} (ht1 : 1 < t) (hst : 1 < s + t) (hal : s + t - 1 < t * vmAl x)
    (htb : 1 ≤ t * vmBe x) : a131nC6 x s t < 0 := by
  unfold a131nC6
  have ht0 : 0 < t := by linarith
  have hm : 0 < s + t - 1 := by linarith
  have h1 : 0 < (t - 1) * (t * vmAl x - (s + t - 1)) :=
    mul_pos (by linarith) (by linarith)
  have h2 : 0 ≤ (s + t - 1) * (t * vmBe x - 1) :=
    mul_nonneg hm.le (by linarith)
  have h4 : t * ((s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x) < 0 := by
    nlinarith [h1, h2]
  nlinarith [h4, ht0]


def a134L : Fin 3 → Lev := ![.free, .pair 4 0, .pair 4 3]

theorem a134_Wm_c4 {s : ℝ} (hx2 : -a131nC2 x s * vmA x < vmGa x * vmC x) (hn : a131nC2 x s < 0)
    (hga : 0 < vmGa x) (hA : 0 < vmA x) (hC : 0 < vmC x)
    (E : (1 - oblX6 x 4) * vmGa x + a131nC2 x s * oblX6 x 4 < 0) :
    vmA x < oblX6 x 4 * (vmA x + vmC x) := by
  generalize a131nC2 x s = n at *
  generalize oblX6 x 4 = c at *
  generalize vmGa x = g at *
  generalize vmA x = A at *
  generalize vmC x = C at *
  have hD : 0 < g - n := by linarith
  have h1 : g < c * (g - n) := by nlinarith
  have hAC : 0 < A + C := by linarith
  have h2 : g * (A + C) < c * (A + C) * (g - n) := by nlinarith [mul_lt_mul_of_pos_right h1 hAC]
  have h3 : A * (g - n) < g * (A + C) := by nlinarith
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg (sub_nonneg.2 hcon) hD.le]

theorem a134_Wm_f6 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1)
    (hx6 : vmC x * ((t - 1) * vmGa x) < -a131nC6 x s t * vmA x) : 0 < ⟪F.N 6, wV1 x⟫ := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc h3 hd
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have e5 := w_e5 F hd 6
  have e2 := w_e2 F hc h3 hd 6
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
  apply w_pos_of F
  have key := j0lb_f6key (A := vmA x) (C := vmC x) (P := -F.f 6 (x 4)) (α := vmAl x) (β := vmBe x)
    (γ := vmGa x) (s := s) (t := t) (nA := F.f 6 (x 0) - F.f 6 (x 4)) (nC := F.f 6 (x 6) - F.f 6 (x 4))
    (by linear_combination e5) (by linear_combination e2)
  have hP : 0 < -F.f 6 (x 4) := neg_pos.2 f4
  have hneg : (t - 1) * vmC x * vmGa x + vmA x * a131nC6 x s t < 0 := by nlinarith [hx6]
  have hneg' : (t - 1) * vmC x * vmGa x + vmA x * ((s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x) < 0 := hneg
  have hmg : 0 < (s + t - 1) * vmGa x := mul_pos hm hga
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg hmg.le (neg_nonneg.2 hn), key, mul_pos hP (neg_pos.2 hneg')]

theorem a134_Wm_f7 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hal : 0 < vmAl x)
    (hbg : 1 < vmBe x + vmGa x) (hreg : vmAl x * vmA x ≤ vmC x * (vmBe x + vmGa x - 1)) :
    LexPos3 ⟪F.N 7, wV1 x⟫ ⟪F.N 7, x 4 - x 0⟫ ⟪F.N 7, x 4 - x 3⟫ := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have e2 := w_e2 F hc hRA hdec 7
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e2
  have hw := w_pair F 7
  rw [F.zero 7 6 (by decide)] at hw
  have hP : 0 < -F.f 7 (x 4) := neg_pos.2 f4
  have hnA : vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) = (-F.f 7 (x 4)) * (1 - vmBe x - vmGa x) := by
    linear_combination (-1 : ℝ) * e2
  have hnA_neg : F.f 7 (x 0) - F.f 7 (x 4) < 0 := by
    have hm : vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) < 0 := by
      rw [hnA]; exact mul_neg_of_pos_of_neg hP (by linarith)
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hal.le h]
  have hk : vmAl x * (-(vmC x * (F.f 7 (x 0) - F.f 7 (x 4))) - vmA x * (0 - F.f 7 (x 4))) =
      (-F.f 7 (x 4)) * (vmC x * (vmBe x + vmGa x - 1) - vmA x * vmAl x) := by
    linear_combination (-vmC x) * hnA
  have hX : 0 ≤ -(vmC x * (F.f 7 (x 0) - F.f 7 (x 4))) - vmA x * (0 - F.f 7 (x 4)) := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hal (neg_pos.2 h), mul_nonneg hP.le (sub_nonneg.2 hreg)]
  have ha : 0 ≤ ⟪F.N 7, wV1 x⟫ := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hA hC, mul_neg_of_neg_of_pos h (mul_pos hA hC)]
  rcases lt_or_eq_of_le ha with h | h
  · exact Or.inl h
  · right
    refine ⟨h.symm, Or.inl ?_⟩
    rw [F.inner_sub]
    linarith

theorem a134_Wm (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hs1 : 1 < s) (ht1 : 1 < t) (hD : (s + t - 1) * vmBe x < vmAl x) (htb : 1 ≤ t * vmBe x)
    (hbg : 1 < vmBe x + vmGa x) (hx7 : vmAl x * vmA x ≤ vmC x * (vmBe x + vmGa x - 1))
    (hx2 : -a131nC2 x s * vmA x < vmGa x * vmC x)
    (hx6 : vmC x * ((t - 1) * vmGa x) < -a131nC6 x s t * vmA x) : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := by linarith
  have E := j0asm_E_neg F hRA hd hs ht0 hst
  obtain ⟨h1, h2, h3⟩ := hRA
  have hRA' : J64RA64w x := ⟨h1, h2, h3⟩
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have hal := vm_alpha_pos F hc h3 hd
  have hga := vm_gamma_pos F hc h3 hd
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have hnC2 : a131nC2 x s < 0 := by
    have e := j0asm_nC2_id (x := x) s t
    nlinarith
  have hc4 := a134_Wm_c4 hx2 hnC2 hga hA hC E
  have f6 := a134_Wm_f6 F hRA' hd hm0 hx6
  have f7 := a134_Wm_f7 F hc h3 hd hal hbg hx7
  obtain ⟨vA, vC, vB, v2, v5⟩ := w_vals F hc h3 hd
  obtain ⟨hCA, hCB⟩ := vm_orth hc hd
  have hA' : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have l0 : ⟪x 0, wV1 x⟫ - ⟪x 6, wV1 x⟫ = 0 := by
    rw [← inner_sub_left, show x 0 - x 6 = (x 0 - x 4) - (x 6 - x 4) by abel, inner_sub_left, vA, vC]; ring
  have l1 : ⟪x 0, x 4 - x 0⟫ - ⟪x 6, x 4 - x 0⟫ = -vmA x := by
    rw [← inner_sub_left, show x 0 - x 6 = (x 0 - x 4) - (x 6 - x 4) by abel,
      show x 4 - x 0 = -(x 0 - x 4) by abel, inner_neg_right, inner_sub_left, hCA, hA']
    ring
  have dd : ⟪x 0, wV1 x⟫ - ⟪x 5, wV1 x⟫ = ⟪x 0 - x 4, wV1 x⟫ - ⟪x 5 - x 4, wV1 x⟫ := by
    rw [← inner_sub_left, ← inner_sub_left, show x 0 - x 5 = (x 0 - x 4) - (x 5 - x 4) by abel]
  have d50 : 0 < ⟪x 0, wV1 x⟫ - ⟪x 5, wV1 x⟫ := by
    have : 0 < t * (⟪x 0, wV1 x⟫ - ⟪x 5, wV1 x⟫) := by
      rw [dd, vA]; nlinarith [v5]
    exact (mul_pos_iff_of_pos_left ht0).1 this
  have lt06 : LexLt3 (lexZ F a134L (wFr x) 0) (lexZ F a134L (wFr x) 6) := by
    show LexLt3 (⟪x 0, wV1 x⟫, ⟪x 0, x 4 - x 0⟫, ⟪x 0, x 4 - x 3⟫) (⟪x 6, wV1 x⟫, ⟪x 6, x 4 - x 0⟫, ⟪x 6, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    exact ⟨by linarith [l0], Or.inl (by linarith [l1, hA])⟩
  have lt50 : LexLt3 (lexZ F a134L (wFr x) 5) (lexZ F a134L (wFr x) 0) := by
    show LexLt3 (⟪x 5, wV1 x⟫, ⟪x 5, x 4 - x 0⟫, ⟪x 5, x 4 - x 3⟫) (⟪x 0, wV1 x⟫, ⟪x 0, x 4 - x 0⟫, ⟪x 0, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    linarith [d50]
  have f4 := w_f4 F
  have f4b : 0 < ⟪F.N 4, x 4 - x 3⟫ := by
    have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    rw [F.inner_sub, F.zero 4 4 (by decide)]; linarith
  have f4a : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; ring
  have f4lex : LexPos3 ⟪F.N 4, wV1 x⟫ ⟪F.N 4, x 4 - x 0⟫ ⟪F.N 4, x 4 - x 3⟫ :=
    Or.inr ⟨f4, Or.inr ⟨f4a, f4b⟩⟩
  refine lexAny_of_view F a134L (wFr x) wRim ({3, 4, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 5} : Finset (Fin 9))
    [(1, 0, .neg), (3, 0, .pos), (4, 0, .zero), (8, 0, .pos), (5, 0, .neg), (6, 0, .pos),
      (2, 0, .neg), (0, 0, .neg)]
    ⟨w_f1 F, w_f3 F, f4, w_f8 F, w_f5 F h4, f6, j0lb_f2 F hRA' hd (fun _ => hx2), w_f0 F hc4⟩
    [] trivial [(4, true), (7, true)] ⟨f4lex, f7⟩ [[(0, 6)], [(5, 0)]] ⟨lt06, lt50⟩ (by decide)



/-! A134 D23m_a: lex view `lex(x2 - x3, x0 - x2, x0 - x1)` on the 5-rim `0 - 5 - 2 - 6 - 4 - 0`, beta_2 < 1 branch.
Variant `_w`: adds `0 < vmGa x` (the target statement needs gamma_2 > 0 for `z4 < z6`; not derivable from the listed
hypotheses here). Facet signs +++-++--- (f0..f8), U = {0,1,2,4,5}, Dn = {3,6,7,8}. -/

theorem a134_D23m_a_f0 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb3 : 1 ≤ oblX2 x 3) (hal0 : 0 < vmAl x) :
    LexPos3 ⟪F.N 0, x 2 - x 3⟫ ⟪F.N 0, x 0 - x 2⟫ ⟪F.N 0, x 0 - x 1⟫ := by
  simp only [LexPos3, F.inner_sub]
  have h2 := F.zero 0 2 (by decide)
  have h3 := F.neg 0 3 (by decide)
  left
  linarith

theorem a134_D23m_a_f1 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb3 : 1 ≤ oblX2 x 3) (hal0 : 0 < vmAl x) :
    LexPos3 ⟪F.N 1, x 2 - x 3⟫ ⟪F.N 1, x 0 - x 2⟫ ⟪F.N 1, x 0 - x 1⟫ := by
  simp only [LexPos3, F.inner_sub]
  have e := fac_eval F 1 3
  rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
  have n2 := F.neg 1 2 (by decide)
  have z0 := F.zero 1 0 (by decide)
  have hL0 : 0 ≤ F.f 1 (x 2) - F.f 1 (x 3) := by
    have e' : F.f 1 (x 3) = oblX2 x 3 * F.f 1 (x 2) := by linear_combination e
    rw [e']
    nlinarith [mul_nonneg (sub_nonneg.2 hb3) (neg_nonneg.2 n2.le)]
  rcases eq_or_lt_of_le hL0 with h | h
  · right
    exact ⟨h.symm, Or.inl (by linarith)⟩
  · left
    exact h

theorem a134_D23m_a_f2 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb3 : 1 ≤ oblX2 x 3) (hal0 : 0 < vmAl x) :
    LexPos3 ⟪F.N 2, x 2 - x 3⟫ ⟪F.N 2, x 0 - x 2⟫ ⟪F.N 2, x 0 - x 1⟫ := by
  simp only [LexPos3, F.inner_sub]
  have h2 := F.zero 2 2 (by decide)
  have h3 := F.neg 2 3 (by decide)
  left
  linarith

theorem a134_D23m_a_f3 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb3 : 1 ≤ oblX2 x 3) (hal0 : 0 < vmAl x) :
    LexPos3 (-⟪F.N 3, x 2 - x 3⟫) (-⟪F.N 3, x 0 - x 2⟫) (-⟪F.N 3, x 0 - x 1⟫) := by
  simp only [LexPos3, F.inner_sub]
  have h3 := F.zero 3 3 (by decide)
  have h2 := F.neg 3 2 (by decide)
  left
  linarith

theorem a134_D23m_a_f4 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hbe : vmBe x < 1) :
    LexPos3 ⟪F.N 4, x 2 - x 3⟫ ⟪F.N 4, x 0 - x 2⟫ ⟪F.N 4, x 0 - x 1⟫ := by
  simp only [LexPos3, F.inner_sub]
  have e := a133_D23m_e2 F hc hRA hd 4
  rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at e
  have h3 := F.neg 4 3 (by decide)
  left
  nlinarith [mul_pos (sub_pos.2 hbe) (neg_pos.2 h3)]

theorem a134_D23m_a_f5 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb3 : 1 ≤ oblX2 x 3) (hal0 : 0 < vmAl x) :
    LexPos3 ⟪F.N 5, x 2 - x 3⟫ ⟪F.N 5, x 0 - x 2⟫ ⟪F.N 5, x 0 - x 1⟫ := by
  simp only [LexPos3, F.inner_sub]
  have h2 := F.zero 5 2 (by decide)
  have h3 := F.neg 5 3 (by decide)
  left
  linarith

theorem a134_D23m_a_f6 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb3 : 1 ≤ oblX2 x 3) (hal0 : 0 < vmAl x) :
    LexPos3 (-⟪F.N 6, x 2 - x 3⟫) (-⟪F.N 6, x 0 - x 2⟫) (-⟪F.N 6, x 0 - x 1⟫) := by
  simp only [LexPos3, F.inner_sub]
  have z2 := F.zero 6 2 (by decide)
  have z3 := F.zero 6 3 (by decide)
  have n0 := F.neg 6 0 (by decide)
  right
  exact ⟨by linarith, Or.inl (by linarith)⟩

theorem a134_D23m_a_f7 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb3 : 1 ≤ oblX2 x 3) (hal0 : 0 < vmAl x) :
    LexPos3 (-⟪F.N 7, x 2 - x 3⟫) (-⟪F.N 7, x 0 - x 2⟫) (-⟪F.N 7, x 0 - x 1⟫) := by
  simp only [LexPos3, F.inner_sub]
  have z2 := F.zero 7 2 (by decide)
  have z3 := F.zero 7 3 (by decide)
  have n0 := F.neg 7 0 (by decide)
  right
  exact ⟨by linarith, Or.inl (by linarith)⟩

theorem a134_D23m_a_f8 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb3 : 1 ≤ oblX2 x 3) (hal0 : 0 < vmAl x) :
    LexPos3 (-⟪F.N 8, x 2 - x 3⟫) (-⟪F.N 8, x 0 - x 2⟫) (-⟪F.N 8, x 0 - x 1⟫) := by
  simp only [LexPos3, F.inner_sub]
  have e := a133_D23m_e2 F hc hRA hd 8
  have z3 := F.zero 8 3 (by decide)
  have z4 := F.zero 8 4 (by decide)
  have z6 := F.zero 8 6 (by decide)
  rw [z4, z6] at e
  rw [z3] at e ⊢
  have n0 := F.neg 8 0 (by decide)
  left
  nlinarith [mul_pos hal0 (neg_pos.2 n0)]

/-- Rim cycle `0, 5, 2, 6, 4` of the D23m view. -/
def a134_D23m_a_Rim : ZMod 5 → Fin 7 := ![0, 5, 2, 6, 4]

theorem a134_D23m_a_lt (F : S0xFac 9 s0x_S24 x) (u v : Fin 7)
    (h : ⟪x u, x 2 - x 3⟫ < ⟪x v, x 2 - x 3⟫) :
    LexLt3 (lexZ F a133_D23mL (![0, 0, 0] : Fin 3 → ℝ³) u) (lexZ F a133_D23mL (![0, 0, 0] : Fin 3 → ℝ³) v) := by
  unfold LexLt3 LexPos3
  exact Or.inl (sub_pos.2 h)

theorem a134_D23m_a_w (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hs1 : 1 < s) (ht1 : 1 < t) (hD : (s + t - 1) * vmBe x < vmAl x) (htb : 1 ≤ t * vmBe x)
    (hbe : vmBe x < 1) (hb3 : 1 ≤ oblX2 x 3) (hga : 0 < vmGa x)
    (hz1 : ⟪x 0, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫ ∨ ⟪x 2, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫)
    (hz2 : ⟪x 5, x 2 - x 3⟫ < ⟪x 2, x 2 - x 3⟫ ∨ ⟪x 6, x 2 - x 3⟫ < ⟪x 2, x 2 - x 3⟫) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hR : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hal := j0asm_tal ht0 hst hD htb
  have hm0 : 0 < s + t - 1 := by linarith
  have hal0 : 0 < vmAl x := by nlinarith
  have J := j0la_ip F hc hR hd ht0
  have hw0 : ⟪x 0 - x 4, x 2 - x 3⟫ = vmAl x * vmA x := by
    rw [a133_D23m_w F hc hR hd (x 0 - x 4), J.ip0A, J.ip0B, J.ip0C]; ring
  have hw6 : ⟪x 6 - x 4, x 2 - x 3⟫ = vmGa x * vmC x := by
    rw [a133_D23m_w F hc hR hd (x 6 - x 4), J.ip6A, J.ip6B, J.ip6C]; ring
  have hz0 : ⟪x 4, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ := by
    have e : ⟪x 0 - x 4, x 2 - x 3⟫ = ⟪x 0, x 2 - x 3⟫ - ⟪x 4, x 2 - x 3⟫ := inner_sub_left _ _ _
    have p : 0 < vmAl x * vmA x := mul_pos hal0 hA
    linarith
  have hz6 : ⟪x 4, x 2 - x 3⟫ < ⟪x 6, x 2 - x 3⟫ := by
    have e : ⟪x 6 - x 4, x 2 - x 3⟫ = ⟪x 6, x 2 - x 3⟫ - ⟪x 4, x 2 - x 3⟫ := inner_sub_left _ _ _
    have p : 0 < vmGa x * vmC x := mul_pos hga hC
    linarith
  have f0 := a134_D23m_a_f0 F hc hR hd hb3 hal0
  have f1 := a134_D23m_a_f1 F hc hR hd hb3 hal0
  have f2 := a134_D23m_a_f2 F hc hR hd hb3 hal0
  have f3 := a134_D23m_a_f3 F hc hR hd hb3 hal0
  have f4 := a134_D23m_a_f4 F hc hR hd hbe
  have f5 := a134_D23m_a_f5 F hc hR hd hb3 hal0
  have f6 := a134_D23m_a_f6 F hc hR hd hb3 hal0
  have f7 := a134_D23m_a_f7 F hc hR hd hb3 hal0
  have f8 := a134_D23m_a_f8 F hc hR hd hb3 hal0
  exact lexAny_of_view F a133_D23mL (![0, 0, 0] : Fin 3 → ℝ³) a134_D23m_a_Rim
    ({0, 1, 2, 4, 5} : Finset (Fin 9)) ({3, 6, 7, 8} : Finset (Fin 9)) [] trivial
    [[(4, 0, 0, SignType.neg)], [(4, 6, 0, SignType.neg)]] ⟨hz0, hz6⟩
    [(0, true), (1, true), (2, true), (4, true), (5, true), (3, false), (6, false), (7, false), (8, false)]
    ⟨f0, f1, f2, f4, f5, f3, f6, f7, f8⟩ [[(0, 5), (2, 5)], [(5, 2), (6, 2)]]
    ⟨hz1.imp (a134_D23m_a_lt F 0 5) (a134_D23m_a_lt F 2 5),
      hz2.imp (a134_D23m_a_lt F 5 2) (a134_D23m_a_lt F 6 2)⟩ (by decide)


def a134_D23mRim : ZMod 5 → Fin 7 := ![0, 1, 6, 2, 5]

theorem a134_D23m_b_f0 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbe : 1 < vmBe x) (hal0 : 0 < vmAl x) :
    LexPos3 ⟪F.N 0, x 2 - x 3⟫ ⟪F.N 0, x 0 - x 2⟫ ⟪F.N 0, x 0 - x 1⟫ := by
  simp only [LexPos3, F.inner_sub]
  have h2 := F.zero 0 2 (by decide)
  have h3 := F.neg 0 3 (by decide)
  left
  linarith

theorem a134_D23m_b_f2 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbe : 1 < vmBe x) (hal0 : 0 < vmAl x) :
    LexPos3 ⟪F.N 2, x 2 - x 3⟫ ⟪F.N 2, x 0 - x 2⟫ ⟪F.N 2, x 0 - x 1⟫ := by
  simp only [LexPos3, F.inner_sub]
  have h2 := F.zero 2 2 (by decide)
  have h3 := F.neg 2 3 (by decide)
  left
  linarith

theorem a134_D23m_b_f3 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbe : 1 < vmBe x) (hal0 : 0 < vmAl x) :
    LexPos3 (-⟪F.N 3, x 2 - x 3⟫) (-⟪F.N 3, x 0 - x 2⟫) (-⟪F.N 3, x 0 - x 1⟫) := by
  simp only [LexPos3, F.inner_sub]
  have h3 := F.zero 3 3 (by decide)
  have h2 := F.neg 3 2 (by decide)
  left
  linarith

theorem a134_D23m_b_f4 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbe : 1 < vmBe x) (hal0 : 0 < vmAl x) :
    LexPos3 (-⟪F.N 4, x 2 - x 3⟫) (-⟪F.N 4, x 0 - x 2⟫) (-⟪F.N 4, x 0 - x 1⟫) := by
  simp only [LexPos3, F.inner_sub]
  have e := a133_D23m_e2 F hc hRA hd 4
  rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at e
  have h3 := F.neg 4 3 (by decide)
  left
  nlinarith [mul_pos (sub_pos.2 hbe) (neg_pos.2 h3)]

theorem a134_D23m_b_f5 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbe : 1 < vmBe x) (hal0 : 0 < vmAl x) :
    LexPos3 ⟪F.N 5, x 2 - x 3⟫ ⟪F.N 5, x 0 - x 2⟫ ⟪F.N 5, x 0 - x 1⟫ := by
  simp only [LexPos3, F.inner_sub]
  have h2 := F.zero 5 2 (by decide)
  have h3 := F.neg 5 3 (by decide)
  left
  linarith

theorem a134_D23m_b_f6 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbe : 1 < vmBe x) (hal0 : 0 < vmAl x) :
    LexPos3 (-⟪F.N 6, x 2 - x 3⟫) (-⟪F.N 6, x 0 - x 2⟫) (-⟪F.N 6, x 0 - x 1⟫) := by
  simp only [LexPos3, F.inner_sub]
  have z2 := F.zero 6 2 (by decide)
  have z3 := F.zero 6 3 (by decide)
  have n0 := F.neg 6 0 (by decide)
  right
  exact ⟨by linarith, Or.inl (by linarith)⟩

theorem a134_D23m_b_f7 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbe : 1 < vmBe x) (hal0 : 0 < vmAl x) :
    LexPos3 (-⟪F.N 7, x 2 - x 3⟫) (-⟪F.N 7, x 0 - x 2⟫) (-⟪F.N 7, x 0 - x 1⟫) := by
  simp only [LexPos3, F.inner_sub]
  have z2 := F.zero 7 2 (by decide)
  have z3 := F.zero 7 3 (by decide)
  have n0 := F.neg 7 0 (by decide)
  right
  exact ⟨by linarith, Or.inl (by linarith)⟩

theorem a134_D23m_b_f8 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbe : 1 < vmBe x) (hal0 : 0 < vmAl x) :
    LexPos3 (-⟪F.N 8, x 2 - x 3⟫) (-⟪F.N 8, x 0 - x 2⟫) (-⟪F.N 8, x 0 - x 1⟫) := by
  simp only [LexPos3, F.inner_sub]
  have e := a133_D23m_e2 F hc hRA hd 8
  have z3 := F.zero 8 3 (by decide)
  have z4 := F.zero 8 4 (by decide)
  have z6 := F.zero 8 6 (by decide)
  rw [z4, z6] at e
  rw [z3] at e ⊢
  have n0 := F.neg 8 0 (by decide)
  left
  nlinarith [mul_pos hal0 (neg_pos.2 n0)]


theorem a134_D23m_b_f1 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hb3 : oblX2 x 3 < 1)
    (hbe : 1 < vmBe x) (hal0 : 0 < vmAl x) :
    LexPos3 (-⟪F.N 1, x 2 - x 3⟫) (-⟪F.N 1, x 0 - x 2⟫) (-⟪F.N 1, x 0 - x 1⟫) := by
  simp only [LexPos3, F.inner_sub]
  have e := fac_eval F 1 3
  rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
  have n2 := F.neg 1 2 (by decide)
  have e' : F.f 1 (x 3) = oblX2 x 3 * F.f 1 (x 2) := by linear_combination e
  left
  rw [e']
  nlinarith [mul_pos (sub_pos.2 hb3) (neg_pos.2 n2)]


theorem a134_D23m_b (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hs1 : 1 < s) (ht1 : 1 < t) (hD : (s + t - 1) * vmBe x < vmAl x) (htb : 1 ≤ t * vmBe x)
    (hbe : 1 < vmBe x) (hb3 : oblX2 x 3 < 1)
    (hz : ⟪x 1, x 2 - x 3⟫ < ⟪x 0, x 2 - x 3⟫ ∨ ⟪x 1, x 2 - x 3⟫ < ⟪x 6, x 2 - x 3⟫) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hR : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hm0 : 0 < s + t - 1 := by linarith
  have hal0 : 0 < vmAl x := by
    have := mul_pos hm0 (show (0:ℝ) < vmBe x by linarith)
    linarith
  have hal : s + t - 1 < t * vmAl x := by
    have h1 := mul_lt_mul_of_pos_left hD ht0
    have h2 : 0 ≤ (s + t - 1) * (t * vmBe x - 1) := mul_nonneg hm0.le (by linarith)
    nlinarith
  have hm' : (s + t - 1) / t < vmAl x := (div_lt_iff₀ ht0).2 (by linarith [mul_comm t (vmAl x)])
  have hq : 1 < (s + t - 1) / t := (one_lt_div ht0).2 (by linarith)
  have hinv : 1 / t < 1 := (div_lt_one ht0).2 ht1
  have hinvpos : 0 < 1 / t := one_div_pos.2 ht0
  have q5A := a133_D23m_q5A F hc hR hd ht0
  have q5B := a133_D23m_q5B F hc hR hd ht0
  have q5C := a133_D23m_q5C F hc hR hd ht0
  have p0A : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have p0B : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hR
  have p0C : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by
    rw [real_inner_comm]; exact (vm_orth hc hd).1
  have p2A : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x := by
    unfold vmAl; rw [div_mul_cancel₀ _ hA.ne']
  have p2B : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by
    unfold vmBe; rw [div_mul_cancel₀ _ hB.ne']
  have p2C : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by
    unfold vmGa; rw [div_mul_cancel₀ _ hC.ne']
  have d50 := a133_D23m_d50 F hc hR hd q5A q5B q5C p0A p0B p0C
  have d52 := a133_D23m_d52 F hc hR hd q5A q5B q5C p2A p2B p2C
  rw [inner_sub_left (x 5) (x 0)] at d50
  rw [inner_sub_left (x 2) (x 5)] at d52
  have p1 : 0 < vmAl x * (((s + t - 1) / t - 1) * vmA x) :=
    mul_pos hal0 (mul_pos (by linarith) hA)
  have p2 : 0 < (vmBe x - 1) * (1 / t * vmB x) := mul_pos (by linarith) (mul_pos hinvpos hB)
  have h05 : ⟪x 0, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫ := by linarith
  have k1 : 0 < vmAl x * (vmAl x - (s + t - 1) / t) * vmA x :=
    mul_pos (mul_pos hal0 (by linarith)) hA
  have k2 : 0 < (vmBe x - 1) * (vmBe x - 1 / t) * vmB x :=
    mul_pos (mul_pos (by linarith) (by linarith)) hB
  have k3 : 0 ≤ vmGa x * (vmGa x * vmC x) := by
    rw [← mul_assoc]; exact mul_nonneg (mul_self_nonneg _) hC.le
  have h52 : ⟪x 5, x 2 - x 3⟫ < ⟪x 2, x 2 - x 3⟫ := by linarith
  have f0 := a134_D23m_b_f0 F hc hR hd hbe hal0
  have f1 := a134_D23m_b_f1 F hc hR hd hb3 hbe hal0
  have f2 := a134_D23m_b_f2 F hc hR hd hbe hal0
  have f3 := a134_D23m_b_f3 F hc hR hd hbe hal0
  have f4 := a134_D23m_b_f4 F hc hR hd hbe hal0
  have f5 := a134_D23m_b_f5 F hc hR hd hbe hal0
  have f6 := a134_D23m_b_f6 F hc hR hd hbe hal0
  have f7 := a134_D23m_b_f7 F hc hR hd hbe hal0
  have f8 := a134_D23m_b_f8 F hc hR hd hbe hal0
  exact lexAny_of_view F a133_D23mL (![0, 0, 0] : Fin 3 → ℝ³) a134_D23mRim
    ({0, 2, 5} : Finset (Fin 9)) ({1, 3, 4, 6, 7, 8} : Finset (Fin 9)) [] trivial
    [[(0, 5, 0, SignType.neg)], [(5, 2, 0, SignType.neg)],
      [(1, 0, 0, SignType.neg), (1, 6, 0, SignType.neg)]] ⟨h05, h52, hz⟩
    [(0, true), (2, true), (5, true), (1, false), (3, false), (4, false), (6, false), (7, false), (8, false)]
    ⟨f0, f2, f5, f1, f3, f4, f6, f7, f8⟩ [] trivial (by decide)


theorem a134_VBCm_nok6_hf6 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (ht1 : 1 < t) (hbe : 1 ≤ t * vmBe x)
    (hD : (s + t - 1) * vmBe x < vmAl x)
    (hx7 : vmAl x * vmA x ≤ vmC x * (vmBe x + vmGa x - 1))
    (hok6 : ¬ (vmC x / vmB x * (s + t - 1) * vmGa x <
        vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (t - 1) * vmGa x - a131nC6 x s t)) :
    -a131nC6 x s t * vmB x < vmC x * (s + t - 1) * vmGa x := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hg : 0 < vmGa x := vm_gamma_pos F ⟨hRA.1, hRA.2.1⟩ hRA.2.2 hd
  have hm : 0 < s + t - 1 := by linarith
  have hbpos : 0 < vmBe x := by nlinarith
  have hal : 0 < vmAl x := by nlinarith [mul_pos hm hbpos]
  have hAA : 0 < vmAl x * vmA x := mul_pos hal hA
  have hX : 1 ≤ vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) := by
    rw [le_div_iff₀ hAA]; linarith
  have hle := not_lt.1 hok6
  have h2 := mul_le_mul_of_nonneg_left hle hB.le
  have key : vmB x * (vmC x / vmB x * (s + t - 1) * vmGa x) = vmC x * (s + t - 1) * vmGa x := by
    field_simp
  have hpos : 0 < vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (t - 1) * vmGa x := by
    apply mul_pos (mul_pos _ _) hg
    · linarith
    · linarith
  have h3 := mul_pos hB hpos
  nlinarith [h2, h3, key]

theorem a134_VBCm_nok6 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hs1 : 1 < s) (ht1 : 1 < t) (hn2 : a131nC2 x s ≤ 0) (hbe : 1 ≤ t * vmBe x)
    (hD : (s + t - 1) * vmBe x < vmAl x) (hbg : 1 < vmBe x + vmGa x)
    (hx7 : vmAl x * vmA x ≤ vmC x * (vmBe x + vmGa x - 1))
    (hc0 : (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4))
    (hb1 : oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4))
    (ha5 : oblX0 x 4 * vmB x < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)))
    (hok6 : ¬ (vmC x / vmB x * (s + t - 1) * vmGa x <
        vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (t - 1) * vmGa x - a131nC6 x s t)) : Gen.LexAny F :=
  a131_VBCm_4rim F hRA hd hs ht0 hst h4 h5 hs1 ht1 hn2 hbe hc0 hb1 ha5
    (a134_VBCm_nok6_hf6 F hRA hd ht0 hst ht1 hbe hD hx7 hok6)


/-! ### a134_D20w: widening of a131_D20 (rim 0-1-6-3-5, z1 may be a valley) -/

theorem a134_D20w_tr (x : Fin 7 → ℝ³) (v u : Fin 7) (w : ℝ³) :
    ⟪x v, w⟫ - ⟪x u, w⟫ = ⟪x v - x 4, w⟫ - ⟪x u - x 4, w⟫ := by
  rw [inner_sub_left, inner_sub_left]; ring

theorem a134_D20w_zv (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hR : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) :
    ⟪x 0 - x 4, x 2 - x 0⟫ = (vmAl x - 1) * vmA x ∧ ⟪x 3 - x 4, x 2 - x 0⟫ = vmBe x * vmB x ∧
    ⟪x 6 - x 4, x 2 - x 0⟫ = vmGa x * vmC x ∧
    t * ⟪x 5 - x 4, x 2 - x 0⟫ = vmBe x * vmB x - (1 - s - t) * ((vmAl x - 1) * vmA x) := by
  have J := j0la_ip F hc hR hd ht0
  have hw : x 2 - x 0 = (x 2 - x 4) - (x 0 - x 4) := by abel
  have hv : x 3 - x 4 = (1 - s - t) • (x 0 - x 4) + t • (x 5 - x 4) := by
    linear_combination (norm := module) hd
  have c0 := real_inner_comm (x 0 - x 4) (x 2 - x 4)
  have c3 := real_inner_comm (x 3 - x 4) (x 2 - x 4)
  have c6 := real_inner_comm (x 6 - x 4) (x 2 - x 4)
  have e3 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hR
  have e6 : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact J.ip0C
  have hA : ⟪x 0 - x 4, x 2 - x 0⟫ = (vmAl x - 1) * vmA x := by
    rw [hw, inner_sub_right]
    linear_combination J.ip2A - c0 - J.ip0A
  have hB : ⟪x 3 - x 4, x 2 - x 0⟫ = vmBe x * vmB x := by
    rw [hw, inner_sub_right]
    linear_combination J.ip2B - c3 - e3
  have hC : ⟪x 6 - x 4, x 2 - x 0⟫ = vmGa x * vmC x := by
    rw [hw, inner_sub_right]
    linear_combination J.ip2C - c6 - e6
  have hvw : ⟪x 3 - x 4, x 2 - x 0⟫ = (1 - s - t) * ⟪x 0 - x 4, x 2 - x 0⟫ + t * ⟪x 5 - x 4, x 2 - x 0⟫ := by
    rw [hv, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  refine ⟨hA, hB, hC, ?_⟩
  linear_combination hB - hvw - (1 - s - t) * hA

theorem a134_D20w_alpha {s t : ℝ} (hs1 : 1 < s) (ht0 : 0 < t) (htb : 1 ≤ t * vmBe x)
    (hD : (s + t - 1) * vmBe x < vmAl x) : 1 < vmAl x ∧ 0 < vmBe x := by
  have hb : 0 < vmBe x := by nlinarith
  exact ⟨by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ s - 1) hb.le], hb⟩

theorem a134_D20w (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hs1 : 1 < s) (ht1 : 1 < t) (hD : (s + t - 1) * vmBe x < vmAl x) (htb : 1 ≤ t * vmBe x)
    (hbg : 1 < vmBe x + vmGa x) (hx7 : vmAl x * vmA x ≤ vmC x * (vmBe x + vmGa x - 1))
    (hz1 : ⟪x 1, x 2 - x 0⟫ < ⟪x 0, x 2 - x 0⟫ ∨ ⟪x 1, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫)
    (hz2 : (s + t - 1) * (vmAl x - 1) * vmA x < (t - 1) * vmBe x * vmB x ∨ vmC x * vmGa x < vmBe x * vmB x) :
    Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hR : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hal, hb⟩ := a134_D20w_alpha hs1 ht0 htb hD
  obtain ⟨z0, z3, z6, z5⟩ := a134_D20w_zv F hc hR hd ht0
  -- z0 < z5
  have hz50 : ⟪x 0, x 2 - x 0⟫ < ⟪x 5, x 2 - x 0⟫ := by
    have tr := a134_D20w_tr (x := x) 5 0 (x 2 - x 0)
    have hp : 0 < t * (⟪x 5 - x 4, x 2 - x 0⟫ - ⟪x 0 - x 4, x 2 - x 0⟫) := by
      rw [mul_sub, z5, z0]
      nlinarith [mul_pos hb hB, mul_nonneg (by linarith : (0:ℝ) ≤ s - 1)
        (mul_nonneg (by linarith : (0:ℝ) ≤ vmAl x - 1) hA.le)]
    have hD' : 0 < ⟪x 5 - x 4, x 2 - x 0⟫ - ⟪x 0 - x 4, x 2 - x 0⟫ := by nlinarith
    linarith [tr]
  -- z5 < z3 or z6 < z3, from hz2
  have hz2' : ⟪x 5, x 2 - x 0⟫ < ⟪x 3, x 2 - x 0⟫ ∨ ⟪x 6, x 2 - x 0⟫ < ⟪x 3, x 2 - x 0⟫ := by
    rcases hz2 with h | h
    · left
      have tr := a134_D20w_tr (x := x) 5 3 (x 2 - x 0)
      have hp : t * (⟪x 5 - x 4, x 2 - x 0⟫ - ⟪x 3 - x 4, x 2 - x 0⟫) < 0 := by
        rw [mul_sub, z5, z3]
        nlinarith
      have hD' : ⟪x 5 - x 4, x 2 - x 0⟫ - ⟪x 3 - x 4, x 2 - x 0⟫ < 0 := by nlinarith
      linarith [tr]
    · right
      have tr := a134_D20w_tr (x := x) 6 3 (x 2 - x 0)
      have h' : ⟪x 6 - x 4, x 2 - x 0⟫ < ⟪x 3 - x 4, x 2 - x 0⟫ := by
        rw [z6, z3]; linarith [mul_comm (vmGa x) (vmC x)]
      linarith [tr]
  have hlf8 : LexPos3 (-⟪F.N 8, x 2 - x 0⟫) (-⟪F.N 8, x 0 - x 4⟫) (-⟪F.N 8, x 3 - x 4⟫) := by
    have hc' := hc
    have e8 := vm_expand F hc' hRA.2.2 hd 8 2
    have z4 : F.f 8 (x 4) = 0 := F.zero 8 4 (by decide)
    have z3' : F.f 8 (x 3) = 0 := F.zero 8 3 (by decide)
    have z6' : F.f 8 (x 6) = 0 := F.zero 8 6 (by decide)
    have hal' : vmAl x = ⟪x 2 - x 4, x 0 - x 4⟫ / vmA x := rfl
    have e8' : F.f 8 (x 2) = vmAl x * F.f 8 (x 0) := by
      rw [z4, z3', z6'] at e8
      rw [hal']
      linear_combination e8
    have n0 : ⟪F.N 8, x 2 - x 0⟫ = (vmAl x - 1) * F.f 8 (x 0) := by
      rw [F.inner_sub 8 2 0]
      linear_combination e8'
    have n1 : ⟪F.N 8, x 0 - x 4⟫ = F.f 8 (x 0) := by
      rw [F.inner_sub 8 0 4, z4]
      ring
    have n2 : ⟪F.N 8, x 3 - x 4⟫ = 0 := by
      rw [F.inner_sub 8 3 4, z3', z4]
      ring
    have P8 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
    rw [n0, n1, n2]
    rcases eq_or_lt_of_le hal.le with h | h
    · right
      refine ⟨?_, Or.inl ?_⟩
      · linear_combination (F.f 8 (x 0)) * h
      · linarith
    · left
      nlinarith [mul_pos (sub_pos.2 h) (neg_pos.2 P8)]
  exact lexAny_of_view F a131D20L (![0, 0, 0] : Fin 3 → ℝ³) a131D20Rim
    ({0, 2, 5, 6, 7} : Finset (Fin 9)) ({1, 3, 4, 8} : Finset (Fin 9)) [] trivial
    [[(1, 0, 0, SignType.neg), (1, 6, 0, SignType.neg)], [(5, 3, 0, SignType.neg), (6, 3, 0, SignType.neg)],
      [(0, 5, 0, SignType.neg)]]
    ⟨hz1, hz2', hz50⟩ [(8, false)] hlf8 [] trivial (by decide)


theorem a134_D23m_a (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hs1 : 1 < s) (ht1 : 1 < t) (hD : (s + t - 1) * vmBe x < vmAl x) (htb : 1 ≤ t * vmBe x)
    (hbe : vmBe x < 1) (hb3 : 1 ≤ oblX2 x 3)
    (hz1 : ⟪x 0, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫ ∨ ⟪x 2, x 2 - x 3⟫ < ⟪x 5, x 2 - x 3⟫)
    (hz2 : ⟪x 5, x 2 - x 3⟫ < ⟪x 2, x 2 - x 3⟫ ∨ ⟪x 6, x 2 - x 3⟫ < ⟪x 2, x 2 - x 3⟫) : Gen.LexAny F :=
  a134_D23m_a_w F hRA hd hs ht0 hst h4 h5 hs1 ht1 hD htb hbe hb3
    (vm_gamma_pos F ⟨hRA.1, hRA.2.1⟩ hRA.2.2 hd) hz1 hz2

end Minimality.T24.OSpec
