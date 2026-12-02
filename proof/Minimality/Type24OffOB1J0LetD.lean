module

public import Minimality.Type24OffOB1Res
public import Minimality.Type24OffOB1J0LetA
public import Minimality.Type24OffOB1J0LetB
public import Minimality.Type24OffOB1K0W
public import Minimality.Type24OffOB1K0VmAC
public import Minimality.Type24OffOB1SpineA5q

/-!
# Type24OffOB1J0LetD

Extended J0 letters (Carbon A132, exact-checked in nopert229 notes/RISK-OFFOB1-1201.md A132 CHECK): W on t = 1, L_AC subcases A and C on s < 1. V_BC^+ on t <= 1 is not here: it fails on the tie s = 1, alpha_2 = 1 (facet 2 lex-up), which the statement does not exclude. (workflow lean-batch, Sonnet; verified and landed by hand.)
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

theorem j0ld_f6_t1 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1) (ht1 : t = 1) :
    (0 < a131nC6 x s t → ⟪F.N 6, wV1 x⟫ < 0) ∧ (a131nC6 x s t = 0 → ⟪F.N 6, wV1 x⟫ = 0) ∧
    (a131nC6 x s t < 0 → 0 < ⟪F.N 6, wV1 x⟫) ∧ ⟪F.N 6, x 0 - x 4⟫ = 0 := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc h3 hd
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have e5 := w_e5 F hd 6
  have e2 := w_e2 F hc h3 hd 6
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
  have hnA : F.f 6 (x 0) - F.f 6 (x 4) = 0 := by
    subst ht1
    have : (s + 1 - 1) * (F.f 6 (x 0) - F.f 6 (x 4)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have key := j0lb_f6key (A := vmA x) (C := vmC x) (P := -F.f 6 (x 4)) (α := vmAl x) (β := vmBe x)
    (γ := vmGa x) (s := s) (t := t) (nA := F.f 6 (x 0) - F.f 6 (x 4)) (nC := F.f 6 (x 6) - F.f 6 (x 4))
    (by linear_combination e5) (by linear_combination e2)
  have hP : 0 < -F.f 6 (x 4) := neg_pos.2 f4
  have wp := w_pair F 6
  rw [hnA] at wp key
  have hsg : 0 < (s + t - 1) * vmGa x := mul_pos hm hga
  have hk : (s + t - 1) * vmGa x * (vmA x * (F.f 6 (x 6) - F.f 6 (x 4))) = (-F.f 6 (x 4)) * (vmA x * a131nC6 x s t) := by
    subst ht1
    unfold a131nC6 at *
    linear_combination (-1) * key
  have hX : (s + t - 1) * vmGa x * (F.f 6 (x 6) - F.f 6 (x 4)) = (-F.f 6 (x 4)) * a131nC6 x s t := by
    have : vmA x * ((s + t - 1) * vmGa x * (F.f 6 (x 6) - F.f 6 (x 4)) - (-F.f 6 (x 4)) * a131nC6 x s t) = 0 := by
      linear_combination hk
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hA.ne'
    · linarith
  have hAC : 0 < vmA x * vmC x := mul_pos hA hC
  refine ⟨fun hp => ?_, fun h0 => ?_, fun hn => ?_, ?_⟩
  · apply w_neg_of F
    rw [hnA]
    have : 0 < (F.f 6 (x 6) - F.f 6 (x 4)) := by
      by_contra hh; push Not at hh
      nlinarith [mul_nonneg hsg.le (neg_nonneg.2 hh), mul_pos hP hp]
    nlinarith [mul_pos hA this]
  · have : F.f 6 (x 6) - F.f 6 (x 4) = 0 := by
      rw [h0, mul_zero] at hX
      rcases mul_eq_zero.1 hX with h | h
      · exact absurd h hsg.ne'
      · exact h
    rw [this, mul_zero] at wp
    have : ⟪F.N 6, wV1 x⟫ * (vmA x * vmC x) = 0 := by linarith [wp]
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hAC.ne'
  · apply w_pos_of F
    rw [hnA]
    have : F.f 6 (x 6) - F.f 6 (x 4) < 0 := by
      by_contra hh; push Not at hh
      nlinarith [mul_nonneg hsg.le hh, mul_pos hP (neg_pos.2 hn)]
    nlinarith [mul_pos hA (neg_pos.2 this)]
  · rw [F.inner_sub]; exact hnA

theorem j0ld_W_case1 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4)
    (hs1 : s < 1) (ht1 : t = 1)
    (hx0 : 0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x)
    (hx2 : a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x)
    (hx7 : vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1))
    (hn : 0 ≤ a131nC6 x s t) : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := by linarith
  have hRA' := hRA
  obtain ⟨h1, h2, h3⟩ := hRA'
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have hal := vm_alpha_pos F hc h3 hd
  obtain ⟨l60, -, l53, l23, l05⟩ := j0lb_lex F hRA hd ht0 hm0 hs1
  obtain ⟨g1, g2, -, g4⟩ := j0ld_f6_t1 F hRA hd hm0 ht1
  have lt : ∀ a b : Fin 7, ⟪x a, wV1 x⟫ - ⟪x b, wV1 x⟫ < 0 → LexLt3 (lexZ F wL (wFr x) a) (lexZ F wL (wFr x) b) := by
    intro a b h
    show LexLt3 (⟪x a, wV1 x⟫, ⟪x a, x 0 - x 4⟫, ⟪x a, x 4 - x 3⟫) (⟪x b, wV1 x⟫, ⟪x b, x 0 - x 4⟫, ⟪x b, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    linarith
  have f4 := w_f4 F
  have f4b : 0 < ⟪F.N 4, x 4 - x 3⟫ := by
    have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    rw [F.inner_sub, F.zero 4 4 (by decide)]; linarith
  have f4a : ⟪F.N 4, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; ring
  have f6b : ⟪F.N 6, x 4 - x 3⟫ < 0 := by
    have f4' : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
    rw [F.inner_sub, F.zero 6 3 (by decide)]; linarith
  have hrest : ⟪F.N 4, wV1 x⟫ = 0 ∧ ⟪F.N 4, x 0 - x 4⟫ = 0 ∧ 0 < ⟪F.N 4, x 4 - x 3⟫ := ⟨f4, f4a, f4b⟩
  have hlex4 : LexPos3 ⟪F.N 4, wV1 x⟫ ⟪F.N 4, x 0 - x 4⟫ ⟪F.N 4, x 4 - x 3⟫ :=
    Or.inr ⟨f4, Or.inr ⟨f4a, f4b⟩⟩
  rcases hn.lt_or_eq with hp | hz
  · refine lexAny_of_view F wL (wFr x) j0lbRim5 ({3, 4, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 5, 6} : Finset (Fin 9))
      [(1, 0, .neg), (3, 0, .pos), (4, 0, .zero), (8, 0, .pos), (5, 0, .neg), (6, 0, .neg), (7, 0, .pos),
        (2, 0, .neg), (0, 0, .neg)]
      ⟨w_f1 F, w_f3 F, f4, w_f8 F, w_f5 F h4, g1 hp,
        w_f7 F hc h3 hd hal (by rw [mul_comm]; exact hx7), j0lb_f2 F hRA hd hx2, j0lb_f0 F hx0⟩
      [] trivial [(4, true)] ?_ [[(5, 3)], [(0, 5)], [(6, 0)], [(2, 3)]]
      ⟨lt 5 3 l53, lt 0 5 l05, l60, lt 2 3 l23⟩ (by decide)
    exact hlex4
  · refine lexAny_of_view F wL (wFr x) j0lbRim5 ({3, 4, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 5, 6} : Finset (Fin 9))
      [(1, 0, .neg), (3, 0, .pos), (4, 0, .zero), (8, 0, .pos), (5, 0, .neg), (6, 0, .zero), (6, 1, .zero),
        (7, 0, .pos), (2, 0, .neg), (0, 0, .neg)]
      ⟨w_f1 F, w_f3 F, f4, w_f8 F, w_f5 F h4, g2 hz.symm, g4,
        w_f7 F hc h3 hd hal (by rw [mul_comm]; exact hx7), j0lb_f2 F hRA hd hx2, j0lb_f0 F hx0⟩
      [] trivial [(4, true), (6, false)] ?_ [[(5, 3)], [(0, 5)], [(6, 0)], [(2, 3)]]
      ⟨lt 5 3 l53, lt 0 5 l05, l60, lt 2 3 l23⟩ (by decide)
    refine ⟨hlex4, ?_⟩
    show LexPos3 (-⟪F.N 6, wV1 x⟫) (-⟪F.N 6, x 0 - x 4⟫) (-⟪F.N 6, x 4 - x 3⟫)
    exact Or.inr ⟨by rw [g2 hz.symm]; simp, Or.inr ⟨by rw [g4]; simp, by linarith⟩⟩

theorem j0ld_W_case2 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4)
    (hs1 : s < 1) (ht1 : t = 1)
    (hx0 : 0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x)
    (hx2 : a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x)
    (hx7 : vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1))
    (hn : a131nC6 x s t < 0) (hm : (s + t - 1) < vmAl x + vmGa x) : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := by linarith
  have hRA' := hRA
  obtain ⟨h1, h2, h3⟩ := hRA'
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have hal := vm_alpha_pos F hc h3 hd
  obtain ⟨l60, hd52, -, -, -⟩ := j0lb_lex F hRA hd ht0 hm0 hs1
  obtain ⟨-, -, g3, -⟩ := j0ld_f6_t1 F hRA hd hm0 ht1
  have l25 : LexLt3 (lexZ F wL (wFr x) 2) (lexZ F wL (wFr x) 5) := by
    show LexLt3 (⟪x 2, wV1 x⟫, ⟪x 2, x 0 - x 4⟫, ⟪x 2, x 4 - x 3⟫) (⟪x 5, wV1 x⟫, ⟪x 5, x 0 - x 4⟫, ⟪x 5, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    have : 0 < t * (⟪x 5, wV1 x⟫ - ⟪x 2, wV1 x⟫) := by rw [hd52]; subst ht1; linarith
    have := (mul_pos_iff_of_pos_left ht0).1 this
    linarith
  have f4 := w_f4 F
  have f4b : 0 < ⟪F.N 4, x 4 - x 3⟫ := by
    have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    rw [F.inner_sub, F.zero 4 4 (by decide)]; linarith
  have f4a : ⟪F.N 4, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; ring
  refine lexAny_of_view F wL (wFr x) wRim ({3, 4, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 5} : Finset (Fin 9))
    [(1, 0, .neg), (3, 0, .pos), (4, 0, .zero), (8, 0, .pos), (5, 0, .neg), (6, 0, .pos), (7, 0, .pos),
      (2, 0, .neg), (0, 0, .neg)]
    ⟨w_f1 F, w_f3 F, f4, w_f8 F, w_f5 F h4, g3 hn,
      w_f7 F hc h3 hd hal (by rw [mul_comm]; exact hx7), j0lb_f2 F hRA hd hx2, j0lb_f0 F hx0⟩
    [] trivial [(4, true)] ?_ [[(6, 0)], [(2, 5)]] ⟨l60, l25⟩ (by decide)
  show LexPos3 ⟪F.N 4, wV1 x⟫ ⟪F.N 4, x 0 - x 4⟫ ⟪F.N 4, x 4 - x 3⟫
  exact Or.inr ⟨f4, Or.inr ⟨f4a, f4b⟩⟩

/-- W extended to `t = 1` (`s < 1`): `x > max(x0, x2, x7)`, and `n_{C,6} >= 0` or `alpha_2 + gamma_2 > m`. -/
theorem a132_W_t1 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hs1 : s < 1) (ht1 : t = 1) (hbg : 1 < vmBe x + vmGa x)
    (hx0 : 0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x)
    (hx2 : a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x)
    (hx7 : vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1))
    (hm : 0 ≤ a131nC6 x s t ∨ (s + t - 1) < vmAl x + vmGa x) : Gen.LexAny F := by
  by_cases hn : 0 ≤ a131nC6 x s t
  · exact j0ld_W_case1 F hRA hd ht0 hst h4 hs1 ht1 hx0 hx2 hx7 hn
  · rcases hm with h | h
    · exact absurd h hn
    · exact j0ld_W_case2 F hRA hd ht0 hst h4 hs1 ht1 hx0 hx2 hx7 (not_le.1 hn) h

set_option maxHeartbeats 4000000 in
theorem j0ld_vfacets (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hm : 0 < s + t - 1)
    (hf2 : vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s < 0)
    (hc0 : (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4))
    (hb1 : oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4))
    (ha5 : oblX0 x 4 * vmB x < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)))
    (hf6 : -a131nC6 x s t * vmB x < vmC x * (s + t - 1) * vmGa x) :
    ⟪F.N 0, j0lbV x⟫ < 0 ∧ ⟪F.N 1, j0lbV x⟫ < 0 ∧ ⟪F.N 2, j0lbV x⟫ < 0 ∧ ⟪F.N 3, j0lbV x⟫ < 0 ∧
    ⟪F.N 4, j0lbV x⟫ < 0 ∧ ⟪F.N 5, j0lbV x⟫ < 0 ∧ 0 < ⟪F.N 6, j0lbV x⟫ ∧ 0 < ⟪F.N 7, j0lbV x⟫ ∧
    ⟪F.N 8, j0lbV x⟫ = 0 := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hga := vm_gamma_pos F hc h3 hd
  have ha4 := vm_a4_pos F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- f0
    have g : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
    have c4 : F.f 0 (x 4) = oblX6 x 4 * F.f 0 (x 6) := by
      have e := fac_eval F 0 4
      rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e; rw [e]; ring
    have c5 : F.f 0 (x 5) = oblX6 x 5 * F.f 0 (x 6) := by
      have e := fac_eval F 0 5
      rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e; rw [e]; ring
    have e5 := w_e5 F hd 0
    rw [F.zero 0 0 (by decide), c4, c5] at e5
    apply j0lb_vneg F
    have hbr : 0 < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) + vmB x * (1 - oblX6 x 4) := by nlinarith
    have eq : vmC x * (F.f 0 (x 3) - F.f 0 (x 4)) + vmB x * (F.f 0 (x 6) - F.f 0 (x 4)) =
        F.f 0 (x 6) * (vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) + vmB x * (1 - oblX6 x 4)) := by
      have hB' : F.f 0 (x 3) - F.f 0 (x 4) = F.f 0 (x 6) * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) := by
        rw [c4]; linear_combination (-1) * e5
      rw [c4] at *
      linear_combination vmC x * hB'
    rw [eq]; exact mul_neg_of_neg_of_pos g hbr
  · -- f1
    have g : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
    have c4 : F.f 1 (x 4) = oblX2 x 4 * F.f 1 (x 2) := by
      have e := fac_eval F 1 4
      rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e; rw [e]; ring
    have c5 : F.f 1 (x 5) = oblX2 x 5 * F.f 1 (x 2) := by
      have e := fac_eval F 1 5
      rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e; rw [e]; ring
    have e5 := w_e5 F hd 1
    rw [F.zero 1 0 (by decide), c4, c5] at e5
    apply j0lb_vneg F
    have hbr : 0 < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) - vmB x * oblX2 x 4 := by nlinarith
    have hB' : F.f 1 (x 3) - F.f 1 (x 4) = F.f 1 (x 2) * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) := by
      rw [c4]; linear_combination (-1) * e5
    have eq : vmC x * (F.f 1 (x 3) - F.f 1 (x 4)) + vmB x * (F.f 1 (x 6) - F.f 1 (x 4)) =
        F.f 1 (x 2) * (vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) - vmB x * oblX2 x 4) := by
      rw [F.zero 1 6 (by decide), c4] at *
      linear_combination vmC x * hB'
    rw [eq]; exact mul_neg_of_neg_of_pos g hbr
  · -- f2
    have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
    have e5 := w_e5 F hd 2
    have e2 := w_e2 F hc h3 hd 2
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide)] at e5
    rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at e2
    apply j0lb_vneg F
    have hP : 0 < -F.f 2 (x 4) := neg_pos.2 f4
    have hB' : F.f 2 (x 3) - F.f 2 (x 4) = (1 - s) * (-F.f 2 (x 4)) := by linarith
    have hh : vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) = (-F.f 2 (x 4)) * a131nC2 x s := by
      unfold a131nC2
      linear_combination (-1) * e2 - vmBe x * hB'
    have key : vmGa x * (vmC x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmB x * (F.f 2 (x 6) - F.f 2 (x 4))) =
        (-F.f 2 (x 4)) * (vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s) := by
      linear_combination vmC x * vmGa x * hB' + vmB x * hh
    have : vmGa x * (vmC x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmB x * (F.f 2 (x 6) - F.f 2 (x 4))) < 0 := by
      rw [key]
      exact mul_neg_of_pos_of_neg hP hf2
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hga.le hn]
  · -- f3
    have g : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
    apply j0lb_vneg F
    rw [F.zero 3 3 (by decide), F.zero 3 4 (by decide)]
    nlinarith [mul_pos hB (neg_pos.2 g)]
  · -- f4
    have g : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    apply j0lb_vneg F
    rw [F.zero 4 6 (by decide), F.zero 4 4 (by decide)]
    nlinarith [mul_pos hC (neg_pos.2 g)]
  · -- f5
    have g : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    have c4 : F.f 5 (x 4) = oblX0 x 4 * F.f 5 (x 0) := by
      have e := fac_eval F 5 4
      rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e; rw [e]; ring
    have c5 : F.f 5 (x 5) = oblX0 x 5 * F.f 5 (x 0) := by
      have e := fac_eval F 5 5
      rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e; rw [e]; ring
    have e5 := w_e5 F hd 5
    rw [c4, c5] at e5
    apply j0lb_vneg F
    have hbr : 0 < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) - vmB x * oblX0 x 4 := by nlinarith
    have hB' : F.f 5 (x 3) - F.f 5 (x 4) =
        F.f 5 (x 0) * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) := by
      rw [c4]; linear_combination (-1) * e5
    have eq : vmC x * (F.f 5 (x 3) - F.f 5 (x 4)) + vmB x * (F.f 5 (x 6) - F.f 5 (x 4)) =
        F.f 5 (x 0) * (vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) - vmB x * oblX0 x 4) := by
      rw [F.zero 5 6 (by decide), c4] at *
      linear_combination vmC x * hB'
    rw [eq]; exact mul_neg_of_neg_of_pos g hbr
  · -- f6
    have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
    have e5 := w_e5 F hd 6
    have e2 := w_e2 F hc h3 hd 6
    rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
    rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
    apply j0lb_vpos F
    have hP : 0 < -F.f 6 (x 4) := neg_pos.2 f4
    have hn := j0lb_f6nC (P := -F.f 6 (x 4)) (α := vmAl x) (β := vmBe x) (γ := vmGa x) (s := s) (t := t)
      (nA := F.f 6 (x 0) - F.f 6 (x 4)) (nC := F.f 6 (x 6) - F.f 6 (x 4))
      (by linear_combination e5) (by linear_combination e2)
    have hmg : 0 < (s + t - 1) * vmGa x := mul_pos hm hga
    have key : (s + t - 1) * vmGa x * (vmC x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmB x * (F.f 6 (x 6) - F.f 6 (x 4))) =
        (-F.f 6 (x 4)) * (vmC x * ((s + t - 1) * vmGa x) +
          vmB x * ((s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x)) := by
      rw [F.zero 6 3 (by decide)]
      linear_combination vmB x * hn
    have hbr : 0 < vmC x * ((s + t - 1) * vmGa x) + vmB x * ((s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x) := by
      have h6' := hf6; unfold a131nC6 at h6'; linarith
    have : 0 < (s + t - 1) * vmGa x * (vmC x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmB x * (F.f 6 (x 6) - F.f 6 (x 4))) := by
      rw [key]; exact mul_pos hP hbr
    exact (mul_pos_iff_of_pos_left hmg).1 this
  · -- f7
    have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
    apply j0lb_vpos F
    rw [F.zero 7 3 (by decide), F.zero 7 6 (by decide)]
    nlinarith [mul_pos hB (neg_pos.2 f4), mul_pos hC (neg_pos.2 f4)]
  · -- f8
    have e := j0lb_vpair F 8
    rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e
    have : ⟪F.N 8, j0lbV x⟫ * (vmB x * vmC x) = 0 := by rw [e]; ring
    exact (mul_eq_zero.1 this).resolve_right (mul_pos hB hC).ne'


theorem j0ld_bg (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (ht1 : t ≤ 1) : 1 < vmBe x + vmGa x := by
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  have hal := vm_alpha_pos F hc h3 hd
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have f5 : F.f 7 (x 5) < 0 := F.neg 7 5 (by decide)
  have e2 := w_e2 F hc h3 hd 7
  have e5 := w_e5 F hd 7
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e2
  rw [F.zero 7 3 (by decide)] at e5
  have hm : 0 < s + t - 1 := by linarith
  have hnA : F.f 7 (x 0) - F.f 7 (x 4) < 0 := by
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hm.le hn, mul_nonneg (sub_nonneg.2 ht1) (neg_pos.2 f4).le, mul_nonneg (sub_nonneg.2 ht1) (neg_pos.2 f4).le,
      mul_nonneg ht0.le (neg_pos.2 f5).le]
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg hal.le (neg_nonneg.2 hnA.le), mul_pos hal (neg_pos.2 hnA)]

noncomputable def j0ldFr (x : Fin 7 → ℝ³) : Fin 3 → ℝ³ := ![j0lbV x, 0, 0]
def j0ldL : Fin 3 → Lev := ![.free, .pair 0 4, .pair 3 4]

theorem j0ld_vlex (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (ht1 : t ≤ 1) :
    LexLt3 (lexZ F j0ldL (j0ldFr x) 6) (lexZ F j0ldL (j0ldFr x) 3) ∧
    LexLt3 (lexZ F j0ldL (j0ldFr x) 3) (lexZ F j0ldL (j0ldFr x) 5) ∧
    LexLt3 (lexZ F j0ldL (j0ldFr x) 6) (lexZ F j0ldL (j0ldFr x) 2) := by
  have hbg := j0ld_bg F hRA hd hs ht0 hst ht1
  obtain ⟨h1, h2, h3⟩ := hRA
  have hc : K0Ch64 x := ⟨h1, h2⟩
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hd
  have hga := vm_gamma_pos F hc h3 hd
  have hm : 0 < s + t - 1 := by linarith
  have hBB : ⟪x 3 - x 4, x 3 - x 4⟫ = vmB x := rfl
  have hC' : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x := rfl
  have hA' : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBA : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h3
  have v3 : ⟪x 3 - x 4, j0lbV x⟫ = 1 := by
    unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hBB, hBC]; field_simp; ring
  have v6 : ⟪x 6 - x 4, j0lbV x⟫ = 1 := by
    unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hCB, hC']; field_simp; ring
  have v2 : ⟪x 2 - x 4, j0lbV x⟫ = vmBe x + vmGa x := by
    unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have e1 : ⟪x 2 - x 4, x 3 - x 4⟫ = vmBe x * vmB x := by unfold vmBe; field_simp
    have e2 : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by unfold vmGa; field_simp
    rw [e1, e2]; field_simp
  have v0 : ⟪x 0 - x 4, j0lbV x⟫ = 0 := by
    unfold j0lbV; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h3, hAC]; ring
  have v5 : t * ⟪x 5 - x 4, j0lbV x⟫ = 1 := by
    have e := congrArg (fun w => ⟪w, j0lbV x⟫) (w_t5 hd)
    simp only [inner_add_left, real_inner_smul_left] at e
    rw [v3, v0] at e; linarith
  have a5 : t * ⟪x 5 - x 4, x 0 - x 4⟫ = (s + t - 1) * vmA x := by
    have e := congrArg (fun w => ⟪w, x 0 - x 4⟫) (w_t5 hd)
    simp only [inner_add_left, real_inner_smul_left] at e
    rw [hBA, hA'] at e; linarith
  have a3 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := hBA
  have d36 : ⟪x 3, j0lbV x⟫ - ⟪x 6, j0lbV x⟫ = 0 := by
    rw [← inner_sub_left, show x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) by abel, inner_sub_left, v3, v6]; ring
  have a36 : ⟪x 3, x 0 - x 4⟫ - ⟪x 6, x 0 - x 4⟫ = 0 := by
    rw [← inner_sub_left, show x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) by abel, inner_sub_left, hBA, hCA]; ring
  have b36 : 0 < ⟪x 3, x 3 - x 4⟫ - ⟪x 6, x 3 - x 4⟫ := by
    rw [← inner_sub_left, show x 3 - x 6 = (x 3 - x 4) - (x 6 - x 4) by abel, inner_sub_left, hBB, hCB]
    linarith
  have d35 : ⟪x 5, j0lbV x⟫ - ⟪x 3, j0lbV x⟫ = ⟪x 5 - x 4, j0lbV x⟫ - ⟪x 3 - x 4, j0lbV x⟫ := by
    rw [← inner_sub_left, ← inner_sub_left, show x 5 - x 3 = (x 5 - x 4) - (x 3 - x 4) by abel]
  have d26 : ⟪x 2, j0lbV x⟫ - ⟪x 6, j0lbV x⟫ = ⟪x 2 - x 4, j0lbV x⟫ - ⟪x 6 - x 4, j0lbV x⟫ := by
    rw [← inner_sub_left, ← inner_sub_left, show x 2 - x 6 = (x 2 - x 4) - (x 6 - x 4) by abel]
  refine ⟨?_, ?_, ?_⟩
  · show LexLt3 (⟪x 6, j0lbV x⟫, ⟪x 6, x 0 - x 4⟫, ⟪x 6, x 3 - x 4⟫) (⟪x 3, j0lbV x⟫, ⟪x 3, x 0 - x 4⟫, ⟪x 3, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    exact ⟨d36, Or.inr ⟨a36, b36⟩⟩
  · show LexLt3 (⟪x 3, j0lbV x⟫, ⟪x 3, x 0 - x 4⟫, ⟪x 3, x 3 - x 4⟫) (⟪x 5, j0lbV x⟫, ⟪x 5, x 0 - x 4⟫, ⟪x 5, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    rcases ht1.lt_or_eq with h | h
    · left
      rw [d35, v3]
      nlinarith
    · right
      have hv : ⟪x 5 - x 4, j0lbV x⟫ = 1 := by subst h; linarith
      refine ⟨by rw [d35, v3, hv]; ring, Or.inl ?_⟩
      have : 0 < t * (⟪x 5, x 0 - x 4⟫ - ⟪x 3, x 0 - x 4⟫) := by
        have e : ⟪x 5, x 0 - x 4⟫ - ⟪x 3, x 0 - x 4⟫ = ⟪x 5 - x 4, x 0 - x 4⟫ - ⟪x 3 - x 4, x 0 - x 4⟫ := by
          rw [← inner_sub_left, ← inner_sub_left, show x 5 - x 3 = (x 5 - x 4) - (x 3 - x 4) by abel]
        rw [e, mul_sub, a5, a3]; nlinarith [mul_pos hm hA]
      exact (mul_pos_iff_of_pos_left ht0).1 this
  · show LexLt3 (⟪x 6, j0lbV x⟫, ⟪x 6, x 0 - x 4⟫, ⟪x 6, x 3 - x 4⟫) (⟪x 2, j0lbV x⟫, ⟪x 2, x 0 - x 4⟫, ⟪x 2, x 3 - x 4⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    rw [d26, v2, v6]; linarith


theorem j0ld_VBCp_core (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (ht1 : t ≤ 1)
    (hc0 : (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4))
    (hb1 : oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4))
    (ha5 : oblX0 x 4 * vmB x < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)))
    (hf6 : -a131nC6 x s t * vmB x < vmC x * (s + t - 1) * vmGa x)
    (hf2 : vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s < 0) : Gen.LexAny F := by
  have hm0 : 0 < s + t - 1 := by linarith
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ :=
    j0ld_vfacets F hRA hd ht0 hm0 hf2 hc0 hb1 ha5 hf6
  obtain ⟨l63, l35, l62⟩ := j0ld_vlex F hRA hd hs ht0 hst ht1
  refine lexAny_of_view F j0ldL (j0ldFr x) j0lbRimV ({6, 7} : Finset (Fin 9))
    ({0, 1, 2, 3, 4, 5, 8} : Finset (Fin 9))
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .neg), (3, 0, .neg), (4, 0, .neg), (5, 0, .neg), (6, 0, .pos),
      (7, 0, .pos), (8, 0, .zero)]
    ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ [] trivial [] trivial [[(6, 3)], [(3, 5)], [(6, 2)]]
    ⟨l63, l35, l62⟩ (by decide)

/-- WEAKENED V_BC^+ extended to `t <= 1`: the first disjunct of `h2` is split so that the tie `s = 1`, `n_{C,2} = 0`
(facet 2 edge-on, lex-up at the second level, so the cycle changes to `0 2 6 3 5`, which is not unimodal) is excluded. -/
theorem a132_VBCp_ext_w (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (ht1 : t ≤ 1)
    (hc0 : (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4))
    (hb1 : oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4))
    (ha5 : oblX0 x 4 * vmB x < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)))
    (hf6 : -a131nC6 x s t * vmB x < vmC x * (s + t - 1) * vmGa x)
    (h2 : (1 < s ∧ a131nC2 x s ≤ 0) ∨ (1 ≤ s ∧ a131nC2 x s < 0) ∨
      (s < 1 ∧ a131nC2 x s < 0 ∧ vmC x * (1 - s) * vmGa x < -a131nC2 x s * vmB x)) : Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hga : 0 < vmGa x := by
    obtain ⟨h1, h2', h3⟩ := hRA
    exact vm_gamma_pos F ⟨h1, h2'⟩ h3 hd
  refine j0ld_VBCp_core F hRA hd hs ht0 hst ht1 hc0 hb1 ha5 hf6 ?_
  rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c⟩
  · nlinarith [mul_pos hC hga, mul_pos (mul_pos hC hga) (sub_pos.2 a), mul_nonneg hB.le (neg_nonneg.2 b)]
  · nlinarith [mul_nonneg (mul_pos hC hga).le (sub_nonneg.2 a), mul_pos hB (neg_pos.2 b)]
  · nlinarith [mul_pos hB hB]


local macro "ips " I:term : tactic => `(tactic| simp only [JIp.ip0A $I, JIp.ip0B $I, JIp.ip0C $I, JIp.ip2A $I,
  JIp.ip2B $I, JIp.ip2C $I, JIp.ip3A $I, JIp.ip3B $I, JIp.ip3C $I, JIp.ip4A $I, JIp.ip4B $I, JIp.ip4C $I,
  JIp.ip5A $I, JIp.ip5B $I, JIp.ip5C $I, JIp.ip6A $I, JIp.ip6B $I, JIp.ip6C $I])

theorem j0ld_lex4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (I : JIp x s t) (hA : 0 < vmA x)
    (hC : 0 < vmC x) (hal : 0 < vmAl x) (hga : 0 < vmGa x) (ht0 : 0 < t) (hm : 0 < s + t - 1) :
    LexLt3 (lexZ F lacL (lacFr x) 6) (lexZ F lacL (lacFr x) 0) ∧
    LexLt3 (lexZ F lacL (lacFr x) 3) (lexZ F lacL (lacFr x) 6) ∧
    LexLt3 (lexZ F lacL (lacFr x) 3) (lexZ F lacL (lacFr x) 2) ∧
    LexLt3 (lexZ F lacL (lacFr x) 3) (lexZ F lacL (lacFr x) 5) := by
  obtain ⟨z0, z3, z4, z5, z6⟩ := lac_z I hA hC ht0
  have z2 := lac_z2 (x := x)
  have hmt : 0 < (s + t - 1) / t := div_pos hm ht0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lac_lt, z0, z6]; ips I; exact Or.inr ⟨by ring, Or.inr ⟨by ring, by linarith⟩⟩
  · rw [lac_lt, z3, z6]; ips I; left; linarith
  · rw [lac_lt, z3, z2]; left; linarith
  · rw [lac_lt, z3, z5]; left; linarith

theorem j0ld_lf2U (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h : 0 < vmGa x * vmC x + vmA x * a131nC2 x s) :
    LexPos3 ⟪F.N 2, lacU x⟫ ⟪F.N 2, x 3 - x 4⟫ ⟪F.N 2, x 0 - x 4⟫ := by
  have hga := vm_gamma_pos F hc hRA hd
  have g4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have hphi := lac_phi2 F hc hRA hd
  left
  refine lac_pos F ?_
  by_contra hn
  nlinarith [mul_pos (neg_pos.2 g4) h, mul_nonneg hga.le (neg_nonneg.2 (not_lt.1 hn))]

theorem j0ld_z1w (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hb : oblX2 x 4 ≤ s * oblX2 x 4 + t * oblX2 x 5) : 1 ≤ ⟪x 1 - x 4, lacU x⟫ := by
  rw [lac_ipu]
  have e : F.f 1 (x 1) - F.f 1 (x 4) = a131Al1 x * (F.f 1 (x 0) - F.f 1 (x 4)) +
      a131Be1 x * (F.f 1 (x 3) - F.f 1 (x 4)) + a131Ga1 x * (F.f 1 (x 6) - F.f 1 (x 4)) :=
    vm_expand F hc hRA hd 1 1
  rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
  have g4 : F.f 1 (x 4) < 0 := F.neg 1 4 (by decide)
  have g2 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  have c4 : F.f 1 (x 4) = oblX2 x 4 * F.f 1 (x 2) := by
    have e := fac_eval F 1 4
    rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e; rw [e]; ring
  have c5 : F.f 1 (x 5) = oblX2 x 5 * F.f 1 (x 2) := by
    have e := fac_eval F 1 5
    rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e; rw [e]; ring
  have e5 := w_e5 F hd 1
  rw [F.zero 1 0 (by decide), c4, c5] at e5
  have hB' : F.f 1 (x 3) - F.f 1 (x 4) = F.f 1 (x 2) * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) := by
    rw [c4]; linear_combination (-1) * e5
  have nB : F.f 1 (x 3) - F.f 1 (x 4) ≤ 0 := by
    rw [hB']; nlinarith [mul_nonneg (neg_pos.2 g2).le (sub_nonneg.2 hb)]
  have hbp := lac_b1pos F hc hRA hd
  by_contra hn
  have hn' : a131Al1 x + a131Ga1 x < 1 := not_le.1 hn
  nlinarith [mul_pos (neg_pos.2 g4) (sub_pos.2 hn'), mul_nonneg hbp.le (neg_nonneg.2 nB)]

theorem j0ld_lex01w (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (I : JIp x s t) (hA : 0 < vmA x) (hB : 0 < vmB x) (hC : 0 < vmC x)
    (hF : 0 < a131Be1 x) (ht0 : 0 < t) (h : 1 ≤ ⟪x 1 - x 4, lacU x⟫) :
    LexLt3 (lexZ F lacL (lacFr x) 0) (lexZ F lacL (lacFr x) 1) := by
  obtain ⟨z0, -⟩ := lac_z I hA hC ht0
  rw [lac_lt, z0]
  have hBA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hRA
  have e1 : ⟪x 1 - x 4, x 3 - x 4⟫ = a131Be1 x * vmB x := by unfold a131Be1; field_simp
  have : 0 < ⟪x 1 - x 4, x 3 - x 4⟫ - ⟪x 0 - x 4, x 3 - x 4⟫ := by
    rw [hBA, e1]; nlinarith [mul_pos hF hB]
  rcases h.lt_or_eq with h | h
  · left; linarith
  · exact Or.inr ⟨by linarith, Or.inl this⟩

theorem j0ld_lac_core (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4)
    (hx7 : vmC x * (vmBe x + vmGa x - 1) < vmAl x * vmA x)
    (hS2 : vmGa x * vmC x + vmA x * a131nC2 x s < 0)
    (h6D : (t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t < 0)
    (hf : 0 < oblX6 x 4 * vmC x + (oblX6 x 4 - 1) * vmA x ∨ oblX2 x 4 ≤ s * oblX2 x 4 + t * oblX2 x 5) :
    Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA' hd
  have hga := vm_gamma_pos F hc hRA' hd
  have I := j0la_ip F hc hRA' hd ht0
  have hm : 0 < s + t - 1 := by linarith
  obtain ⟨l60, l36, l32, -⟩ := j0ld_lex4 F I hA hC hal hga ht0 hm
  have f1 := lac_f1 F
  have f3 := lac_f3 F
  have f4 := lac_f4 F
  have f5 := lac_f5 F h4
  have f7 := lac_f7 F hc hRA' hd hx7
  have f8 := lac_f8 F
  obtain ⟨-, l6D⟩ := lac_lf6 F hc hRA' hd hm
  have l6 := l6D h6D
  have l2 := lac_lf2D F hc hRA' hd (Or.inl hS2)
  have g6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have g4 : F.f 0 (x 4) < 0 := F.neg 0 4 (by decide)
  have hphi := lac_phi0 F
  have hup : ∀ (_ : LexPos3 ⟪F.N 0, lacU x⟫ ⟪F.N 0, x 3 - x 4⟫ ⟪F.N 0, x 0 - x 4⟫), Gen.LexAny F := fun l0 =>
    lexAny_of_view F lacL (lacFr x) lacR3
          ({0, 1, 5, 7} : Finset (Fin 9)) ({2, 3, 4, 6, 8} : Finset (Fin 9))
          [(1, 0, SignType.pos), (3, 0, SignType.neg), (5, 0, SignType.pos), (7, 0, SignType.pos),
            (8, 0, SignType.neg), (4, 0, SignType.zero)] ⟨f1, f3, f5, f7, f8, f4⟩ [] trivial
          [(0, true), (2, false), (6, false)] ⟨l0, l2, l6⟩
          [[(3, 6)], [(6, 0)], [(3, 2)]] ⟨l36, l60, l32⟩ (by decide)
  have hR1 : ∀ (_ : LexPos3 (-⟪F.N 0, lacU x⟫) (-⟪F.N 0, x 3 - x 4⟫) (-⟪F.N 0, x 0 - x 4⟫)),
      oblX2 x 4 ≤ s * oblX2 x 4 + t * oblX2 x 5 → Gen.LexAny F := fun l0 hb => by
    have l01 := j0ld_lex01w F hc hRA' I hA hB hC (lac_b1pos F hc hRA' hd) ht0 (j0ld_z1w F hc hRA' hd hb)
    exact lexAny_of_view F lacL (lacFr x) lacR1
        ({1, 5, 7} : Finset (Fin 9)) ({0, 2, 3, 4, 6, 8} : Finset (Fin 9))
        [(1, 0, SignType.pos), (3, 0, SignType.neg), (5, 0, SignType.pos), (7, 0, SignType.pos),
          (8, 0, SignType.neg), (4, 0, SignType.zero)] ⟨f1, f3, f5, f7, f8, f4⟩ [] trivial
        [(0, false), (2, false), (6, false)] ⟨l0, l2, l6⟩
        [[(3, 6)], [(6, 0)], [(3, 2)], [(0, 1), (2, 1)]] ⟨l36, l60, l32, Or.inl l01⟩ (by decide)
  have hv : oblX6 x 4 * (vmA x + vmC x) - vmA x = oblX6 x 4 * vmC x + (oblX6 x 4 - 1) * vmA x := by ring
  rcases lt_trichotomy (oblX6 x 4 * (vmA x + vmC x) - vmA x) 0 with h | h | h
  · have hb : oblX2 x 4 ≤ s * oblX2 x 4 + t * oblX2 x 5 := by
      rcases hf with h' | h'
      · exact absurd h' (by rw [← hv]; exact not_lt.2 h.le)
      · exact h'
    refine hR1 (Or.inl ?_) hb
    have : ⟪F.N 0, lacU x⟫ < 0 := lac_neg F (N := F.N 0) (by rw [hphi]; nlinarith)
    linarith
  · have hU0 : ⟪F.N 0, lacU x⟫ = 0 := lac_zero F (by rw [hphi, h]; ring)
    have hA0 : 0 < ⟪F.N 0, x 0 - x 4⟫ := by rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith
    rcases lt_trichotomy ⟪F.N 0, x 3 - x 4⟫ 0 with hb | hb | hb
    · have hf' : oblX2 x 4 ≤ s * oblX2 x 4 + t * oblX2 x 5 := by
        rcases hf with h' | h'
        · exact absurd h' (by rw [← hv, h]; exact lt_irrefl _)
        · exact h'
      exact hR1 (Or.inr ⟨by rw [hU0]; ring, Or.inl (by linarith)⟩) hf'
    · exact hup (Or.inr ⟨hU0, Or.inr ⟨hb, hA0⟩⟩)
    · exact hup (Or.inr ⟨hU0, Or.inl hb⟩)
  · exact hup (lac_lf0U F h)

/-- L_AC Subcase A extended to `s < 1`. -/
theorem a132_LAC_A (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hs1 : s < 1)
    (hn6 : a131nC6 x s t < 0) (hn2 : a131nC2 x s < 0) (hx2 : vmC x * vmGa x < -a131nC2 x s * vmA x)
    (hx6 : 1 < t → vmC x * ((t - 1) * vmGa x) < -a131nC6 x s t * vmA x)
    (hx7 : vmC x * (vmBe x + vmGa x - 1) < vmAl x * vmA x) (hag : 1 ≤ vmAl x + vmGa x)
    (hf : 0 < oblX6 x 4 * vmC x + (oblX6 x 4 - 1) * vmA x ∨ oblX2 x 4 ≤ s * oblX2 x 4 + t * oblX2 x 5) : Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hga : 0 < vmGa x := by
    obtain ⟨h1, h2', h3⟩ := hRA
    exact vm_gamma_pos F ⟨h1, h2'⟩ h3 hd
  refine j0ld_lac_core F hRA hd ht0 hst h4 hx7 (by nlinarith) ?_ hf
  by_cases ht : 1 < t
  · have := hx6 ht; nlinarith
  · push Not at ht
    nlinarith [mul_nonneg (sub_nonneg.2 ht) (mul_pos hga hC).le, mul_pos hA (neg_pos.2 hn6)]

/-- L_AC Subcase C extended to `s < 1`. -/
theorem a132_LAC_C (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hs1 : s < 1) (ht1 : 1 < t)
    (hn6 : a131nC6 x s t < 0) (hbg : 1 < vmBe x + vmGa x)
    (hx0 : 0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x)
    (hx2 : a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x)
    (hx6 : -a131nC6 x s t * vmA x < (t - 1) * vmGa x * vmC x)
    (hx7 : vmC x * (vmBe x + vmGa x - 1) < vmAl x * vmA x) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA' hd
  have hga := vm_gamma_pos F hc hRA' hd
  have I := j0la_ip F hc hRA' hd ht0
  have hm : 0 < s + t - 1 := by linarith
  obtain ⟨l60, l36, -, l35⟩ := j0ld_lex4 F I hA hC hal hga ht0 hm
  have f1 := lac_f1 F
  have f3 := lac_f3 F
  have f4 := lac_f4 F
  have f5 := lac_f5 F h4
  have f7 := lac_f7 F hc hRA' hd hx7
  have f8 := lac_f8 F
  obtain ⟨l6U, -⟩ := lac_lf6 F hc hRA' hd hm
  have l6 := l6U (by nlinarith)
  have l0 := lac_lf0U F (by nlinarith [hx0.2])
  have h2 : 0 < vmGa x * vmC x + vmA x * a131nC2 x s := by
    by_cases hn : a131nC2 x s < 0
    · have := hx2 hn; nlinarith
    · nlinarith [mul_pos hga hC, mul_nonneg hA.le (not_lt.1 hn)]
  have l2 := j0ld_lf2U F hc hRA' hd h2
  exact lexAny_of_view F lacL (lacFr x) lacR6
          ({0, 1, 2, 5, 6, 7} : Finset (Fin 9)) ({3, 4, 8} : Finset (Fin 9))
          [(1, 0, SignType.pos), (3, 0, SignType.neg), (5, 0, SignType.pos), (7, 0, SignType.pos),
            (8, 0, SignType.neg), (4, 0, SignType.zero)] ⟨f1, f3, f5, f7, f8, f4⟩ [] trivial
          [(0, true), (2, true), (6, true)] ⟨l0, l2, l6⟩
          [[(3, 6)], [(3, 5)], [(6, 0)]] ⟨l36, l35, l60⟩ (by decide)

end Minimality.T24.OSpec
