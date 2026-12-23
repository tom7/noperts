module

public import Minimality.SilS0XA

/-!
# Type29.TwoMask: abstract algebraic core of Astra A163 sec. 1f (two-mask Stage G)
-/

@[expose] public section

set_option autoImplicit true
set_option linter.unusedVariables false
open scoped RealInnerProductSpace

namespace Minimality
namespace H29TM

/-- The 4-cycle depth function of a list `[a0,a1,a2,a3]` on `ZMod 4`. -/
def tmZ4 (a0 a1 a2 a3 : ℝ) : ZMod 4 → ℝ := fun i => [a0, a1, a2, a3].getD i.val 0

/-- RobUni on a 4-cycle: exactly two weak-alternating-quadruple patterns. -/
theorem robUni4_iff (a0 a1 a2 a3 : ℝ) :
    H21.RobUni (tmZ4 a0 a1 a2 a3) ↔
      ¬ (a1 ≤ a0 ∧ a1 ≤ a2 ∧ a3 ≤ a0 ∧ a3 ≤ a2) ∧
      ¬ (a2 ≤ a1 ∧ a2 ≤ a3 ∧ a0 ≤ a1 ∧ a0 ≤ a3) := by
  constructor
  · intro h
    refine ⟨fun hh => h 0 1 2 3 (by omega) (by omega) (by omega) (by omega) ?_,
      fun hh => h 1 1 2 3 (by omega) (by omega) (by omega) (by omega) ?_⟩
    · exact hh
    · exact hh
  · rintro ⟨h1, h2⟩ B b c d hb hbc hcd hd ⟨e1, e2, e3, e4⟩
    have hb1 : b = 1 := by omega
    have hc2 : c = 2 := by omega
    have hd3 : d = 3 := by omega
    subst hb1 hc2 hd3
    generalize B = B at e1 e2 e3 e4
    fin_cases B
    · exact h1 ⟨e1, e2, e3, e4⟩
    · exact h2 ⟨e1, e2, e3, e4⟩
    · exact h1 ⟨e4, e3, e2, e1⟩
    · exact h2 ⟨e4, e3, e2, e1⟩

/-- **Core lemma (Astra A163 sec. 1f)**: the 4-cycle `[⟪O,V⟫, 0, ⟪X,V⟫, ⟪L,V⟫]` is `RobUni`
whenever `⟪X,V⟫ > 0`. -/
theorem core_robUni {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X O L U B4 V : E) (r R b A0 A1 A2 : ℝ)
    (hV : V = r • U + R • B4) (hr : 0 < r) (hR : 0 < R) (hV0 : V ≠ 0)
    (hrel : -b • V = A0 • X + A1 • O - A2 • L)
    (hb : 0 < b) (hA0 : 0 < A0) (hA1 : 0 < A1) (hA2 : 0 < A2) (hA2' : A2 < A0 + A1)
    (hX : 0 < ⟪X, V⟫) :
    H21.RobUni (tmZ4 ⟪O, V⟫ 0 ⟪X, V⟫ ⟪L, V⟫) := by
  rw [robUni4_iff]
  have key : -b * ⟪V, V⟫ = A0 * ⟪X, V⟫ + A1 * ⟪O, V⟫ - A2 * ⟪L, V⟫ := by
    have := congrArg (fun w => ⟪w, V⟫) hrel
    simpa [inner_sub_left, inner_add_left, inner_smul_left] using this
  have hpos : 0 < ⟪V, V⟫ := real_inner_self_pos.2 hV0
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    -- here ⟪X,V⟫ ≤ 0 ... actually the pattern 0 ≤ O, X (valleys at 0 and L)
    -- a1=0 ≤ a0=O, 0 ≤ a2=X, a3=L ≤ O, L ≤ X
    rcases le_total 0 ⟪L, V⟫ with hL | hL
    · nlinarith [mul_nonneg hA0.le (sub_nonneg.2 h4), mul_nonneg hA1.le (sub_nonneg.2 h3),
        mul_nonneg (sub_nonneg.2 hA2'.le) hL]
    · nlinarith [mul_nonneg hA0.le h2, mul_nonneg hA1.le h1, mul_nonneg hA2.le (neg_nonneg.2 hL)]
  · intro ⟨h1, h2, h3, h4⟩
    exact absurd h1 (not_le.2 hX)

/-- Sign lemma (12): `⟪B4, X⟫ > 0` for `X = ((t-1) B4 - t B5)/S`. -/
theorem sign12 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B4 B5 X : E) (t S : ℝ) (hX : X = (1 / S) • ((t - 1) • B4 - t • B5))
    (ht : 1 < t) (hS : 0 < S) (hB : ⟪B4, B5⟫ ≤ 0) (h0 : B4 ≠ 0) : 0 < ⟪B4, X⟫ := by
  subst hX
  have hp : 0 < ⟪B4, B4⟫ := real_inner_self_pos.2 h0
  rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right]
  have : 0 < (t - 1) * ⟪B4, B4⟫ - t * ⟪B4, B5⟫ := by
    nlinarith [mul_pos (sub_pos.2 ht) hp, mul_nonneg (by linarith : (0:ℝ) ≤ t) (neg_nonneg.2 hB)]
  exact mul_pos (by positivity) this

/-- Cell I, abstract. Mask `[d2,d3,d6,d4]` fails RobUni at seg14; `d4 > d6` (from sign12);
the pattern "3,4 weakly high" gives `⟪U,X⟫ ≥ 0` (hypothesis hU); then `⟪V,X⟫ > 0` and the
core lemma contradicts failure of RobUni at linCH. -/
theorem cellI {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X O L U B4 V : E) (r R b A0 A1 A2 d2 d3 d6 d4 : ℝ)
    (hV : V = r • U + R • B4) (hr : 0 < r) (hR : 0 < R) (hV0 : V ≠ 0)
    (hrel : -b • V = A0 • X + A1 • O - A2 • L)
    (hb : 0 < b) (hA0 : 0 < A0) (hA1 : 0 < A1) (hA2 : 0 < A2) (hA2' : A2 < A0 + A1)
    (hB4X : 0 < ⟪B4, X⟫) (hd : d6 < d4)
    (hU : d2 ≤ d3 ∧ d2 ≤ d4 ∧ d6 ≤ d3 ∧ d6 ≤ d4 → 0 ≤ ⟪U, X⟫)
    (hfail1 : ¬ H21.RobUni (tmZ4 d2 d3 d6 d4)) :
    H21.RobUni (tmZ4 ⟪O, V⟫ 0 ⟪X, V⟫ ⟪L, V⟫) := by
  apply core_robUni X O L U B4 V r R b A0 A1 A2 hV hr hR hV0 hrel hb hA0 hA1 hA2 hA2'
  rw [robUni4_iff] at hfail1
  have hP2 : d2 ≤ d3 ∧ d2 ≤ d4 ∧ d6 ≤ d3 ∧ d6 ≤ d4 := by
    by_contra hn
    apply hfail1
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, c, d⟩; exact absurd d (not_le.2 hd)
    · intro ⟨a, b, c, d⟩; exact hn ⟨c, d, a, b⟩
  have hUX := hU hP2
  rw [hV, inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm U X,
    real_inner_comm B4 X]
  nlinarith [mul_nonneg hr.le hUX, mul_pos hR hB4X]

end H29TM
end Minimality
