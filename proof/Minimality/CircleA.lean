module

public import Minimality.Type24OffOB1SpineA5d
public import Minimality.Sym24Transport
public import Minimality.GenRev24

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.CircleA

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.Sym
open Minimality.LexCell Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- Inner product of a facet normal with `b = -(x0-x1) - lam (x2-x1)` as facet values. -/
theorem inner_b (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (lam : ℝ) :
    ⟪F.N t, -(x 0 - x 1) - lam • (x 2 - x 1)⟫
      = -(F.f t (x 0) - F.f t (x 1)) - lam * (F.f t (x 2) - F.f t (x 1)) := by
  rw [inner_sub_right, inner_neg_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

/-- The cycle `0 1 2 3 4`. -/
def cycA : ZMod 5 → Fin 7 := fun i => (![0, 1, 2, 3, 4] : Fin 5 → Fin 7) i

theorem cyc_inj : Function.Injective cycA := by decide

theorem cyc_ud : S0xCycUD s0x_S24 cycA {1, 4, 5, 7, 8} {0, 2, 3, 6} := by decide

/-- **Circle A closer** (general robust form): lex view `(b, x6 - x1, 0)`. -/
theorem lexAny_of_circleA_robUni (F : S0xFac 9 s0x_S24 x) (lam : ℝ) (hlam : 0 < lam)
    (hN4 : 0 < ⟪F.N 4, -(x 0 - x 1) - lam • (x 2 - x 1)⟫)
    (hN7 : 0 < ⟪F.N 7, -(x 0 - x 1) - lam • (x 2 - x 1)⟫)
    (hN8 : 0 < ⟪F.N 8, -(x 0 - x 1) - lam • (x 2 - x 1)⟫)
    (hN3 : ⟪F.N 3, -(x 0 - x 1) - lam • (x 2 - x 1)⟫ < 0)
    (hN6 : ⟪F.N 6, -(x 0 - x 1) - lam • (x 2 - x 1)⟫ < 0)
    (hU : RobUni fun i : ZMod 5 => ⟪x (cycA i), -(x 0 - x 1) - lam • (x 2 - x 1)⟫) :
    Gen.LexAny F := by
  set b : ℝ³ := -(x 0 - x 1) - lam • (x 2 - x 1) with hb
  refine ⟨5, inferInstance, cycA, {1, 4, 5, 7, 8}, {0, 2, 3, 6}, b, x 6 - x 1, 0, by norm_num,
    cyc_inj, cyc_ud, ?_, ?_, robUniLex_of_robUni_fst hU⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    refine Or.inl ?_
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · rw [hb, inner_b, F.zero 1 0 (by decide), F.zero 1 1 (by decide)]
      have := F.neg 1 2 (by decide)
      nlinarith
    · exact hN4
    · rw [hb, inner_b, F.zero 5 1 (by decide), F.zero 5 2 (by decide)]
      have := F.neg 5 0 (by decide)
      nlinarith
    · exact hN7
    · exact hN8
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [hb, inner_b, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
        ring
      · rw [F.inner_sub, F.zero 0 1 (by decide)]
        have := F.neg 0 6 (by decide)
        linarith
    · refine Or.inl ?_
      rw [hb, inner_b, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
      have := F.neg 2 1 (by decide)
      nlinarith
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)

/-- **Circle A closer**, strict unimodality form. -/
theorem lexAny_of_circleA (F : S0xFac 9 s0x_S24 x) (lam : ℝ) (hlam : 0 < lam)
    (hN4 : 0 < ⟪F.N 4, -(x 0 - x 1) - lam • (x 2 - x 1)⟫)
    (hN7 : 0 < ⟪F.N 7, -(x 0 - x 1) - lam • (x 2 - x 1)⟫)
    (hN8 : 0 < ⟪F.N 8, -(x 0 - x 1) - lam • (x 2 - x 1)⟫)
    (hN3 : ⟪F.N 3, -(x 0 - x 1) - lam • (x 2 - x 1)⟫ < 0)
    (hN6 : ⟪F.N 6, -(x 0 - x 1) - lam • (x 2 - x 1)⟫ < 0)
    (hU : StrictUnimodal fun i : ZMod 5 => ⟪x (cycA i), -(x 0 - x 1) - lam • (x 2 - x 1)⟫) :
    Gen.LexAny F :=
  lexAny_of_circleA_robUni F lam hlam hN4 hN7 hN8 hN3 hN6 (GenRev.robUni_of_strictUnimodal hU)

/-- The mirror cycle `0 1 6 3 5`. -/
def cycBm : ZMod 5 → Fin 7 := fun i => (![0, 1, 6, 3, 5] : Fin 5 → Fin 7) i

/-- **Circle B closer** (pi24 mirror; facet 016 circle), robust form.  Mirror facets: 4<->2, 8<->6. -/
theorem lexAny_of_circleB_robUni (F : S0xFac 9 s0x_S24 x) (mu : ℝ) (hmu : 0 < mu)
    (hN2 : 0 < ⟪F.N 2, -(x 0 - x 1) - mu • (x 6 - x 1)⟫)
    (hN7 : 0 < ⟪F.N 7, -(x 0 - x 1) - mu • (x 6 - x 1)⟫)
    (hN6 : 0 < ⟪F.N 6, -(x 0 - x 1) - mu • (x 6 - x 1)⟫)
    (hN3 : ⟪F.N 3, -(x 0 - x 1) - mu • (x 6 - x 1)⟫ < 0)
    (hN8 : ⟪F.N 8, -(x 0 - x 1) - mu • (x 6 - x 1)⟫ < 0)
    (hU : RobUni fun i : ZMod 5 => ⟪x (cycBm i), -(x 0 - x 1) - mu • (x 6 - x 1)⟫) :
    Gen.LexAny F := by
  refine lexAny_sym F (lexAny_of_circleA_robUni (sym24 F) mu hmu ?_ ?_ ?_ ?_ ?_ ?_)
  · simpa [sym24_N, sig24, pi24] using hN2
  · simpa [sym24_N, sig24, pi24] using hN7
  · simpa [sym24_N, sig24, pi24] using hN6
  · simpa [sym24_N, sig24, pi24] using hN3
  · simpa [sym24_N, sig24, pi24] using hN8
  · have e : ∀ i, pi24 (cycA i) = cycBm i := by decide
    have h0 : pi24 0 = 0 := rfl
    have h1 : pi24 1 = 1 := rfl
    have h2 : pi24 2 = 6 := rfl
    simpa only [Function.comp_apply, e, h0, h1, h2] using hU

/-- **Circle B closer**, strict unimodality form. -/
theorem lexAny_of_circleB (F : S0xFac 9 s0x_S24 x) (mu : ℝ) (hmu : 0 < mu)
    (hN2 : 0 < ⟪F.N 2, -(x 0 - x 1) - mu • (x 6 - x 1)⟫)
    (hN7 : 0 < ⟪F.N 7, -(x 0 - x 1) - mu • (x 6 - x 1)⟫)
    (hN6 : 0 < ⟪F.N 6, -(x 0 - x 1) - mu • (x 6 - x 1)⟫)
    (hN3 : ⟪F.N 3, -(x 0 - x 1) - mu • (x 6 - x 1)⟫ < 0)
    (hN8 : ⟪F.N 8, -(x 0 - x 1) - mu • (x 6 - x 1)⟫ < 0)
    (hU : StrictUnimodal fun i : ZMod 5 => ⟪x (cycBm i), -(x 0 - x 1) - mu • (x 6 - x 1)⟫) :
    Gen.LexAny F :=
  lexAny_of_circleB_robUni F mu hmu hN2 hN7 hN6 hN3 hN8 (GenRev.robUni_of_strictUnimodal hU)

end Minimality.CircleA
