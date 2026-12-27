module

public import Minimality.GenQuad
public import Minimality.Sym24Transport
public import Minimality.E1Endpoint
public import Minimality.Type24SAT.Facets24
public import Minimality.EdgeViewLink

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.E9Lex

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.LexCell Minimality.T24.Sym
open Minimality.E1Endpoint

def e9_cyc : ZMod 4 → Fin 7 := ![0, 6, 2, 5]

private theorem e9_cyc_inj : Function.Injective e9_cyc := by decide
private theorem e9_cyc_ud :
    S0xCycUD s0x_S24 e9_cyc {3, 4, 6, 7, 8} {0, 1, 2, 5} := by decide +kernel

/-- **E9 (A472), 4-rim `0-6-2-5`**, base view `b = (x3 - x6) + t (x3 - x2)` on facet circle 236
with `t > 0` and facet 016 edge-on (`N1 . b = 0`); tilts `d1 = x3 - x6`, `d2 = x2 - x0`.
Facets 3, 5, 6, 8 signs are automatic; 0, 2, 4 are hypotheses. -/
theorem lexAny_of_e9 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) (ht : 0 < t)
    (b : ℝ³) (hb : b = (x 3 - x 6) + t • (x 3 - x 2))
    (h1 : ⟪F.N 1, b⟫ = 0)
    (h0 : ⟪F.N 0, b⟫ < 0) (h2 : ⟪F.N 2, b⟫ < 0) (h4 : 0 < ⟪F.N 4, b⟫)
    (hA : ¬ (⟪x 6, b⟫ ≤ ⟪x 0, b⟫ ∧ ⟪x 6, b⟫ ≤ ⟪x 2, b⟫ ∧
             ⟪x 5, b⟫ ≤ ⟪x 0, b⟫ ∧ ⟪x 5, b⟫ ≤ ⟪x 2, b⟫))
    (hB : ¬ (⟪x 0, b⟫ ≤ ⟪x 6, b⟫ ∧ ⟪x 0, b⟫ ≤ ⟪x 5, b⟫ ∧
             ⟪x 2, b⟫ ≤ ⟪x 6, b⟫ ∧ ⟪x 2, b⟫ ≤ ⟪x 5, b⟫)) :
    Minimality.Gen.LexAny F := by
  have e : ∀ i, ⟪F.N i, b⟫ = (F.f i (x 3) - F.f i (x 6)) + t * (F.f i (x 3) - F.f i (x 2)) := by
    intro i; rw [hb, inner_add_right, inner_smul_right, F.inner_sub, F.inner_sub]
  have h7b : ⟪F.N 7, b⟫ = 0 := by
    rw [e, F.zero 7 3 (by decide), F.zero 7 6 (by decide), F.zero 7 2 (by decide)]; ring
  have h7d1 : ⟪F.N 7, x 3 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 6 (by decide), sub_self]
  have h7d2 : 0 < ⟪F.N 7, x 2 - x 0⟫ := by
    rw [F.inner_sub, F.zero 7 2 (by decide), zero_sub, neg_pos]; exact F.neg 7 0 (by decide)
  have h1d1 : ⟪F.N 1, x 3 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 6 (by decide), sub_zero]; exact F.neg 1 3 (by decide)
  have h3 : 0 < ⟪F.N 3, b⟫ := by
    have a := F.neg 3 6 (by decide); have c := F.neg 3 2 (by decide)
    rw [e, F.zero 3 3 (by decide)]; nlinarith only [ht, a, c]
  have h5 : ⟪F.N 5, b⟫ < 0 := by
    have a := F.neg 5 3 (by decide)
    rw [e, F.zero 5 6 (by decide), F.zero 5 2 (by decide)]; nlinarith only [ht, a]
  have h6 : 0 < ⟪F.N 6, b⟫ := by
    have a := F.neg 6 6 (by decide)
    rw [e, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]; linarith only [a]
  have h8 : 0 < ⟪F.N 8, b⟫ := by
    have a := F.neg 8 2 (by decide)
    rw [e, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]; nlinarith only [ht, a]
  have hU : RobUni (fun i => ⟪x (e9_cyc i), b⟫) :=
    robUni_four_of_pairs (by simpa [e9_cyc] using hA) (by simpa [e9_cyc] using hB)
  have hULex : RobUniLex (fun i => (⟪x (e9_cyc i), b⟫, ⟪x (e9_cyc i), x 3 - x 6⟫,
      ⟪x (e9_cyc i), x 2 - x 0⟫)) := by
    intro B b' c d hb hbc hcd hd
    have hr := hU B b' c d hb hbc hcd hd
    simp only [LexLt3, LexPos3, sub_pos]
    by_contra hn
    simp only [not_or] at hn
    exact hr ⟨not_lt.mp hn.1.1, not_lt.mp hn.2.1.1, not_lt.mp hn.2.2.1.1, not_lt.mp hn.2.2.2.1⟩
  refine ⟨4, inferInstance, e9_cyc, {3, 4, 6, 7, 8}, {0, 1, 2, 5}, b, x 3 - x 6, x 2 - x 0,
    by norm_num, e9_cyc_inj, e9_cyc_ud, ?_, ?_, hULex⟩
  · intro s hs
    fin_cases s <;> simp at hs ⊢
    · exact Or.inl h3
    · exact Or.inl h4
    · exact Or.inl h6
    · exact Or.inr ⟨h7b, Or.inr ⟨h7d1, h7d2⟩⟩
    · exact Or.inl h8
  · intro s hs
    fin_cases s <;> simp at hs ⊢
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)

/-- **E9' (pi24 mirror)**, 4-rim `0-2-6-4`, base `b = (x3 - x2) + t (x3 - x6)`, facet 0 edge-on;
facet roles: 1,0 / 2,4 / 6,8 swapped. -/
theorem lexAny_of_e9_mirror {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) (ht : 0 < t)
    (b : ℝ³) (hb : b = (x 3 - x 2) + t • (x 3 - x 6))
    (h1 : ⟪F.N 0, b⟫ = 0)
    (h0 : ⟪F.N 1, b⟫ < 0) (h2 : ⟪F.N 4, b⟫ < 0) (h4 : 0 < ⟪F.N 2, b⟫)
    (hA : ¬ (⟪x 2, b⟫ ≤ ⟪x 0, b⟫ ∧ ⟪x 2, b⟫ ≤ ⟪x 6, b⟫ ∧
             ⟪x 4, b⟫ ≤ ⟪x 0, b⟫ ∧ ⟪x 4, b⟫ ≤ ⟪x 6, b⟫))
    (hB : ¬ (⟪x 0, b⟫ ≤ ⟪x 2, b⟫ ∧ ⟪x 0, b⟫ ≤ ⟪x 4, b⟫ ∧
             ⟪x 6, b⟫ ≤ ⟪x 2, b⟫ ∧ ⟪x 6, b⟫ ≤ ⟪x 4, b⟫)) :
    Minimality.Gen.LexAny F := by
  refine lexAny_sym F (lexAny_of_e9 (sym24 F) t ht b ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simpa [pi24] using hb
  · simpa [sym24, show sig24 1 = 0 from rfl] using h1
  · simpa [sym24, show sig24 0 = 1 from rfl] using h0
  · simpa [sym24, show sig24 2 = 4 from rfl] using h2
  · simpa [sym24, show sig24 4 = 2 from rfl] using h4
  · simpa [pi24] using hA
  · simpa [pi24] using hB

end Minimality.E9Lex
