module

public import Minimality.GenQuad
public import Minimality.Sym24Transport
public import Minimality.Type24SAT.Geo.Top
public import Minimality.EdgeViewLink
public import Minimality.CircleH

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.E1Endpoint

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.LexCell Minimality.T24.Sym

def cH_s2_star : ZMod 4 → Fin 7 := ![0, 4, 3, 2]

/-- A 4-cycle is `RobUni` iff neither opposite pair weakly dominates the other. -/
theorem robUni_four_of_pairs {z : ZMod 4 → ℝ}
    (hA : ¬ (z 1 ≤ z 0 ∧ z 1 ≤ z 2 ∧ z 3 ≤ z 0 ∧ z 3 ≤ z 2))
    (hB : ¬ (z 0 ≤ z 1 ∧ z 0 ≤ z 3 ∧ z 2 ≤ z 1 ∧ z 2 ≤ z 3)) :
    RobUni z := by
  intro B b c d hb hbc hcd hd h
  have hb1 : (b : ZMod 4) = 1 := by rw [show b = 1 by omega]; rfl
  have hc2 : (c : ZMod 4) = 2 := by rw [show c = 2 by omega]; rfl
  have hd3 : (d : ZMod 4) = 3 := by rw [show d = 3 by omega]; rfl
  simp only [hb1, hc2, hd3] at h
  have hB' : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 := by
    rcases B with ⟨n, hn⟩
    interval_cases n
    · left; rfl
    · right; left; rfl
    · right; right; left; rfl
    · right; right; right; rfl
  rcases hB' with rfl | rfl | rfl | rfl
  · simp only [show (0 : ZMod 4) + 1 = 1 from rfl, show (0 : ZMod 4) + 2 = 2 from rfl, show (0 : ZMod 4) + 3 = 3 from rfl] at h
    exact hA ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · simp only [show (1 : ZMod 4) + 1 = 2 from rfl, show (1 : ZMod 4) + 2 = 3 from rfl, show (1 : ZMod 4) + 3 = 0 from rfl] at h
    exact hB ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
  · simp only [show (2 : ZMod 4) + 1 = 3 from rfl, show (2 : ZMod 4) + 2 = 0 from rfl, show (2 : ZMod 4) + 3 = 1 from rfl] at h
    exact hA ⟨h.2.2.2, h.2.2.1, h.2.1, h.1⟩
  · simp only [show (3 : ZMod 4) + 1 = 0 from rfl, show (3 : ZMod 4) + 2 = 1 from rfl, show (3 : ZMod 4) + 3 = 2 from rfl] at h
    exact hB ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

private theorem cH_s2_star_inj' : Function.Injective cH_s2_star := by decide
private theorem cH_s2_star_cyc' :
    S0xCycUD s0x_S24 cH_s2_star {0, 1, 4, 5, 7, 8} {2, 3, 6} := by decide +kernel

private theorem n7_tilt_pos' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 7, x 2 - x 1⟫ := by
  rw [F.inner_sub, F.zero 7 2 (by decide), zero_sub, neg_pos]
  exact F.neg 7 1 (by decide)

private theorem n8_d1_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 8, x 6 - x 2⟫ := by
  rw [F.inner_sub, F.zero 8 6 (by decide), zero_sub, neg_pos]
  exact F.neg 8 2 (by decide)

private theorem n2_d1_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 2, x 6 - x 2⟫ < 0 := by
  rw [F.inner_sub, F.zero 2 2 (by decide), sub_zero]
  exact F.neg 2 6 (by decide)

/-- **Pair-1 endpoint lemma (A466, `LexPos3` form on `b = x 6 - x 3, d1 = x 6 - x 2, d2 = x 2 - x 1`).**
With `N0 . b > 0`, `N2` lexicographically negative on `(b, d1, d2)`, and `z3 < z2 < min(z4, z0)` at `b`,
yields `Minimality.Gen.LexAny F` on the 4-rim `0-4-3-2`. -/
theorem lexAny_of_e1_endpoint_lex {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < ⟪F.N 0, x 6 - x 3⟫)
    (h2 : LexPos3 (-⟪F.N 2, x 6 - x 3⟫) (-⟪F.N 2, x 6 - x 2⟫) (-⟪F.N 2, x 2 - x 1⟫))
    (hA : ¬ (⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 3, x 6 - x 3⟫ ∧
             ⟪x 2, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ ≤ ⟪x 3, x 6 - x 3⟫))
    (hB : ¬ (⟪x 0, x 6 - x 3⟫ ≤ ⟪x 4, x 6 - x 3⟫ ∧ ⟪x 0, x 6 - x 3⟫ ≤ ⟪x 2, x 6 - x 3⟫ ∧
             ⟪x 3, x 6 - x 3⟫ ≤ ⟪x 4, x 6 - x 3⟫ ∧ ⟪x 3, x 6 - x 3⟫ ≤ ⟪x 2, x 6 - x 3⟫)) :
    Minimality.Gen.LexAny F := by
  set b := x 6 - x 3
  set d1 := x 6 - x 2
  set d2 := x 2 - x 1
  have h1 : 0 < ⟪F.N 1, b⟫ := by
    rw [F.inner_sub, F.zero 1 6 (by decide), zero_sub, neg_pos]; exact F.neg 1 3 (by decide)
  have h4 : 0 < ⟪F.N 4, b⟫ := by
    rw [F.inner_sub, F.zero 4 6 (by decide), zero_sub, neg_pos]; exact F.neg 4 3 (by decide)
  have h5 : 0 < ⟪F.N 5, b⟫ := by
    rw [F.inner_sub, F.zero 5 6 (by decide), zero_sub, neg_pos]; exact F.neg 5 3 (by decide)
  have h7b : ⟪F.N 7, b⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 6 (by decide), F.zero 7 3 (by decide), sub_self]
  have h7d1 : ⟪F.N 7, d1⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 6 (by decide), F.zero 7 2 (by decide), sub_self]
  have h8b : ⟪F.N 8, b⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 6 (by decide), F.zero 8 3 (by decide), sub_self]
  have h3 : ⟪F.N 3, b⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide), sub_zero]; exact F.neg 3 6 (by decide)
  have h6 : ⟪F.N 6, b⟫ < 0 := by
    rw [F.inner_sub, F.zero 6 3 (by decide), sub_zero]; exact F.neg 6 6 (by decide)
  have hU : RobUni (fun i => ⟪x (cH_s2_star i), b⟫) :=
    robUni_four_of_pairs (by simpa [cH_s2_star] using hA) (by simpa [cH_s2_star] using hB)
  have hULex : RobUniLex (fun i => (⟪x (cH_s2_star i), b⟫, ⟪x (cH_s2_star i), d1⟫, ⟪x (cH_s2_star i), d2⟫)) := by
    intro B b' c d hb hbc hcd hd
    have hr := hU B b' c d hb hbc hcd hd
    simp only [LexLt3, LexPos3, sub_pos]
    by_contra hn
    simp only [not_or] at hn
    exact hr ⟨not_lt.mp hn.1.1, not_lt.mp hn.2.1.1, not_lt.mp hn.2.2.1.1, not_lt.mp hn.2.2.2.1⟩
  refine ⟨4, inferInstance, cH_s2_star, {0, 1, 4, 5, 7, 8}, {2, 3, 6}, b, d1, d2,
    by norm_num, cH_s2_star_inj', cH_s2_star_cyc', ?_, ?_, hULex⟩
  · intro t htU
    fin_cases t <;> simp at htU ⊢
    · exact Or.inl h0
    · exact Or.inl h1
    · exact Or.inl h4
    · exact Or.inl h5
    · exact Or.inr ⟨h7b, Or.inr ⟨h7d1, n7_tilt_pos' F⟩⟩
    · exact Or.inr ⟨h8b, Or.inl (n8_d1_pos F)⟩
  · intro t htD
    fin_cases t <;> simp at htD ⊢
    · exact h2
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)

/-- **Pair-1 endpoint lemma (A466, `N2.b ≤ 0` form).**
Since `⟪F.N 2, x 6 - x 2⟫ < 0` holds automatically from `S0xFac`, `⟪F.N 2, x 6 - x 3⟫ ≤ 0` suffices. -/
theorem lexAny_of_e1_endpoint {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < ⟪F.N 0, x 6 - x 3⟫)
    (h2 : ⟪F.N 2, x 6 - x 3⟫ ≤ 0)
    (hA : ¬ (⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 3, x 6 - x 3⟫ ∧
             ⟪x 2, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ ≤ ⟪x 3, x 6 - x 3⟫))
    (hB : ¬ (⟪x 0, x 6 - x 3⟫ ≤ ⟪x 4, x 6 - x 3⟫ ∧ ⟪x 0, x 6 - x 3⟫ ≤ ⟪x 2, x 6 - x 3⟫ ∧
             ⟪x 3, x 6 - x 3⟫ ≤ ⟪x 4, x 6 - x 3⟫ ∧ ⟪x 3, x 6 - x 3⟫ ≤ ⟪x 2, x 6 - x 3⟫)) :
    Minimality.Gen.LexAny F := by
  refine lexAny_of_e1_endpoint_lex F h0 ?_ hA hB
  rcases lt_or_eq_of_le h2 with hlt | heq
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, Or.inl (by linarith [n2_d1_neg F])⟩

/-- **E1 endpoint lemma, `pi24` mirror (4-rim `0-5-3-6` at `b' = x 2 - x 3`).** -/
theorem lexAny_of_e1_endpoint_mirror {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h1 : 0 < ⟪F.N 1, x 2 - x 3⟫)
    (h4 : ⟪F.N 4, x 2 - x 3⟫ ≤ 0)
    (hA : ¬ (⟪x 5, x 2 - x 3⟫ ≤ ⟪x 0, x 2 - x 3⟫ ∧ ⟪x 5, x 2 - x 3⟫ ≤ ⟪x 3, x 2 - x 3⟫ ∧
             ⟪x 6, x 2 - x 3⟫ ≤ ⟪x 0, x 2 - x 3⟫ ∧ ⟪x 6, x 2 - x 3⟫ ≤ ⟪x 3, x 2 - x 3⟫))
    (hB : ¬ (⟪x 0, x 2 - x 3⟫ ≤ ⟪x 5, x 2 - x 3⟫ ∧ ⟪x 0, x 2 - x 3⟫ ≤ ⟪x 6, x 2 - x 3⟫ ∧
             ⟪x 3, x 2 - x 3⟫ ≤ ⟪x 5, x 2 - x 3⟫ ∧ ⟪x 3, x 2 - x 3⟫ ≤ ⟪x 6, x 2 - x 3⟫)) :
    Minimality.Gen.LexAny F := by
  refine lexAny_sym F (lexAny_of_e1_endpoint (sym24 F) ?_ ?_ ?_ ?_)
  · simpa [sym24, pi24, show sig24 0 = 1 from rfl] using h1
  · simpa [sym24, pi24, show sig24 2 = 4 from rfl] using h4
  · simpa [pi24] using hA
  · simpa [pi24] using hB


end Minimality.E1Endpoint

