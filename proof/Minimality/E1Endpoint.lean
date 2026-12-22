module

public import Minimality.GenQuad
public import Minimality.Sym24Transport
public import Minimality.Type24SAT.Geo.Top
public import Minimality.EdgeViewLink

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

end Minimality.E1Endpoint

