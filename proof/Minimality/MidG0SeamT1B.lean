module

public import Minimality.MidG0SeamT1
public import Minimality.Type24SAT.K24.ParR2
public import Minimality.Type24SAT.K24.ParBox

@[expose] public section

set_option autoImplicit false

namespace Minimality.MidG0SeamT1B

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
    Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly
    Minimality.MidG0SeamT1

section
variable {x : Fin 7 → ℝ³}

/-- Orientation signs: with the `orientC` sign `ε`: `D2 > 0`, `D3 < 0`, `Q < 0` (scaled by `ε`). -/
theorem sgn_dets (F : S0xFac 9 s0x_S24 x) : ∃ ε : ℝ,
    0 < ε * det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0) ∧
    ε * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) < 0 ∧
    ε * det3 (x 4 - x 0) (x 5 - x 0) (x 2 - x 0) < 0 := by
  obtain ⟨ε, hε⟩ := orientC F
  have adj := adj24 F 2 3 0 5 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ε hε
  have bC := brk_id24 F 2 0 5 2 6 (by decide) (by decide) (by decide)
  have bD := brk_id24 F 3 0 5 4 6 (by decide) (by decide) (by decide)
  have bD2 := brk_id24 F 3 0 5 4 2 (by decide) (by decide) (by decide)
  have fC := off24 F 2 0 6 (by decide) (by decide)
  have fD := off24 F 3 0 6 (by decide) (by decide)
  have fD2 := off24 F 3 0 2 (by decide) (by decide)
  have nC := nn24 F 2
  have nD := nn24 F 3
  have sw1 : det3 (x 5 - x 0) (x 2 - x 0) (x 6 - x 0) = -det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have sw2 : det3 (x 5 - x 0) (x 4 - x 0) (x 6 - x 0) = -det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have sw5 : det3 (x 5 - x 0) (x 4 - x 0) (x 2 - x 0) = -det3 (x 4 - x 0) (x 5 - x 0) (x 2 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  refine ⟨ε, ?_, ?_, ?_⟩
  · have h1 : 0 < ε * Ar F 2 0 5 2 * ⟪F.N 2, x 0 - x 6⟫ := mul_pos hε fC
    have e : ε * Ar F 2 0 5 2 * ⟪F.N 2, x 0 - x 6⟫ =
        ⟪F.N 2, F.N 2⟫ * (ε * det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0)) := by
      rw [mul_assoc, bC, sw1]; ring
    rw [e] at h1
    exact pos_of_mul_pos_right h1 nC.le
  · have h1 : 0 < (-ε * Ar F 3 0 5 4) * ⟪F.N 3, x 0 - x 6⟫ := mul_pos adj fD
    have e : (-ε * Ar F 3 0 5 4) * ⟪F.N 3, x 0 - x 6⟫ =
        ⟪F.N 3, F.N 3⟫ * (-(ε * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0))) := by
      rw [mul_assoc, bD, sw2]; ring
    rw [e] at h1
    have := pos_of_mul_pos_right h1 nD.le
    linarith
  · have h1 : 0 < (-ε * Ar F 3 0 5 4) * ⟪F.N 3, x 0 - x 2⟫ := mul_pos adj fD2
    have e : (-ε * Ar F 3 0 5 4) * ⟪F.N 3, x 0 - x 2⟫ =
        ⟪F.N 3, F.N 3⟫ * (-(ε * det3 (x 4 - x 0) (x 5 - x 0) (x 2 - x 0))) := by
      rw [mul_assoc, bD2, sw5]; ring
    rw [e] at h1
    have := pos_of_mul_pos_right h1 nD.le
    linarith

section
variable {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)

end

end


/-! ## Case I (q46 <= 0): view (e5, e4, x2 - x3) -/

private theorem lexPos3_or (a b c : ℝ) (hc : 0 < c) : LexPos3 a b c ∨ LexPos3 (-a) (-b) (-c) := by
  rcases lt_trichotomy a 0 with h | h | h
  · exact Or.inr (Or.inl (neg_pos.mpr h))
  · rcases lt_trichotomy b 0 with h2 | h2 | h2
    · exact Or.inr (Or.inr ⟨by rw [h, neg_zero], Or.inl (neg_pos.mpr h2)⟩)
    · exact Or.inl (Or.inr ⟨h, Or.inr ⟨h2, hc⟩⟩)
    · exact Or.inl (Or.inr ⟨h, Or.inl h2⟩)
  · exact Or.inl (Or.inl h)

section
variable {x : Fin 7 → ℝ³}

set_option maxHeartbeats 2000000 in

end

end Minimality.MidG0SeamT1B

namespace Minimality.MidG0SeamT1B

open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.MidAssembly

end Minimality.MidG0SeamT1B
