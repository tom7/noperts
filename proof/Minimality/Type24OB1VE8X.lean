module

public import Minimality.Type24OB1VE8

/-!
# Type24OB1VE8X

OB1VE8Tail is FALSE (Hydrogen HT10: 7 exact points on the stratum tie z6 = z3 at v3, corner, Z0 = Z4, with every hypothesis and both walls 0536.t4 / t7 E; OB1CloseWallsX x F holds there by Cp.t4 and the 0164 walls). OB1VE8TailX: the same Prop with conclusion OB1CloseWallsX on the V side; ve8_tailX_of_tail, ve8_close_of_partsX, and the frontier ve8_frontier_openOB1X with OB1VE8TailX.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.Fibre236
open Minimality.T24.TwoCone

/-- **[OPEN] `OB1VE8TailX`:** `OB1VE8Tail` with the closer-level conclusion `OB1CloseWallsX` on the V side.
`OB1VE8Tail` itself (`¬ WallE 0536.t4 ∨ ¬ WallE 0536.t7`) is FALSE: 7 exact points (Hydrogen HT10, independent exact check, 12-02;
the stratum tie `z₆ = z₃` at `v₃`, corner `⟪x₃ - x₆, x₄ - x₃⟫ = 0 = ⟪x₃ - x₆, x₄ - x₀⟫`, `Z₀ = Z₄` at `E₀`) satisfy every hypothesis
with both walls `E`; there `OB1CloseWallsX x F` holds by `Cp.t4` and the `0164` walls. -/
def OB1VE8TailX : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∧ OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) → h236 x 4 < h236 x 0 → OB1CloseWallsX x F) ∧
    (OB1ERes x F ∧ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F) →
      h236 (x ∘ Sym.pi24) 4 < h236 (x ∘ Sym.pi24) 0 → OB1CloseWallsX (x ∘ Sym.pi24) (Sym.sym24 F))

theorem ve8_tailX_of_tail (hL : OB1VE8Tail) : OB1VE8TailX := by
  intro x F hC hO hA hA'
  obtain ⟨l1, l2⟩ := hL x F hC hO hA hA'
  exact ⟨fun h hh => ve8_closeX_of_tail F (l1 h hh), fun h hh => ve8_closeX_of_tail _ (l2 h hh)⟩

/-- `ve8_close_of_parts` with `OB1VE8TailX`. -/
theorem ve8_close_of_partsX (hR : OB1VE4Rim) (hT : OB1VE4Tie) (hL : OB1VE8TailX) : OB1VE8Close := by
  intro x F hC hO hA hA'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  have hO' : H24K.SAT.OB1 (x ∘ Sym.pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  obtain ⟨r1, r2⟩ := hR x F hC hO hA hA'
  obtain ⟨t1, t2⟩ := hT x F hC hO hA hA'
  obtain ⟨l1, l2⟩ := hL x F hC hO hA hA'
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hh : h236 x 0 ≤ h236 x 4
    · exact ve8_closeX_of_not_t4 F (ve4_not_wallE_of_pair F hC hO h.2 hh (r1 h) (t1 h))
    · exact l1 h (not_le.mp hh)
  · by_cases hh : h236 (x ∘ Sym.pi24) 0 ≤ h236 (x ∘ Sym.pi24) 4
    · exact ve8_closeX_of_not_t4 _ (ve4_not_wallE_0536t4 (Sym.sym24 F) hC'.1 hh
        (ve4_slope_E F hO h.1.1 h.1.2.1) (r2 h) (t2 h))
    · exact l2 h (not_le.mp hh)

/-- **The OB1 frontier (OB1VE8, closer level):** `ve8_frontier_openOB1` with `OB1VE8TailX` for the false `OB1VE8Tail`. -/
theorem ve8_frontier_openOB1X (hT : OB1UF4TieX) (hW : OB1UTieWR) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hE : OB1EE8Rest) (hS : OB1EE7PSigma) (hR : OB1EE6PMRim) (hLC : OB1VE7LC) (hVT : OB1VE4Tie)
    (hVL : OB1VE8TailX) : OpenOB1 :=
  openOB1_of_ob1CloseX (ob1CloseX_of_openEmptyW (ve8_openEmptyW
    (ob1u2_F4W_of_R (ob1u3_F4R_of f4w_ob1UF4Crown hT)) (ob1u3_tieWW_of_R hW) (ob1u3_minusW_of_B hM1 hM2)
    crw_ob1UCross (ob1EEOpenEmptyW_of_ee5Close (ob1ee5Close_of_ee8 hE hS hR))
    (ve8_close_of_partsX (ve5_rim_of_B2 (ve7_rimB2_of_LC hLC)) hVT hVL)))

end Minimality.T24.Cell
