module

public import Minimality.Type24KenobiEdgeView

/-!
# Type24TieFighterCovector

Project TIE Fighter (OB1-DUAL-VIEW.md, OB1-DUAL-LEVEL.md): covector (dual) views.  splitAny_of_covectorView is splitAny_of_edgeView with the three lex view vectors given as linear functionals phi_i (views u_i = Riesz representatives): the depth rows become phi_i (x_j - x_cc) and the facet signs phi_i (N t).  For the dual view w = G^-1 n of the frame, phi is a fixed covector and the depth rows are metric-free.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Filter
open Minimality.T24.A8
open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.Sym

namespace Minimality.T24.TieFighter

/-- Covector view: depth of `x_v` at the view `phi` is `phi (x_v)`; the view vectors are the Riesz
representatives of the functionals. -/
theorem splitAny_of_covectorView {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (φ1 φ2 φ3 : StrongDual ℝ ℝ³)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (c : ZMod k → Fin 7) (hc : Function.Injective c)
    (pat : Fin 9 → Bool) (hcyc : S0xCycOK s0x_S24 c pat)
    (hfac : ∀ t : Fin 9,
      LexPos3 (if pat t then φ1 (F.N t) else -φ1 (F.N t))
              (if pat t then φ2 (F.N t) else -φ2 (F.N t))
              (if pat t then φ3 (F.N t) else -φ3 (F.N t)))
    (a cc : ZMod k) (hca : cc ≠ a) (hca1 : cc ≠ a + 1) (σ : ℝ)
    (hrows : ∀ i : ZMod k, i ≠ a → ∀ j : ZMod k, (j = i ∨ j = i + 1) → j ≠ cc →
      ∃ s : ℝ,
        LexPos3 (s * φ1 (x (c j) - x (c cc))) (s * φ2 (x (c j) - x (c cc)))
                (s * φ3 (x (c j) - x (c cc))) ∧
        LexPos3 (σ * s * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a))
                  ((InnerProductSpace.toDual ℝ ℝ³).symm φ1))
                (σ * s * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a))
                  ((InnerProductSpace.toDual ℝ ℝ³).symm φ2))
                (σ * s * det3 (x (c (i + 1)) - x (c i)) (x (c (a + 1)) - x (c a))
                  ((InnerProductSpace.toDual ℝ ℝ³).symm φ3))) :
    Gen.SplitAny F := by
  have key : ∀ (φ : StrongDual ℝ ℝ³) (d : ℝ³),
      ⟪d, (InnerProductSpace.toDual ℝ ℝ³).symm φ⟫ = φ d := by
    intro φ d
    rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
  refine splitAny24_of_lex3' F hk c hc pat hcyc
    ((InnerProductSpace.toDual ℝ ℝ³).symm φ1) ((InnerProductSpace.toDual ℝ ℝ³).symm φ2)
    ((InnerProductSpace.toDual ℝ ℝ³).symm φ3) ?_ a cc hca hca1 σ ?_
  · intro t
    simpa only [key] using hfac t
  · intro i hi j hj hjc
    obtain ⟨s, h1, h2⟩ := hrows i hi j hj hjc
    exact ⟨s, by simpa only [key] using h1, h2⟩

end Minimality.T24.TieFighter

#print axioms Minimality.T24.TieFighter.splitAny_of_covectorView
