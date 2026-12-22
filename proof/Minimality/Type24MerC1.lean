module

public import Minimality.FaceChordFac
public import Minimality.Sym24Transport
public import Minimality.SlideDS
public import Minimality.RimFromSigns
public import Minimality.Q45Signs

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.Mer

/-- The meridian view `u_{S->T}` of the face circle of facet `T` towards facet `S`:
the component of `F.N S` orthogonal to `F.N T` (times `⟪F.N T, F.N T⟫`).
`⟪F.N T, mer F S T⟫ = 0`, and `⟪x i - x j, mer F S T⟫ =
  ⟪F.N T, F.N T⟫ * (F.f S (x i) - F.f S (x j)) - ⟪F.N T, F.N S⟫ * (F.f T (x i) - F.f T (x j))`. -/
noncomputable def mer {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (S T : Fin 9) : ℝ³ :=
  ⟪F.N T, F.N T⟫ • F.N S - ⟪F.N T, F.N S⟫ • F.N T

/-! ### Generic meridian & 5-rim helpers -/

private theorem inner_facet_mer {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (S T : Fin 9) :
    ⟪F.N T, mer F S T⟫ = 0 := by
  simp only [mer, PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

private theorem inner_source_mer_eq_normSq_cross {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (S T : Fin 9) :
    ⟪F.N S, mer F S T⟫ = ⟪cross (F.N T) (F.N S), cross (F.N T) (F.N S)⟫ := by
  simp only [mer, cross, PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

private theorem mer_eq_cross_cross {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (S T : Fin 9) :
    mer F S T = cross (cross (F.N T) (F.N S)) (F.N T) := by
  ext j
  fin_cases j <;> (simp only [mer, cross, PiLp.inner_apply, Fin.sum_univ_three]; simp; ring)

private theorem inner_cross_mer {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (S T : Fin 9) :
    ⟪cross (F.N T) (F.N S), mer F S T⟫ = 0 := by
  rw [mer_eq_cross_cross, real_inner_comm]
  exact inner_cross_left _ _

private theorem inner_mer_self_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (S T : Fin 9) :
    ⟪mer F S T, mer F S T⟫ =
      ⟪F.N T, F.N T⟫ * ⟪cross (F.N T) (F.N S), cross (F.N T) (F.N S)⟫ := by
  simp only [mer, cross, PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

/-- Generic 5-rim sign chaining: given 5 edges with non-zero multipliers `σ : ZMod 5 → ℝ` on
vertex sets `off : ZMod 5 → Finset (Fin N)` such that `r (i + 2) ∈ off i` and `r i ∈ off (i + 1)`
for `i = 0, 1, 2, 3`, a single `ρ = σ 0` works simultaneously for all 5 edges on `off i`. -/
private theorem rim5_chain {N : ℕ} {x : Fin N → ℝ³} (r : ZMod 5 → Fin N) (u : ℝ³)
    (off : ZMod 5 → Finset (Fin N))
    (h_edge : ∀ i : ZMod 5, ∃ σ : ℝ, σ ≠ 0 ∧ ∀ y ∈ off i,
      0 < σ * det3 (x (r (i + 1)) - x (r i)) (x y - x (r i)) u)
    (h_fwd : ∀ i : ZMod 5, i ≠ 4 → r (i + 2) ∈ off i)
    (h_bwd : ∀ i : ZMod 5, i ≠ 4 → r i ∈ off (i + 1)) :
    ∃ ρ : ℝ, ρ ≠ 0 ∧ ∀ i : ZMod 5, ∀ y ∈ off i,
      0 < ρ * det3 (x (r (i + 1)) - x (r i)) (x y - x (r i)) u := by
  choose σ hσ_ne hσ using h_edge
  have link : ∀ i : ZMod 5, i ≠ 4 → 0 < σ i * σ (i + 1) := fun i hi => by
    have h1 := hσ i (r (i + 2)) (h_fwd i hi)
    have h2 := hσ (i + 1) (r i) (h_bwd i hi)
    have hcyc : det3 (x (r (i + 1)) - x (r i)) (x (r (i + 2)) - x (r i)) u =
        det3 (x (r (i + 2)) - x (r (i + 1))) (x (r i) - x (r (i + 1))) u := by
      simpa [add_assoc] using det3_cycle_triangle (x (r i)) (x (r (i + 1))) (x (r (i + 2))) u
    rw [hcyc] at h1
    rw [show i + 1 + 1 = i + 2 by ring] at h2
    exact sign_prod h1 h2
  have h01 : 0 < σ 0 * σ 1 := link 0 (by decide)
  have h02 : 0 < σ 0 * σ 2 := sign_transfer h01 (link 1 (by decide))
  have h03 : 0 < σ 0 * σ 3 := sign_transfer h02 (link 2 (by decide))
  have h04 : 0 < σ 0 * σ 4 := sign_transfer h03 (link 3 (by decide))
  refine ⟨σ 0, hσ_ne 0, fun i y hy => ?_⟩
  fin_cases i
  · exact hσ 0 y hy
  · exact sign_transfer h01 (hσ 1 y hy)
  · exact sign_transfer h02 (hσ 2 y hy)
  · exact sign_transfer h03 (hσ 3 y hy)
  · exact sign_transfer h04 (hσ 4 y hy)

end Minimality.T24.Mer
