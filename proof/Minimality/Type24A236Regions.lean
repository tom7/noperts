module

public import Minimality.M4Type24
public import Minimality.Type24CorePieces2

/-!
# Type24A236Regions: sign-only region lemmas for the wall `A2.t7_32_62` (A2T7LEAN)

nopert229 notes/A2T7-MECHANISM.md (statements A-E, section 2; "Lean status" section).  The wall is
`[E₀, E₁] = [x₃ - x₂, x₆ - x₂]`, the segment point with parameter `l` is `a236Seg x l = (1 - l) E₀ + l E₁`.
The facet forms of the wall are `016, 0345, 046, 346` (`F.N 1, 3, 4, 8`).  Automatic letters (no hypothesis):
`346 > 0` on the whole wall (`a236_N8_seg`), `016 > 0` at `E₁`, `0345 > 0` at `E₀`, `046 > 0` at `E₁`.

Explicit points (frame at `1`, oblique coordinates `a_v, b_v, c_v = oblX0, oblX2, oblX6`):
* `a2u x = (x₀ - x₁) + ω₃ (x₆ - x₁)` (the `016` corner): for `b₃ > 1` it is a positive multiple of the wall point
  with `l = lU = (b₃ - 1) / b₃` (`a236Seg_lU`); `016` vanishes there (`a2u_N1`), `046 > 0` (`a2u_N4`), and
  `Q(a2u) = det24 · (b₃ - b₅)` (`det3_Q_a2u`), so `⟪a236Q, a2u⟫ = det24² (b₃ - b₅)`.
* `a2v3 x F = a236Seg x l3` (the `0345` corner), `l3 = φ₃(E₀) / (φ₃(E₀) - φ₃(E₁))`, in `(0, 1)` iff
  `φ₃(E₁) < 0` (`φ₃(E₀) > 0` is automatic); `φ₃(a2v3) = 0`.
* `a2wQ x = a236Seg x lQ`, `lQ = q₀ / (q₀ - q₁)`, `qᵢ = ⟪a236Q, Eᵢ⟫`: the point of the wall where
  `Q = det(x₅ - x₃, x₁ - x₆, ·)` vanishes; in `(0, 1)` iff `q₀ q₁ < 0`.

Statements (each gives `¬ A236E x F`; on the `π_24` twin apply them to `(x ∘ Sym.pi24, Sym.sym24 F)`; then
`holeLeaf_false_of_not_a236E` closes the hole point):
* `not_a236E_of_A`: `b₃ > 1`, `b₃ > b₅`, `z₀ < z₃`, `z₀ < z₆` at `a2u`, `φ₃(a2u) > 0` (QD0 germ at the `016` corner).
* `not_a236E_of_B`: `b₃ > 1`, `z₀ < z₅`, `z₀ < z₃` at `a2u`, `φ₃(a2u) > 0` (T2C = T53 germ at the `016` corner).
* `not_a236E_of_C`: `φ₃(E₁) < 0`, `z₀ < z₁`, `φ₁ > 0`, `φ₄ > 0` at `a2v3` (Z germ at the `0345` corner).
* `not_a236E_of_D`: `q₀ q₁ < 0`, `φ₁, φ₃, φ₄ > 0`, `z₀ < z₃`, `z₀ < z₆` at `a2wQ` (QD0 germ at `w_Q`).
* Smaller germs: generic `a236Piece_at_u / _v3 / _wQ / _E0 / _E1` and the named census cases.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

namespace Minimality.T24.Cell

variable {x : Fin 7 → ℝ³}

/-! ## The wall segment and the automatic letters -/

/-! ## Germ at a positive multiple of a wall point -/

/-! ## The `016` corner `u = x₀ + ω₃ x₆` (frame at `1`) -/

/-- The wall parameter of the `016` corner: `(b₃ - 1) / b₃`. -/
noncomputable def lU (x : Fin 7 → ℝ³) : ℝ := (oblX2 x 3 - 1) / oblX2 x 3

private theorem rep_sub (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
  rw [(M4.type24OfFac F).rep v]; abel

/-! ## The `0345` corner `v₃` -/

/-- The wall parameter of the `0345` corner: `φ₃(E₀) / (φ₃(E₀) - φ₃(E₁))`. -/
noncomputable def l3 (F : S0xFac 9 s0x_S24 x) : ℝ :=
  ⟪F.N 3, x 3 - x 2⟫ / (⟪F.N 3, x 3 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫)

/-! ## The point `w_Q` where `Q` vanishes on the wall -/

/-- The wall parameter of `w_Q`: `q₀ / (q₀ - q₁)`, `qᵢ = ⟪a236Q, Eᵢ⟫`. -/
noncomputable def lQ (x : Fin 7 → ℝ³) : ℝ :=
  ⟪a236Q x, x 3 - x 2⟫ / (⟪a236Q x, x 3 - x 2⟫ - ⟪a236Q x, x 6 - x 2⟫)

/-! ## Germs at the wall ends -/

/-! ## Closing the hole point -/

/-! ## The core cover narrowed to `A236E` on both sides

The statements above give `¬ A236E`, not `¬ WallE_cellA2_t7_32_62` directly (the bridge
`OB1 → WallE_cellA2_t7_32_62 x F → A236E x F` is EXACT on the A2T7MECH pool, 0 exceptions in 94636 sides, but not
in Lean).  Every hole point has `A236E` on both sides (`holeLeaf_a236E`, `_twin`), so the open core cover may assume
it: `CoreCoverA` is `CoreCover'` with the two `A236E` hypotheses added, and it still closes `OpenOB1`.  On the regions
of statements A-D and the smaller germs (on `x` or on the twin) the `CoreCoverA` goal is discharged by
`coreCoverA_goal_of_not_a236E`. -/

end Minimality.T24.Cell
