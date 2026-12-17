module

public import Minimality.A20Orbit

@[expose] public section

set_option autoImplicit false

/-!
# `pi24` transfer for the A20 mirror closer (`Minimality.A20Orbit`)

Proves:
1. `ob1_comp_pi24`, `holeRows_comp_pi24`, and `oblX6` / `oblX2` / `omega3` under `pi24`.
2. `footLam_swap`, `footVec_swap`, `alt236_iff_pi24`, and
   `residue236_iff_pi24 : Residue236 (sym24 F) ↔ Residue236 F`.
3. `a20_lexAny_mirror'` with all hypotheses (including the mirrored endpoint condition)
   stated at the original point `(x, F)`.
-/

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC Minimality.T24.Kenobi
open Minimality.LexCell Minimality.H24K.SAT Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36
open Minimality.ChainAssembly Minimality.TailK2Close Minimality.CoverOB1
open Minimality.TailK1aClose Minimality.T24.Sym Minimality.U36g Minimality.A20

namespace Minimality.A20Mirror

variable {x : Fin 7 → ℝ³}

/-! ### 1. `OB1`, `HoleRows`, `oblX2` / `oblX6` / `omega3` under `pi24` -/

theorem ob1_comp_pi24 (hO : OB1 x) : OB1 (x ∘ pi24) := by
  refine ⟨hO.2.1, hO.1, ?_⟩
  change ⟪x 6 - x 1, x 2 - x 1⟫ ≤ 0
  rw [real_inner_comm]
  exact hO.2.2

theorem ob1_iff_pi24 (x : Fin 7 → ℝ³) : OB1 (x ∘ pi24) ↔ OB1 x :=
  ⟨fun h => by simpa [Function.comp_def, pi24_pi24] using ob1_comp_pi24 h, ob1_comp_pi24⟩

theorem oblX6_pi24_3 (x : Fin 7 → ℝ³) : oblX6 (x ∘ pi24) 3 = oblX2 x 3 := by
  rw [oblX6_comp_pi24]; rfl

theorem oblX2_pi24_3 (x : Fin 7 → ℝ³) : oblX2 (x ∘ pi24) 3 = oblX6 x 3 := by
  rw [oblX2_comp_pi24]; rfl

theorem omega3_pi24 (x : Fin 7 → ℝ³) : omega3 (x ∘ pi24) = omega3 x :=
  omega3_comp_pi24 x

private theorem gm_pi24_00 (x : Fin 7 → ℝ³) : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := by
  simp [Gm, frameGram, pi24]

private theorem gm_pi24_11 (x : Fin 7 → ℝ³) : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := by
  simp [Gm, frameGram, pi24]

private theorem gm_pi24_22 (x : Fin 7 → ℝ³) : Gm (x ∘ pi24) 2 2 = Gm x 1 1 := by
  simp [Gm, frameGram, pi24]

private theorem gm_pi24_01 (x : Fin 7 → ℝ³) : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := by
  simp [Gm, frameGram, pi24]

private theorem gm_pi24_02 (x : Fin 7 → ℝ³) : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := by
  simp [Gm, frameGram, pi24]

private theorem gm_pi24_12 (x : Fin 7 → ℝ³) : Gm (x ∘ pi24) 1 2 = Gm x 1 2 := by
  simp [Gm, frameGram, pi24, real_inner_comm]

theorem holeRows_comp_pi24 (F : S0xFac 9 s0x_S24 x) (hR : LC126Red.HoleRows x) :
    LC126Red.HoleRows (x ∘ pi24) := by
  rcases hR with ⟨r0, r1, r4, r5⟩
  have hω := omega3_pi24 x
  have g00 := gm_pi24_00 x
  have g11 := gm_pi24_11 x
  have g22 := gm_pi24_22 x
  have g01 := gm_pi24_01 x
  have g02 := gm_pi24_02 x
  have g12 := gm_pi24_12 x
  have y4 := yf_obl F 4
  have y5 := yf_obl F 5
  have y4' := yf_obl (sym24 F) 4
  have y5' := yf_obl (sym24 F) 5
  have c40 : Yf (x ∘ pi24) 4 0 = Yf x 5 0 := by
    rw [y4'.1, oblX0_comp_pi24, y5.1]; rfl
  have c41 : Yf (x ∘ pi24) 4 1 = Yf x 5 2 := by
    rw [y4'.2.1, oblX2_comp_pi24, y5.2.2]; rfl
  have c42 : Yf (x ∘ pi24) 4 2 = Yf x 5 1 := by
    rw [y4'.2.2, oblX6_comp_pi24, y5.2.1]; rfl
  have c50 : Yf (x ∘ pi24) 5 0 = Yf x 4 0 := by
    rw [y5'.1, oblX0_comp_pi24, y4.1]; rfl
  have c51 : Yf (x ∘ pi24) 5 1 = Yf x 4 2 := by
    rw [y5'.2.1, oblX2_comp_pi24, y4.2.2]; rfl
  have c52 : Yf (x ∘ pi24) 5 2 = Yf x 4 1 := by
    rw [y5'.2.2, oblX6_comp_pi24, y4.2.1]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [g00, g11, g01, hω]; exact r4
  · rw [c40, c41, c42, g00, g11, g01, g02, g12, hω]
    linarith
  · rw [g00, g22, g02, hω]; exact r0
  · rw [c50, c51, c52, g00, g22, g01, g02, g12, hω]
    linarith

theorem holeRows_iff_pi24 (F : S0xFac 9 s0x_S24 x) :
    LC126Red.HoleRows (x ∘ pi24) ↔ LC126Red.HoleRows x :=
  ⟨fun h => by
    simpa [Function.comp_def, pi24_pi24] using holeRows_comp_pi24 (sym24 F) h,
   holeRows_comp_pi24 F⟩

/-! ### 2. `footVec` symmetry and `Residue236` under `pi24` -/

theorem footLam_swap (A B C : ℝ³) (h : A ≠ B) :
    footLam B A C = 1 - footLam A B C := by
  have hAB : ⟪A - B, A - B⟫ ≠ 0 := (real_inner_self_pos.2 (sub_ne_zero.2 h)).ne'
  have hBA : ⟪B - A, B - A⟫ = ⟪A - B, A - B⟫ := by
    rw [show B - A = -(A - B) by abel, inner_neg_left, inner_neg_right, neg_neg]
  have hnum : ⟪B - C, B - A⟫ = ⟪A - B, A - B⟫ - ⟪A - C, A - B⟫ := by
    have hBC : B - C = (A - C) - (A - B) := by abel
    rw [hBC, show B - A = -(A - B) by abel, inner_sub_left, inner_neg_right, inner_neg_right]
    ring
  unfold footLam
  rw [hBA, hnum]
  field_simp

theorem footVec_swap (A B C : ℝ³) (h : A ≠ B) :
    footVec B A C = footVec A B C := by
  rw [footVec, footVec, footLam_swap A B C h]
  module

theorem alt236_iff_pi24 (F : S0xFac 9 s0x_S24 x) :
    Alt236 (x ∘ pi24) ↔ Alt236 x := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h26 : x 2 ≠ x 6 := hx.ne (by decide)
  have hV : footVec ((x ∘ pi24) 2) ((x ∘ pi24) 6) ((x ∘ pi24) 3) = footVec (x 2) (x 6) (x 3) :=
    footVec_swap (x 2) (x 6) (x 3) h26
  have htie : ⟪x 6, footVec (x 2) (x 6) (x 3)⟫ = ⟪x 2, footVec (x 2) (x 6) (x 3)⟫ :=
    (footVec_tie h26).symm
  unfold Alt236
  change (max ⟪x 5, footVec ((x ∘ pi24) 2) ((x ∘ pi24) 6) ((x ∘ pi24) 3)⟫
      ⟪x 4, footVec ((x ∘ pi24) 2) ((x ∘ pi24) 6) ((x ∘ pi24) 3)⟫ <
      min ⟪x 2, footVec ((x ∘ pi24) 2) ((x ∘ pi24) 6) ((x ∘ pi24) 3)⟫
      ⟪x 0, footVec ((x ∘ pi24) 2) ((x ∘ pi24) 6) ((x ∘ pi24) 3)⟫ ∨
    max ⟪x 2, footVec ((x ∘ pi24) 2) ((x ∘ pi24) 6) ((x ∘ pi24) 3)⟫
      ⟪x 0, footVec ((x ∘ pi24) 2) ((x ∘ pi24) 6) ((x ∘ pi24) 3)⟫ <
      min ⟪x 5, footVec ((x ∘ pi24) 2) ((x ∘ pi24) 6) ((x ∘ pi24) 3)⟫
      ⟪x 4, footVec ((x ∘ pi24) 2) ((x ∘ pi24) 6) ((x ∘ pi24) 3)⟫) ↔ _
  rw [hV, htie, max_comm ⟪x 5, _⟫ ⟪x 4, _⟫, min_comm ⟪x 5, _⟫ ⟪x 4, _⟫]

theorem residue236_iff_pi24 (F : S0xFac 9 s0x_S24 x) :
    Residue236 (sym24 F) ↔ Residue236 F := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hV : footVec ((x ∘ pi24) 2) ((x ∘ pi24) 6) ((x ∘ pi24) 3) = footVec (x 2) (x 6) (x 3) :=
    footVec_swap (x 2) (x 6) (x 3) (hx.ne (by decide))
  unfold Residue236
  rw [sym24_N, sym24_N]
  have s2 : sig24 2 = 4 := by decide
  have s4 : sig24 4 = 2 := by decide
  rw [s2, s4, hV, alt236_iff_pi24 F]
  tauto

/-! ### 3. `a20_lexAny_mirror'` stated at the original point `(x, F)` -/

/-- The mirror parameter `lambda' = f4(x3) / f4(x2)` at the original point. -/
noncomputable def a20LamMirror (F : S0xFac 9 s0x_S24 x) : ℝ := F.f 4 (x 3) / F.f 4 (x 2)

/-- The mirror view `(x3 - x6) + lambda' • (x6 - x2)` at the original point. -/
noncomputable def a20ViewMirror (F : S0xFac 9 s0x_S24 x) : ℝ³ :=
  (x 3 - x 6) + a20LamMirror F • (x 6 - x 2)

theorem a20View_sym24 (F : S0xFac 9 s0x_S24 x) :
    a20View (sym24 F) = a20ViewMirror F := rfl

/-- **`a20_lexAny_mirror'`** with all hypotheses stated at the original point `(x, F)`. -/
theorem a20_lexAny_mirror' (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x)
    (hq : oblX2 x 3 ≤ 1) (hω : 0 < omega3 x)
    (h2 : 0 < ⟪F.N 2, footVec (x 2) (x 6) (x 3)⟫)
    (h4 : 0 < ⟪F.N 4, footVec (x 2) (x 6) (x 3)⟫)
    (h3 : ⟪x 6, a20ViewMirror F⟫ < ⟪x 0, a20ViewMirror F⟫) :
    Gen.LexAny F := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hV : footVec ((x ∘ pi24) 2) ((x ∘ pi24) 6) ((x ∘ pi24) 3) = footVec (x 2) (x 6) (x 3) :=
    footVec_swap (x 2) (x 6) (x 3) (hx.ne (by decide))
  refine a20_lexAny_mirror F (ob1_comp_pi24 hO) (holeRows_comp_pi24 F hR)
    (by rw [oblX6_pi24_3]; exact hq) (by rw [omega3_pi24]; exact hω) ?_ ?_ ?_
  · rw [sym24_N, show sig24 2 = 4 by decide, hV]; exact h4
  · rw [sym24_N, show sig24 4 = 2 by decide, hV]; exact h2
  · rw [a20View_sym24]; exact h3


end Minimality.A20Mirror
