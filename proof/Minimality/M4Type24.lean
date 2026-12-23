module

public import Minimality.RCell24
public import Minimality.Type24
public import Minimality.RDispatch24
public import Minimality.LexCell
public import Minimality.SplitLeaf
public import Minimality.RimFromSigns
public import Minimality.Cell0234
public import Minimality.OctaTools

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter
open scoped Topology

namespace Minimality.T24.M4

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split

/-! ### L0: Frame bridge from `S0xFac 9 s0x_S24 x` to `Type24 x` -/

noncomputable def face16OfFac {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (t : Fin 9) {S : Finset (Fin 7)} (hS : S = s0x_S24 t) : Face16 x S where
  f := F.f t
  N := F.N t
  hN := F.hN t
  zero := fun i hi => F.zero t i (hS ▸ hi)
  neg := fun i hi => F.neg t i (hS ▸ hi)

/-- Build `Type24 x` from `F : S0xFac 9 s0x_S24 x` (facets `0, 1, 5, 7, 4, 2`). -/
noncomputable def type24OfFac {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Type24 x where
  t012 := face16OfFac F 0 (by decide)
  t016 := face16OfFac F 1 (by decide)
  t126 := face16OfFac F 5 (by decide)
  t236 := face16OfFac F 7 (by decide)
  t046 := face16OfFac F 4 (by decide)
  t025 := face16OfFac F 2 (by decide)

theorem fac_eval {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    F.f t (x v) = F.f t (x 1) + oblX0 x v * (F.f t (x 0) - F.f t (x 1)) +
      oblX2 x v * (F.f t (x 2) - F.f t (x 1)) + oblX6 x v * (F.f t (x 6) - F.f t (x 1)) := by
  have T := type24OfFac F
  have hrep := T.rep v
  have h1 : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
      oblX6 x v • (x 6 - x 1) := by
    rw [hrep]; abel
  have e := congrArg (fun w => ⟪F.N t, w⟫) h1
  rw [← F.hN t (x v) (x 1), inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_right, inner_smul_right,
    ← F.hN t (x 0) (x 1), ← F.hN t (x 2) (x 1), ← F.hN t (x 6) (x 1)] at e
  linarith

theorem inner_rep {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (u : ℝ³) :
    ⟪x v - x 1, u⟫ = oblX0 x v * ⟪x 0 - x 1, u⟫ + oblX2 x v * ⟪x 2 - x 1, u⟫ +
      oblX6 x v * ⟪x 6 - x 1, u⟫ := by
  have T := type24OfFac F
  have h1 : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
      oblX6 x v • (x 6 - x 1) := by
    rw [T.rep v]; abel
  rw [h1, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]

theorem eq3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    oblX2 x 3 + oblX6 x 3 - omega3 x * oblX0 x 3 = 1 := by
  have T := type24OfFac F
  have ha : oblX0 x 3 ≠ 0 := (T.X0_pos (v := 3) (by decide)).ne'
  simp only [omega3]
  field_simp [ha]
  ring

theorem eq4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 4 + oblX6 x 4 - 1 = omega4 x * oblX2 x 4 := by
  have T := type24OfFac F
  have hb : oblX2 x 4 ≠ 0 := (T.X2_pos (v := 4) (by decide)).ne'
  simp only [omega4]
  field_simp [hb]

theorem eq5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 5 + oblX2 x 5 - 1 = omega5 x * oblX6 x 5 := by
  have T := type24OfFac F
  have hc : oblX6 x 5 ≠ 0 := (T.X6_pos (v := 5) (by decide)).ne'
  simp only [omega5]
  field_simp [hc]

theorem det3_frame (x : Fin 7 → ℝ³) (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℝ) :
    det3 (a0 • (x 0 - x 1) + a1 • (x 2 - x 1) + a2 • (x 6 - x 1))
         (b0 • (x 0 - x 1) + b1 • (x 2 - x 1) + b2 • (x 6 - x 1))
         (c0 • (x 0 - x 1) + c1 • (x 2 - x 1) + c2 • (x 6 - x 1)) =
      (a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)) *
        det24 x := by
  simpa [det24] using det3_comb (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) a0 a1 a2 b0 b1 b2 c0 c1 c2

/-! ### L1: Cross product positivity `0 < c3 * b5 - c5 * b3` -/

/-! ### L2: Nine facet signs at `w02 = x 2 - x 0` -/

/-! ### L3: Convexity / pencil inequalities at `w02` (gap G3 fix) -/

/-! ### L4: Eight `det3` row formulas on `![1, 2, 5, 3, 6]` at `w02 = x 2 - x 0` -/

/-! ### L5: Generic lex-triple `SplitAny24` packing lemma -/

/-! ### L6: Leaf packers at `w02` -/

/-! ### L7: ZMod 5 `RobUniLex` lemmas (including gap G1 fix) -/

/-! ### L8: `w02` dichotomy -/

/-! ### L9: U-Q4 bound at `u07 = (x 0 - x 1) + omega3 x • (x 2 - x 1)` -/

/-! ### L10: `m4half` (Steps 1–3) and `isRupert_of_m4half` -/

end Minimality.T24.M4

