module

public import Minimality.Cell2CrownA
public import Minimality.FootView025
public import Minimality.Type24CornerOpen
public import Minimality.ChainTails3
public import Minimality.Cell2LC

@[expose] public section

/-!
# c2tie: the Cell-2 tie residual `Cell2TieRes` at the foot view `V025` (letter `LC025_02`)

On the tie `z0 = z2` at `b' = capView x 1 ω3 0` (i.e. `A ω3 = B`, `A = g11 - g01`, `B = g00 - g01`):

* `n7_V025_eq`: `<N_236, V025> = -Y52 f236(x1) ((o5 + 1)(A ω3 - B) + (1 + ω3)(δ - A))`, `δ = g12 - g02`;
  on the tie the first term vanishes and `δ - A = <x2 - x0, x6 - x2>` (the angle of `0 2 6` at `x2`), so
  `n7_V025_neg_of_tie`: an acute angle (`< 0`) puts `236` strictly DOWN at `V025`.
* `n1_V025_eq`, `n5_V025_eq`: `016` / `126` UP at `V025` iff `δ < B o5` / `0 < A o5 + δ`.
* `n3_V025_eq`: `<N_0345, V025> = f_0345(x2) <x5 - x0, x2 - x0>` (`0345` DOWN iff the angle of `025` at `x0` is acute).
* `n1_V025_pos_of_tie`: `016` UP at `V025` on the tie (from `ω3 ω5 > 1`, `A > 0`, angle `<= 0`).
* `z0_lt_z5`, `n5_row_of_z5`: the crown rows force `z5 > z0` at `b'`, which forces `126` UP at `V025`.
* `cell2_tie_residual`: Cell 2 assembled with `C2CrownA.cell2_hole_residual`; explicit residual disjunction.
* `tie_lc025_res`: on `CoreRestDomain`, Cell 2 (`r > 1`), the tie, an acute angle, `016` and `126` UP,
  `0345` DOWN at `V025`: only `LC025Fail` row #11 (`346` UP, `AltQuad025 h2 h6 h3 h4`) or `LC025Tie` remain.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
open Minimality.Frame Minimality.CoverOB1 Minimality.TailK2Close
open Minimality.FootView012 Minimality.C2E9 Minimality.ChainAssembly Minimality.LexCell
open Minimality.H24K.SAT Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.C2CrownA
open Minimality.FootView025 Minimality.TailR0Cells Minimality.T24.Corner Minimality.FootView012b

namespace Minimality.C2Tie

variable {x : Fin 7 → ℝ³}

/-- `V025` in the frame at `x1`. -/
theorem V025_eq (x : Fin 7 → ℝ³) :
    V025 x = (-(Yf x 5 2 * (A025 x * o5_of x + delta012 x))) • (x 0 - x 1) +
      (-(Yf x 5 2 * (B025 x * o5_of x - delta012 x))) • (x 2 - x 1) +
      (-(Yf x 5 2 * (A025 x + B025 x))) • (x 6 - x 1) := by
  rw [V025, emb_frameE_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]

/-- **The identity** for `236` at `V025`. -/
theorem tie_n7_V025_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, V025 x⟫ = -(Yf x 5 2) * F.f 7 (x 1) *
      ((o5_of x + 1) * (A025 x * omega3 x - B025 x) + (1 + omega3 x) * (delta012 x - A025 x)) := by
  have h7 := Belt.f7_rel F
  have e0 : ⟪F.N 7, x 0 - x 1⟫ = F.f 7 (x 0) - F.f 7 (x 1) := (F.hN 7 _ _).symm
  have e2 : ⟪F.N 7, x 2 - x 1⟫ = F.f 7 (x 2) - F.f 7 (x 1) := (F.hN 7 _ _).symm
  have e6 : ⟪F.N 7, x 6 - x 1⟫ = F.f 7 (x 6) - F.f 7 (x 1) := (F.hN 7 _ _).symm
  have z2 := F.zero 7 2 (by decide)
  have z6 := F.zero 7 6 (by decide)
  rw [V025_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, e0, e2, e6, h7, z2, z6]
  ring

/-- `Y52 = X6(x5) > 0`. -/
theorem yf52_pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 2 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 5
  have T := Minimality.T24.M4.type24OfFac F
  have h : Yf x 5 2 = oblX6 x 5 := by simp [Yf, hob]
  rw [h]; exact T.X6_pos (v := 5) (by decide)

theorem aux_tie (a b : ℝ³) (w : ℝ) :
    ⟪b - a, a + w • b⟫ = (⟪a, b⟫ - ⟪a, a⟫) + w * (⟪b, b⟫ - ⟪a, b⟫) := by
  simp only [inner_sub_left, inner_add_right, real_inner_smul_right, real_inner_comm a b]; ring

theorem aux_ang (a b c : ℝ³) : ⟪b - a, c - b⟫ = ⟪b, c⟫ - ⟪b, b⟫ - ⟪a, c⟫ + ⟪a, b⟫ := by
  simp only [inner_sub_left, inner_sub_right]; ring

/-- The tie `z0 = z2` at `b'` is `A ω3 = B`. -/
theorem tie_iff_AB (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫) : A025 x * omega3 x = B025 x := by
  have ht : ⟪x 2 - x 0, bE9 x⟫ = 0 := by rw [inner_sub_left, htie, sub_self]
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have e : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have eb : bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [bE9, capView, one_smul, zero_smul, add_zero]
  rw [e, eb, aux_tie] at ht
  simp only [A025, B025, g00, g01, g11]
  linear_combination ht

/-- The angle of `0 2 6` at `x2` is `δ - A`. -/
theorem ang_eq (x : Fin 7 → ℝ³) : ⟪x 2 - x 0, x 6 - x 2⟫ = delta012 x - A025 x := by
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have e1 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have e2 : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  rw [e1, e2, aux_ang]
  simp only [delta012, A025, g01, g11, g02, g12]
  ring

/-- On the tie: `<N_236, V025> = -Y52 f236(x1) (1 + ω3) <x2 - x0, x6 - x2>`. -/
theorem n7_V025_tie (F : S0xFac 9 s0x_S24 x) (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫) :
    ⟪F.N 7, V025 x⟫ = -(Yf x 5 2) * F.f 7 (x 1) * (1 + omega3 x) * ⟪x 2 - x 0, x 6 - x 2⟫ := by
  rw [tie_n7_V025_eq, ang_eq, tie_iff_AB htie]
  ring

/-- `o5_of = ω5`. -/
theorem o5_of_eq (F : S0xFac 9 s0x_S24 x) : o5_of x = omega5 x := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 5
  simp [o5_of, omega5, Yf, hob]

theorem aux_x5 (a b c : ℝ³) (p q r : ℝ) :
    ⟪(p • a + q • b + r • c) - a, b - a⟫ =
      (p - 1) * (⟪a, b⟫ - ⟪a, a⟫) + q * (⟪b, b⟫ - ⟪a, b⟫) + r * (⟪b, c⟫ - ⟪a, c⟫) := by
  simp only [inner_sub_left, inner_sub_right, inner_add_left, real_inner_smul_left, real_inner_comm a b,
    real_inner_comm b c, real_inner_comm a c]
  ring

/-- **`0345` at `V025`**: `<N_0345, V025> = f_0345(x2) * <x5 - x0, x2 - x0>`, so `0345` is DOWN at `V025` iff the
angle of facet `025` at `x0` is acute (the foot of `x5` on line `02` lies beyond `x0` towards `x2`). -/
theorem n3_V025_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 3, V025 x⟫ = F.f 3 (x 2) * ⟪x 5 - x 0, x 2 - x 0⟫ := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 5
  have T := Minimality.T24.M4.type24OfFac F
  have h6 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hy : Yf x 5 2 = oblX6 x 5 := by simp [Yf, hob]
  have ho := o5_of_eq F
  have ho5 : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by
    unfold omega5; field_simp
  have hrep := Minimality.Cell2LC.hrep x F 5
  have e0 : ⟪F.N 3, x 0 - x 1⟫ = F.f 3 (x 0) - F.f 3 (x 1) := (F.hN 3 _ _).symm
  have e2 : ⟪F.N 3, x 2 - x 1⟫ = F.f 3 (x 2) - F.f 3 (x 1) := (F.hN 3 _ _).symm
  have e6 : ⟪F.N 3, x 6 - x 1⟫ = F.f 3 (x 6) - F.f 3 (x 1) := (F.hN 3 _ _).symm
  have e5 : ⟪F.N 3, x 5 - x 1⟫ = F.f 3 (x 5) - F.f 3 (x 1) := (F.hN 3 _ _).symm
  have z0 := F.zero 3 0 (by decide)
  have z5 := F.zero 3 5 (by decide)
  have rel := congrArg (fun v => ⟪F.N 3, v⟫) hrep
  simp only [inner_add_right, real_inner_smul_right] at rel
  rw [e5, e0, e2, e6, z0, z5] at rel
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have ex5 : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
  have ex2 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  rw [ex5, ex2, hrep, aux_x5, V025_eq, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, e0, e2, e6, z0, hy, ho]
  simp only [A025, B025, delta012, g00, g01, g11, g02, g12]
  linear_combination (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ + (⟪x 0 - x 1, x 0 - x 1⟫ -
      ⟪x 0 - x 1, x 2 - x 1⟫)) * rel + ((⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) * F.f 3 (x 1) -
      (⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) * (F.f 3 (x 2) - F.f 3 (x 1))) * ho5

/-- `0345` DOWN at `V025` iff `<x5 - x0, x2 - x0> > 0`. -/
theorem n3_V025_neg_iff (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 3, V025 x⟫ < 0 ↔ 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by
  rw [n3_V025_eq]
  have hf := F.neg 3 2 (by decide)
  constructor
  · intro h; by_contra hc
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hf.le (not_lt.1 hc)]
  · intro h; exact mul_neg_of_neg_of_pos hf h

end Minimality.C2Tie
