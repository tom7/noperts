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

/-- `016` at `V025`. -/
theorem tie_n1_V025_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 1, V025 x⟫ = -(Yf x 5 2) * F.f 1 (x 2) * (B025 x * o5_of x - delta012 x) := by
  have e0 : ⟪F.N 1, x 0 - x 1⟫ = F.f 1 (x 0) - F.f 1 (x 1) := (F.hN 1 _ _).symm
  have e2 : ⟪F.N 1, x 2 - x 1⟫ = F.f 1 (x 2) - F.f 1 (x 1) := (F.hN 1 _ _).symm
  have e6 : ⟪F.N 1, x 6 - x 1⟫ = F.f 1 (x 6) - F.f 1 (x 1) := (F.hN 1 _ _).symm
  have z0 := F.zero 1 0 (by decide)
  have z1 := F.zero 1 1 (by decide)
  have z6 := F.zero 1 6 (by decide)
  rw [V025_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, e0, e2, e6, z0, z1, z6]
  ring

/-- `126` at `V025`. -/
theorem tie_n5_V025_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, V025 x⟫ = -(Yf x 5 2) * F.f 5 (x 0) * (A025 x * o5_of x + delta012 x) := by
  have e0 : ⟪F.N 5, x 0 - x 1⟫ = F.f 5 (x 0) - F.f 5 (x 1) := (F.hN 5 _ _).symm
  have e2 : ⟪F.N 5, x 2 - x 1⟫ = F.f 5 (x 2) - F.f 5 (x 1) := (F.hN 5 _ _).symm
  have e6 : ⟪F.N 5, x 6 - x 1⟫ = F.f 5 (x 6) - F.f 5 (x 1) := (F.hN 5 _ _).symm
  have z1 := F.zero 5 1 (by decide)
  have z2 := F.zero 5 2 (by decide)
  have z6 := F.zero 5 6 (by decide)
  rw [V025_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, e0, e2, e6, z1, z2, z6]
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

/-- **Acute angle => `236` strictly DOWN at `V025`** (Cell 2: `r > 1`). -/
theorem n7_V025_neg_of_tie (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3)
    (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫) (hang : ⟪x 2 - x 0, x 6 - x 2⟫ < 0) :
    ⟪F.N 7, V025 x⟫ < 0 := by
  rw [n7_V025_tie F htie]
  have hy := yf52_pos F
  have hf := F.neg 7 1 (by decide)
  have h3 := omega3_pos_of_r F hr
  have h1 : 0 < -(Yf x 5 2) * F.f 7 (x 1) * (1 + omega3 x) := by
    have : 0 < Yf x 5 2 * (-F.f 7 (x 1)) := mul_pos hy (by linarith)
    have e : -(Yf x 5 2) * F.f 7 (x 1) * (1 + omega3 x) = Yf x 5 2 * (-F.f 7 (x 1)) * (1 + omega3 x) := by ring
    rw [e]; exact mul_pos this (by linarith)
  exact mul_neg_of_pos_of_neg h1 hang

/-- `016` UP at `V025` iff `δ < B o5`. -/
theorem n1_V025_pos_iff (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 1, V025 x⟫ ↔ delta012 x < B025 x * o5_of x := by
  rw [tie_n1_V025_eq]
  have hy := yf52_pos F
  have hf := F.neg 1 2 (by decide)
  have hk : 0 < -(Yf x 5 2) * F.f 1 (x 2) := by nlinarith
  constructor
  · intro h; by_contra hc
    have : B025 x * o5_of x - delta012 x ≤ 0 := by linarith [not_lt.1 hc]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le this]
  · intro h; exact mul_pos hk (by linarith)

/-- `126` UP at `V025` iff `0 < A o5 + δ`. -/
theorem n5_V025_pos_iff (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 5, V025 x⟫ ↔ 0 < A025 x * o5_of x + delta012 x := by
  rw [tie_n5_V025_eq]
  have hy := yf52_pos F
  have hf := F.neg 5 0 (by decide)
  have hk : 0 < -(Yf x 5 2) * F.f 5 (x 0) := by nlinarith
  constructor
  · intro h; by_contra hc
    have : A025 x * o5_of x + delta012 x ≤ 0 := not_lt.1 hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le this]
  · intro h; exact mul_pos hk h

/-- **The tie slice at `V025`.**  On `CoreRestDomain`, Cell 2 (`r > 1`), the tie `z0 = z2` at `b'`, an acute
angle of `0 2 6` at `x2`, `016` and `126` UP and `0345` DOWN at `V025`: `LC025_02` fires (contradiction)
unless the point is on `LC025Fail` row #11 (rim `0-2-6-3-4`: `346` UP, `AltQuad025 h2 h6 h3 h4`) or on
`LC025Tie`. -/
theorem tie_lc025_res {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hCR : CoreRestDomain x F s t)
    (hr : 1 < oblX6 x 3) (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫) (hang : ⟪x 2 - x 0, x 6 - x 2⟫ < 0)
    (hf1 : 0 < ⟪F.N 1, V025 x⟫) (hf5 : 0 < ⟪F.N 5, V025 x⟫) (hn3 : ⟪F.N 3, V025 x⟫ < 0) :
    (0 < ⟪F.N 8, V025 x⟫ ∧ AltQuad025 (h025 x 2) (h025 x 6) (h025 x 3) (h025 x 4)) ∨ LC025Tie x F := by
  have h7 := n7_V025_neg_of_tie F hr htie hang
  rcases G0c_lc025_or_fail hCR.1 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1
      hCR.2.1.1.2.1 hf1 hf5 with hL | hLex | hFail | hTie
  · exact (hCR.2.2.1 hL).elim
  · exact (hCR.2.1.1.2.2.2.1 hLex).elim
  · rcases hFail with h | h | h | h | h | h | h | h | h
    · linarith [h.2.2.2.1]
    · linarith [h.1]
    · linarith [h.2.2.2.1]
    · exact Or.inl ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
    · linarith [h.2.2.2.1]
    · linarith [h.2.2.2.1]
    · linarith [h.1]
    · linarith [h.2.2.2.1]
    · linarith [h.2.2.2.1]
  · exact Or.inr hTie

/-- `o5_of = ω5`. -/
theorem o5_of_eq (F : S0xFac 9 s0x_S24 x) : o5_of x = omega5 x := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 5
  simp [o5_of, omega5, Yf, hob]

/-- **`016` UP at `V025` on the tie** (`CbarIn`: `ω3 ω5 > 1`; `OB1`: `A > 0`; angle `<= 0`). -/
theorem n1_V025_pos_of_tie (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : Minimality.T24.CbarIn x)
    (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫) (hang : ⟪x 2 - x 0, x 6 - x 2⟫ ≤ 0) :
    0 < ⟪F.N 1, V025 x⟫ := by
  rw [n1_V025_pos_iff]
  have hA : 0 < A025 x := (v012_pos_of_ob1 F hO).1
  have h35 := Minimality.ChainTails3.omega35_gt_one hC
  have hB := tie_iff_AB htie
  have ha := ang_eq x
  rw [o5_of_eq F, ← hB]
  have : A025 x * 1 < A025 x * (omega3 x * omega5 x) := mul_lt_mul_of_pos_left h35 hA
  nlinarith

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

/-- **Crown rows force `z5 > z0`** (any view `v`): `x3 - x0 = s (x4 - x0) + t (x5 - x0)` with `s, t > 0`,
`z4 <= z0 <= z3`, `z4 < z3`. -/
theorem z0_lt_z5 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (v : ℝ³) (h40 : ⟪x 4, v⟫ ≤ ⟪x 0, v⟫) (h03 : ⟪x 0, v⟫ ≤ ⟪x 3, v⟫) (h43 : ⟪x 4, v⟫ < ⟪x 3, v⟫) :
    ⟪x 0, v⟫ < ⟪x 5, v⟫ := by
  have e := congrArg (fun w => ⟪w, v⟫) hx3
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at e
  by_contra hc
  have h5 : ⟪x 5, v⟫ - ⟪x 0, v⟫ ≤ 0 := by linarith [not_lt.1 hc]
  have h4 : ⟪x 4, v⟫ - ⟪x 0, v⟫ ≤ 0 := by linarith
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le h4, mul_nonpos_of_nonneg_of_nonpos ht.le h5]

theorem aux_z (a b c : ℝ³) (p q r w : ℝ) :
    ⟪(p • a + q • b + r • c) - a, a + w • b⟫ =
      (p - 1) * (⟪a, a⟫ + w * ⟪a, b⟫) + q * (⟪a, b⟫ + w * ⟪b, b⟫) + r * (⟪a, c⟫ + w * ⟪b, c⟫) := by
  simp only [inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm a b, real_inner_comm b c, real_inner_comm a c]
  ring

/-- `z5 - z0` at `b'` in frame coordinates. -/
theorem z50_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪x 5 - x 0, bE9 x⟫ = (oblX0 x 5 - 1) * (Gm x 0 0 + omega3 x * Gm x 0 1) +
      oblX2 x 5 * (Gm x 0 1 + omega3 x * Gm x 1 1) + oblX6 x 5 * (Gm x 0 2 + omega3 x * Gm x 1 2) := by
  have hrep := Minimality.Cell2LC.hrep x F 5
  have ex5 : x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) := by abel
  have eb : bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [bE9, capView, one_smul, zero_smul, add_zero]
  rw [ex5, eb, hrep, aux_z]
  rfl

/-- **`126` UP at `V025` on the tie from `z5 > z0`** (`OB1`):
`M f (A ω5 + δ) = A² (z5 - z0)(b') + f ((-g02)(A² + M) + g12 g01 (A + B))`. -/
theorem n5_row_of_z5 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫)
    (h5 : ⟪x 0, bE9 x⟫ < ⟪x 5, bE9 x⟫) : 0 < A025 x * o5_of x + delta012 x := by
  obtain ⟨hA, hB, hM, -⟩ := v012_pos_of_ob1 F hO
  have g01 : Gm x 0 1 ≤ 0 := hO.1
  have g02 : Gm x 0 2 ≤ 0 := hO.2.1
  have g12 : Gm x 1 2 ≤ 0 := hO.2.2
  have hAB := tie_iff_AB htie
  have T := Minimality.T24.M4.type24OfFac F
  have h6 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have ho5 : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by
    unfold omega5; field_simp
  have hz : 0 < ⟪x 5 - x 0, bE9 x⟫ := by rw [inner_sub_left]; linarith
  rw [z50_eq F] at hz
  rw [o5_of_eq F]
  simp only [A025, B025, delta012] at hAB ⊢
  set d := oblX0 x 5; set e := oblX2 x 5; set f := oblX6 x 5
  set a := Gm x 0 0; set b := Gm x 0 1; set c := Gm x 1 1; set g := Gm x 0 2; set k := Gm x 1 2
  set w := omega3 x; set o := omega5 x
  have key : (a * c - b ^ 2) * f * ((c - b) * o + (-g - -k)) =
      (c - b) ^ 2 * ((d - 1) * (a + w * b) + e * (b + w * c) + f * (g + w * k)) +
        f * ((-g) * ((c - b) ^ 2 + (a * c - b ^ 2)) + k * b * ((c - b) + (a - b))) := by
    linear_combination (a * c - b ^ 2) * (c - b) * ho5 - (c - b) * ((d - 1) * b + e * c + f * k) * hAB
  have hr1 : 0 < (c - b) ^ 2 * ((d - 1) * (a + w * b) + e * (b + w * c) + f * (g + w * k)) :=
    mul_pos (by positivity) hz
  have hr2 : 0 ≤ f * ((-g) * ((c - b) ^ 2 + (a * c - b ^ 2)) + k * b * ((c - b) + (a - b))) := by
    apply mul_nonneg h6.le
    have : 0 ≤ k * b := mul_nonneg_of_nonpos_of_nonpos g12 g01
    nlinarith [mul_nonneg (neg_nonneg.2 g02) (add_pos (by positivity : (0:ℝ) < (c - b) ^ 2) hM).le,
      mul_nonneg this (add_pos hA hB).le]
  have hMf : 0 < (a * c - b ^ 2) * f := mul_pos hM h6
  by_contra hn
  have := mul_nonpos_of_nonneg_of_nonpos hMf.le (not_lt.1 hn)
  linarith

/-- `tie_lc025_res` with the `016` row discharged. -/
theorem tie_lc025_res' {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hCR : CoreRestDomain x F s t)
    (hr : 1 < oblX6 x 3) (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫) (hang : ⟪x 2 - x 0, x 6 - x 2⟫ < 0)
    (hf5 : 0 < ⟪F.N 5, V025 x⟫) (hn3 : ⟪F.N 3, V025 x⟫ < 0) :
    (0 < ⟪F.N 8, V025 x⟫ ∧ AltQuad025 (h025 x 2) (h025 x 6) (h025 x 3) (h025 x 4)) ∨ LC025Tie x F :=
  tie_lc025_res F hCR hr htie hang (n1_V025_pos_of_tie F hCR.1 hCR.2.1.1.1 htie hang.le) hf5 hn3

/-- **Cell 2 assembled** (`cell2_hole_residual` + `tie_lc025_res'`): on `CoreRestDomain ∧ BoxL1a`, Cell 2
(`r > 1`, `k3`, `q < 1`, `c <= r`, `z0 > z1`) the point lies on the
tie `z0 = z2` at `b'` and one of: `0345` not DOWN at `V025` (angle of `025` at `x0` not acute); row #11 of
`LC025Fail`; `LC025Tie` (a right angle of `0 2 6` at `x2` lands here: `236` edge-on at `V025`). -/
theorem cell2_tie_residual {s t : ℝ} (F : S0xFac 9 s0x_S24 x) (hCR : CoreRestDomain x F s t)
    (hB : BoxL1a x F) (hr : 1 < oblX6 x 3) (k3 : 0 < ⟪F.N 3, bE9 x⟫) (hq : oblX2 x 3 < 1)
    (hcr : oblX6 x 4 ≤ oblX6 x 3) (hz0 : 0 < ⟪x 0, bE9 x⟫ - ⟪x 1, bE9 x⟫) :
    ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫ ∧
      (⟪x 5 - x 0, x 2 - x 0⟫ ≤ 0 ∨
        (0 < ⟪F.N 8, V025 x⟫ ∧ AltQuad025 (h025 x 2) (h025 x 6) (h025 x 3) (h025 x 4)) ∨
        LC025Tie x F) := by
  obtain ⟨htie, -, hang, h40, h03, h43⟩ := cell2_hole_residual F hCR.2.1 hB hr k3 hq hcr hz0
  refine ⟨htie, ?_⟩
  have h5 := (n5_V025_pos_iff F).2 (n5_row_of_z5 F hCR.1 htie
    (z0_lt_z5 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 (bE9 x) h40 h03 h43))
  rcases hang.lt_or_eq with hlt | heq
  · by_cases h3 : 0 < ⟪x 5 - x 0, x 2 - x 0⟫
    · exact Or.inr (tie_lc025_res' F hCR hr htie hlt h5 ((n3_V025_neg_iff F).2 h3))
    · exact Or.inl (not_lt.1 h3)
  · -- right angle: `236` is edge-on at `V025`, a `LC025Tie` point
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    rw [n7_V025_tie F htie, heq, mul_zero]

end Minimality.C2Tie
