module
public import Minimality.Cell2E36
public import Minimality.Cell2E36Free


@[expose] public section

/-!
# c2up025: the edge-02 view `e = x2 - x0` (fcv8c `E5`) on the Cell-2 tie slice

Facets `012`, `025` are edge-on at `e`; signs of the others are metric-free (`<N_t, e> = f_t(x2) - f_t(x0)`):
`016, 0345, 046` DOWN, `126, 235, 236` UP, `346` DOWN is a shape hypothesis.
* P1 (`012`, `025` lex DOWN, tilt `x6 - x0`): rim `5-3-6-1-2`, RobUni from `z3 < z6 < z1`, `z5 < z2`.
* P2 (`012`, `025` lex UP, tilt `x0 - x6`): rim `0-5-3-6-1`, RobUni from `z0 < z5 < z3 < z6`, `z0 < z1`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
open Minimality.LexCell Minimality.H24K.SAT Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36
open Minimality.ChainAssembly

namespace Minimality.C2Up025

variable {x : Fin 7 → ℝ³}

/-! ## RobUni on two 5-cycle patterns -/

theorem zmod5_add_tab :
    ((0 : ZMod 5) + 1 = 1) ∧ ((0 : ZMod 5) + 2 = 2) ∧ ((0 : ZMod 5) + 3 = 3) ∧ ((0 : ZMod 5) + 4 = 4) ∧
    ((1 : ZMod 5) + 1 = 2) ∧ ((1 : ZMod 5) + 2 = 3) ∧ ((1 : ZMod 5) + 3 = 4) ∧ ((1 : ZMod 5) + 4 = 0) ∧
    ((2 : ZMod 5) + 1 = 3) ∧ ((2 : ZMod 5) + 2 = 4) ∧ ((2 : ZMod 5) + 3 = 0) ∧ ((2 : ZMod 5) + 4 = 1) ∧
    ((3 : ZMod 5) + 1 = 4) ∧ ((3 : ZMod 5) + 2 = 0) ∧ ((3 : ZMod 5) + 3 = 1) ∧ ((3 : ZMod 5) + 4 = 2) ∧
    ((4 : ZMod 5) + 1 = 0) ∧ ((4 : ZMod 5) + 2 = 1) ∧ ((4 : ZMod 5) + 3 = 2) ∧ ((4 : ZMod 5) + 4 = 3) := by
  decide

/-- `RobUni` of a 5-cycle with `z1 < z2 < z3` and `z0 < z4`. -/
theorem robUni5_path {z : ZMod 5 → ℝ} (h12 : z 1 < z 2) (h23 : z 2 < z 3) (h04 : z 0 < z 4) :
    RobUni z := by
  obtain ⟨a01, a02, a03, a04, a11, a12, a13, a14, a21, a22, a23, a24, a31, a32, a33, a34,
    a41, a42, a43, a44⟩ := zmod5_add_tab
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by revert B; decide
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨ (b = 1 ∧ c = 3 ∧ d = 4) ∨
      (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rintro ⟨h1, h2, h3, h4⟩
  rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
  simp only [Nat.cast_one, Nat.cast_ofNat, a01, a02, a03, a04, a11, a12, a13, a14, a21, a22, a23,
    a24, a31, a32, a33, a34, a41, a42, a43, a44] at h1 h2 h3 h4 <;>
  linarith

/-! ## Facet signs at `e = x2 - x0` (metric-free) -/

theorem ne_eq' (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, x 2 - x 0⟫ = F.f t (x 2) - F.f t (x 0) := (F.hN t _ _).symm

theorem e_n0 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, x 2 - x 0⟫ = 0 := by
  rw [ne_eq', F.zero 0 2 (by decide), F.zero 0 0 (by decide)]; ring
theorem e_n2 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, x 2 - x 0⟫ = 0 := by
  rw [ne_eq', F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
theorem e_n1 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 1, x 2 - x 0⟫ < 0 := by
  rw [ne_eq', F.zero 1 0 (by decide)]; linarith [F.neg 1 2 (by decide)]
theorem e_n3 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 2 - x 0⟫ < 0 := by
  rw [ne_eq', F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)]
theorem e_n4 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, x 2 - x 0⟫ < 0 := by
  rw [ne_eq', F.zero 4 0 (by decide)]; linarith [F.neg 4 2 (by decide)]
theorem e_n5 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 5, x 2 - x 0⟫ := by
  rw [ne_eq', F.zero 5 2 (by decide)]; linarith [F.neg 5 0 (by decide)]
theorem e_n6 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 6, x 2 - x 0⟫ := by
  rw [ne_eq', F.zero 6 2 (by decide)]; linarith [F.neg 6 0 (by decide)]
theorem e_n7 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 7, x 2 - x 0⟫ := by
  rw [ne_eq', F.zero 7 2 (by decide)]; linarith [F.neg 7 0 (by decide)]

/-- Tilt `x6 - x0`: `012` DOWN. -/
theorem t_n0 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, x 6 - x 0⟫ < 0 := by
  rw [← F.hN, F.zero 0 0 (by decide)]; linarith [F.neg 0 6 (by decide)]
/-- Tilt `x6 - x0`: `025` DOWN. -/
theorem t_n2 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 2, x 6 - x 0⟫ < 0 := by
  rw [← F.hN, F.zero 2 0 (by decide)]; linarith [F.neg 2 6 (by decide)]

/-! ## Rims -/

/-- P1 rim `5-3-6-1-2` (`012`, `025` down). -/
def e5RimP1 : ZMod 5 → Fin 7 := ![5, 3, 6, 1, 2]
/-- P2 rim `0-5-3-6-1` (`012`, `025` up). -/
def e5RimP2 : ZMod 5 → Fin 7 := ![0, 5, 3, 6, 1]
/-- P1 rim rotated: `3-6-1-2-5`. -/
def e5RimP1' : ZMod 5 → Fin 7 := ![3, 6, 1, 2, 5]

theorem e5RimP1_inj : Function.Injective e5RimP1 := by decide
theorem e5RimP2_inj : Function.Injective e5RimP2 := by decide
theorem e5RimP1'_inj : Function.Injective e5RimP1' := by decide

theorem e5RimP1_cyc : S0xCycUD s0x_S24 e5RimP1 {5, 6, 7} {0, 1, 2, 3, 4, 8} := by decide +kernel
theorem e5RimP2_cyc : S0xCycUD s0x_S24 e5RimP2 {0, 2, 5, 6, 7} {1, 3, 4, 8} := by decide +kernel
theorem e5RimP1'_cyc : S0xCycUD s0x_S24 e5RimP1' {5, 6, 7} {0, 1, 2, 3, 4, 8} := by decide +kernel

/-! ## The two lex views -/

/-- **P1**: `012`, `025` lex DOWN (tilt `x6 - x0`), rim `5-3-6-1-2`, rows `z3 < z6 < z1`, `z5 < z2` at `e`. -/
theorem e5_P1 (F : S0xFac 9 s0x_S24 x) (h346 : ⟪F.N 8, x 2 - x 0⟫ < 0)
    (h36 : ⟪x 3, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫) (h61 : ⟪x 6, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫)
    (h52 : ⟪x 5, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫) : Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (by norm_num) e5RimP1_inj e5RimP1_cyc (x 2 - x 0) (x 6 - x 0) 0 ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl (e_n5 F)
    · exact Or.inl (e_n6 F)
    · exact Or.inl (e_n7 F)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨by rw [e_n0 F, neg_zero], Or.inl (neg_pos.2 (t_n0 F))⟩
    · exact Or.inl (neg_pos.2 (e_n1 F))
    · exact Or.inr ⟨by rw [e_n2 F, neg_zero], Or.inl (neg_pos.2 (t_n2 F))⟩
    · exact Or.inl (neg_pos.2 (e_n3 F))
    · exact Or.inl (neg_pos.2 (e_n4 F))
    · exact Or.inl (neg_pos.2 h346)
  · apply robUni5_path
    · show ⟪x 3, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫; exact h36
    · show ⟪x 6, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫; exact h61
    · show ⟪x 5, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫; exact h52

/-- **P1'**: as P1, rim `3-6-1-2-5`, rows `z6 < z1 < z2`, `z3 < z5` at `e`. -/
theorem e5_P1' (F : S0xFac 9 s0x_S24 x) (h346 : ⟪F.N 8, x 2 - x 0⟫ < 0)
    (h61 : ⟪x 6, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫) (h12 : ⟪x 1, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫)
    (h35 : ⟪x 3, x 2 - x 0⟫ < ⟪x 5, x 2 - x 0⟫) : Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (by norm_num) e5RimP1'_inj e5RimP1'_cyc (x 2 - x 0) (x 6 - x 0) 0 ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl (e_n5 F)
    · exact Or.inl (e_n6 F)
    · exact Or.inl (e_n7 F)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨by rw [e_n0 F, neg_zero], Or.inl (neg_pos.2 (t_n0 F))⟩
    · exact Or.inl (neg_pos.2 (e_n1 F))
    · exact Or.inr ⟨by rw [e_n2 F, neg_zero], Or.inl (neg_pos.2 (t_n2 F))⟩
    · exact Or.inl (neg_pos.2 (e_n3 F))
    · exact Or.inl (neg_pos.2 (e_n4 F))
    · exact Or.inl (neg_pos.2 h346)
  · apply robUni5_path
    · show ⟪x 6, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫; exact h61
    · show ⟪x 1, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫; exact h12
    · show ⟪x 3, x 2 - x 0⟫ < ⟪x 5, x 2 - x 0⟫; exact h35

/-- **P2**: `012`, `025` lex UP (tilt `x0 - x6`), rim `0-5-3-6-1`, rows `z5 < z3 < z6`, `z0 < z1` at `e`. -/
theorem e5_P2 (F : S0xFac 9 s0x_S24 x) (h346 : ⟪F.N 8, x 2 - x 0⟫ < 0)
    (h53 : ⟪x 5, x 2 - x 0⟫ < ⟪x 3, x 2 - x 0⟫) (h36 : ⟪x 3, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫)
    (h01 : ⟪x 0, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫) : Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (by norm_num) e5RimP2_inj e5RimP2_cyc (x 2 - x 0) (x 0 - x 6) 0 ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine Or.inr ⟨e_n0 F, Or.inl ?_⟩
      rw [← neg_sub, inner_neg_right]; exact neg_pos.2 (t_n0 F)
    · refine Or.inr ⟨e_n2 F, Or.inl ?_⟩
      rw [← neg_sub, inner_neg_right]; exact neg_pos.2 (t_n2 F)
    · exact Or.inl (e_n5 F)
    · exact Or.inl (e_n6 F)
    · exact Or.inl (e_n7 F)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 (e_n1 F))
    · exact Or.inl (neg_pos.2 (e_n3 F))
    · exact Or.inl (neg_pos.2 (e_n4 F))
    · exact Or.inl (neg_pos.2 h346)
  · -- positions 0..4 = 0, 5, 3, 6, 1: z1 < z2 < z3 is z5 < z3 < z6, z0 < z4 is z0 < z1
    apply robUni5_path
    · show ⟪x 5, x 2 - x 0⟫ < ⟪x 3, x 2 - x 0⟫; exact h53
    · show ⟪x 3, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫; exact h36
    · show ⟪x 0, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫; exact h01

/-- `z0 < z1` at `e` from `OB1` (`<x0 - x1, x2 - x1> <= 0`). -/
theorem z0_lt_z1_e (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : ⟪x 0, x 2 - x 0⟫ < ⟪x 1, x 2 - x 0⟫ := by
  have h01 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := hO.1
  have hg := g00_pos F
  have e : ⟪x 1, x 2 - x 0⟫ - ⟪x 0, x 2 - x 0⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ := by
    rw [← inner_sub_left]
    have : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
    rw [this, inner_sub_right, show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left, inner_neg_left]; ring
  linarith

/-! ## Depth rows at `e` on the tie -/

/-- Frame form of a depth difference: `<x_v - x1, u> = X0 <e0, u> + X2 <e2, u> + X6 <e6, u>`. -/
theorem zrep (F : S0xFac 9 s0x_S24 x) (u : ℝ³) (v : Fin 7) :
    ⟪x v - x 1, u⟫ = oblX0 x v * ⟪x 0 - x 1, u⟫ + oblX2 x v * ⟪x 2 - x 1, u⟫ + oblX6 x v * ⟪x 6 - x 1, u⟫ := by
  rw [Minimality.Cell2LC.hrep x F v]
  simp only [inner_add_left, real_inner_smul_left]

/-- `Z2 = <x2 - x1, x2 - x0> > 0` (`OB1`). -/
theorem Z2e_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : 0 < ⟪x 2 - x 1, x 2 - x 0⟫ := by
  have h01 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := hO.1
  have hne : x 2 - x 1 ≠ 0 := by
    intro h
    have h0 : x 2 = x 1 := sub_eq_zero.1 h
    have z := F.zero 1 1 (by decide)
    have n := F.neg 1 2 (by decide)
    rw [h0] at n; linarith
  have hp := real_inner_self_pos.2 hne
  have e : ⟪x 2 - x 1, x 2 - x 0⟫ = ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ := by
    have : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
    rw [this, inner_sub_right, real_inner_comm (x 0 - x 1)]
  linarith

/-- The tie `z0 = z2` at `b'` in `e`-form: `<x0 - x1, e> = -o3 <x2 - x1, e>`. -/
theorem tie_e (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫) :
    ⟪x 0 - x 1, x 2 - x 0⟫ = -(omega3 x * ⟪x 2 - x 1, x 2 - x 0⟫) := by
  have eb : bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [bE9, capView, one_smul, zero_smul, add_zero]
  have h : ⟪x 2 - x 0, bE9 x⟫ = 0 := by rw [inner_sub_left, htie, sub_self]
  rw [eb, inner_add_right, real_inner_smul_right, real_inner_comm (x 0 - x 1) (x 2 - x 0),
    real_inner_comm (x 2 - x 1) (x 2 - x 0)] at h
  linarith

/-- On the tie: `z3 - z6 = (r - 1)(z6 - z2)` at `e`. -/
theorem z3_sub_z6 (F : S0xFac 9 s0x_S24 x) (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫) :
    ⟪x 3, x 2 - x 0⟫ - ⟪x 6, x 2 - x 0⟫ =
      (oblX6 x 3 - 1) * (⟪x 6, x 2 - x 0⟫ - ⟪x 2, x 2 - x 0⟫) := by
  have h3 := zrep F (x 2 - x 0) 3
  have ht := tie_e htie
  have ho := omega3_mul_X0 F
  simp only [inner_sub_left] at h3 ht ⊢
  linear_combination h3 + oblX0 x 3 * ht - (⟪x 2, x 2 - x 0⟫ - ⟪x 1, x 2 - x 0⟫) * ho

/-- **Algebraic core of `z6 < z2` at `e`** (Farkas, hand Cramer; support tie, `z0 <= z3` at `b'`, `G01 <= 0`,
`G12 <= 0`, `G00 > 0`):
`r w (z2 - z6) = w (z3 - z0)_b' + (P w^2 + r)(-G01) + r w (1 + w)(-G12) + (q w - r) tie + (r - w P) G00`,
`P = p + q - 1`, and `r - w P = (1 - q)(1 + w)`. -/
theorem z62_alg (e0 e2 e6 : ℝ³) (p q r w : ℝ) (hr : 1 < r) (hq : q < 1) (hpq : 1 < p + q)
    (hw0 : 0 < w) (hw : w * p = q + r - 1) (h01 : ⟪e0, e2⟫ ≤ 0) (h12 : ⟪e2, e6⟫ ≤ 0) (ha : 0 < ⟪e0, e0⟫)
    (htie : ⟪e2 - e0, e0 + w • e2⟫ = 0) (h30 : 0 ≤ ⟪(p • e0 + q • e2 + r • e6) - e0, e0 + w • e2⟫) :
    ⟪e6, e2 - e0⟫ < ⟪e2, e2 - e0⟫ := by
  rw [aux_e1] at htie
  rw [aux_e2] at h30
  have eg : ⟪e2, e2 - e0⟫ - ⟪e6, e2 - e0⟫ = ⟪e2, e2⟫ - ⟪e0, e2⟫ - ⟪e2, e6⟫ + ⟪e0, e6⟫ := by
    simp only [inner_sub_right, real_inner_comm e0 e2, real_inner_comm e0 e6, real_inner_comm e2 e6]; ring
  set a := ⟪e0, e0⟫; set b := ⟪e0, e2⟫; set c := ⟪e2, e2⟫; set g := ⟪e0, e6⟫; set k := ⟪e2, e6⟫
  have key : r * w * (c - b - k + g) =
      w * ((p - 1) * (a + w * b) + q * (b + w * c) + r * (g + w * k)) +
      ((p + q - 1) * w ^ 2 + r) * (-b) + r * w * (1 + w) * (-k) +
      (r - q * w) * ((b - a) + w * (c - b)) + (r - w * (p + q - 1)) * a := by ring
  have hd : r - w * (p + q - 1) = (1 - q) * (1 + w) := by linear_combination (-1 : ℝ) * hw
  rw [htie, hd] at key
  have t1 : 0 ≤ w * ((p - 1) * (a + w * b) + q * (b + w * c) + r * (g + w * k)) := mul_nonneg hw0.le h30
  have t2 : 0 ≤ ((p + q - 1) * w ^ 2 + r) * (-b) := mul_nonneg (by positivity) (by linarith)
  have t3 : 0 ≤ r * w * (1 + w) * (-k) := mul_nonneg (by positivity) (by linarith)
  have t4 : 0 < (1 - q) * (1 + w) * a := mul_pos (mul_pos (by linarith) (by linarith)) ha
  have hrw : 0 < r * w := mul_pos (by linarith) hw0
  have : 0 < c - b - k + g := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos hrw.le (not_lt.1 hn)
    nlinarith
  linarith

/-- **Depth row `z6 < z2` at `e = x2 - x0`** on the tie (`OB1`, `r > 1`, `q < 1`, `p + q > 1`, `z0 <= z3` at `b'`). -/
theorem z6_lt_z2_e (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1)
    (hpq : 1 < oblX0 x 3 + oblX2 x 3) (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫)
    (h03 : ⟪x 0, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫) : ⟪x 6, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫ := by
  have hrep := Minimality.Cell2LC.hrep x F 3
  have eb : bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [bE9, capView, one_smul, zero_smul, add_zero]
  have ex3 : x 3 = x 1 + (oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1)) := by
    rw [← hrep]; abel
  have h01 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := hO.1
  have h12 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.2
  have key := z62_alg (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (omega3 x)
    hr hq hpq (omega3_pos_of_r F hr) (omega3_mul_X0 F) h01 h12 (g00_pos F) ?_ ?_
  · have e1 : x 2 - x 1 - (x 0 - x 1) = x 2 - x 0 := by abel
    rw [e1, inner_sub_left, inner_sub_left] at key
    linarith
  · have e1 : x 2 - x 1 - (x 0 - x 1) = x 2 - x 0 := by abel
    rw [e1, ← eb, inner_sub_left, htie, sub_self]
  · have e1 : oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) - (x 0 - x 1) =
        x 3 - x 0 := by rw [ex3]; abel
    rw [e1, ← eb, inner_sub_left]
    linarith

/-! ## Rows at `e` and the two cases -/

/-- `z1 < z2` at `e` (`OB1`). -/
theorem z1_lt_z2_e (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) : ⟪x 1, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫ := by
  have h := Z2e_pos F hO
  rw [inner_sub_left] at h; linarith

/-- `z3 < z6` at `e` on the tie (`z3 - z6 = (r - 1)(z6 - z2)`, `z6 < z2`). -/
theorem z3_lt_z6_e (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1)
    (hpq : 1 < oblX0 x 3 + oblX2 x 3) (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫)
    (h03 : ⟪x 0, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫) : ⟪x 3, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫ := by
  have e3 := z3_sub_z6 F htie
  have h62 := z6_lt_z2_e F hO hr hq hpq htie h03
  have : (oblX6 x 3 - 1) * (⟪x 6, x 2 - x 0⟫ - ⟪x 2, x 2 - x 0⟫) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  linarith

/-- Named residual of the edge-02 view: `346` DOWN at `e`, and `z5 < z3` at `e` when `z1 <= z6` there
(its negation `z1 <= z6, z3 <= z5` is exactly where `E5` fails; numerically closed by `LC126`). -/
def E5Res (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 8, x 2 - x 0⟫ < 0 ∧ (⟪x 1, x 2 - x 0⟫ ≤ ⟪x 6, x 2 - x 0⟫ → ⟪x 5, x 2 - x 0⟫ < ⟪x 3, x 2 - x 0⟫)

/-- **The edge-02 view on the Cell-2 tie slice** (no hypothesis on `025` at `x6 - x3`): `z6 < z1` at `e` -> P1 or
P1' (by `z3 < z5` or not); `z1 <= z6` -> P2 (via `E5Res`). -/
theorem cell2_tie_E5 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hres : Cell2TieRes x)
    (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1) (hpq : 1 < oblX0 x 3 + oblX2 x 3) (hE : E5Res x F) :
    Gen.LexAny F := by
  obtain ⟨h346, h2⟩ := hE
  have h36 := z3_lt_z6_e F hO hr hq hpq hres.1 hres.2.2.2.2.1
  have h12 := z1_lt_z2_e F hO
  rcases lt_or_ge ⟪x 6, x 2 - x 0⟫ ⟪x 1, x 2 - x 0⟫ with h61 | h16
  · rcases lt_or_ge ⟪x 3, x 2 - x 0⟫ ⟪x 5, x 2 - x 0⟫ with h35 | h53
    · exact e5_P1' F h346 h61 h12 h35
    · exact e5_P1 F h346 h36 h61 (by linarith)
  · exact e5_P2 F h346 (h2 h16) h36 (z0_lt_z1_e F hO)

/-- **Cell-2 tie slice against the hole**: `E36` (025 DOWN at `x6 - x3`) or `E5` (given `E5Res`) closes it. -/
theorem cell2_tie_false (F : S0xFac 9 s0x_S24 x) (hH : Hole24 x F) (hB : BoxL1a x F) (hO : OB1 x)
    (hres : Cell2TieRes x) (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1) (hpq : 1 < oblX0 x 3 + oblX2 x 3)
    (hcr : oblX6 x 4 ≤ oblX6 x 3) (hE5 : E36Up025 x F → E5Res x F) : False :=
  hH.1.2.2.2.1 (cell2_tie_E5 F hO hres hr hq hpq
    (hE5 (Minimality.E36S.cell2_tie_E36_res_free F hH hB hO hres hr hq hpq hcr)))

end Minimality.C2Up025
