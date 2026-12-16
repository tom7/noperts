module

public import Minimality.Cell2Tie

@[expose] public section

/-!
# c2e36: the edge-36 view `b = x6 - x3` on the Cell-2 tie slice

Facets `236`, `346` are edge-on at `b`; tilt `d1 = ±(x6 - x1)` (`d2 = 0`).  Facet signs at `b` are metric-free
(`<N_t, x6 - x3> = f_t(x6) - f_t(x3)`): `016, 046, 126` UP, `0345, 235` DOWN, `012` UP iff `r > 1`, `025` DOWN is a
shape hypothesis.
* Q2 (`z4 < z0` at `b`): `U = {012,016,046,126,236,346}`, rim `3-4-0-2`; `RobUni` needs only `z0 < z2` (`z0_lt_z2_b36`).
* Q1 (`z0 <= z4` at `b`, including the tie): `U = {012,016,046,126}`, rim `0-2-6-4`; `RobUni` needs `z0 < z2` and
  `z2 < z6 ∨ z4 < z6` (`E36Row4`, named residual).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
open Minimality.LexCell Minimality.H24K.SAT Minimality.C2E9 Minimality.C2CrownA

namespace Minimality.C2E36

variable {x : Fin 7 → ℝ³}

/-! ## `RobUni` on a 4-cycle -/

/-- `RobUni` on `ZMod 4`: one of `z1, z3` above one of `z0, z2`, and one of `z0, z2` above one of `z1, z3`. -/
theorem robUni4_of {z : ZMod 4 → ℝ} (hA : z 0 < z 1 ∨ z 2 < z 1 ∨ z 0 < z 3 ∨ z 2 < z 3)
    (hB : z 1 < z 0 ∨ z 3 < z 0 ∨ z 1 < z 2 ∨ z 3 < z 2) : RobUni z := by
  intro B b c d hb hbc hcd hd
  have e1 : b = 1 := by omega
  have e2 : c = 2 := by omega
  have e3 : d = 3 := by omega
  subst e1 e2 e3
  rintro ⟨u1, u2, u3, u4⟩
  rcases (by decide : ∀ B : ZMod 4, B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3) B with rfl | rfl | rfl | rfl
  · change z 1 ≤ z 0 at u1; change z 1 ≤ z 2 at u2; change z 3 ≤ z 0 at u3; change z 3 ≤ z 2 at u4
    rcases hA with h | h | h | h <;> linarith
  · change z 2 ≤ z 1 at u1; change z 2 ≤ z 3 at u2; change z 0 ≤ z 1 at u3; change z 0 ≤ z 3 at u4
    rcases hB with h | h | h | h <;> linarith
  · change z 3 ≤ z 2 at u1; change z 3 ≤ z 0 at u2; change z 1 ≤ z 2 at u3; change z 1 ≤ z 0 at u4
    rcases hA with h | h | h | h <;> linarith
  · change z 0 ≤ z 3 at u1; change z 0 ≤ z 1 at u2; change z 2 ≤ z 3 at u3; change z 2 ≤ z 1 at u4
    rcases hB with h | h | h | h <;> linarith

/-! ## Facet signs at `b = x6 - x3` (metric-free) -/

theorem nb_eq (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, x 6 - x 3⟫ = F.f t (x 6) - F.f t (x 3) := (F.hN t _ _).symm

theorem n1_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 1, x 6 - x 3⟫ := by
  rw [nb_eq, F.zero 1 6 (by decide)]; linarith [F.neg 1 3 (by decide)]

theorem n4_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 4, x 6 - x 3⟫ := by
  rw [nb_eq, F.zero 4 6 (by decide)]; linarith [F.neg 4 3 (by decide)]

theorem n5_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 5, x 6 - x 3⟫ := by
  rw [nb_eq, F.zero 5 6 (by decide)]; linarith [F.neg 5 3 (by decide)]

theorem n3_neg (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 6 - x 3⟫ < 0 := by
  rw [nb_eq, F.zero 3 3 (by decide)]; linarith [F.neg 3 6 (by decide)]

theorem n6_neg (F : S0xFac 9 s0x_S24 x) : ⟪F.N 6, x 6 - x 3⟫ < 0 := by
  rw [nb_eq, F.zero 6 3 (by decide)]; linarith [F.neg 6 6 (by decide)]

theorem n7_b36_zero (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, x 6 - x 3⟫ = 0 := by
  rw [nb_eq, F.zero 7 6 (by decide), F.zero 7 3 (by decide)]; ring

theorem n8_b36_zero (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, x 6 - x 3⟫ = 0 := by
  rw [nb_eq, F.zero 8 6 (by decide), F.zero 8 3 (by decide)]; ring

/-- Tilt `d1 = x6 - x1`: `236` UP. -/
theorem n7_d1_pos36 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 7, x 6 - x 1⟫ := by
  rw [← F.hN, F.zero 7 6 (by decide)]; linarith [F.neg 7 1 (by decide)]

/-- Tilt `d1 = x6 - x1`: `346` UP. -/
theorem n8_d1_pos36 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, x 6 - x 1⟫ := by
  rw [← F.hN, F.zero 8 6 (by decide)]; linarith [F.neg 8 1 (by decide)]

/-- `012` at `b`: `<N_012, x6 - x3> = (1 - r) f_012(x6)`, UP iff `r > 1`. -/
theorem n0_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 0, x 6 - x 3⟫ = (1 - oblX6 x 3) * F.f 0 (x 6) := by
  have hrep := Minimality.Cell2LC.hrep x F 3
  have e := congrArg (fun v => ⟪F.N 0, v⟫) hrep
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [← F.hN, ← F.hN, ← F.hN, ← F.hN, F.zero 0 0 (by decide), F.zero 0 1 (by decide),
    F.zero 0 2 (by decide)] at e
  rw [nb_eq]
  linear_combination -e

theorem n0_pos (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) : 0 < ⟪F.N 0, x 6 - x 3⟫ := by
  rw [n0_eq]
  have h := F.neg 0 6 (by decide)
  nlinarith

/-! ## The depth row `z0 < z2` at `b` -/

theorem aux_e1 (e0 e2 : ℝ³) (w : ℝ) :
    ⟪e2 - e0, e0 + w • e2⟫ = (⟪e0, e2⟫ - ⟪e0, e0⟫) + w * (⟪e2, e2⟫ - ⟪e0, e2⟫) := by
  simp only [inner_add_right, inner_sub_left, real_inner_smul_right, real_inner_comm e0 e2]
  ring

theorem aux_e2 (e0 e2 e6 : ℝ³) (p q r w : ℝ) :
    ⟪(p • e0 + q • e2 + r • e6) - e0, e0 + w • e2⟫ =
      (p - 1) * (⟪e0, e0⟫ + w * ⟪e0, e2⟫) + q * (⟪e0, e2⟫ + w * ⟪e2, e2⟫) + r * (⟪e0, e6⟫ + w * ⟪e2, e6⟫) := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm e0 e2, real_inner_comm e0 e6, real_inner_comm e2 e6]
  ring

theorem aux_e3 (e0 e2 e6 : ℝ³) (p q r : ℝ) :
    ⟪e2 - e0, e6 - (p • e0 + q • e2 + r • e6)⟫ =
      -p * (⟪e0, e2⟫ - ⟪e0, e0⟫) - q * (⟪e2, e2⟫ - ⟪e0, e2⟫) + (1 - r) * (⟪e2, e6⟫ - ⟪e0, e6⟫) := by
  simp only [inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_right, real_inner_comm e0 e2]
  ring

/-- **Algebraic core of `z0 < z2` at `b`.**  Farkas identity (sympy Cramer, support tie, `z0 <= z3` at `b'`,
`G01 <= 0`, `G12 <= 0`, `G00 > 0`):
`r w T = -q (r + (r-1) w) tie + (r-1) w z30 + (r-1)(1+w)(r+(q-1)w)(-G01) + r w (r-1)(1+w)(-G12)
  + (1-q)(r-1)(1+w) G00 + (G00 - G01 (r w + r - w)) (w p - q - r + 1)`. -/
theorem t5_alg (e0 e2 e6 : ℝ³) (p q r w : ℝ) (hp : 0 < p) (hr : 1 < r) (hq : q < 1) (hpq : 1 < p + q)
    (hw0 : 0 < w) (hw : w * p = q + r - 1) (h01 : ⟪e0, e2⟫ ≤ 0) (h12 : ⟪e2, e6⟫ ≤ 0) (ha : 0 < ⟪e0, e0⟫)
    (htie : ⟪e2 - e0, e0 + w • e2⟫ = 0) (h30 : 0 ≤ ⟪(p • e0 + q • e2 + r • e6) - e0, e0 + w • e2⟫) :
    0 < ⟪e2 - e0, e6 - (p • e0 + q • e2 + r • e6)⟫ := by
  rw [aux_e1] at htie
  rw [aux_e2] at h30
  rw [aux_e3]
  set a := ⟪e0, e0⟫; set b := ⟪e0, e2⟫; set c := ⟪e2, e2⟫; set g := ⟪e0, e6⟫; set k := ⟪e2, e6⟫
  have hs : 0 < r + (q - 1) * w := by
    have h1 : p * (r + (q - 1) * w) = r * (p + q - 1) + (1 - q) ^ 2 := by linear_combination (q - 1) * hw
    have h2 : 0 < r * (p + q - 1) + (1 - q) ^ 2 := by nlinarith
    rw [← h1] at h2
    exact pos_of_mul_pos_right h2 hp.le
  have key : r * w * (-p * (b - a) - q * (c - b) + (1 - r) * (k - g)) =
      -q * (r + (r - 1) * w) * ((b - a) + w * (c - b)) +
      (r - 1) * w * ((p - 1) * (a + w * b) + q * (b + w * c) + r * (g + w * k)) +
      (r - 1) * (1 + w) * (r + (q - 1) * w) * (-b) + r * w * (r - 1) * (1 + w) * (-k) +
      (1 - q) * (r - 1) * (1 + w) * a + (a - b * r * w - b * r + b * w) * (w * p - q - r + 1) := by ring
  rw [htie, show w * p - q - r + 1 = 0 by linarith] at key
  have t1 : 0 ≤ (r - 1) * w * ((p - 1) * (a + w * b) + q * (b + w * c) + r * (g + w * k)) :=
    mul_nonneg (mul_nonneg (by linarith) hw0.le) h30
  have t2 : 0 ≤ (r - 1) * (1 + w) * (r + (q - 1) * w) * (-b) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hs.le) (by linarith)
  have t3 : 0 ≤ r * w * (r - 1) * (1 + w) * (-k) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hw0.le) (by linarith)) (by linarith)) (by linarith)
  have t4 : 0 < (1 - q) * (r - 1) * (1 + w) * a :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) ha
  have hrw : 0 < r * w := mul_pos (by linarith) hw0
  by_contra hn
  have := mul_nonpos_of_nonneg_of_nonpos hrw.le (not_lt.1 hn)
  nlinarith

/-- `ω3 X0(3) = X2(3) + X6(3) - 1`. -/
theorem omega3_mul_X0 (F : S0xFac 9 s0x_S24 x) : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
  have T := T24.M4.type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  unfold omega3; field_simp

theorem g00_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := by
  have hne : x 0 - x 1 ≠ 0 := by
    intro h
    have h0 : x 0 = x 1 := sub_eq_zero.1 h
    have z := F.zero 3 0 (by decide)
    have n := F.neg 3 1 (by decide)
    rw [h0] at z; linarith
  exact real_inner_self_pos.2 hne

/-- **Depth row `z0 < z2` at `b = x6 - x3`** on the tie (`OB1`, `r > 1`, `q < 1`, `p + q > 1`, `z0 <= z3` at `b'`). -/
theorem z0_lt_z2_b36 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1)
    (hpq : 1 < oblX0 x 3 + oblX2 x 3) (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫)
    (h03 : ⟪x 0, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫) : ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hrep := Minimality.Cell2LC.hrep x F 3
  have eb : bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [bE9, capView, one_smul, zero_smul, add_zero]
  have ex3 : x 3 = x 1 + (oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1)) := by
    rw [← hrep]; abel
  have h01 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := hO.1
  have h12 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.2
  have key := t5_alg (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (omega3 x)
    hp hr hq hpq (omega3_pos_of_r F hr) (omega3_mul_X0 F) h01 h12 (g00_pos F) ?_ ?_
  · have e1 : x 2 - x 1 - (x 0 - x 1) = x 2 - x 0 := by abel
    have e2 : x 6 - x 1 - (oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1)) =
        x 6 - x 3 := by rw [ex3]; abel
    rw [e1, e2, inner_sub_left] at key
    linarith
  · have e1 : x 2 - x 1 - (x 0 - x 1) = x 2 - x 0 := by abel
    rw [e1, ← eb, inner_sub_left, htie, sub_self]
  · have e1 : oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) - (x 0 - x 1) =
        x 3 - x 0 := by rw [ex3]; abel
    rw [e1, ← eb, inner_sub_left]
    linarith

/-! ## Rims -/

/-- Q2 rim `3-4-0-2`. -/
def cQ2 : ZMod 4 → Fin 7 := ![3, 4, 0, 2]
/-- Q1 rim `0-2-6-4`. -/
def cQ1 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]

theorem cQ2_inj : Function.Injective cQ2 := by decide
theorem cQ1_inj : Function.Injective cQ1 := by decide

theorem cQ2_cyc : S0xCycUD s0x_S24 cQ2 {0, 1, 4, 5, 7, 8} {2, 3, 6} := by decide +kernel
theorem cQ1_cyc : S0xCycUD s0x_S24 cQ1 {0, 1, 4, 5} {2, 3, 6, 7, 8} := by decide +kernel

/-! ## The two lex views -/

/-- **Q2** (`z4 < z0` at `b`): `236`, `346` lex UP (`d1 = x6 - x1`), rim `3-4-0-2`. -/
theorem e36_Q2 (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (h025 : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (h20 : ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) (h40 : ⟪x 4, x 6 - x 3⟫ < ⟪x 0, x 6 - x 3⟫) :
    Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (le_refl 4) cQ2_inj cQ2_cyc (x 6 - x 3) (x 6 - x 1) 0 ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (n0_pos F hr)
    · exact Or.inl (n1_pos F)
    · exact Or.inl (n4_pos F)
    · exact Or.inl (n5_pos F)
    · exact Or.inr ⟨n7_b36_zero F, Or.inl (n7_d1_pos36 F)⟩
    · exact Or.inr ⟨n8_b36_zero F, Or.inl (n8_d1_pos36 F)⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 h025)
    · exact Or.inl (neg_pos.2 (n3_neg F))
    · exact Or.inl (neg_pos.2 (n6_neg F))
  · apply robUni4_of
    · -- z(c0)=z3, z(c1)=z4, z(c2)=z0, z(c3)=z2: z0 < z2
      right; right; right
      show ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫
      exact h20
    · right; right; left
      show ⟪x 4, x 6 - x 3⟫ < ⟪x 0, x 6 - x 3⟫
      exact h40

/-- **Q1** (`z0 <= z4` at `b`, tie included): `236`, `346` lex DOWN (`d1 = x1 - x6`), rim `0-2-6-4`. -/
theorem e36_Q1 (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (h025 : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (h20 : ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫)
    (h6 : ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∨ ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) :
    Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (le_refl 4) cQ1_inj cQ1_cyc (x 6 - x 3) (x 1 - x 6) 0 ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (n0_pos F hr)
    · exact Or.inl (n1_pos F)
    · exact Or.inl (n4_pos F)
    · exact Or.inl (n5_pos F)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 h025)
    · exact Or.inl (neg_pos.2 (n3_neg F))
    · exact Or.inl (neg_pos.2 (n6_neg F))
    · refine Or.inr ⟨by rw [n7_b36_zero F, neg_zero], Or.inl ?_⟩
      have := n7_d1_pos36 F
      rw [← neg_sub, inner_neg_right, neg_neg]; exact this
    · refine Or.inr ⟨by rw [n8_b36_zero F, neg_zero], Or.inl ?_⟩
      have := n8_d1_pos36 F
      rw [← neg_sub, inner_neg_right, neg_neg]; exact this
  · apply robUni4_of
    · -- z(c0)=z0, z(c1)=z2, z(c2)=z6, z(c3)=z4: z0 < z2
      left
      show ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫
      exact h20
    · rcases h6 with h | h
      · right; right; left
        show ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫
        exact h
      · right; right; right
        show ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫
        exact h

/-! ## Assembly -/

/-- Named residual (Q1 and the tie): at `b = x6 - x3`, `z0 <= z4` forces `x6` above `x2` or `x4`. -/
def E36Row4 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 0, x 6 - x 3⟫ ≤ ⟪x 4, x 6 - x 3⟫ →
    ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∨ ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫

/-- Named residual: `025` not DOWN at `b = x6 - x3` (the E5 view handles it numerically). -/
def E36Up025 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop := 0 ≤ ⟪F.N 2, x 6 - x 3⟫

/-- **The edge-36 view on the Cell-2 tie slice.** -/
theorem cell2_tie_E36 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hres : Cell2TieRes x)
    (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1) (hpq : 1 < oblX0 x 3 + oblX2 x 3)
    (h025 : ⟪F.N 2, x 6 - x 3⟫ < 0) (hrow : E36Row4 x) : Gen.LexAny F := by
  have h20 := z0_lt_z2_b36 F hO hr hq hpq hres.1 hres.2.2.2.2.1
  rcases lt_or_ge ⟪x 4, x 6 - x 3⟫ ⟪x 0, x 6 - x 3⟫ with h40 | h04
  · exact e36_Q2 F hr h025 h20 h40
  · exact e36_Q1 F hr h025 h20 (hrow h04)

/-! ## The residual row `E36Row4` from six shape inequalities -/

/-- Gram bilinear form in the frame basis `e0, e2, e6` (`a b c d g k` = `G00 G01 G11 G22 G02 G12`). -/
def bf (a b c d g k u0 u2 u6 v0 v2 v6 : ℝ) : ℝ :=
  u0 * v0 * a + (u0 * v2 + u2 * v0) * b + u2 * v2 * c + (u0 * v6 + u6 * v0) * g + (u2 * v6 + u6 * v2) * k +
    u6 * v6 * d

theorem ip3e (e0 e2 e6 : ℝ³) (u0 u2 u6 v0 v2 v6 : ℝ) :
    ⟪u0 • e0 + u2 • e2 + u6 • e6, v0 • e0 + v2 • e2 + v6 • e6⟫ =
      bf ⟪e0, e0⟫ ⟪e0, e2⟫ ⟪e2, e2⟫ ⟪e6, e6⟫ ⟪e0, e6⟫ ⟪e2, e6⟫ u0 u2 u6 v0 v2 v6 := by
  simp only [bf, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm e0 e2, real_inner_comm e0 e6, real_inner_comm e2 e6]
  ring

/-- **Algebraic core of `E36Row4`** (Farkas certificate, sympy Cramer; support: tie, `z4 < z3` and `z6 <= z1` at
`b' = (1, w, 0)`, `z0 <= z4` at `b = (-p, -q, 1 - r)`, `¬ T3`, `¬ T4`):
`D1 D2 T4 + D1 S6 T3 = s4 p (b4 p - a4 q) tie + s4 p (p + q) h43 + s4 p S4 h61 + D1 S5 h04
  - D1 s4 (G01 p + G11 q + G12 (r - 1)) (w p - q - r + 1)`. -/
theorem row4_core (a b c d g k p q r w a4 b4 c4 : ℝ) (hp : 0 < p) (hpq : 0 < p + q)
    (hw : w * p = q + r - 1)
    (hs4 : 0 < a4 + b4 + c4 - 1) (hD1 : 0 < p + q - a4 - b4) (hD2 : 0 < (1 - a4) * (q + r - 1) + p * (b4 + c4))
    (hS4 : 0 ≤ (p + q) * (1 - c4) + (a4 + b4) * (r - 1)) (hS5 : 0 ≤ a4 * (q + r - 1) + p * (1 - b4 - c4))
    (hS6 : 0 ≤ (q + r - 1) * (a4 + c4 - 1) - p * b4)
    (htie : bf a b c d g k (-1) 1 0 1 w 0 = 0)
    (h43 : 0 < bf a b c d g k (p - a4) (q - b4) (r - c4) 1 w 0)
    (h61 : 0 ≤ bf a b c d g k 0 0 (-1) 1 w 0)
    (h04 : 0 ≤ bf a b c d g k (a4 - 1) b4 c4 (-p) (-q) (1 - r)) :
    0 < bf a b c d g k 0 (-1) 1 (-p) (-q) (1 - r) ∨ 0 < bf a b c d g k (-a4) (-b4) (1 - c4) (-p) (-q) (1 - r) := by
  set s4 := a4 + b4 + c4 - 1; set D1 := p + q - a4 - b4; set D2 := (1 - a4) * (q + r - 1) + p * (b4 + c4)
  set S4 := (p + q) * (1 - c4) + (a4 + b4) * (r - 1); set S5 := a4 * (q + r - 1) + p * (1 - b4 - c4)
  set S6 := (q + r - 1) * (a4 + c4 - 1) - p * b4
  have key : D1 * D2 * bf a b c d g k (-a4) (-b4) (1 - c4) (-p) (-q) (1 - r) +
      D1 * S6 * bf a b c d g k 0 (-1) 1 (-p) (-q) (1 - r) =
      s4 * p * (b4 * p - a4 * q) * bf a b c d g k (-1) 1 0 1 w 0 +
      s4 * p * (p + q) * bf a b c d g k (p - a4) (q - b4) (r - c4) 1 w 0 +
      s4 * p * S4 * bf a b c d g k 0 0 (-1) 1 w 0 + D1 * S5 * bf a b c d g k (a4 - 1) b4 c4 (-p) (-q) (1 - r) -
      D1 * s4 * (b * p + c * q + k * (r - 1)) * (w * p - q - r + 1) := by
    simp only [bf, s4, D1, D2, S4, S5, S6]; ring
  rw [htie, show w * p - q - r + 1 = 0 by linarith] at key
  by_contra hn
  obtain ⟨h3, h4⟩ := not_or.1 hn
  replace h3 := not_lt.1 h3
  replace h4 := not_lt.1 h4
  have l1 : D1 * D2 * bf a b c d g k (-a4) (-b4) (1 - c4) (-p) (-q) (1 - r) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hD1 hD2).le h4
  have l2 : D1 * S6 * bf a b c d g k 0 (-1) 1 (-p) (-q) (1 - r) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hD1.le hS6) h3
  have r1 : 0 < s4 * p * (p + q) * bf a b c d g k (p - a4) (q - b4) (r - c4) 1 w 0 :=
    mul_pos (mul_pos (mul_pos hs4 hp) hpq) h43
  have r2 : 0 ≤ s4 * p * S4 * bf a b c d g k 0 0 (-1) 1 w 0 :=
    mul_nonneg (mul_nonneg (mul_nonneg hs4.le hp.le) hS4) h61
  have r3 : 0 ≤ D1 * S5 * bf a b c d g k (a4 - 1) b4 c4 (-p) (-q) (1 - r) :=
    mul_nonneg (mul_nonneg hD1.le hS5) h04
  linarith

/-- The six shape inequalities of the `E36Row4` certificate (`p q r = X(3)`, `a4 b4 c4 = X(4)` in the frame at
`x1`).  SAMPLED: all hold (exact) on the 32,793 Cell-2 shapes of `w727/c2crown/in.txt`. -/
def E36Shape (x : Fin 7 → ℝ³) : Prop :=
  0 < oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 ∧
  0 < oblX0 x 3 + oblX2 x 3 - oblX0 x 4 - oblX2 x 4 ∧
  0 < (1 - oblX0 x 4) * (oblX2 x 3 + oblX6 x 3 - 1) + oblX0 x 3 * (oblX2 x 4 + oblX6 x 4) ∧
  0 ≤ (oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) + (oblX0 x 4 + oblX2 x 4) * (oblX6 x 3 - 1) ∧
  0 ≤ oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1) + oblX0 x 3 * (1 - oblX2 x 4 - oblX6 x 4) ∧
  0 ≤ (oblX2 x 3 + oblX6 x 3 - 1) * (oblX0 x 4 + oblX6 x 4 - 1) - oblX0 x 3 * oblX2 x 4

/-- **`E36Row4` from the shape inequalities** and the tie rows `z0 = z2`, `z4 < z3`, `z6 <= z1` at `b'`. -/
theorem e36Row4_of_shape (F : S0xFac 9 s0x_S24 x) (hS : E36Shape x)
    (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫) (h43 : ⟪x 4, bE9 x⟫ < ⟪x 3, bE9 x⟫)
    (h61 : ⟪x 6, bE9 x⟫ ≤ ⟪x 1, bE9 x⟫) : E36Row4 x := by
  intro h04
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have h3 := Minimality.Cell2LC.hrep x F 3
  have h4 := Minimality.Cell2LC.hrep x F 4
  set e0 := x 0 - x 1; set e2 := x 2 - x 1; set e6 := x 6 - x 1
  set p := oblX0 x 3; set q := oblX2 x 3; set r := oblX6 x 3
  set a4 := oblX0 x 4; set b4 := oblX2 x 4; set c4 := oblX6 x 4
  have ev : bE9 x = (1 : ℝ) • e0 + omega3 x • e2 + (0 : ℝ) • e6 := rfl
  have eb : x 6 - x 3 = (-p) • e0 + (-q) • e2 + (1 - r) • e6 := by
    rw [show x 6 - x 3 = e6 - (x 3 - x 1) by simp only [e6]; abel, h3]; module
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hS
  have key := row4_core ⟪e0, e0⟫ ⟪e0, e2⟫ ⟪e2, e2⟫ ⟪e6, e6⟫ ⟪e0, e6⟫ ⟪e2, e6⟫ p q r (omega3 x) a4 b4 c4 hp
    (by linarith) (omega3_mul_X0 F) s1 s2 s3 s4 s5 s6 ?_ ?_ ?_ ?_
  · rcases key with k | k
    · left
      have e : x 6 - x 2 = (0 : ℝ) • e0 + (-1 : ℝ) • e2 + (1 : ℝ) • e6 := by simp only [e2, e6]; module
      rw [← ip3e, ← e, ← eb, inner_sub_left] at k; linarith
    · right
      have e : x 6 - x 4 = (-a4) • e0 + (-b4) • e2 + (1 - c4) • e6 := by
        rw [show x 6 - x 4 = e6 - (x 4 - x 1) by simp only [e6]; abel, h4]; module
      rw [← ip3e, ← e, ← eb, inner_sub_left] at k; linarith
  · have e : x 2 - x 0 = (-1 : ℝ) • e0 + (1 : ℝ) • e2 + (0 : ℝ) • e6 := by simp only [e0, e2]; module
    rw [← ip3e, ← e, ← ev, inner_sub_left, htie, sub_self]
  · have e : x 3 - x 4 = (p - a4) • e0 + (q - b4) • e2 + (r - c4) • e6 := by
      rw [show x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) by abel, h3, h4]; module
    rw [← ip3e, ← e, ← ev, inner_sub_left]; linarith
  · have e : x 1 - x 6 = (0 : ℝ) • e0 + (0 : ℝ) • e2 + (-1 : ℝ) • e6 := by simp only [e6]; module
    rw [← ip3e, ← e, ← ev, inner_sub_left]; linarith
  · have e : x 4 - x 0 = (a4 - 1) • e0 + b4 • e2 + c4 • e6 := by
      rw [show x 4 - x 0 = (x 4 - x 1) - e0 by simp only [e0]; abel, h4]; module
    rw [← ip3e, ← e, ← eb, inner_sub_left]; linarith

/-- **The edge-36 view on the Cell-2 tie slice, residual-free form**: only the shape inequalities `E36Shape` and
`025` DOWN at `x6 - x3` remain as hypotheses beyond `Cell2TieRes` and the Cell-2 context. -/
theorem cell2_tie_E36_shape (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hres : Cell2TieRes x)
    (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1) (hpq : 1 < oblX0 x 3 + oblX2 x 3)
    (h025 : ⟪F.N 2, x 6 - x 3⟫ < 0) (hS : E36Shape x) : Gen.LexAny F :=
  cell2_tie_E36 F hO hres hr hq hpq h025
    (e36Row4_of_shape F hS hres.1 hres.2.2.2.2.2 hres.2.1.le)

/-- Against the hole: `Cell2TieRes` + context + `025` DOWN + `E36Shape` is impossible. -/
theorem hole24_false_E36 (F : S0xFac 9 s0x_S24 x) (hH : Hole24 x F) (hO : OB1 x) (hres : Cell2TieRes x)
    (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1) (hpq : 1 < oblX0 x 3 + oblX2 x 3)
    (h025 : ⟪F.N 2, x 6 - x 3⟫ < 0) (hS : E36Shape x) : False :=
  hH.1.2.2.2.1 (cell2_tie_E36_shape F hO hres hr hq hpq h025 hS)

/-! ## Two of the six shape inequalities are convexity facts -/

/-- Affine facet values in the frame at `x1`. -/
theorem f_rep (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    F.f t (x v) - F.f t (x 1) = oblX0 x v * (F.f t (x 0) - F.f t (x 1)) + oblX2 x v * (F.f t (x 2) - F.f t (x 1)) +
      oblX6 x v * (F.f t (x 6) - F.f t (x 1)) := by
  have e := congrArg (fun y => ⟪F.N t, y⟫) (Minimality.Cell2LC.hrep x F v)
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [F.hN, F.hN, F.hN, F.hN]; exact e

/-- `S1`: `X0(4) + X2(4) + X6(4) > 1` (facet `046` at `x2`). -/
theorem shapeS1 (F : S0xFac 9 s0x_S24 x) : 0 < oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 := by
  have T := T24.M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have e4 := f_rep F 4 4
  have e2 := f_rep F 4 2
  have h0 := F.zero 4 0 (by decide)
  have h4 := F.zero 4 4 (by decide)
  have h6 := F.zero 4 6 (by decide)
  have n1 := F.neg 4 1 (by decide)
  have n2 := F.neg 4 2 (by decide)
  rw [h4, h0, h6] at e4
  -- `0 = f1 (1 - a - c) + b (f2 - f1)`, so `b f2 = f1 (a + b + c - 1)`
  have key : oblX2 x 4 * F.f 4 (x 2) = F.f 4 (x 1) * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) := by
    linear_combination -e4
  by_contra hn
  have h1 : 0 ≤ F.f 4 (x 1) * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) :=
    mul_nonneg_of_nonpos_of_nonpos n1.le (not_lt.1 hn)
  nlinarith

/-- `S5`: `X0(4) (X2(3) + X6(3) - 1) + X0(3) (1 - X2(4) - X6(4)) > 0` (facet `236` at `x4`). -/
theorem shapeS5 (F : S0xFac 9 s0x_S24 x) :
    0 < oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1) + oblX0 x 3 * (1 - oblX2 x 4 - oblX6 x 4) := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have e3 := f_rep F 7 3
  have e4 := f_rep F 7 4
  have h2 := F.zero 7 2 (by decide)
  have h3 := F.zero 7 3 (by decide)
  have h6 := F.zero 7 6 (by decide)
  have n1 := F.neg 7 1 (by decide)
  have n4 := F.neg 7 4 (by decide)
  rw [h3, h2, h6] at e3
  rw [h2, h6] at e4
  have key : oblX0 x 3 * F.f 7 (x 4) =
      F.f 7 (x 1) * (oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1) + oblX0 x 3 * (1 - oblX2 x 4 - oblX6 x 4)) := by
    linear_combination oblX0 x 3 * e4 - oblX0 x 4 * e3
  by_contra hn
  have h1 : 0 ≤ F.f 7 (x 1) *
      (oblX0 x 4 * (oblX2 x 3 + oblX6 x 3 - 1) + oblX0 x 3 * (1 - oblX2 x 4 - oblX6 x 4)) :=
    mul_nonneg_of_nonpos_of_nonpos n1.le (not_lt.1 hn)
  nlinarith

/-- The four shape inequalities NOT derived (`D1`, `D2`, `S4`, `S6`).  SAMPLED: all hold (exact) on the 32,793 Cell-2
shapes of `w727/c2crown/in.txt` (minima 0.335, 0.498, 0.0016, 0.113).  `S4` follows from `X6(4) <= 1` (with `r > 1`). -/
def E36Shape4 (x : Fin 7 → ℝ³) : Prop :=
  0 < oblX0 x 3 + oblX2 x 3 - oblX0 x 4 - oblX2 x 4 ∧
  0 < (1 - oblX0 x 4) * (oblX2 x 3 + oblX6 x 3 - 1) + oblX0 x 3 * (oblX2 x 4 + oblX6 x 4) ∧
  0 ≤ (oblX0 x 3 + oblX2 x 3) * (1 - oblX6 x 4) + (oblX0 x 4 + oblX2 x 4) * (oblX6 x 3 - 1) ∧
  0 ≤ (oblX2 x 3 + oblX6 x 3 - 1) * (oblX0 x 4 + oblX6 x 4 - 1) - oblX0 x 3 * oblX2 x 4

theorem e36Shape_of (F : S0xFac 9 s0x_S24 x) (h : E36Shape4 x) : E36Shape x :=
  ⟨shapeS1 F, h.1, h.2.1, h.2.2.1, (shapeS5 F).le, h.2.2.2⟩

/-- **Most general form** (only the rows the certificates use): tie `z0 = z2`, `z0 <= z3`, `z4 < z3`, `z6 <= z1` at
`b'`; `OB1`; `r > 1`, `q < 1`, `p + q > 1`; `025` DOWN at `x6 - x3`; `E36Shape4`. -/
theorem e36_lexAny (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (htie : ⟪x 0, bE9 x⟫ = ⟪x 2, bE9 x⟫) (h03 : ⟪x 0, bE9 x⟫ ≤ ⟪x 3, bE9 x⟫)
    (h43 : ⟪x 4, bE9 x⟫ < ⟪x 3, bE9 x⟫) (h61 : ⟪x 6, bE9 x⟫ ≤ ⟪x 1, bE9 x⟫)
    (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1) (hpq : 1 < oblX0 x 3 + oblX2 x 3)
    (h025 : ⟪F.N 2, x 6 - x 3⟫ < 0) (hS : E36Shape4 x) : Gen.LexAny F := by
  have h20 := z0_lt_z2_b36 F hO hr hq hpq htie h03
  rcases lt_or_ge ⟪x 4, x 6 - x 3⟫ ⟪x 0, x 6 - x 3⟫ with h40 | h04
  · exact e36_Q2 F hr h025 h20 h40
  · exact e36_Q1 F hr h025 h20 (e36Row4_of_shape F (e36Shape_of F hS) htie h43 h61 h04)

/-- The Cell-2 tie slice against the hole: `Cell2TieRes` + context + `025` DOWN + `E36Shape4` is impossible. -/
theorem cell2_tie_E36_false (F : S0xFac 9 s0x_S24 x) (hH : Hole24 x F) (hO : OB1 x) (hres : Cell2TieRes x)
    (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1) (hpq : 1 < oblX0 x 3 + oblX2 x 3)
    (h025 : ⟪F.N 2, x 6 - x 3⟫ < 0) (hS : E36Shape4 x) : False :=
  hH.1.2.2.2.1 (e36_lexAny F hO hres.1 hres.2.2.2.2.1 hres.2.2.2.2.2 hres.2.1.le hr hq hpq h025 hS)

/-- **Residual form**: on the hole, `Cell2TieRes` + context + `E36Shape4` leaves only `025` not DOWN at `x6 - x3`. -/
theorem cell2_tie_E36_res (F : S0xFac 9 s0x_S24 x) (hH : Hole24 x F) (hO : OB1 x) (hres : Cell2TieRes x)
    (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 < 1) (hpq : 1 < oblX0 x 3 + oblX2 x 3) (hS : E36Shape4 x) :
    E36Up025 x F := by
  by_contra h
  exact cell2_tie_E36_false F hH hO hres hr hq hpq (lt_of_not_ge h) hS

end Minimality.C2E36
