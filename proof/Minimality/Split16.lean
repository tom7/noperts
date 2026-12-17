module

public import Minimality.EdgeOrbitMirror

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.Split
open Minimality.T24.Kenobi Minimality.H24K.SAT Minimality.LexCell Minimality.A584
open Minimality.T24.Sym Minimality.EdgeOrbit Minimality.T24

namespace Minimality.Split16

variable {x : Fin 7 → ℝ³}

/-! ### Section 1: pure algebra -/

/-- (3): `w (z3 - z6) = q (w z2 + z0) + (r - 1) (w z6 + z0)`; with `z0 = -F`, `z2 = E`, `z6 = L`. -/
theorem z3_gt_z6_pure {p q r w z0 z2 z6 : ℝ} (hw : 0 < w) (hq : 0 < q) (hr : 1 ≤ r)
    (hwp : w * p = q + r - 1) (h2B : 0 < z0 + w * z2) (h2C : 0 ≤ z0 + w * z6) :
    z6 < p * z0 + q * z2 + r * z6 := by
  have key : w * (p * z0 + q * z2 + r * z6 - z6) = q * (z0 + w * z2) + (r - 1) * (z0 + w * z6) := by
    linear_combination z0 * hwp
  have : 0 < w * (p * z0 + q * z2 + r * z6 - z6) := by
    rw [key]; nlinarith [mul_pos hq h2B, mul_nonneg (sub_nonneg.2 hr) h2C]
  have := pos_of_mul_pos_right this hw.le
  linarith

example : (1 : ℝ) < (1 : ℝ) * (-1) + (1 / 2) * 2 + (3 / 2) * 1 := by
  have := z3_gt_z6_pure (p := 1) (q := 1 / 2) (r := 3 / 2) (w := 1) (z0 := -1) (z2 := 2) (z6 := 1)
    one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- `z0 < 0 < min (z2, z6)` from (2) and `F = -z0 > 0`. -/
theorem z_signs_pure {w z0 z2 z6 : ℝ} (hw : 0 < w) (hF : z0 < 0) (h2B : 0 < z0 + w * z2)
    (h2C : 0 ≤ z0 + w * z6) : 0 < z2 ∧ 0 < z6 := by
  constructor
  · by_contra h; push Not at h; nlinarith [mul_nonneg hw.le (neg_nonneg.2 h)]
  · by_contra h; push Not at h; nlinarith [mul_nonneg hw.le (neg_nonneg.2 h)]

example : (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 :=
  z_signs_pure (w := 1) (z0 := -1) (z2 := 2) (z6 := 1) one_pos (by norm_num) (by norm_num) (by norm_num)

/-- depth at a frame vector: linearity in the oblique coordinates. -/
theorem z_rep16 (F : S0xFac 9 s0x_S24 x) (N : ℝ³) (v : Fin 7) :
    ⟪x v - x 1, N⟫ = oblX0 x v * ⟪x 0 - x 1, N⟫ + oblX2 x v * ⟪x 2 - x 1, N⟫ +
      oblX6 x v * ⟪x 6 - x 1, N⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have h : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
    have := T.rep v
    calc x v - x 1 = (x 1 + oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
        oblX6 x v • (x 6 - x 1)) - x 1 := by rw [← this]
      _ = _ := by abel
  rw [h, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]

theorem omega3_mul16 (F : S0xFac 9 s0x_S24 x) :
    omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by
  have T := Minimality.T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  unfold omega3; field_simp

/-- **Sec. 1 (3)**: at any view `N`: `z3 > z6`, from `r ≥ 1`, `ω3 > 0` and the two linear facts (2),
`N·(A + ω B) > 0`, `N·(A + ω C) ≥ 0` (`A = x0 - x1`, `B = x2 - x1`, `C = x6 - x1`).
Needs neither axis test, nor `d < 1`. -/
theorem z3_gt_z6 (F : S0xFac 9 s0x_S24 x) (N : ℝ³) (hw : 0 < omega3 x) (hr : 1 ≤ oblX6 x 3)
    (h2B : 0 < ⟪(x 0 - x 1) + omega3 x • (x 2 - x 1), N⟫)
    (h2C : 0 ≤ ⟪(x 0 - x 1) + omega3 x • (x 6 - x 1), N⟫) :
    ⟪x 6, N⟫ < ⟪x 3, N⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  rw [inner_add_left, real_inner_smul_left] at h2B h2C
  have := z3_gt_z6_pure (p := oblX0 x 3) (r := oblX6 x 3) hw hq hr (omega3_mul16 F)
    h2B h2C
  have e := z_rep16 F N 3
  have e6 : ⟪x 6 - x 1, N⟫ = ⟪x 6 - x 1, N⟫ := rfl
  rw [← e] at this
  rw [inner_sub_left] at this e6
  simp only [inner_sub_left] at this ⊢
  linarith

/-- **Sec. 1 (signs)**: with `d < 1`, `OB1`: `z0 < 0 < min (z2, z6)` at `N = x5 - x0`, i.e.
`x0 < x1 < x2, x6` in depth. -/
theorem z_signs (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hw : 0 < omega3 x) (hd : oblX0 x 5 < 1)
    (h2B : 0 < ⟪(x 0 - x 1) + omega3 x • (x 2 - x 1), x 5 - x 0⟫)
    (h2C : 0 ≤ ⟪(x 0 - x 1) + omega3 x • (x 6 - x 1), x 5 - x 0⟫) :
    ⟪x 0, x 5 - x 0⟫ < ⟪x 1, x 5 - x 0⟫ ∧ ⟪x 1, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫ ∧
      ⟪x 1, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫ := by
  have he := EdgeOrbitMirror.apex_x2_pos F (v := 5) (by decide)
  have hf := EdgeOrbitMirror.apex_x6_pos F (v := 5) (by decide)
  have hF := EdgeOrbitMirror.apex_inner_pos F hO hd he hf
  rw [inner_add_left, real_inner_smul_left] at h2B h2C
  have e0 : ⟪x 0 - x 1, x 5 - x 0⟫ = -⟪x 1 - x 0, x 5 - x 0⟫ := by
    rw [← inner_neg_left]; congr 1; abel
  rw [e0] at h2B h2C
  obtain ⟨a, b⟩ := z_signs_pure (z0 := -⟪x 1 - x 0, x 5 - x 0⟫) hw (by linarith) h2B h2C
  simp only [inner_sub_left] at a b hF
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### Section 2: the height function of edge `6 -> 1` -/

/-- `H(y) = e y_A + u y_B`, `e = oblX2 x 5`, `u = 1 - oblX0 x 5`. -/
noncomputable def hh (x : Fin 7 → ℝ³) (v : Fin 7) : ℝ :=
  oblX2 x 5 * oblX0 x v + (1 - oblX0 x 5) * oblX2 x v

/-- `Z = D e - b u`. -/
noncomputable def ZZ (x : Fin 7 → ℝ³) : ℝ :=
  (1 - oblX0 x 4) * oblX2 x 5 - oblX2 x 4 * (1 - oblX0 x 5)

theorem det3_hh (F : S0xFac 9 s0x_S24 x) (v w : Fin 7) :
    Minimality.Split.det3 (x v - x w) (x 1 - x 6) (x 5 - x 0) =
      (hh x v - hh x w) * Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hrep : ∀ v w : Fin 7, x v - x w = (oblX0 x v - oblX0 x w) • (x 0 - x 1) +
      (oblX2 x v - oblX2 x w) • (x 2 - x 1) + (oblX6 x v - oblX6 x w) • (x 6 - x 1) := by
    intro v w
    have h1 := T.rep v
    have h2 := T.rep w
    calc x v - x w = (x 1 + oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1)) -
          (x 1 + oblX0 x w • (x 0 - x 1) + oblX2 x w • (x 2 - x 1) + oblX6 x w • (x 6 - x 1)) := by
          rw [← h1, ← h2]
      _ = _ := by module
  have h16 : x 1 - x 6 = (-1 : ℝ) • (x 6 - x 1) := by module
  rw [hrep v w, hrep 5 0, h16, T.oblX0_zero', Type24.oblX2_zero' (x := x), Type24.oblX6_zero (x := x)]
  unfold hh
  simp only [Minimality.Split.det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

theorem hh_one : hh x 1 = 0 := by
  unfold hh; simp [oblX0, oblX2, vol3]

theorem hh_two (F : S0xFac 9 s0x_S24 x) : hh x 2 = 1 - oblX0 x 5 := by
  have T := Minimality.T24.M4.type24OfFac F
  unfold hh; rw [Type24.oblX0_two (x := x), T.oblX2_two]; ring

theorem hh_six (F : S0xFac 9 s0x_S24 x) : hh x 6 = 0 := by
  have T := Minimality.T24.M4.type24OfFac F
  unfold hh; rw [Type24.oblX0_six (x := x), Type24.oblX2_six (x := x)]; ring

theorem hh_five : hh x 5 = oblX2 x 5 := by
  unfold hh; ring

theorem hh_diffs (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    hh x 3 - hh x 5 = -(s * ZZ x) ∧ hh x 4 - hh x 3 = -((1 - s) * ZZ x) ∧
      hh x 4 = oblX2 x 5 * oblX0 x 4 + (1 - oblX0 x 5) * oblX2 x 4 ∧
      hh x 3 = oblX2 x 5 * oblX0 x 3 + (1 - oblX0 x 5) * oblX2 x 3 := by
  obtain ⟨m0, m1, -⟩ := lemM3 F hs ht hM
  refine ⟨?_, ?_, rfl, rfl⟩
  · unfold hh ZZ
    linear_combination (oblX2 x 5) * m0 + (1 - oblX0 x 5) * m1
  · unfold hh ZZ
    linear_combination (-(oblX2 x 5)) * m0 - (1 - oblX0 x 5) * m1

/-- The row lemma: `σ = -δ`. -/
theorem rowfin16 (F : S0xFac 9 s0x_S24 x) (vi vi1 vj : Fin 7)
    (h : 0 < (⟪x vj, x 5 - x 0⟫ - ⟪x 5, x 5 - x 0⟫) * (hh x vi - hh x vi1)) :
    0 < -Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) *
      (⟪x vj - x 5, x 5 - x 0⟫ * Minimality.Split.det3 (x vi1 - x vi) (x 1 - x 6) (x 5 - x 0)) := by
  have hδ := EdgeOrbit.det3_ne F
  rw [det3_hh F, inner_sub_left]
  have e : -Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) *
      ((⟪x vj, x 5 - x 0⟫ - ⟪x 5, x 5 - x 0⟫) * ((hh x vi1 - hh x vi) *
        Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1))) =
      Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ^ 2 *
        ((⟪x vj, x 5 - x 0⟫ - ⟪x 5, x 5 - x 0⟫) * (hh x vi - hh x vi1)) := by ring
  rw [e]; exact mul_pos (by positivity) h

/-- the six-rim `1-2-5-3-4-6`, edge `6 -> 1` (index 5), corner `5` (index 2). -/
theorem splitRows16_lt (F : S0xFac 9 s0x_S24 x)
    (r12 : hh x 1 < hh x 2) (r25 : hh x 2 < hh x 5) (r53 : hh x 3 < hh x 5)
    (r34 : hh x 4 < hh x 3) (r46 : hh x 6 < hh x 4)
    (d1 : ⟪x 1, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫) (d2 : ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (d3 : ⟪x 5, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫) (d4 : ⟪x 5, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫)
    (d6 : ⟪x 5, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫) :
    SplitRows (fun i => x (rimEO i)) (x 5 - x 0) 5 2
      (-Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) := by
  have hZ : ∀ z : ZMod 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
  intro i j hi hj hjc
  rcases hZ i with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hj with rfl | rfl
    · exact rowfin16 F 1 2 1 (mul_pos_of_neg_of_neg (sub_neg.2 d1) (sub_neg.2 r12))
    · exact rowfin16 F 1 2 2 (mul_pos_of_neg_of_neg (sub_neg.2 d2) (sub_neg.2 r12))
  · rcases hj with rfl | rfl
    · exact rowfin16 F 2 5 2 (mul_pos_of_neg_of_neg (sub_neg.2 d2) (sub_neg.2 r25))
    · exact absurd (by decide) hjc
  · rcases hj with rfl | rfl
    · exact absurd rfl hjc
    · exact rowfin16 F 5 3 3 (mul_pos (sub_pos.2 d3) (sub_pos.2 r53))
  · rcases hj with rfl | rfl
    · exact rowfin16 F 3 4 3 (mul_pos (sub_pos.2 d3) (sub_pos.2 r34))
    · exact rowfin16 F 3 4 4 (mul_pos (sub_pos.2 d4) (sub_pos.2 r34))
  · rcases hj with rfl | rfl
    · exact rowfin16 F 4 6 4 (mul_pos (sub_pos.2 d4) (sub_pos.2 r46))
    · exact rowfin16 F 4 6 6 (mul_pos (sub_pos.2 d6) (sub_pos.2 r46))
  · exact absurd rfl hi

/-! ### The five-rim for `s > 1` -/

def UGT : Finset (Fin 9) := {5, 6, 7}
def DGT : Finset (Fin 9) := {0, 1, 2, 3, 4, 8}

/-- The rim `1-2-5-3-6`. -/
def rimGT : ZMod 5 → Fin 7 := ![1, 2, 5, 3, 6]

theorem rimGT_inj : Function.Injective rimGT := by
  intro i j h
  have hZ : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl | rfl <;>
    rcases hZ j with rfl | rfl | rfl | rfl | rfl <;> simp_all [rimGT]

theorem rimGT_cyc : S0xCycUD s0x_S24 rimGT UGT DGT := by
  unfold UGT DGT; decide +kernel

theorem rimGT_cycOK : S0xCycOK s0x_S24 rimGT (fun t => decide (t ∈ UGT)) := by
  unfold UGT; decide +kernel

theorem splitRows16_gt (F : S0xFac 9 s0x_S24 x)
    (r12 : hh x 1 < hh x 2) (r25 : hh x 2 < hh x 5) (r53 : hh x 3 < hh x 5) (r36 : hh x 6 < hh x 3)
    (d1 : ⟪x 1, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫) (d2 : ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (d3 : ⟪x 5, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫) (d6 : ⟪x 5, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫) :
    SplitRows (fun i => x (rimGT i)) (x 5 - x 0) 4 2
      (-Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) := by
  have hZ : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  intro i j hi hj hjc
  rcases hZ i with rfl | rfl | rfl | rfl | rfl
  · rcases hj with rfl | rfl
    · exact rowfin16 F 1 2 1 (mul_pos_of_neg_of_neg (sub_neg.2 d1) (sub_neg.2 r12))
    · exact rowfin16 F 1 2 2 (mul_pos_of_neg_of_neg (sub_neg.2 d2) (sub_neg.2 r12))
  · rcases hj with rfl | rfl
    · exact rowfin16 F 2 5 2 (mul_pos_of_neg_of_neg (sub_neg.2 d2) (sub_neg.2 r25))
    · exact absurd (by decide) hjc
  · rcases hj with rfl | rfl
    · exact absurd rfl hjc
    · exact rowfin16 F 5 3 3 (mul_pos (sub_pos.2 d3) (sub_pos.2 r53))
  · rcases hj with rfl | rfl
    · exact rowfin16 F 3 6 3 (mul_pos (sub_pos.2 d3) (sub_pos.2 r36))
    · exact rowfin16 F 3 6 6 (mul_pos (sub_pos.2 d6) (sub_pos.2 r36))
  · exact absurd rfl hi

/-! ### Facings for `s > 1` at `(N, W) = (x5 - x0, x1 - x0)`: facet 8 is down -/

theorem eo_n8_gt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t) (hs1 : 1 < s)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : ⟪F.N 8, x 5 - x 0⟫ < 0 := by
  have e := congrArg (fun w => ⟪F.N 8, w⟫) hM
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [← F.hN 8 (x 3) (x 0), ← F.hN 8 (x 4) (x 0), ← F.hN 8 (x 5) (x 0), F.zero 8 3 (by decide),
    F.zero 8 4 (by decide)] at e
  have h0 := F.neg 8 0 (by decide)
  rw [← F.hN]
  nlinarith [mul_pos (sub_pos.2 hs1) (neg_pos.2 h0)]

theorem wo_n8_aux : True := trivial

theorem facing_ok_gt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t) (hs1 : 1 < s)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd : oblX0 x 5 < 1) (hω : 0 < omega3 x) (he : 0 < oblX2 x 5) (hf : 0 < oblX6 x 5) :
    (∀ t' ∈ UGT, LexPos3 ⟪F.N t', x 5 - x 0⟫ ⟪F.N t', x 1 - x 0⟫ ⟪F.N t', 0⟫) ∧
    (∀ t' ∈ DGT, LexPos3 (-⟪F.N t', x 5 - x 0⟫) (-⟪F.N t', x 1 - x 0⟫) (-⟪F.N t', 0⟫)) := by
  constructor
  · intro t' ht'
    simp only [UGT, Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl
    · exact Or.inl (eo_n5 F hd)
    · exact Or.inl (eo_n6 F)
    · exact Or.inl (eo_n7 F hd hω he hf)
  · intro t' ht'
    simp only [DGT, Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 (eo_n0 F))
    · exact Or.inl (neg_pos.2 (eo_n1 F))
    · exact Or.inr ⟨by rw [eo_n2 F, neg_zero], Or.inl (neg_pos.2 (wo_n2 F))⟩
    · exact Or.inr ⟨by rw [eo_n3 F, neg_zero], Or.inl (neg_pos.2 (wo_n3 F))⟩
    · exact Or.inl (neg_pos.2 (eo_n4 F))
    · exact Or.inl (neg_pos.2 (eo_n8_gt F ht hs1 hM))

theorem facingOK_gt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t) (hs1 : 1 < s)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd : oblX0 x 5 < 1) (hω : 0 < omega3 x) (he : 0 < oblX2 x 5) (hf : 0 < oblX6 x 5) :
    S0xFacOK F (fun t' => decide (t' ∈ UGT)) (x 5 - x 0) (x 1 - x 0) := by
  obtain ⟨hU, hD⟩ := facing_ok_gt F ht hs1 hM hd hω he hf
  intro t'
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hU t' (by simpa using h)
    rcases this with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd h3 (by simp)
  · have hm : t' ∈ DGT := by
      have : t' ∉ UGT := by simpa using h
      revert this; revert t'; decide
    have := hD t' hm
    rcases this with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd h3 (by simp)

/-! ### Sec. 2: the split (5), corrected -/

/-- `s < 1`, rim `1-2-5-3-4-6`, edge `6 -> 1`, corner `5`.  Depth hypotheses
`z1, z2 < z5 < z3, z4, z6` (Astra's `z2 > z5 > ...` fails the rows, see the report). -/
theorem split16_lt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hs1 : s < 1)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd : oblX0 x 5 < 1) (hω : 0 < omega3 x) (hue : 1 - oblX0 x 5 < oblX2 x 5) (hZ : 0 < ZZ x)
    (d1 : ⟪x 1, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫) (d2 : ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (d3 : ⟪x 5, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫) (d4 : ⟪x 5, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫)
    (d6 : ⟪x 5, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫) : Gen.SplitAny F := by
  have T := Minimality.T24.M4.type24OfFac F
  have he := EdgeOrbitMirror.apex_x2_pos F (v := 5) (by decide)
  have hf := EdgeOrbitMirror.apex_x6_pos F (v := 5) (by decide)
  have ha : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hu : 0 < 1 - oblX0 x 5 := by linarith
  obtain ⟨h53, h34, h4, -⟩ := hh_diffs F hs ht hM
  have r12 : hh x 1 < hh x 2 := by rw [hh_one, hh_two F]; exact hu
  have r25 : hh x 2 < hh x 5 := by rw [hh_two F, hh_five]; exact hue
  have r53 : hh x 3 < hh x 5 := by nlinarith [mul_pos hs hZ]
  have r34 : hh x 4 < hh x 3 := by nlinarith [mul_pos (sub_pos.2 hs1) hZ]
  have r46 : hh x 6 < hh x 4 := by
    rw [hh_six F, h4]; nlinarith [mul_pos he ha, mul_pos hu hb]
  exact ⟨6, inferInstance, rimEO, fun t' => decide (t' ∈ UEO), x 5 - x 0, x 1 - x 0, 5, 2,
    -Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1), by norm_num, rimEO_inj, rimEO_cycOK,
    facingOK F ht hs1 hM hd hω he hf, by decide, by decide,
    splitRows16_lt F r12 r25 r53 r34 r46 d1 d2 d3 d4 d6⟩

/-- `s > 1`, rim `1-2-5-3-6`. -/
theorem split16_gt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hs1 : 1 < s)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd : oblX0 x 5 < 1) (hω : 0 < omega3 x) (hue : 1 - oblX0 x 5 < oblX2 x 5) (hZ : 0 < ZZ x)
    (d1 : ⟪x 1, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫) (d2 : ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (d3 : ⟪x 5, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫)
    (d6 : ⟪x 5, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫) : Gen.SplitAny F := by
  have T := Minimality.T24.M4.type24OfFac F
  have he := EdgeOrbitMirror.apex_x2_pos F (v := 5) (by decide)
  have hf := EdgeOrbitMirror.apex_x6_pos F (v := 5) (by decide)
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hu : 0 < 1 - oblX0 x 5 := by linarith
  obtain ⟨h53, -, -, h3⟩ := hh_diffs F hs ht hM
  have r12 : hh x 1 < hh x 2 := by rw [hh_one, hh_two F]; exact hu
  have r25 : hh x 2 < hh x 5 := by rw [hh_two F, hh_five]; exact hue
  have r53 : hh x 3 < hh x 5 := by nlinarith [mul_pos hs hZ]
  have r36 : hh x 6 < hh x 3 := by
    rw [hh_six F, h3]; nlinarith [mul_pos he hp, mul_pos hu hq]
  exact ⟨5, inferInstance, rimGT, fun t' => decide (t' ∈ UGT), x 5 - x 0, x 1 - x 0, 4, 2,
    -Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1), by norm_num, rimGT_inj, rimGT_cycOK,
    facingOK_gt F ht hs1 hM hd hω he hf, by decide, by decide,
    splitRows16_gt F r12 r25 r53 r36 d1 d2 d3 d6⟩

/-! ### Sec. 2 (7): `s > 1`, `z5 > z2` gives LexAny -/

theorem lexAny_gt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t) (hs1 : 1 < s)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd : oblX0 x 5 < 1) (hω : 0 < omega3 x) (he : 0 < oblX2 x 5) (hf : 0 < oblX6 x 5)
    (h12 : ⟪x 1, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫) (h25 : ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    (h16 : ⟪x 1, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫) (h63 : ⟪x 6, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫) :
    Gen.LexAny F := by
  obtain ⟨hU, hD⟩ := facing_ok_gt F ht hs1 hM hd hω he hf
  refine ⟨5, inferInstance, rimGT, UGT, DGT, x 5 - x 0, x 1 - x 0, 0, by norm_num, rimGT_inj,
    rimGT_cyc, hU, hD, ?_⟩
  exact T24.ViewGen.robUniLex_of_cnf _ [[(0, 1)], [(1, 2)], [(0, 4)], [(4, 3)]]
    ⟨Or.inl (sub_pos.2 h12), Or.inl (sub_pos.2 h25), Or.inl (sub_pos.2 h16), Or.inl (sub_pos.2 h63)⟩
    (by decide)


/-! ### Combined residues (sec. 1 + 2) -/

theorem hue_of_cbar (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) : 1 - oblX0 x 5 < oblX2 x 5 := by
  have hf := EdgeOrbitMirror.apex_x6_pos F (v := 5) (by decide)
  have h := hC.2.2.1
  unfold omega5 at h
  have := (div_pos_iff_of_pos_right hf).1 h
  linarith

/-- `s > 1`: the residue after (7) is `z5 ≤ z2`. -/
theorem residue_gt (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x) {s t : ℝ}
    (ht : 0 < t) (hs1 : 1 < s)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hr : 1 ≤ oblX6 x 3)
    (hd : oblX0 x 5 < 1)
    (h2B : 0 < ⟪(x 0 - x 1) + omega3 x • (x 2 - x 1), x 5 - x 0⟫)
    (h2C : 0 ≤ ⟪(x 0 - x 1) + omega3 x • (x 6 - x 1), x 5 - x 0⟫)
    (hnL : ¬ Gen.LexAny F) : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ := by
  by_contra h
  push Not at h
  have he := EdgeOrbitMirror.apex_x2_pos F (v := 5) (by decide)
  have hf := EdgeOrbitMirror.apex_x6_pos F (v := 5) (by decide)
  obtain ⟨-, h12, h16⟩ := z_signs F hO hC.1 hd h2B h2C
  exact hnL (lexAny_gt F ht hs1 hM hd hC.1 he hf h12 h h16 (z3_gt_z6 F _ hC.1 hr h2B h2C))

/-- `s < 1`: the residue after the corrected split (5). -/
theorem residue_lt (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hs1 : s < 1)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hr : 1 ≤ oblX6 x 3)
    (hd : oblX0 x 5 < 1)
    (h2B : 0 < ⟪(x 0 - x 1) + omega3 x • (x 2 - x 1), x 5 - x 0⟫)
    (h2C : 0 ≤ ⟪(x 0 - x 1) + omega3 x • (x 6 - x 1), x 5 - x 0⟫)
    (hnS : ¬ Gen.SplitAny F) :
    ZZ x ≤ 0 ∨ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 1, x 5 - x 0⟫ ∨ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∨
      ⟪x 4, x 5 - x 0⟫ ≤ ⟪x 5, x 5 - x 0⟫ ∨ ⟪x 6, x 5 - x 0⟫ ≤ ⟪x 5, x 5 - x 0⟫ := by
  by_contra h
  push Not at h
  obtain ⟨hZ, d1, d2, d4, d6⟩ := h
  have h63 := z3_gt_z6 F _ hC.1 hr h2B h2C
  exact hnS (split16_lt F hs ht hs1 hM hd hC.1 (hue_of_cbar F hC) hZ d1 d2 (by linarith) d4 d6)


/-! ### Sec. 3: the one-parameter family `N_lam = (x5 - x0) + lam (x2 - x0)` -/

/-- `N_lam = N + lam (B - A)`. -/
noncomputable def Nl (x : Fin 7 → ℝ³) (lam : ℝ) : ℝ³ := (x 5 - x 0) + lam • (x 2 - x 0)

/-- `H_lam(y) = (e + lam) y_A + (u + lam) y_B`. -/
noncomputable def hhl (x : Fin 7 → ℝ³) (lam : ℝ) (v : Fin 7) : ℝ :=
  (oblX2 x 5 + lam) * oblX0 x v + (1 - oblX0 x 5 + lam) * oblX2 x v

theorem det3_hhl (F : S0xFac 9 s0x_S24 x) (lam : ℝ) (v w : Fin 7) :
    Minimality.Split.det3 (x v - x w) (x 1 - x 6) (Nl x lam) =
      (hhl x lam v - hhl x lam w) * Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hrep : ∀ v w : Fin 7, x v - x w = (oblX0 x v - oblX0 x w) • (x 0 - x 1) +
      (oblX2 x v - oblX2 x w) • (x 2 - x 1) + (oblX6 x v - oblX6 x w) • (x 6 - x 1) := by
    intro v w
    have h1 := T.rep v
    have h2 := T.rep w
    calc x v - x w = (x 1 + oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1)) -
          (x 1 + oblX0 x w • (x 0 - x 1) + oblX2 x w • (x 2 - x 1) + oblX6 x w • (x 6 - x 1)) := by
          rw [← h1, ← h2]
      _ = _ := by module
  have h16 : x 1 - x 6 = (-1 : ℝ) • (x 6 - x 1) := by module
  have h5 := hrep 5 0
  have h2 := hrep 2 0
  rw [T.oblX0_zero', Type24.oblX2_zero' (x := x), Type24.oblX6_zero (x := x)] at h5 h2
  rw [Type24.oblX0_two (x := x), T.oblX2_two, Type24.oblX6_two (x := x)] at h2
  unfold Nl
  rw [hrep v w, h5, h2, h16]
  unfold hhl
  simp only [Minimality.Split.det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

theorem rowfinG (F : S0xFac 9 s0x_S24 x) (Nv : ℝ³) (g : Fin 7 → ℝ)
    (hg : ∀ v w, Minimality.Split.det3 (x v - x w) (x 1 - x 6) Nv =
      (g v - g w) * Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1))
    (vi vi1 vj : Fin 7) (h : 0 < (⟪x vj, Nv⟫ - ⟪x 5, Nv⟫) * (g vi - g vi1)) :
    0 < -Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) *
      (⟪x vj - x 5, Nv⟫ * Minimality.Split.det3 (x vi1 - x vi) (x 1 - x 6) Nv) := by
  have hδ := EdgeOrbit.det3_ne F
  rw [hg, inner_sub_left]
  have e : -Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) *
      ((⟪x vj, Nv⟫ - ⟪x 5, Nv⟫) * ((g vi1 - g vi) *
        Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1))) =
      Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ^ 2 *
        ((⟪x vj, Nv⟫ - ⟪x 5, Nv⟫) * (g vi - g vi1)) := by ring
  rw [e]; exact mul_pos (by positivity) h

theorem splitRows16_lt_G (F : S0xFac 9 s0x_S24 x) (Nv : ℝ³) (g : Fin 7 → ℝ)
    (hg : ∀ v w, Minimality.Split.det3 (x v - x w) (x 1 - x 6) Nv =
      (g v - g w) * Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1))
    (r12 : g 1 < g 2) (r25 : g 2 < g 5) (r53 : g 3 < g 5) (r34 : g 4 < g 3) (r46 : g 6 < g 4)
    (d1 : ⟪x 1, Nv⟫ < ⟪x 5, Nv⟫) (d2 : ⟪x 2, Nv⟫ < ⟪x 5, Nv⟫)
    (d3 : ⟪x 5, Nv⟫ < ⟪x 3, Nv⟫) (d4 : ⟪x 5, Nv⟫ < ⟪x 4, Nv⟫) (d6 : ⟪x 5, Nv⟫ < ⟪x 6, Nv⟫) :
    SplitRows (fun i => x (rimEO i)) Nv 5 2
      (-Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) := by
  have hZ : ∀ z : ZMod 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
  intro i j hi hj hjc
  rcases hZ i with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hj with rfl | rfl
    · exact rowfinG F Nv g hg 1 2 1 (mul_pos_of_neg_of_neg (sub_neg.2 d1) (sub_neg.2 r12))
    · exact rowfinG F Nv g hg 1 2 2 (mul_pos_of_neg_of_neg (sub_neg.2 d2) (sub_neg.2 r12))
  · rcases hj with rfl | rfl
    · exact rowfinG F Nv g hg 2 5 2 (mul_pos_of_neg_of_neg (sub_neg.2 d2) (sub_neg.2 r25))
    · exact absurd (by decide) hjc
  · rcases hj with rfl | rfl
    · exact absurd rfl hjc
    · exact rowfinG F Nv g hg 5 3 3 (mul_pos (sub_pos.2 d3) (sub_pos.2 r53))
  · rcases hj with rfl | rfl
    · exact rowfinG F Nv g hg 3 4 3 (mul_pos (sub_pos.2 d3) (sub_pos.2 r34))
    · exact rowfinG F Nv g hg 3 4 4 (mul_pos (sub_pos.2 d4) (sub_pos.2 r34))
  · rcases hj with rfl | rfl
    · exact rowfinG F Nv g hg 4 6 4 (mul_pos (sub_pos.2 d4) (sub_pos.2 r46))
    · exact rowfinG F Nv g hg 4 6 6 (mul_pos (sub_pos.2 d6) (sub_pos.2 r46))
  · exact absurd rfl hi

theorem splitRows16_gt_G (F : S0xFac 9 s0x_S24 x) (Nv : ℝ³) (g : Fin 7 → ℝ)
    (hg : ∀ v w, Minimality.Split.det3 (x v - x w) (x 1 - x 6) Nv =
      (g v - g w) * Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1))
    (r12 : g 1 < g 2) (r25 : g 2 < g 5) (r53 : g 3 < g 5) (r36 : g 6 < g 3)
    (d1 : ⟪x 1, Nv⟫ < ⟪x 5, Nv⟫) (d2 : ⟪x 2, Nv⟫ < ⟪x 5, Nv⟫)
    (d3 : ⟪x 5, Nv⟫ < ⟪x 3, Nv⟫) (d6 : ⟪x 5, Nv⟫ < ⟪x 6, Nv⟫) :
    SplitRows (fun i => x (rimGT i)) Nv 4 2
      (-Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) := by
  have hZ : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  intro i j hi hj hjc
  rcases hZ i with rfl | rfl | rfl | rfl | rfl
  · rcases hj with rfl | rfl
    · exact rowfinG F Nv g hg 1 2 1 (mul_pos_of_neg_of_neg (sub_neg.2 d1) (sub_neg.2 r12))
    · exact rowfinG F Nv g hg 1 2 2 (mul_pos_of_neg_of_neg (sub_neg.2 d2) (sub_neg.2 r12))
  · rcases hj with rfl | rfl
    · exact rowfinG F Nv g hg 2 5 2 (mul_pos_of_neg_of_neg (sub_neg.2 d2) (sub_neg.2 r25))
    · exact absurd (by decide) hjc
  · rcases hj with rfl | rfl
    · exact absurd rfl hjc
    · exact rowfinG F Nv g hg 5 3 3 (mul_pos (sub_pos.2 d3) (sub_pos.2 r53))
  · rcases hj with rfl | rfl
    · exact rowfinG F Nv g hg 3 6 3 (mul_pos (sub_pos.2 d3) (sub_pos.2 r36))
    · exact rowfinG F Nv g hg 3 6 6 (mul_pos (sub_pos.2 d6) (sub_pos.2 r36))
  · exact absurd rfl hi

/-- facings from lexicographic data, given that the down set is the complement of the up set -/
theorem facingOK_of (F : S0xFac 9 s0x_S24 x) {U Dn : Finset (Fin 9)}
    (hcov : ∀ t', t' ∉ U → t' ∈ Dn) {b d : ℝ³}
    (hU : ∀ t' ∈ U, LexPos3 ⟪F.N t', b⟫ ⟪F.N t', d⟫ ⟪F.N t', 0⟫)
    (hD : ∀ t' ∈ Dn, LexPos3 (-⟪F.N t', b⟫) (-⟪F.N t', d⟫) (-⟪F.N t', 0⟫)) :
    S0xFacOK F (fun t' => decide (t' ∈ U)) b d := by
  intro t'
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hU t' (by simpa using h)
    rcases this with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd h3 (by simp)
  · have hm : t' ∈ Dn := hcov t' (by simpa using h)
    have := hD t' hm
    rcases this with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd h3 (by simp)

/-- facet values at `N_lam` (`lam > 0`), all facets but `8`. -/
theorem facets_l (F : S0xFac 9 s0x_S24 x) {lam : ℝ} (hl : 0 < lam)
    (hd : oblX0 x 5 < 1) (hω : 0 < omega3 x) (he : 0 < oblX2 x 5) (hf : 0 < oblX6 x 5) :
    ⟪F.N 0, Nl x lam⟫ < 0 ∧ ⟪F.N 1, Nl x lam⟫ < 0 ∧ ⟪F.N 2, Nl x lam⟫ = 0 ∧ ⟪F.N 3, Nl x lam⟫ < 0 ∧
      ⟪F.N 4, Nl x lam⟫ < 0 ∧ 0 < ⟪F.N 5, Nl x lam⟫ ∧ 0 < ⟪F.N 6, Nl x lam⟫ ∧
      0 < ⟪F.N 7, Nl x lam⟫ := by
  unfold Nl
  simp only [inner_add_right, real_inner_smul_right]
  have a0 := eo_n0 F
  have a1 := eo_n1 F
  have a2 := eo_n2 F
  have a3 := eo_n3 F
  have a4 := eo_n4 F
  have a5 := eo_n5 F hd
  have a6 := eo_n6 F
  have a7 := eo_n7 F hd hω he hf
  have b0 : ⟪F.N 0, x 2 - x 0⟫ = 0 := by
    rw [← F.hN, F.zero 0 2 (by decide), F.zero 0 0 (by decide)]; ring
  have b1 : ⟪F.N 1, x 2 - x 0⟫ < 0 := by
    rw [← F.hN, F.zero 1 0 (by decide)]; linarith [F.neg 1 2 (by decide)]
  have b2 : ⟪F.N 2, x 2 - x 0⟫ = 0 := by
    rw [← F.hN, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  have b3 : ⟪F.N 3, x 2 - x 0⟫ < 0 := by
    rw [← F.hN, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)]
  have b4 : ⟪F.N 4, x 2 - x 0⟫ < 0 := by
    rw [← F.hN, F.zero 4 0 (by decide)]; linarith [F.neg 4 2 (by decide)]
  have b5 : 0 < ⟪F.N 5, x 2 - x 0⟫ := by
    rw [← F.hN, F.zero 5 2 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have b6 : 0 < ⟪F.N 6, x 2 - x 0⟫ := by
    rw [← F.hN, F.zero 6 2 (by decide)]; linarith [F.neg 6 0 (by decide)]
  have b7 : 0 < ⟪F.N 7, x 2 - x 0⟫ := by
    rw [← F.hN, F.zero 7 2 (by decide)]; linarith [F.neg 7 0 (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem facing_l_six (F : S0xFac 9 s0x_S24 x) {lam : ℝ} (hl : 0 < lam)
    (hd : oblX0 x 5 < 1) (hω : 0 < omega3 x) (he : 0 < oblX2 x 5) (hf : 0 < oblX6 x 5)
    (h8 : 0 < ⟪F.N 8, Nl x lam⟫) :
    S0xFacOK F (fun t' => decide (t' ∈ UEO)) (Nl x lam) (x 1 - x 0) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := facets_l F hl hd hω he hf
  refine facingOK_of F (Dn := DEO) (by intro t'; revert t'; decide) ?_ ?_
  · intro t' ht'
    simp only [UEO, Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl
    exacts [Or.inl c5, Or.inl c6, Or.inl c7, Or.inl h8]
  · intro t' ht'
    simp only [DEO, Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 c0)
    · exact Or.inl (neg_pos.2 c1)
    · exact Or.inr ⟨by rw [c2, neg_zero], Or.inl (neg_pos.2 (wo_n2 F))⟩
    · exact Or.inl (neg_pos.2 c3)
    · exact Or.inl (neg_pos.2 c4)

theorem facing_l_five (F : S0xFac 9 s0x_S24 x) {lam : ℝ} (hl : 0 < lam)
    (hd : oblX0 x 5 < 1) (hω : 0 < omega3 x) (he : 0 < oblX2 x 5) (hf : 0 < oblX6 x 5)
    (h8 : ⟪F.N 8, Nl x lam⟫ < 0) :
    S0xFacOK F (fun t' => decide (t' ∈ UGT)) (Nl x lam) (x 1 - x 0) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := facets_l F hl hd hω he hf
  refine facingOK_of F (Dn := DGT) (by intro t'; revert t'; decide) ?_ ?_
  · intro t' ht'
    simp only [UGT, Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl
    exacts [Or.inl c5, Or.inl c6, Or.inl c7]
  · intro t' ht'
    simp only [DGT, Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 c0)
    · exact Or.inl (neg_pos.2 c1)
    · exact Or.inr ⟨by rw [c2, neg_zero], Or.inl (neg_pos.2 (wo_n2 F))⟩
    · exact Or.inl (neg_pos.2 c3)
    · exact Or.inl (neg_pos.2 c4)
    · exact Or.inl (neg_pos.2 h8)

/-- **(8), six-rim branch** (`R(lam) > 0`): all rows at `N_lam`. -/
theorem split16_lam_six (F : S0xFac 9 s0x_S24 x) {lam : ℝ} (hl : 0 < lam)
    (hd : oblX0 x 5 < 1) (hω : 0 < omega3 x) (h8 : 0 < ⟪F.N 8, Nl x lam⟫)
    (r12 : hhl x lam 1 < hhl x lam 2) (r25 : hhl x lam 2 < hhl x lam 5)
    (r53 : hhl x lam 3 < hhl x lam 5) (r34 : hhl x lam 4 < hhl x lam 3)
    (r46 : hhl x lam 6 < hhl x lam 4)
    (d1 : ⟪x 1, Nl x lam⟫ < ⟪x 5, Nl x lam⟫) (d2 : ⟪x 2, Nl x lam⟫ < ⟪x 5, Nl x lam⟫)
    (d3 : ⟪x 5, Nl x lam⟫ < ⟪x 3, Nl x lam⟫) (d4 : ⟪x 5, Nl x lam⟫ < ⟪x 4, Nl x lam⟫)
    (d6 : ⟪x 5, Nl x lam⟫ < ⟪x 6, Nl x lam⟫) : Gen.SplitAny F := by
  have he := EdgeOrbitMirror.apex_x2_pos F (v := 5) (by decide)
  have hf := EdgeOrbitMirror.apex_x6_pos F (v := 5) (by decide)
  exact ⟨6, inferInstance, rimEO, fun t' => decide (t' ∈ UEO), Nl x lam, x 1 - x 0, 5, 2,
    -Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1), by norm_num, rimEO_inj, rimEO_cycOK,
    facing_l_six F hl hd hω he hf h8, by decide, by decide,
    splitRows16_lt_G F (Nl x lam) (hhl x lam) (det3_hhl F lam) r12 r25 r53 r34 r46 d1 d2 d3 d4 d6⟩

/-- **(8), five-rim branch** (`R(lam) < 0`). -/
theorem split16_lam_five (F : S0xFac 9 s0x_S24 x) {lam : ℝ} (hl : 0 < lam)
    (hd : oblX0 x 5 < 1) (hω : 0 < omega3 x) (h8 : ⟪F.N 8, Nl x lam⟫ < 0)
    (r12 : hhl x lam 1 < hhl x lam 2) (r25 : hhl x lam 2 < hhl x lam 5)
    (r53 : hhl x lam 3 < hhl x lam 5) (r36 : hhl x lam 6 < hhl x lam 3)
    (d1 : ⟪x 1, Nl x lam⟫ < ⟪x 5, Nl x lam⟫) (d2 : ⟪x 2, Nl x lam⟫ < ⟪x 5, Nl x lam⟫)
    (d3 : ⟪x 5, Nl x lam⟫ < ⟪x 3, Nl x lam⟫)
    (d6 : ⟪x 5, Nl x lam⟫ < ⟪x 6, Nl x lam⟫) : Gen.SplitAny F := by
  have he := EdgeOrbitMirror.apex_x2_pos F (v := 5) (by decide)
  have hf := EdgeOrbitMirror.apex_x6_pos F (v := 5) (by decide)
  exact ⟨5, inferInstance, rimGT, fun t' => decide (t' ∈ UGT), Nl x lam, x 1 - x 0, 4, 2,
    -Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1), by norm_num, rimGT_inj, rimGT_cycOK,
    facing_l_five F hl hd hω he hf h8, by decide, by decide,
    splitRows16_gt_G F (Nl x lam) (hhl x lam) (det3_hhl F lam) r12 r25 r53 r36 d1 d2 d3 d6⟩

end Minimality.Split16
