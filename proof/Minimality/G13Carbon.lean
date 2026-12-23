module

public import MathlibSubset
public import Minimality.ChainTails3
public import Minimality.G13ViewA2

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13Carbon: formalization of Carbon A347 / A348 / A349 (type-24 piece G13)
-/

namespace Minimality.G13Carbon

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.ChainTails16 Minimality.EdgeOrient24 Minimality.ViewA
  Minimality.G13ViewA Minimality.G13ViewA2 Minimality.ChainTails13
  Minimality.ChainTails3

/-! ### 0. Private helpers copied from ChainTails13 -/

private theorem f_expand' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) - F.f t (x 1) =
      Yf x i 0 * (F.f t (x 0) - F.f t (x 1)) +
      Yf x i 1 * (F.f t (x 2) - F.f t (x 1)) +
      Yf x i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have hE := frameE_det_ne_of_fac F
  have hi := frame_eq x 1 0 2 6 hE i
  have hx : x i - x 1 =
      Yf x i 0 • (x 0 - x 1) + Yf x i 1 • (x 2 - x 1) + Yf x i 2 • (x 6 - x 1) := by
    have h1 := congrArg (· - x 1) hi
    simp only [add_sub_cancel_left] at h1
    rw [h1]
    ext k
    simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Yf]
    ring
  rw [← F.inner_sub t i 1, hx, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub t 0 1, F.inner_sub t 2 1, F.inner_sub t 6 1]

private theorem p3_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 0 = oblX0 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

private theorem omega3_mul_p {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    omega3 x * Yf x 3 0 = Yf x 3 1 + Yf x 3 2 - 1 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  have hp := (p3_pos F).ne'
  have ho3 : omega3 x = (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by simp [omega3, Yf, hob]
  rw [ho3]; field_simp

private theorem f7_01 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    F.f 7 (x 0) - F.f 7 (x 1) = -omega3 x * (-F.f 7 (x 1)) := by
  have h3 := f_expand' F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at h3
  apply mul_left_cancel₀ (p3_pos F).ne'
  linear_combination -h3 + (-F.f 7 (x 1)) * omega3_mul_p F

private theorem f4_21 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    F.f 4 (x 2) - F.f 4 (x 1) = -omega4 x * (-F.f 4 (x 1)) := by
  have h4 := f_expand' F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h4
  have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
  apply mul_left_cancel₀ (ViewA.b4_pos F).ne'
  linear_combination -h4 + (-F.f 4 (x 1)) * ho4

private theorem n7_v012_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, V012 x⟫ =
      (-F.f 7 (x 1)) * ((Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1)) := by
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub 7 0 1, F.inner_sub 7 2 1, f7_01 F, F.zero 7 2 (by decide)]
  ring

private theorem n4_v012_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 4, V012 x⟫ =
      (-F.f 4 (x 1)) * ((Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1)) := by
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub 4 0 1, F.inner_sub 4 2 1, f4_21 F, F.zero 4 0 (by decide)]
  ring

private theorem x0_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : v = 3 ∨ v = 4 ∨ v = 5) :
    0 < Yf x v 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE v
  rw [show Yf x v 0 = oblX0 x v by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := v) (by rcases hv with rfl | rfl | rfl <;> decide)

/-! ### 1. A349 -/

private theorem lpa_x4_x5 {x : Fin 7 → ℝ³} {s t : ℝ} (ht : 0 < t) (hst : 1 < s + t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h43 : LPA x (x 4 - x 3)) (h40 : LPA x (x 4 - x 0)) : LPA x (x 4 - x 5) := by
  have h3 := sub_eq_iff_eq_add'.mp hx3
  have e : t • (x 4 - x 5) = (x 4 - x 3) + (s + t - 1) • (x 4 - x 0) := by
    rw [h3]; module
  have h : LPA x (t • (x 4 - x 5)) := by
    rw [e]; exact LPv_add h43 (LPv_smul (by linarith) h40)
  have := LPv_smul (inv_pos.mpr ht) h
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

/-- **A349 (lex form).**  `z0 < z2`, decomposition, `1 < s + t`, `t > 0`; vertex 4 is not a local max of
`z4 > z5, z4 > z0, z4 > z3` (at least one fails), and `z5 > z2 ∨ z5 > z3` fails not both. -/
theorem a349_noTwoMax5 {x : Fin 7 → ℝ³} {s t : ℝ} (ht : 0 < t) (hst : 1 < s + t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h02 : LPA x (x 2 - x 0))
    (hA : ¬ LPA x (x 4 - x 5) ∨ ¬ LPA x (x 4 - x 0) ∨ ¬ LPA x (x 4 - x 3))
    (hB : ¬ LPA x (x 2 - x 5) ∨ ¬ LPA x (x 3 - x 5)) : G13NoTwoMax5 x := by
  have n0 : ¬ (LPA x (x 0 - x 4) ∧ LPA x (x 0 - x 2)) := fun h =>
    LPv_not_neg h02 (by rw [show -(x 2 - x 0) = x 0 - x 2 by abel]; exact h.2)
  have n4 : ¬ (LPA x (x 4 - x 3) ∧ LPA x (x 4 - x 0)) := fun h => by
    rcases hA with hA | hA | hA
    · exact hA (lpa_x4_x5 ht hst hx3 h.1 h.2)
    · exact hA h.2
    · exact hA h.1
  have n13 : ¬ (LPA x (x 2 - x 5) ∧ LPA x (x 3 - x 5)) := fun h => by
    rcases hB with hB | hB
    · exact hB h.1
    · exact hB h.2
  have t5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have c0 : (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) 0 = 0 := rfl
  have c1 : (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) 1 = 2 := rfl
  have c2 : (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) 2 = 5 := rfl
  have c3 : (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) 3 = 3 := rfl
  have c4 : (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) 4 = 4 := rfl
  have e0 : (0 : ZMod 5) - 1 = 4 := by decide
  have e1 : (1 : ZMod 5) - 1 = 0 := by decide
  have e2 : (2 : ZMod 5) - 1 = 1 := by decide
  have e3 : (3 : ZMod 5) - 1 = 2 := by decide
  have e4 : (4 : ZMod 5) - 1 = 3 := by decide
  have f0 : (0 : ZMod 5) + 1 = 1 := by decide
  have f1 : (1 : ZMod 5) + 1 = 2 := by decide
  have f2 : (2 : ZMod 5) + 1 = 3 := by decide
  have f3 : (3 : ZMod 5) + 1 = 4 := by decide
  have f4 : (4 : ZMod 5) + 1 = 0 := by decide
  intro i j hi hj
  rcases t5 i with rfl | rfl | rfl | rfl | rfl <;> rcases t5 j with rfl | rfl | rfl | rfl | rfl <;>
    simp only [c0, c1, c2, c3, c4, e0, e1, e2, e3, e4, f0, f1, f2, f3, f4] at hi hj ⊢ <;>
    first
    | decide
    | exact (n0 hi).elim | exact (n0 hj).elim
    | exact (n4 hi).elim | exact (n4 hj).elim
    | exact (n13 ⟨hi.2, hj.1⟩).elim | exact (n13 ⟨hj.2, hi.1⟩).elim

/-! ### 2. A347 -/

/-! ### 3. A348 section 2: m3 (disjunct 7 of `LC012Fail`) -/

/-! ### 4. A348 section 1: generic `BoxL1b` -/

/-- Pure-real core of `N8.V < 0` on `BoxL1`: `(A, B)` in the cone spanned by the endpoint vectors
`(p, O3)` and `(O4, b)`, where `N8` evaluates to `(r - 1) f8(x2) < 0` and `(c - 1) f8(x0) < 0`. -/
private theorem n8_pure {u0 u2 k p q r a b c A B : ℝ} (h80 : u0 - k < 0) (h82 : u2 - k < 0)
    (hp3 : p * u0 + q * u2 = (1 - r) * k) (hp4 : a * u0 + b * u2 = (1 - c) * k)
    (hr : 1 < r) (hc : 1 < c) (hA : 0 < A) (hB : 0 < B)
    (h7 : B * p ≤ A * (q + r - 1)) (h4 : A * b ≤ B * (a + c - 1))
    (hD : p * b < (q + r - 1) * (a + c - 1)) : A * u0 + B * u2 < 0 := by
  have hE1 : p * u0 + (q + r - 1) * u2 < 0 := by
    have : p * u0 + (q + r - 1) * u2 = (r - 1) * (u2 - k) := by linear_combination hp3
    rw [this]; exact mul_neg_of_pos_of_neg (by linarith) h82
  have hE2 : (a + c - 1) * u0 + b * u2 < 0 := by
    have : (a + c - 1) * u0 + b * u2 = (c - 1) * (u0 - k) := by linear_combination hp4
    rw [this]; exact mul_neg_of_pos_of_neg (by linarith) h80
  have hid : ((q + r - 1) * (a + c - 1) - p * b) * (A * u0 + B * u2) =
      (B * (a + c - 1) - A * b) * (p * u0 + (q + r - 1) * u2) +
        (A * (q + r - 1) - p * B) * ((a + c - 1) * u0 + b * u2) := by ring
  have c1 : 0 ≤ B * (a + c - 1) - A * b := by linarith
  have c2 : 0 ≤ A * (q + r - 1) - p * B := by linarith
  have hD' : 0 < (q + r - 1) * (a + c - 1) - p * b := by linarith
  have hrhs : (B * (a + c - 1) - A * b) * (p * u0 + (q + r - 1) * u2) +
        (A * (q + r - 1) - p * B) * ((a + c - 1) * u0 + b * u2) < 0 := by
    rcases c1.lt_or_eq with c1' | c1'
    · nlinarith only [mul_nonneg c2 (neg_nonneg.mpr hE2.le), c2, hE2, hE1, c1']
    · rcases c2.lt_or_eq with c2' | c2'
      · nlinarith only [h4, hE1, hE2, c2']
      · exfalso
        have e1 : B * (a + c - 1) = A * b := by linarith
        have e2 : A * (q + r - 1) = p * B := by linarith
        have : ((q + r - 1) * (a + c - 1) - p * b) * (A * B) = 0 := by
          linear_combination A * (q + r - 1) * e1 + A * b * e2
        have hAB : 0 < A * B := mul_pos hA hB
        have := mul_pos hD' hAB
        linarith
  by_contra hge
  push Not at hge
  have := mul_nonneg hD'.le hge
  linarith

/-- On `BoxL1` (with `OB1`, `CbarIn`), `r > 1` and `c > 1` force `N8.V012 < 0`
(endpoint identities `O3 * N8.(p/O3, 1, 0) = (r - 1) f8(x2)`, `O4 * N8.(O4/b ...)`, see `n8_pure`). -/
theorem a348_n8_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (hC : Minimality.T24.CbarIn x) (hL1 : BoxL1 x F) (hr : 1 < Yf x 3 2) (hc : 1 < Yf x 4 2) :
    ⟪F.N 8, V012 x⟫ < 0 := by
  obtain ⟨hA, hB, hM22, hmu⟩ := v012_pos_of_ob1 F hO
  have hb := ViewA.b4_pos F
  have hp := x0_pos F 3 (by simp)
  have hk8 : 0 < -F.f 8 (x 1) := neg_pos.mpr (F.neg 8 1 (by decide))
  have h80 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have h82 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
  have h83 : F.f 8 (x 3) = 0 := F.zero 8 3 (by decide)
  have h84 : F.f 8 (x 4) = 0 := F.zero 8 4 (by decide)
  have h86 : F.f 8 (x 6) = 0 := F.zero 8 6 (by decide)
  have he83 := f_expand' F 8 3
  have he84 := f_expand' F 8 4
  rw [h83, h86] at he83
  rw [h84, h86] at he84
  have hN8 : ⟪F.N 8, V012 x⟫ = (Gm x 1 1 - Gm x 0 1) * (F.f 8 (x 0) - F.f 8 (x 1)) +
      (Gm x 0 0 - Gm x 0 1) * (F.f 8 (x 2) - F.f 8 (x 1)) := by
    rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 8 0 1, F.inner_sub 8 2 1]
  have hN4 := n4_v012_eq F
  have hN7 := n7_v012_eq F
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have h4' : (Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1) ≤ 0 := by
    have := hL1.1; rw [hN4] at this
    exact nonpos_of_mul_nonpos_right this hk4
  have h7' : (Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1) ≤ 0 := by
    have := hL1.2; rw [hN7] at this
    exact nonpos_of_mul_nonpos_right this hk7
  have ho3 := omega3_mul_p F
  have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
  have hD : Yf x 3 0 * Yf x 4 1 < (Yf x 3 1 + Yf x 3 2 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) := by
    have h34 := omega34_gt_one hC
    rw [← ho3, ← ho4]
    nlinarith only [mul_pos hp hb, h34, hp, hb]
  rw [hN8]
  refine n8_pure (k := -F.f 8 (x 1)) (p := Yf x 3 0) (q := Yf x 3 1) (r := Yf x 3 2)
    (a := Yf x 4 0) (b := Yf x 4 1) (c := Yf x 4 2) (by linarith) (by linarith)
    (by linarith only [he83, he84]) (by linarith only [he83, he84]) hr hc hA hB ?_ ?_ hD
  · rw [← ho3]; linarith only [mul_le_mul_of_nonneg_right h7' hp.le, h7', hp]
  · rw [← ho4]; linarith only [mul_le_mul_of_nonneg_right h4' hb.le, h4', hb]

