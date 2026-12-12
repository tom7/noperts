module

public import Minimality.ApexBlock
public import Minimality.ResidueRShape
public import Minimality.Chamber24

@[expose] public section

/-!
# s706: facings of facets at a T246 view in the residue-R cell `E1 > 0` (REPORT703, L703a-e, L703)

Frame at vertex `1`: `e₀ = x 0 - x 1`, `e₂ = x 2 - x 1`, `e₆ = x 6 - x 1`, `D = det(e₀, e₂, e₆)`,
`w = D · (⟪b, e₂ × e₆⟫, ⟪b, e₆ × e₀⟫, ⟪b, e₀ × e₂⟫)`.

* L703a `frame_facing`: `D² ⟪N_t, b⟫ = w₀ A_t0 + w₁ A_t2 + w₂ A_t6` with `A_tk = f_t(x_k) - f_t(x_1)`.
* L703b `apex_w_neg`: `OB1`, `b ⟂ x 6 - x 2`, `x 1` above, `0 < ⟪N5, b⟫` (E1, strict) ⟹ `w < 0`.
* L703c `f346_down`: `w ≤ 0`, `w₂ < 0`, `q(1-c) - b(1-r) ≥ 0`, `Dcls ≥ 0`, `aq - pb > 0` ⟹ `346` down.
* L703d `f046_up`: `w ≤ 0`, `Dch ≥ 0`, `025` weakly down, `236` down ⟹ `046` up (identity F3).
* L703e `f235_down`: `q, e > 1`, `w₁ < 0`, `025`, `236` weakly down ⟹ `235` down (identity F4).
* L703 `t246_cellPP`: residue-R hypotheses + T246 view `b` with E1 strict and `236` down, facets
  `025, 0345, 046, 235` not edge-on ⟹ `Gen.LexAny F` (`T246Bad` is empty there).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.ResidueRT246

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.TailK2Close Minimality.TailK2Wire
  Minimality.TailSplit Minimality.ResidueRWindow Minimality.T24.ResidueRows Minimality.RimCell Minimality.Frame

/-! ## Pure real cores -/

section Core

/-- L703c core (`346`): `(aq - pb) S8 = h8 [w₀(q(1-c) - b(1-r)) + w₁ Dcls + w₂(aq - pb)]`. -/
theorem f346_core {p q r a b c w0 w1 w2 A80 A82 h8 S8 : ℝ}
    (hS : S8 = w0 * A80 + w1 * A82 + w2 * h8)
    (E3 : h8 = p * A80 + q * A82 + r * h8) (E4 : h8 = a * A80 + b * A82 + c * h8)
    (hh8 : 0 < h8) (hw0 : w0 ≤ 0) (hw1 : w1 ≤ 0) (hw2 : w2 < 0)
    (hA : 0 ≤ q * (1 - c) - b * (1 - r)) (hD : 0 ≤ a * (1 - r) - p * (1 - c))
    (hH : 0 < a * q - p * b) : S8 < 0 := by
  have key : (a * q - p * b) * S8 = h8 * (w0 * (q * (1 - c) - b * (1 - r)) +
      w1 * (a * (1 - r) - p * (1 - c)) + w2 * (a * q - p * b)) := by
    rw [hS]
    linear_combination (w0 * b - w1 * a) * E3 + (w1 * p - w0 * q) * E4
  have hneg : w0 * (q * (1 - c) - b * (1 - r)) + w1 * (a * (1 - r) - p * (1 - c)) +
      w2 * (a * q - p * b) < 0 := by
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hw0 hA, mul_nonpos_of_nonpos_of_nonneg hw1 hD,
      mul_neg_of_neg_of_pos hw2 hH]
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hH.le hc, mul_neg_of_pos_of_neg hh8 hneg]

/-- L703d core (identity F3): `025` weakly down and `236` down force `046` up. -/
theorem f046_core {o3 o4 o5 w0 w1 w2 h2 h4 h7 S2 S4 S7 : ℝ}
    (hS2 : S2 = h2 * (w0 + w1 - o5 * w2)) (hS4 : S4 = h4 * (w0 - o4 * w1 + w2))
    (hS7 : S7 = h7 * (-o3 * w0 + w1 + w2)) (hh2 : 0 < h2) (hh4 : 0 < h4) (hh7 : 0 < h7)
    (ho3 : 0 < o3) (ho4 : 0 < o4) (ho5 : 0 < o5) (hΔ : 0 ≤ o3 * o4 * o5 - o3 - o4 - o5 - 2)
    (hw0 : w0 ≤ 0) (hw1 : w1 ≤ 0) (hw2 : w2 ≤ 0) (hN2 : S2 ≤ 0) (hN7 : S7 < 0) : 0 < S4 := by
  have t2 : w0 + w1 - o5 * w2 ≤ 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hh2 h]
  have t7 : -o3 * w0 + w1 + w2 < 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg hh7.le h]
  have id3 : (1 + o3) * (1 + o4) * (w0 + w1 - o5 * w2) + (1 + o3) * (1 + o5) * (w0 - o4 * w1 + w2) +
      (1 + o4) * (1 + o5) * (-o3 * w0 + w1 + w2) =
        -(o3 * o4 * o5 - o3 - o4 - o5 - 2) * (w0 + w1 + w2) := by ring
  have p34 : 0 < (1 + o3) * (1 + o4) := by positivity
  have p35 : 0 < (1 + o3) * (1 + o5) := by positivity
  have p45 : 0 < (1 + o4) * (1 + o5) := by positivity
  have t4 : 0 < w0 - o4 * w1 + w2 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos p34.le t2, mul_neg_of_pos_of_neg p45 t7,
      mul_nonpos_of_nonneg_of_nonpos p35.le h, mul_nonneg hΔ (show 0 ≤ -(w0 + w1 + w2) by linarith)]
  rw [hS4]
  exact mul_pos hh4 t4

/-- L703e core (identity F4): `K S6 = h6 [(q-1) ψ5 T2 + (e-1) φ3 T7 + φ3 ψ5 w₁]`, `K > 0`. -/
theorem f235_core {p q r d e f o3 o5 h6 A60 A66 w0 w1 w2 S6 : ℝ}
    (hS6 : S6 = w0 * A60 + w1 * h6 + w2 * A66)
    (E3 : h6 = p * A60 + q * h6 + r * A66) (E5 : h6 = d * A60 + e * h6 + f * A66)
    (e3 : q + r - o3 * p = 1) (e5 : d + e - o5 * f = 1) (hq : 1 < q) (he : 1 < e)
    (hφ : p + q - o5 * r < 1) (hψ : e + f - o3 * d < 1) (hh6 : 0 < h6)
    (hT2 : w0 + w1 - o5 * w2 ≤ 0) (hT7 : -o3 * w0 + w1 + w2 ≤ 0) (hw1 : w1 < 0) : S6 < 0 := by
  set φ3 := 1 - p - q + o5 * r with hφ3
  set ψ5 := 1 + o3 * d - e - f with hψ5
  have key : (φ3 * ψ5 + (q - 1) * ψ5 + (e - 1) * φ3) * S6 =
      h6 * ((q - 1) * ψ5 * (w0 + w1 - o5 * w2) + (e - 1) * φ3 * (-o3 * w0 + w1 + w2) +
        φ3 * ψ5 * w1) := by
    rw [hS6, hφ3, hψ5]
    linear_combination ((o3 * o5 - 1) * (f * w0 - d * w2)) * E3 +
      ((o3 * o5 - 1) * (p * w2 - r * w0)) * E5 +
      (-A60 * e * w0 + A60 * w0 - A66 * e * w2 + A66 * w2 - d * h6 * o3 * w0 + d * h6 * w2 -
        e * h6 * o3 * w0 - e * h6 * o5 * w2 + e * h6 * w0 + e * h6 * w2 + f * h6 * o3 * o5 * w0 -
        f * h6 * o5 * w2 + h6 * o3 * w0 + h6 * o5 * w2 - h6 * w0 - h6 * w2) * e3 +
      (-(o3 * p - r) * (A60 * w0 + A66 * w2 + h6 * o3 * w0 - h6 * w2)) * e5
  have pφ : 0 < φ3 := by rw [hφ3]; linarith
  have pψ : 0 < ψ5 := by rw [hψ5]; linarith
  have hK : 0 < φ3 * ψ5 + (q - 1) * ψ5 + (e - 1) * φ3 := by
    have := mul_pos pφ pψ
    have := mul_pos (sub_pos.2 hq) pψ
    have := mul_pos (sub_pos.2 he) pφ
    linarith
  have hR : (q - 1) * ψ5 * (w0 + w1 - o5 * w2) + (e - 1) * φ3 * (-o3 * w0 + w1 + w2) +
      φ3 * ψ5 * w1 < 0 := by
    have a1 := mul_nonpos_of_nonneg_of_nonpos (mul_pos (sub_pos.2 hq) pψ).le hT2
    have a2 := mul_nonpos_of_nonneg_of_nonpos (mul_pos (sub_pos.2 he) pφ).le hT7
    have a3 := mul_neg_of_pos_of_neg (mul_pos pφ pψ) hw1
    linarith
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hK.le hc, mul_neg_of_pos_of_neg hh6 hR]

/-- Satisfiability of the three cores (explicit instances). -/
example : (-(1:ℝ)/6 - 1/6 - 1) < 0 :=
  f346_core (p := 1) (q := 2) (r := 1/2) (a := 2) (b := 1) (c := 1/2) (w0 := -1) (w1 := -1) (w2 := -1)
    (A80 := 1/6) (A82 := 1/6) (h8 := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : (0:ℝ) < 3 :=
  f046_core (o3 := 3) (o4 := 3) (o5 := 3) (w0 := 0) (w1 := -1) (w2 := 0) (h2 := 1) (h4 := 1) (h7 := 1)
    (S2 := -1) (S7 := -1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

example : (-1:ℝ) < 0 :=
  f235_core (p := 1) (q := 2) (r := 2) (d := 2) (e := 2) (f := 1) (o3 := 3) (o5 := 3) (h6 := 1)
    (A60 := -1/3) (A66 := -1/3) (w0 := 0) (w1 := -1) (w2 := 0) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end Core

/-! ## The frame at vertex `1` -/

variable {x : Fin 7 → ℝ³}

/-- `D = det(x 0 - x 1, x 2 - x 1, x 6 - x 1)`. -/
noncomputable def Dapex (x : Fin 7 → ℝ³) : ℝ := ⟪cross (x 0 - x 1) (x 2 - x 1), x 6 - x 1⟫

noncomputable def wv0 (x : Fin 7 → ℝ³) (b : ℝ³) : ℝ := Dapex x * ⟪b, cross (x 2 - x 1) (x 6 - x 1)⟫
noncomputable def wv1 (x : Fin 7 → ℝ³) (b : ℝ³) : ℝ := Dapex x * ⟪b, cross (x 6 - x 1) (x 0 - x 1)⟫
noncomputable def wv2 (x : Fin 7 → ℝ³) (b : ℝ³) : ℝ := Dapex x * ⟪b, cross (x 0 - x 1) (x 2 - x 1)⟫

/-- Frame facing identity for any covector `N` (no polytope needed). -/
theorem frame_facing_N (b N : ℝ³) :
    Dapex x ^ 2 * ⟪N, b⟫ = wv0 x b * ⟪N, x 0 - x 1⟫ + wv1 x b * ⟪N, x 2 - x 1⟫ +
      wv2 x b * ⟪N, x 6 - x 1⟫ := by
  have C := ApexBlock.cramN (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) b N
  unfold wv0 wv1 wv2 Dapex
  linear_combination ⟪cross (x 0 - x 1) (x 2 - x 1), x 6 - x 1⟫ * C

/-- **L703a** (frame facing identity at vertex `1`): `D² ⟪N_t, b⟫ = w · A_t`. -/
theorem frame_facing (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (t : Fin 9) :
    Dapex x ^ 2 * ⟪F.N t, b⟫ = wv0 x b * (F.f t (x 0) - F.f t (x 1)) +
      wv1 x b * (F.f t (x 2) - F.f t (x 1)) + wv2 x b * (F.f t (x 6) - F.f t (x 1)) := by
  rw [frame_facing_N b (F.N t), F.inner_sub, F.inner_sub, F.inner_sub]

/-- `D ≠ 0` (Cauchy-Binet with the normals of `126`, `016`, `012`). -/
theorem Dapex_ne (F : S0xFac 9 s0x_S24 x) : Dapex x ≠ 0 := by
  intro h
  have CB := ApexBlock.cbin3 (F.N 5) (F.N 1) (F.N 0) (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)
  obtain ⟨a5p, a5q, a5u⟩ := ApexBlock.n5_facts F
  obtain ⟨a0u, a0p, a0q⟩ := ApexBlock.n0_facts F
  obtain ⟨a1u, a1q, a1p⟩ := ApexBlock.n1_facts F
  unfold Dapex at h
  rw [h, mul_zero, a5p, a5q, a1u, a1q, a0u, a0p] at CB
  nlinarith [mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg a5u a1p) a0q]

theorem Dapex_sq_pos (F : S0xFac 9 s0x_S24 x) : 0 < Dapex x ^ 2 :=
  lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (Dapex_ne F)))

/-- **L703b** (apex block, all three `w` negative): `OB1`, `b ⟂ x 6 - x 2`, `x 1` above plane 246, and the
strict E1 letter `0 < ⟪N5, b⟫`. -/
theorem apex_w_neg (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) {b : ℝ³}
    (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h1 : 0 < ⟪x 1 - x 2, b⟫) (hE : 0 < ⟪F.N 5, b⟫) :
    wv0 x b < 0 ∧ wv1 x b < 0 ∧ wv2 x b < 0 := by
  have hD2 := Dapex_sq_pos F
  obtain ⟨f0, f1⟩ := ApexBlock.e1_facings F hO hb6 h1 hE.le
  have k5 := frame_facing F b 5
  have k0 := frame_facing F b 0
  have k1 := frame_facing F b 1
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at k5
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at k0
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at k1
  have n50 := F.neg 5 0 (by decide)
  have n06 := F.neg 0 6 (by decide)
  have n12 := F.neg 1 2 (by decide)
  have p5 := mul_pos hD2 hE
  have p0 := mul_pos hD2 f0
  have p1 := mul_pos hD2 f1
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h (show F.f 5 (x 0) - 0 ≤ 0 by linarith)]
  · by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h (show F.f 1 (x 2) - 0 ≤ 0 by linarith)]
  · by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h (show F.f 0 (x 6) - 0 ≤ 0 by linarith)]

/-- **L703c** (`346` down): with `w ≤ 0`, `w₂ < 0` and the three frame signs (`Dcls ≥ 0` allowed, so the lemma
also serves the R0 wedge), facet `346` faces away from `b`. -/
theorem f346_down (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (hw0 : wv0 x b ≤ 0) (hw1 : wv1 x b ≤ 0)
    (hw2 : wv2 x b < 0)
    (hA : 0 ≤ Yf x 3 1 * (1 - Yf x 4 2) - Yf x 4 1 * (1 - Yf x 3 2))
    (hD : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2))
    (hH : 0 < Yf x 4 0 * Yf x 3 1 - Yf x 3 0 * Yf x 4 1) : ⟪F.N 8, b⟫ < 0 := by
  have k := frame_facing F b 8
  have e3 := TailR0Cells.fac_eval_Yf F 8 3
  have e4 := TailR0Cells.fac_eval_Yf F 8 4
  rw [F.zero 8 6 (by decide)] at k e3 e4
  rw [F.zero 8 3 (by decide)] at e3
  rw [F.zero 8 4 (by decide)] at e4
  have n81 := F.neg 8 1 (by decide)
  have hS := f346_core (S8 := Dapex x ^ 2 * ⟪F.N 8, b⟫) (h8 := -F.f 8 (x 1))
    (A80 := F.f 8 (x 0) - F.f 8 (x 1)) (A82 := F.f 8 (x 2) - F.f 8 (x 1))
    (by rw [k]; ring) (by linear_combination e3) (by linear_combination e4) (by linarith)
    hw0 hw1 hw2 hA hD hH
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg (sq_nonneg (Dapex x)) hc]

/-! ## The facets `025`, `046`, `236`, `235` in `ω` form -/

section Omega
variable {s t o3 o4 o5 : ℝ}

/-- `D² ⟪N2, b⟫ = h2 (w₀ + w₁ - ω₅ w₂)`, `h2 = -f₂(x₁)`. -/
theorem s2_eq (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (h : YCham x s t o3 o4 o5) :
    Dapex x ^ 2 * ⟪F.N 2, b⟫ = -F.f 2 (x 1) * (wv0 x b + wv1 x b - o5 * wv2 x b) := by
  have k := frame_facing F b 2
  have ev := TailR0Cells.fac_eval_Yf F 2 5
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at k ev
  rw [F.zero 2 5 (by decide)] at ev
  have hA : F.f 2 (x 6) - F.f 2 (x 1) = -o5 * -F.f 2 (x 1) := by
    apply mul_left_cancel₀ (ne_of_gt h.pc5)
    linear_combination (-1 : ℝ) * ev + F.f 2 (x 1) * h.e5
  rw [k, hA]; ring

/-- `D² ⟪N4, b⟫ = h4 (w₀ - ω₄ w₁ + w₂)`, `h4 = -f₄(x₁)`. -/
theorem s4_eq (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (h : YCham x s t o3 o4 o5) :
    Dapex x ^ 2 * ⟪F.N 4, b⟫ = -F.f 4 (x 1) * (wv0 x b - o4 * wv1 x b + wv2 x b) := by
  have k := frame_facing F b 4
  have ev := TailR0Cells.fac_eval_Yf F 4 4
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at k ev
  rw [F.zero 4 4 (by decide)] at ev
  have hA : F.f 4 (x 2) - F.f 4 (x 1) = -o4 * -F.f 4 (x 1) := by
    apply mul_left_cancel₀ (ne_of_gt h.pb4)
    linear_combination (-1 : ℝ) * ev + F.f 4 (x 1) * h.e4
  rw [k, hA]; ring

/-- `D² ⟪N7, b⟫ = h7 (-ω₃ w₀ + w₁ + w₂)`, `h7 = -f₇(x₁)`. -/
theorem s7_eq (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (h : YCham x s t o3 o4 o5) :
    Dapex x ^ 2 * ⟪F.N 7, b⟫ = -F.f 7 (x 1) * (-o3 * wv0 x b + wv1 x b + wv2 x b) := by
  have k := frame_facing F b 7
  have ev := TailR0Cells.fac_eval_Yf F 7 3
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at k ev
  rw [F.zero 7 3 (by decide)] at ev
  have hA : F.f 7 (x 0) - F.f 7 (x 1) = -o3 * -F.f 7 (x 1) := by
    apply mul_left_cancel₀ (ne_of_gt h.pa3)
    linear_combination (-1 : ℝ) * ev + F.f 7 (x 1) * h.e3
  rw [k, hA]; ring

/-- sign transfer: `⟪N, b⟫ ≤ 0` and `D² ⟪N, b⟫ = h T` with `h > 0` give `T ≤ 0`. -/
theorem T_nonpos {Dsq N h T : ℝ} (hD : 0 ≤ Dsq) (hN : N ≤ 0) (hh : 0 < h) (e : Dsq * N = h * T) :
    T ≤ 0 := by
  by_contra hc
  push Not at hc
  nlinarith [mul_pos hh hc, mul_nonpos_of_nonneg_of_nonpos hD hN]

/-- **L703d** (`046` up): `w ≤ 0`, `Dch ≥ 0` (in `YCham`), `025` weakly down, `236` down. -/
theorem f046_up (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (h : YCham x s t o3 o4 o5)
    (hw0 : wv0 x b ≤ 0) (hw1 : wv1 x b ≤ 0) (hw2 : wv2 x b ≤ 0)
    (hN2 : ⟪F.N 2, b⟫ ≤ 0) (hN7 : ⟪F.N 7, b⟫ < 0) : 0 < ⟪F.N 4, b⟫ := by
  have hD2 := Dapex_sq_pos F
  have S4 := f046_core (s2_eq F b h) (s4_eq F b h) (s7_eq F b h)
    (by linarith [F.neg 2 1 (by decide)]) (by linarith [F.neg 4 1 (by decide)])
    (by linarith [F.neg 7 1 (by decide)]) h.po3 h.po4 h.po5 h.hΔ hw0 hw1 hw2
    (mul_nonpos_of_nonneg_of_nonpos hD2.le hN2) (mul_neg_of_pos_of_neg hD2 hN7)
  by_contra hc
  push Not at hc
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hD2.le hc]

/-- **L703e** (`235` down): `q > 1`, `e > 1`, `w₁ < 0`, `025` and `236` weakly down. -/
theorem f235_down (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (h : YCham x s t o3 o4 o5)
    (hq : 1 < Yf x 3 1) (he : 1 < Yf x 5 1) (hw1 : wv1 x b < 0)
    (hN2 : ⟪F.N 2, b⟫ ≤ 0) (hN7 : ⟪F.N 7, b⟫ ≤ 0) : ⟪F.N 6, b⟫ < 0 := by
  have hD2 := Dapex_sq_pos F
  have T2 := T_nonpos hD2.le hN2 (by linarith [F.neg 2 1 (by decide)]) (s2_eq F b h)
  have T7 := T_nonpos hD2.le hN7 (by linarith [F.neg 7 1 (by decide)]) (s7_eq F b h)
  have k := frame_facing F b 6
  have e3 := TailR0Cells.fac_eval_Yf F 6 3
  have e5 := TailR0Cells.fac_eval_Yf F 6 5
  rw [F.zero 6 2 (by decide)] at k e3 e5
  rw [F.zero 6 3 (by decide)] at e3
  rw [F.zero 6 5 (by decide)] at e5
  have S6 := f235_core (S6 := Dapex x ^ 2 * ⟪F.N 6, b⟫) (h6 := -F.f 6 (x 1))
    (A60 := F.f 6 (x 0) - F.f 6 (x 1)) (A66 := F.f 6 (x 6) - F.f 6 (x 1))
    (by rw [k]; ring) (by linear_combination e3) (by linear_combination e5) h.e3 h.e5 hq he
    h.l025_3 h.l236_5 (by linarith [F.neg 6 1 (by decide)]) T2 T7 hw1
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hD2.le hc]

end Omega

/-! ## Heights over plane 246 -/

/-- Frame form of a linear functional. -/
theorem inner_frame1 (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (i : Fin 7) :
    ⟪x i - x 1, b⟫ = Yf x i 0 * ⟪x 0 - x 1, b⟫ + Yf x i 1 * ⟪x 2 - x 1, b⟫ +
      Yf x i 2 * ⟪x 6 - x 1, b⟫ := by
  have hE := T24.TailCerts.frameE_det_ne_of_fac F
  have hi : x i - x 1 = emb (frameE x 1 0 2 6) (Yf x i) := by
    rw [sub_eq_iff_eq_add']
    exact frame_eq x 1 0 2 6 hE i
  rw [hi, TailR0Cells.emb_frameE_eq, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left]

/-! ## L703: the T246 cell `E1 > 0` of residue R -/

/-- **L703 (`t246_cellPP`)**: on the residue-R tail cell (`CoreRestDomain`, `Tail`, class C, not `CellK2`,
`p < a`, `c ≤ r`), a T246 view `b` (`b ⟂ x 4 - x 2, x 6 - x 2`, `x 1` above) with the strict E1 letter
`0 < ⟪N5, b⟫`, `236` down, and `025, 0345, 046, 235` not edge-on gives `LexAny`. -/
theorem t246_cellPP {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hdom : T24.Corner.CoreRestDomain x F s t)
    (hT : Tail x) (hCl : ClassC x F) (hK : ¬ CellK2 x)
    (hpa : Yf x 3 0 < Yf x 4 0) (hcr : Yf x 4 2 ≤ Yf x 3 2)
    (b : ℝ³) (hb4 : ⟪x 4 - x 2, b⟫ = 0) (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h1 : 0 < ⟪x 1 - x 2, b⟫)
    (f5 : 0 < ⟪F.N 5, b⟫) (f7 : ⟪F.N 7, b⟫ < 0)
    (g2 : ⟪F.N 2, b⟫ ≠ 0) (g3 : ⟪F.N 3, b⟫ ≠ 0) (g4 : ⟪F.N 4, b⟫ ≠ 0) (g6 : ⟪F.N 6, b⟫ ≠ 0) :
    Gen.LexAny F := by
  have hO := hdom.1
  have C24 := T24.chamber24_of_hole hdom
  have h : YCham x s t (omega3 x) (omega4 x) (omega5 x) := C24.cham
  obtain ⟨-, hH, -, -, hs, ht, hx3, -⟩ := hdom
  have H : Facts (Yf x) s t := facts_of_fac F hs ht hx3
  have B : Basis x := ⟨H.hY0, H.hY1, H.hY2, H.hY6⟩
  have hq : 1 < Yf x 3 1 := TailWire.tail_b3_of_g F hH.1.1 hs ht hx3 hT.le
  have hbU := ResidueRShape.bU_pos B h hT hK hpa hcr
  have hA4 : 0 < Yf x 4 0 + Yf x 4 2 - 1 := by nlinarith [mul_pos h.po4 h.pb4, h.e4]
  have he : 1 < Yf x 5 1 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hA4.le (show Yf x 5 1 - 1 ≤ 0 by linarith),
      mul_pos h.pb4 (add_pos h.pa5 h.pc5)]
  have hr1 := r_lt_one_of_classC hCl
  have hDc : 0 < Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
    have := hCl.hD; rwa [Dcls_eq H] at this
  have hbq : Yf x 4 1 ≤ Yf x 3 1 := by
    have nc := C24.noCell.1.2.2.2.1
    have co := (NoCell24.coords_of_facts H).2.1
    simp only [NoCell24.Cfg.q, NoCell24.cfgY] at nc
    rw [co]; exact nc
  have hH3 := ResidueRShape.H3_neg h hpa hbq
  have hAq : 0 ≤ Yf x 3 1 * (1 - Yf x 4 2) - Yf x 4 1 * (1 - Yf x 3 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hbq) (show 0 ≤ 1 - Yf x 4 2 by linarith),
      mul_nonneg h.pb4.le (sub_nonneg.2 hcr)]
  obtain ⟨w0n, w1n, w2n⟩ := apex_w_neg F hO hb6 h1 f5
  have f8 := f346_down F b w0n.le w1n.le w2n hAq hDc.le (by linarith)
  obtain ⟨f0, f1⟩ := ApexBlock.e1_facings F hO hb6 h1 f5.le
  -- heights over plane 246
  have h5n := ResidueRShape.h5_neg B h hT hK hpa hcr hr1
  have y4 := inner_frame1 F b 4
  have y5 := inner_frame1 F b 5
  have i3 : ⟪x 3 - x 0, b⟫ = s * ⟪x 4 - x 0, b⟫ + t * ⟪x 5 - x 0, b⟫ := by
    rw [hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [inner_sub_left] at y4 y5 i3 hb4 hb6 h1 ⊢
  have ha := h.pa4
  have k0 : Yf x 4 0 * (⟪x 0, b⟫ - ⟪x 2, b⟫) = (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) * (⟪x 1, b⟫ - ⟪x 2, b⟫) := by
    linear_combination -y4 + hb4 - Yf x 4 2 * hb6
  have h0 : 0 < ⟪x 0, b⟫ - ⟪x 2, b⟫ := by
    have : 0 < Yf x 4 0 * (⟪x 0, b⟫ - ⟪x 2, b⟫) := by
      rw [k0]; exact mul_pos (by linarith [h.pb4]) h1
    exact (mul_pos_iff_of_pos_left ha).1 this
  have k5 : Yf x 4 0 * (⟪x 5, b⟫ - ⟪x 2, b⟫) = ((Yf x 4 1 + Yf x 4 2 - 1) * Yf x 5 0
      - Yf x 4 0 * (Yf x 5 1 + Yf x 5 2 - 1)) * (⟪x 1, b⟫ - ⟪x 2, b⟫) := by
    linear_combination Yf x 4 0 * y5 + Yf x 5 0 * k0 + Yf x 4 0 * Yf x 5 2 * hb6
  have h5 : ⟪x 5, b⟫ - ⟪x 2, b⟫ < 0 := by
    have : Yf x 4 0 * (⟪x 5, b⟫ - ⟪x 2, b⟫) < 0 := by
      rw [k5]; exact mul_neg_of_neg_of_pos h5n h1
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg ha.le hc]
  have h3 : ⟪x 3, b⟫ - ⟪x 2, b⟫ < 0 := by
    have hst := H.hst
    nlinarith [mul_pos hst h0, mul_neg_of_pos_of_neg ht h5]
  rcases TriView246.t246_of_letters F b (by simp only [inner_sub_left]; linarith)
      (by simp only [inner_sub_left]; linarith) (by simp only [inner_sub_left]; linarith)
      (by simp only [inner_sub_left]; linarith) (by simp only [inner_sub_left]; linarith)
      (by simp only [inner_sub_left]; linarith) f0 f1 f5 f7 f8 g2 g3 g4 g6 with hL | hBad
  · exact hL
  · exfalso
    obtain ⟨n2, hr⟩ := hBad
    have u4 := f046_up F b h w0n.le w1n.le w2n.le n2.le f7
    have d6 := f235_down F b h hq he w1n n2.le f7.le
    rcases hr with ⟨-, a4, a6⟩ | ⟨-, a4, -⟩ | ⟨-, -, a6⟩ | ⟨-, a4, -⟩ | ⟨-, a4, -⟩ <;> linarith

end Minimality.ResidueRT246
