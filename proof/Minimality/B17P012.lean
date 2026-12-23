module

public import Minimality.B17E5
public import Minimality.Type24ViewGen

@[expose] public section

set_option autoImplicit false

/-!
# b17p012: BoxL2 cascade step S7 (the P012 boundary closers)

Survivor theorem `b17_p012`: on `CoreRestDomain x F s t` and `BoxL2 x F`,
`0 ≤ n3.V012`, `n8.V012 < 0`, `h4 ≤ h3`, `h6 ≤ h3`.
-/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly Minimality.ChainAssembly
  Minimality.G13TieProof Minimality.G13TieCProof Minimality.G13CornerProof Minimality.C2E9
  Minimality.C2E36 Minimality.LexCell

namespace Minimality.B17P012

variable {x : Fin 7 → ℝ³}

/-! ## 0. pure real algebra -/

/-- `(-,+)`: the incidence identities of `n8` at `3, 4` give `(p+q)(c-1) > (a+b)(r-1)`. -/
theorem np_alg (a8 b8 c8 a b c p q r w μ : ℝ) (hp : 0 < p) (hr : 1 < r) (ha : 0 < a) (hb : 0 < b)
    (hq : 0 < q) (hw : w * p = q + r - 1) (hc8 : 0 < c8) (hb8 : 0 < b8) (ha8 : a8 < 0) (hj : b8 < c8)
    (E3 : (r - 1) * c8 + p * a8 + q * b8 = 0) (E4 : (c - 1) * c8 + a * a8 + b * b8 = 0)
    (S : 0 < w * a - b - c + 1) (h6 : -μ ≤ a + b - c * μ) (h3 : p + q - r * μ < a + b - c * μ)
    (hcr : c < r) : False := by
  have G1 : (a * q - b * p) * (c8 - b8) = p * (w * a - b - c + 1) * c8 := by
    linear_combination (-a) * E3 + p * E4 + (-(a * c8)) * hw
  have hdet : 0 < a * q - b * p := by
    have h1 : 0 < (a * q - b * p) * (c8 - b8) := by rw [G1]; exact mul_pos (mul_pos hp S) hc8
    exact (mul_pos_iff_of_pos_right (by linarith : 0 < c8 - b8)).mp h1
  have G2 : (a * q - b * p) * (b8 - a8) = c8 * ((p + q) * (c - 1) - (a + b) * (r - 1)) := by
    linear_combination (a + b) * E3 - (p + q) * E4
  have K : 0 < (p + q) * (c - 1) - (a + b) * (r - 1) := by
    have h1 : 0 < (a * q - b * p) * (b8 - a8) := mul_pos hdet (by linarith)
    rw [G2] at h1
    exact (mul_pos_iff_of_pos_left hc8).mp h1
  have hc1 : 1 < c := by
    by_contra hh
    push Not at hh
    linarith only [mul_pos (add_pos ha hb) (sub_pos.2 hr),
      mul_nonneg (add_pos hp hq).le (sub_nonneg.2 hh), K, ha, hb, hr, hp, hq, hh]
  have i1 : (r - c) * ((c - 1) * μ) ≤ (r - c) * (a + b) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have i2 : (c - 1) * (p + q - a - b) < (c - 1) * ((r - c) * μ) :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  linarith only [i1, i2, K]

/-- feasibility of the tilt for `n8 = 0`: `C (b8 - a8) < c8 (A + B)`. -/
private theorem feas1 (A B C p q r a8 b8 c8 : ℝ) (hA : 0 < A) (hB : 0 < B) (hr : 1 < r) (hb8 : 0 < b8)
    (hv : A * a8 + B * b8 = 0) (E3 : (r - 1) * c8 + p * a8 + q * b8 = 0)
    (K0 : 0 < p * B - q * A - (r - 1) * C) : C * (b8 - a8) < c8 * (A + B) := by
  have h2 : A * (r - 1) * c8 = b8 * (p * B - q * A) := by linear_combination A * E3 - p * hv
  have key : A * ((r - 1) * (c8 * (A + B) - C * (b8 - a8))) =
      (A + B) * b8 * (p * B - q * A - (r - 1) * C) := by
    linear_combination (A + B) * h2 + ((r - 1) * C) * hv
  have h3 : 0 < (A + B) * b8 * (p * B - q * A - (r - 1) * C) :=
    mul_pos (mul_pos (by linarith) hb8) K0
  rw [← key] at h3
  have h4 : 0 < (r - 1) * (c8 * (A + B) - C * (b8 - a8)) := (mul_pos_iff_of_pos_left hA).mp h3
  have h5 := (mul_pos_iff_of_pos_left (by linarith : 0 < r - 1)).mp h4
  linarith

/-- feasibility of the tilt for `n3 = n8 = 0`: `-c3 B b8 < c8 A a3`. -/
private theorem feas2 (A B p q r a8 b8 c8 a3 b3 c3 w : ℝ) (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) (hr : 1 < r)
    (hw : w * p = q + r - 1) (hD : w * A < B) (hb8 : 0 < b8) (ha3 : 0 < a3)
    (hv8 : A * a8 + B * b8 = 0) (E8 : (r - 1) * c8 + p * a8 + q * b8 = 0)
    (hv3 : A * a3 + B * b3 = 0) (E3 : (p - 1) * a3 + q * b3 + r * c3 = 0) :
    -c3 * B * b8 < c8 * A * a3 := by
  have h1 : r * c3 * B = a3 * ((1 - p) * B + q * A) := by
    linear_combination B * E3 - q * hv3 + 0 * hv8
  have h2 : (r - 1) * c8 * A = b8 * (p * B - q * A) := by linear_combination A * E8 - p * hv8
  have hD' : 0 < p * (B - w * A) := mul_pos hp (by linarith)
  have hpw : p * w * A = (q + r - 1) * A := by rw [mul_comm p w, hw]
  have hq : 0 < (p + r - 1) * B - q * A := by linarith only [mul_pos (by linarith : 0 < r - 1) (add_pos hA hB), hr, hD', hpw, hA, hB]
  have key : r * (r - 1) * (c8 * A * a3 + c3 * B * b8) = a3 * b8 * ((p + r - 1) * B - q * A) := by
    linear_combination (r * a3) * h2 + ((r - 1) * b8) * h1
  have hab : 0 < a3 * b8 * ((p + r - 1) * B - q * A) := mul_pos (mul_pos ha3 hb8) hq
  rw [← key] at hab
  have hrr : 0 < r * (r - 1) := mul_pos (by linarith) (by linarith)
  have := (mul_pos_iff_of_pos_left hrr).mp hab
  linarith

/-- a tilt parameter between the lower and the upper bound. -/
theorem exists_gamma (EE C c8 d8 : ℝ) (hEE : 0 < EE) (hd : 0 < d8) (h : C * d8 < c8 * EE) :
    ∃ γ : ℝ, C - γ * EE < 0 ∧ 0 < c8 - γ * d8 := by
  have h1 : C / EE < c8 / d8 := by rw [div_lt_div_iff₀ hEE hd]; linarith
  obtain ⟨γ, g1, g2⟩ := exists_between h1
  refine ⟨γ, ?_, ?_⟩
  · rw [div_lt_iff₀ hEE] at g1; linarith
  · rw [lt_div_iff₀ hd] at g2; linarith

private theorem exists_gamma2 (EE C c8 d8 c3 e3 : ℝ) (hEE : 0 < EE) (hd : 0 < d8) (he : 0 < e3)
    (h : C * d8 < c8 * EE) (h' : -c3 * d8 < c8 * e3) :
    ∃ γ : ℝ, C - γ * EE < 0 ∧ 0 < c8 - γ * d8 ∧ 0 < c3 + γ * e3 := by
  have h1 : C / EE < c8 / d8 := by rw [div_lt_div_iff₀ hEE hd]; linarith
  have h2 : -c3 / e3 < c8 / d8 := by rw [div_lt_div_iff₀ he hd]; linarith
  obtain ⟨γ, g1, g2⟩ := exists_between (max_lt h1 h2)
  have g1' := lt_of_le_of_lt (le_max_left _ _) g1
  have g2' := lt_of_le_of_lt (le_max_right _ _) g1
  refine ⟨γ, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hEE] at g1'; linarith
  · rw [lt_div_iff₀ hd] at g2; linarith
  · rw [div_lt_iff₀ he] at g2'; linarith

/-! ## 1. facet and depth helpers at `V012` -/

private theorem inner_V012_eq (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, V012 x⟫ = (Gm x 1 1 - Gm x 0 1) * (F.f t (x 0) - F.f t (x 1)) +
      (Gm x 0 0 - Gm x 0 1) * (F.f t (x 2) - F.f t (x 1)) := by
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

private theorem dlt_h (hM : 0 < M22_012 x) {i j : Fin 7} (h : h012 x i < h012 x j) :
    ⟪x i, V012 x⟫ < ⟪x j, V012 x⟫ := by
  have e := inner_diff_h hM.ne' i j
  rw [inner_sub_left] at e
  linarith only [mul_pos hM (sub_pos.2 h), e, hM, h]

private theorem deq_h (hM : 0 < M22_012 x) {i j : Fin 7} (h : h012 x i = h012 x j) :
    ⟪x i, V012 x⟫ = ⟪x j, V012 x⟫ := by
  have e := inner_diff_h hM.ne' i j
  rw [inner_sub_left, h, sub_self, mul_zero] at e
  linarith

private theorem inner_v1 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (γ : ℝ) :
    ⟪F.N t, x 6 - x 1 - γ • (x 2 - x 0)⟫ =
      (F.f t (x 6) - F.f t (x 1)) - γ * (F.f t (x 2) - F.f t (x 0)) := by
  rw [inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

private theorem inner_gram_aux (e0 e1 e2 : ℝ³) (γ : ℝ) :
    ⟪e0 - e1, e2 - γ • (e1 - e0)⟫ =
      -(⟪e1, e2⟫ - ⟪e0, e2⟫) + γ * ((⟪e1, e1⟫ - ⟪e0, e1⟫) + (⟪e0, e0⟫ - ⟪e0, e1⟫)) := by
  have c : ⟪e1, e0⟫ = ⟪e0, e1⟫ := real_inner_comm e0 e1
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_right, c]
  ring

private theorem inner_x02_v1 (γ : ℝ) :
    ⟪x 0 - x 2, x 6 - x 1 - γ • (x 2 - x 0)⟫ =
      -(Gm x 1 2 - Gm x 0 2) +
        γ * ((Gm x 1 1 - Gm x 0 1) + (Gm x 0 0 - Gm x 0 1)) := by
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have h02 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have h20 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  rw [g00, g01, g02, g11, g12, h02, h20]
  exact inner_gram_aux _ _ _ γ

/-! ## 2. the closers (standalone: sign facts to `Gen.LexAny`) -/

def rimP012A : ZMod 5 → Fin 7 := ![0, 2, 6, 3, 5]
def rimP012D : ZMod 5 → Fin 7 := ![0, 2, 6, 3, 4]
def rimU : ZMod 4 → Fin 7 := ![0, 2, 6, 4]

/-- `n3 < 0, n8 = 0`: view `(V012, -E, E2)`, rim `0-2-6-3-5`. -/
theorem closerA (F : S0xFac 9 s0x_S24 x) (h0 : ⟪F.N 0, V012 x⟫ = 0) (h5 : ⟪F.N 5, V012 x⟫ < 0)
    (h8 : ⟪F.N 8, V012 x⟫ = 0) (h8E : 0 < ⟪F.N 8, x 2 - x 0⟫) (h3 : ⟪F.N 3, V012 x⟫ < 0)
    (h2 : 0 < ⟪F.N 2, V012 x⟫) (h7 : 0 < ⟪F.N 7, V012 x⟫) (h6 : 0 < ⟪F.N 6, V012 x⟫)
    (e20 : ⟪x 2, V012 x⟫ = ⟪x 0, V012 x⟫) (l62 : ⟪x 6, V012 x⟫ < ⟪x 2, V012 x⟫)
    (hL : ⟪x 0, V012 x⟫ < ⟪x 5, V012 x⟫ ∨ ⟪x 3, V012 x⟫ < ⟪x 5, V012 x⟫) : Gen.LexAny F := by
  have f81 : ⟪F.N 8, x 0 - x 2⟫ < 0 := by rw [← neg_sub, inner_neg_right]; linarith
  exact T24.ViewGen.lexAny_of_view F ![.free, .pair 0 2, .pair 6 1] ![V012 x, 0, 0] rimP012A {2, 6, 7}
    {0, 3, 5, 8}
    [(0, 0, .zero), (5, 0, .neg), (8, 0, .zero), (8, 1, .neg), (3, 0, .neg), (2, 0, .pos), (7, 0, .pos),
      (6, 0, .pos)] ⟨h0, h5, h8, f81, h3, h2, h7, h6⟩
    [[(2, 0, 0, .zero)], [(6, 2, 0, .neg)], [(0, 5, 0, .neg), (3, 5, 0, .neg)]] ⟨e20, l62, hL⟩
    [] trivial [] trivial (by decide +kernel)

/-- `n3 = 0, n8 < 0`, and `3` below `4` or `6`: view `(V012, -E, E2)`, rim `0-2-6-3-4`. -/
private theorem closerD (F : S0xFac 9 s0x_S24 x) (h0 : ⟪F.N 0, V012 x⟫ = 0) (h4 : ⟪F.N 4, V012 x⟫ < 0)
    (h5 : ⟪F.N 5, V012 x⟫ < 0) (h8 : ⟪F.N 8, V012 x⟫ < 0) (h3 : ⟪F.N 3, V012 x⟫ = 0)
    (h2 : 0 < ⟪F.N 2, V012 x⟫) (h7 : 0 < ⟪F.N 7, V012 x⟫)
    (e20 : ⟪x 2, V012 x⟫ = ⟪x 0, V012 x⟫) (l62 : ⟪x 6, V012 x⟫ < ⟪x 2, V012 x⟫)
    (hL : ⟪x 3, V012 x⟫ < ⟪x 4, V012 x⟫ ∨ ⟪x 3, V012 x⟫ < ⟪x 6, V012 x⟫) : Gen.LexAny F := by
  exact T24.ViewGen.lexAny_of_view F ![.free, .pair 0 2, .pair 6 1] ![V012 x, 0, 0] rimP012D {2, 3, 7}
    {0, 4, 5, 8}
    [(0, 0, .zero), (4, 0, .neg), (5, 0, .neg), (8, 0, .neg), (3, 0, .zero), (2, 0, .pos), (7, 0, .pos)]
    ⟨h0, h4, h5, h8, h3, h2, h7⟩
    [[(2, 0, 0, .zero)], [(6, 2, 0, .neg)], [(3, 4, 0, .neg), (3, 6, 0, .neg)]] ⟨e20, l62, hL⟩
    [] trivial [] trivial (by decide +kernel)

/-- `n3 = 0, n8 > 0`: view `(V012, -E, E2)`, rim `0-2-6-4`. -/
private theorem closerE (F : S0xFac 9 s0x_S24 x) (h0 : ⟪F.N 0, V012 x⟫ = 0) (h4 : ⟪F.N 4, V012 x⟫ < 0)
    (h5 : ⟪F.N 5, V012 x⟫ < 0) (h8 : 0 < ⟪F.N 8, V012 x⟫) (h3 : ⟪F.N 3, V012 x⟫ = 0)
    (h2 : 0 < ⟪F.N 2, V012 x⟫) (h7 : 0 < ⟪F.N 7, V012 x⟫)
    (e20 : ⟪x 2, V012 x⟫ = ⟪x 0, V012 x⟫) (l62 : ⟪x 6, V012 x⟫ < ⟪x 2, V012 x⟫) : Gen.LexAny F := by
  exact T24.ViewGen.lexAny_of_view F ![.free, .pair 0 2, .pair 6 1] ![V012 x, 0, 0] rimU {2, 3, 7, 8}
    {0, 4, 5}
    [(0, 0, .zero), (4, 0, .neg), (5, 0, .neg), (8, 0, .pos), (3, 0, .zero), (2, 0, .pos), (7, 0, .pos)]
    ⟨h0, h4, h5, h8, h3, h2, h7⟩
    [[(2, 0, 0, .zero)], [(6, 2, 0, .neg)]] ⟨e20, l62⟩ [] trivial [] trivial (by decide +kernel)

/-- `n3 > 0, n8 = 0`: view `(V012, E2 - γ E)`, rim `0-2-6-4`. -/
theorem closerB (F : S0xFac 9 s0x_S24 x) (γ : ℝ) (h0 : ⟪F.N 0, V012 x⟫ = 0)
    (h4 : ⟪F.N 4, V012 x⟫ < 0) (h5 : ⟪F.N 5, V012 x⟫ < 0) (h8 : ⟪F.N 8, V012 x⟫ = 0)
    (h3 : 0 < ⟪F.N 3, V012 x⟫) (h2 : 0 < ⟪F.N 2, V012 x⟫) (h7 : 0 < ⟪F.N 7, V012 x⟫)
    (f01 : ⟪F.N 0, x 6 - x 1 - γ • (x 2 - x 0)⟫ < 0) (f81 : 0 < ⟪F.N 8, x 6 - x 1 - γ • (x 2 - x 0)⟫)
    (e20 : ⟪x 2, V012 x⟫ = ⟪x 0, V012 x⟫) (l62 : ⟪x 6, V012 x⟫ < ⟪x 2, V012 x⟫)
    (l20 : ⟪x 2, x 6 - x 1 - γ • (x 2 - x 0)⟫ < ⟪x 0, x 6 - x 1 - γ • (x 2 - x 0)⟫) : Gen.LexAny F := by
  exact T24.ViewGen.lexAny_of_view F ![.free, .free, .free]
    ![V012 x, x 6 - x 1 - γ • (x 2 - x 0), 0] rimU {2, 3, 7, 8} {0, 4, 5}
    [(0, 0, .zero), (0, 1, .neg), (4, 0, .neg), (5, 0, .neg), (2, 0, .pos), (7, 0, .pos), (8, 0, .zero),
      (8, 1, .pos), (3, 0, .pos)] ⟨h0, f01, h4, h5, h2, h7, h8, f81, h3⟩
    [[(2, 0, 0, .zero)], [(2, 0, 1, .neg)], [(6, 2, 0, .neg)]] ⟨e20, l20, l62⟩ [] trivial [] trivial
    (by decide +kernel)

/-- `n3 = 0, n8 = 0`: view `(V012, E2 - γ E)`, rim `0-2-6-4`. -/
private theorem closerC (F : S0xFac 9 s0x_S24 x) (γ : ℝ) (h0 : ⟪F.N 0, V012 x⟫ = 0)
    (h4 : ⟪F.N 4, V012 x⟫ < 0) (h5 : ⟪F.N 5, V012 x⟫ < 0) (h8 : ⟪F.N 8, V012 x⟫ = 0)
    (h3 : ⟪F.N 3, V012 x⟫ = 0) (h2 : 0 < ⟪F.N 2, V012 x⟫) (h7 : 0 < ⟪F.N 7, V012 x⟫)
    (f01 : ⟪F.N 0, x 6 - x 1 - γ • (x 2 - x 0)⟫ < 0) (f81 : 0 < ⟪F.N 8, x 6 - x 1 - γ • (x 2 - x 0)⟫)
    (f31 : 0 < ⟪F.N 3, x 6 - x 1 - γ • (x 2 - x 0)⟫)
    (e20 : ⟪x 2, V012 x⟫ = ⟪x 0, V012 x⟫) (l62 : ⟪x 6, V012 x⟫ < ⟪x 2, V012 x⟫)
    (l20 : ⟪x 2, x 6 - x 1 - γ • (x 2 - x 0)⟫ < ⟪x 0, x 6 - x 1 - γ • (x 2 - x 0)⟫) : Gen.LexAny F := by
  exact T24.ViewGen.lexAny_of_view F ![.free, .free, .free]
    ![V012 x, x 6 - x 1 - γ • (x 2 - x 0), 0] rimU {2, 3, 7, 8} {0, 4, 5}
    [(0, 0, .zero), (0, 1, .neg), (4, 0, .neg), (5, 0, .neg), (2, 0, .pos), (7, 0, .pos), (8, 0, .zero),
      (8, 1, .pos), (3, 0, .zero), (3, 1, .pos)] ⟨h0, f01, h4, h5, h2, h7, h8, f81, h3, f31⟩
    [[(2, 0, 0, .zero)], [(2, 0, 1, .neg)], [(6, 2, 0, .neg)]] ⟨e20, l20, l62⟩ [] trivial [] trivial
    (by decide +kernel)

/-- `feas2` in the form used for the tilt interval. -/
private theorem feas2' (A B p q r a8 b8 c8 a3 b3 c3 w : ℝ) (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) (hr : 1 < r)
    (hw : w * p = q + r - 1) (hD : w * A < B) (hb8 : 0 < b8) (ha3 : 0 < a3)
    (hv8 : A * a8 + B * b8 = 0) (E8 : (r - 1) * c8 + p * a8 + q * b8 = 0)
    (hv3 : A * a3 + B * b3 = 0) (E3 : (p - 1) * a3 + q * b3 + r * c3 = 0) :
    -c3 * (b8 - a8) < c8 * (a3 - b3) := by
  have h := feas2 A B p q r a8 b8 c8 a3 b3 c3 w hA hB hp hr hw hD hb8 ha3 hv8 E8 hv3 E3
  have key : A * B * (c8 * (a3 - b3) + c3 * (b8 - a8)) = (A + B) * (c8 * A * a3 + c3 * B * b8) := by
    linear_combination (-(A * c8)) * hv3 + (-(B * c3)) * hv8
  have h1 : 0 < (A + B) * (c8 * A * a3 + c3 * B * b8) :=
    mul_pos (by linarith) (by linarith)
  rw [← key] at h1
  have h2 := (mul_pos_iff_of_pos_left (mul_pos hA hB)).mp h1
  linarith

/-! ## 3. geometry glue -/

/-- `wd - e - f + 1 > 0` at vertex `4` (strict `236` support). -/
theorem wd4_pos (F : S0xFac 9 s0x_S24 x) :
    0 < omega3 x * oblX0 x 4 - oblX2 x 4 - oblX6 x 4 + 1 := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hwp := omega3_mul_X0 F
  have h3 := B17.b17_frep F 7 3
  have h5 := B17.b17_frep F 7 4
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at h3
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at h5
  have hu : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have h50 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have key : oblX0 x 3 * F.f 7 (x 4) =
      F.f 7 (x 1) * (oblX0 x 3 * (omega3 x * oblX0 x 4 - oblX2 x 4 - oblX6 x 4 + 1)) := by
    linear_combination (oblX0 x 3) * h5 - (oblX0 x 4) * h3 + (-(F.f 7 (x 1) * oblX0 x 4)) * hwp
  by_contra hn
  push Not at hn
  linarith only [mul_nonneg hp.le (neg_nonneg.2 hn), mul_pos hp (neg_pos.2 hu),
    mul_nonneg (mul_nonneg hp.le (neg_nonneg.2 hn)) (neg_nonneg.2 hu.le),
    mul_pos hp (neg_pos.2 h50), key, hp, hn, hu, h50]

/-- Facet incidence in oblique coordinates (`v` and `6` on facet `t`). -/
theorem inc_t (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) (hv : v ∈ s0x_S24 t)
    (h6 : 6 ∈ s0x_S24 t) :
    (oblX6 x v - 1) * (-F.f t (x 1)) + oblX0 x v * (F.f t (x 0) - F.f t (x 1)) +
      oblX2 x v * (F.f t (x 2) - F.f t (x 1)) = 0 := by
  have h := B17.b17_frep F t v
  rw [F.zero t v hv, F.zero t 6 h6] at h
  linear_combination (-1 : ℝ) * h

/-- `n8` at the foot: `b8 > 0`, `a8 < 0` once `n8.V012 ≥ 0`. -/
theorem n8_facts (F : S0xFac 9 s0x_S24 x) (hr : 1 < oblX6 x 3) (hA : 0 < Gm x 1 1 - Gm x 0 1)
    (hD : omega3 x * (Gm x 1 1 - Gm x 0 1) < Gm x 0 0 - Gm x 0 1) (hv8 : 0 ≤ ⟪F.N 8, V012 x⟫) :
    0 < F.f 8 (x 2) - F.f 8 (x 1) ∧ F.f 8 (x 0) - F.f 8 (x 1) < 0 := by
  have hk := C2E9.k8_of_r F hr
  have eb : bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [bE9, Minimality.T24.HC.capView, one_smul, zero_smul, add_zero]
  rw [eb, inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub] at hk
  rw [inner_V012_eq] at hv8
  have hw := omega3_pos_of_r F hr
  have hb8 : 0 < F.f 8 (x 2) - F.f 8 (x 1) := by
    by_contra hh
    push Not at hh
    linarith only [mul_nonneg (sub_nonneg.2 hD.le) (neg_nonneg.2 hh), mul_neg_of_pos_of_neg hA hk,
      hv8, hD, hh, hA, hk]
  refine ⟨hb8, ?_⟩
  nlinarith [mul_pos hw hb8]

private theorem inner_rep_aux (e0 e1 e2 : ℝ³) (p q r : ℝ) :
    ⟪p • e0 + q • e1 + (r - 1) • e2, e1 - e0⟫ =
      -(p * (⟪e0, e0⟫ - ⟪e0, e1⟫) - q * (⟪e1, e1⟫ - ⟪e0, e1⟫) -
        (r - 1) * (⟪e1, e2⟫ - ⟪e0, e2⟫)) := by
  have c : ⟪e1, e0⟫ = ⟪e0, e1⟫ := real_inner_comm e0 e1
  have c2 : ⟪e2, e0⟫ = ⟪e0, e2⟫ := real_inner_comm e0 e2
  have c3 : ⟪e2, e1⟫ = ⟪e1, e2⟫ := real_inner_comm e1 e2
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left, c, c2, c3]
  ring

/-- `z3 < z6` at `E` as the positivity of `K0 = pB - qA - (r-1) C`. -/
private theorem K0_of_rows (F : S0xFac 9 s0x_S24 x)
    (hz : ⟪x 3, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫) :
    0 < oblX0 x 3 * (Gm x 0 0 - Gm x 0 1) - oblX2 x 3 * (Gm x 1 1 - Gm x 0 1) -
      (oblX6 x 3 - 1) * (Gm x 1 2 - Gm x 0 2) := by
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have r3 := Minimality.Cell2LC.hrep x F 3
  have h36 : x 3 - x 6 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) +
      (oblX6 x 3 - 1) • (x 6 - x 1) := by
    rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, r3]; module
  have hE : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have h := inner_rep_aux (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (oblX0 x 3) (oblX2 x 3) (oblX6 x 3)
  rw [← h36, ← hE, inner_sub_left] at h
  rw [g00, g01, g02, g11, g12]
  linarith

/-- (a) `n3 < 0 < n8` at `V012` contradicts `BoxL2V012`. -/
theorem p012_np_false {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : BoxL2 x F) (h3 : ⟪F.N 3, V012 x⟫ < 0) (h8 : 0 < ⟪F.N 8, V012 x⟫) : False := by
  have hR := G10DUWire.notRupert_of_coreRest hCR
  have hV := BoxV012Proof.boxL2_v012 F hCR hR hb
  obtain ⟨-, hh34, hh64, hcr⟩ := hV.2.2.2.2.2.2 h3 h8
  have hO := hCR.1
  have B := base_of_ob1 F hO
  have hM := B.hMpos
  obtain ⟨hA, -, -, -⟩ := v012_pos_of_ob1 F hO
  have hr := A8.r_gt_of_n7_pos hCR hb.2
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  obtain ⟨y40, y41, y42⟩ := TailK1aClose.yf_obl F 4
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hD := B17.boxL2_D_pos hCR hb
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq0 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have ha : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hwp := omega3_mul_X0 F
  have hc8 : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  obtain ⟨hb8, ha8⟩ := n8_facts F hr' hA hD h8.le
  have hj : F.f 8 (x 2) - F.f 8 (x 1) < -F.f 8 (x 1) := by linarith [F.neg 8 2 (by decide)]
  have E3 := inc_t F 8 3 (by decide) (by decide)
  have E4 := inc_t F 8 4 (by decide) (by decide)
  have hS := wd4_pos F
  have h3e : h012 x 3 = (oblX0 x 3 + oblX2 x 3) - oblX6 x 3 * mu012 x := by
    rw [h012_eq F hM.ne' 3, y30, y31, y32]
  have h4e : h012 x 4 = (oblX0 x 4 + oblX2 x 4) - oblX6 x 4 * mu012 x := by
    rw [h012_eq F hM.ne' 4, y40, y41, y42]
  rw [B.hh6, h4e] at hh64
  rw [h3e, h4e] at hh34
  rw [y42, y32] at hcr
  exact np_alg _ _ _ (oblX0 x 4) (oblX2 x 4) (oblX6 x 4) (oblX0 x 3) (oblX2 x 3) (oblX6 x 3)
    (omega3 x) (mu012 x) hp hr' ha hb4 hq0 hwp hc8 hb8 ha8 hj E3 E4 hS hh64 hh34 hcr

/-! ## 4. the survivor theorem -/

theorem b17_p012 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hb : BoxL2 x F) :
    0 ≤ ⟪F.N 3, V012 x⟫ ∧ ⟪F.N 8, V012 x⟫ < 0 ∧ h012 x 4 ≤ h012 x 3 ∧ h012 x 6 ≤ h012 x 3 := by
  have hL : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hR := G10DUWire.notRupert_of_coreRest hCR
  have hV := BoxV012Proof.boxL2_v012 F hCR hR hb
  have hch := Minimality.T24.chamber24_of_hole hCR
  have hO := hCR.1
  have B := base_of_ob1 F hO
  have hM := B.hMpos
  have h4 := hV.1
  have h6 := hV.2.1
  have h5 := n5_neg F hO
  have h7 := hb.2
  have h2 := B.hf2
  have h0 := B.hf0
  have e20 := deq_h hM (by rw [B.hh2, B.hh0] : h012 x 2 = h012 x 0)
  have l62 := dlt_h hM (by rw [B.hh6, B.hh2]; linarith [B.hmu] : h012 x 6 < h012 x 2)
  have hL5 : ⟪x 0, V012 x⟫ < ⟪x 5, V012 x⟫ ∨ ⟪x 3, V012 x⟫ < ⟪x 5, V012 x⟫ := by
    rcases l2_strict F hM.ne' hch (fr_of_chamber hch) with h | h
    · left; rw [B.hh2] at h; exact dlt_h hM (by rw [B.hh0]; exact h)
    · right; exact dlt_h hM h
  obtain ⟨hA, hB', -, -⟩ := v012_pos_of_ob1 F hO
  have hr := A8.r_gt_of_n7_pos hCR h7
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  obtain ⟨hq, hk, h2', hCA, hs⟩ := A11.crown_data_of_rgt1 hCR hr
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hD := B17.boxL2_D_pos hCR hb
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hwp := omega3_mul_X0 F
  have hc8 : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  have hz := (B17.e_rows_strict F hO hr' hq' hD hCA.2.1).1
  have K0 := K0_of_rows F hz
  have E8 := inc_t F 8 3 (by decide) (by decide)
  have f01 : ∀ γ : ℝ, ⟪F.N 0, x 6 - x 1 - γ • (x 2 - x 0)⟫ < 0 := fun γ => by
    rw [inner_v1, F.zero 0 1 (by decide), F.zero 0 2 (by decide), F.zero 0 0 (by decide)]
    linarith [F.neg 0 6 (by decide)]
  have f81 : ∀ γ : ℝ, 0 < (-F.f 8 (x 1)) - γ * ((F.f 8 (x 2) - F.f 8 (x 1)) - (F.f 8 (x 0) - F.f 8 (x 1))) →
      0 < ⟪F.N 8, x 6 - x 1 - γ • (x 2 - x 0)⟫ := fun γ h => by
    rw [inner_v1, F.zero 8 6 (by decide)]; linarith
  have l20 : ∀ γ : ℝ, (Gm x 1 2 - Gm x 0 2) - γ * ((Gm x 1 1 - Gm x 0 1) + (Gm x 0 0 - Gm x 0 1)) < 0 →
      ⟪x 2, x 6 - x 1 - γ • (x 2 - x 0)⟫ < ⟪x 0, x 6 - x 1 - γ • (x 2 - x 0)⟫ := fun γ h => by
    have := inner_x02_v1 (x := x) γ
    rw [inner_sub_left] at this
    linarith
  rcases lt_trichotomy ⟪F.N 3, V012 x⟫ 0 with h3 | h3 | h3
  · rcases lt_trichotomy ⟪F.N 8, V012 x⟫ 0 with h8 | h8 | h8
    · exact absurd ⟨h3, h8⟩ hV.2.2.2.1
    · exfalso
      apply hL
      obtain ⟨hb8, ha8⟩ := n8_facts F hr' hA hD h8.ge
      exact closerA F h0 h5 h8 (by rw [F.inner_sub]; linarith) h3 h2 h7 h6 e20 l62 hL5
    · exact (p012_np_false hCR hb h3 h8).elim
  · rcases lt_trichotomy ⟪F.N 8, V012 x⟫ 0 with h8 | h8 | h8
    · refine ⟨h3.ge, h8, ?_, ?_⟩
      · by_contra hh
        push Not at hh
        exact hL (closerD F h0 h4 h5 h8 h3 h2 h7 e20 l62 (Or.inl (dlt_h hM hh)))
      · by_contra hh
        push Not at hh
        exact hL (closerD F h0 h4 h5 h8 h3 h2 h7 e20 l62 (Or.inr (dlt_h hM hh)))
    · exfalso
      apply hL
      obtain ⟨hb8, ha8⟩ := n8_facts F hr' hA hD h8.ge
      have hv8 := h8
      rw [inner_V012_eq] at hv8
      have hv3 := h3
      rw [inner_V012_eq] at hv3
      have ha3 : 0 < F.f 3 (x 0) - F.f 3 (x 1) := by
        rw [F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
      have E3 : (oblX0 x 3 - 1) * (F.f 3 (x 0) - F.f 3 (x 1)) +
          oblX2 x 3 * (F.f 3 (x 2) - F.f 3 (x 1)) + oblX6 x 3 * (F.f 3 (x 6) - F.f 3 (x 1)) = 0 := by
        have h := B17.b17_frep F 3 3
        rw [F.zero 3 3 (by decide), F.zero 3 0 (by decide)] at h
        rw [F.zero 3 0 (by decide)]
        linear_combination (-1 : ℝ) * h
      have h1 := feas1 _ _ _ _ _ _ _ _ _ hA hB' hr' hb8 hv8 E8 K0
      have h2' := feas2' _ _ _ _ _ _ _ _ _ _ _ _ hA hB' hp hr' hwp hD hb8 ha3 hv8 E8 hv3 E3
      obtain ⟨γ, g1, g2, g3⟩ := exists_gamma2 _ _ _ _ _ _ (by linarith) (by linarith)
        (by linarith [F.neg 3 2 (by decide), F.zero 3 0 (by decide)]) h1 h2'
      refine closerC F γ h0 h4 h5 h8 h3 h2 h7 (f01 γ) (f81 γ g2) ?_ e20 l62 (l20 γ g1)
      rw [inner_v1]
      linarith
    · exfalso
      exact hL (closerE F h0 h4 h5 h8 h3 h2 h7 e20 l62)
  · rcases lt_trichotomy ⟪F.N 8, V012 x⟫ 0 with h8 | h8 | h8
    · exact ⟨h3.le, h8, (hV.2.2.2.2.2.1 h3 h8).1, (hV.2.2.2.2.2.1 h3 h8).2⟩
    · exfalso
      apply hL
      obtain ⟨hb8, ha8⟩ := n8_facts F hr' hA hD h8.ge
      have hv8 := h8
      rw [inner_V012_eq] at hv8
      have h1 := feas1 _ _ _ _ _ _ _ _ _ hA hB' hr' hb8 hv8 E8 K0
      obtain ⟨γ, g1, g2⟩ := exists_gamma _ _ _ _ (by linarith) (by linarith) h1
      exact closerB F γ h0 h4 h5 h8 h3 h2 h7 (f01 γ) (f81 γ g2) e20 l62 (l20 γ g1)
    · exact absurd ⟨h3, h8⟩ hV.2.2.1

end Minimality.B17P012
