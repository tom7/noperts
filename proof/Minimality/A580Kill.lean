module

public import Minimality.LC126Red

/-!
# A580Kill: `LC126Fail` branch kills at `V126` when `a > 1` or `d > 1` (Carbon A580, Part 1)

Facet values at `V126 = A (x2 - x1) + B (x6 - x1)`: `n2 = ⟪N 025, V126⟫`, `n3 = ⟪N 0345, V126⟫`,
`n4 = ⟪N 046, V126⟫`.  With `X = (d + e - 1) B - f A`, `Y = (a + c - 1) A - b B`,
`D = (d + e - 1)(a + c - 1) - f b`, `val = A (c (1 - d) - f (1 - a)) + B (e (1 - a) - b (1 - d))`:
`f n2 = -k2 X`, `b n4 = -k4 Y`, `(e c - f b) n3 = k3 val` (`k_i > 0`) and
`D val = Y (1 - d) P + X (1 - a) Q` (`LC126Red.id7`, `P, Q > 0` chamber of vertices 4, 5).

* `caseI_kill` (`a, d ≥ 1`): `(n2, n3, n4) = (D, U, D)` is impossible (kills `#8`, `#15`, `#16`).
  No `CbarIn` needed (as `LC126Red.no7`).
* `caseII_kill` (`a ≥ 1 ≥ d`, `CbarIn`): `(U, D, D)` and `(D, U, U)` are impossible
  (kills `#10`, `#14` and `#12`).
* `caseIIm_kill` (`d ≥ 1 ≥ a`, `CbarIn`): `(D, D, U)` and `(U, U, D)` are impossible
  (kills `#9`, `#13` and `#11`).
-/

@[expose] public section

namespace Minimality.A580Kill

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym Minimality.T24.Z0
open Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.Frame Minimality.RimCell
open Minimality.TailK2Close Minimality.TailR0Cells Minimality.FootView012
open Minimality.CoverOB1 Minimality.FootView012b Minimality.FootView012f Minimality.FootView126
open Minimality.LC126Red

/-! ### 1. Pure sign cores -/

/-- The value identity of `id7` read as `D * val = Y (1 - d) P + X (1 - a) Q`. -/
theorem dval (a b c d e f A B : ℝ) :
    ((d + e - 1) * (a + c - 1) - f * b) *
        (A * (c * (1 - d) - f * (1 - a)) + B * (e * (1 - a) - b * (1 - d))) =
      ((a + c - 1) * A - b * B) * (1 - d) * (f * (1 - a - b) + c * (d + e - 1)) +
      ((d + e - 1) * B - f * A) * (1 - a) * (b * (1 - d - f) + e * (a + c - 1)) :=
  id7 a b c d e f A B

/-- Case I core (`a, d ≥ 1`): `n2 < 0`, `n4 < 0` force `n3 ≤ 0`. -/
theorem coreI {a b c d e f A B n2 n3 n4 k2 k3 k4 : ℝ} (hb : 0 < b) (hf : 0 < f)
    (hA : 0 < A) (hB : 0 < B) (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4)
    (hE : 0 < e * c - f * b) (hP : 0 < f * (1 - a - b) + c * (d + e - 1))
    (hQ : 0 < b * (1 - d - f) + e * (a + c - 1))
    (e2 : f * n2 = k2 * (f * A + (1 - d - e) * B))
    (e4 : b * n4 = k4 * ((1 - a - c) * A + b * B))
    (e3 : (e * c - f * b) * n3 =
      k3 * (A * (c * (1 - d) - f * (1 - a)) + B * (e * (1 - a) - b * (1 - d))))
    (ha : 1 ≤ a) (hd : 1 ≤ d) (h2 : n2 < 0) (h4 : n4 < 0) : n3 ≤ 0 := by
  have hX : 0 < (d + e - 1) * B - f * A := by
    have h1 : f * n2 < 0 := mul_neg_of_pos_of_neg hf h2
    rw [e2] at h1
    have := neg_of_mul_neg_right h1 hk2.le
    linarith
  have hY : 0 < (a + c - 1) * A - b * B := by
    have h1 : b * n4 < 0 := mul_neg_of_pos_of_neg hb h4
    rw [e4] at h1
    have := neg_of_mul_neg_right h1 hk4.le
    linarith
  have hD : 0 < (d + e - 1) * (a + c - 1) - f * b := by
    have m1 : f * A < (d + e - 1) * B := by linarith
    have m2 : b * B < (a + c - 1) * A := by linarith
    have := mul_lt_mul'' m1 m2 (mul_pos hf hA).le (mul_pos hb hB).le
    nlinarith [mul_pos hA hB]
  have hval : A * (c * (1 - d) - f * (1 - a)) + B * (e * (1 - a) - b * (1 - d)) ≤ 0 := by
    have r1 : ((a + c - 1) * A - b * B) * (1 - d) * (f * (1 - a - b) + c * (d + e - 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hY.le (by linarith)) hP.le
    have r2 : ((d + e - 1) * B - f * A) * (1 - a) * (b * (1 - d - f) + e * (a + c - 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hX.le (by linarith)) hQ.le
    have hs := dval a b c d e f A B
    by_contra hn; push Not at hn
    have := mul_pos hD hn
    linarith
  have : (e * c - f * b) * n3 ≤ 0 := by rw [e3]; exact mul_nonpos_of_nonneg_of_nonpos hk3.le hval
  by_contra hn; push Not at hn
  linarith [mul_pos hE hn]

/-- `val ≥ 0 → n3 ≥ 0` and `val ≤ 0 → n3 ≤ 0` from `(e c - f b) n3 = k3 val`. -/
theorem n3_of_val {e c f b n3 k3 v : ℝ} (hE : 0 < e * c - f * b) (hk3 : 0 < k3)
    (e3 : (e * c - f * b) * n3 = k3 * v) : (0 ≤ v → 0 ≤ n3) ∧ (v ≤ 0 → n3 ≤ 0) := by
  constructor
  · intro hv; by_contra hn; push Not at hn
    nlinarith [mul_neg_of_pos_of_neg hE hn, mul_nonneg hk3.le hv]
  · intro hv; by_contra hn; push Not at hn
    nlinarith [mul_pos hE hn, mul_nonpos_of_nonneg_of_nonpos hk3.le hv]

/-- `X`, `Y` signs from the facet values. -/
theorem xy_signs {a b c d e f A B n2 n4 k2 k4 : ℝ} (hb : 0 < b) (hf : 0 < f)
    (hk2 : 0 < k2) (hk4 : 0 < k4)
    (e2 : f * n2 = k2 * (f * A + (1 - d - e) * B))
    (e4 : b * n4 = k4 * ((1 - a - c) * A + b * B)) :
    (n2 < 0 → 0 < (d + e - 1) * B - f * A) ∧ (0 < n2 → (d + e - 1) * B - f * A < 0) ∧
    (n4 < 0 → 0 < (a + c - 1) * A - b * B) ∧ (0 < n4 → (a + c - 1) * A - b * B < 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 : f * n2 < 0 := mul_neg_of_pos_of_neg hf h
    rw [e2] at h1; have := neg_of_mul_neg_right h1 hk2.le; linarith
  · have h1 : 0 < f * n2 := mul_pos hf h
    rw [e2] at h1; have := pos_of_mul_pos_right h1 hk2.le; linarith
  · have h1 : b * n4 < 0 := mul_neg_of_pos_of_neg hb h
    rw [e4] at h1; have := neg_of_mul_neg_right h1 hk4.le; linarith
  · have h1 : 0 < b * n4 := mul_pos hb h
    rw [e4] at h1; have := pos_of_mul_pos_right h1 hk4.le; linarith

/-- Case II core (`a ≥ 1 ≥ d`, `D > 0`): `n2 > 0 ∧ n4 < 0 → n3 ≥ 0` and `n2 < 0 ∧ n4 > 0 → n3 ≤ 0`. -/
theorem coreII {a b c d e f A B n2 n3 n4 k2 k3 k4 : ℝ} (hb : 0 < b) (hf : 0 < f)
    (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4)
    (hE : 0 < e * c - f * b) (hP : 0 < f * (1 - a - b) + c * (d + e - 1))
    (hQ : 0 < b * (1 - d - f) + e * (a + c - 1))
    (hD : 0 < (d + e - 1) * (a + c - 1) - f * b)
    (e2 : f * n2 = k2 * (f * A + (1 - d - e) * B))
    (e4 : b * n4 = k4 * ((1 - a - c) * A + b * B))
    (e3 : (e * c - f * b) * n3 =
      k3 * (A * (c * (1 - d) - f * (1 - a)) + B * (e * (1 - a) - b * (1 - d))))
    (ha : 1 ≤ a) (hd : d ≤ 1) :
    (0 < n2 → n4 < 0 → 0 ≤ n3) ∧ (n2 < 0 → 0 < n4 → n3 ≤ 0) := by
  have hs := dval a b c d e f A B
  obtain ⟨x1, x2, y1, y2⟩ := xy_signs hb hf hk2 hk4 e2 e4
  obtain ⟨v1, v2⟩ := n3_of_val hE hk3 e3
  constructor
  · intro h2 h4
    have r1 := mul_nonneg (mul_nonneg (y1 h4).le (by linarith : (0:ℝ) ≤ 1 - d)) hP.le
    have r2 := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (x2 h2).le
      (by linarith : 1 - a ≤ 0)) hQ.le
    refine v1 ?_
    by_contra hn; push Not at hn
    nlinarith [mul_neg_of_pos_of_neg hD hn]
  · intro h2 h4
    have r1 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (y2 h4).le
      (by linarith : (0:ℝ) ≤ 1 - d)) hP.le
    have r2 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (x1 h2).le
      (by linarith : 1 - a ≤ 0)) hQ.le
    refine v2 ?_
    by_contra hn; push Not at hn
    nlinarith [mul_pos hD hn]

/-- Mirror Case II core (`d ≥ 1 ≥ a`, `D > 0`): `n2 < 0 ∧ n4 > 0 → n3 ≥ 0` and
`n2 > 0 ∧ n4 < 0 → n3 ≤ 0`. -/
theorem coreIIm {a b c d e f A B n2 n3 n4 k2 k3 k4 : ℝ} (hb : 0 < b) (hf : 0 < f)
    (hk2 : 0 < k2) (hk3 : 0 < k3) (hk4 : 0 < k4)
    (hE : 0 < e * c - f * b) (hP : 0 < f * (1 - a - b) + c * (d + e - 1))
    (hQ : 0 < b * (1 - d - f) + e * (a + c - 1))
    (hD : 0 < (d + e - 1) * (a + c - 1) - f * b)
    (e2 : f * n2 = k2 * (f * A + (1 - d - e) * B))
    (e4 : b * n4 = k4 * ((1 - a - c) * A + b * B))
    (e3 : (e * c - f * b) * n3 =
      k3 * (A * (c * (1 - d) - f * (1 - a)) + B * (e * (1 - a) - b * (1 - d))))
    (ha : a ≤ 1) (hd : 1 ≤ d) :
    (n2 < 0 → 0 < n4 → 0 ≤ n3) ∧ (0 < n2 → n4 < 0 → n3 ≤ 0) := by
  have hs := dval a b c d e f A B
  obtain ⟨x1, x2, y1, y2⟩ := xy_signs hb hf hk2 hk4 e2 e4
  obtain ⟨v1, v2⟩ := n3_of_val hE hk3 e3
  constructor
  · intro h2 h4
    have r1 := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (y2 h4).le
      (by linarith : 1 - d ≤ 0)) hP.le
    have r2 := mul_nonneg (mul_nonneg (x1 h2).le (by linarith : (0:ℝ) ≤ 1 - a)) hQ.le
    refine v1 ?_
    by_contra hn; push Not at hn
    nlinarith [mul_neg_of_pos_of_neg hD hn]
  · intro h2 h4
    have r1 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (y1 h4).le
      (by linarith : 1 - d ≤ 0)) hP.le
    have r2 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (x2 h2).le
      (by linarith : (0:ℝ) ≤ 1 - a)) hQ.le
    refine v2 ?_
    by_contra hn; push Not at hn
    nlinarith [mul_pos hD hn]

/-! ### 2. Frame wiring (the facet evaluations of `LC126Red.no7`) -/

theorem n3_wire {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (H : Facts (Yf x) s t) :
    ∃ k2 k3 k4 : ℝ, 0 < k2 ∧ 0 < k3 ∧ 0 < k4 ∧
      Yf x 5 2 * ⟪F.N 2, V126 x⟫ =
        k2 * (Yf x 5 2 * A126 x + (1 - Yf x 5 0 - Yf x 5 1) * B126 x) ∧
      Yf x 4 1 * ⟪F.N 4, V126 x⟫ =
        k4 * ((1 - Yf x 4 0 - Yf x 4 2) * A126 x + Yf x 4 1 * B126 x) ∧
      (Yf x 5 1 * Yf x 4 2 - Yf x 5 2 * Yf x 4 1) * ⟪F.N 3, V126 x⟫ =
        k3 * (A126 x * (Yf x 4 2 * (1 - Yf x 5 0) - Yf x 5 2 * (1 - Yf x 4 0)) +
          B126 x * (Yf x 5 1 * (1 - Yf x 4 0) - Yf x 4 1 * (1 - Yf x 5 0))) ∧
      0 < Yf x 5 1 * Yf x 4 2 - Yf x 5 2 * Yf x 4 1 ∧ 0 < Yf x 4 1 ∧ 0 < Yf x 5 2 ∧
      0 < Yf x 5 2 * (1 - Yf x 4 0 - Yf x 4 1) + Yf x 4 2 * (Yf x 5 0 + Yf x 5 1 - 1) ∧
      0 < Yf x 4 1 * (1 - Yf x 5 0 - Yf x 5 2) + Yf x 5 1 * (Yf x 4 0 + Yf x 4 2 - 1) := by
  let a := Yf x 4 0; let b := Yf x 4 1; let c := Yf x 4 2
  let d := Yf x 5 0; let e := Yf x 5 1; let f := Yf x 5 2
  have hec_fb : 0 < e * c - f * b := by
    have ha1 := H.a1
    simp only [H.hY0, H.hY1] at ha1
    rw [show (![0, 0, 0] : Fin 3 → ℝ) - ![1, 0, 0] = ![-1, 0, 0] from by
      ext i; fin_cases i <;> norm_num] at ha1
    dsimp only [a, b, c, d, e, f] at *
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at ha1
    linarith
  have pb : 0 < b := H.p41
  have pf : 0 < f := H.p52
  have hk2 : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have hk3 : 0 < -F.f 3 (x 1) := neg_pos.mpr (F.neg 3 1 (by decide))
  have ev25 := fac_eval_Yf F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev25
  have hf26 : f * ⟪F.N 2, x 6 - x 1⟫ = (1 - d - e) * (-F.f 2 (x 1)) := by
    rw [F.inner_sub]; dsimp only [d, e, f]; linear_combination -ev25
  have hev2 : f * ⟪F.N 2, V126 x⟫ = (-F.f 2 (x 1)) * (f * A126 x + (1 - d - e) * B126 x) := by
    unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.zero 2 2 (by decide), zero_sub]
    linear_combination B126 x * hf26
  have ev44 := fac_eval_Yf F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev44
  have hf42 : b * ⟪F.N 4, x 2 - x 1⟫ = (1 - a - c) * (-F.f 4 (x 1)) := by
    rw [F.inner_sub]; dsimp only [a, b, c]; linear_combination -ev44
  have hev4 : b * ⟪F.N 4, V126 x⟫ = (-F.f 4 (x 1)) * ((1 - a - c) * A126 x + b * B126 x) := by
    unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 4 6 1, F.zero 4 6 (by decide), zero_sub]
    linear_combination A126 x * hf42
  have hP : 0 < f * (1 - a - b) + c * (d + e - 1) := by
    have ev24 := fac_eval_Yf F 2 4
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev24
    have n24 := F.neg 2 4 (by decide)
    have hm : f * (F.f 2 (x 6) - F.f 2 (x 1)) = (1 - d - e) * (-F.f 2 (x 1)) := by
      rw [← F.inner_sub]; exact hf26
    have key : f * F.f 2 (x 4) = (-F.f 2 (x 1)) * (-(f * (1 - a - b) + c * (d + e - 1))) := by
      dsimp only [a, b, c, d, e, f] at *
      linear_combination f * ev24 + Yf x 4 2 * hm
    by_contra hn; push Not at hn
    have : 0 ≤ f * F.f 2 (x 4) := by rw [key]; exact mul_nonneg hk2.le (by linarith)
    nlinarith
  have hQ : 0 < b * (1 - d - f) + e * (a + c - 1) := by
    have ev45 := fac_eval_Yf F 4 5
    rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev45
    have n45 := F.neg 4 5 (by decide)
    have hm : b * (F.f 4 (x 2) - F.f 4 (x 1)) = (1 - a - c) * (-F.f 4 (x 1)) := by
      rw [← F.inner_sub]; exact hf42
    have key : b * F.f 4 (x 5) = (-F.f 4 (x 1)) * (-(b * (1 - d - f) + e * (a + c - 1))) := by
      dsimp only [a, b, c, d, e, f] at *
      linear_combination b * ev45 + Yf x 5 1 * hm
    by_contra hn; push Not at hn
    have : 0 ≤ b * F.f 4 (x 5) := by rw [key]; exact mul_nonneg hk4.le (by linarith)
    nlinarith
  have hev34 : b * (-F.f 3 (x 2)) + c * (-F.f 3 (x 6)) = (a + b + c - 1) * (-F.f 3 (x 1)) := by
    have ev34 := fac_eval_Yf F 3 4
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at ev34
    dsimp only [a, b, c]; linear_combination ev34
  have hev35 : e * (-F.f 3 (x 2)) + f * (-F.f 3 (x 6)) = (d + e + f - 1) * (-F.f 3 (x 1)) := by
    have ev35 := fac_eval_Yf F 3 5
    rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at ev35
    dsimp only [d, e, f]; linear_combination ev35
  have hN3V : ⟪F.N 3, V126 x⟫ =
      A126 x * ((-F.f 3 (x 1)) - (-F.f 3 (x 2))) + B126 x * ((-F.f 3 (x 1)) - (-F.f 3 (x 6))) := by
    unfold V126; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.inner_sub]; ring
  have h3e : (e * c - f * b) * ⟪F.N 3, V126 x⟫ = (-F.f 3 (x 1)) *
      (A126 x * (c * (1 - d) - f * (1 - a)) + B126 x * (e * (1 - a) - b * (1 - d))) := by
    linear_combination (e * c - f * b) * hN3V + (A126 x * f - B126 x * e) * hev34 +
      (B126 x * b - A126 x * c) * hev35
  exact ⟨_, _, _, hk2, hk3, hk4, hev2, hev4, h3e, hec_fb, pb, pf, hP, hQ⟩

/-! ### 3. The kills -/

/-- **Case I** (`a, d ≥ 1`): facets `025, 0345, 046` at `V126` are never `(D, U, D)`;
kills `LC126Fail` branches `#8`, `#15`, `#16`.  Exact sign reversal of `LC126Red.no7`. -/
theorem caseI_kill {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (H : Facts (Yf x) s t)
    (hA : 0 < A126 x) (hB : 0 < B126 x) (ha : 1 ≤ Yf x 4 0) (hd : 1 ≤ Yf x 5 0) :
    ¬ (⟪F.N 2, V126 x⟫ < 0 ∧ 0 < ⟪F.N 3, V126 x⟫ ∧ ⟪F.N 4, V126 x⟫ < 0) := by
  rintro ⟨h2, h3, h4⟩
  obtain ⟨k2, k3, k4, hk2, hk3, hk4, e2, e4, e3, hE, hb, hf, hP, hQ⟩ := n3_wire F H
  have := coreI hb hf hA hB hk2 hk3 hk4 hE hP hQ e2 e4 e3 ha hd h2 h4
  linarith

/-- **Case II** (`a ≥ 1 ≥ d`, `CbarIn`): facets `025, 0345, 046` at `V126` are never `(U, D, D)`
(kills `#10`, `#14`) nor `(D, U, U)` (kills `#12`). -/
theorem caseII_kill {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (H : Facts (Yf x) s t)
    (hC : T24.CbarIn x) (ha : 1 ≤ Yf x 4 0) (hd : Yf x 5 0 ≤ 1) :
    ¬ (0 < ⟪F.N 2, V126 x⟫ ∧ ⟪F.N 3, V126 x⟫ < 0 ∧ ⟪F.N 4, V126 x⟫ < 0) ∧
    ¬ (⟪F.N 2, V126 x⟫ < 0 ∧ 0 < ⟪F.N 3, V126 x⟫ ∧ 0 < ⟪F.N 4, V126 x⟫) := by
  obtain ⟨k2, k3, k4, hk2, hk3, hk4, e2, e4, e3, hE, hb, hf, hP, hQ⟩ := n3_wire F H
  have hD0 := Minimality.ChainTails3.O4O5_gt_bf F hC
  have hD : 0 < (Yf x 5 0 + Yf x 5 1 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 5 2 * Yf x 4 1 := by
    nlinarith
  obtain ⟨c1, c2⟩ := coreII hb hf hk2 hk3 hk4 hE hP hQ hD e2 e4 e3 ha hd
  exact ⟨fun ⟨h2, h3, h4⟩ => by linarith [c1 h2 h4], fun ⟨h2, h3, h4⟩ => by linarith [c2 h2 h4]⟩

/-- **Mirror Case II** (`d ≥ 1 ≥ a`, `CbarIn`): facets `025, 0345, 046` at `V126` are never
`(D, D, U)` (kills `#9`, `#13`) nor `(U, U, D)` (kills `#11`). -/
theorem caseIIm_kill {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (H : Facts (Yf x) s t)
    (hC : T24.CbarIn x) (ha : Yf x 4 0 ≤ 1) (hd : 1 ≤ Yf x 5 0) :
    ¬ (⟪F.N 2, V126 x⟫ < 0 ∧ ⟪F.N 3, V126 x⟫ < 0 ∧ 0 < ⟪F.N 4, V126 x⟫) ∧
    ¬ (0 < ⟪F.N 2, V126 x⟫ ∧ 0 < ⟪F.N 3, V126 x⟫ ∧ ⟪F.N 4, V126 x⟫ < 0) := by
  obtain ⟨k2, k3, k4, hk2, hk3, hk4, e2, e4, e3, hE, hb, hf, hP, hQ⟩ := n3_wire F H
  have hD0 := Minimality.ChainTails3.O4O5_gt_bf F hC
  have hD : 0 < (Yf x 5 0 + Yf x 5 1 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 5 2 * Yf x 4 1 := by
    nlinarith
  obtain ⟨c1, c2⟩ := coreIIm hb hf hk2 hk3 hk4 hE hP hQ hD e2 e4 e3 ha hd
  exact ⟨fun ⟨h2, h3, h4⟩ => by linarith [c1 h2 h4], fun ⟨h2, h3, h4⟩ => by linarith [c2 h2 h4]⟩

end Minimality.A580Kill
