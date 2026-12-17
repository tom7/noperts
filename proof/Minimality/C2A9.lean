module

public import Minimality.Cell2Asm

@[expose] public section

/-!
# Astra A9 sec. 1: both crown-B residues of Cell 2 are empty (shape identities)

Oblique coordinates at origin `x1`: `x3 = (p,q,r)`, `x4 = (a,b,c)`; `f_i` = facet-`0345` values,
`A = -f1`, `B = f2 - f1`, `C = f6 - f1`; `k = A + o B`, `o p = q + r - 1`; `P5 = p S` the `236` slack at `x4`.
* `A P5 = p k (q - b) - [q(A-B) + (1-q)(A-C)] (c - r)`, so `c > r, k >= 0, q <= 1` force `b < q`.
* `A D = (q-b)(A(p+q-1) + (1-q)(A-B)) + (1-q)(c-r) C` and `p(A+oC) D = p(q-b)(A-B) - (1-q) C P5`,
  `D = p(1-b) - a(1-q)`, so `D > 0` (case on the sign of `C`).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.ChainAssembly Minimality.G10Core5 Minimality.MidAssembly
  Minimality.TailK2Close Minimality.T24.Corner Minimality.FootView126

namespace Minimality.C2A9

variable {x : Fin 7 → ℝ³}

/-- `236` slack identity: `A P5 = p k (q-b) - Lq (c-r)`. -/
theorem idS {p q r a b c f1 f2 f6 o : ℝ}
    (e3 : 0 = f1 + p * (0 - f1) + q * (f2 - f1) + r * (f6 - f1))
    (e4 : 0 = f1 + a * (0 - f1) + b * (f2 - f1) + c * (f6 - f1)) (hop : o * p = q + r - 1) :
    (-f1) * (a * (q + r - 1) + p * (1 - b - c)) =
      p * (-f1 + o * (f2 - f1)) * (q - b) - (q * (-f2) + (1 - q) * (-f6)) * (c - r) := by
  linear_combination (-(q + r - 1)) * e4 + (q + c - 1) * e3 - (q - b) * (f2 - f1) * hop

/-- `p (A + o C) = q(A-B) + (1-q)(A-C)`. -/
theorem idL {p q r f1 f2 f6 o : ℝ}
    (e3 : 0 = f1 + p * (0 - f1) + q * (f2 - f1) + r * (f6 - f1)) (hop : o * p = q + r - 1) :
    p * (-f1 + o * (f6 - f1)) = q * (-f2) + (1 - q) * (-f6) := by
  linear_combination (-1 : ℝ) * e3 + (f6 - f1) * hop

/-- `A D = (q-b)(A(p+q-1) + (1-q)(A-B)) + (1-q)(c-r) C`. -/
theorem idD3 {p q r a b c f1 f2 f6 : ℝ}
    (e3 : 0 = f1 + p * (0 - f1) + q * (f2 - f1) + r * (f6 - f1))
    (e4 : 0 = f1 + a * (0 - f1) + b * (f2 - f1) + c * (f6 - f1)) :
    (-f1) * (p * (1 - b) - a * (1 - q)) =
      (q - b) * ((-f1) * (p + q - 1) + (1 - q) * (-f2)) + (1 - q) * (c - r) * (f6 - f1) := by
  linear_combination (-(1 - q)) * e3 + (1 - q) * e4

/-- `p (A + o C) D = p (q-b)(A-B) - (1-q) C P5`. -/
theorem idD2 {p q r a b c f1 f2 f6 o : ℝ}
    (e3 : 0 = f1 + p * (0 - f1) + q * (f2 - f1) + r * (f6 - f1))
    (e4 : 0 = f1 + a * (0 - f1) + b * (f2 - f1) + c * (f6 - f1)) (hop : o * p = q + r - 1) :
    p * (-f1 + o * (f6 - f1)) * (p * (1 - b) - a * (1 - q)) =
      p * (q - b) * (-f2) - (1 - q) * (f6 - f1) * (a * (q + r - 1) + p * (1 - b - c)) := by
  linear_combination (-(p * (1 - b))) * e3 + (p * (1 - q)) * e4 +
    (f6 - f1) * (p * (1 - b) - a * (1 - q)) * hop

/-- **Shape core**: `c > r`, `k >= 0`, `0 < q <= 1` force `b < q`. -/
theorem b_lt_q_core {p q r a b c f1 f2 f6 o : ℝ}
    (e3 : 0 = f1 + p * (0 - f1) + q * (f2 - f1) + r * (f6 - f1))
    (e4 : 0 = f1 + a * (0 - f1) + b * (f2 - f1) + c * (f6 - f1)) (hop : o * p = q + r - 1)
    (hf1 : f1 < 0) (hf2 : f2 < 0) (hf6 : f6 < 0) (hp : 0 < p) (hq : 0 < q) (hq1 : q ≤ 1)
    (hS : 0 < a * (q + r - 1) + p * (1 - b - c)) (hcr : r < c) (hk : 0 ≤ -f1 + o * (f2 - f1)) :
    b < q := by
  have e := idS e3 e4 hop
  have hL : 0 < q * (-f2) + (1 - q) * (-f6) := by
    nlinarith [mul_pos hq (neg_pos.2 hf2), mul_nonneg (sub_nonneg.2 hq1) (neg_pos.2 hf6).le]
  by_contra hb; push Not at hb
  have h1 : p * (-f1 + o * (f2 - f1)) * (q - b) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.le hk) (by linarith)
  have h2 := mul_pos hL (sub_pos.2 hcr)
  have h3 := mul_pos (neg_pos.2 hf1) hS
  linarith

/-- **Shape core, `1b` row**: additionally `p + q > 1` gives `a (1-q) < p (1-b)`. -/
theorem D_pos_core {p q r a b c f1 f2 f6 o : ℝ}
    (e3 : 0 = f1 + p * (0 - f1) + q * (f2 - f1) + r * (f6 - f1))
    (e4 : 0 = f1 + a * (0 - f1) + b * (f2 - f1) + c * (f6 - f1)) (hop : o * p = q + r - 1)
    (hf1 : f1 < 0) (hf2 : f2 < 0) (hf6 : f6 < 0) (hp : 0 < p) (hq : 0 < q) (hq1 : q ≤ 1)
    (hpq : 1 < p + q) (hS : 0 < a * (q + r - 1) + p * (1 - b - c)) (hcr : r < c)
    (hk : 0 ≤ -f1 + o * (f2 - f1)) :
    a * (1 - q) < p * (1 - b) := by
  have hbq := b_lt_q_core e3 e4 hop hf1 hf2 hf6 hp hq hq1 hS hcr hk
  rcases le_total 0 (f6 - f1) with hC | hC
  · have e := idD3 e3 e4 (r := r) (c := c)
    have h1 : 0 < (-f1) * (p + q - 1) + (1 - q) * (-f2) := by
      nlinarith [mul_pos (neg_pos.2 hf1) (by linarith : (0 : ℝ) < p + q - 1),
        mul_nonneg (sub_nonneg.2 hq1) (neg_pos.2 hf2).le]
    have h2 := mul_pos (sub_pos.2 hbq) h1
    have h3 := mul_nonneg (mul_nonneg (sub_nonneg.2 hq1) (sub_pos.2 hcr).le) hC
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg (neg_pos.2 hf1).le (sub_nonneg.2 hn)]
  · have e := idD2 e3 e4 hop
    have hL : 0 < p * (-f1 + o * (f6 - f1)) := by
      rw [idL e3 hop]
      nlinarith [mul_pos hq (neg_pos.2 hf2), mul_nonneg (sub_nonneg.2 hq1) (neg_pos.2 hf6).le]
    have h2 := mul_pos (mul_pos hp (sub_pos.2 hbq)) (neg_pos.2 hf2)
    have h3 := mul_nonneg (mul_nonneg (sub_nonneg.2 hq1) (neg_nonneg.2 hC)) hS.le
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg hL.le (sub_nonneg.2 hn)]

/-- The Lean-side shape facts at Cell 2: `b < q` and the `1b` row, from `c > r`, `k >= 0`, `q <= 1`, `p + q > 1`. -/
theorem shape_1b (F : S0xFac 9 s0x_S24 x) (hk : 0 ≤ ⟪F.N 3, C2E9.bE9 x⟫) (hcr : oblX6 x 3 < oblX6 x 4)
    (hq1 : oblX2 x 3 ≤ 1) (hpq : 1 < oblX0 x 3 + oblX2 x 3) :
    oblX2 x 4 < oblX2 x 3 ∧ oblX0 x 4 * (1 - oblX2 x 3) < oblX0 x 3 * (1 - oblX2 x 4) := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have e3 := T24.M4.fac_eval F 3 3
  have e4 := T24.M4.fac_eval F 3 4
  rw [F.zero 3 3 (by decide), F.zero 3 0 (by decide)] at e3
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
  have hk' : 0 ≤ -F.f 3 (x 1) + omega3 x * (F.f 3 (x 2) - F.f 3 (x 1)) := by
    rw [← K1Switch.k3_eq F]; exact hk
  have hS := C2E36.shapeS5 F
  have hop := C2E36.omega3_mul_X0 F
  exact ⟨b_lt_q_core e3 e4 hop (F.neg 3 1 (by decide)) (F.neg 3 2 (by decide)) (F.neg 3 6 (by decide))
      hp hq hq1 hS hcr hk',
    D_pos_core e3 e4 hop (F.neg 3 1 (by decide)) (F.neg 3 2 (by decide)) (F.neg 3 6 (by decide))
      hp hq hq1 hpq hS hcr hk'⟩

/-- `q <= 1` and `p + q > 1` from the context. -/
theorem ctx_q_pq {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (C : C2Asm.C2Ctx x F s t) :
    oblX2 x 3 ≤ 1 ∧ 1 < oblX0 x 3 + oblX2 x 3 := by
  obtain ⟨-, -, hB, -, -, -, hq, -, -, -, -⟩ := C
  obtain ⟨y30, y31, -⟩ := TailK1aClose.yf_obl F 3
  exact ⟨by rw [← y31]; exact hq, by rw [← y30, ← y31]; exact hB.2.2⟩

/-- **`C2ResBEx` holds** (vacuously: `b = q` contradicts `b < q`). -/
theorem c2ResBEx_holds : C2Asm.C2ResBEx := by
  intro x F s t C hk _ hcr _ hbq _
  obtain ⟨hq1, hpq⟩ := ctx_q_pq C
  exact absurd hbq (shape_1b F hk.le hcr hq1 hpq).1.ne

/-- **`C2ResBY9` holds** (vacuously: the `1b` rows are shape facts). -/
theorem c2ResBY9_holds : C2Asm.C2ResBY9 := by
  intro x F s t C hk _ hcr _ _ h1b
  obtain ⟨hq1, hpq⟩ := ctx_q_pq C
  exact absurd (shape_1b F hk.le hcr hq1 hpq) h1b

/-- **Cell 2 modulo the three remaining open corners** `C2ResK0`, `C2ResTieQ1`, `C2ResTieE5`. -/
theorem cell2_rupert_mod3 (hRes : C2Asm.C2ResK0 ∧ C2Asm.C2ResTieQ1 ∧ C2Asm.C2ResTieE5) :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → ¬ Minimality.T24.Z0.FacetCellF (sym24 F) → BoxL1a x F → BoxR1a x F →
      (LC126Fail x F ∨ LC126Tie x F) → G10DULeafAnte x F →
      (Yf x 3 1 ≤ 1 ∨ 1 < Yf x 5 0) → (Yf x 3 2 ≤ 1 ∨ 1 < Yf x 4 0) →
      Yf x 3 1 ≤ 1 → 1 < Yf x 3 2 → IsRupert (univ.image x) :=
  C2Asm.cell2_rupert_mod ⟨hRes.1, hRes.2.1, hRes.2.2, c2ResBEx_holds, c2ResBY9_holds⟩

end Minimality.C2A9

/-! # Astra A9 sec. 2b: the two depth rows of the edge-36 closer (12) at `v = x3 - x6`, pure algebra

Gram entries of `e0 = x0 - x1`, `e2 = x2 - x1`, `e6 = x6 - x1`; tie `G00 = G01 + o (G11 - G01)`; `T = z0(H)`,
`A = G11 - G01`, `P1 = -z6(H) = rho T`, `P2 = delta A`, `Q = (1+o) T A R` (Schur complement, `R = <F,F>`).
Not yet wired to `F : S0xFac` (the rim `0-4-6-2-5` cell and `Q > 0` from PD are not done).
-/

namespace Minimality.C2A9S2

/-- Identity (11) of A9, multiplied by `(1+o) T A` (tie `G00 = G01 + o (G11 - G01)`, `q = o p - r + 1`). -/
theorem idA (p r o d e f G01 G11 G02 G12 G22 : ℝ) :
    let q := o * p - r + 1
    let G00 := G01 + o * (G11 - G01)
    let T := G00 + o * G01
    let A := G11 - G01
    let P1 := -(G02 + o * G12)
    let P2 := G12 - G02
    (1 + o) * T * A * (d * p * G00 + (d * q + (e - 1) * p) * G01 + (e - 1) * q * G11 +
        (d * (r - 1) + f * p) * G02 + ((e - 1) * (r - 1) + f * q) * G12 + f * (r - 1) * G22) =
      A * (T * (d + e - 1) - f * P1) * (T * (p + q) - (r - 1) * P1) +
        T * (r - 1) * (A - P2) * (A * (1 + o * d - e) - f * P2) +
        f * (r - 1) * ((1 + o) * T * A * G22 - A * P1 ^ 2 - T * P2 ^ 2) := by
  intro q G00 T A P1 P2
  simp only [q, G00, T, A, P1, P2]
  ring

/-- `u4 - u6` at `v = x3 - x6`, multiplied by `(1+o) T A`. -/
theorem idB1 (p r o a b c G01 G11 G02 G12 G22 : ℝ) :
    let q := o * p - r + 1
    let G00 := G01 + o * (G11 - G01)
    let T := G00 + o * G01
    let A := G11 - G01
    let P1 := -(G02 + o * G12)
    let P2 := G12 - G02
    (1 + o) * T * A * (((a - 1) * p * G00 + ((a - 1) * q + b * p) * G01 + b * q * G11 +
        ((a - 1) * (r - 1) + c * p) * G02 + (b * (r - 1) + c * q) * G12 + c * (r - 1) * G22) -
        (-p * G00 - q * G01 + (p - (r - 1)) * G02 + q * G12 + (r - 1) * G22)) =
      A * (T * (a + b) - (c - 1) * P1) * (T * (p + q) - (r - 1) * P1) +
        T * (r - 1) * (A - P2) * (A * (o * a - b) - (c - 1) * P2) +
        (c - 1) * (r - 1) * ((1 + o) * T * A * G22 - A * P1 ^ 2 - T * P2 ^ 2) := by
  intro q G00 T A P1 P2
  simp only [q, G00, T, A, P1, P2]
  ring

/-- `u4 - c u6` at `v = x3 - x6`, multiplied by `(1+o) T A`. -/
theorem idB2 (p r o a b c G01 G11 G02 G12 G22 : ℝ) :
    let q := o * p - r + 1
    let G00 := G01 + o * (G11 - G01)
    let T := G00 + o * G01
    let A := G11 - G01
    let P1 := -(G02 + o * G12)
    let P2 := G12 - G02
    (1 + o) * T * A * (((a - 1) * p * G00 + ((a - 1) * q + b * p) * G01 + b * q * G11 +
        ((a - 1) * (r - 1) + c * p) * G02 + (b * (r - 1) + c * q) * G12 + c * (r - 1) * G22) -
        c * (-p * G00 - q * G01 + (p - (r - 1)) * G02 + q * G12 + (r - 1) * G22)) =
      A * T * (c + a + b - 1) * (T * (p + q) - (r - 1) * P1) +
        T * (r - 1) * (A - P2) * (A * (o * (a + c - 1) - b)) := by
  intro q G00 T A P1 P2
  simp only [q, G00, T, A, P1, P2]
  ring



/-- `idA` with `q`, `G00` free. -/
theorem idA' {p q r o d e f G00 G01 G11 G02 G12 G22 : ℝ} (hq : q = o * p - r + 1)
    (htie : G00 = G01 + o * (G11 - G01)) :
    ((1 + o) * (G00 + o * G01) * (G11 - G01)) * (d * p * G00 + (d * q + (e - 1) * p) * G01 + (e - 1) * q * G11 + (d * (r - 1) + f * p) * G02 + ((e - 1) * (r - 1) + f * q) * G12 + f * (r - 1) * G22) =
      (G11 - G01) * ((G00 + o * G01) * (d + e - 1) - f * (-(G02 + o * G12))) * ((G00 + o * G01) * (p + q) - (r - 1) * (-(G02 + o * G12))) +
        (G00 + o * G01) * (r - 1) * ((G11 - G01) - (G12 - G02)) * ((G11 - G01) * (1 + o * d - e) - f * (G12 - G02)) + f * (r - 1) * ((1 + o) * (G00 + o * G01) * (G11 - G01) * G22 - (G11 - G01) * (-(G02 + o * G12)) ^ 2 - (G00 + o * G01) * (G12 - G02) ^ 2) := by
  subst hq htie; ring

theorem idB1' {p q r o a b c G00 G01 G11 G02 G12 G22 : ℝ} (hq : q = o * p - r + 1)
    (htie : G00 = G01 + o * (G11 - G01)) :
    ((1 + o) * (G00 + o * G01) * (G11 - G01)) * (((a - 1) * p * G00 + ((a - 1) * q + b * p) * G01 + b * q * G11 + ((a - 1) * (r - 1) + c * p) * G02 + (b * (r - 1) + c * q) * G12 + c * (r - 1) * G22) - (-p * G00 - q * G01 + (p - (r - 1)) * G02 + q * G12 + (r - 1) * G22)) =
      (G11 - G01) * ((G00 + o * G01) * (a + b) - (c - 1) * (-(G02 + o * G12))) * ((G00 + o * G01) * (p + q) - (r - 1) * (-(G02 + o * G12))) +
        (G00 + o * G01) * (r - 1) * ((G11 - G01) - (G12 - G02)) * ((G11 - G01) * (o * a - b) - (c - 1) * (G12 - G02)) + (c - 1) * (r - 1) * ((1 + o) * (G00 + o * G01) * (G11 - G01) * G22 - (G11 - G01) * (-(G02 + o * G12)) ^ 2 - (G00 + o * G01) * (G12 - G02) ^ 2) := by
  subst hq htie; ring

theorem idB2' {p q r o a b c G00 G01 G11 G02 G12 G22 : ℝ} (hq : q = o * p - r + 1)
    (htie : G00 = G01 + o * (G11 - G01)) :
    ((1 + o) * (G00 + o * G01) * (G11 - G01)) * (((a - 1) * p * G00 + ((a - 1) * q + b * p) * G01 + b * q * G11 + ((a - 1) * (r - 1) + c * p) * G02 + (b * (r - 1) + c * q) * G12 + c * (r - 1) * G22) - c * (-p * G00 - q * G01 + (p - (r - 1)) * G02 + q * G12 + (r - 1) * G22)) =
      (G11 - G01) * (G00 + o * G01) * (c + a + b - 1) * ((G00 + o * G01) * (p + q) - (r - 1) * (-(G02 + o * G12))) + (G00 + o * G01) * (r - 1) * ((G11 - G01) - (G12 - G02)) * ((G11 - G01) * (o * (a + c - 1) - b)) := by
  subst hq htie; ring

/-- Positivity from a positive multiple. -/
theorem pos_of_id {K u X Y Z : ℝ} (hK : 0 < K) (hI : K * u = X + Y + Z) (hX : 0 < X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    0 < u := by
  have : 0 < K * u := by rw [hI]; linarith
  exact pos_of_mul_pos_right this hK.le

theorem pos_of_id2 {K u X Y : ℝ} (hK : 0 < K) (hI : K * u = X + Y) (hX : 0 < X) (hY : 0 ≤ Y) : 0 < u := by
  have : 0 < K * u := by rw [hI]; linarith
  exact pos_of_mul_pos_right this hK.le

theorem lt_of_key {u4 u6 c : ℝ} (hc : 0 < c) (hc1 : c < 1) (key : 0 < u4 - c * u6) (h40 : u4 < 0) : u6 < u4 := by
  by_contra hn; push Not at hn
  nlinarith [mul_le_mul_of_nonneg_left hn hc.le, mul_neg_of_pos_of_neg (by linarith : (0 : ℝ) < 1 - c) h40]

/-- Chain (6), atom form: `T = z0(H)`, `z2(H) = T`, `P1 = -z6(H)`. -/
theorem chain1 {p q r T P1 : ℝ} (h03 : T ≤ p * T + q * T + r * (-P1)) : r * P1 ≤ (p + q - 1) * T := by
  linarith

theorem chain2 {p q r o T P1 : ℝ} (hq : q = o * p - r + 1) (ho : 0 < o) (hr : 0 < r) (hq1 : q ≤ 1) (hT : 0 < T)
    (c1 : r * P1 ≤ (p + q - 1) * T) : o * P1 ≤ T := by
  have e : o * (p + q - 1) = r - (1 - q) * (1 + o) := by subst hq; ring
  have h1 : r * (o * P1) ≤ o * (p + q - 1) * T := by nlinarith [mul_le_mul_of_nonneg_left c1 ho.le]
  rw [e] at h1
  have h2 : 0 ≤ (1 - q) * (1 + o) * T := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hT.le
  have h3 : r * (o * P1) ≤ r * T := by nlinarith
  exact le_of_mul_le_mul_left h3 hr

theorem chain3 {o G00 G01 G11 G02 G12 : ℝ} (htie : G00 = G01 + o * (G11 - G01)) (ho : 0 < o)
    (h01 : G01 ≤ 0) (h12 : G12 ≤ 0) (c2 : o * (-(G02 + o * G12)) ≤ (G00 + o * G01)) : (G12 - G02) ≤ (G11 - G01) := by
  have h4 : o * (G12 - G02) ≤ o * (G11 - G01) := by
    subst htie; nlinarith [mul_nonpos_of_nonneg_of_nonpos ho.le h12, mul_nonpos_of_nonneg_of_nonpos ho.le h01]
  exact le_of_mul_le_mul_left h4 ho

theorem fac_t1a {T P1 r f p q d e : ℝ} (hT : 0 < T) (hr : 0 < r) (hf : 0 < f) (c1 : r * P1 ≤ (p + q - 1) * T)
    (h025 : f * (p + q - 1) < r * (d + e - 1)) : 0 < T * (d + e - 1) - f * P1 := by
  have h1 := mul_le_mul_of_nonneg_left c1 hf.le
  have h2 := mul_pos hT (sub_pos.2 h025)
  have : 0 < r * (T * (d + e - 1) - f * P1) := by nlinarith
  exact pos_of_mul_pos_right this hr.le

theorem fac_t1b {T P1 r p q : ℝ} (hT : 0 < T) (hr : 1 < r) (c1 : r * P1 ≤ (p + q - 1) * T)
    (hpq : 0 < p + q + r - 1) : 0 < T * (p + q) - (r - 1) * P1 := by
  have h1 := mul_le_mul_of_nonneg_left c1 (by linarith : (0 : ℝ) ≤ r - 1)
  have h2 := mul_pos hT hpq
  have : 0 < r * (T * (p + q) - (r - 1) * P1) := by nlinarith
  exact pos_of_mul_pos_right this (by linarith)

theorem fac_le9 {A P2 f X : ℝ} (hA : 0 ≤ A) (hf : 0 ≤ f) (c3 : P2 ≤ A) (hX : 0 ≤ X - f) : 0 ≤ A * X - f * P2 := by
  nlinarith [mul_le_mul_of_nonneg_left c3 hf, mul_nonneg hA hX]

/-- **Row `z2 < z5` at `v = x3 - x6`** (A9 (11)), pure algebra. -/
theorem rowA36 {p q r o d e f G00 G01 G11 G02 G12 G22 : ℝ}
    (hq : q = o * p - r + 1) (htie : G00 = G01 + o * (G11 - G01)) (ho : 0 < o) (hr : 1 < r) (hq1 : q ≤ 1)
    (hp : 0 < p) (hf : 0 < f) (h01 : G01 ≤ 0) (h12 : G12 ≤ 0) (hA : 0 < (G11 - G01)) (hT : 0 < (G00 + o * G01))
    (h03 : (G00 + o * G01) ≤ p * (G00 + o * G01) + q * (G00 + o * G01) + r * (-(-(G02 + o * G12))))
    (h025 : f * (p + q - 1) < r * (d + e - 1)) (h236 : 0 < 1 + o * d - e - f) (hQ : 0 < ((1 + o) * (G00 + o * G01) * (G11 - G01) * G22 - (G11 - G01) * (-(G02 + o * G12)) ^ 2 - (G00 + o * G01) * (G12 - G02) ^ 2)) :
    0 < (d * p * G00 + (d * q + (e - 1) * p) * G01 + (e - 1) * q * G11 + (d * (r - 1) + f * p) * G02 + ((e - 1) * (r - 1) + f * q) * G12 + f * (r - 1) * G22) := by
  have c1 := chain1 h03
  have c2 := chain2 hq ho (by linarith) hq1 hT c1
  have c3 := chain3 htie ho h01 h12 c2
  have hpq : 0 < p + q + r - 1 := by rw [hq]; nlinarith [mul_pos ho hp]
  have hK : 0 < ((1 + o) * (G00 + o * G01) * (G11 - G01)) := mul_pos (mul_pos (by linarith) hT) hA
  refine pos_of_id hK (idA' hq htie) ?_ ?_ ?_
  · exact mul_pos (mul_pos hA (fac_t1a hT (by linarith) hf c1 h025)) (fac_t1b hT hr c1 hpq)
  · exact mul_nonneg (mul_nonneg (mul_nonneg hT.le (by linarith)) (by linarith))
      (fac_le9 hA.le hf.le c3 (by linarith))
  · exact (mul_pos (mul_pos hf (by linarith)) hQ).le

/-- **Row `z6 < z4` at `v = x3 - x6` when `z4 < z0` there** (A9 2b), pure algebra (`S`: `236` slack at `x4`;
`hW`: `o (a + c - 1) >= b`, a shape fact from `k >= 0`). -/
theorem rowB36 {p q r o a b c G00 G01 G11 G02 G12 G22 : ℝ}
    (hq : q = o * p - r + 1) (htie : G00 = G01 + o * (G11 - G01)) (ho : 0 < o) (hr : 1 < r) (hq1 : q ≤ 1)
    (hp : 0 < p) (hb : 0 < b) (hc : 0 < c) (habc : 1 < a + b + c)
    (h01 : G01 ≤ 0) (h12 : G12 ≤ 0) (hA : 0 < (G11 - G01)) (hT : 0 < (G00 + o * G01))
    (h03 : (G00 + o * G01) ≤ p * (G00 + o * G01) + q * (G00 + o * G01) + r * (-(-(G02 + o * G12))))
    (hS : 0 < o * a - b - c + 1) (hW : 0 ≤ o * (a + c - 1) - b) (hQ : 0 < ((1 + o) * (G00 + o * G01) * (G11 - G01) * G22 - (G11 - G01) * (-(G02 + o * G12)) ^ 2 - (G00 + o * G01) * (G12 - G02) ^ 2)) (h40 : ((a - 1) * p * G00 + ((a - 1) * q + b * p) * G01 + b * q * G11 + ((a - 1) * (r - 1) + c * p) * G02 + (b * (r - 1) + c * q) * G12 + c * (r - 1) * G22) < 0) :
    (-p * G00 - q * G01 + (p - (r - 1)) * G02 + q * G12 + (r - 1) * G22) < ((a - 1) * p * G00 + ((a - 1) * q + b * p) * G01 + b * q * G11 + ((a - 1) * (r - 1) + c * p) * G02 + (b * (r - 1) + c * q) * G12 + c * (r - 1) * G22) := by
  have c1 := chain1 h03
  have c2 := chain2 hq ho (by linarith) hq1 hT c1
  have c3 := chain3 htie ho h01 h12 c2
  have hpq : 0 < p + q + r - 1 := by rw [hq]; nlinarith [mul_pos ho hp]
  have hK : 0 < ((1 + o) * (G00 + o * G01) * (G11 - G01)) := mul_pos (mul_pos (by linarith) hT) hA
  have t1b := fac_t1b hT hr c1 hpq
  have hAP : 0 ≤ (G11 - G01) - (G12 - G02) := by linarith
  rcases le_or_gt 1 c with hc1 | hc1
  · have s1a : 0 < (G00 + o * G01) * (a + b) - (c - 1) * (-(G02 + o * G12)) := by
      have h1 := mul_le_mul_of_nonneg_left c2 (by linarith : (0 : ℝ) ≤ c - 1)
      have h2 : 0 < (G00 + o * G01) * (o * a + o * b - c + 1) := mul_pos hT (by nlinarith [mul_pos ho hb])
      have : 0 < o * ((G00 + o * G01) * (a + b) - (c - 1) * (-(G02 + o * G12))) := by nlinarith
      exact pos_of_mul_pos_right this ho.le
    have := pos_of_id hK (idB1' (a := a) (b := b) (c := c) (G02 := G02) (G12 := G12) (G22 := G22) hq htie)
      (mul_pos (mul_pos hA s1a) t1b)
      (mul_nonneg (mul_nonneg (mul_nonneg hT.le (by linarith)) hAP)
        (fac_le9 (X := o * a - b) (f := c - 1) hA.le (by linarith) c3 (by linarith)))
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hQ.le)
    linarith
  · have key := pos_of_id2 hK (idB2' (a := a) (b := b) (c := c) (G02 := G02) (G12 := G12) (G22 := G22) hq htie)
      (mul_pos (mul_pos (mul_pos hA hT) (by linarith)) t1b)
      (mul_nonneg (mul_nonneg (mul_nonneg hT.le (by linarith)) hAP) (mul_nonneg hA.le hW))
    exact lt_of_key hc hc1 key h40

end Minimality.C2A9S2
