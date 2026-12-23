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
private theorem idS {p q r a b c f1 f2 f6 o : ℝ}
    (e3 : 0 = f1 + p * (0 - f1) + q * (f2 - f1) + r * (f6 - f1))
    (e4 : 0 = f1 + a * (0 - f1) + b * (f2 - f1) + c * (f6 - f1)) (hop : o * p = q + r - 1) :
    (-f1) * (a * (q + r - 1) + p * (1 - b - c)) =
      p * (-f1 + o * (f2 - f1)) * (q - b) - (q * (-f2) + (1 - q) * (-f6)) * (c - r) := by
  linear_combination (-(q + r - 1)) * e4 + (q + c - 1) * e3 - (q - b) * (f2 - f1) * hop

/-- `p (A + o C) = q(A-B) + (1-q)(A-C)`. -/
private theorem idL {p q r f1 f2 f6 o : ℝ}
    (e3 : 0 = f1 + p * (0 - f1) + q * (f2 - f1) + r * (f6 - f1)) (hop : o * p = q + r - 1) :
    p * (-f1 + o * (f6 - f1)) = q * (-f2) + (1 - q) * (-f6) := by
  linear_combination (-1 : ℝ) * e3 + (f6 - f1) * hop

/-- `A D = (q-b)(A(p+q-1) + (1-q)(A-B)) + (1-q)(c-r) C`. -/
private theorem idD3 {p q r a b c f1 f2 f6 : ℝ}
    (e3 : 0 = f1 + p * (0 - f1) + q * (f2 - f1) + r * (f6 - f1))
    (e4 : 0 = f1 + a * (0 - f1) + b * (f2 - f1) + c * (f6 - f1)) :
    (-f1) * (p * (1 - b) - a * (1 - q)) =
      (q - b) * ((-f1) * (p + q - 1) + (1 - q) * (-f2)) + (1 - q) * (c - r) * (f6 - f1) := by
  linear_combination (-(1 - q)) * e3 + (1 - q) * e4

/-- `p (A + o C) D = p (q-b)(A-B) - (1-q) C P5`. -/
private theorem idD2 {p q r a b c f1 f2 f6 o : ℝ}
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
    linarith only [mul_pos hq (neg_pos.2 hf2), mul_nonneg (sub_nonneg.2 hq1) (neg_pos.2 hf6).le,
      hq, hf2, hq1, hf6]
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
      linarith only [mul_pos (neg_pos.2 hf1) (by linarith : (0 : ℝ) < p + q - 1),
        mul_nonneg (sub_nonneg.2 hq1) (neg_pos.2 hf2).le, hpq, hf1, hq1, hf2]
    have h2 := mul_pos (sub_pos.2 hbq) h1
    have h3 := mul_nonneg (mul_nonneg (sub_nonneg.2 hq1) (sub_pos.2 hcr).le) hC
    by_contra hn; push Not at hn
    linarith only [mul_nonneg (neg_pos.2 hf1).le (sub_nonneg.2 hn), e, h2, h3, hf1, hn]
  · have e := idD2 e3 e4 hop
    have hL : 0 < p * (-f1 + o * (f6 - f1)) := by
      rw [idL e3 hop]
      linarith only [mul_pos hq (neg_pos.2 hf2), mul_nonneg (sub_nonneg.2 hq1) (neg_pos.2 hf6).le,
        hq, hf2, hq1, hf6]
    have h2 := mul_pos (mul_pos hp (sub_pos.2 hbq)) (neg_pos.2 hf2)
    have h3 := mul_nonneg (mul_nonneg (sub_nonneg.2 hq1) (neg_nonneg.2 hC)) hS.le
    by_contra hn; push Not at hn
    linarith only [mul_nonneg hL.le (sub_nonneg.2 hn), e, h2, h3, hL, hn]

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
private theorem ctx_q_pq {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (C : C2Asm.C2Ctx x F s t) :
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

end Minimality.C2A9S2
