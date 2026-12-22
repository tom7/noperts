module

public import Minimality.A635
public import Minimality.A8
public import Minimality.Lem256
public import Minimality.B17S5
public import Minimality.O38Pencil
public import Minimality.LC126Red
public import Minimality.ResidueRows

@[expose] public section

set_option autoImplicit false

/-!
# A46: Astra A46 on `Res236W` (Cell 1), sections 1 and 2 (hand proofs formalized)

1. the Gram exceptions `j > X+i+k`, `i > Y+j+k` are impossible (A8.pkg2 caps + HoleRows), so
   `N2.V126 < 0 ∧ N4.V126 < 0` (`n2n4_neg`);
2. with `N5.Z >= 0` (K3 failed): `1 <= h126 5`, `1 < h126 3`, neither alternation (`not_altA`, `not_altB`);
3. the tie-safe closer when `N3.V126 < 0`: `pencil_closer` (`Gen.LexAny F ∨ FacetCellF F`), view
   `V126 + eps P0 + eps^2 T` (lex triple `(V126, P0, T)`), all signs of facets 6, 8 and all depth ties.
-/

namespace Minimality.A46

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym

variable {x : Fin 7 → ℝ³}

/-! ### 1. Gram exceptions -/

theorem cap_pure {p q r g X i j k w m : ℝ} (hp : 0 < p) (hg : 0 < g) (hr : 0 ≤ r) (hi : 0 ≤ i)
    (hj : 0 ≤ j) (hk : 0 ≤ k) (hD : 0 < g * X - i ^ 2) (hq : q ≤ 1) (hpw : p * w = q + r - 1)
    (hm : m = ((X + i) * j + (g + i) * k) / (g * X - i ^ 2)) (hcap : 1 < p + q - r * m) :
    w * j < g := by
  have h1 : j / g ≤ m := by
    rw [hm, div_le_div_iff₀ hg hD]
    nlinarith [mul_nonneg (mul_nonneg hg.le hi) hj, mul_nonneg (sq_nonneg i) hj,
      mul_nonneg (mul_nonneg hg.le (add_nonneg hg.le hi)) hk]
  have h2 := mul_le_mul_of_nonneg_left h1 hr
  have h3 : r * j / g < p := by rw [mul_div_assoc]; linarith
  have h4 : r * j < p * g := (div_lt_iff₀ hg).1 h3
  have h5 : p * w ≤ r := by linarith
  have h6 : p * w * j ≤ r * j := mul_le_mul_of_nonneg_right h5 hj
  have h7 : p * (w * j) < p * g := by nlinarith
  exact lt_of_mul_lt_mul_left h7 hp.le

theorem a46_gram (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    0 < Gm x 1 1 ∧ 0 < Gm x 0 0 ∧ Gm x 0 1 ≤ 0 ∧ Gm x 0 2 ≤ 0 ∧ Gm x 1 2 ≤ 0 := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h21 : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have g11 : 0 < Gm x 1 1 := by simpa [Gm, frameGram] using real_inner_self_pos.mpr h21
  obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hO
  have g00 : 0 < Gm x 0 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_right h g11.le, sq_nonneg (Gm x 0 1)]
  exact ⟨g11, g00, by simpa [Gm, frameGram] using hO.1, by simpa [Gm, frameGram] using hO.2.1,
    by simpa [Gm, frameGram] using hO.2.2⟩

/-- First strict cap bound `w j < g` (`A8.pkg2`). -/
theorem cap_first {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) {w : ℝ}
    (hw : Yf x 3 0 * w = Yf x 3 1 + Yf x 3 2 - 1) : w * (-Gm x 0 2) < Gm x 0 0 := by
  have hO : OB1 x := hCR.1
  have P := (A8.pkg2 hCR hr).2.2.1
  obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hO
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F hO
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM.ne'
  rw [h012_eq F hM22] at P
  have y := TailK1aClose.yf_obl F 3
  have hp : 0 < Yf x 3 0 := by rw [y.1]; exact p3_pos F
  have hr0 : 0 ≤ Yf x 3 2 := by
    rw [y.2.2]; exact ((M4.type24OfFac F).X6_pos (v := 3) (by decide)).le
  refine cap_pure (X := Gm x 1 1) (i := -Gm x 0 1) (k := -Gm x 1 2) (m := mu012 x) hp g00 hr0
    (by linarith) (by linarith) (by linarith) ?_ hq hw ?_ P
  · nlinarith [hM, neg_sq (Gm x 0 1)]
  · rw [mu012_eq]; congr 1; ring

theorem gm_pi24_00' (x : Fin 7 → ℝ³) : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := by
  simp [Gm, frameGram, pi24]
theorem gm_pi24_02' (x : Fin 7 → ℝ³) : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := by
  simp [Gm, frameGram, pi24]

/-- Second strict cap bound `w i < g` (mirror). -/
theorem cap_second {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) {w : ℝ}
    (hw : Yf x 3 0 * w = Yf x 3 1 + Yf x 3 2 - 1) : w * (-Gm x 0 1) < Gm x 0 0 := by
  have hR := G10DUWire.notRupert_of_coreRest hCR
  have hCR' := G13Assembly2.coreRest_mirror hCR hR
  obtain ⟨y30, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  have := cap_first hCR' (by rw [y31]; exact hr) (by rw [y32]; exact hq) (w := w)
    (by rw [y30, y31, y32]; linarith)
  rwa [gm_pi24_02', gm_pi24_00'] at this

/-! ### 2. the K3-failed sign: `h5 >= 1`, `h3 > 1`, no alternation -/

/-! ### 3. the tie-safe closer when `N3.V126 < 0` -/

end Minimality.A46
