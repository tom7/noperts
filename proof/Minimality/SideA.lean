module

public import Mathlib.Tactic

/-!
# SideA: the side-factorization lemma (Carbon A542), generic algebra and the block identities.
Rows are in the order (g00, g11, g22, h01, h02, h12).
-/

@[expose] public section

namespace Minimality.SideA

/-- Case 1 of A542: `W ≤ A`, `Q` alone. -/
theorem case1 {g00 h01 h02 h12 A W : ℝ} (hg : 0 < g00) (h12n : 0 ≤ h12) (h01n : 0 ≤ h01)
    (hQ : 0 ≤ -A*g00 - A*h01 + W*h02 - W*h12) (hW : 0 < W) (hA : W ≤ A) : h01 < h02 := by
  have hA0 : 0 < A := lt_of_lt_of_le hW hA
  have : 0 < W * (h02 - h01) := by
    nlinarith [mul_pos hA0 hg, mul_nonneg (sub_nonneg.2 hA) h01n, mul_nonneg hW.le h12n]
  exact sub_pos.1 (pos_of_mul_pos_right this hW.le)

/-- Case 2 of A542, strict (`P > 0`). -/
theorem case2 {g00 h01 h02 h12 A W u v γ δ : ℝ} (hg : 0 < g00) (h12n : 0 ≤ h12)
    (hQ : 0 ≤ -A*g00 - A*h01 + W*h02 - W*h12) (hR : 0 ≤ γ*g00 + v*h01 - u*h02 - δ*h12)
    (hW : 0 < W) (hδ : 0 ≤ δ)
    (hAW : A < W) (huv : v < u) (hM : 0 < u*A - v*W) (hP : 0 < A*(u - v) - (W - A)*γ) :
    h01 < h02 := by
  have key : 0 ≤ (u-v)*(-A*g00 - A*h01 + W*h02 - W*h12) + (W-A)*(γ*g00 + v*h01 - u*h02 - δ*h12) :=
    add_nonneg (mul_nonneg (sub_nonneg.2 huv.le) hQ) (mul_nonneg (sub_nonneg.2 hAW.le) hR)
  have k2 : (u*A - v*W) * (h02 - h01) ≥ (A*(u - v) - (W - A)*γ) * g00 +
      (W*(u-v) + (W-A)*δ) * h12 := by nlinarith [key]
  have k3 : 0 < (A*(u - v) - (W - A)*γ) * g00 + (W*(u-v) + (W-A)*δ) * h12 :=
    add_pos_of_pos_of_nonneg (mul_pos hP hg)
      (mul_nonneg (add_nonneg (mul_nonneg hW.le (sub_nonneg.2 huv.le))
        (mul_nonneg (sub_nonneg.2 hAW.le) hδ)) h12n)
  have : 0 < (u*A - v*W) * (h02 - h01) := lt_of_lt_of_le k3 k2
  exact sub_pos.1 (pos_of_mul_pos_right this hM.le)

/-! ### Part 2: blocks.  Row hypotheses (as `0 ≤ row`, i.e. failure `row ≤ 0` negated) and conclusions
`hQ`, `hR` with the A542 section 1 data. -/

end Minimality.SideA
