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

/-- Case 2 of A542, weak form (`P ≥ 0`): only `h01 ≤ h02` (equality is a genuine tie when `P = 0`). -/
theorem case2_le {g00 h01 h02 h12 A W u v γ δ : ℝ} (hg : 0 < g00) (h12n : 0 ≤ h12)
    (hQ : 0 ≤ -A*g00 - A*h01 + W*h02 - W*h12) (hR : 0 ≤ γ*g00 + v*h01 - u*h02 - δ*h12)
    (hW : 0 < W) (hδ : 0 ≤ δ)
    (hAW : A < W) (huv : v < u) (hM : 0 < u*A - v*W) (hP : 0 ≤ A*(u - v) - (W - A)*γ) :
    h01 ≤ h02 := by
  have key : 0 ≤ (u-v)*(-A*g00 - A*h01 + W*h02 - W*h12) + (W-A)*(γ*g00 + v*h01 - u*h02 - δ*h12) :=
    add_nonneg (mul_nonneg (sub_nonneg.2 huv.le) hQ) (mul_nonneg (sub_nonneg.2 hAW.le) hR)
  have k2 : (u*A - v*W) * (h02 - h01) ≥ (A*(u - v) - (W - A)*γ) * g00 +
      (W*(u-v) + (W-A)*δ) * h12 := by nlinarith [key]
  have k3 : 0 ≤ (A*(u - v) - (W - A)*γ) * g00 + (W*(u-v) + (W-A)*δ) * h12 :=
    add_nonneg (mul_nonneg hP hg.le)
      (mul_nonneg (add_nonneg (mul_nonneg hW.le (sub_nonneg.2 huv.le))
        (mul_nonneg (sub_nonneg.2 hAW.le) hδ)) h12n)
  have : 0 ≤ (u*A - v*W) * (h02 - h01) := le_trans k3 k2
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right this hM)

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

/-- A542 Part 1 (strict-`P` form).  Note: with the spec's `0 ≤ P` the conclusion is only `h01 ≤ h02`
(`side_of_QR_le`). -/
theorem side_of_QR {g00 h01 h02 h12 A W u v γ δ : ℝ} (hg : 0 < g00) (h12n : 0 ≤ h12)
    (h01n : 0 ≤ h01) (hQ : 0 ≤ -A*g00 - A*h01 + W*h02 - W*h12)
    (hR : 0 ≤ γ*g00 + v*h01 - u*h02 - δ*h12) (hW : 0 < W) (hδ : 0 ≤ δ)
    (hcase : (W ≤ A) ∨ (0 < A ∧ A < W ∧ v < u ∧ 0 < u*A - v*W ∧ 0 < A*(u - v) - (W - A)*γ)) :
    h01 < h02 := by
  rcases hcase with h | ⟨-, h1, h2, h3, h4⟩
  · exact case1 hg h12n h01n hQ hW h
  · exact case2 hg h12n hQ hR hW hδ h1 h2 h3 h4

/-- Weak form: with `0 ≤ P` as in the spec. -/
theorem side_of_QR_le {g00 h01 h02 h12 A W u v γ δ : ℝ} (hg : 0 < g00) (h12n : 0 ≤ h12)
    (h01n : 0 ≤ h01) (hQ : 0 ≤ -A*g00 - A*h01 + W*h02 - W*h12)
    (hR : 0 ≤ γ*g00 + v*h01 - u*h02 - δ*h12) (hW : 0 < W) (hδ : 0 ≤ δ)
    (hcase : (W ≤ A) ∨ (0 < A ∧ A < W ∧ v < u ∧ 0 < u*A - v*W ∧ 0 ≤ A*(u - v) - (W - A)*γ)) :
    h01 ≤ h02 := by
  rcases hcase with h | ⟨-, h1, h2, h3, h4⟩
  · exact (case1 hg h12n h01n hQ hW h).le
  · exact case2_le hg h12n hQ hR hW hδ h1 h2 h3 h4

/-! ### Part 2: blocks.  Row hypotheses (as `0 ≤ row`, i.e. failure `row ≤ 0` negated) and conclusions
`hQ`, `hR` with the A542 section 1 data. -/

/-- E5T_5 block.  `(a,b,c)` = coordinates of vertex 4, `(d,e,f)` of vertex 5. -/
theorem block_E5T5 {g00 g11 h01 h02 h12 a b c d e f o3 z : ℝ}
    (he : 0 ≤ e) (hz : 0 ≤ o3 - z) (hb : 0 ≤ b) (ho3 : 0 ≤ o3)
    (hcut : 0 ≤ -g00 + (o3 - z)*g11 + (o3 - 1 - z)*h01 + z*h02 - z*h12)
    (hX : 0 ≤ d*g00 - e*g11 + (d - e)*h01 + (1 - f)*(h02 - h12))
    (hF : 0 ≤ (a-1)*g00 + b*o3*g11 + ((1-a)*o3 - b)*h01 - c*h02 - c*o3*h12) :
    0 ≤ -(e - d*(o3-z))*g00 - (e - d*(o3-z))*h01 + (e*z + (o3-z)*(1-f))*h02
        - (e*z + (o3-z)*(1-f))*h12 ∧
    0 ≤ (b*d*o3 - e*(1-a))*g00 + ((e*(1-a) + b*d - b*e)*o3 - b*e)*h01
        - (c*e - b*o3*(1-f))*h02 - (o3*(c*e + b*(1-f)))*h12 := by
  have h1 := mul_nonneg he hcut
  have h2 := mul_nonneg hz hX
  have h3 := mul_nonneg he hF
  have h4 := mul_nonneg (mul_nonneg hb ho3) hX
  constructor <;> nlinarith [h1, h2, h3, h4]

/-- E5T_4 block (c < 1 branch; no sign of `c - 1` needed). -/
theorem block_E5T4 {g00 g11 h01 h02 h12 a b c o3 z : ℝ}
    (hz : 0 ≤ o3 - z) (hb : 0 ≤ b) (ho3 : 0 ≤ o3)
    (hcut : 0 ≤ -g00 + (o3 - z)*g11 + (o3 - 1 - z)*h01 + z*h02 - z*h12)
    (hX : 0 ≤ a*g00 - b*g11 + (a - b)*h01 + (1 - c)*(h02 - h12))
    (hF : 0 ≤ (a-1)*g00 + b*o3*g11 + ((1-a)*o3 - b)*h01 - c*h02 - c*o3*h12) :
    0 ≤ -(b - a*(o3-z))*g00 - (b - a*(o3-z))*h01 + (b*z + (o3-z)*(1-c))*h02
        - (b*z + (o3-z)*(1-c))*h12 ∧
    0 ≤ (b*(a*o3 - (1-a)))*g00 + (b*((1-b)*o3 - b))*h01
        - (b*(c - o3*(1-c)))*h02 - (b*o3)*h12 := by
  have h1 := mul_nonneg hb hcut
  have h2 := mul_nonneg hz hX
  have h3 := mul_nonneg hb hF
  have h4 := mul_nonneg (mul_nonneg hb ho3) hX
  constructor <;> nlinarith [h1, h2, h3, h4]

/-- E5T6_46 block (c ≥ 1, with `H2 = h02 - h12 ≥ 0`). -/
theorem block_E5T646 {g00 g11 h01 h02 h12 a b c o3 z : ℝ}
    (hz : 0 ≤ o3 - z) (hb : 0 ≤ b) (ho3 : 0 ≤ o3) (hc : 0 ≤ c - 1) (hH2 : 0 ≤ h02 - h12)
    (hcut : 0 ≤ -g00 + (o3 - z)*g11 + (o3 - 1 - z)*h01 + z*h02 - z*h12)
    (hX : 0 ≤ a*g00 - b*g11 + (a - b)*h01 + (1 - c)*(h02 - h12))
    (hF : 0 ≤ (a-1)*g00 + b*o3*g11 + ((1-a)*o3 - b)*h01 - c*h02 - c*o3*h12) :
    0 ≤ -(b - a*(o3-z))*g00 - (b - a*(o3-z))*h01 + (b*z)*h02 - (b*z)*h12 ∧
    0 ≤ (b*(a*o3 - (1-a)))*g00 + (b*((1-b)*o3 - b))*h01
        - (b*c)*h02 - (b*c*o3)*h12 := by
  have h1 := mul_nonneg hb hcut
  have h2 := mul_nonneg hz hX
  have h3 := mul_nonneg hb hF
  have h4 := mul_nonneg (mul_nonneg hb ho3) hX
  have h5 := mul_nonneg (mul_nonneg hc hz) hH2
  have h6 := mul_nonneg (mul_nonneg (mul_nonneg hc hb) ho3) hH2
  constructor <;> nlinarith [h1, h2, h3, h4, h5, h6]

/-- Part 3: the E5T_2 branch. -/
theorem E5T2_side {g11 h01 h02 h12 : ℝ} (hg : 0 < g11) (h12n : 0 ≤ h12)
    (hf : g11 + h01 + h12 - h02 ≤ 0) : h01 < h02 := by linarith

end Minimality.SideA
