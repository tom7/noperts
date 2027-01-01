module

public import MinimalityExtra.NearSide.SumBelowOne
public import MinimalityExtra.NearSide.Letters

/-!
# One wrong sign on the near side: the three acute angles

* `Shape` gives the facts from `normal_eq` to `near_row`, and `Rows` the forms `row_ijk`, `row_jik`, `row_product`.
* `false_of_lt`: the letters of a solid that is not locally Rupert satisfy `H ≤ l`, that is `1 ≤ q j j + q j i`.
* `threeAcuteAnglesOfNotLocally_of_real`: what is left are the three inequalities `AngleK`, `AngleT`, `AngleY` between real numbers.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

namespace OneWrongSignNearSide

open OneWrongSignSumBelowOne OneWrongSignLetters

variable {u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ D E a b d s : ℝ}

/-! ## Facts of the shape

`w = 1 + H - c`, `p = 1 - v`, `Q = t o + o - 1 - g o`. -/

theorem normal_eq (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) : g + t * ε = e := by
  refine mul_right_cancel₀ S.o0.ne' ?_
  linear_combination -S.iZ

theorem g_lt_one (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) : g < 1 := by
  linarith only [normal_eq S, S.e1, mul_pos S.t0 S.ε0]

/-- `g k < H`. -/
theorem gc_lt (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) : g * c < H := by
  have h := mul_pos S.ε0 (sub_pos.2 S.jk)
  linear_combination h + S.iY + c * normal_eq S

theorem g_le_piercing (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) (Hl : H ≤ l) : g < β := by
  have r : 0 < l + c - H := by linarith only [Hl, S.c0]
  refine lt_of_mul_lt_mul_right (a := c * (l + c - H)) ?_ (mul_pos S.c0 r).le
  have h1 := mul_lt_mul_of_pos_right (gc_lt S) r
  have h2 := mul_nonneg (sub_nonneg.2 Hl) (sub_pos.2 S.Hc).le
  linear_combination h1 + h2 - c * S.hβ

/-- `γ (1 + p) (1 + u - v) < p`. -/
theorem piercing_bound (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) : γ * (2 - v) * (1 + u - v) < 1 - v := by
  have r : 0 < 1 + u - v := by linarith only [S.v1, S.u0]
  have h := mul_le_mul_of_nonneg_right S.base r.le
  have h' := mul_pos (mul_pos S.y0 S.γ0) r
  linear_combination h + h' - S.hα

theorem piercing_o (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) : o = γ * (1 + (t * o + o - 1 - g * o)) := by
  linear_combination -o * S.hγ

theorem cut_lt (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) : t * o + o - 1 - g * o < (1 - v) * o := by
  have h := mul_pos S.n₁0 (sub_pos.2 S.ik)
  linear_combination h + S.jZ - o * S.jX

theorem delta_pos (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) : 0 < (1 - v) - u * (t * o + o - 1 - g * o) := by
  have h1 := mul_lt_mul_of_pos_left (cut_lt S) S.u0
  have h2 := mul_pos (sub_pos.2 S.v1) (sub_pos.2 S.ik)
  linarith only [h1, h2]

/-- `1 - z k k > 0`. -/
theorem o_lt (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) : o < 1 + g * o := by
  have h := mul_pos S.f₂0 (mul_pos S.t0 S.o0)
  linarith only [h, S.kZ, S.f₁0]

/-- `l y < w x`. -/
theorem ly_lt (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) : l * y < (1 + H - c) * (1 - v + y) := by
  have h := mul_pos S.f₁0 (sub_pos.2 S.ij)
  linear_combination h - l * S.kX + (1 - v + y) * S.kY

/-- `q k k < q j k`. -/
theorem third_lt (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) : (1 + H) * o < (1 + g * o) * c := by
  by_contra! n
  have N0 : 0 < 1 + H := by linarith only [S.H0]
  have Z0 : 0 < 1 + g * o := by linarith only [mul_pos S.g0 S.o0]
  have f1 : f₁ < 1 := by linarith only [S.kY, mul_pos S.f₂0 S.l0, S.Hc]
  -- `B > 0`: the second coordinate of `Z` is larger than that of `Y`
  have B0 : 0 < (1 + H) * (t * o) - (1 + g * o) * l := by
    refine pos_of_mul_pos_right (a := c) ?_ S.c0.le
    have h1 := mul_pos (mul_pos N0 S.o0) (sub_pos.2 S.jk)
    have h2 := mul_nonneg (sub_nonneg.2 n) S.l0.le
    linear_combination h1 + h2
  have C0 := sub_nonneg.2 n
  have eA : H * 0 + (1 + g * o) - (1 + H) + ε * ((1 + H) * (t * o) - (1 + g * o) * l) = e * ((1 + H) * o - (1 + g * o) * c) := by
    linear_combination (1 + g * o) * S.iY - (1 + H) * S.iZ
  have eB : f₂ * ((1 + H) * (t * o) - (1 + g * o) * l) + ((1 + H) * o - (1 + g * o) * c) < f₁ * ((1 + g * o) - (1 + H)) := by
    have h := mul_lt_mul_of_pos_left S.kZ N0
    linear_combination h - (1 + g * o) * S.kY
  have h1 := mul_pos S.f₂0 B0
  have h2 := mul_pos S.ε0 B0
  have h3 := mul_nonneg (sub_pos.2 S.e1).le C0
  rcases le_or_gt ((1 + g * o) - (1 + H)) 0 with A | A
  · have := mul_nonpos_of_nonneg_of_nonpos S.f₁0.le A
    linarith only [this, eB, h1, C0]
  · have := mul_pos (sub_pos.2 f1) A
    linarith only [this, eB, eA, h1, h2, h3]

/-- `X`, `Y`, `Z` are oriented. -/
theorem orientation (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) :
    0 < (1 - v + y - u * (t * o)) * (c - o) + (t * o - l) * (1 - u * o) := by
  refine pos_of_mul_pos_right (a := 1 - h₂) ?_ (sub_pos.2 S.h₂1).le
  have h := mul_pos (sub_pos.2 S.ik) (sub_pos.2 S.jY)
  linear_combination h - (1 - u * o) * S.hY + (c * u - 1) * (S.jZ - S.hZ) - (c - o) * (S.jX - S.hX)

/-- **The near side as an inequality of the coordinates.** -/
theorem near_row (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) :
    (1 + y - u * (1 + g * o)) * (l - (1 + H - c) - (t * o + o - 1 - g * o)) ≤
      (1 + H - (1 + g * o)) * (1 - v - u * (t * o + o - 1 - g * o)) := by
  have h := mul_nonneg (orientation S).le (sub_nonneg.2 S.near)
  linear_combination h + (1 - v + y + 1 - u * (t * o + o)) * (S.hY - S.hZ) - (l + c - t * o - o) * (S.hX - u * S.hZ)

/-! ## The rows with `μ = β / C` and `r = α / C`, where `C = 1 - α - β` -/

theorem row_ijk {μ r : ℝ} (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) (R : Rows u v y l c H g t o α β γ D E a b d s)
    (hμ : μ * (1 - α - β) = β) (hr : r * (1 - α - β) = α) : r - μ * a - (1 - r) * b + μ * d ≤ E := by
  refine le_of_mul_le_mul_right (a := 1 - α - β) ?_ (by linarith only [S.sum, S.γ0])
  linear_combination R.ijk + (1 + b) * hr + (d - a) * hμ

theorem row_jik {μ r : ℝ} (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) (R : Rows u v y l c H g t o α β γ D E a b d s)
    (hμ : μ * (1 - α - β) = β) (hr : r * (1 - α - β) = α) : μ * D - r * a + r * b + (μ - 1) * d ≤ E := by
  refine le_of_mul_le_mul_right (a := 1 - α - β) ?_ (by linarith only [S.sum, S.γ0])
  linear_combination R.jik + (D + d) * hμ + (b - a) * hr

/-- The product row in the heights. -/
theorem row_product (R : Rows u v y l c H g t o α β γ D E a b d s) : E + g * b - t * d ≤ v * (t * D + g * a - d) + u * (g + t * a + b) := by
  linear_combination R.N0

/-- **The case `l < H` is impossible.** -/
theorem false_of_lt (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) (R : Rows u v y l c H g t o α β γ D E a b d s) (lH : l < H) :
    False := by
  have m0 : 0 < 1 - v := sub_pos.2 S.v1
  have w0 : 0 < c - H := sub_pos.2 S.Hc
  have t0 := S.t0
  have l0 := S.l0
  have H0 := S.H0
  have α0 := S.α0
  have β0 := S.β0
  have γ0 := S.γ0
  have τ0 : 0 < t - g := sub_pos.2 S.gt
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ * (1 - v) = u := ⟨u / (1 - v), div_mul_cancel₀ _ m0.ne'⟩
  obtain ⟨r, hr⟩ : ∃ r, r * H = l := ⟨l / H, div_mul_cancel₀ _ H0.ne'⟩
  obtain ⟨z, hz⟩ : ∃ z, z * (c - H) = l := ⟨l / (c - H), div_mul_cancel₀ _ w0.ne'⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, t * o + o - 1 - g * o = Q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q * (1 + t) = t * Q := ⟨t * Q / (1 + t), div_mul_cancel₀ _ (by linarith only [t0])⟩
  have ρ0 : 0 < ρ := pos_of_mul_pos_left (hρ ▸ S.u0) m0.le
  have r0 : 0 < r := pos_of_mul_pos_left (hr ▸ l0) H0.le
  have z0 : 0 < z := pos_of_mul_pos_left (hz ▸ l0) w0.le
  have r1 : r ≤ 1 := by
    refine le_of_mul_le_mul_right (a := H) ?_ H0
    linarith only [hr, lH]
  have Q0 : 0 ≤ Q := hQ ▸ S.Q0
  have q0 : 0 ≤ q := nonneg_of_mul_nonneg_left (b := 1 + t) (hq ▸ mul_nonneg t0.le Q0) (by linarith only [t0])
  have hα : α * (1 + ρ) = ρ := by
    refine mul_right_cancel₀ m0.ne' ?_
    linear_combination S.hα + (α - 1) * hρ
  have hβ : β * (1 + z) = z := by
    refine mul_right_cancel₀ w0.ne' ?_
    linear_combination S.hβ + (β - 1) * hz
  have e1 : g + t * ε = e := by
    refine mul_right_cancel₀ S.o0.ne' ?_
    linear_combination -S.iZ
  have g1 : g < 1 := by linarith only [e1, S.e1, mul_pos t0 S.ε0]
  have aρ : a ≤ ρ := by
    refine le_of_mul_le_mul_right (a := 1 - v) ?_ m0
    linarith only [hρ, R.a1]
  have P0 : 0 < (1 + ρ) * (1 + z) := by positivity
  have eC : (1 - α - β) * ((1 + ρ) * (1 + z)) = 1 - ρ * z := by linear_combination -(1 + z) * hα - (1 + ρ) * hβ
  have C0 : 0 < 1 - α - β := by linarith only [S.sum, γ0]
  have ρz : ρ * z < 1 := by linarith only [eC, mul_pos C0 P0]
  have sum : (1 + z) * (1 + ρ) ≤ (1 - ρ * z) * (1 + (t - g)) := by
    have h := mul_le_mul_of_nonneg_right (by linarith only [S.sum] : γ ≤ 1 - α - β) (mul_pos P0 (by linarith only [τ0] : 0 < 1 + (t - g))).le
    linear_combination h + (1 + (t - g)) * eC - (1 + z) * (1 + ρ) * S.hγ
  have M2 : (1 + (1 - v + y)) * (1 + ρ) ≤ 1 + (t - g) := by
    have h := mul_le_mul_of_nonneg_right S.base (mul_pos (by linarith only [ρ0] : 0 < 1 + ρ) (by linarith only [τ0] : 0 < 1 + (t - g))).le
    linear_combination h - (1 + (1 - v + y)) * (1 + ρ) * S.hγ - (1 + (t - g)) * hα
  have ερ : ρ ≤ ε := by
    refine le_of_mul_le_mul_right (a := 1 - v) ?_ m0
    linarith only [hρ, S.two lH]
  have up : t * ρ * (r + z) ≤ z * (1 + ρ * r) - g * (r + z) := by
    refine le_of_mul_le_mul_right (a := H * (c - H)) ?_ (mul_pos H0 w0)
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ερ (sub_pos.2 S.jk).le) l0.le
    have e2 : (r + z) * (H * (c - H)) = l * c := by linear_combination (c - H) * hr + H * hz
    have e3 : z * (1 + ρ * r) * (H * (c - H)) = l * (H + ρ * l) := by linear_combination (H + ρ * (r * H)) * hz + l * ρ * hr
    linear_combination h + (t * ρ + g) * e2 - e3 + l * S.iY + l * c * e1
  have hq' : q * ((1 + t) * (t - g)) ≤ t := by
    have h := mul_nonneg t0.le (mul_pos (sub_pos.2 S.j1) (by linarith only [τ0] : 0 < 1 + (t - g))).le
    linear_combination h + (t - g) * hq - t * (t - g) * hQ
  -- the view stops at the crossing of the heights
  have cross : s * (v * D + u * a + d) ≤ u + v * a - b := by
    rcases R.cross with h | h
    swap
    · exact h
    exfalso
    have sz : s = z := mul_right_cancel₀ w0.ne' (h.trans hz.symm)
    have β1 : β < 1 := by linarith only [C0, α0]
    refine not_lower_end (k := c) l0 S.c0 lH R.b0 R.a0 R.d0 (z := z) (β := β) (γ := γ) (by linear_combination -hβ) β1 γ0.le ?_ (sz ▸ R.s1) R.jki
      (sz ▸ R.view)
    have h := mul_le_mul_of_nonneg_left S.kj.le (mul_pos γ0 β0).le
    linear_combination h - γ * S.hβ + c * β * S.hγ
  have bound := bound_at_crossing S.u0.le S.v0.le l0.le S.c0.le H0 R.a0 R.b0 R.d0 R.D0.le R.s0 S.low cross R.view
  have le := heights_le hρ S.v0.le ρ0.le hα β0.le rfl C0 R.b0 R.d0 aρ R.ijk
  have shape := shape_of_rows S.u0 t0.le g1.le Q0 S.y0.le H0 R.D0 R.d0 hq hr R.base₁ (hQ ▸ R.base₂) R.N0 le bound S.g0.le
  refine shape_contradiction r0 r1 z0 ρ0 ρz S.g0.le rfl m0 (by linarith only [S.v0]) (by linarith only [S.y0] : 1 - v ≤ 1 - v + y)
    (by linarith only [hρ, S.vu]) M2 sum up hq' ?_ q0
  refine lt_of_mul_lt_mul_right (a := 1 - v) ?_ m0.le
  have h := mul_pos (sub_pos.2 g1) S.y0
  linear_combination shape + h - (t * (r + q) + (1 - g) * q) * hρ

/-! ## The assembly -/

/-- Numbers with `H < l` that satisfy all conditions of `Shape` and `Rows`. So the three statements below are about a case that occurs. -/
example : ∃ u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ D E a b d s : ℝ, Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ ∧
    Rows u v y l c H g t o α β γ D E a b d s ∧ H < l := by
  refine ⟨43 / 94, 8 / 47, 3 / 47, 30 / 73, 95 / 73, 27 / 73, 1 / 6, 91 / 30, 6 / 19, 67 / 1549, 2307 / 7745, 183 / 3820, 1133 / 7640, 40 /
    807, 223 / 4842, 344900 / 597647, 197200 / 597647, 301800 / 597647, 43 / 121, 15 / 49, 15 / 58, 31 / 25, 109 / 100, 9 / 50, 1 / 20, 1 /
    20, 59 / 50, ?_, ?_, by norm_num⟩
  · constructor <;> norm_num
  · constructor
    case cross => right; norm_num
    all_goals norm_num

/-- The value of `W · (Z - K)` at the largest height of `x k` that the product row allows. `A`, `-C` are the heights of `x j`, `x i`. -/
def lowestK (u v g t o A C : ℝ) : ℝ := (1 + g * o - o) * ((1 - v) * A - u * C) + (t * o + o - 1 - g * o) * A - C

/-- The inequality for the angle to `x k`, in real numbers, with the largest height of `x k`. -/
def AngleK : Prop :=
  ∀ u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ D E a b d s : ℝ, Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ →
    Rows u v y l c H g t o α β γ D E a b d s → H ≤ l → 0 < lowestK u v g t o (t * D + g * a - d) (g + t * a + b)

/-- The inequality for the angle to the tip, in real numbers. -/
def AngleT : Prop :=
  ∀ u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ D E a b d s : ℝ, Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ →
    Rows u v y l c H g t o α β γ D E a b d s → H ≤ l → 0 < t * o * (t * D + g * a - d) + o * (E + g * b - t * d) - (g + t * a + b)

/-- The inequality for the angle to `x (3 + j)`, in real numbers. It may use the one for `x k`. -/
def AngleY : Prop :=
  ∀ u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ D E a b d s : ℝ, Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ →
    Rows u v y l c H g t o α β γ D E a b d s → H ≤ l → 0 < lowestK u v g t o (t * D + g * a - d) (g + t * a + b) →
      0 < (1 + H) * (t * o * (t * D + g * a - d) + o * (E + g * b - t * d) - (g + t * a + b)) -
        (1 + g * o) * (l * (t * D + g * a - d) + c * (E + g * b - t * d) - (g + t * a + b))

/-- The first inequality with the actual height of `x k`. -/
theorem angleK_of_lowest (S : Shape u v y l c H g t o ε e n₁ n₃ f₁ f₂ h₁ h₂ h₃ α β γ) (R : Rows u v y l c H g t o α β γ D E a b d s)
    (h : 0 < lowestK u v g t o (t * D + g * a - d) (g + t * a + b)) :
    0 < t * o * (t * D + g * a - d) - (g + t * a + b) - (1 + g * o - o) * (E + g * b - t * d) := by
  have m := mul_le_mul_of_nonneg_left (row_product R) (sub_pos.2 (o_lt S)).le
  unfold lowestK at h
  linear_combination h + m

end OneWrongSignNearSide

open OneWrongSignNearSide OneWrongSignLetters

/-- **The three acute angles, from three inequalities in real numbers.** -/
theorem threeAcuteAnglesOfNotLocally_of_real (hK : AngleK) (hT : AngleT) (hY : AngleY) : ThreeAcuteAnglesOfNotLocally := by
  intro x q hf P Q hc hb G hn h1 i j k hij hjk hik W h nij nik nji njk nki nkj hh near hN
  have S : TwoShears.Normals x q G := ⟨hf, hc, hb, hn, h1⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, C⟩ :=
    exists_coordinates (i := i) (j := j) (k := k) S hh
  have sh := shape S hN hij hjk hik nij nik nji njk nki nkj hh near C
  have ro := rows S hN hij hjk hik nij nik nji njk nki nkj hh near C
  have an := angles S hij hjk hik C
  have Hl := le_of_not_gt (false_of_lt sh ro)
  have k := hK _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sh ro Hl
  exact ⟨an.K (angleK_of_lowest sh ro k), an.Y (hY _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sh ro Hl k),
    an.T (hT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sh ro Hl)⟩

/-- **One wrong sign on the near side, from three inequalities in real numbers.** -/
theorem oneWrongSignOnNearSideLocally_of_real (hK : AngleK) (hT : AngleT) (hY : AngleY) : OneWrongSignOnNearSideLocally :=
  nearSideOfThreeAcuteAngles.1 (threeAcuteAnglesOfNotLocally_of_real hK hT hY)

end MinimalityExtra
