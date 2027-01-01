module

public import MinimalityExtra.LevelOfACorner
public import MinimalityExtra.LinearMotion
public import MinimalityExtra.TricappedViewThroughTheHub
public import MinimalityExtra.TricappedInequalities.Statements1

/-!
# The eight inequalities of a tricapped tetrahedron with one close outer face

The solid is a tetrahedron `0123` with the caps `4` on `012`, `5` on `023` and `6` on `013`, as in `OuterFacesOfTricappedNoperts`, with `1 ≤ d₃`,
`d₂ < 1`, `b₁₂ ≤ d₁`, `b₁₂ + 1 < d₁ + d₃`, `b₁₃ ≤ d₁` and `b₂₃ ≤ d₂`. Here `l, m, w` are the corners `1, 2, 3` and `L, M, W` the caps `5, 6, 4`,
all seen from the hub `0`.

* `Shape`: the inequalities between the numbers of the caps `L` and `W`.
* `Rows`: seven linear inequalities for the products of `l, m, w`.
* `eightRows`: if the solid is not locally Rupert, then the numbers of `L` and `W` are a `Shape`, and `Rows` and one more inequality are true.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubQuad

namespace Minimality.OneClose

/-! ### The numbers of the shape -/

/-- The conditions on the numbers of the caps `L` and `W`. -/
structure Shape (d1 d3 b12 b13 b31 b32 : ℝ) : Prop where
  d3_ge : 1 ≤ d3
  b32_gt : d3 < b32
  b31_gt : d3 < b31
  b12_le : b12 ≤ d1
  b13_le : b13 ≤ d1
  tq : d1 * d3 < b13 * b31
  close : (b31 - d3) * (d1 + b31) < b31 * (b12 - b32)

/-! ### The numbers `D₁`, `D₃` of the caps `L`, `W` -/

def D1 (d1 b12 b13 : ℝ) : ℝ := 1 + b12 + b13 - d1
def D3 (d3 b31 b32 : ℝ) : ℝ := 1 + b31 + b32 - d3

namespace Shape

variable {d1 d3 b12 b13 b31 b32 : ℝ} (S : Shape d1 d3 b12 b13 b31 b32)
include S

theorem d3_pos : 0 < d3 := by linarith only [S.d3_ge]
theorem b31_pos : 0 < b31 := S.d3_pos.trans S.b31_gt
theorem b32_pos : 0 < b32 := S.d3_pos.trans S.b32_gt

theorem d1_pos : 0 < d1 := by
  by_contra h
  have a := mul_le_mul_of_nonneg_right S.b13_le S.b31_pos.le
  have b := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (sub_nonneg.2 S.b31_gt.le)
  linarith only [a, b, S.tq]

theorem b32_lt : b32 < b12 := by
  have := mul_pos (sub_pos.2 S.b31_gt) (add_pos S.d1_pos S.b31_pos)
  have h := pos_of_mul_pos_right (this.trans S.close) S.b31_pos.le
  linarith only [h]

theorem b12_pos : 0 < b12 := S.b32_pos.trans S.b32_lt

theorem D1_pos : 0 < D1 d1 b12 b13 := by
  have h : 0 < b31 * (D1 d1 b12 b13 - 1) := by
    have h1 := mul_pos S.b31_pos (sub_pos.2 S.b31_gt)
    have h2 := mul_pos S.b31_pos S.b32_pos
    unfold D1; nlinarith only [h1, h2, S.close, S.tq]
  exact one_pos.trans (sub_pos.1 (pos_of_mul_pos_right h S.b31_pos.le))

theorem D3_pos : 0 < D3 d3 b31 b32 := by
  unfold D3; linarith only [S.b31_gt, S.b32_pos]

end Shape

/-! ### The inequalities for the vectors -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l m w L W : E} {d1 d3 b12 b13 b31 b32 : ℝ}

/-- The caps `L` and `W` of the vectors `l`, `m`, `w`, and the seven inequalities. `k = d₁ l + d₃ w - (d₁ + d₃ - 1) m`. -/
structure Rows (l m w L W : E) (d1 d3 b12 b13 b31 b32 : ℝ) : Prop where
  capL : D1 d1 b12 b13 • L = b12 • m + b13 • w - d1 • l
  capW : D3 d3 b31 b32 • W = b31 • l + b32 • m - d3 • w
  R : 0 ≤ ⟪m, L - W⟫
  A : 0 ≤ ⟪L, d1 • l + d3 • w - (d1 + d3 - 1) • m⟫
  A'' : 0 ≤ ⟪L - m, d1 • l + d3 • w - (d1 + d3 - 1) • m⟫
  B : 0 ≤ ⟪W - m, (d1 / b12) • l + (d3 / b32) • w - m⟫
  C : 0 ≤ ⟪l, m - (1 - d3 / b32) • l - (d3 / b32) • w⟫
  Q : 0 ≤ ⟪m, l - (d3 / b31) • w - (1 - d3 / b31) • m⟫
  S : 0 ≤ ⟪m - w, l - (d3 / b31) • w - (1 - d3 / b31) • m⟫

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {i j k p q r : Fin 7}

/-- `TricappedInterval.quad` on the side `α + β = 1` of its cell. -/
theorem quad_side (H : Tent x d b i j k p q r) (hN : ¬ IsLocallyRupert (univ.image x)) {α β : ℝ} (α0 : 0 < α) (β0 : 0 < β) (s : α + β = 1)
    (h1 : b i j * α ≤ d i) (h2 : d k ≤ b k j * β) (h3 : d j * α < b j i) (h4 : d j * β < b j k) :
    0 ≤ ⟪x i - x 0, view x i j k α β⟫ ∧ 0 ≤ ⟪x p - x 0, view x i j k α β⟫ ∧ ⟪x k - x 0, view x i j k α β⟫ ≤ ⟪x i - x 0, view x i j k α β⟫ := by
  set w := fun ε : ℝ => view x i j k (α - 2 * ε) (β + ε) with hw
  have cw : Continuous w := by simp only [hw, view]; fun_prop
  have w0 : w 0 = view x i j k α β := by simp [hw]
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪x i - x 0, w ε⟫ ∧ 0 ≤ ⟪x p - x 0, w ε⟫ ∧ ⟪x k - x 0, w ε⟫ ≤ ⟪x i - x 0, w ε⟫ := by
    have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    filter_upwards [pos, ev0 (f := fun ε => α - 2 * ε) (by fun_prop) (by simpa using α0),
      ev0 (f := fun ε => 1 - d j * ε) (by fun_prop) (by simp),
      ev0 (f := fun ε => b j k - d j * (β + ε)) (by fun_prop) (by simpa using h4)] with ε e0 e1 e2 e3
    have I : Inside d j (α - 2 * ε) (β + ε) := by
      refine ⟨e1, by linarith, by linarith, ?_⟩
      have e : 1 - (α - 2 * ε) - (β + ε) = ε := by linarith only [s]
      rw [e]; linarith only [e2]
    have c1 : b i j * (α - 2 * ε) < d i := by linarith only [h1, mul_pos H.ci.b0 e0]
    have c2 : d k < b k j * (β + ε) := by linarith only [h2, mul_pos H.ck.b1 e0]
    have c3 : d j * (α - 2 * ε) < b j i := by linarith only [h3, mul_pos H.cj.d0 e0]
    obtain ⟨a, b', c, -⟩ := Minimality.TricappedInterval.quad H hN I c1 c2 c3 (by linarith only [e3])
    exact ⟨a, b', c⟩
  have A := lim0 (f := fun ε => ⟪x i - x 0, w ε⟫) (by fun_prop) (ev.mono fun _ h => h.1)
  have B := lim0 (f := fun ε => ⟪x p - x 0, w ε⟫) (by fun_prop) (ev.mono fun _ h => h.2.1)
  have C := lim0 (f := fun ε => ⟪x i - x 0, w ε⟫ - ⟪x k - x 0, w ε⟫) (by fun_prop) (ev.mono fun _ h => sub_nonneg.2 h.2.2)
  simp only [w0] at A B C
  exact ⟨A, B, sub_nonneg.1 C⟩

/-- The eight rows. The first seven and the two caps are `Rows`; `A'` is the row with the cap `W`, and `fold` is the bound on the folds
at the corner `1`. -/
structure EightRows (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ d₃ b₃₁ b₃₂ : ℝ) : Prop where
  shape : Shape d₁ d₃ b₁₂ b₁₃ b₃₁ b₃₂
  rows : Rows (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) (x 5 - x 0) (x 4 - x 0) d₁ d₃ b₁₂ b₁₃ b₃₁ b₃₂
  A' : 0 ≤ ⟪x 4 - x 0, d₁ • (x 1 - x 0) + d₃ • (x 3 - x 0) - (d₁ + d₃ - 1) • (x 2 - x 0)⟫
  fold : 1 ≤ d₂ / b₂₁ + d₃ / b₃₁
  ne : x 2 - x 0 ≠ 0

theorem eightRows {d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ} (hS : Solid x) (c1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃)
    (c2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃) (c3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (h3 : 1 ≤ d₃) (h2 : d₂ < 1) (h12 : b₁₂ ≤ d₁)
    (h12' : b₁₂ + 1 < d₁ + d₃) (h13 : b₁₃ ≤ d₁) (h23 : b₂₃ ≤ d₂) (hN : ¬ IsLocallyRupert (univ.image x)) :
    EightRows x d₁ b₁₂ b₁₃ d₂ b₂₁ d₃ b₃₁ b₃₂ := by
  obtain ⟨d, b, e, f, g, F⟩ := Minimality.HubInFront.exists_frame hS
  have T := F.T
  obtain ⟨rfl, rfl, rfl⟩ := Minimality.NextToAHubEdge.numbers T c1
  obtain ⟨rfl, rfl, rfl⟩ := Minimality.NextToAHubEdge.numbers T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := Minimality.NextToAHubEdge.numbers T.rot c3
  have d10 := T.ci.d0
  have d20 := T.cj.d0
  have d30 := T.ck.d0
  have b120 := T.ci.b0
  have b320 := T.ck.b1
  have b210 := T.cj.b0
  have b310 := T.ck.b0
  -- the conditions on the numbers
  have s32 : d 3 < b 3 2 := by
    refine lt_of_mul_lt_mul_left (a := d 2) ?_ d20.le
    exact T.jk.trans_le (mul_le_mul_of_nonneg_right h23 b320.le)
  have s31 : d 3 < b 3 1 := by
    refine lt_of_mul_lt_mul_left (a := d 1) ?_ d10.le
    exact T.ik.trans_le (mul_le_mul_of_nonneg_right h13 b310.le)
  have close : (b 3 1 - d 3) * (d 1 + b 3 1) < b 3 1 * (b 1 2 - b 3 2) := by
    by_contra hc
    refine hN (Minimality.LevelOfACorner.similar_132 hS F h13 h2 ?_)
    have e : (1 - d 3 / b 3 1) * (d 1 + b 3 1) = (b 3 1 - d 3) * (d 1 + b 3 1) / b 3 1 := by
      have := b310.ne'
      field_simp
    rw [e, le_div_iff₀ b310]
    linarith only [not_lt.1 hc]
  have S : Shape (d 1) (d 3) (b 1 2) (b 1 3) (b 3 1) (b 3 2) := ⟨h3, s32, s31, h12, h13, T.ik, close⟩
  have b32_lt := S.b32_lt
  have fold : 1 ≤ d 2 / b 2 1 + d 3 / b 3 1 := folds T.rot.swap hS.injective hN
  have ht : 0 < d 3 / b 3 1 := div_pos d30 b310
  have ht1 : d 3 / b 3 1 < 1 := (div_lt_one b310).2 s31
  have hh : 0 < d 3 / b 3 2 := div_pos d30 b320
  have hh1 : d 3 / b 3 2 < 1 := (div_lt_one b320).2 s32
  have d21 : d 2 * d 1 < b 2 1 * (d 1 + d 3 - 1) := by
    have := mul_lt_mul_of_pos_left (show b 1 2 < d 1 + d 3 - 1 by linarith only [h12']) b210
    linarith only [this, T.ij]
  -- the hub views
  have T132 : Tent x d b 1 3 2 5 4 6 := T.swap.rot
  -- the views `k / (d₁ + d₃ - 1)`
  set E := d 1 + d 3 - 1 with hE
  have E0 : 0 < E := by linarith only [h12', b120, hE]
  have CA : ∃ a c, Cell d b 1 3 2 a c := by
    have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    have at0 : ∀ u v : ℝ, u < v * E → ∀ᶠ ε in 𝓝[>] (0 : ℝ), u * ((1 + ε) / E) < v := by
      intro u v h
      have : u / E < v := (div_lt_iff₀ E0).2 h
      filter_upwards [ev0 (f := fun ε => v - u * ((1 + ε) / E)) (by fun_prop) (by simpa [div_eq_mul_inv] using this)] with ε e using sub_pos.1 e
    obtain ⟨ε, e0, e1, e2, e3, e4⟩ := (pos.and ((at0 (b 1 2 * d 1) (d 1) (by
        have := mul_lt_mul_of_pos_right (show b 1 2 < E by linarith only [h12', hE]) d10; linarith only [this])).and
      ((at0 (b 3 2 * d 3) (d 3) (by
        have := mul_lt_mul_of_pos_right (show b 3 2 < E by linarith only [h12', hE, b32_lt]) d30; linarith only [this])).and
      ((at0 (d 2 * d 1) (b 2 1) d21).and (at0 (d 2 * d 3) (b 2 3) (by
        have := mul_lt_mul_of_pos_left (show b 3 2 < E by linarith only [h12', hE, b32_lt]) T.cj.b1
        linarith only [this, T.jk])))))).exists
    have l0 : 0 < (1 + ε) / E := div_pos (by linarith) E0
    have o : d 1 * ((1 + ε) / E) + d 3 * ((1 + ε) / E) - 1 = (1 + ε) / E + ε := by
      have : (1 + ε) / E * E = 1 + ε := div_mul_cancel₀ _ E0.ne'
      linear_combination this - (1 + ε) / E * hE
    refine ⟨d 1 * ((1 + ε) / E), d 3 * ((1 + ε) / E), ⟨mul_pos d10 l0, mul_pos d30 l0, ?_, ?_, by linarith only [e1], by linarith only [e2],
      by linarith only [e3], by linarith only [e4]⟩⟩
    · rw [o]; exact mul_lt_mul_of_pos_left (by linarith) d10
    · rw [o]; exact mul_lt_mul_of_pos_left (by linarith) d30
  obtain ⟨a₀, c₀, CA⟩ := CA
  have eo : d 1 / E + d 3 / E - 1 = 1 / E := by
    have := E0.ne'
    field_simp
    linear_combination -hE
  obtain ⟨A, A', A'', -⟩ := hub_quad_closed T132 hN CA (a := d 1 / E) (c := d 3 / E) (div_pos d10 E0).le (div_pos d30 E0).le
    (by rw [eo, mul_one_div]) (by rw [eo, mul_one_div])
    (by rw [← mul_div_assoc, div_le_iff₀ E0, mul_comm (d 1) E]; exact mul_le_mul_of_nonneg_right (by linarith only [h12', hE]) d10.le)
    (by rw [← mul_div_assoc, div_le_iff₀ E0, mul_comm (d 3) E]; exact mul_le_mul_of_nonneg_right (by linarith only [h12', hE, b32_lt]) d30.le)
    (by rw [← mul_div_assoc, div_le_iff₀ E0]; exact d21.le)
    (by
      rw [← mul_div_assoc, div_le_iff₀ E0]
      have := mul_lt_mul_of_pos_left (show b 3 2 < E by linarith only [h12', hE, b32_lt]) T.cj.b1
      linarith only [this, T.jk])
  have ek : vw x 1 3 2 (d 1 / E) (d 3 / E) = E⁻¹ • (d 1 • (x 1 - x 0) + d 3 • (x 3 - x 0) - E • (x 2 - x 0)) := by
    have := E0.ne'
    simp only [vw, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ this, one_smul, div_eq_inv_mul]
  have Ei := inv_pos.2 E0
  rw [ek, real_inner_smul_right] at A A'
  rw [ek, real_inner_smul_right, real_inner_smul_right] at A''
  replace A := nonneg_of_mul_nonneg_right A Ei
  replace A' := nonneg_of_mul_nonneg_right A' Ei
  replace A'' := le_of_mul_le_mul_left A'' Ei
  -- the view along `(d₁ / b₁₂) l + (d₃ / b₃₂) w - m`
  set i₀ := d 1 / b 1 2 with hi
  set h₀ := d 3 / b 3 2 with hh0
  have i1 : 1 ≤ i₀ := (one_le_div b120).2 h12
  have ei : b 1 2 * i₀ = d 1 := mul_div_cancel₀ _ b120.ne'
  have eh : b 3 2 * h₀ = d 3 := mul_div_cancel₀ _ b320.ne'
  have wi : i₀ < d 1 * (i₀ + h₀ - 1) := by
    refine lt_of_mul_lt_mul_left (a := b 1 2) ?_ b120.le
    have e : b 1 2 * (d 1 * (i₀ + h₀ - 1)) = d 1 * (d 1 + b 1 2 * h₀ - b 1 2) := by linear_combination d 1 * ei
    rw [ei, e]
    have : d 3 < b 1 2 * h₀ := by rw [← eh]; exact mul_lt_mul_of_pos_right b32_lt hh
    exact lt_mul_of_one_lt_right d10 (by linarith only [this, h3, h12])
  have wj : h₀ < d 3 * (i₀ + h₀ - 1) := by
    refine lt_of_mul_lt_mul_left (a := b 3 2) ?_ b320.le
    have e : b 3 2 * (d 3 * (i₀ + h₀ - 1)) = d 3 * (b 3 2 * (i₀ - 1) + d 3) := by linear_combination d 3 * eh
    rw [eh, e]
    refine lt_mul_of_one_lt_right d30 ?_
    rcases h12.lt_or_eq with g | g
    · have : 1 < i₀ := (one_lt_div b120).2 g
      linarith only [mul_pos b320 (sub_pos.2 this), h3]
    · have : 1 < d 3 := by linarith only [g, h12']
      linarith only [mul_nonneg b320.le (sub_nonneg.2 i1), this]
  have d2i : d 2 * i₀ < b 2 1 := by
    refine lt_of_mul_lt_mul_left (a := b 1 2) ?_ b120.le
    linear_combination T.ij + d 2 * ei
  have d2h : d 2 * h₀ < b 2 3 := by
    refine lt_of_mul_lt_mul_left (a := b 3 2) ?_ b320.le
    linear_combination T.jk + d 2 * eh
  have CB : ∃ a c, Cell d b 1 3 2 a c := by
    have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    obtain ⟨ε, e0, e1, e2, e3, e4⟩ := (pos.and ((ev0 (f := fun ε => i₀ - ε) (by fun_prop) (by simp; linarith only [i1])).and
      ((ev0 (f := fun ε => h₀ - ε) (by fun_prop) (by simpa using hh)).and
      ((ev0 (f := fun ε => d 1 * (i₀ - ε + (h₀ - ε) - 1) - (i₀ - ε)) (by fun_prop) (by simpa using wi)).and
      (ev0 (f := fun ε => d 3 * (i₀ - ε + (h₀ - ε) - 1) - (h₀ - ε)) (by fun_prop) (by simpa using wj)))))).exists
    refine ⟨i₀ - ε, h₀ - ε, ⟨e1, e2, sub_pos.1 e3, sub_pos.1 e4, ?_, ?_, ?_, ?_⟩⟩
    · linarith only [ei, mul_pos b120 e0]
    · linarith only [eh, mul_pos b320 e0]
    · linarith only [d2i, mul_pos d20 e0]
    · linarith only [d2h, mul_pos d20 e0]
  obtain ⟨a₁, c₁, CB⟩ := CB
  obtain ⟨-, -, -, B⟩ := hub_quad_closed T132 hN CB (a := i₀) (c := h₀) (by linarith only [i1]) hh.le wi.le wj.le ei.le eh.le d2i.le d2h.le
  have eB : vw x 1 3 2 i₀ h₀ = i₀ • (x 1 - x 0) + h₀ • (x 3 - x 0) - (x 2 - x 0) := rfl
  rw [eB] at B
  -- the view along `f`
  obtain ⟨C, -, -⟩ := quad_side T hN (α := 1 - h₀) (β := h₀) (sub_pos.2 hh1) hh (by ring)
    (by linarith only [h12, mul_pos b120 hh]) eh.ge
    (by
      have := mul_pos d20 hh
      have a : d 2 * d 1 < b 2 1 * d 1 := by
        have := mul_le_mul_of_nonneg_left h12 b210.le
        linarith only [this, T.ij]
      linarith only [this, lt_of_mul_lt_mul_right a d10.le])
    d2h
  have eC : view x 1 2 3 (1 - h₀) h₀ = (x 2 - x 0) - (1 - h₀) • (x 1 - x 0) - h₀ • (x 3 - x 0) := rfl
  rw [eC] at C
  -- the view along `g`
  set t := d 3 / b 3 1 with htd
  have et : b 3 1 * t = d 3 := mul_div_cancel₀ _ b310.ne'
  have T213 : Tent x d b 2 1 3 6 5 4 := T.rot.swap
  obtain ⟨Q, -, S'⟩ := quad_side T213 hN (α := 1 - t) (β := t) (sub_pos.2 ht1) ht (by ring)
    (by
      have e : d 2 / b 2 1 * b 2 1 = d 2 := div_mul_cancel₀ _ b210.ne'
      have := mul_le_mul_of_nonneg_right (show 1 - t ≤ d 2 / b 2 1 by linarith only [fold]) b210.le
      linarith only [this, e])
    et.ge
    (by
      refine lt_of_mul_lt_mul_left (a := b 3 1) ?_ b310.le
      have e : b 3 1 * (d 1 * (1 - t)) = d 1 * (b 3 1 - d 3) := by linear_combination -d 1 * et
      rw [e]
      have a := mul_le_mul_of_nonneg_left (show d 1 ≤ d 1 + b 3 1 by linarith only [b310]) (sub_nonneg.2 s31.le)
      have c := mul_le_mul_of_nonneg_left (show b 1 2 - b 3 2 ≤ b 1 2 by linarith only [b320]) b310.le
      linarith only [a, c, close])
    (by
      refine lt_of_mul_lt_mul_left (a := b 3 1) ?_ b310.le
      have e : b 3 1 * (d 1 * t) = d 1 * d 3 := by linear_combination d 1 * et
      rw [e]; linarith only [T.ik])
  have eQ : view x 2 1 3 (1 - t) t = (x 1 - x 0) - t • (x 3 - x 0) - (1 - t) • (x 2 - x 0) := by
    simp only [view]; abel
  rw [eQ] at Q S'
  -- the caps in the other order
  have R : ⟪x 2 - x 0, x 4 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ := by
    by_contra hR
    have T3 := T.rot.rot.swap
    refine hN ?_
    rw [← Minimality.LevelOfACorner.image_comp s23]
    refine tricappedWithCapsInOtherOrderLocally (x ∘ s23) (d 1) (b 1 3) (b 1 2) (d 3) (b 3 1) (b 3 2) (d 2) (b 2 1) (b 2 3)
      hS.s23 (Minimality.LevelOfACorner.cap_numbers T3.ci :) (Minimality.LevelOfACorner.cap_numbers T3.cj :)
      (Minimality.LevelOfACorner.cap_numbers T3.ck :) h13 h2.le (Or.inl h2) ?_
    change ⟪x 2 - x 0, x 5⟫ < ⟪x 2 - x 0, x 4⟫
    rw [not_le, inner_sub_right, inner_sub_right (x 2 - x 0) (x 4)] at hR
    linarith only [hR]
  have capL : D1 (d 1) (b 1 2) (b 1 3) • (x 5 - x 0) = b 1 2 • (x 2 - x 0) + b 1 3 • (x 3 - x 0) - d 1 • (x 1 - x 0) := by
    have e : D1 (d 1) (b 1 2) (b 1 3) = D d b 1 2 3 := by simp only [D1, D]; ring
    rw [e, T.ci.eq]; module
  have capW : D3 (d 3) (b 3 1) (b 3 2) • (x 4 - x 0) = b 3 1 • (x 1 - x 0) + b 3 2 • (x 2 - x 0) - d 3 • (x 3 - x 0) := by
    have e : D3 (d 3) (b 3 1) (b 3 2) = D d b 3 1 2 := by simp only [D3, D]; ring
    rw [e, T.ck.eq]; module
  have ne : x 2 - x 0 ≠ 0 := sub_ne_zero.2 (hS.injective.ne (by decide))
  refine ⟨S, ⟨capL, capW, ?_, A, ?_, ?_, ?_, ?_, ?_⟩, A', fold, ne⟩
  · rw [inner_sub_right]; linarith only [R]
  · rw [inner_sub_left]; linarith only [A'']
  · rw [inner_sub_left]; linarith only [B]
  · exact C
  · exact Q
  · rw [inner_sub_left]; linarith only [S']

end Minimality.OneClose
