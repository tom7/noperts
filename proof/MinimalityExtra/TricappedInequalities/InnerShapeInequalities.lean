module

public import MinimalityExtra.TricappedInequalities.OutlineRowsAlongTheSecondEdge
public import MinimalityExtra.TricappedInequalities.HeightsAlongTheSecondCap
public import MinimalityExtra.CapNotBeyondTheMiddleCorner
public import MinimalityExtra.TricappedWithACapBelowASlope

@[expose] public section

/-!
# Parallel sides: the heights without the metric

Let `l`, `m`, `w` be the edges from the hub to the corners `1`, `2`, `3` of a tetrahedron with three caps, and let `M = l - s m + r s w`, the
direction from the hub to the cap `6`. Suppose that in this direction the cap `4` is closer to the line `35` on the screen than the corner `1`
(`Inner`). Then there is a view `M + y w` with `y > 0` in which the sides `35` and `41` of the shadow are parallel. By `exists_wrong_comparison` the
solid is locally Rupert if in this view the cap `6` is higher than `5`, `2`, `4` and the corner `1` is higher than `5`.

These four comparisons depend on the metric only through the four numbers
`z = w·A`, `F = w·(w - m)`, `X = M·(w - m)`, `E = M·A`, divided by
`w·w`, where `A = l - s m - (1 - s) w`. They are linear in them. If the solid is not
locally Rupert, then the four numbers are not negative and satisfy the linear inequalities `Rows` and `MoreRows`. So the metric is eliminated,
and what is
left are four statements about real numbers, one for each comparison: `CapFive`, `CornerTwo`, `CapFour`, `CornerOne`.

The four statements are hypotheses of `isLocallyRupert_of_inner`. `CapFour` is proved in `CapAboveTheFourthCap`, the other three
are proved in modules of their own.
-/

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.TricappedInnerShapeInequalities

open Minimality.TricappedRows Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.TricappedViews
  TricappedOrdersAtOneView TricappedCapRowsAtOneView TricappedOutlineRows

/-! ### The statements about real numbers -/

/-- `p = b₁₂ / d₁`, `q = b₁₃ / d₁`, `r = b₂₃ / d₂`, `s = d₂ / b₂₁`, `e = s / d₂`, `D = 1 / d₁`. -/
structure Num where
  (p q r s e D : ℝ)

namespace Num

variable (n : Num)

def a : ℝ := n.p - n.s
def b : ℝ := 1 - n.s + n.r * n.s
def B : ℝ := n.b + n.e
def k : ℝ := n.p + n.q - 1
def P : ℝ := n.k + n.D
def J : ℝ := n.r * n.s + n.q
def G : ℝ := n.r + n.q - n.r * n.q
def Q : ℝ := n.q + n.p * n.r
noncomputable def rho : ℝ := max (n.a / n.s) (n.a * n.P / (n.a + n.s * n.D + n.p * n.e))
/-- The factor of the level row, `1 - D / Y`. -/
noncomputable def ka (Y : ℝ) : ℝ := 1 - n.D / Y
/-- A lower bound for `t / T`. -/
noncomputable def m0 : ℝ := (1 - n.s) / (n.D - 1 + n.q)

/-- The region of the six numbers. -/
structure Region : Prop where
  s0 : 0 < n.s
  sp : n.s < n.p
  p1 : n.p < 1
  q1 : n.q < 1
  r0 : 0 < n.r
  r1 : n.r < 1
  e0 : 0 < n.e
  es : n.e < n.s
  D1 : n.D < 1
  sD : n.s * n.D ≤ n.p * n.b
  lev : 1 - n.q + (1 - n.s) / n.r < n.D

/-- The region of `Y = b + y`, where `M + y w` is the view. Here `h` is a lower bound for `t / T`. -/
structure Height (h Y : ℝ) : Prop where
  bY : n.b < Y
  DY : n.D < Y
  top : Y ≤ n.D + n.a * max ((n.D - h) / (1 - n.p)) (n.D * (1 - h) / (1 - n.p + n.p * h))

/-- The region of `T = b₃₂ / b₃₁` and `t = d₃ / b₃₁`. -/
structure Third (T t : ℝ) : Prop where
  st : 1 - n.s ≤ t
  tq : t < n.q
  tT : t < n.r * T
  TD : 1 - n.q + T ≤ n.D

/-- The linear inequalities for `z`, `F`, `X`, `E` in which `T` and `t` do not occur. -/
structure Rows (Y z F X E : ℝ) : Prop where
  z0 : 0 ≤ z
  F0 : 0 ≤ F
  X0 : 0 ≤ X
  E0 : 0 ≤ E
  c1 : 0 ≤ n.s * X - E
  A : 0 ≤ X - n.b * F
  wl : 0 ≤ n.s * F - z
  ten : 0 ≤ (n.a - n.rho * n.s) * X + (1 + n.rho) * E - (n.k - n.rho) * (n.b + z)
  E' : 0 ≤ (n.G - n.B * n.r) * z + n.B * n.J * F - n.J * X + n.r * E - n.e * n.G
  EL : 0 ≤ (n.r * n.k - n.J * (1 - n.r) - n.P * n.r) * z + n.J * (n.P - n.a * (1 - n.r)) * F - n.r * n.a * X - n.r * E +
    (n.r * n.k * n.b + n.J * (1 - n.r) * n.k - n.P * n.G)
  LL : 0 ≤ n.s * (n.Q - n.ka Y * n.b) * F - (n.p - n.s * n.ka Y) * X - n.ka Y * E - n.s * (1 - n.r) * n.ka Y * z
  ML : 0 ≤ n.s * n.D + n.s * (1 - n.ka Y * (1 - n.r)) * z - n.s * (n.D - n.b * (1 - n.ka Y) - n.a * n.r) * F -
    (n.p - n.s * n.ka Y) * X - n.ka Y * E

/-- Two more linear inequalities, with `T` and `t`. In `NR`, `1 - e / s` is `1 - 1 / d₂`. -/
structure MoreRows (T t z F X E : ℝ) : Prop where
  F1 : 0 ≤ (n.q * (n.q - (1 - n.D)) + n.r * n.p * (n.q - t) + n.r * T * (1 - n.q) + n.s * (n.G - n.r * (T - t + (1 - n.D)))) * F -
    (n.G - n.r * (T - t + (1 - n.D))) * z - n.G * n.D
  NR : 0 < n.s - n.e + n.q - 1 → 0 ≤ (1 - n.s) * (n.s + T) *
      ((1 - n.q) * (n.e / n.s) + (1 - n.e / n.s) * (X - n.J * F - z)) +
    (n.s - n.e + n.q - 1) * ((2 * n.s + T - 1) * (X - n.s * n.r * F) - E + t * (1 - n.s) * F + (n.s * n.r + t - (n.s + T)) * z)

/-- The form of all four comparisons. -/
def goal (al ga kap Y z F X E : ℝ) : ℝ := al * (E + (Y - n.b) * z) + ga * (X + (Y - n.b) * F) - kap * (Y + z)

/-- A lower bound for `t / d₃`. -/
noncomputable def j0 : ℝ := (1 - n.s) / (1 + (1 - n.p) * n.B * n.J / (n.a * n.G * n.e))
open Classical in
/-- A lower bound for `t / d₃`. If `k < e`, then also `e` is one. -/
noncomputable def jj : ℝ := if n.e ≤ n.k then n.j0 else max n.j0 n.e

/-- The part of the third comparison that remains after the second one. -/
noncomputable def goalW (j Y z F X E : ℝ) : ℝ :=
  n.goal (n.b / n.r + j - n.B) (n.B * n.b / n.r) (n.b * (n.e / n.r - j)) Y z F X E

end Num

/-- **The cap `6` above the cap `5`**: seven numbers. The cases `k < e` and `k e < b D` are not needed. -/
def CapFive : Prop := ∀ n : Num, n.Region → n.e ≤ n.k → n.b * n.D ≤ n.k * n.e → ∀ Y, n.Height n.m0 Y → ∀ z F X E, n.Rows Y z F X E →
  0 < n.goal (n.P + n.B) (n.a * n.B) (n.k * n.e - n.b * n.D) Y z F X E

/-- **The cap `6` above the corner `2`**: nine numbers. -/
def CornerTwo : Prop := ∀ n : Num, n.Region → ∀ T t, n.Third T t → (n.e ≤ n.k ∨ n.e < t) → ∀ Y, n.Height (t / T) Y → ∀ z F X E,
  n.Rows Y z F X E → n.MoreRows T t z F X E → 0 < n.goal 1 n.B n.e Y z F X E

/-- **The cap `6` above the cap `4`**, after the corner `2`: seven numbers. -/
def CapFour : Prop := ∀ n : Num, n.Region → ∀ Y, n.Height n.m0 Y → ∀ z F X E, n.Rows Y z F X E → 0 < n.goalW n.jj Y z F X E

/-- **The corner `1` above the cap `5`**: nine numbers. -/
def CornerOne : Prop := ∀ n : Num, n.Region → n.q * (n.b * n.D) < (n.s * (n.p + n.q) - n.p) * n.G → ∀ T t, n.Third T t →
  (n.e ≤ n.k ∨ n.e < t) → ∀ Y, n.Height (t / T) Y → ∀ z F X E, n.Rows Y z F X E → n.MoreRows T t z F X E →
  0 < n.goal (1 + n.P) (n.p - n.s * (1 + n.P)) (-n.D) Y z F X E

/-! ### Signs -/

structure Signs (n : Num) : Prop where
  p0 : 0 < n.p
  q0 : 0 < n.q
  a0 : 0 < n.a
  s1 : 0 < 1 - n.s
  b0 : 0 < n.b
  rb : n.r < n.b
  sb : 1 - n.s < n.b
  B0 : 0 < n.B
  J0 : 0 < n.J
  bJ : n.b < n.J
  G0 : 0 < n.G
  k0 : 0 < n.k
  D0 : 0 < n.D
  ρs : n.a / n.s ≤ n.rho
  ρ0 : 0 < n.rho

theorem signs {n : Num} (R : n.Region) : Signs n := by
  have s1 : 0 < 1 - n.s := by linarith [R.sp, R.p1]
  have r1 := sub_pos.2 R.r1
  have h1 : 1 - n.s < (1 - n.s) / n.r := (lt_div_iff₀ R.r0).2 (by linarith [mul_pos s1 r1])
  have hq : 1 - n.s < n.q := by linarith [R.lev, R.D1]
  have q0 := s1.trans hq
  have p0 := R.s0.trans R.sp
  have rs := mul_pos R.r0 R.s0
  have a0 : 0 < n.a := sub_pos.2 R.sp
  have h2 := div_pos a0 R.s0
  refine ⟨p0, q0, a0, s1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by linarith [R.lev, R.q1], le_max_left _ _, h2.trans_le (le_max_left _ _)⟩ <;>
    simp only [Num.b, Num.B, Num.J, Num.G, Num.k]
  · linarith
  · linarith [mul_pos s1 r1]
  · linarith
  · linarith [R.e0]
  · linarith
  · linarith
  · linarith [mul_pos q0 r1, R.r0]
  · linarith [R.sp]

/-! ### Facts for the cap `4` -/

variable {n : Num}

theorem jj_nonneg (R : n.Region) : 0 < n.jj := by
  have N := signs R
  have h : 0 < n.j0 := div_pos N.s1 (add_pos one_pos (div_pos (mul_pos (mul_pos (sub_pos.2 R.p1) N.B0) N.J0) (mul_pos (mul_pos N.a0 N.G0) R.e0)))
  unfold Num.jj
  split_ifs
  exacts [h, h.trans_le (le_max_left _ _)]

theorem le_rho_mul (R : n.Region) : n.a ≤ n.rho * n.s := (div_le_iff₀ R.s0).1 (signs R).ρs

/-! ### The numbers of a solid -/

variable {x : Fin 7 → ℝ³} {L : Letters}

/-- The six numbers of a solid. -/
noncomputable def nums (L : Letters) : Num := ⟨L.p, L.q, L.r, L.s, L.gee, L.dlt⟩

theorem nums_b (L : Letters) : (nums L).b = L.c := by simp only [nums, Num.b, Letters.c]; ring
theorem nums_B (S : Shape L) : (nums L).B = L.mu := by unfold Num.B; rw [nums_b, mu_gee S]; rfl
theorem nums_P (S : Shape L) : (nums L).P = L.lam := by rw [lam_eq S]; rfl

/-- `e₃ = 1 - 1 / d₃`. -/
noncomputable def e3 (L : Letters) : ℝ := 1 - 1 / L.d3

theorem tau_e3 (L : Letters) : L.tau = (1 - e3 L) * L.t := by unfold Letters.tau e3; ring

/-- `t / (d₁ d₃)` times `1 + b₃₂ - d₁ - d₃`. -/
noncomputable def wd (L : Letters) : ℝ := wide L.t L.k (1 - L.dlt) (e3 L)
/-- The factor of `LL` and `ML`. -/
noncomputable def gap (L : Letters) : ℝ := L.k * L.dlt - L.p * L.tau - L.s * wd L
/-- The slope of the excess in `y`. -/
noncomputable def sl (L : Letters) : ℝ := L.k * (1 - L.p) + L.p * (e3 L * L.t)

section numbers

theorem e3_mem (S : Shape L) : 0 < e3 L ∧ e3 L < 1 :=
  ⟨sub_pos.2 ((div_lt_one S.pos.d3).2 S.d3), sub_lt_self _ (one_div_pos.2 S.pos.d3)⟩

theorem wd_pos (M : Model x L) (S : Shape L) (h : Inner L) : 0 < wd L := wide_pos (TricappedTwoOutlineRows.data M S).1 (near S h)

theorem gap_pos (M : Model x L) (S : Shape L) (h : Inner L) : 0 < gap L := by
  have T := S.ratios
  obtain ⟨e0, e1⟩ := e3_mem S
  have s1 : 0 < 1 - L.s := sub_pos.2 (T.sp.trans T.p1)
  have D0 := dlt_pos S
  have h1 := mul_pos s1 (wd_pos M S h)
  have h2 := mul_pos T.t0 (add_pos (mul_pos (sub_pos.2 T.p1) (sub_pos.2 e1)) (mul_pos s1 (mul_pos e0 D0)))
  have h3 := mul_pos (mul_pos T.s0 D0) (mul_pos e0 T.t0)
  refine (add_pos (add_pos h1 h2) h3).trans_eq ?_
  unfold gap
  rw [tau_e3]
  unfold wd wide
  ring

theorem sl_pos (S : Shape L) : 0 < sl L :=
  add_pos (mul_pos (div_pos S.pos.b32 S.pos.b31) (sub_pos.2 S.ratios.p1)) (mul_pos (S.ratios.s0.trans S.ratios.sp) (mul_pos (e3_mem S).1 S.ratios.t0))

/-- `gap = a wd + D sl`. -/
theorem gap_eq (L : Letters) : gap L = (L.p - L.s) * wd L + L.dlt * sl L := by
  unfold gap sl
  rw [tau_e3]
  unfold wd wide
  ring

/-- **The view with parallel sides**: `Y = b + y` is `gap / sl`. -/
theorem view_eq (S : Shape L) {c : ℝ} (h : excess L c = 0) : (L.c + (c - L.b23) / L.b21) * sl L = gap L := by
  have P := S.pos
  have e := excess_add S L.b23 (c - L.b23)
  rw [show L.b23 + (c - L.b23) = c by ring, h, TricappedShapeInequality.excess_eq S] at e
  obtain ⟨y, hy⟩ : ∃ y, y = (c - L.b23) / L.b21 := ⟨_, rfl⟩
  have e1 : c - L.b23 = y * L.b21 := by rw [hy, div_mul_cancel₀ _ P.b21.ne']
  have e2 : L.b32 * (L.d1 - L.b12) + (L.d3 - 1) * L.b12 = L.b31 * L.d1 * sl L := by
    have := P.d1.ne'
    have := P.d3.ne'
    have := P.b31.ne'
    unfold sl Letters.k Letters.p e3 Letters.t
    field_simp
  rw [e2, e1] at e
  rw [← hy]
  have n0 : L.b31 * L.b21 * L.d1 ≠ 0 := (mul_pos (mul_pos P.b31 P.b21) P.d1).ne'
  refine mul_left_cancel₀ n0 ?_
  have e3' : gap L = L.c * sl L + (L.p - L.s) * (L.k * L.r - L.t) + (L.p * (1 - L.r) - (1 - L.dlt)) * (L.k * (1 - L.s) + L.s * (L.t - L.tau)) := by
    unfold gap sl
    rw [tau_e3]
    unfold wd wide Letters.c
    ring
  rw [e3']
  linear_combination -e

/-- The bound for a quotient of linear functions of `v` between `0` and `h`. -/
theorem quotient_le {D h p v : ℝ} (h0 : 0 < h) (p0 : 0 < p) (p1 : p < 1) (v0 : 0 ≤ v) (vh : v ≤ h) :
    D - h + (1 - D) * v ≤ max ((D - h) / (1 - p)) (D * (1 - h) / (1 - p + p * h)) * (1 - p + p * v) := by
  have q := sub_pos.2 p1
  have q' : 0 < 1 - p + p * h := add_pos q (mul_pos p0 h0)
  have k1 := (div_le_iff₀ q).1 (le_max_left ((D - h) / (1 - p)) (D * (1 - h) / (1 - p + p * h)))
  have k2 := (div_le_iff₀ q').1 (le_max_right ((D - h) / (1 - p)) (D * (1 - h) / (1 - p + p * h)))
  generalize max ((D - h) / (1 - p)) (D * (1 - h) / (1 - p + p * h)) = m at *
  refine le_of_mul_le_mul_left ?_ h0
  linarith [mul_le_mul_of_nonneg_left k1 (sub_nonneg.2 vh), mul_le_mul_of_nonneg_left k2 v0]

theorem height (M : Model x L) (S : Shape L) (h : Inner L) {Y : ℝ} (bY : L.c < Y) (hY : Y * sl L = gap L) : (nums L).Height (L.t / L.k) Y := by
  have T := S.ratios
  have k0 : 0 < L.k := div_pos S.pos.b32 S.pos.b31
  have a0 : 0 < L.p - L.s := sub_pos.2 T.sp
  obtain ⟨e0, e1⟩ := e3_mem S
  have g := gap_eq L
  have s0 := sl_pos S
  have w0 := wd_pos M S h
  have h1 : (Y - L.dlt) * sl L = (L.p - L.s) * wd L := by linear_combination hY + g
  refine ⟨by rw [nums_b]; exact bY, sub_pos.1 (pos_of_mul_pos_left (h1 ▸ mul_pos a0 w0 : 0 < (Y - L.dlt) * sl L) s0.le), ?_⟩
  simp only [nums, Num.a]
  have η0 : 0 < L.t / L.k := div_pos T.t0 k0
  have et : L.t = L.k * (L.t / L.k) := by field_simp
  have k := quotient_le (D := L.dlt) η0 (T.s0.trans T.sp) T.p1 (mul_pos e0 η0).le (mul_le_of_le_one_left η0.le e1.le)
  generalize max (_ : ℝ) _ = m at *
  rw [← sub_le_iff_le_add']
  refine le_of_mul_le_mul_right ?_ s0
  rw [h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ a0.le
  have e2 : wd L = L.k * (L.dlt - L.t / L.k + (1 - L.dlt) * (e3 L * (L.t / L.k))) := by
    unfold wd wide; field_simp; ring
  have e3' : sl L = L.k * (1 - L.p + L.p * (e3 L * (L.t / L.k))) := by
    unfold sl; field_simp
  rw [e2, e3']
  linarith [mul_le_mul_of_nonneg_left k k0.le]

/-- The region for a smaller bound `h`. -/
theorem Num.Height.mono {n : Num} (R : n.Region) {h h' Y : ℝ} (h0 : 0 < h) (hh : h ≤ h') (H : n.Height h' Y) : n.Height h Y := by
  have N := signs R
  have q := sub_pos.2 R.p1
  have q' : 0 < 1 - n.p + n.p * h := add_pos q (mul_pos N.p0 h0)
  have q'' : 1 - n.p + n.p * h ≤ 1 - n.p + n.p * h' := by linarith [mul_le_mul_of_nonneg_left hh N.p0.le]
  refine ⟨H.bY, H.DY, H.top.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le_max ?_ ?_) N.a0.le))⟩
  · exact div_le_div_of_nonneg_right (by linarith) q.le
  · rw [div_le_div_iff₀ (q'.trans_le q'') q']
    have h1 := mul_nonneg N.D0.le (sub_nonneg.2 hh)
    linarith

theorem third (S : Shape L) (lev : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31) : (nums L).Third L.k L.t := by
  have T := S.ratios
  refine ⟨by simp only [nums]; linarith [T.st], T.tq, ?_, gap_of_level S lev⟩
  simp only [nums]
  linarith [TricappedShapeInequality.t_lt S]

theorem region (S : Shape L) (d1 : 1 < L.d1) (d2 : 1 < L.d2) (lev : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31)
    (low : L.d2 ≤ L.b12 * (L.b21 + L.b23 - L.d2)) : (nums L).Region := by
  have T := S.ratios
  have P := S.pos
  have r0 := TricappedShapeInequality.r_pos S
  refine ⟨T.s0, T.sp, T.p1, T.q1, r0, T.r1, TricappedShapeInequality.gee_pos S, div_lt_self T.s0 d2, (div_lt_one P.d1).2 d1, ?_, ?_⟩
  · simp only [nums, Num.b]
    refine le_of_mul_le_mul_left ?_ (mul_pos P.d1 P.b21)
    have e1 : L.d1 * L.b21 * (L.s * L.dlt) = L.d2 := by
      have := P.d1.ne'
      have := P.b21.ne'
      unfold Letters.s Letters.dlt; field_simp
    have e2 : L.d1 * L.b21 * (L.p * (1 - L.s + L.r * L.s)) = L.b12 * (L.b21 + L.b23 - L.d2) := by
      have := P.d1.ne'
      have := P.b21.ne'
      have := P.d2.ne'
      unfold Letters.s Letters.p Letters.r; field_simp; ring
    rw [e1, e2]; exact low
  · simp only [nums]
    have h1 : (1 - L.s) / L.r < L.k := (div_lt_iff₀ r0).2 (by linarith [T.st, TricappedShapeInequality.t_lt S])
    linarith [gap_of_level S lev]

theorem m0_le {n : Num} (R : n.Region) {T t : ℝ} (H : n.Third T t) : 0 < n.m0 ∧ n.m0 ≤ t / T := by
  have N := signs R
  have t0 : 0 < t := N.s1.trans_le H.st
  have T0 : 0 < T := pos_of_mul_pos_right (t0.trans H.tT) R.r0.le
  have d : T ≤ n.D - 1 + n.q := by linarith [H.TD]
  exact ⟨div_pos N.s1 (T0.trans_le d), (div_le_div_iff₀ (T0.trans_le d) T0).2 (mul_le_mul H.st d T0.le t0.le)⟩

end numbers

/-! ### The rows of a solid -/

/-- The four numbers of the metric, without division. -/
structure Coord (L : Letters) (z F X E : ℝ) : Prop where
  W0 : 0 < L.g33
  g23 : L.g23 = L.g33 * (1 - F)
  g13 : L.g13 = L.g33 * (1 + z - L.s * F)
  g12 : L.g12 = L.s * L.g22 - L.s * L.r * (L.g33 * (1 - F)) + L.g33 * (L.c + z - X)
  g11 : L.g11 = L.s * (L.s * L.g22 - L.s * L.r * (L.g33 * (1 - F)) + L.g33 * (L.c + z - X)) - L.s * L.r * (L.g33 * (1 + z - L.s * F)) +
    L.g33 * (E + L.c + z - L.s * X)

theorem coord (W0 : 0 < L.g33) : Coord L (L.dot vw L.vn / L.g33) (L.dot vw vy / L.g33) (L.dot L.uM vy / L.g33) (L.dot L.uM L.vn / L.g33) := by
  have c := W0.ne'
  constructor
  · exact W0
  all_goals
    simp only [Letters.dot, vw, vy, Letters.vn, Letters.uM, Letters.c]
    field_simp
    ring

section rows

variable {z F X E Y : ℝ}

/-- To prove a row: multiply by `w·w` and a positive factor. -/
theorem row_of {a b W : ℝ} (h : 0 ≤ b) (W0 : 0 < W) (e : b = a * W) : 0 ≤ a := nonneg_of_mul_nonneg_left (e ▸ h) W0

theorem ka_gap {D Y a w σ g : ℝ} (Y0 : Y ≠ 0) (h : Y * σ = g) (k : g = a * w + D * σ) : (1 - D / Y) * g = a * w := by
  have e : D / Y * g = D * σ := by rw [← h]; field_simp
  rw [sub_mul, e, k]; ring

theorem rows (M : Model x L) (S : Shape L) (d2 : 1 < L.d2) (hN : ¬ IsLocallyRupert (univ.image x)) (h : Inner L) (K : Coord L z F X E)
    (Y0 : 0 < Y) (hY : Y * sl L = gap L) : (nums L).Rows Y z F X E := by
  have O := TricappedShapeInequality.outlines M S hN
  have C := capRows M S hN
  have W0 := K.W0
  have g0 := gap_pos M S h
  have gW := mul_pos g0 W0
  have a0 : 0 < L.p - L.s := sub_pos.2 S.ratios.sp
  have s0 := S.ratios.s0
  have J0 : 0 < L.r * L.s + L.q := add_pos (mul_pos (TricappedShapeInequality.r_pos S) s0) (S.ratios.t0.trans S.ratios.tq)
  have ek : (nums L).ka Y * gap L = (L.p - L.s) * wd L := ka_gap Y0.ne' hY (gap_eq L)
  simp only [nums] at ek
  have lb := level_row M S hN h
  change wd L * (L.g11 - L.g13) ≤ (L.k * L.dlt - L.p * L.tau) * (L.g12 - L.g13) at lb
  have eg : L.k * L.dlt - L.p * L.tau = gap L + L.s * wd L := by unfold gap; ring
  rw [eg] at lb
  have t1 := mul_nonneg a0.le (sub_nonneg.2 lb)
  have t2 := mul_nonneg (mul_pos s0 g0).le O.Lwm
  have t3 := mul_nonneg (mul_pos s0 g0).le (edge_row M S d2 hN h)
  have ten := cap_product_le_max M S hN
  have er : (nums L).rho = max ((L.p - L.s) / L.s) ((L.p - L.s) * L.lam / (L.p - L.s + L.s * L.dlt + L.p * L.gee)) := by
    rw [lam_eq S]; rfl
  rw [← er] at ten
  refine ⟨row_of O.Aw W0 ?_, row_of C.wwm.le W0 ?_, row_of O.X0 W0 ?_, row_of O.E0 W0 ?_, row_of O.Mwl W0 ?_, row_of O.Awm W0 ?_, row_of O.wwl W0 ?_,
    row_of (sub_nonneg.2 ten) W0 ?_, row_of O.VM W0 ?_, row_of (add_nonneg O.VL (mul_nonneg J0.le O.Lwm)) W0 ?_,
    row_of (add_nonneg t1 t2) gW ?_, row_of (add_nonneg t1 t3) gW ?_⟩
  all_goals simp only [Letters.dot, vw, vy, Letters.vn, Letters.uM, Letters.uL, ridge, nums, Num.a, Num.b, Num.B, Num.J, Num.G, Num.P, Num.k, Num.Q,
      K.g11, K.g12, K.g13,
      K.g23, Letters.c]
  rotate_left 10
  · linear_combination (L.g33 * (L.s * (1 - L.s + L.r * L.s) * F - L.s * X + E + L.s * (1 - L.r) * z)) * ek
  · linear_combination (L.g33 * (L.s * (1 - L.s + L.r * L.s) * F - L.s * X + E + L.s * (1 - L.r) * z)) * ek
  all_goals ring

theorem moreRows (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) (lev : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31)
    (K : Coord L z F X E) : (nums L).MoreRows L.k L.t z F X E := by
  have R := rows30 M hN
  have T := S.ratios
  have W0 := K.W0
  have O := TricappedShapeInequality.outlines M S hN
  have G := TricappedLowerBoundAtOneView.signs S lev
  have r0 := TricappedShapeInequality.r_pos S
  have Wp : 0 ≤ L.dot L.uW (1, -L.p, -(1 - L.p)) := (quadW S R T.sp.le le_rfl).2.1
  constructor
  · refine row_of (add_nonneg (add_nonneg O.VL (mul_nonneg r0.le Wp)) (mul_nonneg G.I0 O.Lwm)) W0 ?_
    simp only [Letters.dot, vw, vy, Letters.uW, Letters.uL, ridge, nums, Num.G, K.g11, K.g12, K.g13, K.g23, Letters.c]
    ring
  · intro kp
    have e2 : L.gee / L.s = 1 / L.d2 := by
      have := T.s0.ne'
      have := S.pos.d2.ne'
      unfold Letters.gee; field_simp
    have e2' : (1 - 1 / L.d2) * L.s = L.s - L.gee := by unfold Letters.gee; ring
    have kp' : 0 < (1 - 1 / L.d2) * L.s + L.q - 1 := by rw [e2']; exact kp
    have s1 : 0 < 1 - L.s := sub_pos.2 (T.sp.trans T.p1)
    have k0 : 0 < L.k := div_pos S.pos.b32 S.pos.b31
    have h1 := mul_nonneg kp.le (TricappedLowerBoundAtOneView.cap_four_edge_row S R)
    have h2 := mul_nonneg (mul_pos s1 (add_pos T.s0 k0)).le (hub_row M S hN kp')
    refine row_of (add_nonneg h1 h2) W0 ?_
    simp only [Letters.dot, Letters.uW, nums, Num.J, K.g11, K.g12, K.g13, K.g23, Letters.c, e2]
    rw [← e2'] at *
    ring

/-- The row `second_row` in the four numbers. -/
theorem second (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) (K : Coord L z F X E) :
    0 ≤ (1 - L.p) * L.tau - (L.t - L.tau) * ((L.p - L.s) * F + z) := by
  refine row_of (TricappedShapeInequality.outlines M S hN).second K.W0 ?_
  simp only [Letters.dot, vw, K.g11, K.g12, K.g13, K.g23]
  ring

end rows

/-! ### The comparisons -/

section comparisons

variable {z F X E Y : ℝ}

theorem goal_five (S : Shape L) (K : Coord L z F X E) (y : ℝ) : L.lam * L.dot L.uM (view L y) - L.mu * L.dot L.uL (view L y) =
    L.g33 * (nums L).goal ((nums L).P + (nums L).B) ((nums L).a * (nums L).B) ((nums L).k * (nums L).e - (nums L).b * (nums L).D) (L.c + y) z F X E :=
        by
  rw [lam_eq S, mu_gee S]
  simp only [Num.goal, Letters.dot, TricappedOrdersAtOneView.view, Letters.uM, Letters.uL, nums, Num.P, Num.B, Num.a, Num.k, Num.b, Letters.E, K.g11,
      K.g12, K.g13, K.g23, Letters.c]
  ring

theorem goal_two (S : Shape L) (K : Coord L z F X E) (y : ℝ) : L.dot L.uM (view L y) - L.mu * L.dot (0, 1, 0) (view L y) =
    L.g33 * (nums L).goal 1 (nums L).B (nums L).e (L.c + y) z F X E := by
  rw [mu_gee S]
  simp only [Num.goal, Letters.dot, TricappedOrdersAtOneView.view, Letters.uM, nums, Num.B, Num.b, K.g11, K.g12, K.g13, K.g23, Letters.c]
  ring

theorem goal_four (S : Shape L) (K : Coord L z F X E) (y : ℝ) : L.om * L.dot L.uM (view L y) - L.mu * L.dot L.uW (view L y) =
    L.g33 * (nums L).goal (L.K + L.tau - (nums L).B) ((nums L).B * (L.s + L.k)) (L.K * L.gee - (nums L).b * L.tau) (L.c + y) z F X E := by
  rw [om_tau S, mu_gee S]
  simp only [Num.goal, Letters.dot, TricappedOrdersAtOneView.view, Letters.uM, Letters.uW, nums, Num.B, Num.b, Letters.K, K.g11, K.g12, K.g13, K.g23,
      Letters.c]
  ring

theorem goal_one (S : Shape L) (K : Coord L z F X E) (y : ℝ) : L.lam * L.dot (1, 0, 0) (view L y) - L.dot L.uL (view L y) =
    L.g33 * (nums L).goal (1 + (nums L).P) ((nums L).p - (nums L).s * (1 + (nums L).P)) (-(nums L).D) (L.c + y) z F X E := by
  rw [lam_eq S]
  simp only [Num.goal, Letters.dot, TricappedOrdersAtOneView.view, Letters.uL, nums, Num.P, Num.k, Num.b, Letters.E, K.g11, K.g12, K.g13, K.g23,
      Letters.c]
  ring

/-- **The third comparison after the second one.** -/
theorem goal_four_split {n : Num} (r0 : n.r ≠ 0) (T t j : ℝ) : n.goal (1 + T - t + j - n.B) (n.B * (n.s + T)) ((1 + T - t) * n.e - n.b * j) Y z F X E
    =
    (1 + T - t - n.b / n.r) * n.goal 1 n.B n.e Y z F X E + n.B * (n.s + t - 1) * (X + (Y - n.b) * F) + n.goalW j Y z F X E := by
  unfold Num.goalW Num.goal
  field_simp; ring

/-- The rows `X ≥ 0`, `c1`, `E'`, `z ≥ 0` and `second_row` give a lower bound for `t / d₃`. -/
theorem j0_le {n : Num} (R : n.Region) {t j : ℝ} (st : 1 - n.s ≤ t) (H : n.Rows Y z F X E)
    (h : 0 ≤ (1 - n.p) * j - (t - j) * (n.a * F + z)) : n.j0 ≤ j := by
  have N := signs R
  have g := mul_pos (mul_pos N.a0 N.G0) R.e0
  have b0 := mul_pos N.B0 N.J0
  have h0 : 0 < 1 + (1 - n.p) * n.B * n.J / (n.a * n.G * n.e) :=
    add_pos one_pos (div_pos (mul_pos (mul_pos (sub_pos.2 R.p1) N.B0) N.J0) g)
  rcases le_or_gt t j with tj | tj
  · refine (div_le_self N.s1.le ?_).trans (st.trans tj)
    linarith [div_pos (mul_pos (mul_pos (sub_pos.2 R.p1) N.B0) N.J0) g]
  have k1 : n.a * n.G * n.e ≤ n.B * n.J * (n.a * F + z) := by
    have c1 := mul_nonneg (mul_pos N.a0 R.r0).le H.c1
    have c2 := mul_nonneg N.a0.le H.E'
    have c3 := mul_nonneg (mul_pos N.a0 N.q0).le H.X0
    have sB : n.a < n.B := by
      have e : n.B = n.b + n.e := rfl
      have e' : n.a = n.p - n.s := rfl
      linarith [N.sb, R.e0, R.p1]
    have c4 : 0 ≤ n.B * n.J - n.a * (n.G - n.B * n.r) := by
      have e : n.B * n.J - n.a * (n.G - n.B * n.r) = n.J * (n.B - n.a) + n.a * n.r * n.J + n.a * n.r * n.e := by
        unfold Num.B Num.G Num.J Num.b; ring
      rw [e]
      have := mul_pos N.J0 (sub_pos.2 sB)
      have := mul_pos (mul_pos N.a0 R.r0) N.J0
      have := mul_pos (mul_pos N.a0 R.r0) R.e0
      linarith
    have c5 := mul_nonneg c4 H.z0
    have e : n.J = n.r * n.s + n.q := rfl
    have e' : n.a * n.J * X = n.a * (n.r * n.s + n.q) * X := by rw [e]
    linarith
  have k2 : (t - j) * (n.a * n.G * n.e) ≤ (1 - n.p) * n.B * n.J * j := by
    have := mul_le_mul_of_nonneg_left k1 (sub_pos.2 tj).le
    have := mul_nonneg b0.le h
    linarith
  unfold Num.j0
  rw [div_le_iff₀ h0]
  have k3 : t - j ≤ (1 - n.p) * n.B * n.J * j / (n.a * n.G * n.e) := (le_div_iff₀ g).2 k2
  have e : j * (1 + (1 - n.p) * n.B * n.J / (n.a * n.G * n.e)) = j + (1 - n.p) * n.B * n.J * j / (n.a * n.G * n.e) := by ring
  rw [e]; linarith

theorem goalW_mono {n : Num} (R : n.Region) {j j' : ℝ} (h : j ≤ j') (hY : n.b ≤ Y) (H : n.Rows Y z F X E) : n.goalW j Y z F X E ≤ n.goalW j' Y z F X E
    := by
  have b0 := (signs R).b0
  have k := mul_nonneg (sub_nonneg.2 h) (add_nonneg (add_nonneg H.E0 (mul_nonneg (sub_nonneg.2 hY) H.z0))
    (mul_nonneg b0.le (add_nonneg (b0.le.trans hY) H.z0)))
  rw [← sub_nonneg]
  refine k.trans_eq ?_
  unfold Num.goalW Num.goal; ring

end comparisons

/-! ### The theorem -/

/-- In a solid that is not locally Rupert, `s / d₂ ≤ t / d₃` or `s / d₂ ≤ p + q - 1`. -/
theorem chord (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) : L.gee ≤ L.tau ∨ L.gee ≤ L.E := by
  by_contra h
  rw [not_or, not_le, not_le] at h
  exact hN (higherFirstChord M S.d1 S.d2 S.d3 S.h12 S.h13 S.h23 h.1 (Or.inr h.2))

/-- In a solid that is not locally Rupert, `d₁ b₃₂ ≤ (1 + b₁₃ - d₁) b₃₁` if `1 < d₁`. -/
theorem level_le (M : Model x L) (S : Shape L) (d1 : 1 < L.d1) (hN : ¬ IsLocallyRupert (univ.image x)) :
    L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31 := by
  by_contra k
  refine hN (tricappedWithSteepCapIsLocallyRupert x _ _ _ _ _ _ _ _ _ M.solid M.k1 M.k2 M.k3 S.h12 S.h13 S.h23 d1 S.d2 S.d3.le ?_)
  linarith [not_le.1 k]

/-- The excess is zero if the sides are parallel. -/
theorem excess_of_parallel (M : Model x L) {c : ℝ} (h : det3 (U x L.b21 (-L.d2) c) (x 3 - x 5) (x 1 - x 4) = 0) : excess L c = 0 := by
  obtain ⟨v, v0, dist⟩ := SeparatedHeights.distances M
  obtain ⟨e1, -, -, e4, -⟩ := dist L.b21 (-L.d2) c
  have sub : det3 (U x L.b21 (-L.d2) c) (x 3 - x 5) (x 1 - x 4) =
      det3 (U x L.b21 (-L.d2) c) (x 3 - x 5) (x 1 - x 5) - det3 (U x L.b21 (-L.d2) c) (x 3 - x 5) (x 4 - x 5) := by
    simp only [det3, PiLp.sub_apply]; ring
  have k : v * v * (L.fW L.b21 (-L.d2) c - L.fl L.b21 (-L.d2) c) = 0 := by
    rw [sub] at h
    linear_combination v * e1 - v * e4 - v * h
  unfold excess
  rw [(mul_eq_zero.1 k).resolve_left (mul_self_pos.2 v0).ne', mul_zero]

/-- **The solid is locally Rupert** in the case `Inner`, if the four statements about real numbers are true. -/
theorem isLocallyRupert_of_inner (h5 : CapFive) (h2 : CornerTwo) (h4 : CapFour) (h1 : CornerOne) (M : Model x L) (S : Shape L) (d1 : 1 < L.d1)
    (d2 : 1 < L.d2) (I : Inner L) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have P := S.pos
  have T := S.ratios
  have lev := level_le M S d1 hN
  have low : L.d2 ≤ L.b12 * (L.b21 + L.b23 - L.d2) := by
    by_contra k
    exact hN (tricappedWithACapBelowASlopeIsLocallyRupert x _ _ _ _ _ _ _ _ _ M.solid M.k1 M.k2 M.k3 S.d1 S.d2 S.d3.le S.h12 S.h13 S.h23 (not_le.1 k))
  obtain ⟨c, hc, -, par, wrong⟩ | ⟨-, fl, -⟩ := exists_wrong_comparison M S d2 hN
  swap
  · exact absurd I (not_lt.2 fl)
  have R := region S d1 d2 lev low
  have N := signs R
  have H3 := third S lev
  have hv := view_eq S (excess_of_parallel M par)
  have y0 : 0 < (c - L.b23) / L.b21 := div_pos (sub_pos.2 hc) P.b21
  have hw : ∀ i, L.h L.b21 (-L.d2) c i = L.b21 * L.h 1 (-L.s) (L.s * L.r + (c - L.b23) / L.b21) i := h_view S c
  generalize (c - L.b23) / L.b21 = y at *
  have bY : L.c < L.c + y := lt_add_of_pos_right _ y0
  have hb : (nums L).b ≤ L.c + y := by rw [nums_b]; exact bY.le
  have W0 : 0 < L.g33 := by
    have e : L.dot vw vw = L.g33 := by simp [Letters.dot, vw]
    exact e ▸ (capRows M S hN).ww
  have K := coord W0
  generalize L.dot vw L.vn / L.g33 = z at K
  generalize L.dot vw vy / L.g33 = F at K
  generalize L.dot L.uM vy / L.g33 = X at K
  generalize L.dot L.uM L.vn / L.g33 = E at K
  have H := height M S I bY hv
  obtain ⟨m0, mh⟩ := m0_le R H3
  have H' := H.mono R m0 mh
  have Y0 : 0 < L.c + y := (nums_b L ▸ N.b0).trans bY
  have A := rows M S d2 hN I K Y0 hv
  have A' := moreRows M S hN lev K
  obtain ⟨j0, jt⟩ := tau_le S
  have jt' := TricappedShapeInequality.tau_lt S
  have ch := chord M S hN
  have ch' : (nums L).e ≤ (nums L).k ∨ (nums L).e < L.t := ch.elim (fun h => Or.inr (h.trans_lt jt')) Or.inl
  have tb : L.t < L.c * L.dlt := by
    have k0 : 0 < L.k := div_pos P.b32 P.b31
    have h1 : L.r < L.c := nums_b L ▸ N.rb
    have h2 : L.k < L.dlt := by linarith [gap_of_level S lev, T.q1]
    have := TricappedShapeInequality.t_lt S
    have := mul_lt_mul'' h1 h2 (TricappedShapeInequality.r_pos S).le k0.le
    linarith
  -- the cap `5`
  have g5 : L.mu * L.dot L.uL (view L y) < L.lam * L.dot L.uM (view L y) := by
    rcases lt_or_ge (L.E * L.gee) (L.c * L.dlt) with h | h
    · exact TricappedHeightsAlongTheSecondCap.cap_five_lt_cap_six M S hN h y0.le
    · refine sub_pos.1 ?_
      rw [goal_five S K y]
      refine mul_pos W0 (h5 _ R ?_ (by rw [nums_b]; exact h) _ H' _ _ _ _ A)
      refine ch.resolve_left fun k => ?_
      have E1 : L.E < 1 := by unfold Letters.E; linarith [T.p1, T.q1]
      linarith [mul_lt_of_lt_one_left (TricappedShapeInequality.gee_pos S) E1]
  -- the corner `2`
  have G2 := h2 _ R _ _ H3 ch' _ H _ _ _ _ A A'
  have g2 : L.mu * L.dot (0, 1, 0) (view L y) < L.dot L.uM (view L y) := by
    refine sub_pos.1 ?_
    rw [goal_two S K y]
    exact mul_pos W0 G2
  -- the cap `4`
  have g4 : L.mu * L.dot L.uW (view L y) < L.om * L.dot L.uM (view L y) := by
    refine sub_pos.1 ?_
    rw [goal_four S K y]
    refine mul_pos W0 ?_
    have e := goal_four_split (n := nums L) (Y := L.c + y) (z := z) (F := F) (X := X) (E := E) R.r0.ne' L.k L.t L.tau
    have e' : (nums L).goal (L.K + L.tau - (nums L).B) ((nums L).B * (L.s + L.k)) (L.K * L.gee - (nums L).b * L.tau) (L.c + y) z F X E =
      (nums L).goal (1 + L.k - L.t + L.tau - (nums L).B) ((nums L).B * ((nums L).s + L.k)) ((1 + L.k - L.t) * (nums L).e - (nums L).b * L.tau)
        (L.c + y) z F X E := rfl
    rw [e', e]
    have jl : (nums L).jj ≤ L.tau := by
      have k := j0_le R H3.st A (second M S hN K)
      unfold Num.jj
      split_ifs with h
      · exact k
      · exact max_le k (ch.resolve_right h)
    have k1 : 0 ≤ 1 + L.k - L.t - (nums L).b / (nums L).r := by
      refine sub_nonneg.2 ((div_le_iff₀ R.r0).2 ?_)
      rw [nums_b, mul_comm]; exact TricappedShapeInequality.c_le S
    have k2 : 0 ≤ (nums L).B * ((nums L).s + L.t - 1) := mul_nonneg N.B0.le (by linarith [H3.st])
    have k3 : 0 ≤ X + (L.c + y - (nums L).b) * F := add_nonneg A.X0 (mul_nonneg (sub_nonneg.2 hb) A.F0)
    exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg k1 G2.le) (mul_nonneg k2 k3))
      ((h4 _ R _ H' _ _ _ _ A).trans_le (goalW_mono R jl hb A))
  -- the corner `1`
  have g1 : L.dot L.uL (view L y) < L.lam * L.dot (1, 0, 0) (view L y) := by
    rcases le_or_gt ((L.s * (L.p + L.q) - L.p) * (L.r + L.q - L.r * L.q)) (L.q * (L.c * L.dlt)) with h | h
    · exact TricappedHeightsAlongTheSecondCap.cap_five_lt_one M S hN h y0.le
    · refine sub_pos.1 ?_
      rw [goal_one S K y]
      exact mul_pos W0 (h1 _ R (by rw [nums_b]; exact h) _ _ H3 ch' _ H _ _ _ _ A A')
  rw [le_max_iff, le_max_iff] at wrong
  simp only [← not_lt, M.lt_iff, hw, mul_lt_mul_iff_right₀ P.b21, h_one, h_two, h_five P, h_six P, h_four P] at wrong
  rcases wrong with (w | w | w) | w <;> apply w
  · rw [div_lt_div_iff₀ P.lam P.mu, mul_comm, mul_comm (L.dot L.uM _)]; exact g5
  · rw [lt_div_iff₀ P.mu, mul_comm]; exact g2
  · rw [div_lt_div_iff₀ P.om P.mu, mul_comm, mul_comm (L.dot L.uM _)]; exact g4
  · rw [div_lt_iff₀ P.lam, mul_comm (L.dot (1, 0, 0) _)]; exact g1

/-- **Both cases together**: without `Inner`, the statement `ShapeInequality` about eight numbers is used. -/
theorem isLocallyRupert_of_statements (h0 : TricappedShapeInequality.ShapeInequality) (h5 : CapFive) (h2 : CornerTwo) (h4 : CapFour) (h1 : CornerOne)
    (M : Model x L) (S : Shape L) (d1 : 1 < L.d1) (d2 : 1 < L.d2) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  by_cases I : Inner L
  · exact hN (isLocallyRupert_of_inner h5 h2 h4 h1 M S d1 d2 I)
  · exact hN (TricappedShapeInequality.isLocallyRupert_of_shapeInequality h0 M S d2 (level_le M S d1 hN) (not_lt.1 I))

/-! ### Examples: the hypotheses can be satisfied

One choice of the numbers satisfies the hypotheses of all four statements. -/

/-- The six numbers of the example. -/
noncomputable def exNum : Num := ⟨19 / 20, 3 / 4, 3 / 5, 17 / 20, 3 / 5, 3 / 5⟩

theorem ex_rho : exNum.rho = 2 / 17 := by
  have h : exNum.a * exNum.P / (exNum.a + exNum.s * exNum.D + exNum.p * exNum.e) ≤ exNum.a / exNum.s := by
    norm_num [exNum, Num.a, Num.P, Num.k]
  unfold Num.rho
  rw [max_eq_left h]
  norm_num [exNum, Num.a]

example : exNum.Region ∧ exNum.e ≤ exNum.k ∧ exNum.b * exNum.D ≤ exNum.k * exNum.e ∧
    exNum.q * (exNum.b * exNum.D) < (exNum.s * (exNum.p + exNum.q) - exNum.p) * exNum.G ∧ exNum.Third (11 / 40) (3 / 20) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num [exNum, Num.b, Num.k, Num.G]

example : exNum.Height exNum.m0 (7 / 10) ∧ exNum.Height (3 / 20 / (11 / 40)) (7 / 10) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> norm_num [exNum, Num.a, Num.b, Num.m0]

example : exNum.Rows (7 / 10) 0 (7 / 10) (1 / 2) (7 / 20) ∧ exNum.MoreRows (11 / 40) (3 / 20) 0 (7 / 10) (1 / 2) (7 / 20) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [ex_rho]; norm_num [exNum, Num.a, Num.b, Num.k], ?_, ?_, ?_, ?_⟩, ⟨?_, fun _ => ?_⟩⟩ <;>
    norm_num [exNum, Num.a, Num.b, Num.B, Num.k, Num.P, Num.J, Num.G, Num.Q, Num.ka]
end MinimalityExtra.TricappedInnerShapeInequalities
