module

public import MinimalityExtra.TricappedInequalities.RowOfTheSecondEdge
public import MinimalityExtra.TricappedInequalities.CapRowsAtOneView
public import MinimalityExtra.TricappedSweepThroughTheBands

@[expose] public section

/-!
# The cap `6` above the cap `4`, in the direction from the hub to the cap `6`

Let `l`, `m`, `w` be the edges from the hub to the corners `1`, `2`, `3` of a tetrahedron with three caps. We look along `M = l - s m + r s w`, the
direction from the hub to the cap `6`, in the case that the cap `4` is not closer to the line `35` on the screen than the corner `1`. By
`exists_wrong_comparison` the solid is locally Rupert if the cap `6` is higher than the cap `4`.

This comparison depends on the metric only through `X = M·(w - m) / M·w` and `E = M·(l - s m - (1 - s) w) / M·w`, and it is linear in them. If the
solid is not locally Rupert, then `X` and `E` satisfy seven linear inequalities (`Num.Rows`, `rows`). Each is a combination of conditions on outlines
with coefficients that are not negative. So the metric is eliminated. What is left is `ShapeInequality`, a statement about eight real numbers.

`ShapeInequality` is proved in `ShapeInequalityProved`. Here it is a hypothesis of `cap_four_lt_cap_six` and of
`isLocallyRupert_of_shapeInequality`.
-/

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.TricappedShapeInequality

open Minimality.TricappedRows Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.TricappedViews
  TricappedOrdersAtOneView TricappedCapRowsAtOneView

/-! ### The statement about eight numbers -/

/-- The eight numbers: `p = b₁₂ / d₁`, `q = b₁₃ / d₁`, `r = b₂₃ / d₂`, `s = d₂ / b₂₁`, `e = s / d₂`, `j = t / d₃`, `D = 1 / d₁`, `t = d₃ / b₃₁`. -/
structure Num where
  (p q r s e j D t : ℝ)

namespace Num

variable (n : Num)

def a : ℝ := n.p - n.s
def b : ℝ := 1 - n.s + n.r * n.s
def B : ℝ := n.b + n.e
def k : ℝ := n.p + n.q - 1
def P : ℝ := n.k + n.D
def J : ℝ := n.r * n.s + n.q
def G : ℝ := n.r + n.q - n.r * n.q
def H : ℝ := n.a + n.s * n.D + n.p * n.e
noncomputable def rho : ℝ := max (n.a / n.s) (n.a * n.P / n.H)
/-- The factor of the row `KJ`. -/
noncomputable def kap : ℝ := n.a / (n.b - n.D) * n.B * (n.r * (1 - n.D) + n.q * (1 - n.r)) / n.H

/-- The region of the eight numbers. -/
structure Region : Prop where
  s0 : 0 < n.s
  sp : n.s < n.p
  p1 : n.p < 1
  q1 : n.q < 1
  r0 : 0 < n.r
  r1 : n.r < 1
  e0 : 0 < n.e
  es : n.e < n.s
  ek : n.e ≤ n.k
  st : 1 - n.s ≤ n.t
  lev : 1 - n.q + n.t / n.r ≤ n.D
  Dp : n.D < 1 - n.p * (1 - n.r)
  j0 : 0 < n.j
  jt : n.j < n.t
  je : n.j * (1 + n.r * n.s) ≤ (1 - n.t) * n.e

/-- The seven linear inequalities for `X` and `E`. -/
structure Rows (X E : ℝ) : Prop where
  c1 : 0 ≤ n.s * X - E
  ten : 0 ≤ (n.a - n.rho * n.s) * X + (1 + n.rho) * E - (n.k - n.rho)
  WA : 0 ≤ n.J * (n.s * n.B * (1 - n.r) + n.b * n.e) * X + n.b ^ 2 * n.r * E - n.b * n.e * n.G
  HA : 0 ≤ n.a * n.G * (n.b - n.s * n.B) + n.B * n.J * (n.s * (1 - n.p) * n.j / (n.t - n.j)) - n.a * n.b * n.J * X + n.a * n.b * n.r * E
  KJ : 0 ≤ n.kap * (1 - n.s * X + E) - (n.G - n.J * X + n.r * E)
  EL1 : 0 ≤ n.G * (n.k - n.s * n.P) + (n.s * n.J * n.P - n.a * n.G) * X - n.r * n.b * E
  WO : 0 ≤ n.s - n.b / n.r + n.b / (n.r * n.J) * (n.q - n.s * n.r * n.q / n.B) + n.s * n.b / (n.J * n.B) * (1 - n.s * X + E) -
    (n.s + n.b * (1 - n.r) * n.s / (n.r * (n.r * n.s + n.t)) - n.s * n.q * n.b / (n.r * n.J * n.B)) * (1 - X)

noncomputable def F1 (X E : ℝ) : ℝ := (n.b / n.r + n.j - n.B) * E + n.B * n.b / n.r * X - n.b * (n.e / n.r - n.j)
def F2 (X E : ℝ) : ℝ := E + n.B * X - n.e

end Num

/-- **The statement about eight numbers.** The seven inequalities for `X, E ≥ 0` imply two others. This is the only part of the comparison that is not
proved here. -/
def ShapeInequality : Prop :=
  ∀ n : Num, n.Region → ∀ X E : ℝ, 0 ≤ X → 0 ≤ E → n.Rows X E → 0 < n.F1 X E ∧ 0 < n.F2 X E

variable {x : Fin 7 → ℝ³} {L : Letters}

/-- The eight numbers of a solid. -/
noncomputable def nums (L : Letters) : Num := ⟨L.p, L.q, L.r, L.s, L.gee, L.tau, L.dlt, L.t⟩

/-! ### Signs of the numbers -/

theorem r_pos (S : Shape L) : 0 < L.r := S.ratios.h0.trans S.ratios.hr

theorem k_pos (S : Shape L) : 0 < L.k := div_pos S.pos.b32 S.pos.b31

theorem t_lt (S : Shape L) : L.t < L.k * L.r := by
  rw [← S.ratios.hk]; exact mul_lt_mul_of_pos_left S.ratios.hr (k_pos S)

theorem gee_pos (S : Shape L) : 0 < L.gee := div_pos S.ratios.s0 S.pos.d2

theorem tau_lt (S : Shape L) : L.tau < L.t := div_lt_self S.ratios.t0 S.d3

theorem c_pos (S : Shape L) : 0 < L.c := by
  unfold Letters.c; linarith [mul_pos S.ratios.s0 (r_pos S), S.ratios.sp, S.ratios.p1]

/-- `c ≤ r (1 + k - t)`. -/
theorem c_le (S : Shape L) : L.c ≤ L.r * L.K := by
  have h := mul_nonneg (sub_nonneg.2 S.ratios.r1.le) (show 0 ≤ L.s + L.t - 1 by linarith [S.ratios.st])
  unfold Letters.c Letters.K
  linarith [t_lt S]

/-- The difference of the distances of the cap `4` and the corner `1` from the line `35`, in the ratios. -/
theorem excess_eq (S : Shape L) : excess L L.b23 = L.b31 * L.b21 * L.d1 *
    (-((L.p - L.s) * (L.k * L.r - L.t)) - (L.p * (1 - L.r) - (1 - L.dlt)) * (L.k * (1 - L.s) + L.s * (L.t - L.tau))) := by
  have P := S.pos
  have D := (zero_lt_one.trans S.D3).ne'
  have := P.d1.ne'
  have := P.d2.ne'
  have := P.d3.ne'
  have := P.b21.ne'
  have := P.b31.ne'
  unfold excess Letters.fW
  rw [mul_sub, mul_div_cancel₀ _ D]
  unfold Letters.fl Letters.fm Letters.fH Letters.D3 Letters.p Letters.s Letters.k Letters.r Letters.tau Letters.dlt Letters.t
  field_simp
  ring

/-- `p (1 - r) < 1 - 1 / d₁`, if the cap `4` is not closer to the line `35` than the corner `1`. -/
theorem dlt_lt (S : Shape L) (fl : L.fl L.b21 (-L.d2) L.b23 ≤ L.fW L.b21 (-L.d2) L.b23) : L.dlt < 1 - L.p * (1 - L.r) := by
  have P := S.pos
  have T := S.ratios
  have h : 0 ≤ excess L L.b23 := mul_nonneg (zero_lt_one.trans S.D3).le (sub_nonneg.2 fl)
  rw [excess_eq S] at h
  have h1 := nonneg_of_mul_nonneg_right h (mul_pos (mul_pos P.b31 P.b21) P.d1)
  have h2 := mul_pos (sub_pos.2 T.sp) (sub_pos.2 (t_lt S))
  have h3 : 0 < L.k * (1 - L.s) + L.s * (L.t - L.tau) :=
    add_pos (mul_pos (k_pos S) (sub_pos.2 (T.sp.trans T.p1))) (mul_pos T.s0 (sub_pos.2 (tau_lt S)))
  by_contra h4
  linarith [mul_nonneg (show 0 ≤ L.p * (1 - L.r) - (1 - L.dlt) by linarith) h3.le]

/-- `1 / d₁ < c`, if the cap `4` is not closer to the line `35` than the corner `1`. -/
theorem dlt_lt_c (S : Shape L) (fl : L.fl L.b21 (-L.d2) L.b23 ≤ L.fW L.b21 (-L.d2) L.b23) : L.dlt < L.c := by
  have P := S.pos
  refine lt_of_mul_lt_mul_left ?_ (mul_pos P.d1 P.b21).le
  have e1 : L.d1 * L.b21 * L.c = L.d1 * (L.b21 - L.d2 + L.b23) := by
    unfold Letters.c Letters.s Letters.r
    have := P.d2.ne'
    have := P.b21.ne'
    field_simp
  have e2 : L.d1 * L.b21 * L.dlt = L.b21 := by linear_combination L.b21 * d1_dlt S
  rw [e1, e2]; exact level_lt_of_distances S fl

/-- The signs of the numbers in the coefficients. -/
structure Signs (n : Num) : Prop where
  s0 : 0 < n.s
  s1 : 0 < 1 - n.s
  a0 : 0 < n.a
  p1 : 0 < 1 - n.p
  p0 : 0 < n.p
  r0 : 0 < n.r
  r1 : 0 < 1 - n.r
  b0 : 0 < n.b
  B0 : 0 < n.B
  J0 : 0 < n.J
  H0 : 0 < n.H
  t0 : 0 < n.t
  tj : 0 < n.t - n.j
  P0 : 0 < n.P
  th : 0 < n.b - n.D
  /-- `δ < 0`. -/
  de : 0 < 1 - n.D - n.p * (1 - n.r)
  sP : 0 < n.s * n.P - (1 - n.r) * n.a
  cc : 0 < (n.p + n.q) * (1 - n.s) - n.s * (n.D - n.r)

theorem signs (S : Shape L) (lev : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31)
    (fl : L.fl L.b21 (-L.d2) L.b23 ≤ L.fW L.b21 (-L.d2) L.b23) : Signs (nums L) := by
  have T := S.ratios
  have r0 := r_pos S
  have g := gap_of_level S lev
  have δ1 := dlt_le S
  have δ0 := dlt_pos S
  have e0 := gee_pos S
  have b0 := c_pos S
  have d1 := dlt_lt S fl
  have d2 := dlt_lt_c S fl
  have k0 := k_pos S
  have tk := t_lt S
  have a0 := sub_pos.2 T.sp
  have p0 := T.s0.trans T.sp
  have q0 := T.t0.trans T.tq
  have s1 : 0 < 1 - L.s := by linarith [T.sp, T.p1]
  have r1 := sub_pos.2 T.r1
  have rs := mul_pos r0 T.s0
  have tr : L.t < L.r := tk.trans_le (mul_le_of_le_one_left r0.le (by linarith [T.q1]))
  have eb : (nums L).b = L.c := by simp only [Num.b, nums, Letters.c]; ring
  have P1 : (nums L).a < (nums L).P := by simp only [Num.P, Num.k, Num.a, nums]; linarith [T.s0]
  refine ⟨T.s0, s1, a0, sub_pos.2 T.p1, p0, r0, r1, eb ▸ b0, ?_, add_pos rs q0, ?_, T.t0, sub_pos.2 (tau_lt S),
    lt_trans a0 P1, ?_, ?_, ?_, ?_⟩
  · unfold Num.B; rw [eb]; exact add_pos b0 e0
  · exact add_pos (add_pos a0 (mul_pos T.s0 δ0)) (mul_pos p0 e0)
  · rw [eb]; exact sub_pos.2 d2
  · simp only [nums]; linarith
  · have h1 : 1 - L.r < L.s := by linarith [T.st]
    exact sub_pos.2 ((mul_lt_mul_of_pos_right h1 a0).trans (mul_lt_mul_of_pos_left P1 T.s0))
  · simp only [nums]
    have h1 := mul_lt_mul_of_pos_left d1 T.s0
    have h2 := mul_pos q0 s1
    have h3 := mul_pos (mul_pos T.s0 r0) (sub_pos.2 T.p1)
    linarith

/-! ### The conditions on outlines -/

/-- The conditions on outlines. `V = r l + q m - r q w` is `ridge L`. -/
structure Outlines (L : Letters) : Prop where
  v0 : 0 < L.dot L.uM vw
  X0 : 0 ≤ L.dot L.uM vy
  E0 : 0 ≤ L.dot L.uM L.vn
  Mwl : 0 ≤ L.dot L.uM (-1, 0, 1)
  Aw : 0 ≤ L.dot vw L.vn
  Awm : 0 ≤ L.dot vy L.vn
  wwl : 0 ≤ L.dot vw (-1, 0, 1)
  Lwm : 0 ≤ L.dot L.uL vy
  VL : 0 ≤ L.dot L.uL (ridge L) - (L.p + L.q - 1 + L.dlt) * L.dot vw (ridge L)
  VM : 0 ≤ L.dot L.uM (ridge L) - (1 - L.s + L.r * L.s + L.gee) * L.dot vw (ridge L)
  Vw : 0 ≤ L.dot vw (ridge L)
  first : 0 ≤ L.dot (1, 0, 0) (1 - L.r, -(1 - L.dlt), L.r * (1 - L.dlt))
  second : 0 ≤ L.dot vw (-(L.t - L.tau), L.p * (L.t - L.tau), (1 - L.p) * L.t)
  third : 0 ≤ L.dot (-1, L.s, L.t) (0, 1, 0)

theorem outlines (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) : Outlines L := by
  have C := capRows M S hN
  have R := rows30 M hN
  obtain ⟨h1, h2⟩ := ridge_rows S R
  rw [lam_eq S] at h1
  rw [mu_gee S] at h2
  have Lwm : 0 ≤ L.dot L.uL vy := by
    have k := R.p132.capAgainstBase (show L.d3 ≤ L.b32 from S.h32.le)
    rw [h_swap, show perm132 5 = 5 by decide, h_five S.pos] at k
    have := mul_nonneg k S.pos.lam.le
    rwa [div_mul_cancel₀ _ S.pos.lam.ne'] at this
  refine ⟨C.Mw, C.Mwm.le, C.MA, C.Mwl, C.Aw, C.Awm, C.wwl, Lwm, h1, ?_, corner_row M S hN, TricappedTwoOutlineRows.first_row M S hN, ?_,
    TricappedRowOfTheSecondEdge.third_row M S hN⟩
  · refine h2.trans_eq ?_
    unfold Letters.c; ring
  · have h := mul_nonneg S.ratios.t0.le (TricappedTwoOutlineRows.second_row M S hN)
    have e : L.t * (1 / L.d3) = L.tau := by unfold Letters.tau; ring
    refine h.trans_eq ?_
    simp only [Letters.dot, vw]
    linear_combination (L.g13 - L.p * L.g23) * e

/-! ### The seven rows -/

/-- `X` for the solid. -/
noncomputable def coordX (L : Letters) : ℝ := L.dot L.uM vy / L.dot L.uM vw
/-- `E` for the solid. -/
noncomputable def coordE (L : Letters) : ℝ := L.dot L.uM L.vn / L.dot L.uM vw

section rows

variable {X E : ℝ}

theorem row_c1 (O : Outlines L) (hX : X * L.dot L.uM vw = L.dot L.uM vy) (hE : E * L.dot L.uM vw = L.dot L.uM L.vn) :
    0 ≤ (nums L).s * X - E := by
  refine nonneg_of_mul_nonneg_right ?_ O.v0
  refine O.Mwl.trans_eq ?_
  have e : L.dot L.uM (-1, 0, 1) = L.s * L.dot L.uM vy - L.dot L.uM L.vn := by simp only [Letters.dot, vy, Letters.vn]; ring
  simp only [nums]
  linear_combination e - L.s * hX + hE

/-- The row from `cap_product_le_max`. -/
theorem row_ten (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) (v0 : 0 < L.dot L.uM vw)
    (hX : X * L.dot L.uM vw = L.dot L.uM vy) (hE : E * L.dot L.uM vw = L.dot L.uM L.vn) :
    0 ≤ ((nums L).a - (nums L).rho * (nums L).s) * X + (1 + (nums L).rho) * E - ((nums L).k - (nums L).rho) := by
  have h := cap_product_le_max M S hN
  have er : (nums L).rho = max ((L.p - L.s) / L.s) ((L.p - L.s) * L.lam / (L.p - L.s + L.s * L.dlt + L.p * L.gee)) := by
    rw [lam_eq S]; rfl
  rw [← er] at h
  generalize (nums L).rho = ρ at h ⊢
  refine nonneg_of_mul_nonneg_right ?_ v0
  refine (sub_nonneg.2 h).trans_eq ?_
  have e1 : L.dot L.uM L.uL = -L.dot L.uM L.vn - (L.p - L.s) * L.dot L.uM vy + (L.p + L.q - 1) * L.dot L.uM vw := by
    simp only [Letters.dot, vy, vw, Letters.vn, Letters.uL]; ring
  have e2 : L.dot L.uM (1, 0, 0) = L.dot L.uM L.vn - L.s * L.dot L.uM vy + L.dot L.uM vw := by
    simp only [Letters.dot, vy, vw, Letters.vn]; ring
  simp only [nums, Num.a, Num.k]
  linear_combination ρ * e2 - e1 - (L.p - L.s - ρ * L.s) * hX - (1 + ρ) * hE

theorem row_WA (O : Outlines L) (N : Signs (nums L)) (hX : X * L.dot L.uM vw = L.dot L.uM vy) (hE : E * L.dot L.uM vw = L.dot L.uM L.vn) :
    0 ≤ (nums L).J * ((nums L).s * (nums L).B * (1 - (nums L).r) + (nums L).b * (nums L).e) * X + (nums L).b ^ 2 * (nums L).r * E -
      (nums L).b * (nums L).e * (nums L).G := by
  have h1 := mul_nonneg (sq_nonneg (nums L).b) O.VM
  have h2 := mul_nonneg (mul_pos N.J0 N.B0).le O.Awm
  have h3 := mul_nonneg (mul_pos (mul_pos N.r1 N.b0) (mul_pos N.J0 N.B0)).le O.wwl
  refine nonneg_of_mul_nonneg_right ?_ O.v0
  refine (add_nonneg (add_nonneg h1 h2) h3).trans_eq ?_
  simp only [Letters.dot, vy, vw, Letters.vn, Letters.uM, ridge, nums, Num.J, Num.B, Num.b, Num.G] at hX hE ⊢
  linear_combination (-(L.r * L.s + L.q) * (L.s * (1 - L.s + L.r * L.s + L.gee) * (1 - L.r) + (1 - L.s + L.r * L.s) * L.gee)) * hX -
    (1 - L.s + L.r * L.s) ^ 2 * L.r * hE

theorem row_HA (O : Outlines L) (N : Signs (nums L)) (hX : X * L.dot L.uM vw = L.dot L.uM vy) (hE : E * L.dot L.uM vw = L.dot L.uM L.vn) :
    0 ≤ (nums L).a * (nums L).G * ((nums L).b - (nums L).s * (nums L).B) +
      (nums L).B * (nums L).J * ((nums L).s * (1 - (nums L).p) * (nums L).j / ((nums L).t - (nums L).j)) -
      (nums L).a * (nums L).b * (nums L).J * X + (nums L).a * (nums L).b * (nums L).r * E := by
  obtain ⟨z, hz⟩ : ∃ z, z = (nums L).s * (1 - (nums L).p) * (nums L).j / ((nums L).t - (nums L).j) := ⟨_, rfl⟩
  have ez : z * ((nums L).t - (nums L).j) = (nums L).s * (1 - (nums L).p) * (nums L).j := by rw [hz, div_mul_cancel₀ _ N.tj.ne']
  rw [← hz]
  have h1 := mul_nonneg (mul_pos (mul_pos N.a0 N.b0) N.tj).le O.VM
  have h2 := mul_nonneg (mul_pos (mul_pos N.s0 (mul_pos N.J0 N.B0))
    (add_pos (mul_pos (mul_pos N.p0 N.r0) N.tj) (mul_pos N.p1 N.t0))).le O.Aw
  have h3 := mul_nonneg (mul_pos (mul_pos N.s0 N.b0) (mul_pos N.J0 N.B0)).le O.second
  have h4 := mul_nonneg (mul_pos (mul_pos N.s1 N.a0) (mul_pos (mul_pos N.b0 N.B0) N.tj)).le O.Vw
  refine nonneg_of_mul_nonneg_right ?_ (mul_pos N.tj O.v0)
  refine (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4).trans_eq ?_
  simp only [Letters.dot, vy, vw, Letters.vn, Letters.uM, ridge, nums, Num.J, Num.B, Num.b, Num.G, Num.a] at hX hE ez ⊢
  linear_combination (L.p - L.s) * (1 - L.s + L.r * L.s) * (L.t - L.tau) * ((L.r * L.s + L.q) * hX - L.r * hE) -
    (1 - L.s + L.r * L.s + L.gee) * (L.r * L.s + L.q) * (1 * (L.g13 - L.s * L.g23 + L.s * L.r * L.g33)) * ez

theorem row_KJ (O : Outlines L) (N : Signs (nums L)) (hX : X * L.dot L.uM vw = L.dot L.uM vy) (hE : E * L.dot L.uM vw = L.dot L.uM L.vn) :
    0 ≤ (nums L).kap * (1 - (nums L).s * X + E) - ((nums L).G - (nums L).J * X + (nums L).r * E) := by
  have ek : (nums L).kap * (((nums L).b - (nums L).D) * (nums L).H) =
      (nums L).a * (nums L).B * ((nums L).r * (1 - (nums L).D) + (nums L).q * (1 - (nums L).r)) := by
    have := N.th.ne'
    have := N.H0.ne'
    unfold Num.kap; field_simp
  generalize (nums L).kap = κ at ek ⊢
  have h1 := mul_nonneg (mul_pos (mul_pos N.s0 N.B0) N.th).le O.VL
  have h2 := mul_nonneg (mul_pos (mul_pos N.s0 N.de) N.th).le O.VM
  have h3 := mul_nonneg (mul_pos N.a0 (mul_pos N.J0 N.B0)).le O.first
  refine nonneg_of_mul_nonneg_right ?_ (mul_pos (mul_pos N.th N.H0) O.v0)
  refine (add_nonneg (add_nonneg h1 h2) h3).trans_eq ?_
  simp only [Letters.dot, vy, vw, Letters.vn, Letters.uM, Letters.uL, ridge, nums, Num.J, Num.B, Num.b, Num.G, Num.a, Num.H] at hX hE ek ⊢
  linear_combination (-(1 - L.s * X + E) * (L.g13 - L.s * L.g23 + L.s * L.r * L.g33)) * ek +
    (L.p - L.s) * (1 - L.s + L.r * L.s + L.gee) * (L.r * (1 - L.dlt) + L.q * (1 - L.r)) * (L.s * hX - hE) -
    (1 - L.s + L.r * L.s - L.dlt) * (L.p - L.s + L.s * L.dlt + L.p * L.gee) * ((L.r * L.s + L.q) * hX - L.r * hE)

theorem row_EL1 (O : Outlines L) (N : Signs (nums L)) (hX : X * L.dot L.uM vw = L.dot L.uM vy) (hE : E * L.dot L.uM vw = L.dot L.uM L.vn) :
    0 ≤ (nums L).G * ((nums L).k - (nums L).s * (nums L).P) + ((nums L).s * (nums L).J * (nums L).P - (nums L).a * (nums L).G) * X -
      (nums L).r * (nums L).b * E := by
  have h1 := mul_nonneg N.b0.le O.VL
  have h2 := mul_nonneg (mul_pos N.b0 N.J0).le O.Lwm
  have h3 := mul_nonneg (mul_pos N.J0 N.sP).le O.Awm
  have h4 := mul_nonneg (mul_pos (mul_pos N.J0 N.r1) N.cc).le O.Aw
  have h5 := mul_nonneg (mul_pos N.s1 (mul_pos N.b0 N.P0)).le O.Vw
  refine nonneg_of_mul_nonneg_right ?_ O.v0
  refine (add_nonneg (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4) h5).trans_eq ?_
  simp only [Letters.dot, vy, vw, Letters.vn, Letters.uM, Letters.uL, ridge, nums, Num.J, Num.b, Num.G, Num.a, Num.P, Num.k] at hX hE ⊢
  linear_combination (-(L.s * (L.r * L.s + L.q) * (L.p + L.q - 1 + L.dlt) - (L.p - L.s) * (L.r + L.q - L.r * L.q))) * hX +
    L.r * (1 - L.s + L.r * L.s) * hE

/-- The row `WO` without denominators. -/
theorem WO_mul {n : Num} (N : Signs n) (X E : ℝ) : n.r * n.J * n.B * (n.r * n.s + n.t) *
    (n.s - n.b / n.r + n.b / (n.r * n.J) * (n.q - n.s * n.r * n.q / n.B) + n.s * n.b / (n.J * n.B) * (1 - n.s * X + E) -
      (n.s + n.b * (1 - n.r) * n.s / (n.r * (n.r * n.s + n.t)) - n.s * n.q * n.b / (n.r * n.J * n.B)) * (1 - X)) =
    (n.s * n.r - n.b) * n.J * n.B * (n.r * n.s + n.t) + n.b * (n.r * n.s + n.t) * (n.q * n.B - n.s * n.r * n.q) +
      n.s * n.b * n.r * (n.r * n.s + n.t) * (1 - n.s * X + E) -
      (n.s * n.r * n.J * n.B * (n.r * n.s + n.t) + n.b * (1 - n.r) * n.s * n.J * n.B - n.s * n.q * n.b * (n.r * n.s + n.t)) * (1 - X) := by
  have := N.r0.ne'
  have := N.J0.ne'
  have := N.B0.ne'
  have := (add_pos (mul_pos N.r0 N.s0) N.t0).ne'
  generalize n.J = J at *
  generalize n.B = B at *
  generalize n.b = b at *
  field_simp

theorem row_WO (O : Outlines L) (N : Signs (nums L)) (hX : X * L.dot L.uM vw = L.dot L.uM vy) (hE : E * L.dot L.uM vw = L.dot L.uM L.vn) :
    0 ≤ (nums L).s - (nums L).b / (nums L).r + (nums L).b / ((nums L).r * (nums L).J) * ((nums L).q - (nums L).s * (nums L).r * (nums L).q / (nums
        L).B) +
      (nums L).s * (nums L).b / ((nums L).J * (nums L).B) * (1 - (nums L).s * X + E) -
      ((nums L).s + (nums L).b * (1 - (nums L).r) * (nums L).s / ((nums L).r * ((nums L).r * (nums L).s + (nums L).t)) -
        (nums L).s * (nums L).q * (nums L).b / ((nums L).r * (nums L).J * (nums L).B)) * (1 - X) := by
  have σ0 := add_pos (mul_pos N.r0 N.s0) N.t0
  have h1 := mul_nonneg (mul_pos (mul_pos N.s0 N.b0) σ0).le O.VM
  have h2 := mul_nonneg (mul_pos (mul_pos N.s0 N.r0) (mul_pos (mul_pos N.J0 N.B0) σ0)).le O.Awm
  have h3 := mul_nonneg (mul_pos (mul_pos N.s0 N.b0) (mul_pos N.r1 (mul_pos N.J0 N.B0))).le O.third
  refine nonneg_of_mul_nonneg_right ?_ (mul_pos (mul_pos (mul_pos (mul_pos N.r0 N.J0) N.B0) σ0) O.v0)
  rw [mul_right_comm, WO_mul N]
  refine (add_nonneg (add_nonneg h1 h2) h3).trans_eq ?_
  simp only [Letters.dot, vy, vw, Letters.vn, Letters.uM, ridge, nums, Num.J, Num.B, Num.b] at hX hE ⊢
  linear_combination (L.s * (1 - L.s + L.r * L.s) * L.r * (L.r * L.s + L.t)) * (L.s * hX - hE) -
    (L.s * L.r * (L.r * L.s + L.q) * (1 - L.s + L.r * L.s + L.gee) * (L.r * L.s + L.t) +
      (1 - L.s + L.r * L.s) * (1 - L.r) * L.s * (L.r * L.s + L.q) * (1 - L.s + L.r * L.s + L.gee) -
      L.s * L.q * (1 - L.s + L.r * L.s) * (L.r * L.s + L.t)) * hX

end rows

/-- **The seven rows.** The solid is not locally Rupert, and the cap `4` is not closer to the line `35` than the corner `1`. -/
theorem rows (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) (lev : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31)
    (fl : L.fl L.b21 (-L.d2) L.b23 ≤ L.fW L.b21 (-L.d2) L.b23) : (nums L).Rows (coordX L) (coordE L) := by
  have O := outlines M S hN
  have N := signs S lev fl
  have hX : coordX L * L.dot L.uM vw = L.dot L.uM vy := div_mul_cancel₀ _ O.v0.ne'
  have hE : coordE L * L.dot L.uM vw = L.dot L.uM L.vn := div_mul_cancel₀ _ O.v0.ne'
  exact ⟨row_c1 O hX hE, row_ten M S hN O.v0 hX hE, row_WA O N hX hE, row_HA O N hX hE, row_KJ O N hX hE, row_EL1 O N hX hE, row_WO O N hX hE⟩

/-! ### The comparison -/

/-- The difference of the heights of the caps `6` and `4`, divided by `M·w`. -/
theorem heights_eq (S : Shape L) {X E : ℝ} (hX : X * L.dot L.uM vw = L.dot L.uM vy) (hE : E * L.dot L.uM vw = L.dot L.uM L.vn) :
    L.om * L.dot L.uM L.uM - L.mu * L.dot L.uM L.uW =
      L.dot L.uM vw * ((L.K + L.tau - L.mu) * E + L.mu * (L.s + L.k) * X - (L.K * L.gee - L.c * L.tau)) := by
  have e1 : L.dot L.uM L.uM = L.dot L.uM L.vn + L.c * L.dot L.uM vw := by
    simp only [Letters.dot, vw, Letters.vn, Letters.uM, Letters.c]; ring
  have e2 : L.dot L.uM L.uW = L.dot L.uM L.vn - (L.s + L.k) * L.dot L.uM vy + L.K * L.dot L.uM vw := by
    simp only [Letters.dot, vw, vy, Letters.vn, Letters.uW, Letters.K]; ring
  rw [e1, e2, om_tau S, mu_gee S]
  linear_combination (-(L.c + L.gee) * (L.s + L.k)) * hX - (L.K + L.tau - (L.c + L.gee)) * hE

/-- The comparison from `F₁` and `F₂`. -/
theorem split (S : Shape L) {X E : ℝ} (X0 : 0 ≤ X) (f1 : 0 < (nums L).F1 X E) (f2 : 0 < (nums L).F2 X E) :
    0 < (L.K + L.tau - L.mu) * E + L.mu * (L.s + L.k) * X - (L.K * L.gee - L.c * L.tau) := by
  have r0 := r_pos S
  have eb : (nums L).b = L.c := by simp only [Num.b, nums, Letters.c]; ring
  have eB : (nums L).B = L.mu := by rw [mu_gee S]; unfold Num.B; rw [eb]; rfl
  have h1 : 0 ≤ L.K - L.c / L.r := sub_nonneg.2 ((div_le_iff₀ r0).2 (by rw [mul_comm]; exact c_le S))
  have h2 := mul_nonneg h1 f2.le
  have h3 := mul_nonneg (mul_nonneg S.pos.mu.le (show 0 ≤ L.s + L.t - 1 by linarith [S.ratios.st])) X0
  have e : (L.K + L.tau - L.mu) * E + L.mu * (L.s + L.k) * X - (L.K * L.gee - L.c * L.tau) =
      (nums L).F1 X E + (L.K - L.c / L.r) * (nums L).F2 X E + L.mu * (L.s + L.t - 1) * X := by
    unfold Num.F1 Num.F2
    rw [eb, eB]
    simp only [nums, Letters.K]
    ring
  rw [e]; linarith

/-- The comparison if `(1 - t) s / d₂ < (1 + r s) t / d₃`. It follows from the first row and from the height of the cap `4` over the corner `2`. -/
theorem large_tau (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x))
    (fl : L.fl L.b21 (-L.d2) L.b23 ≤ L.fW L.b21 (-L.d2) L.b23) {X E : ℝ} (v0 : 0 < L.dot L.uM vw)
    (hX : X * L.dot L.uM vw = L.dot L.uM vy) (hE : E * L.dot L.uM vw = L.dot L.uM L.vn) (c1 : 0 ≤ L.s * X - E)
    (h : (1 - L.t) * L.gee < L.tau * (1 + L.r * L.s)) :
    0 < (L.K + L.tau - L.mu) * E + L.mu * (L.s + L.k) * X - (L.K * L.gee - L.c * L.tau) := by
  have T := S.ratios
  have j0 := (tau_le S).1
  have t1 : 0 < 1 - L.t := by linarith [T.tq, T.q1]
  have rs := mul_pos (r_pos S) T.s0
  have row : 0 ≤ (1 - L.t + L.tau - L.s) * X + E - L.tau := by
    have k := (cap_four_row M S hN (level_lt_of_distances S fl).le).le
    refine nonneg_of_mul_nonneg_right ?_ v0
    refine (sub_nonneg.2 k).trans_eq ?_
    have e1 : L.dot L.uM (0, 1, 0) = L.dot L.uM vw - L.dot L.uM vy := by simp only [Letters.dot, vw, vy]; ring
    have e2 : L.dot L.uM L.uW = L.dot L.uM L.vn - (L.s + L.k) * L.dot L.uM vy + L.K * L.dot L.uM vw := by
      simp only [Letters.dot, vw, vy, Letters.vn, Letters.uW, Letters.K]; ring
    rw [e1, e2, om_tau S]
    unfold Letters.K
    linear_combination (-(1 - L.t + L.tau - L.s)) * hX - hE
  have R0 : 0 < L.K + L.tau := om_tau S ▸ S.pos.om
  have d0 : 0 < 1 - L.t + L.tau := add_pos t1 j0
  have A : 0 < L.s * (L.K + L.tau) + L.mu * L.k := add_pos (mul_pos T.s0 R0) (mul_pos S.pos.mu (k_pos S))
  have C : 0 < (L.K + L.tau) * (L.r * L.s + L.gee + (L.t - L.tau)) :=
    mul_pos R0 (add_pos (add_pos rs (gee_pos S)) (sub_pos.2 (tau_lt S)))
  have Q : 0 < (L.K + L.tau) * (L.tau * (1 + L.r * L.s) - (1 - L.t) * L.gee) := mul_pos R0 (sub_pos.2 h)
  refine pos_of_mul_pos_right (a := 1 - L.t + L.tau) ?_ d0.le
  refine (add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg A.le row) (mul_nonneg C.le c1)) Q).trans_eq ?_
  rw [mu_gee S]
  unfold Letters.K Letters.c
  ring

/-- The eight numbers of a solid are in the region, except for two cases that are treated directly. -/
theorem region (S : Shape L) (d2 : 1 < L.d2) (lev : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31)
    (fl : L.fl L.b21 (-L.d2) L.b23 ≤ L.fW L.b21 (-L.d2) L.b23) (ek : L.gee ≤ L.E) (je : L.tau * (1 + L.r * L.s) ≤ (1 - L.t) * L.gee) :
    (nums L).Region := by
  have T := S.ratios
  refine ⟨T.s0, T.sp, T.p1, T.q1, r_pos S, T.r1, gee_pos S, div_lt_self T.s0 d2, ek, by
      simp only [nums]; linarith [T.st], ?_, dlt_lt S fl, (tau_le S).1, tau_lt S, je⟩
  have h : L.t / L.r ≤ L.k := (div_le_iff₀ (r_pos S)).2 (t_lt S).le
  simp only [nums]
  linarith [gap_of_level S lev]

/-- **The cap `6` is higher than the cap `4`** in the direction from the hub to the cap `6`, if `ShapeInequality` is true. -/
theorem cap_four_lt_cap_six (hS : ShapeInequality) (M : Model x L) (S : Shape L) (d2 : 1 < L.d2) (hN : ¬ IsLocallyRupert (univ.image x))
    (lev : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31) (fl : L.fl L.b21 (-L.d2) L.b23 ≤ L.fW L.b21 (-L.d2) L.b23) :
    ⟪U x L.b21 (-L.d2) L.b23, x 4⟫ < ⟪U x L.b21 (-L.d2) L.b23, x 6⟫ := by
  have P := S.pos
  have O := outlines M S hN
  have hX : coordX L * L.dot L.uM vw = L.dot L.uM vy := div_mul_cancel₀ _ O.v0.ne'
  have hE : coordE L * L.dot L.uM vw = L.dot L.uM L.vn := div_mul_cancel₀ _ O.v0.ne'
  have X0 : 0 ≤ coordX L := div_nonneg O.X0 O.v0.le
  have E0 : 0 ≤ coordE L := div_nonneg O.E0 O.v0.le
  have key : 0 < (L.K + L.tau - L.mu) * coordE L + L.mu * (L.s + L.k) * coordX L - (L.K * L.gee - L.c * L.tau) := by
    rcases lt_or_ge ((1 - L.t) * L.gee) (L.tau * (1 + L.r * L.s)) with h | je
    · exact large_tau M S hN fl O.v0 hX hE (row_c1 O hX hE) h
    · have ek : L.gee ≤ L.E := by
        by_contra h
        refine hN (higherFirstChord M S.d1 S.d2 S.d3 S.h12 S.h13 S.h23 ?_ (Or.inr (not_le.1 h)))
        have h1 := mul_pos (tau_le S).1 (mul_pos (r_pos S) S.ratios.s0)
        have h2 := mul_pos S.ratios.t0 (gee_pos S)
        linarith
      obtain ⟨f1, f2⟩ := hS _ (region S d2 lev fl ek je) _ _ X0 E0 (rows M S hN lev fl)
      exact split S X0 f1 f2
  have k := mul_pos O.v0 key
  rw [← heights_eq S hX hE] at k
  simp only [M.lt_iff, h_view S, mul_lt_mul_iff_right₀ P.b21, h_six P, h_four P, sub_self, zero_div, add_zero]
  rw [div_lt_div_iff₀ P.om P.mu]
  have e : L.dot L.uM L.uW = L.dot L.uW (1, -L.s, L.s * L.r) := by simp only [Letters.dot, Letters.uM, Letters.uW]; ring
  rw [e] at k
  unfold Letters.uM at k ⊢
  linarith

/-- **The solid is locally Rupert** if `ShapeInequality` is true, `d₁ b₃₂ ≤ (1 + b₁₃ - d₁) b₃₁`, and the cap `4` is not closer to the line `35` on the
screen than the corner `1`, in the direction from the hub to the cap `6`. -/
theorem isLocallyRupert_of_shapeInequality (hS : ShapeInequality) (M : Model x L) (S : Shape L) (d2 : 1 < L.d2)
    (lev : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31) (fl : L.fl L.b21 (-L.d2) L.b23 ≤ L.fW L.b21 (-L.d2) L.b23) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  exact (cap_four_lt_cap_six hS M S d2 hN lev fl).not_ge (cap_six_le_cap_four M S d2 hN fl)

/-! ### Examples: the hypotheses can be satisfied -/

/-- The conditions on the numbers of the caps. The eight numbers are those of the next example. -/
example : let L : Letters := ⟨20 / 11, 18 / 11, 16 / 11, 4, 5, 12 / 5, 2, 10, 7 / 2, 1, 1, 1, 0, 0, 0⟩
    Shape L ∧ 1 < L.d2 ∧ L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31 ∧ L.fl L.b21 (-L.d2) L.b23 ≤ L.fW L.b21 (-L.d2) L.b23 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [Letters.D1, Letters.D2, Letters.D3, Letters.fW, Letters.fl, Letters.fm, Letters.fH]

/-- The region and the seven rows, at `X = 9 / 10` and `E = 11 / 20`. -/
example : let n : Num := ⟨9 / 10, 4 / 5, 3 / 5, 4 / 5, 1 / 5, 1 / 10, 11 / 20, 1 / 5⟩
    n.Region ∧ n.Rows (9 / 10) (11 / 20) := by
  intro n
  have er : n.rho = 25 / 144 := by
    have h : n.a / n.s ≤ n.a * n.P / n.H := by norm_num [n, Num.a, Num.P, Num.H, Num.k]
    unfold Num.rho
    rw [max_eq_right h]
    norm_num [n, Num.a, Num.P, Num.H, Num.k]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, by rw [er]; norm_num [n, Num.a, Num.k], ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    norm_num [n, Num.a, Num.b, Num.B, Num.k, Num.P, Num.J, Num.G, Num.H, Num.kap]

end MinimalityExtra.TricappedShapeInequality
