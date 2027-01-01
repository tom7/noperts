module

public import MinimalityExtra.TricappedInequalities.ShapeInequality
public import MinimalityExtra.TricappedInequalities.LowerBoundAtOneView
public import MinimalityExtra.PathInTheBasePlane

@[expose] public section

/-!
# Three more rows for a tetrahedron with three caps

Let `l`, `m`, `w` be the edges from the hub to the corners `1`, `2`, `3`. Suppose that in the direction from the hub to the cap `6` the cap `4` is
closer to the line `35` on the screen than the corner `1` (`Inner`). If the solid is not locally Rupert, then

* `edge_row`: `m · (l - p m + (p - 1 + 1 / d₁) w) ≥ 0`, from one outline, in the views next to `m`.
* `hub_row`: `m · (-e₂ l + (1 - q) m + q e₂ w) ≥ 0` with `e₂ = 1 - 1 / d₂`, if `1 < e₂ s + q`. There are two outlines. This row does not need `Inner`.
* `level_row`: `(1 + b₃₂ - d₃ - d₁) (l·l - l·w) ≤ (b₃₂ - b₁₂) (l·m - l·w)`, in the ratios. This is the first part of
  `LevelsInTheBasePlaneOfTricappedNoperts`. Its condition `d₁ + d₃ - 1 < b₃₂` is true in this case (`wide_pos`).
-/

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.TricappedOutlineRows

open Minimality.TricappedRows Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.TricappedViews
  TricappedOrdersAtOneView TricappedCapRowsAtOneView TricappedTwoOutlineRows TricappedSignsAlongAHubEdge

variable {x : Fin 7 → ℝ³} {L : Letters} {p q r s t k e1 e2 e3 : ℝ}

/-! ### Signs -/

/-- The factor of the turn at the corners `6`, `1`, `4` of the outline next to `m`. -/
def turnFactor (p r t k e1 e2 e3 : ℝ) : ℝ :=
  e1 * e2 * k + e1 * e3 * t - e1 * k * r - e1 * k - e2 * k * p + e2 * p * t + e3 * p * r * t - e3 * p * t + k * p + k * r - p * r * t - t

/-- `t / d₁ d₃` times `1 + b₃₂ - d₁ - d₃`. -/
def wide (t k e1 e3 : ℝ) : ℝ := k * (1 - e1) - t + e1 * e3 * t

/-- The condition `Inner` in the ratios. -/
def Near (p r s t k e1 e3 : ℝ) : Prop := 0 < (p - s) * (k * r - t) + (p * (1 - r) - e1) * (k * (1 - s) + s * (e3 * t))

theorem turnFactor_nonneg (H : Par p q r s t k e1 e2 e3) (h : Near p r s t k e1 e3) : 0 ≤ turnFactor p r t k e1 e2 e3 := by
  have p0 := H.s0.trans H.sp
  have s1 : 0 < 1 - s := sub_pos.2 (H.sp.trans H.p1)
  have p1 : 0 < 1 - p := sub_pos.2 H.p1
  have u0 : 0 < k * r - t := sub_pos.2 H.tT
  have f2 : 0 < 1 - e2 := sub_pos.2 H.e21
  have f3 : 0 < 1 - e3 := sub_pos.2 H.e31
  have Y0 : 0 < k * (1 - s) + s * (e3 * t) := add_pos (mul_pos H.k0 s1) (mul_pos H.s0 (mul_pos H.e30 H.t0))
  have b0 : 0 < k * (1 - e2) + (k * r - t) + t * (1 - e3) := add_pos (add_pos (mul_pos H.k0 f2) u0) (mul_pos H.t0 f3)
  have g0 : 0 < (1 - s) + s * (1 - e2) + r * s := add_pos (add_pos s1 (mul_pos H.s0 f2)) (mul_pos H.r0 H.s0)
  have g1 : 0 < k * (1 - p) * ((1 - s) + s * (1 - e2) + r * s) + e3 * t * p * ((1 - s) + s * (1 - e2) + r * s) :=
    add_pos (mul_pos (mul_pos H.k0 p1) g0) (mul_pos (mul_pos (mul_pos H.e30 H.t0) p0) g0)
  refine nonneg_of_mul_nonneg_left (b := k * (1 - s) + s * (e3 * t)) ?_ Y0
  refine (add_pos (mul_pos b0 h) (mul_pos u0 g1)).le.trans_eq ?_
  unfold turnFactor; ring

theorem wide_pos (H : Par p q r s t k e1 e2 e3) (h : Near p r s t k e1 e3) : 0 < wide t k e1 e3 := by
  have p0 := H.s0.trans H.sp
  have s1 : 0 < 1 - s := sub_pos.2 (H.sp.trans H.p1)
  have p1 : 0 < 1 - p := sub_pos.2 H.p1
  have r1 : 0 < 1 - r := sub_pos.2 H.r1
  have u0 : 0 < k * r - t := sub_pos.2 H.tT
  have f3 : 0 < 1 - e3 := sub_pos.2 H.e31
  have et := mul_pos H.e30 H.t0
  have Y0 : 0 < k * (1 - s) + s * (e3 * t) := add_pos (mul_pos H.k0 s1) (mul_pos H.s0 et)
  have b0 : 0 < k * (1 - r) + (k * r - t) + t * (1 - e3) := add_pos (add_pos (mul_pos H.k0 r1) u0) (mul_pos H.t0 f3)
  have g1 : 0 < (k * (1 - s) + s * (e3 * t)) * ((1 - p) * (1 - r)) + r * (k * (1 - p) + p * (e3 * t)) :=
    add_pos (mul_pos Y0 (mul_pos p1 r1)) (mul_pos H.r0 (add_pos (mul_pos H.k0 p1) (mul_pos p0 et)))
  have g2 : 0 < (k * (1 - s) + s * (e3 * t)) * (t * (1 - r) * ((1 - p) + p * r * e3)) :=
    mul_pos Y0 (mul_pos (mul_pos H.t0 r1) (add_pos p1 (mul_pos (mul_pos p0 H.r0) H.e30)))
  refine pos_of_mul_pos_left (b := r * (k * (1 - s) + s * (e3 * t))) ?_ (mul_pos H.r0 Y0).le
  refine (add_pos (add_pos (mul_pos H.r0 (mul_pos b0 h)) (mul_pos u0 g1)) g2).trans_eq ?_
  unfold wide; ring

/-! ### The outlines -/

theorem at_first {N : Fin 7 → ℝ × ℝ × ℝ} {δ : Fin 7 → ℝ} {a b j : Fin 7} {z t v : ℝ × ℝ × ℝ} {e : ℝ} (h : orient N δ a b j z = e) (e0 : 0 < e) :
    LexPos (orient N δ a b j z) (orient N δ a b j t) (orient N δ a b j v) := lex_first (h ▸ e0)

theorem at_second {N : Fin 7 → ℝ × ℝ × ℝ} {δ : Fin 7 → ℝ} {a b j : Fin 7} {z t v : ℝ × ℝ × ℝ} {e f : ℝ} (h : orient N δ a b j z = e)
    (g : orient N δ a b j t = f) (e0 : 0 ≤ e) (f0 : 0 < f) : LexPos (orient N δ a b j z) (orient N δ a b j t) (orient N δ a b j v) :=
  lex_second (h ▸ e0) (g ▸ f0)

theorem at_third {N : Fin 7 → ℝ × ℝ × ℝ} {δ : Fin 7 → ℝ} {a b j : Fin 7} {z t v : ℝ × ℝ × ℝ} {e f g : ℝ} (h : orient N δ a b j z = e)
    (h' : orient N δ a b j t = f) (h'' : orient N δ a b j v = g) (e0 : 0 ≤ e) (f0 : 0 ≤ f) (g0 : 0 < g) :
    LexPos (orient N δ a b j z) (orient N δ a b j t) (orient N δ a b j v) := lex_third (h ▸ e0) (h' ▸ f0) (h'' ▸ g0)

theorem turn_nonneg {N : Fin 7 → ℝ × ℝ × ℝ} {δ : Fin 7 → ℝ} {a b j : Fin 7} {t : ℝ × ℝ × ℝ} {e : ℝ} (h : orient N δ a b j t = e) (e0 : 0 ≤ e) :
    0 ≤ orient N δ a b j t := h ▸ e0

local macro "ev" : tactic => `(tactic| (simp only [MinimalityExtra.TricappedTwoOutlineRows.orient, MinimalityExtra.TricappedTwoOutlineRows.N,
    MinimalityExtra.TricappedTwoOutlineRows.dl,
  MinimalityExtra.TricappedSignsAlongAHubEdge.det3c, MinimalityExtra.TricappedOutlineRows.turnFactor, Matrix.cons_val]; ring))

local syntax "signs_pos" : tactic
local macro_rules
  | `(tactic| signs_pos) => `(tactic| first | assumption | exact one_pos | (refine mul_pos ?_ ?_ <;> signs_pos) | (refine add_pos ?_ ?_ <;>
      signs_pos))

/-- The outline `lWmLwM` in the views next to `m`. -/
theorem outline_along_second_edge (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (st : 1 ≤ s + t) (e20 : 0 < e2) (hT : 0 ≤ turnFactor p r t k e1 e2 e3) :
    0 ≤ L.dot (0, 1, 0) (1, -p, p - e1) := by
  have s0 := H.s0
  have t0 := H.t0
  have r0 := H.r0
  have k0 := H.k0
  have q0 : 0 < q := H.t0.trans H.tq
  have p0 : 0 < p := H.s0.trans H.sp
  have a0 : 0 < p - s := sub_pos.2 H.sp
  have p1 : 0 < 1 - p := sub_pos.2 H.p1
  have q1 : 0 < 1 - q := sub_pos.2 H.q1
  have qt : 0 < q - t := sub_pos.2 H.tq
  have u0 : 0 < k * r - t := sub_pos.2 H.tT
  have f1 : 0 < 1 - e1 := sub_pos.2 H.e11
  have f2 : 0 < 1 - e2 := sub_pos.2 H.e21
  have f3 : 0 < 1 - e3 := sub_pos.2 H.e31
  have e30 := H.e30
  have g1 : 0 < p + t - 1 := by linarith [H.sp]
  have g2 : 0 < p + q - 1 := sub_pos.2 H.D1
  refine row_of_orient M hN _ _ H.dl_pos D (n := 3) ![1, 4, 2, 5, 3, 6] (by decide) _ _ (1, 0, 0) (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun _ _ => at_first (a := 1) (b := 4) (j := 0) (e := t) (by ev) (by signs_pos),
      fun h _ => absurd rfl h,
      fun _ _ => at_first (a := 1) (b := 4) (j := 2) (e := t) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 1) (b := 4) (j := 3) (e := k + t*(1-e3)) (by ev) (by signs_pos),
      fun _ h => absurd rfl h,
      fun _ _ => at_first (a := 1) (b := 4) (j := 5) (e := k*q + t*(1-e1) + p*t + q*t*(1-e3)) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 1) (b := 4) (j := 6) (e := s*((k*r - t) + t*(1-e2) + r*t*(1-e3))) (by ev) (by signs_pos),
      fun _ _ => at_second (a := 4) (b := 2) (j := 0) (e := 0) (f := (p+t-1) + (1-e1)) (by ev) (by ev) le_rfl (by signs_pos),
      fun _ _ => at_first (a := 4) (b := 2) (j := 1) (e := t) (by ev) (by signs_pos),
      fun _ h => absurd rfl h,
      fun _ _ => at_first (a := 4) (b := 2) (j := 3) (e := 1) (by ev) (by signs_pos),
      fun h _ => absurd rfl h,
      fun _ _ => at_first (a := 4) (b := 2) (j := 5) (e := q-t) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 4) (b := 2) (j := 6) (e := r*s+t) (by ev) (by signs_pos),
      fun _ _ => at_second (a := 2) (b := 5) (j := 0) (e := 0) (f := (p+q-1) + (1-e1)) (by ev) (by ev) le_rfl (by signs_pos),
      fun _ _ => at_first (a := 2) (b := 5) (j := 1) (e := q) (by ev) (by signs_pos),
      fun h _ => absurd rfl h,
      fun _ _ => at_first (a := 2) (b := 5) (j := 3) (e := 1) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 2) (b := 5) (j := 4) (e := q-t) (by ev) (by signs_pos),
      fun _ h => absurd rfl h,
      fun _ _ => at_first (a := 2) (b := 5) (j := 6) (e := q+r*s) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 5) (b := 3) (j := 0) (e := 1) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 5) (b := 3) (j := 1) (e := p+(1-e1)) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 5) (b := 3) (j := 2) (e := 1) (by ev) (by signs_pos),
      fun _ h => absurd rfl h,
      fun _ _ => at_first (a := 5) (b := 3) (j := 4) (e := (1-e1)+k+p+t*(1-e3)) (by ev) (by signs_pos),
      fun h _ => absurd rfl h,
      fun _ _ => at_first (a := 5) (b := 3) (j := 6) (e := (1-e1) + (p-s) + s*(1-e2)) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 3) (b := 6) (j := 0) (e := 1) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 3) (b := 6) (j := 1) (e := e2*s) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 3) (b := 6) (j := 2) (e := 1) (by ev) (by signs_pos),
      fun h _ => absurd rfl h,
      fun _ _ => at_first (a := 3) (b := 6) (j := 4) (e := e2*s+k+t*(1-e3)) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 3) (b := 6) (j := 5) (e := (1-e1) + (p-s) + s*(1-e2)) (by ev) (by signs_pos),
      fun _ h => absurd rfl h,
      fun _ _ => at_first (a := 6) (b := 1) (j := 0) (e := r*s) (by ev) (by signs_pos),
      fun _ h => absurd rfl h,
      fun _ _ => at_first (a := 6) (b := 1) (j := 2) (e := r*s) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 6) (b := 1) (j := 3) (e := e2*s) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 6) (b := 1) (j := 4) (e := s*((k*r - t) + t*(1-e2) + r*t*(1-e3))) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 6) (b := 1) (j := 5) (e := s*(r*(1-e1)+e2*q+p*r)) (by ev) (by signs_pos),
      fun h _ => absurd rfl h]
  · fin_cases i
    exacts [turn_nonneg (a := 1) (b := 4) (j := 2) (e := t*((1-p)*(1-e3)+e3*(1-e1))) (by ev) (le_of_lt (by signs_pos)),
      turn_nonneg (a := 4) (b := 2) (j := 5) (e := ((p+q-1)+(1-e1))*((1-e1)+t*(1-e3))) (by ev) (le_of_lt (by signs_pos)),
      turn_nonneg (a := 2) (b := 5) (j := 3) (e := 0) (by ev) le_rfl,
      turn_nonneg (a := 5) (b := 3) (j := 6) (e := 0) (by ev) le_rfl,
      turn_nonneg (a := 3) (b := 6) (j := 1) (e := s*((1-e1)+p*(1-e2))) (by ev) (le_of_lt (by signs_pos)),
      turn_nonneg (a := 6) (b := 1) (j := 4) (e := s * turnFactor p r t k e1 e2 e3) (by ev) (mul_nonneg s0.le hT)]

/-- The outline `HMlm`. -/
theorem outline_HMlm (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (hk : 0 < e2 * s + q - 1) (hf : 0 < -(1 - q - e2 + e2 * e3 * q)) :
    0 ≤ L.dot (-e2, 1 - q, q * e2) (0, 1, 0) := by
  have s0 := H.s0
  have t0 := H.t0
  have r0 := H.r0
  have k0 := H.k0
  have q0 : 0 < q := H.t0.trans H.tq
  have p0 : 0 < p := H.s0.trans H.sp
  have a0 : 0 < p - s := sub_pos.2 H.sp
  have p1 : 0 < 1 - p := sub_pos.2 H.p1
  have q1 : 0 < 1 - q := sub_pos.2 H.q1
  have qt : 0 < q - t := sub_pos.2 H.tq
  have u0 : 0 < k * r - t := sub_pos.2 H.tT
  have f1 : 0 < 1 - e1 := sub_pos.2 H.e11
  have f2 : 0 < 1 - e2 := sub_pos.2 H.e21
  have f3 : 0 < 1 - e3 := sub_pos.2 H.e31
  have e30 := H.e30
  have e20 : 0 < e2 := by
    by_contra h
    linarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h)) s0.le]
  refine row_of_orient M hN _ _ H.dl_pos D (n := 1) ![0, 6, 1, 2] (by decide) _ _ (-1, 0, 0) (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun h _ => absurd rfl h,
      fun _ _ => at_first (a := 0) (b := 6) (j := 1) (e := s*(r*(1-q)+e2*q)) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 0) (b := 6) (j := 2) (e := e2*(q+r*s)) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 0) (b := 6) (j := 3) (e := e2*s+q-1) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 0) (b := 6) (j := 4) (e := e2*k*q+e2*k*r*s+e2*s*(q-t)+r*s*(1-q)+t*(1-q)) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 0) (b := 6) (j := 5) (e := (q+r*s)*(e2*(p-s)+(e2*s+q-1))) (by ev) (by signs_pos),
      fun _ h => absurd rfl h,
      fun _ _ => at_first (a := 6) (b := 1) (j := 0) (e := s*(r*(1-q)+e2*q)) (by ev) (by signs_pos),
      fun _ h => absurd rfl h,
      fun _ _ => at_first (a := 6) (b := 1) (j := 2) (e := s*(1-e2)*(r*(1-q)+e2*q)) (by ev) (by signs_pos),
      fun _ _ => at_second (a := 6) (b := 1) (j := 3) (e := 0) (f := e2*s) (by ev) (by ev) le_rfl (by signs_pos),
      fun _ _ => at_first (a := 6) (b := 1) (j := 4) (e := s*(r*(1-q)+e2*q)*(k*(1-e2)+t*(1-e3))) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 6) (b := 1) (j := 5) (e := s*(r*(1-q)+e2*q)*((1-e1)+p*(1-e2))) (by ev) (by signs_pos),
      fun h _ => absurd rfl h,
      fun _ _ => at_first (a := 1) (b := 2) (j := 0) (e := e2*q) (by ev) (by signs_pos),
      fun h _ => absurd rfl h,
      fun _ h => absurd rfl h,
      fun _ _ => at_first (a := 1) (b := 2) (j := 3) (e := (1-e2)*(1-q)) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 1) (b := 2) (j := 4) (e := t*(-(1-q-e2+e2*e3*q))) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 1) (b := 2) (j := 5) (e := q*((1-q)*(1-e2)+e2*(1-e1))) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 1) (b := 2) (j := 6) (e := s*(1-e2)*(r*(1-q)+e2*q)) (by ev) (by signs_pos),
      fun _ h => absurd rfl h,
      fun _ _ => at_first (a := 2) (b := 0) (j := 1) (e := e2*q) (by ev) (by signs_pos),
      fun h _ => absurd rfl h,
      fun _ _ => at_first (a := 2) (b := 0) (j := 3) (e := e2) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 2) (b := 0) (j := 4) (e := e2*(q-t)) (by ev) (by signs_pos),
      fun _ _ => at_third (a := 2) (b := 0) (j := 5) (e := 0) (f := 0) (g := q) (by ev) (by ev) (by ev) le_rfl le_rfl (by signs_pos),
      fun _ _ => at_first (a := 2) (b := 0) (j := 6) (e := e2*(q+r*s)) (by ev) (by signs_pos)]
  · fin_cases i
    exacts [turn_nonneg (a := 0) (b := 6) (j := 1) (e := r*s) (by ev) (le_of_lt (by signs_pos)),
      turn_nonneg (a := 6) (b := 1) (j := 2) (e := r*s) (by ev) (le_of_lt (by signs_pos)),
      turn_nonneg (a := 1) (b := 2) (j := 0) (e := 0) (by ev) le_rfl,
      turn_nonneg (a := 2) (b := 0) (j := 6) (e := 0) (by ev) le_rfl]

/-- The outline `HMlWm`. -/
theorem outline_HMlWm (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (hk : 0 < e2 * s + q - 1) (hf : 0 ≤ 1 - q - e2 + e2 * e3 * q) :
    0 ≤ L.dot (-e2, 1 - q, q * e2) (0, 1, 0) := by
  have s0 := H.s0
  have t0 := H.t0
  have r0 := H.r0
  have k0 := H.k0
  have q0 : 0 < q := H.t0.trans H.tq
  have p0 : 0 < p := H.s0.trans H.sp
  have a0 : 0 < p - s := sub_pos.2 H.sp
  have p1 : 0 < 1 - p := sub_pos.2 H.p1
  have q1 : 0 < 1 - q := sub_pos.2 H.q1
  have qt : 0 < q - t := sub_pos.2 H.tq
  have u0 : 0 < k * r - t := sub_pos.2 H.tT
  have f1 : 0 < 1 - e1 := sub_pos.2 H.e11
  have f2 : 0 < 1 - e2 := sub_pos.2 H.e21
  have f3 : 0 < 1 - e3 := sub_pos.2 H.e31
  have e30 := H.e30
  have e20 : 0 < e2 := by
    by_contra h
    linarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h)) s0.le]
  refine row_of_orient M hN _ _ H.dl_pos D (n := 2) ![0, 6, 1, 4, 2] (by decide) _ _ (-1, 0, 0) (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun h _ => absurd rfl h,
      fun _ _ => at_first (a := 0) (b := 6) (j := 1) (e := s*(r*(1-q)+e2*q)) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 0) (b := 6) (j := 2) (e := e2*(q+r*s)) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 0) (b := 6) (j := 3) (e := e2*s+q-1) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 0) (b := 6) (j := 4) (e := e2*k*q+e2*k*r*s+e2*s*(q-t)+r*s*(1-q)+t*(1-q)) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 0) (b := 6) (j := 5) (e := (q+r*s)*(e2*(p-s)+(e2*s+q-1))) (by ev) (by signs_pos),
      fun _ h => absurd rfl h,
      fun _ _ => at_first (a := 6) (b := 1) (j := 0) (e := s*(r*(1-q)+e2*q)) (by ev) (by signs_pos),
      fun _ h => absurd rfl h,
      fun _ _ => at_first (a := 6) (b := 1) (j := 2) (e := s*(1-e2)*(r*(1-q)+e2*q)) (by ev) (by signs_pos),
      fun _ _ => at_second (a := 6) (b := 1) (j := 3) (e := 0) (f := e2*s) (by ev) (by ev) le_rfl (by signs_pos),
      fun _ _ => at_first (a := 6) (b := 1) (j := 4) (e := s*(r*(1-q)+e2*q)*(k*(1-e2)+t*(1-e3))) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 6) (b := 1) (j := 5) (e := s*(r*(1-q)+e2*q)*((1-e1)+p*(1-e2))) (by ev) (by signs_pos),
      fun h _ => absurd rfl h,
      fun _ _ => at_first (a := 1) (b := 4) (j := 0) (e := e2*k*q+t*(1-q)) (by ev) (by signs_pos),
      fun h _ => absurd rfl h,
      fun _ _ => at_second (a := 1) (b := 4) (j := 2) (e := t*(1-q-e2+e2*e3*q)) (f := t) (by ev) (by ev) (mul_nonneg t0.le hf) (by signs_pos),
      fun _ _ => at_first (a := 1) (b := 4) (j := 3) (e := (1-q)*(k*(1-e2)+t*(1-e3))) (by ev) (by signs_pos),
      fun _ h => absurd rfl h,
      fun _ _ => at_first (a := 1) (b := 4) (j := 5) (e := (k*q*((1-q)*(1-e2)+e2*(1-e1))+t*(1-q)*((1-e1)+q*(1-e3)))+t*p*(1-q-e2+e2*e3*q)) (by
          ev) (add_pos_of_pos_of_nonneg (by signs_pos) (mul_nonneg (mul_pos t0 p0).le hf)),
      fun _ _ => at_first (a := 1) (b := 4) (j := 6) (e := s*(r*(1-q)+e2*q)*(k*(1-e2)+t*(1-e3))) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 4) (b := 2) (j := 0) (e := e2*(q-t)) (by ev) (by signs_pos),
      fun _ _ => at_second (a := 4) (b := 2) (j := 1) (e := t*(1-q-e2+e2*e3*q)) (f := t) (by ev) (by ev) (mul_nonneg t0.le hf) (by signs_pos),
      fun _ h => absurd rfl h,
      fun _ _ => at_first (a := 4) (b := 2) (j := 3) (e := (1-q-e2+e2*e3*q)+e2*(1-e3)*(q-t)) (by ev) (add_pos_of_nonneg_of_pos hf (by signs_pos)),
      fun h _ => absurd rfl h,
      fun _ _ => at_first (a := 4) (b := 2) (j := 5) (e := (q-t)*((1-q)*(1-e2)+e2*(1-e1))) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 4) (b := 2) (j := 6) (e := (r*s+t)*(1-q-e2+e2*e3*q)+e2*s*(q-t)*(r*(1-e3)+(1-e2))) (by
          ev) (add_pos_of_nonneg_of_pos (mul_nonneg (add_pos (mul_pos r0 s0) t0).le hf) (by signs_pos)),
      fun _ h => absurd rfl h,
      fun _ _ => at_first (a := 2) (b := 0) (j := 1) (e := e2*q) (by ev) (by signs_pos),
      fun h _ => absurd rfl h,
      fun _ _ => at_first (a := 2) (b := 0) (j := 3) (e := e2) (by ev) (by signs_pos),
      fun _ _ => at_first (a := 2) (b := 0) (j := 4) (e := e2*(q-t)) (by ev) (by signs_pos),
      fun _ _ => at_third (a := 2) (b := 0) (j := 5) (e := 0) (f := 0) (g := q) (by ev) (by ev) (by ev) le_rfl le_rfl (by signs_pos),
      fun _ _ => at_first (a := 2) (b := 0) (j := 6) (e := e2*(q+r*s)) (by ev) (by signs_pos)]
  · fin_cases i
    exacts [turn_nonneg (a := 0) (b := 6) (j := 1) (e := r*s) (by ev) (le_of_lt (by signs_pos)),
      turn_nonneg (a := 6) (b := 1) (j := 4) (e := s*((k*r - t) + t*(1-e2) + r*t*(1-e3))) (by ev) (le_of_lt (by signs_pos)),
      turn_nonneg (a := 1) (b := 4) (j := 2) (e := t) (by ev) (le_of_lt (by signs_pos)),
      turn_nonneg (a := 4) (b := 2) (j := 0) (e := 0) (by ev) le_rfl,
      turn_nonneg (a := 2) (b := 0) (j := 6) (e := 0) (by ev) le_rfl]

/-! ### The rows of a solid -/

/-- In the direction from the hub to the cap `6`, the cap `4` is closer to the line `35` on the screen than the corner `1`. -/
def Inner (L : Letters) : Prop := L.fW L.b21 (-L.d2) L.b23 < L.fl L.b21 (-L.d2) L.b23

theorem tau_eq (L : Letters) : L.t - L.tau = (1 - 1 / L.d3) * L.t := by unfold Letters.tau; ring

theorem near (S : Shape L) (h : Inner L) : Near L.p L.r L.s L.t L.k (1 - L.dlt) (1 - 1 / L.d3) := by
  have P := S.pos
  have h1 : excess L L.b23 < 0 := mul_neg_of_pos_of_neg (zero_lt_one.trans S.D3) (sub_neg.2 h)
  rw [TricappedShapeInequality.excess_eq S, tau_eq] at h1
  have h2 := neg_of_mul_neg_right h1 (mul_pos (mul_pos P.b31 P.b21) P.d1).le
  unfold Near
  linarith

/-- **The row next to the second edge**, `m · (l - p m + (p - 1 + 1 / d₁) w) ≥ 0`. -/
theorem edge_row (M : Model x L) (S : Shape L) (d2 : 1 < L.d2) (hN : ¬ IsLocallyRupert (univ.image x)) (h : Inner L) :
    0 ≤ L.dot (0, 1, 0) (1, -L.p, L.p - (1 - L.dlt)) := by
  obtain ⟨H, D⟩ := data M S
  exact outline_along_second_edge M hN H D S.ratios.st (sub_pos.2 ((div_lt_one S.pos.d2).2 d2)) (turnFactor_nonneg H (near S h))

/-- **The row next to the hub**, `m · (-e₂ l + (1 - q) m + q e₂ w) ≥ 0` with `e₂ = 1 - 1 / d₂`. -/
theorem hub_row (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) (h : 0 < (1 - 1 / L.d2) * L.s + L.q - 1) :
    0 ≤ L.dot (-(1 - 1 / L.d2), 1 - L.q, L.q * (1 - 1 / L.d2)) (0, 1, 0) := by
  obtain ⟨H, D⟩ := data M S
  rcases le_or_gt 0 (1 - L.q - (1 - 1 / L.d2) + (1 - 1 / L.d2) * (1 - 1 / L.d3) * L.q) with f | f
  · exact outline_HMlWm M hN H D h f
  · exact outline_HMlm M hN H D h (neg_pos.2 f)

theorem wide_eq (S : Shape L) : L.b31 * L.d1 * wide L.t L.k (1 - L.dlt) (1 - 1 / L.d3) = 1 + L.b32 - L.d3 - L.d1 := by
  have := S.pos.d1.ne'
  have := S.pos.d3.ne'
  have := S.pos.b31.ne'
  unfold wide Letters.t Letters.k Letters.dlt
  field_simp
  ring

/-- `d₁ + d₃ - 1 < b₃₂`. -/
theorem wide_lt (M : Model x L) (S : Shape L) (h : Inner L) : L.d1 + L.d3 - 1 < L.b32 := by
  have k := mul_pos (mul_pos S.pos.b31 S.pos.d1) (wide_pos (data M S).1 (near S h))
  rw [wide_eq S] at k
  linarith

/-- **The level row.** -/
theorem level_row (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) (h : Inner L) :
    wide L.t L.k (1 - L.dlt) (1 - 1 / L.d3) * (L.g11 - L.g13) ≤ (L.k * L.dlt - L.p * L.tau) * (L.g12 - L.g13) := by
  have P := S.pos
  have k := (levelsInTheBasePlaneOfTricappedNoperts x _ _ _ _ _ _ _ _ _ M.solid M.k1 M.k2 M.k3 S.h12.le S.h13.le S.h23.le hN).1
    (by linarith [S.h12, S.d3]) (wide_lt M S h)
  simp only [← M.g11, ← M.g12, ← M.g13] at k
  refine le_of_mul_le_mul_left ?_ (mul_pos P.b31 P.d1)
  have e : L.b31 * L.d1 * (L.k * L.dlt - L.p * L.tau) = L.b32 - L.b12 := by
    have := P.d1.ne'
    have := P.d3.ne'
    have := P.b31.ne'
    unfold Letters.k Letters.dlt Letters.p Letters.tau Letters.t
    field_simp
  rw [← mul_assoc, ← mul_assoc, wide_eq S, e]
  exact k

/-- The numbers of the next example satisfy `Shape`, `Inner`, `1 < d₁` and `1 < d₂`. -/
example : let L : Letters := ⟨11 / 10, 77 / 100, 209 / 200, 2, 4, 8 / 5, 2, 10 / 3, 8 / 3, 1, 1, 1, 0, 0, 0⟩
    Shape L ∧ 1 < L.d1 ∧ 1 < L.d2 ∧ Inner L := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [Letters.D1, Letters.D2, Letters.D3, Inner, Letters.fW, Letters.fl, Letters.fm, Letters.fH]

end MinimalityExtra.TricappedOutlineRows
