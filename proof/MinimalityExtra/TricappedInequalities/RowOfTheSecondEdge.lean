module

public import MinimalityExtra.TricappedInequalities.TwoOutlineRows

@[expose] public section

/-!
# One more inequality for a tetrahedron with three caps

Let `l`, `m`, `w` be the edges from the hub to the corners `1`, `2`, `3`. If the solid is not locally Rupert, then `m · (-l + s m + t w) ≥ 0`
(`third_row`), where `s = d₂ / b₂₁` and `t = d₃ / b₃₁`.

This is a condition on outlines. Along `-l + s m + t w` the cap `6` is on the line of the edge `03` and the cap `4` is on the line of the edge `02`.
In the views next to this one the outline has the corners `0`, `3`, `1`, the cap `6` if `1 ≤ t + s (1 - 1 / d₂)`,
and the cap `4` or the corner `2`. All
turns have the right sign at the corner `2`, so the inequality follows from `row_of_orient`.
-/

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.TricappedRowOfTheSecondEdge

open Minimality.TricappedRows Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.TricappedViews
  TricappedOrdersAtOneView TricappedTwoOutlineRows

variable {x : Fin 7 → ℝ³} {L : Letters} {p q r s t k e1 e2 e3 : ℝ} {v : ℝ × ℝ × ℝ}

/-- The corner `j` is on the inner side of the side from `a` to `b`, in the views next to `-l + s m + t w`. -/
def Turn (p q r s t k e1 e2 e3 : ℝ) (v : ℝ × ℝ × ℝ) (a b j : Fin 7) : Prop :=
  LexPos (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) a b j (-1, s, t)) (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) a b j (0, 1, 0))
    (orient (N p q r s k t) (dl p q r s k t e1 e2 e3) a b j v)

/-- Evaluates a determinant of three corners. -/
local macro "ev" : tactic => `(tactic| (simp only [MinimalityExtra.TricappedTwoOutlineRows.orient, MinimalityExtra.TricappedTwoOutlineRows.N,
    MinimalityExtra.TricappedTwoOutlineRows.dl,
  MinimalityExtra.TricappedSignsAlongAHubEdge.det3c, Matrix.cons_val]; ring))

theorem turn_first {a b j : Fin 7} {e : ℝ} (h : orient (N p q r s k t) (dl p q r s k t e1 e2 e3) a b j (-1, s, t) = e) (e0 : 0 < e) :
    Turn p q r s t k e1 e2 e3 v a b j := lex_first (h ▸ e0)

theorem turn_second {a b j : Fin 7} {e f : ℝ} (h : orient (N p q r s k t) (dl p q r s k t e1 e2 e3) a b j (-1, s, t) = e)
    (g : orient (N p q r s k t) (dl p q r s k t e1 e2 e3) a b j (0, 1, 0) = f) (e0 : 0 ≤ e) (f0 : 0 < f) :
    Turn p q r s t k e1 e2 e3 v a b j := lex_second (h ▸ e0) (g ▸ f0)

theorem turn_third {a b j : Fin 7} (h : orient (N p q r s k t) (dl p q r s k t e1 e2 e3) a b j (-1, s, t) = 0)
    (g : orient (N p q r s k t) (dl p q r s k t e1 e2 e3) a b j (0, 1, 0) = 0)
    (i : orient (N p q r s k t) (dl p q r s k t e1 e2 e3) a b j v = 1) : Turn p q r s t k e1 e2 e3 v a b j :=
  lex_third h.ge g.ge (i ▸ one_pos)

theorem turn_le {a b c : Fin 7} {e : ℝ} (h : orient (N p q r s k t) (dl p q r s k t e1 e2 e3) a b c (0, 1, 0) = e) (e0 : 0 ≤ e) :
    0 ≤ orient (N p q r s k t) (dl p q r s k t e1 e2 e3) a b c (0, 1, 0) := h ▸ e0

/-! ### Signs of the factors -/

theorem es_pos (H : Par p q r s t k e1 e2 e3) (cM : 1 ≤ e2 * s + t) : 0 < e2 * s := by linarith [H.tq, H.q1]

theorem kt_pos (H : Par p q r s t k e1 e2 e3) : 0 < k + t * (1 - e3) := add_pos H.k0 (mul_pos H.t0 (sub_pos.2 H.e31))

theorem f_Mm (H : Par p q r s t k e1 e2 e3) (st : 1 ≤ s + t) : 0 < r * (s + t - 1) + t * (1 - e2) :=
  add_pos_of_nonneg_of_pos (mul_nonneg H.r0.le (sub_nonneg.2 st)) (mul_pos H.t0 (sub_pos.2 H.e21))

theorem f_MW (H : Par p q r s t k e1 e2 e3) (st : 1 ≤ s + t) :
    0 < (s + t - 1) * (k * r - t) + (k + s) * t * (1 - e2) + (r * s + t) * t * (1 - e3) :=
  add_pos (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 st) (sub_pos.2 H.tT).le)
    (mul_pos (mul_pos (add_pos H.k0 H.s0) H.t0) (sub_pos.2 H.e21)))
    (mul_pos (mul_pos (add_pos (mul_pos H.r0 H.s0) H.t0) H.t0) (sub_pos.2 H.e31))

theorem f_ML (H : Par p q r s t k e1 e2 e3) (st : 1 ≤ s + t) (cM : 1 ≤ e2 * s + t) :
    0 < p * r * (s + t - 1) + (1 - e1) * (r * s + t) + p * t * (1 - e2) + q * (e2 * s + t - 1) := by
  have p0 := H.s0.trans H.sp
  have h1 := mul_nonneg (mul_pos p0 H.r0).le (sub_nonneg.2 st)
  have h2 := mul_pos (sub_pos.2 H.e11) (add_pos (mul_pos H.r0 H.s0) H.t0)
  have h3 := mul_pos (mul_pos p0 H.t0) (sub_pos.2 H.e21)
  have h4 := mul_nonneg (H.t0.trans H.tq).le (sub_nonneg.2 cM)
  linarith

theorem f_lw (H : Par p q r s t k e1 e2 e3) (st : 1 ≤ s + t) : 0 < k * (s + t - 1) + s * t * (1 - e3) :=
  add_pos_of_nonneg_of_pos (mul_nonneg H.k0.le (sub_nonneg.2 st)) (mul_pos (mul_pos H.s0 H.t0) (sub_pos.2 H.e31))

theorem f_WL (H : Par p q r s t k e1 e2 e3) (st : 1 ≤ s + t) (cW : 1 ≤ e3 * t + s) :
    0 < k * q * (s + t - 1) + (1 - e1) * (t * (k + s)) + q * (s * t) * (1 - e3) + p * t * (e3 * t + s - 1) := by
  have q0 := H.t0.trans H.tq
  have h1 := mul_nonneg (mul_pos H.k0 q0).le (sub_nonneg.2 st)
  have h2 := mul_pos (sub_pos.2 H.e11) (mul_pos H.t0 (add_pos H.k0 H.s0))
  have h3 := mul_pos (mul_pos q0 (mul_pos H.s0 H.t0)) (sub_pos.2 H.e31)
  have h4 := mul_nonneg (mul_pos (H.s0.trans H.sp) H.t0).le (sub_nonneg.2 cW)
  linarith

theorem f_lL (H : Par p q r s t k e1 e2 e3) (st : 1 ≤ s + t) : 0 < p * (s + t - 1) + s * (1 - e1) :=
  add_pos_of_nonneg_of_pos (mul_nonneg (H.s0.trans H.sp).le (sub_nonneg.2 st)) (mul_pos H.s0 (sub_pos.2 H.e11))

theorem f_mL (H : Par p q r s t k e1 e2 e3) (st : 1 ≤ s + t) : 0 < q * (s + t - 1) + t * (1 - e1) :=
  add_pos_of_nonneg_of_pos (mul_nonneg (H.t0.trans H.tq).le (sub_nonneg.2 st)) (mul_pos H.t0 (sub_pos.2 H.e11))

theorem f_turn (H : Par p q r s t k e1 e2 e3) : 0 < (k * r - t) + r * t * (1 - e3) + t * (1 - e2) := by
  linarith [H.tT, mul_pos (mul_pos H.r0 H.t0) (sub_pos.2 H.e31), mul_pos H.t0 (sub_pos.2 H.e21)]

/-! ### The corners and the sides -/

theorem Hw_l (H : Par p q r s t k e1 e2 e3) : Turn p q r s t k e1 e2 e3 v 0 3 1 :=
  turn_first (e := s) (by ev) (H.s0)

theorem Hw_m : Turn p q r s t k e1 e2 e3 v 0 3 2 :=
  turn_first (e := 1) (by ev) (one_pos)

theorem Hw_W (H : Par p q r s t k e1 e2 e3) : Turn p q r s t k e1 e2 e3 v 0 3 4 :=
  turn_first (e := k + s) (by ev) (add_pos H.k0 H.s0)

theorem Hw_L (H : Par p q r s t k e1 e2 e3) : Turn p q r s t k e1 e2 e3 v 0 3 5 :=
  turn_first (e := p - s) (by ev) (sub_pos.2 H.sp)

theorem Hw_M : Turn p q r s t k e1 e2 e3 v 0 3 6 :=
  turn_second (e := 0) (f := 1) (by ev) (by ev) (le_rfl) (one_pos)

theorem wM_H : Turn p q r s t k e1 e2 e3 v 3 6 0 :=
  turn_second (e := 0) (f := 1) (by ev) (by ev) (le_rfl) (one_pos)

theorem wM_l (H : Par p q r s t k e1 e2 e3) (cM : 1 ≤ e2 * s + t) : Turn p q r s t k e1 e2 e3 v 3 6 1 :=
  turn_second (e := s * (e2 * s + t - 1)) (f := e2 * s) (by ev) (by ev) (mul_nonneg H.s0.le (sub_nonneg.2 cM)) (es_pos H cM)

theorem wM_m (cM : 1 ≤ e2 * s + t) : Turn p q r s t k e1 e2 e3 v 3 6 2 :=
  turn_second (e := e2 * s + t - 1) (f := 1) (by ev) (by ev) (sub_nonneg.2 cM) (one_pos)

theorem wM_W (H : Par p q r s t k e1 e2 e3) (cM : 1 ≤ e2 * s + t) : Turn p q r s t k e1 e2 e3 v 3 6 4 :=
  turn_second (e := (k + s) * (e2 * s + t - 1)) (f := e2 * s + (k + t * (1 - e3))) (by
      ev) (by ev) (mul_nonneg (add_pos H.k0 H.s0).le (sub_nonneg.2 cM)) (add_pos (es_pos H cM) (kt_pos H))

theorem wM_L (H : Par p q r s t k e1 e2 e3) (cM : 1 ≤ e2 * s + t) : Turn p q r s t k e1 e2 e3 v 3 6 5 :=
  turn_second (e := (p - s) * (e2 * s + t - 1)) (f := 1 - e1 + (p - s) + s * (1 - e2)) (by
      ev) (by ev) (mul_nonneg (sub_pos.2 H.sp).le (sub_nonneg.2 cM)) (by linarith [H.e11, H.sp, mul_pos H.s0 (sub_pos.2 H.e21)])

theorem Ml_H (H : Par p q r s t k e1 e2 e3) : Turn p q r s t k e1 e2 e3 v 6 1 0 :=
  turn_first (e := s * (r * s + t)) (by ev) (mul_pos H.s0 (add_pos (mul_pos H.r0 H.s0) H.t0))

theorem Ml_m (H : Par p q r s t k e1 e2 e3) (st : 1 ≤ s + t) : Turn p q r s t k e1 e2 e3 v 6 1 2 :=
  turn_first (e := s * (r * (s + t - 1) + t * (1 - e2))) (by ev) (mul_pos H.s0 (f_Mm H st))

theorem Ml_w (H : Par p q r s t k e1 e2 e3) (cM : 1 ≤ e2 * s + t) : Turn p q r s t k e1 e2 e3 v 6 1 3 :=
  turn_second (e := s * (e2 * s + t - 1)) (f := e2 * s) (by ev) (by ev) (mul_nonneg H.s0.le (sub_nonneg.2 cM)) (es_pos H cM)

theorem Ml_W (H : Par p q r s t k e1 e2 e3) (st : 1 ≤ s + t) : Turn p q r s t k e1 e2 e3 v 6 1 4 :=
  turn_first (e := s * ((s + t - 1) * (k * r - t) + (k + s) * t * (1 - e2) + (r * s + t) * t * (1 - e3))) (by ev) (mul_pos H.s0 (f_MW H st))

theorem Ml_L (H : Par p q r s t k e1 e2 e3) (st : 1 ≤ s + t) (cM : 1 ≤ e2 * s + t) : Turn p q r s t k e1 e2 e3 v 6 1 5 :=
  turn_first (e := s * (p * r * (s + t - 1) + (1 - e1) * (r * s + t) + p * t * (1 - e2) + q * (e2 * s + t - 1))) (by ev) (mul_pos H.s0 (f_ML H st cM))

theorem lW_H (H : Par p q r s t k e1 e2 e3) : Turn p q r s t k e1 e2 e3 v 1 4 0 :=
  turn_first (e := t * (k + s)) (by ev) (mul_pos H.t0 (add_pos H.k0 H.s0))

theorem lW_m (H : Par p q r s t k e1 e2 e3) (cW : 1 ≤ e3 * t + s) : Turn p q r s t k e1 e2 e3 v 1 4 2 :=
  turn_second (e := t * (e3 * t + s - 1)) (f := t) (by ev) (by ev) (mul_nonneg H.t0.le (sub_nonneg.2 cW)) (H.t0)

theorem lW_w (H : Par p q r s t k e1 e2 e3) (st : 1 ≤ s + t) : Turn p q r s t k e1 e2 e3 v 1 4 3 :=
  turn_first (e := k * (s + t - 1) + s * t * (1 - e3)) (by ev) (f_lw H st)

theorem lW_L (H : Par p q r s t k e1 e2 e3) (st : 1 ≤ s + t) (cW : 1 ≤ e3 * t + s) : Turn p q r s t k e1 e2 e3 v 1 4 5 :=
  turn_first (e := k * q * (s + t - 1) + (1 - e1) * (t * (k + s)) + q * (s * t) * (1 - e3) + p * t * (e3 * t + s - 1)) (by ev) (f_WL H st cW)

theorem lW_M (H : Par p q r s t k e1 e2 e3) (st : 1 ≤ s + t) : Turn p q r s t k e1 e2 e3 v 1 4 6 :=
  turn_first (e := s * ((s + t - 1) * (k * r - t) + (k + s) * t * (1 - e2) + (r * s + t) * t * (1 - e3))) (by ev) (mul_pos H.s0 (f_MW H st))

theorem wl_H (H : Par p q r s t k e1 e2 e3) : Turn p q r s t k e1 e2 e3 v 3 1 0 :=
  turn_first (e := s) (by ev) (H.s0)

theorem wl_m (st : 1 ≤ s + t) : Turn p q r s t k e1 e2 e3 v 3 1 2 :=
  turn_second (e := s + t - 1) (f := 1) (by ev) (by ev) (sub_nonneg.2 st) (one_pos)

theorem wl_W (H : Par p q r s t k e1 e2 e3) (st : 1 ≤ s + t) : Turn p q r s t k e1 e2 e3 v 3 1 4 :=
  turn_first (e := k * (s + t - 1) + s * t * (1 - e3)) (by ev) (f_lw H st)

theorem wl_L (H : Par p q r s t k e1 e2 e3) (st : 1 ≤ s + t) : Turn p q r s t k e1 e2 e3 v 3 1 5 :=
  turn_first (e := p * (s + t - 1) + s * (1 - e1)) (by ev) (f_lL H st)

theorem wl_M (H : Par p q r s t k e1 e2 e3) (cM : e2 * s + t < 1) : Turn p q r s t k e1 e2 e3 v 3 1 6 :=
  turn_first (e := s * (1 - (e2 * s + t))) (by ev) (mul_pos H.s0 (sub_pos.2 cM))

theorem lm_H (H : Par p q r s t k e1 e2 e3) : Turn p q r s t k e1 e2 e3 v 1 2 0 :=
  turn_first (e := t) (by ev) (H.t0)

theorem lm_w (st : 1 ≤ s + t) : Turn p q r s t k e1 e2 e3 v 1 2 3 :=
  turn_second (e := s + t - 1) (f := 1) (by ev) (by ev) (sub_nonneg.2 st) (one_pos)

theorem lm_W (H : Par p q r s t k e1 e2 e3) (cW : e3 * t + s < 1) : Turn p q r s t k e1 e2 e3 v 1 2 4 :=
  turn_first (e := t * (1 - (e3 * t + s))) (by ev) (mul_pos H.t0 (sub_pos.2 cW))

theorem lm_L (H : Par p q r s t k e1 e2 e3) (st : 1 ≤ s + t) : Turn p q r s t k e1 e2 e3 v 1 2 5 :=
  turn_first (e := q * (s + t - 1) + t * (1 - e1)) (by ev) (f_mL H st)

theorem lm_M (H : Par p q r s t k e1 e2 e3) (st : 1 ≤ s + t) : Turn p q r s t k e1 e2 e3 v 1 2 6 :=
  turn_first (e := s * (r * (s + t - 1) + t * (1 - e2))) (by ev) (mul_pos H.s0 (f_Mm H st))

theorem mH_l (H : Par p q r s t k e1 e2 e3) : Turn p q r s t k e1 e2 e3 v 2 0 1 :=
  turn_first (e := t) (by ev) (H.t0)

theorem mH_w : Turn p q r s t k e1 e2 e3 v 2 0 3 :=
  turn_first (e := 1) (by ev) (one_pos)

theorem mH_W : Turn p q r s t k e1 e2 e3 (0, 0, 1) 2 0 4 :=
  turn_third (by ev) (by ev) (by ev)

theorem mH_L (H : Par p q r s t k e1 e2 e3) : Turn p q r s t k e1 e2 e3 v 2 0 5 :=
  turn_first (e := q - t) (by ev) (sub_pos.2 H.tq)

theorem mH_M (H : Par p q r s t k e1 e2 e3) : Turn p q r s t k e1 e2 e3 v 2 0 6 :=
  turn_first (e := r * s + t) (by ev) (add_pos (mul_pos H.r0 H.s0) H.t0)

theorem WH_l (H : Par p q r s t k e1 e2 e3) : Turn p q r s t k e1 e2 e3 v 4 0 1 :=
  turn_first (e := t * (k + s)) (by ev) (mul_pos H.t0 (add_pos H.k0 H.s0))

theorem WH_m : Turn p q r s t k e1 e2 e3 (0, 0, -1) 4 0 2 :=
  turn_third (by ev) (by ev) (by ev)

theorem WH_w (H : Par p q r s t k e1 e2 e3) : Turn p q r s t k e1 e2 e3 v 4 0 3 :=
  turn_first (e := k + s) (by ev) (add_pos H.k0 H.s0)

theorem WH_L (H : Par p q r s t k e1 e2 e3) : Turn p q r s t k e1 e2 e3 v 4 0 5 :=
  turn_first (e := (k + s) * (q - t)) (by ev) (mul_pos (add_pos H.k0 H.s0) (sub_pos.2 H.tq))

theorem WH_M (H : Par p q r s t k e1 e2 e3) : Turn p q r s t k e1 e2 e3 v 4 0 6 :=
  turn_first (e := (k + s) * (r * s + t)) (by ev) (mul_pos (add_pos H.k0 H.s0) (add_pos (mul_pos H.r0 H.s0) H.t0))

/-! ### The outlines -/

/-- The outline `HwMlW`. -/
theorem outline_HwMlW (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (st : 1 ≤ s + t) (cM : 1 ≤ e2 * s + t) (cW : 1 ≤ e3 * t + s) : 0 ≤ L.dot (-1, s, t) (0, 1, 0) := by
  refine row_of_orient M hN _ _ H.dl_pos D (n := 2) ![0, 3, 6, 1, 4] (by decide) _ _ (0, 0, -1) (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun h _ => absurd rfl h,
      fun _ _ => Hw_l H,
      fun _ _ => Hw_m,
      fun _ h => absurd rfl h,
      fun _ _ => Hw_W H,
      fun _ _ => Hw_L H,
      fun _ _ => Hw_M,
      fun _ _ => wM_H,
      fun _ _ => wM_l H cM,
      fun _ _ => wM_m cM,
      fun h _ => absurd rfl h,
      fun _ _ => wM_W H cM,
      fun _ _ => wM_L H cM,
      fun _ h => absurd rfl h,
      fun _ _ => Ml_H H,
      fun _ h => absurd rfl h,
      fun _ _ => Ml_m H st,
      fun _ _ => Ml_w H cM,
      fun _ _ => Ml_W H st,
      fun _ _ => Ml_L H st cM,
      fun h _ => absurd rfl h,
      fun _ _ => lW_H H,
      fun h _ => absurd rfl h,
      fun _ _ => lW_m H cW,
      fun _ _ => lW_w H st,
      fun _ h => absurd rfl h,
      fun _ _ => lW_L H st cW,
      fun _ _ => lW_M H st,
      fun _ h => absurd rfl h,
      fun _ _ => WH_l H,
      fun _ _ => WH_m,
      fun _ _ => WH_w H,
      fun h _ => absurd rfl h,
      fun _ _ => WH_L H,
      fun _ _ => WH_M H]
  · fin_cases i
    exacts [turn_le (a := 0) (b := 3) (c := 6) (e := 1) (by ev) (zero_le_one),
      turn_le (a := 3) (b := 6) (c := 1) (e := e2 * s) (by ev) (mul_nonneg H.e20 H.s0.le),
      turn_le (a := 6) (b := 1) (c := 4) (e := s * ((k * r - t) + r * t * (1 - e3) + t * (1 - e2))) (by ev) ((mul_pos H.s0 (f_turn H)).le),
      turn_le (a := 1) (b := 4) (c := 0) (e := t) (by ev) (H.t0.le),
      turn_le (a := 4) (b := 0) (c := 3) (e := 1) (by ev) (zero_le_one)]

/-- The outline `HwMlm`. -/
theorem outline_HwMlm (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (st : 1 ≤ s + t) (cM : 1 ≤ e2 * s + t) (cW : e3 * t + s < 1) : 0 ≤ L.dot (-1, s, t) (0, 1, 0) := by
  refine row_of_orient M hN _ _ H.dl_pos D (n := 2) ![0, 3, 6, 1, 2] (by decide) _ _ (0, 0, 1) (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun h _ => absurd rfl h,
      fun _ _ => Hw_l H,
      fun _ _ => Hw_m,
      fun _ h => absurd rfl h,
      fun _ _ => Hw_W H,
      fun _ _ => Hw_L H,
      fun _ _ => Hw_M,
      fun _ _ => wM_H,
      fun _ _ => wM_l H cM,
      fun _ _ => wM_m cM,
      fun h _ => absurd rfl h,
      fun _ _ => wM_W H cM,
      fun _ _ => wM_L H cM,
      fun _ h => absurd rfl h,
      fun _ _ => Ml_H H,
      fun _ h => absurd rfl h,
      fun _ _ => Ml_m H st,
      fun _ _ => Ml_w H cM,
      fun _ _ => Ml_W H st,
      fun _ _ => Ml_L H st cM,
      fun h _ => absurd rfl h,
      fun _ _ => lm_H H,
      fun h _ => absurd rfl h,
      fun _ h => absurd rfl h,
      fun _ _ => lm_w st,
      fun _ _ => lm_W H cW,
      fun _ _ => lm_L H st,
      fun _ _ => lm_M H st,
      fun _ h => absurd rfl h,
      fun _ _ => mH_l H,
      fun h _ => absurd rfl h,
      fun _ _ => mH_w,
      fun _ _ => mH_W,
      fun _ _ => mH_L H,
      fun _ _ => mH_M H]
  · fin_cases i
    exacts [turn_le (a := 0) (b := 3) (c := 6) (e := 1) (by ev) (zero_le_one),
      turn_le (a := 3) (b := 6) (c := 1) (e := e2 * s) (by ev) (mul_nonneg H.e20 H.s0.le),
      turn_le (a := 6) (b := 1) (c := 2) (e := r * s) (by ev) ((mul_pos H.r0 H.s0).le),
      turn_le (a := 1) (b := 2) (c := 0) (e := 0) (by ev) (le_rfl),
      turn_le (a := 2) (b := 0) (c := 3) (e := 0) (by ev) (le_rfl)]

/-- The outline `HwlW`. -/
theorem outline_HwlW (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (st : 1 ≤ s + t) (cM : e2 * s + t < 1) (cW : 1 ≤ e3 * t + s) : 0 ≤ L.dot (-1, s, t) (0, 1, 0) := by
  refine row_of_orient M hN _ _ H.dl_pos D (n := 1) ![0, 3, 1, 4] (by decide) _ _ (0, 0, -1) (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun h _ => absurd rfl h,
      fun _ _ => Hw_l H,
      fun _ _ => Hw_m,
      fun _ h => absurd rfl h,
      fun _ _ => Hw_W H,
      fun _ _ => Hw_L H,
      fun _ _ => Hw_M,
      fun _ _ => wl_H H,
      fun _ h => absurd rfl h,
      fun _ _ => wl_m st,
      fun h _ => absurd rfl h,
      fun _ _ => wl_W H st,
      fun _ _ => wl_L H st,
      fun _ _ => wl_M H cM,
      fun _ _ => lW_H H,
      fun h _ => absurd rfl h,
      fun _ _ => lW_m H cW,
      fun _ _ => lW_w H st,
      fun _ h => absurd rfl h,
      fun _ _ => lW_L H st cW,
      fun _ _ => lW_M H st,
      fun _ h => absurd rfl h,
      fun _ _ => WH_l H,
      fun _ _ => WH_m,
      fun _ _ => WH_w H,
      fun h _ => absurd rfl h,
      fun _ _ => WH_L H,
      fun _ _ => WH_M H]
  · fin_cases i
    exacts [turn_le (a := 0) (b := 3) (c := 1) (e := 1) (by ev) (zero_le_one),
      turn_le (a := 3) (b := 1) (c := 4) (e := k + t * (1 - e3)) (by ev) ((kt_pos H).le),
      turn_le (a := 1) (b := 4) (c := 0) (e := t) (by ev) (H.t0.le),
      turn_le (a := 4) (b := 0) (c := 3) (e := 1) (by ev) (zero_le_one)]

/-- The outline `Hwlm`. -/
theorem outline_Hwlm (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) (H : Par p q r s t k e1 e2 e3)
    (D : Coords x p q r s t k e1 e2 e3) (st : 1 ≤ s + t) (cM : e2 * s + t < 1) (cW : e3 * t + s < 1) : 0 ≤ L.dot (-1, s, t) (0, 1, 0) := by
  refine row_of_orient M hN _ _ H.dl_pos D (n := 1) ![0, 3, 1, 2] (by decide) _ _ (0, 0, 1) (fun i j => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j
    exacts [fun h _ => absurd rfl h,
      fun _ _ => Hw_l H,
      fun _ _ => Hw_m,
      fun _ h => absurd rfl h,
      fun _ _ => Hw_W H,
      fun _ _ => Hw_L H,
      fun _ _ => Hw_M,
      fun _ _ => wl_H H,
      fun _ h => absurd rfl h,
      fun _ _ => wl_m st,
      fun h _ => absurd rfl h,
      fun _ _ => wl_W H st,
      fun _ _ => wl_L H st,
      fun _ _ => wl_M H cM,
      fun _ _ => lm_H H,
      fun h _ => absurd rfl h,
      fun _ h => absurd rfl h,
      fun _ _ => lm_w st,
      fun _ _ => lm_W H cW,
      fun _ _ => lm_L H st,
      fun _ _ => lm_M H st,
      fun _ h => absurd rfl h,
      fun _ _ => mH_l H,
      fun h _ => absurd rfl h,
      fun _ _ => mH_w,
      fun _ _ => mH_W,
      fun _ _ => mH_L H,
      fun _ _ => mH_M H]
  · fin_cases i
    exacts [turn_le (a := 0) (b := 3) (c := 1) (e := 1) (by ev) (zero_le_one),
      turn_le (a := 3) (b := 1) (c := 2) (e := 1) (by ev) (zero_le_one),
      turn_le (a := 1) (b := 2) (c := 0) (e := 0) (by ev) (le_rfl),
      turn_le (a := 2) (b := 0) (c := 3) (e := 0) (by ev) (le_rfl)]

/-- **The third row**, `m · (-l + s m + t w) ≥ 0`. -/
theorem third_row (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) : 0 ≤ L.dot (-1, L.s, L.t) (0, 1, 0) := by
  obtain ⟨H, D⟩ := data M S
  have st := S.ratios.st
  rcases le_or_gt 1 ((1 - 1 / L.d2) * L.s + L.t) with cM | cM <;> rcases le_or_gt 1 ((1 - 1 / L.d3) * L.t + L.s) with cW | cW
  · exact outline_HwMlW M hN H D st cM cW
  · exact outline_HwMlm M hN H D st cM cW
  · exact outline_HwlW M hN H D st cM cW
  · exact outline_Hwlm M hN H D st cM cW

/-- The conditions on the ratios can be satisfied. -/
example : Par (7 / 10) (19 / 20) (4 / 5) (1 / 2) (3 / 5) (4 / 5) (1 / 11) (1 / 2) (1 / 2) ∧ (1 : ℝ) ≤ 1 / 2 + 3 / 5 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num

end MinimalityExtra.TricappedRowOfTheSecondEdge
