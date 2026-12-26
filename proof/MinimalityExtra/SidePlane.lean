module

public import MinimalityExtra
public import MinimalityExtra.EdgeShadowLevel
public import MinimalityExtra.ScreenAxis

/-!
# Two parallel faces with their ends on two sides of a plane

Proof of `EndsOnTwoSidesOfAPlaneIsLocallyRupert` and `EndsOnAPlaneIsLocallyRupert`. The motion is a turn about the normal `n` of the
faces plus `ε` times a second motion, tested at a view that is tilted by about `ε` (`hasInwardMotion`). An outer normal of the tilted shadow
is `a (n × u) + t (n - ε u')`. There are two kinds:

- `t > 0` at the upper face, or `t < 0` at the lower face: The vertex is on the visible chain. Here the condition is a statement on a
  polygon in the plane, with a margin that grows with the slope of the support line (`margin`, `neg_of_margin`).
- the other normals: Then the vertex is over an end of its face, and the turn decides (`neg_of_side`).
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

namespace Minimality.SidePlane

/-- Bound at a vertex over the right end. -/
theorem margin_end {xl xr yv qv xp qp ql : ℝ} (hlr : xl < xr) (hpr : xp ≤ xr) (hy : 0 < yv) (hql : 0 ≤ ql)
    (hqp : 0 < qp) (hqv : 0 ≤ qv) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ t : ℝ, t * xl + ql ≤ t * xr + qv → t * xp + qp ≤ t * xr + qv →
      c * (|t| + 1) ≤ t * yv + K * qv := by
  have hD : 0 < xr - xl := sub_pos.2 hlr
  rcases hqv.eq_or_lt with h0 | h0
  · refine Eventually.of_forall fun K => ?_
    set t₀ := qp / (xr - xl + (xr - xp) + 1) with ht₀
    have hden : 0 < xr - xl + (xr - xp) + 1 := by linarith
    have ht₀p : 0 < t₀ := div_pos hqp hden
    have e : t₀ * (xr - xl + (xr - xp) + 1) = qp := div_mul_cancel₀ _ hden.ne'
    have hm : 0 < min (yv / 2) (t₀ * yv / 2) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hm] with c hc t _ h2
    have h3 : c < yv / 2 := hc.2.trans_le (min_le_left _ _)
    have h4 : c < t₀ * yv / 2 := hc.2.trans_le (min_le_right _ _)
    have h5 : qp ≤ t * (xr - xp) := by rw [← h0] at h2; linarith
    have h6 : 0 < t := by
      by_contra! h
      linarith [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.2 hpr)]
    have h7 : t₀ ≤ t := by
      by_contra! h
      have a1 := mul_le_mul_of_nonneg_right h.le (sub_nonneg.2 hpr)
      have a2 := mul_pos ht₀p hD
      linarith
    rw [← h0, mul_zero, add_zero, abs_of_pos h6]
    have a1 := mul_le_mul_of_nonneg_right h3.le h6.le
    have a2 := mul_le_mul_of_nonneg_right h7 hy.le
    linarith
  · filter_upwards [eventually_ge_atTop (yv / (xr - xl) + 1)] with K hK
    have hden : 0 < qv / (xr - xl) + 1 := by positivity
    have hm : 0 < min yv (qv / (qv / (xr - xl) + 1)) := by positivity
    have hq1 : 0 < yv / (xr - xl) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hm, Ioo_mem_nhdsGT h0] with c hc hc' t h1 _
    have h3 : c < yv := hc.2.trans_le (min_le_left _ _)
    have h4 : c * (qv / (xr - xl) + 1) ≤ qv := by
      have := (lt_div_iff₀ hden).1 (hc.2.trans_le (min_le_right _ _)); linarith
    have hKq := mul_le_mul_of_nonneg_right hK h0.le
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      have a1 := mul_le_mul_of_nonneg_left h3.le ht
      have a2 := mul_pos hq1 h0
      linarith [hc'.2]
    · rw [abs_of_nonpos ht]
      have h5 : -t ≤ qv / (xr - xl) := by rw [le_div_iff₀ hD]; linarith
      have a1 := mul_le_mul_of_nonneg_right h5 hy.le
      have a2 := mul_le_mul_of_nonneg_left h5 hc.1.le
      have e : qv / (xr - xl) * yv = yv / (xr - xl) * qv := by ring
      linarith

/-- Bound at every vertex. -/
theorem margin_point {xl xr xv yv qv xp qp ql qr : ℝ} (hlr : xl < xr) (hv : xl ≤ xv) (hv' : xv ≤ xr)
    (hp : xl ≤ xp) (hp' : xp ≤ xr) (hl : xv = xl → yv < 0) (hr : xv = xr → 0 < yv) (hql : 0 ≤ ql) (hqr : 0 ≤ qr)
    (hqp : 0 < qp) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ t : ℝ, t * xl + ql ≤ t * xv + qv → t * xr + qr ≤ t * xv + qv →
      t * xp + qp ≤ t * xv + qv → c * (|t| + 1) ≤ t * yv + K * qv := by
  rcases lt_or_ge qv 0 with h0 | h0
  · refine Eventually.of_forall fun K => Eventually.of_forall fun c t h1 h2 _ => ?_
    exfalso
    rcases le_total 0 t with ht | ht
    · linarith [mul_nonneg ht (sub_nonneg.2 hv')]
    · linarith [mul_nonneg_of_nonpos_of_nonpos ht (sub_nonpos.2 hv)]
  rcases hv'.eq_or_lt with rfl | hv'
  · filter_upwards [margin_end hlr hp' (hr rfl) hql hqp h0] with K hK
    filter_upwards [hK] with c hc t h1 _ h3 using hc t h1 h3
  rcases hv.eq_or_lt with rfl | hv
  · filter_upwards [margin_end (xl := -xr) (xr := -xl) (xp := -xp) (neg_lt_neg hlr) (neg_le_neg hp)
      (neg_pos.2 (hl rfl)) hqr hqp h0] with K hK
    filter_upwards [hK] with c hc t _ h2 h3
    have := hc (-t) (by linarith) (by linarith)
    rw [abs_neg] at this
    linarith
  -- a vertex between the ends
  set g := min (xr - xv) (xv - xl) with hg
  have hg0 : 0 < g := lt_min (sub_pos.2 hv') (sub_pos.2 hv)
  have ht : ∀ t : ℝ, t * xl + ql ≤ t * xv + qv → t * xr + qr ≤ t * xv + qv → |t| * g ≤ qv := by
    intro t h1 h2
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      linarith [mul_le_mul_of_nonneg_left (min_le_left (xr - xv) (xv - xl)) ht]
    · rw [abs_of_nonpos ht]
      linarith [mul_le_mul_of_nonneg_left (min_le_right (xr - xv) (xv - xl)) (neg_nonneg.2 ht)]
  rcases h0.eq_or_lt with rfl | h0
  · refine Eventually.of_forall fun K => Eventually.of_forall fun c t h1 h2 h3 => ?_
    have h4 : t = 0 := by
      have := ht t h1 h2
      have h5 : |t| ≤ 0 := by
        by_contra! h
        linarith [mul_pos h hg0]
      exact abs_nonpos_iff.1 h5
    subst h4
    linarith
  · filter_upwards [eventually_ge_atTop (|yv| / g + 1)] with K hK
    have hden : 0 < qv / g + 1 := by positivity
    filter_upwards [Ioo_mem_nhdsGT (div_pos h0 hden)] with c hc t h1 h2 _
    have h4 : c * (qv / g + 1) ≤ qv := ((lt_div_iff₀ hden).1 hc.2).le
    have h5 : |t| ≤ qv / g := (le_div_iff₀ hg0).2 (ht t h1 h2)
    have a1 := mul_le_mul_of_nonneg_right hK h0.le
    have a2 := mul_le_mul_of_nonneg_right h5 (abs_nonneg yv)
    have a3 := mul_le_mul_of_nonneg_left h5 hc.1.le
    have a4 : -(|t| * |yv|) ≤ t * yv := by rw [← abs_mul]; exact neg_abs_le _
    have e : qv / g * |yv| = |yv| / g * qv := by ring
    linarith

/-- One face: the second motion pushes the visible chain inward, with a margin that grows with the slope `t`. -/
theorem margin {S : Finset ℝ³} {x y q : ℝ³ → ℝ} {l r p : ℝ³} (hl : l ∈ S) (hr : r ∈ S) (hp : p ∈ S)
    (hlr : x l < x r) (hx : ∀ v ∈ S, x l ≤ x v ∧ x v ≤ x r) (hyl : ∀ v ∈ S, x v = x l → y v < 0)
    (hyr : ∀ v ∈ S, x v = x r → 0 < y v) (hql : 0 ≤ q l) (hqr : 0 ≤ q r) (hqp : 0 < q p) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ v ∈ S, ∀ t : ℝ, (∀ w ∈ S, t * x w + q w ≤ t * x v + q v) →
      c * (|t| + 1) ≤ t * y v + K * q v := by
  have h : ∀ v ∈ S, ∀ᶠ K : ℝ in atTop, ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ t : ℝ, (∀ w ∈ S, t * x w + q w ≤ t * x v + q v) →
      c * (|t| + 1) ≤ t * y v + K * q v := fun v hv => by
    filter_upwards [margin_point hlr (hx v hv).1 (hx v hv).2 (hx p hp).1 (hx p hp).2 (hyl v hv) (hyr v hv) hql hqr hqp]
      with K hK
    filter_upwards [hK] with c hc t ht using hc t (ht l hl) (ht r hr) (ht p hp)
  filter_upwards [(eventually_all_finset S).2 h] with K hK
  exact (eventually_all_finset S).2 hK

/-- The visible chain of a face, for a small tilt `ε`. -/
theorem neg_of_margin {c N : ℝ} (hc : 0 < c) (hN : 0 < N) (μ A B : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ t P : ℝ, c * (|t| + 1) ≤ P → -(N * P) + ε * ((t + μ) * A + B) < 0 := by
  set C := |A| + |μ * A + B| + 1 with hC
  have hC0 : 0 < C := by positivity
  filter_upwards [Ioo_mem_nhdsGT (div_pos (mul_pos hN hc) hC0)] with ε hε t P hP
  have h1 : ε * C < N * c := (lt_div_iff₀ hC0).1 hε.2
  have h2 : (t + μ) * A + B ≤ C * (|t| + 1) := by
    have a1 : t * A ≤ |t| * |A| := by rw [← abs_mul]; exact le_abs_self _
    have a2 := le_abs_self (μ * A + B)
    have a3 : 0 ≤ |t| * |μ * A + B| := by positivity
    have a4 := abs_nonneg A
    have a5 := abs_nonneg t
    rw [hC]; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hε.1.le
  have h4 := mul_lt_mul_of_pos_right h1 (show 0 < |t| + 1 by positivity)
  have h5 := mul_le_mul_of_nonneg_left hP hN.le
  linarith

/-- A vertex on the far side of its face: it can only be over a right end. -/
theorem neg_of_side {N : ℝ} (hN : 0 < N) (X p g d y T A B : ℝ) (hg : 0 ≤ g) (hy : g = 0 → 0 < y) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a β : ℝ, 0 < a → 0 ≤ β → β * (1 - ε * p) ≤ a * X → a * g ≤ β * ε * d →
      -(a * N * y) + β * ε * T + ε * a * A + β * ε ^ 2 * B < 0 := by
  have e1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * |p| < 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / 2 / (|p| + 1) by positivity)] with ε hε
    have := (lt_div_iff₀ (show 0 < |p| + 1 by positivity)).1 hε.2
    linarith [hε.1]
  have hβ : ∀ {ε a β : ℝ}, 0 < ε → ε * |p| < 1 / 2 → 0 < a → 0 ≤ β → β * (1 - ε * p) ≤ a * X → β ≤ 2 * a * |X| := by
    intro ε a β h0 h1 ha hb h
    have a1 : ε * p ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (le_abs_self p) h0.le).trans h1.le
    have a2 := mul_le_mul_of_nonneg_left a1 hb
    have a3 := mul_le_mul_of_nonneg_left (le_abs_self X) ha.le
    linarith
  rcases hg.eq_or_lt with h | h
  · have hy := hy h.symm
    set C := 2 * |X| * |T| + |A| + 2 * |X| * |B| + 1 with hC
    have hC0 : 0 < C := by positivity
    filter_upwards [e1, Ioo_mem_nhdsGT (div_pos (mul_pos hN hy) hC0), Ioo_mem_nhdsGT one_pos] with ε h1 hε hε1 a β ha hb h2 _
    have h3 := hβ hε.1 h1 ha hb h2
    have h4 : ε * C < N * y := (lt_div_iff₀ hC0).1 hε.2
    have k1 : β * ε * T ≤ (2 * a * |X|) * ε * |T| :=
      (mul_le_mul_of_nonneg_left (le_abs_self T) (mul_nonneg hb hε.1.le)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hε.1.le) (abs_nonneg _))
    have k2 : ε * a * A ≤ ε * a * |A| := mul_le_mul_of_nonneg_left (le_abs_self A) (mul_nonneg hε.1.le ha.le)
    have hsq : ε ^ 2 ≤ ε := by nlinarith only [hε1.1, hε1.2]
    have k3 : β * ε ^ 2 * B ≤ (2 * a * |X|) * ε * |B| :=
      (mul_le_mul_of_nonneg_left (le_abs_self B) (mul_nonneg hb (sq_nonneg ε))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul h3 hsq (sq_nonneg ε) (by positivity)) (abs_nonneg _))
    have k4 := mul_lt_mul_of_pos_left h4 ha
    have k5 := mul_pos ha hε.1
    have k6 : a * (ε * C) = 2 * a * |X| * ε * |T| + ε * a * |A| + 2 * a * |X| * ε * |B| + a * ε := by rw [hC]; ring
    linarith
  · filter_upwards [e1, Ioo_mem_nhdsGT (show 0 < g / (2 * |X| * |d| + 1) by positivity), self_mem_nhdsWithin]
      with ε h1 hε h0 a β ha hb h2 h3
    exfalso
    have h4 := hβ hε.1 h1 ha hb h2
    have h5 := (lt_div_iff₀ (show 0 < 2 * |X| * |d| + 1 by positivity)).1 hε.2
    have k1 : β * ε * d ≤ (2 * a * |X|) * ε * |d| :=
      (mul_le_mul_of_nonneg_left (le_abs_self d) (mul_nonneg hb hε.1.le)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hε.1.le) (abs_nonneg _))
    have k2 := mul_lt_mul_of_pos_left h5 ha
    have k3 := mul_pos ha hε.1
    linarith

/-- The frame `n`, `u`, `n × u` for orthogonal `n` and `u`. -/
theorem frame {n u : ℝ³} (h : ⟪n, u⟫ = 0) (m X : ℝ³) :
    ⟪n, n⟫ * ⟪u, u⟫ * ⟪m, X⟫ = ⟪cross n u, m⟫ * ⟪cross n u, X⟫ + ⟪u, u⟫ * (⟪n, m⟫ * ⟪n, X⟫) +
      ⟪n, n⟫ * (⟪u, m⟫ * ⟪u, X⟫) := by
  have g : ⟪cross n u, m⟫ * ⟪cross n u, X⟫ = ⟪m, X⟫ * (⟪n, n⟫ * ⟪u, u⟫ - ⟪n, u⟫ * ⟪n, u⟫) -
      ⟪n, m⟫ * (⟪n, X⟫ * ⟪u, u⟫ - ⟪u, X⟫ * ⟪n, u⟫) + ⟪u, m⟫ * (⟪n, X⟫ * ⟪n, u⟫ - ⟪u, X⟫ * ⟪n, n⟫) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [h] at g
  linear_combination -g

theorem cross_side {n u : ℝ³} (h : ⟪n, u⟫ = 0) (X : ℝ³) : ⟪cross n u, cross n X⟫ = ⟪n, n⟫ * ⟪u, X⟫ := by
  have g : ⟪cross n u, cross n X⟫ = ⟪n, n⟫ * ⟪u, X⟫ - ⟪n, X⟫ * ⟪n, u⟫ := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [g, h, mul_zero, sub_zero]

theorem cross_depth (n u X : ℝ³) : ⟪u, cross n X⟫ = -⟪cross n u, X⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem cross_perp_left (n X : ℝ³) : ⟪n, cross n X⟫ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem det3_mul_normal {n u : ℝ³} (h : ⟪n, u⟫ = 0) (a b : ℝ³) :
    ⟪n, n⟫ * det3 a b u = ⟪cross n u, a⟫ * ⟪n, b⟫ - ⟪n, a⟫ * ⟪cross n u, b⟫ := by
  have g : ⟪n, n⟫ * det3 a b u = ⟪cross n u, a⟫ * ⟪n, b⟫ - ⟪n, a⟫ * ⟪cross n u, b⟫ + ⟪n, u⟫ * ⟪cross a b, n⟫ := by
    simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [g, h, zero_mul, add_zero]

/-- **Two parallel faces and a plane between their ends** (the case that the plane faces the viewer with the side of `F`). -/
theorem hasInwardMotion {V : Finset ℝ³} {n u b f₁ f₂ g₁ g₂ p q : ℝ³} {o β : ℝ} (hn : n ≠ 0) (hu : u ≠ 0)
    (hnu : ⟪n, u⟫ = 0) (hV : ∀ v ∈ V, ⟪n, v⟫ = 0 ∨ ⟪n, v⟫ = 1)
    (hf₁ : f₁ ∈ V ∧ ⟪n, f₁⟫ = 1) (hf₂ : f₂ ∈ V ∧ ⟪n, f₂⟫ = 1) (hg₁ : g₁ ∈ V ∧ ⟪n, g₁⟫ = 0) (hg₂ : g₂ ∈ V ∧ ⟪n, g₂⟫ = 0)
    (hF : ∀ v ∈ V, ⟪n, v⟫ = 1 → ⟪cross n u, f₁⟫ ≤ ⟪cross n u, v⟫ ∧ ⟪cross n u, v⟫ ≤ ⟪cross n u, f₂⟫ ∧
      (⟪cross n u, v⟫ = ⟪cross n u, f₁⟫ → ⟪u, v⟫ < o) ∧ (⟪cross n u, v⟫ = ⟪cross n u, f₂⟫ → o < ⟪u, v⟫))
    (hG : ∀ v ∈ V, ⟪n, v⟫ = 0 → ⟪cross n u, g₁⟫ ≤ ⟪cross n u, v⟫ ∧ ⟪cross n u, v⟫ ≤ ⟪cross n u, g₂⟫ ∧
      (⟪cross n u, v⟫ = ⟪cross n u, g₁⟫ → ⟪u, v⟫ < o) ∧ (⟪cross n u, v⟫ = ⟪cross n u, g₂⟫ → o < ⟪u, v⟫))
    (hb : ⟪b, n⟫ = 0) (hbu : ⟪b, u⟫ < 0) (h1 : β ≤ ⟪b, f₁⟫) (h2 : β ≤ ⟪b, f₂⟫) (h3 : ⟪b, g₁⟫ ≤ β) (h4 : ⟪b, g₂⟫ ≤ β)
    (hp : p ∈ V ∧ ⟪n, p⟫ = 1) (hbp : β < ⟪b, p⟫) (hq : q ∈ V ∧ ⟪n, q⟫ = 0) (hbq : ⟪b, q⟫ < β) :
    HasInwardMotion V := by
  classical
  have hN : 0 < ⟪n, n⟫ := real_inner_self_pos.2 hn
  have hU : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  set e := cross n u with he
  set N := ⟪n, n⟫ with hNd
  set U := ⟪u, u⟫ with hUd
  have hfr := frame hnu
  have hee : ⟪e, e⟫ = N * U := by
    have := cross_side hnu u
    rwa [← he] at this
  have hne : ⟪n, e⟫ = 0 := cross_perp_left n u
  have hue : ⟪u, e⟫ = 0 := by
    have := cross_depth n u u
    have h0 : ⟪cross n u, u⟫ = 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [h0, neg_zero] at this
    exact this
  -- the plane in the form `μ x - depth = const`
  set k := -(⟪b, u⟫ / U) with hk
  have hk0 : 0 < k := by rw [hk, ← neg_div]; exact div_pos (neg_pos.2 hbu) hU
  set μ := ⟪e, b⟫ / (N * U) / k with hμ
  have hNU : 0 < N * U := mul_pos hN hU
  have hbv : ∀ v, ⟪b, v⟫ = k * (μ * ⟪e, v⟫ - ⟪u, v⟫) := by
    intro v
    have h := hfr b v
    rw [real_inner_comm b n, hb, zero_mul, mul_zero, add_zero, real_inner_comm b u] at h
    have a1 : k * μ = ⟪e, b⟫ / (N * U) := by rw [hμ]; field_simp
    have a2 : k * (μ * ⟪e, v⟫ - ⟪u, v⟫) = k * μ * ⟪e, v⟫ - k * ⟪u, v⟫ := by ring
    rw [a2, a1, hk]
    field_simp
    linarith only [h]
  set γ := β / k with hγ
  set Q : ℝ³ → ℝ := fun v => μ * ⟪e, v⟫ - ⟪u, v⟫ - γ with hQ
  have hQb : ∀ v, k * Q v = ⟪b, v⟫ - β := by
    intro v
    have : k * γ = β := by rw [hγ]; field_simp
    rw [hbv, hQ]
    linear_combination -this
  have hQ0 : ∀ v, β ≤ ⟪b, v⟫ → 0 ≤ Q v := fun v h => by
    by_contra! h'
    linarith [mul_neg_of_pos_of_neg hk0 h', hQb v]
  have hQ0' : ∀ v, ⟪b, v⟫ ≤ β → 0 ≤ -Q v := fun v h => by
    by_contra! h'
    linarith [mul_pos hk0 (show 0 < Q v by linarith only [h']), hQb v]
  have hQp : 0 < Q p := by
    by_contra! h'
    linarith [mul_nonpos_of_nonneg_of_nonpos hk0.le h', hQb p]
  have hQq : 0 < -Q q := by
    by_contra! h'
    linarith [mul_nonneg hk0.le (show 0 ≤ Q q by linarith only [h']), hQb q]
  -- the ends of the faces are different
  have hlrF : ⟪e, f₁⟫ < ⟪e, f₂⟫ := by
    refine lt_of_le_of_ne (hF f₂ hf₂.1 hf₂.2).1 fun h => ?_
    linarith [(hF f₁ hf₁.1 hf₁.2).2.2.1 rfl, (hF f₁ hf₁.1 hf₁.2).2.2.2 h]
  have hlrG : ⟪e, g₁⟫ < ⟪e, g₂⟫ := by
    refine lt_of_le_of_ne (hG g₂ hg₂.1 hg₂.2).1 fun h => ?_
    linarith [(hG g₁ hg₁.1 hg₁.2).2.2.1 rfl, (hG g₁ hg₁.1 hg₁.2).2.2.2 h]
  -- the margins on both faces
  have mF := margin (S := V.filter fun v => ⟪n, v⟫ = 1) (x := fun v => ⟪e, v⟫) (y := fun v => ⟪u, v⟫ - o) (q := Q)
    (l := f₁) (r := f₂) (p := p) (by simpa using hf₁) (by simpa using hf₂) (by simpa using hp) hlrF
    (fun v hv => by
      obtain ⟨hv, h⟩ := mem_filter.1 hv
      exact ⟨(hF v hv h).1, (hF v hv h).2.1⟩)
    (fun v hv h' => by
      obtain ⟨hv, h⟩ := mem_filter.1 hv
      exact sub_neg.2 ((hF v hv h).2.2.1 h'))
    (fun v hv h' => by
      obtain ⟨hv, h⟩ := mem_filter.1 hv
      exact sub_pos.2 ((hF v hv h).2.2.2 h')) (hQ0 _ h1) (hQ0 _ h2) hQp
  have mG := margin (S := V.filter fun v => ⟪n, v⟫ = 0) (x := fun v => ⟪e, v⟫) (y := fun v => ⟪u, v⟫ - o)
    (q := fun v => -Q v)
    (l := g₁) (r := g₂) (p := q) (by simpa using hg₁) (by simpa using hg₂) (by simpa using hq) hlrG
    (fun v hv => by
      obtain ⟨hv, h⟩ := mem_filter.1 hv
      exact ⟨(hG v hv h).1, (hG v hv h).2.1⟩)
    (fun v hv h' => by
      obtain ⟨hv, h⟩ := mem_filter.1 hv
      exact sub_neg.2 ((hG v hv h).2.2.1 h'))
    (fun v hv h' => by
      obtain ⟨hv, h⟩ := mem_filter.1 hv
      exact sub_pos.2 ((hG v hv h).2.2.2 h')) (hQ0' _ h3) (hQ0' _ h4) hQq
  obtain ⟨K, hKF, hKG⟩ := (mF.and mG).exists
  obtain ⟨c, ⟨hcF, hcG⟩, hc⟩ := ((hKF.and hKG).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hc : 0 < c := hc
  -- the motion: a turn about `n`, and `ε` times a turn that moves points up and down
  obtain ⟨ω', hω'⟩ := ScreenAxis.exists_turn (n := n) (b := e + (N * μ) • u - (N * K) • (μ • e - u)) hn (by
    rw [real_inner_comm]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right, hne, hnu]; ring)
  set s := (o / U) • e with hs
  set r := ((-(N * μ * o) + N * K * γ) / N) • n with hr
  have hes : ⟪e, s⟫ = N * o := by rw [hs, real_inner_smul_right, hee]; field_simp
  have hns : ⟪n, s⟫ = 0 := by rw [hs, real_inner_smul_right, hne, mul_zero]
  have hus : ⟪u, s⟫ = 0 := by rw [hs, real_inner_smul_right, hue, mul_zero]
  have hnr : ⟪n, r⟫ = -(N * μ * o) + N * K * γ := by rw [hr, real_inner_smul_right, ← hNd]; field_simp
  -- its speed at a vertex
  set A : ℝ³ → ℝ := fun v => ⟪e, cross ω' v + r⟫ with hA
  set B : ℝ³ → ℝ := fun v => ⟪u, cross ω' v + r⟫ with hB
  set T : ℝ³ → ℝ := fun v => N * (μ * (⟪u, v⟫ - o) - K * Q v) with hT
  -- all conditions for a small tilt
  have evF : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v ∈ V, ∀ t P : ℝ, c * (|t| + 1) ≤ P → -(N * P) + ε * ((t + μ) * A v + -B v) < 0 :=
    (eventually_all_finset V).2 fun v _ => neg_of_margin hc hN μ (A v) (-B v)
  have evG : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v ∈ V, ∀ t P : ℝ, c * (|t| + 1) ≤ P → -(N * P) + ε * ((t + -μ) * A v + B v) < 0 :=
    (eventually_all_finset V).2 fun v _ => neg_of_margin hc hN (-μ) (A v) (B v)
  -- vertices of `F` below, and of `G` above: right and left ends
  have sF : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v ∈ V, ⟪n, v⟫ = 1 →
      (∀ a β : ℝ, 0 < a → 0 ≤ β → β * (1 - ε * (⟪u, v⟫ - ⟪u, g₁⟫)) ≤ a * (⟪e, v⟫ - ⟪e, g₁⟫) →
        a * (⟪e, f₂⟫ - ⟪e, v⟫) ≤ β * ε * (⟪u, v⟫ - ⟪u, f₂⟫) →
        -(a * N * (⟪u, v⟫ - o)) + β * ε * (-T v) + ε * a * A v + β * ε ^ 2 * B v < 0) ∧
      (∀ a β : ℝ, 0 < a → 0 ≤ β → β * (1 - ε * (⟪u, v⟫ - ⟪u, g₁⟫)) ≤ a * (⟪e, g₁⟫ - ⟪e, v⟫) →
        a * (⟪e, v⟫ - ⟪e, f₁⟫) ≤ β * ε * (⟪u, v⟫ - ⟪u, f₁⟫) →
        -(a * N * (o - ⟪u, v⟫)) + β * ε * (-T v) + ε * a * (-A v) + β * ε ^ 2 * B v < 0) := by
    refine (eventually_all_finset V).2 fun v hv => ?_
    by_cases h : ⟪n, v⟫ = 1
    · filter_upwards [neg_of_side hN _ _ _ _ _ _ _ _ (sub_nonneg.2 (hF v hv h).2.1)
        fun h0 => sub_pos.2 ((hF v hv h).2.2.2 (by linarith only [h0])),
        neg_of_side hN _ _ _ _ _ _ _ _ (sub_nonneg.2 (hF v hv h).1)
        fun h0 => sub_pos.2 ((hF v hv h).2.2.1 (by linarith only [h0]))] with ε k1 k2 _ using ⟨k1, k2⟩
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have sG : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v ∈ V, ⟪n, v⟫ = 0 →
      (∀ a β : ℝ, 0 < a → 0 ≤ β → β * (1 - ε * (⟪u, f₁⟫ - ⟪u, v⟫)) ≤ a * (⟪e, v⟫ - ⟪e, f₁⟫) →
        a * (⟪e, g₂⟫ - ⟪e, v⟫) ≤ β * ε * (⟪u, g₂⟫ - ⟪u, v⟫) →
        -(a * N * (⟪u, v⟫ - o)) + β * ε * (T v) + ε * a * A v + β * ε ^ 2 * (-B v) < 0) ∧
      (∀ a β : ℝ, 0 < a → 0 ≤ β → β * (1 - ε * (⟪u, f₁⟫ - ⟪u, v⟫)) ≤ a * (⟪e, f₁⟫ - ⟪e, v⟫) →
        a * (⟪e, v⟫ - ⟪e, g₁⟫) ≤ β * ε * (⟪u, g₁⟫ - ⟪u, v⟫) →
        -(a * N * (o - ⟪u, v⟫)) + β * ε * (T v) + ε * a * (-A v) + β * ε ^ 2 * (-B v) < 0) := by
    refine (eventually_all_finset V).2 fun v hv => ?_
    by_cases h : ⟪n, v⟫ = 0
    · filter_upwards [neg_of_side hN _ _ _ _ _ _ _ _ (sub_nonneg.2 (hG v hv h).2.1)
        fun h0 => sub_pos.2 ((hG v hv h).2.2.2 (by linarith only [h0])),
        neg_of_side hN _ _ _ _ _ _ _ _ (sub_nonneg.2 (hG v hv h).1)
        fun h0 => sub_pos.2 ((hG v hv h).2.2.1 (by linarith only [h0]))] with ε k1 k2 _ using ⟨k1, k2⟩
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have ev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v ∈ V, ∀ w ∈ V, ε * (⟪u, v⟫ - ⟪u, w⟫) < 1 := by
    refine (eventually_all_finset V).2 fun v _ => (eventually_all_finset V).2 fun w _ => ?_
    have hcont : Continuous fun ε : ℝ => ε * (⟪u, v⟫ - ⟪u, w⟫) := by fun_prop
    exact (hcont.continuousAt.eventually (gt_mem_nhds (by simp))).filter_mono nhdsWithin_le_nhds
  -- the tilted view shows three corners
  have hdet : ∀ᶠ ε : ℝ in 𝓝[>] 0, det3 (f₂ - f₁) (g₁ - f₁) (u + (ε * U / N) • n) ≠ 0 := by
    have hcont : Continuous fun ε : ℝ => det3 (f₂ - f₁) (g₁ - f₁) (u + (ε * U / N) • n) := by
      simp only [det3]; fun_prop
    refine (hcont.continuousAt.eventually_ne (x := (0 : ℝ)) ?_).filter_mono nhdsWithin_le_nhds
    simp only [zero_mul, zero_div, zero_smul, add_zero]
    intro h0
    have h := det3_mul_normal hnu (f₂ - f₁) (g₁ - f₁)
    rw [h0, inner_sub_right n, inner_sub_right n, hf₁.2, hf₂.2, hg₁.2, inner_sub_right (cross n u) f₂] at h
    rw [← he] at h
    linarith only [hlrF, h]
  obtain ⟨ε, ⟨⟨⟨⟨⟨hεF, hεG⟩, hεF'⟩, hεG'⟩, hεd⟩, hε1⟩, hε⟩ := ((((((evF.and evG).and sF).and sG).and hdet).and ev1).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hε : 0 < ε := hε
  have hw : u + (ε * U / N) • n ≠ 0 := by
    intro h
    have h' := congrArg (fun z => ⟪u, z⟫) h
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm n u, hnu, mul_zero, add_zero, inner_zero_right] at h'
    exact hU.ne' h'
  refine EdgeShadow.hasInwardMotion_of_normals (ω := -n + ε • ω') (τ := s + ε • r) hw hf₁.1 hf₂.1 hg₁.1 hεd
    fun v hv m hm hmw hmax => ?_
  -- coordinates of the normal
  set a := ⟪e, m⟫ / (N * U) with ha
  set t := ⟪n, m⟫ / N with ht
  have hum : ⟪u, m⟫ = -(ε * U * t) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_comm u m, real_inner_comm n m] at hmw
    rw [ht]; field_simp; field_simp at hmw; linarith only [hmw]
  have hmX : ∀ X, ⟪m, X⟫ = a * ⟪e, X⟫ + t * (⟪n, X⟫ - ε * ⟪u, X⟫) := by
    intro X
    have h := hfr m X
    rw [hum] at h
    have a1 : ⟪e, m⟫ = a * (N * U) := by rw [ha]; field_simp
    have a2 : ⟪n, m⟫ = t * N := by rw [ht]; field_simp
    rw [a1, a2] at h
    refine mul_left_cancel₀ hNU.ne' ?_
    linear_combination h
  have hnz : ¬ (a = 0 ∧ t = 0) := by
    rintro ⟨h, h'⟩
    have := hmX m
    rw [h, h', real_inner_self_eq_norm_sq, hm] at this
    norm_num at this
  -- the speed against the normal
  have hv1 : cross (-n + ε • ω') v + (s + ε • r) = (s - cross n v) + ε • (cross ω' v + r) := by
    ext i; fin_cases i <;> simp [cross] <;> ring
  have hev : ⟪e, s - cross n v⟫ = -(N * (⟪u, v⟫ - o)) := by
    rw [inner_sub_right, hes, cross_side hnu]; ring
  have hnv : ⟪n, s - cross n v⟫ = 0 := by rw [inner_sub_right, hns, cross_perp_left, sub_zero]
  have huv : ⟪u, s - cross n v⟫ = ⟪e, v⟫ := by rw [inner_sub_right, hus, cross_depth]; ring
  have hTv : ⟪n, cross ω' v + r⟫ = ⟪e, v⟫ + T v := by
    rw [inner_add_right, hω', hnr, hT, hQ]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    ring
  have hspeed : ⟪m, cross (-n + ε • ω') v + (s + ε • r)⟫ =
      -(a * N * (⟪u, v⟫ - o)) + t * ε * T v + ε * a * A v - t * ε ^ 2 * B v := by
    rw [hv1, inner_add_right, real_inner_smul_right, hmX, hmX, hev, hnv, huv, hTv]
    ring
  rw [hspeed]
  have hsup : ∀ y ∈ V, a * ⟪e, y⟫ + t * (⟪n, y⟫ - ε * ⟪u, y⟫) ≤ a * ⟪e, v⟫ + t * (⟪n, v⟫ - ε * ⟪u, v⟫) := fun y hy => by
    rw [← hmX, ← hmX]; exact hmax y hy
  rcases hV v hv with hv0 | hv1
  · -- a vertex of `G`
    rcases lt_or_ge t 0 with ht0 | ht0
    · -- the visible chain
      have hd : 0 < -t * ε := mul_pos (neg_pos.2 ht0) hε
      set t' := a / (-t * ε) + μ with ht'
      have ea : a = -t * ε * (t' - μ) := by rw [ht', add_sub_cancel_right, mul_div_cancel₀ _ hd.ne']
      have hm' := hcG v (by simpa using ⟨hv, hv0⟩) t' fun w hw => by
        obtain ⟨hw, hw0⟩ := mem_filter.1 hw
        have h := hsup w hw
        rw [hw0, hv0, ea] at h
        refine le_of_mul_le_mul_left ?_ hd
        simp only [hQ]
        linarith only [h]
      have h := mul_neg_of_pos_of_neg hd (hεG v hv t' _ hm')
      refine lt_of_eq_of_lt ?_ h
      rw [ea]; simp only [hT]; ring
    · have k1 := hsup f₁ hf₁.1
      have k2 := hsup g₂ hg₂.1
      have k3 := hsup g₁ hg₁.1
      rw [hf₁.2, hv0] at k1
      rw [hg₂.2, hv0] at k2
      rw [hg₁.2, hv0] at k3
      rcases lt_trichotomy a 0 with ha0 | ha0 | ha0
      · have := (hεG' v hv hv0).2 (-a) t (neg_pos.2 ha0) ht0 (by linarith only [k1]) (by linarith only [k3])
        linarith only [this]
      · refine absurd ⟨ha0, ?_⟩ hnz
        rw [ha0] at k1
        have k5 := hε1 f₁ hf₁.1 v hv
        by_contra h
        have k6 := mul_pos (lt_of_le_of_ne ht0 (Ne.symm h)) (sub_pos.2 k5)
        linarith only [k1, k6]
      · have := (hεG' v hv hv0).1 a t ha0 ht0 (by linarith only [k1]) (by linarith only [k2])
        linarith only [this]
  · rcases lt_or_ge 0 t with ht0 | ht0
    · have hd : 0 < t * ε := mul_pos ht0 hε
      set t' := a / (t * ε) - μ with ht'
      have ea : a = t * ε * (t' + μ) := by rw [ht']; field_simp; ring
      have hm' := hcF v (by simpa using ⟨hv, hv1⟩) t' fun w hw => by
        obtain ⟨hw, hw0⟩ := mem_filter.1 hw
        have h := hsup w hw
        rw [hw0, hv1, ea] at h
        refine le_of_mul_le_mul_left ?_ hd
        simp only [hQ]
        linarith only [h]
      have h := mul_neg_of_pos_of_neg hd (hεF v hv t' _ hm')
      refine lt_of_eq_of_lt ?_ h
      rw [ea]; simp only [hT]; ring
    · have k1 := hsup g₁ hg₁.1
      have k2 := hsup f₂ hf₂.1
      have k3 := hsup f₁ hf₁.1
      rw [hg₁.2, hv1] at k1
      rw [hf₂.2, hv1] at k2
      rw [hf₁.2, hv1] at k3
      rcases lt_trichotomy a 0 with ha0 | ha0 | ha0
      · have := (hεF' v hv hv1).2 (-a) (-t) (neg_pos.2 ha0) (neg_nonneg.2 ht0) (by linarith only [k1]) (by linarith only [k3])
        linarith only [this]
      · refine absurd ⟨ha0, ?_⟩ hnz
        rw [ha0] at k1
        have k5 := hε1 v hv g₁ hg₁.1
        by_contra h
        have k6 := mul_neg_of_neg_of_pos (lt_of_le_of_ne ht0 h) (sub_pos.2 k5)
        linarith only [k1, k6]
      · have := (hεF' v hv hv1).1 a (-t) ha0 (neg_nonneg.2 ht0) (by linarith only [k1]) (by linarith only [k2])
        linarith only [this]

end Minimality.SidePlane

namespace MinimalityExtra

theorem endsOnTwoSidesOfAPlaneIsLocallyRupert : EndsOnTwoSidesOfAPlaneIsLocallyRupert := by
  intro V n u b f₁ f₂ g₁ g₂ p q o β hnu hV hf₁ hf₂ hg₁ hg₂ hF hG hb hbu h1 h2 h3 h4 hp hbp hq hbq
  have hn : n ≠ 0 := by rintro rfl; simp at hf₁
  have hu : u ≠ 0 := by rintro rfl; simp at hbu
  rcases lt_or_gt_of_ne hbu with hbu | hbu
  · exact (Minimality.SidePlane.hasInwardMotion hn hu hnu hV hf₁ hf₂ hg₁ hg₂ hF hG hb hbu h1 h2 h3 h4
      hp hbp hq hbq).isLocallyRupert
  -- look from behind: left and right are exchanged
  have e : cross n (-u) = -cross n u := by ext i; fin_cases i <;> simp [cross] <;> ring
  refine (Minimality.SidePlane.hasInwardMotion (u := -u) (o := -o) hn (neg_ne_zero.2 hu) (by rw [inner_neg_right, hnu, neg_zero])
    hV hf₂ hf₁ hg₂ hg₁ (fun v hv h => ?_) (fun v hv h => ?_) hb (by rw [inner_neg_right]; linarith) h2 h1 h4 h3
    hp hbp hq hbq).isLocallyRupert
  · obtain ⟨k1, k2, k3, k4⟩ := hF v hv h
    rw [show Minimality.cross n (-u) = -cross n u from e]
    simp only [inner_neg_left, neg_le_neg_iff, neg_inj, neg_lt_neg_iff]
    exact ⟨k2, k1, k4, k3⟩
  · obtain ⟨k1, k2, k3, k4⟩ := hG v hv h
    rw [show Minimality.cross n (-u) = -cross n u from e]
    simp only [inner_neg_left, neg_le_neg_iff, neg_inj, neg_lt_neg_iff]
    exact ⟨k2, k1, k4, k3⟩

theorem endsOnAPlaneIsLocallyRupert : EndsOnAPlaneIsLocallyRupert := by
  intro V n u b f₁ f₂ g₁ g₂ o β hnu hV hf₁ hf₂ hg₁ hg₂ hF hG hb hbu h1 h2 h3 h4 ⟨x, hx, hxb⟩ ⟨y, hy, hyb⟩
    ⟨v, hv, hv1, hvb⟩ ⟨w, hw, hw0, hwb⟩
  have key : (∃ p ∈ V, ∃ q ∈ V, ⟪n, p⟫ = 1 ∧ ⟪n, q⟫ = 0 ∧ β < ⟪b, p⟫ ∧ ⟪b, q⟫ < β) ∨
      ∃ p ∈ V, ∃ q ∈ V, ⟪n, p⟫ = 1 ∧ ⟪n, q⟫ = 0 ∧ ⟪b, p⟫ < β ∧ β < ⟪b, q⟫ := by
    rcases lt_or_gt_of_ne hvb with h | h <;> rcases lt_or_gt_of_ne hwb with h' | h'
    · rcases hV y hy with hy0 | hy1
      · exact Or.inr ⟨v, hv, y, hy, hv1, hy0, h, hyb⟩
      · exact Or.inl ⟨y, hy, w, hw, hy1, hw0, hyb, h'⟩
    · exact Or.inr ⟨v, hv, w, hw, hv1, hw0, h, h'⟩
    · exact Or.inl ⟨v, hv, w, hw, hv1, hw0, h, h'⟩
    · rcases hV x hx with hx0 | hx1
      · exact Or.inl ⟨v, hv, x, hx, hv1, hx0, h, hxb⟩
      · exact Or.inr ⟨x, hx, w, hw, hx1, hw0, hxb, h'⟩
  rcases key with ⟨p, hp, q, hq, hp1, hq0, hpb, hqb⟩ | ⟨p, hp, q, hq, hp1, hq0, hpb, hqb⟩
  · exact endsOnTwoSidesOfAPlaneIsLocallyRupert V n u b f₁ f₂ g₁ g₂ p q o β hnu hV hf₁ hf₂ hg₁ hg₂ hF hG hb hbu
      h1.ge h2.ge h3.le h4.le ⟨hp, hp1⟩ hpb ⟨hq, hq0⟩ hqb
  · refine endsOnTwoSidesOfAPlaneIsLocallyRupert V n u (-b) f₁ f₂ g₁ g₂ p q o (-β) hnu hV hf₁ hf₂ hg₁ hg₂ hF hG
      ?_ ?_ ?_ ?_ ?_ ?_ ⟨hp, hp1⟩ ?_ ⟨hq, hq0⟩ ?_ <;> rw [inner_neg_left]
    · rw [hb, neg_zero]
    · exact neg_ne_zero.2 hbu
    · rw [h1]
    · rw [h2]
    · rw [h3]
    · rw [h4]
    · exact neg_lt_neg hpb
    · exact neg_lt_neg hqb

end MinimalityExtra
