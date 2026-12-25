module

public import MinimalityExtra.LeverPentagon

/-!
# Views next to the base plane of a tetrahedron with three caps

The hub is `0`, the base is `ijk`, and the caps `p`, `q`, `r` are opposite to `i`, `j`, `k`. With the hub as the origin, the cap `p` is `(-d i • x i + b i j • x j + b i k • x k) / D`, where
`D = 1 - d i + b i j + b i k`, and `d`, `b`, `D` are positive. The convex edge `0k` gives `d i * d j < b i j * b j i` (`Tent`). Let `T i j = b i j / d i`.

A view is given by two numbers `α`, `β`: On the screen, with the hub as the origin, the corner `j` is at `α x i + β x k`. For `α + β = 1` the view is in the base plane, and for `α + β` a little less
than 1 the corner `j` is hidden. Then the outline can be read off from the signs of the coordinates of the caps.

* `triangle`: The outline `0ik`. `folds`: So `1 ≤ 1 / T i j + 1 / T k j`, if the solid is not locally Rupert. `one_lt_D`: Then `1 < D`.
* `quad`: The outline `i k p 0`. It has one hill unless `i` and `p` are above `k` and the hub. The other alternating order is impossible for every metric.
* `interval`: The limits in the base plane.
* `tie`: If `1 < T k j` and `1 < T j k`, then `x i` and `x p` have equal scalar products with `x j` and `x k`.
* `no_cycle`: If `1 < T k j`, `1 < T j i` and `1 < T i k`, then the solid is locally Rupert. The last view has the outline `k j r 0 q`, next to the edge `ik` (`pent`).
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.TricappedInterval

/-! ### Coordinates -/

/-- The common denominator of the coordinates of the cap opposite to `i`. -/
noncomputable def D (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (i j k : Fin 7) : ℝ := 1 - d i + b i j + b i k

/-- `p` is a cap on the face `0jk` of the tetrahedron `0ijk`. -/
structure Cap (x : Fin 7 → ℝ³) (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (i j k p : Fin 7) : Prop where
  d0 : 0 < d i
  b0 : 0 < b i j
  b1 : 0 < b i k
  D0 : 0 < D d b i j k
  eq : D d b i j k • (x p - x 0) = -(d i) • (x i - x 0) + b i j • (x j - x 0) + b i k • (x k - x 0)

/-- The tetrahedron `0ijk` with the caps `p`, `q`, `r` opposite to `i`, `j`, `k`. -/
structure Tent (x : Fin 7 → ℝ³) (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (i j k p q r : Fin 7) : Prop where
  nodup : [0, i, j, k, p, q, r].Nodup
  cover : ∀ l, l ∈ [0, i, j, k, p, q, r]
  dual : ∃ e f g : ℝ³, (⟪e, x i - x 0⟫ = 1 ∧ ⟪e, x j - x 0⟫ = 0 ∧ ⟪e, x k - x 0⟫ = 0) ∧
    (⟪f, x i - x 0⟫ = 0 ∧ ⟪f, x j - x 0⟫ = 1 ∧ ⟪f, x k - x 0⟫ = 0) ∧ (⟪g, x i - x 0⟫ = 0 ∧ ⟪g, x j - x 0⟫ = 0 ∧ ⟪g, x k - x 0⟫ = 1)
  span : ∀ y : ℝ³, ∃ s t r : ℝ, y = s • (x i - x 0) + t • (x j - x 0) + r • (x k - x 0)
  ci : Cap x d b i j k p
  cj : Cap x d b j i k q
  ck : Cap x d b k i j r
  ij : d i * d j < b i j * b j i
  ik : d i * d k < b i k * b k i
  jk : d j * d k < b j k * b k j

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {i j k p q r : Fin 7}

theorem D_symm : D d b i j k = D d b i k j := by simp only [D]; ring

theorem Cap.symm (h : Cap x d b i j k p) : Cap x d b i k j p :=
  ⟨h.d0, h.b1, h.b0, D_symm (d := d) (b := b) ▸ h.D0, by rw [← D_symm, h.eq]; abel⟩

theorem Tent.swap (H : Tent x d b i j k p q r) : Tent x d b k j i r q p := by
  obtain ⟨e, f, g, ⟨e1, e2, e3⟩, ⟨f1, f2, f3⟩, g1, g2, g3⟩ := H.dual
  refine ⟨?_, fun l => ?_, ⟨g, f, e, ⟨g3, g2, g1⟩, ⟨f3, f2, f1⟩, e3, e2, e1⟩, fun y => ?_, H.ck.symm, H.cj.symm, H.ci.symm, ?_, ?_, ?_⟩
  · have := H.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at this ⊢
    grind
  · have := H.cover l
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  · obtain ⟨s, t, r, h⟩ := H.span y
    exact ⟨r, t, s, by rw [h]; abel⟩
  · linarith [H.jk]
  · linarith [H.ik]
  · linarith [H.ij]

theorem Tent.rot (H : Tent x d b i j k p q r) : Tent x d b k i j r p q := by
  obtain ⟨e, f, g, ⟨e1, e2, e3⟩, ⟨f1, f2, f3⟩, g1, g2, g3⟩ := H.dual
  refine ⟨?_, fun l => ?_, ⟨g, e, f, ⟨g3, g1, g2⟩, ⟨e3, e1, e2⟩, f3, f1, f2⟩, fun y => ?_, H.ck, H.ci.symm, H.cj.symm, ?_, ?_, H.ij⟩
  · have := H.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at this ⊢
    grind
  · have := H.cover l
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  · obtain ⟨s, t, r, h⟩ := H.span y
    exact ⟨r, s, t, by rw [h]; abel⟩
  · linarith [H.ik]
  · linarith [H.jk]

theorem Tent.all (H : Tent x d b i j k p q r) {P : Fin 7 → Prop} (h0 : P 0) (h1 : P i) (h2 : P j) (h3 : P k) (h4 : P p) (h5 : P q) (h6 : P r) :
    ∀ l, P l := by
  intro l
  have := H.cover l
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h | h | h | h <;> rw [h] <;> assumption

/-! ### Views next to the base -/

/-- The view in which the corner `j` is at `α x i + β x k`, seen from the hub. -/
noncomputable def view (x : Fin 7 → ℝ³) (i j k : Fin 7) (α β : ℝ) : ℝ³ := (x j - x 0) - α • (x i - x 0) - β • (x k - x 0)

theorem view_symm (α β : ℝ) : view x k j i β α = view x i j k α β := by simp only [view]; abel

theorem Tent.view_ne (H : Tent x d b i j k p q r) (α β : ℝ) : view x i j k α β ≠ 0 := by
  obtain ⟨e, f, g, -, ⟨f1, f2, f3⟩, -⟩ := H.dual
  intro h
  have := congrArg (fun z => ⟪f, z⟫) h
  simp only [view, inner_sub_right _ _ (_ • _), real_inner_smul_right, f1, f2, f3, inner_zero_right] at this
  norm_num at this

theorem Cap.inner (h : Cap x d b i j k p) (m : ℝ³) :
    D d b i j k * ⟪m, x p - x 0⟫ = -(d i) * ⟪m, x i - x 0⟫ + b i j * ⟪m, x j - x 0⟫ + b i k * ⟪m, x k - x 0⟫ := by
  have := congrArg (fun z => ⟪m, z⟫) h.eq
  simpa only [inner_add_right, real_inner_smul_right] using this

/-- A linear function on the screen, given by its values at `i` and `k`. -/
theorem Tent.form (H : Tent x d b i j k p q r) (α β y z : ℝ) : ∃ m : ℝ³, ⟪m, view x i j k α β⟫ = 0 ∧ ⟪m, x i - x 0⟫ = y ∧ ⟪m, x k - x 0⟫ = z ∧
    ⟪m, x j - x 0⟫ = α * y + β * z ∧
    D d b i j k * ⟪m, x p - x 0⟫ = (b i j * α - d i) * y + (b i j * β + b i k) * z ∧
    D d b j i k * ⟪m, x q - x 0⟫ = (b j i - d j * α) * y + (b j k - d j * β) * z ∧
    D d b k i j * ⟪m, x r - x 0⟫ = (b k i + b k j * α) * y + (b k j * β - d k) * z := by
  obtain ⟨e, f, g, ⟨e1, e2, e3⟩, ⟨f1, f2, f3⟩, g1, g2, g3⟩ := H.dual
  have k1 : ⟪y • e + z • g + (α * y + β * z) • f, x i - x 0⟫ = y := by
    simp only [inner_add_left, real_inner_smul_left, e1, f1, g1]; ring
  have k2 : ⟪y • e + z • g + (α * y + β * z) • f, x k - x 0⟫ = z := by
    simp only [inner_add_left, real_inner_smul_left, e3, f3, g3]; ring
  have k3 : ⟪y • e + z • g + (α * y + β * z) • f, x j - x 0⟫ = α * y + β * z := by
    simp only [inner_add_left, real_inner_smul_left, e2, f2, g2]; ring
  refine ⟨y • e + z • g + (α * y + β * z) • f, ?_, k1, k2, k3, ?_, ?_, ?_⟩
  · rw [view, inner_sub_right _ (_ - _) (_ • _), inner_sub_right _ (_ - _) (_ • _), real_inner_smul_right, real_inner_smul_right, k1, k2, k3]; ring
  · rw [H.ci.inner, k1, k2, k3]; ring
  · rw [H.cj.inner, k1, k2, k3]; ring
  · rw [H.ck.inner, k1, k2, k3]; ring

theorem side_of {a c : Fin 7} {m w : ℝ³} {M : ℝ} (h0 : ⟪m, w⟫ = 0) (ha : ⟪m, x a - x 0⟫ = M) (hc : ⟪m, x c - x 0⟫ = M)
    (h : ∀ l, l ≠ a → l ≠ c → ⟪m, x l - x 0⟫ < M) : Side x w a c := by
  have e : ∀ l, ⟪m, x l - x a⟫ = ⟪m, x l - x 0⟫ - ⟪m, x a - x 0⟫ := fun l => by rw [← inner_sub_right]; congr 1; abel
  exact ⟨m, h0, by rw [e, ha, hc, sub_self], fun l l1 l2 => by rw [e, ha]; linarith [h l l1 l2]⟩

theorem lt_of {D v X M : ℝ} (hD : 0 < D) (e : D * v = X) (h : X < D * M) : v < M := lt_of_mul_lt_mul_left (e.trans_lt h) hD.le

/-- The corner `j` is strictly inside, and the caps do not reach over the side `ik`. -/
structure Inside (d : Fin 7 → ℝ) (j : Fin 7) (α β : ℝ) : Prop where
  a : 0 < α
  b : 0 < β
  lt : α + β < 1
  d : d j * (1 - α - β) < 1

theorem Inside.symm {α β : ℝ} (h : Inside d j α β) : Inside d j β α := ⟨h.b, h.a, by linarith [h.lt], by linarith [h.d]⟩

section
variable (H : Tent x d b i j k p q r) {α β : ℝ} (h : Inside d j α β)
include H h

theorem sums : (b i j * α - d i) + (b i j * β + b i k) < D d b i j k ∧ (b j i - d j * α) + (b j k - d j * β) < D d b j i k ∧
    (b k i + b k j * α) + (b k j * β - d k) < D d b k i j := by
  have h1 := h.lt
  have h2 := h.d
  simp only [D]
  refine ⟨?_, by linarith, ?_⟩
  · nlinarith [mul_pos H.ci.b0 (sub_pos.2 h1)]
  · nlinarith [mul_pos H.ck.b1 (sub_pos.2 h1)]

/-- The side `ik`. -/
theorem side_ik : Side x (view x i j k α β) i k := by
  obtain ⟨m, m0, mi, mk, mj, mp, mq, mr⟩ := H.form α β 1 1
  obtain ⟨s1, s2, s3⟩ := sums H h
  refine side_of m0 mi mk (H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> intro h1 h2
  · simp
  · exact absurd rfl h1
  · rw [mj]; linarith [h.lt]
  · exact absurd rfl h2
  · exact lt_of H.ci.D0 mp (by linarith)
  · exact lt_of H.cj.D0 mq (by linarith)
  · exact lt_of H.ck.D0 mr (by linarith)

/-- The side `0i`, if no cap is beyond it. -/
theorem side_0i (Yj : d j * β < b j k) (Yk : d k < b k j * β) : Side x (view x i j k α β) 0 i := by
  obtain ⟨m, m0, mi, mk, mj, mp, mq, mr⟩ := H.form α β 0 (-1)
  have h2 := mul_pos H.ci.b0 h.b
  have h3 := H.ci.b1
  refine side_of m0 (by simp) mi (H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> intro h1 h2
  · exact absurd rfl h1
  · exact absurd rfl h2
  · rw [mj]; linarith [h.b]
  · rw [mk]; norm_num
  · exact lt_of H.ci.D0 mp (by linarith)
  · exact lt_of H.cj.D0 mq (by linarith)
  · exact lt_of H.ck.D0 mr (by linarith)

/-- The cap `p` is beyond the side `0k`: the side `kp`. -/
theorem side_kp (Xi : b i j * α < d i) (Xj : d j * α < b j i) : Side x (view x i j k α β) k p := by
  obtain ⟨s1, s2, s3⟩ := sums H h
  have A : b i j * α - d i < 0 := by linarith
  set y := (D d b i j k - (b i j * β + b i k)) / (b i j * α - d i) with hy
  have yA : (b i j * α - d i) * y = D d b i j k - (b i j * β + b i k) := by have := A.ne; rw [hy]; field_simp
  have y1 : y < 1 := by
    by_contra hn
    nlinarith [mul_nonneg (neg_pos.2 A).le (sub_nonneg.2 (not_lt.1 hn))]
  obtain ⟨m, m0, mi, mk, mj, mp, mq, mr⟩ := H.form α β y 1
  have t1 := mul_pos h.a (sub_pos.2 y1)
  have t2 := mul_pos (sub_pos.2 Xj) (sub_pos.2 y1)
  have t3 := mul_pos (add_pos H.ck.b0 (mul_pos H.ck.b1 h.a)) (sub_pos.2 y1)
  refine side_of m0 mk ?_ (H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [yA] at mp
    exact mul_left_cancel₀ H.ci.D0.ne' (by linarith)
  all_goals intro h1 h2
  · simp
  · rw [mi]; exact y1
  · rw [mj]; linarith [h.lt]
  · exact absurd rfl h1
  · exact absurd rfl h2
  · exact lt_of H.cj.D0 mq (by linarith)
  · exact lt_of H.ck.D0 mr (by linarith)

/-- The cap `p` is beyond the side `0k`: the side `p0`. The last assumption is that the caps `p` and `r` are not both in front of the hub. -/
theorem side_p0 (Xi : b i j * α < d i) (Xj : d j * α < b j i) (Yj : d j * β < b j k)
    (hc : (b i j * α - d i) * (b k j * β - d k) < (b i j * β + b i k) * (b k i + b k j * α)) : Side x (view x i j k α β) p 0 := by
  obtain ⟨m, m0, mi, mk, mj, mp, mq, mr⟩ := H.form α β (-(b i j * β + b i k)) (b i j * α - d i)
  have B := add_pos (mul_pos H.ci.b0 h.b) H.ci.b1
  have t1 := mul_pos B h.a
  have t2 := mul_pos (sub_pos.2 Xi) h.b
  have t3 := mul_pos (sub_pos.2 Xj) B
  have t4 := mul_pos (sub_pos.2 Yj) (sub_pos.2 Xi)
  refine side_of (M := 0) m0 ?_ (by simp) (H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · have : D d b i j k * ⟪m, x p - x 0⟫ = 0 := by rw [mp]; ring
    exact (mul_eq_zero.1 this).resolve_left H.ci.D0.ne'
  all_goals intro h1 h2
  · exact absurd rfl h2
  · rw [mi]; linarith
  · rw [mj]; linarith
  · rw [mk]; linarith
  · exact absurd rfl h1
  · exact lt_of H.cj.D0 mq (by linarith)
  · exact lt_of H.ck.D0 mr (by linarith)

end

/-! ### The three outlines -/

theorem inner_lt {a c : Fin 7} {w : ℝ³} (h : ⟪x a - x 0, w⟫ < ⟪x c - x 0, w⟫) : ⟪x a, w⟫ < ⟪x c, w⟫ := by
  rw [inner_sub_left, inner_sub_left] at h; linarith

/-- All caps are over the triangle `0ik`. -/
theorem triangle (H : Tent x d b i j k p q r) (hx : Function.Injective x) {α β : ℝ} (h : Inside d j α β) (h1 : d i < b i j * α) (h2 : d k < b k j * β)
    (h3 : d j * α < b j i) (h4 : d j * β < b j k) : IsLocallyRupert (univ.image x) := by
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have s := side_0i H.swap h.symm h3 h1
  rw [view_symm] at s
  exact triangularShadowIsLocallyRupert _ (triangular (H.view_ne α β) hx hn.1.1 hn.2.1.2.1 (Ne.symm hn.1.2.2.1) (side_0i H h h4 h2) (side_ik H h) s.symm)

/-- The heights of the caps at such a view, for the cap `p`. -/
theorem height (H : Tent x d b i j k p q r) (α β : ℝ) : D d b i j k * ⟪x p - x 0, view x i j k α β⟫ = b i j * ⟪view x i j k α β, view x i j k α β⟫ +
    (b i j * α - d i) * ⟪x i - x 0, view x i j k α β⟫ + (b i j * β + b i k) * ⟪x k - x 0, view x i j k α β⟫ := by
  have e := H.ci.inner (view x i j k α β)
  have e2 : ⟪view x i j k α β, view x i j k α β⟫ = ⟪view x i j k α β, x j - x 0⟫ - α * ⟪view x i j k α β, x i - x 0⟫ - β * ⟪view x i j k α β, x k - x 0⟫ := by
    conv_lhs => rw [view, inner_sub_right _ (_ - _) (_ • _), inner_sub_right _ (_ - _) (_ • _), real_inner_smul_right, real_inner_smul_right]
    rfl
  rw [real_inner_comm _ (x p - x 0), real_inner_comm _ (x i - x 0), real_inner_comm _ (x k - x 0), e2]
  linear_combination e

/-- Only the cap `p` is beyond the triangle `0ik`. Then `i` and `p` are above `k` and the hub. -/
theorem quad (H : Tent x d b i j k p q r) (hN : ¬ IsLocallyRupert (univ.image x)) {α β : ℝ} (h : Inside d j α β) (h1 : b i j * α < d i)
    (h2 : d k < b k j * β) (h3 : d j * α < b j i) (h4 : d j * β < b j k) :
    0 ≤ ⟪x i - x 0, view x i j k α β⟫ ∧ 0 ≤ ⟪x p - x 0, view x i j k α β⟫ ∧ ⟪x k - x 0, view x i j k α β⟫ ≤ ⟪x i - x 0, view x i j k α β⟫ ∧
      ⟪x k - x 0, view x i j k α β⟫ ≤ ⟪x p - x 0, view x i j k α β⟫ := by
  have B := add_pos (mul_pos H.ci.b0 h.b) H.ci.b1
  have hc : (b i j * α - d i) * (b k j * β - d k) < (b i j * β + b i k) * (b k i + b k j * α) := by
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2), mul_pos B (add_pos H.ck.b0 (mul_pos H.ck.b1 h.a))]
  have hO : HasOutline x (view x i j k α β) ![i, k, p, 0] := by
    refine ⟨H.view_ne α β, fun l => ?_⟩
    fin_cases l
    exacts [side_ik H h, side_kp H h h1 h3, side_p0 H h h1 h3 h4 hc, side_0i H h h4 h2]
  have hr : Function.Injective ![i, k, p, 0] := by
    have hn := H.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    intro a c; fin_cases a <;> fin_cases c <;> simp <;> grind
  have key := height H α β
  have uu : 0 < ⟪view x i j k α β, view x i j k α β⟫ := real_inner_self_pos.2 (H.view_ne α β)
  obtain ⟨s1, -, -⟩ := sums H h
  -- `k` and the hub are not both peaks
  have low : (⟪x k - x 0, view x i j k α β⟫ < ⟪x i - x 0, view x i j k α β⟫ ∨ ⟪x k - x 0, view x i j k α β⟫ < ⟪x p - x 0, view x i j k α β⟫) ∨
      (0 < ⟪x i - x 0, view x i j k α β⟫ ∨ 0 < ⟪x p - x 0, view x i j k α β⟫) := by
    by_contra hn
    push Not at hn
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hn
    have t0 := mul_pos H.ci.b0 uu
    have D0 := H.ci.D0
    rcases le_or_gt 0 ⟪x k - x 0, view x i j k α β⟫ with hk | hk
    · linarith [mul_nonneg B.le hk, mul_nonneg (sub_pos.2 h1).le (neg_nonneg.2 n3), mul_nonneg D0.le (neg_nonneg.2 n4)]
    · linarith [mul_nonneg (sub_pos.2 h1).le (sub_nonneg.2 n1), mul_nonneg D0.le (sub_nonneg.2 n2), mul_pos (sub_pos.2 s1) (neg_pos.2 hk)]
  have L : ∀ a c, ⟪x a - x 0, view x i j k α β⟫ < ⟪x c - x 0, view x i j k α β⟫ → ⟪x a, view x i j k α β⟫ < ⟪x c, view x i j k α β⟫ := fun _ _ => inner_lt
  have L0 : ⟪x 0 - x 0, view x i j k α β⟫ = 0 := by simp
  have T : ∀ t : Fin 4, ¬ ∀ l, l ≠ t → l ≠ t + 1 → ⟪x (![i, k, p, 0] l), view x i j k α β⟫ < ⟪x (![i, k, p, 0] (l - 1)), view x i j k α β⟫ ∨
      ⟪x (![i, k, p, 0] l), view x i j k α β⟫ < ⟪x (![i, k, p, 0] (l + 1)), view x i j k α β⟫ :=
    fun t ht => hN (LeverPentagon.locallyRupert_of_outline (k := 3) (by norm_num) hr hO t ht)
  by_contra hg
  have hg' : (⟪x i - x 0, view x i j k α β⟫ < 0 ∨ ⟪x i - x 0, view x i j k α β⟫ < ⟪x k - x 0, view x i j k α β⟫) ∨
      (⟪x p - x 0, view x i j k α β⟫ < ⟪x k - x 0, view x i j k α β⟫ ∨ ⟪x p - x 0, view x i j k α β⟫ < 0) := by
    by_contra hn; push Not at hn; exact hg ⟨hn.1.1, hn.2.2, hn.1.2, hn.2.1⟩
  rw [← L0] at hg' low
  replace hg' := hg'.imp (Or.imp (L _ _) (L _ _)) (Or.imp (L _ _) (L _ _))
  replace low := low.imp (Or.imp (L _ _) (L _ _)) (Or.imp (L _ _) (L _ _))
  rcases hg' with g | g <;> rcases low with l | l
  · refine T 2 fun t t1 t2 => ?_
    fin_cases t
    exacts [g, l, absurd rfl t1, absurd rfl t2]
  · refine T 1 fun t t1 t2 => ?_
    fin_cases t
    exacts [g, absurd rfl t1, absurd rfl t2, l.symm]
  · refine T 3 fun t t1 t2 => ?_
    fin_cases t
    exacts [absurd rfl t2, l, g, absurd rfl t1]
  · refine T 0 fun t t1 t2 => ?_
    fin_cases t
    exacts [absurd rfl t1, absurd rfl t2, g, l.symm]

/-- The caps `p` and `r` are beyond the triangle `0ik`, on both sides of the hub. The corners `i` and `k` and the cap `r` are not peaks. -/
theorem pent (H : Tent x d b i j k p q r) {α β : ℝ} (h : Inside d j α β) (h1 : b i j * α < d i) (h2 : b k j * β < d k)
    (h3 : d j * α < b j i) (h4 : d j * β < b j k)
    (hi : ⟪x i - x 0, view x i j k α β⟫ < ⟪x k - x 0, view x i j k α β⟫ ∨ ⟪x i - x 0, view x i j k α β⟫ < ⟪x r - x 0, view x i j k α β⟫)
    (hk : ⟪x k - x 0, view x i j k α β⟫ < ⟪x i - x 0, view x i j k α β⟫ ∨ ⟪x k - x 0, view x i j k α β⟫ < ⟪x p - x 0, view x i j k α β⟫)
    (hr0 : ⟪x r - x 0, view x i j k α β⟫ < 0) : IsLocallyRupert (univ.image x) := by
  have b1 := H.ci.b0
  have b2 := H.ck.b1
  have c1 : (b i j * α - d i) * (b k j * β - d k) < (b i j * β + b i k) * (b k i + b k j * α) := by
    have e1 : (d i - b i j * α) * (d k - b k j * β) ≤ d i * d k :=
      mul_le_mul (by linarith [mul_pos b1 h.a]) (by linarith [mul_pos b2 h.b]) (by linarith) H.ci.d0.le
    have e2 : b i k * b k i ≤ (b i j * β + b i k) * (b k i + b k j * α) :=
      mul_le_mul (by linarith [mul_pos b1 h.b]) (by linarith [mul_pos b2 h.a]) H.ck.b0.le (by linarith [mul_pos b1 h.b, H.ci.b1])
    linarith [H.ik]
  have s1 := side_kp H.swap h.symm h2 h4
  have s2 := side_p0 H.swap h.symm h2 h4 h3 (by linarith)
  rw [view_symm] at s1 s2
  have hO : HasOutline x (view x i j k α β) ![i, k, p, 0, r] := by
    refine ⟨H.view_ne α β, fun l => ?_⟩
    fin_cases l
    exacts [side_ik H h, side_kp H h h1 h3, side_p0 H h h1 h3 h4 c1, s2.symm, s1.symm]
  have inj : Function.Injective ![i, k, p, 0, r] := by
    have hn := H.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    intro a c; fin_cases a <;> fin_cases c <;> simp <;> grind
  have L0 : ⟪x 0 - x 0, view x i j k α β⟫ = 0 := by simp
  rw [← L0] at hr0
  refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) inj hO 2 fun t t1 t2 => ?_
  fin_cases t
  exacts [(hi.imp inner_lt inner_lt).symm, hk.imp inner_lt inner_lt, absurd rfl t1, absurd rfl t2, Or.inl (inner_lt hr0)]

/-! ### Fold ratios -/

/-- If `x` is not locally Rupert, then the fold ratios at `j` satisfy `1 ≤ 1 / T i j + 1 / T k j`. -/
theorem folds (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) :
    1 ≤ d i / b i j + d k / b k j := by
  by_contra hn
  push Not at hn
  have d1 := H.ci.d0
  have d2 := H.cj.d0
  have d3 := H.ck.d0
  have b1 := H.ci.b0
  have b2 := H.ck.b1
  have l1 : d i / b i j < b j i / d j := by rw [div_lt_div_iff₀ b1 d2]; linarith [H.ij]
  have l2 : d k / b k j < b j k / d j := by rw [div_lt_div_iff₀ b2 d2]; linarith [H.jk]
  have p1 : 0 < d i / b i j := by positivity
  have p2 : 0 < d k / b k j := by positivity
  have hU : 1 - 1 / d j < b j i / d j + b j k / d j := by
    have := H.cj.D0
    simp only [D] at this
    rw [← add_div, sub_lt_iff_lt_add, ← add_div, one_lt_div d2]; linarith
  have hD : 1 - 1 / d j < 1 := by linarith [one_div_pos.2 d2]
  set L1 := d i / b i j
  set L2 := d k / b k j
  set U1 := b j i / d j with hU1
  set U2 := b j k / d j with hU2
  obtain ⟨s, s1, s2⟩ := exists_between (max_lt (lt_min (add_lt_add l1 l2) hn) (lt_min hU hD))
  rw [max_lt_iff] at s1
  rw [lt_min_iff] at s2
  have w : 0 < (U1 + U2) - (L1 + L2) := by linarith
  set t := (s - (L1 + L2)) / ((U1 + U2) - (L1 + L2)) with ht
  have t0 : 0 < t := div_pos (by linarith) w
  have t1 : t < 1 := by rw [ht, div_lt_one w]; linarith
  have ts : t * ((U1 + U2) - (L1 + L2)) = s - (L1 + L2) := by rw [ht]; field_simp
  have m1 := mul_pos t0 (sub_pos.2 l1)
  have m2 := mul_pos t0 (sub_pos.2 l2)
  have m3 := mul_pos (sub_pos.2 t1) (sub_pos.2 l1)
  have m4 := mul_pos (sub_pos.2 t1) (sub_pos.2 l2)
  have k1 : L1 < L1 + t * (U1 - L1) := by linarith
  have k2 : L2 < L2 + t * (U2 - L2) := by linarith
  have k3 : L1 + t * (U1 - L1) < U1 := by linarith
  have k4 : L2 + t * (U2 - L2) < U2 := by linarith
  have ks : L1 + t * (U1 - L1) + (L2 + t * (U2 - L2)) = s := by linarith
  generalize L1 + t * (U1 - L1) = α at *
  generalize L2 + t * (U2 - L2) = β at *
  refine hN (triangle H hx (α := α) (β := β) ⟨by linarith, by linarith, by linarith, ?_⟩ ?_ ?_ ?_ ?_)
  · have e : 1 - α - β < 1 / d j := by linarith
    rw [lt_div_iff₀ d2] at e; linarith
  · rw [div_lt_iff₀ b1] at k1; linarith
  · rw [div_lt_iff₀ b2] at k2; linarith
  · rw [lt_div_iff₀ d2] at k3; linarith
  · rw [lt_div_iff₀ d2] at k4; linarith

/-- If `D j ≤ 1`, then `x` is locally Rupert. -/
theorem one_lt_D (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) : 1 < D d b j i k := by
  have h := folds H hx hN
  have d2 := H.cj.d0
  have l1 : d i / b i j < b j i / d j := by rw [div_lt_div_iff₀ H.ci.b0 d2]; linarith [H.ij]
  have l2 : d k / b k j < b j k / d j := by rw [div_lt_div_iff₀ H.ck.b1 d2]; linarith [H.jk]
  have h2 : 1 < b j i / d j + b j k / d j := by linarith
  rw [← add_div, one_lt_div d2] at h2
  simp only [D]; linarith

/-! ### The interval -/

theorem lim0 {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ f ε) : 0 ≤ f 0 :=
  ge_of_tendsto (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h

theorem ev0 {f : ℝ → ℝ} (hf : Continuous f) (h : 0 < f 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < f ε :=
  (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt h

/-- The heights in the base plane. -/
def Order (x : Fin 7 → ℝ³) (i j k p : Fin 7) (r : ℝ) : Prop :=
  0 ≤ ⟪x i - x 0, view x i j k (1 - r) r⟫ ∧ 0 ≤ ⟪x p - x 0, view x i j k (1 - r) r⟫ ∧
    0 ≤ ⟪x i - x k, view x i j k (1 - r) r⟫ ∧ 0 ≤ ⟪x p - x k, view x i j k (1 - r) r⟫

theorem interval_open (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) {s : ℝ}
    (h1 : d k < b k j * s) (h2 : s < 1) (h3 : d j * s < b j k) : Order x i j k p s := by
  have b1 := H.ci.b0
  have b2 := H.ck.b1
  have d2 := H.cj.d0
  have s0 : 0 < s := pos_of_mul_pos_right (H.ck.d0.trans h1) b2.le
  have F := folds H hx hN
  have f1 : b i j * (1 - s) < d i := by
    have : d k / b k j < s := by rw [div_lt_iff₀ b2]; linarith
    have e : 1 - s < d i / b i j := by linarith
    rw [lt_div_iff₀ b1] at e; linarith
  have f2 : d j * (1 - s) < b j i := by
    by_contra hn
    have e1 := mul_le_mul_of_nonneg_left (not_lt.1 hn) b1.le
    have e2 := mul_lt_mul_of_pos_left f1 d2
    linarith [H.ij]
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪x i - x 0, view x i j k ((1 - ε) * (1 - s)) ((1 - ε) * s)⟫ ∧ 0 ≤ ⟪x p - x 0, view x i j k ((1 - ε) * (1 - s)) ((1 - ε) * s)⟫ ∧
      ⟪x k - x 0, view x i j k ((1 - ε) * (1 - s)) ((1 - ε) * s)⟫ ≤ ⟪x i - x 0, view x i j k ((1 - ε) * (1 - s)) ((1 - ε) * s)⟫ ∧
      ⟪x k - x 0, view x i j k ((1 - ε) * (1 - s)) ((1 - ε) * s)⟫ ≤ ⟪x p - x 0, view x i j k ((1 - ε) * (1 - s)) ((1 - ε) * s)⟫ := by
    filter_upwards [self_mem_nhdsWithin, ev0 (f := fun ε => 1 - ε) (by fun_prop) (by simp), ev0 (f := fun ε => 1 - d j * ε) (by fun_prop) (by simp),
      ev0 (f := fun ε => b k j * ((1 - ε) * s) - d k) (by fun_prop) (by simpa using h1)] with ε e0 e1 e2 e3
    replace e0 : 0 < ε := e0
    have g1 := mul_pos e0 (sub_pos.2 h2)
    have g2 := mul_pos e0 s0
    refine quad H hN ⟨mul_pos e1 (sub_pos.2 h2), mul_pos e1 s0, by linarith, by linarith⟩ ?_ (by linarith) ?_ ?_
    · linarith [mul_pos b1 g1]
    · linarith [mul_pos d2 g1]
    · linarith [mul_pos d2 g2]
  have c : Continuous fun ε : ℝ => view x i j k ((1 - ε) * (1 - s)) ((1 - ε) * s) := by unfold view; fun_prop
  have v0 : view x i j k ((1 - 0) * (1 - s)) ((1 - 0) * s) = view x i j k (1 - s) s := by norm_num
  have ik : ∀ l w, ⟪x l - x k, w⟫ = ⟪x l - x 0, w⟫ - ⟪x k - x 0, w⟫ := fun l w => by rw [← inner_sub_left]; congr 1; abel
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← v0]
  · exact lim0 (f := fun ε => ⟪x i - x 0, view x i j k ((1 - ε) * (1 - s)) ((1 - ε) * s)⟫) (by fun_prop) (key.mono fun _ h => h.1)
  · exact lim0 (f := fun ε => ⟪x p - x 0, view x i j k ((1 - ε) * (1 - s)) ((1 - ε) * s)⟫) (by fun_prop) (key.mono fun _ h => h.2.1)
  · exact lim0 (f := fun ε => ⟪x i - x k, view x i j k ((1 - ε) * (1 - s)) ((1 - ε) * s)⟫) (by fun_prop) (key.mono fun _ h => by rw [ik]; linarith [h.2.2.1])
  · exact lim0 (f := fun ε => ⟪x p - x k, view x i j k ((1 - ε) * (1 - s)) ((1 - ε) * s)⟫) (by fun_prop) (key.mono fun _ h => by rw [ik]; linarith [h.2.2.2])

/-- **The interval lemma.** Move the view in the base plane from `x i` to `x k`, as seen from `x j`. The interval begins where the hub, `k` and the cap `r` (or `i`, `p`) are in a line, and ends
at the edge `kj` or where the hub, `i` and `q` are in a line. All along it `i` and the cap `p` are not lower than `k` and the hub. -/
theorem interval (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (hT : d k < b k j) {s : ℝ}
    (h1 : d k ≤ b k j * s) (h2 : s ≤ 1) (h3 : d j * s ≤ b j k) : Order x i j k p s := by
  have b2 := H.ck.b1
  have d2 := H.cj.d0
  have hlt : d k / b k j < min 1 (b j k / d j) := by
    rw [lt_min_iff, div_lt_one b2, div_lt_div_iff₀ b2 d2]; exact ⟨hT, by linarith [H.jk]⟩
  have hs : s ∈ closure (Set.Ioo (d k / b k j) (min 1 (b j k / d j))) := by
    rw [closure_Ioo hlt.ne]
    exact ⟨by rw [div_le_iff₀ b2]; linarith, le_min h2 (by rw [le_div_iff₀ d2]; linarith)⟩
  have c : Continuous fun s : ℝ => view x i j k (1 - s) s := by unfold view; fun_prop
  have cl : IsClosed {s | Order x i j k p s} := by
    simp only [Order, Set.ofPred_and]
    exact (isClosed_le continuous_const (by fun_prop)).inter ((isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop))))
  refine cl.closure_subset_iff.2 (fun t ht => ?_) hs
  have t2 := lt_min_iff.1 ht.2
  have t1 := ht.1
  rw [div_lt_iff₀ b2] at t1
  rw [lt_div_iff₀ d2] at t2
  exact interval_open H hx hN (by linarith) t2.1 (by linarith [t2.2])

theorem inner_view (l : Fin 7) (α β : ℝ) : ⟪x l, view x i j k α β⟫ = ⟪x l, x j - x 0⟫ - α * ⟪x l, x i - x 0⟫ - β * ⟪x l, x k - x 0⟫ := by
  rw [view, inner_sub_right _ (_ - _) (_ • _), inner_sub_right _ (_ - _) (_ • _), real_inner_smul_right, real_inner_smul_right]

theorem inner_view' (y : ℝ³) (α β : ℝ) : ⟪y, view x i j k α β⟫ = ⟪y, x j - x 0⟫ - α * ⟪y, x i - x 0⟫ - β * ⟪y, x k - x 0⟫ := by
  rw [view, inner_sub_right _ (_ - _) (_ • _), inner_sub_right _ (_ - _) (_ • _), real_inner_smul_right, real_inner_smul_right]

/-- The lower end of the interval. -/
theorem lower (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (hT : d k < b k j) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ (1 - l) * ⟪x i - x 0, x i - x 0⟫ + l * ⟪x i - x 0, x k - x 0⟫ ≤ ⟪x i - x 0, x j - x 0⟫ := by
  have b2 := H.ck.b1
  have l0 := div_pos H.ck.d0 b2
  have l1 := (div_lt_one b2).2 hT
  have e : b k j * (d k / b k j) = d k := by field_simp
  have h := (interval H hx hN hT (s := d k / b k j) e.ge l1.le (by
    rw [← mul_div_assoc, div_le_iff₀ b2]; exact H.jk.le)).1
  rw [inner_view'] at h
  exact ⟨_, l0, l1, by linarith⟩

/-- **A tie.** Both comparisons of `j` and `k` are strict. -/
theorem tie (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (h1 : d k < b k j) (h2 : d j < b j k) :
    ⟪x i - x 0, x j - x 0⟫ = ⟪x i - x 0, x k - x 0⟫ ∧ ⟪x p - x 0, x j - x 0⟫ = ⟪x p - x 0, x k - x 0⟫ ∧ ⟪x i - x 0, x i - x 0⟫ ≤ ⟪x i - x 0, x j - x 0⟫ := by
  obtain ⟨a1, a2, -, -⟩ := interval H hx hN h1 (s := 1) (by linarith) le_rfl (by linarith)
  obtain ⟨c1, c2, -, -⟩ := interval H.rot.rot.swap hx hN h2 (s := 1) (by linarith) le_rfl (by linarith)
  obtain ⟨l, l0, l1, hl⟩ := lower H hx hN h1
  rw [inner_view'] at a1 a2 c1 c2
  have e : ⟪x i - x 0, x j - x 0⟫ = ⟪x i - x 0, x k - x 0⟫ := by linarith
  refine ⟨e, by linarith, ?_⟩
  rw [← e] at hl
  exact le_of_mul_le_mul_left (by linarith) (sub_pos.2 l1)

/-- `one_lt_D`, the other way round. -/
theorem isLocallyRupert_of_D_le (H : Tent x d b i j k p q r) (hx : Function.Injective x) (h : D d b j i k ≤ 1) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  exact absurd (one_lt_D H hx hN) (not_lt.2 h)

/-- `interval`, the other way round. -/
theorem isLocallyRupert_of_not_order (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hT : d k < b k j) {s : ℝ}
    (h1 : d k ≤ b k j * s) (h2 : s ≤ 1) (h3 : d j * s ≤ b j k) (h : ¬ Order x i j k p s) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  exact h (interval H hx hN hT h1 h2 h3)

/-! ### No cycle -/

/-- The case in which `j` is not above `k` in the direction of `i`. Then the scalar products are in the order `ii ≤ ij < jk < ik < kk`. -/
theorem cycle_aux (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (h1 : d k < b k j) (h2 : d j < b j i)
    (h3 : d i < b i k) (h : ⟪x i - x 0, x j - x 0⟫ ≤ ⟪x i - x 0, x k - x 0⟫) : False := by
  have sq : ∀ a c : Fin 7, a ≠ c → 0 < ⟪x a - x 0, x a - x 0⟫ + ⟪x c - x 0, x c - x 0⟫ - 2 * ⟪x a - x 0, x c - x 0⟫ := fun a c hac => by
    have := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne hac))
    rw [show x a - x c = (x a - x 0) - (x c - x 0) by abel, inner_sub_sub_self, real_inner_comm (x a - x 0) (x c - x 0)] at this
    linarith
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have sij := sq i j hn.2.1.1
  have sik := sq i k hn.2.1.2.1
  obtain ⟨l, l0, l1, hl⟩ := lower H hx hN h1
  obtain ⟨m, m0, m1, hm⟩ := lower H.rot hx hN h2
  obtain ⟨n, n0, n1, hn'⟩ := lower H.rot.rot hx hN h3
  rw [real_inner_comm (x i - x 0) (x k - x 0), real_inner_comm (x j - x 0) (x k - x 0)] at hm
  rw [real_inner_comm (x i - x 0) (x j - x 0)] at hn'
  -- the comparisons of the scalar products
  have a1 : ⟪x i - x 0, x i - x 0⟫ ≤ ⟪x i - x 0, x j - x 0⟫ :=
    le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left h l0.le]) (sub_pos.2 l1)
  have a2 : ⟪x i - x 0, x j - x 0⟫ < ⟪x j - x 0, x j - x 0⟫ := by linarith
  have a3 : ⟪x i - x 0, x k - x 0⟫ < ⟪x k - x 0, x k - x 0⟫ := by linarith
  have a4 : ⟪x i - x 0, x j - x 0⟫ < ⟪x j - x 0, x k - x 0⟫ := by linarith [mul_lt_mul_of_pos_left a2 (sub_pos.2 n1)]
  have a5 : ⟪x j - x 0, x k - x 0⟫ < ⟪x i - x 0, x k - x 0⟫ :=
    lt_of_mul_lt_mul_left (by linarith [mul_lt_mul_of_pos_left a3 (sub_pos.2 m1)]) m0.le
  -- no tie at `j`
  have a6 : b k i ≤ d k := by
    by_contra hc
    obtain ⟨t1, -, t2⟩ := tie H.rot.rot hx hN h3 (not_le.1 hc)
    linarith [real_inner_comm (x i - x 0) (x j - x 0)]
  -- next to the edge `ik`
  have c : Continuous fun ε : ℝ => view x k i j (1 - 2 * ε) ε := by unfold view; fun_prop
  have e0 : ∀ y, ⟪y, view x k i j (1 - 2 * 0) 0⟫ = ⟪y, x i - x 0⟫ - ⟪y, x k - x 0⟫ := fun y => by rw [inner_view']; ring
  have c1 := H.ci.d0
  have c2 := H.cj.b0
  have c3 := H.ck.b0
  have c4 := H.ci.b0
  have c5 := H.cj.b1
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsLocallyRupert (univ.image x) := by
    filter_upwards [self_mem_nhdsWithin, ev0 (f := fun ε => 1 - 2 * ε) (by fun_prop) (by simp), ev0 (f := fun ε => 1 - d i * ε) (by fun_prop) (by simp),
      ev0 (f := fun ε => d j - b j i * ε) (by fun_prop) (by simpa using H.cj.d0), ev0 (f := fun ε => b i j - d i * ε) (by fun_prop) (by simpa using c4),
      ev0 (f := fun ε => -⟪x j - x 0, view x k i j (1 - 2 * ε) ε⟫) (by fun_prop) (by rw [e0, real_inner_comm (x i - x 0)]; linarith),
      ev0 (f := fun ε => -⟪x k - x 0, view x k i j (1 - 2 * ε) ε⟫) (by fun_prop) (by rw [e0, real_inner_comm (x i - x 0)]; linarith),
      ev0 (f := fun ε => ⟪x i - x 0, view x k i j (1 - 2 * ε) ε⟫ - ⟪x k - x 0, view x k i j (1 - 2 * ε) ε⟫) (by fun_prop)
        (by rw [e0, e0, real_inner_comm (x i - x 0) (x k - x 0)]; linarith),
      ev0 (f := fun ε => -(-(d j) * ⟪x j - x 0, view x k i j (1 - 2 * ε) ε⟫ + b j i * ⟪x i - x 0, view x k i j (1 - 2 * ε) ε⟫ +
        b j k * ⟪x k - x 0, view x k i j (1 - 2 * ε) ε⟫)) (by fun_prop) (by
          rw [e0, e0, e0, real_inner_comm (x i - x 0) (x j - x 0), real_inner_comm (x i - x 0) (x k - x 0)]
          have g1 := mul_pos c5 (sub_pos.2 a3)
          have g2 := mul_lt_mul_of_pos_left a5 H.cj.d0
          have g3 := mul_nonneg (sub_pos.2 h2).le (by linarith : 0 ≤ ⟪x i - x 0, x k - x 0⟫ - ⟪x i - x 0, x i - x 0⟫)
          have g4 := mul_le_mul_of_nonneg_left a1 H.cj.d0.le
          linarith)] with ε e e1 e2 e3 e4 f1 f2 f3 f4
    replace e : 0 < ε := e
    have q1 := H.ck.inner (view x k i j (1 - 2 * ε) ε)
    have q2 := H.cj.inner (view x k i j (1 - 2 * ε) ε)
    simp only [real_inner_comm _ (view x k i j (1 - 2 * ε) ε)] at q1 q2
    set hi := ⟪x i - x 0, view x k i j (1 - 2 * ε) ε⟫
    set hj := ⟪x j - x 0, view x k i j (1 - 2 * ε) ε⟫
    set hk := ⟪x k - x 0, view x k i j (1 - 2 * ε) ε⟫
    have Dk : D d b k i j = 1 - d k + b k i + b k j := rfl
    have Dj : D d b j i k = 1 - d j + b j i + b j k := rfl
    have D1 := H.ck.D0
    have D2 := H.cj.D0
    refine pent H.rot (α := 1 - 2 * ε) (β := ε) ⟨e1, e, by linarith, by linarith⟩ ?_ (by linarith) ?_ (by linarith) ?_ ?_ ?_
    · linarith [mul_pos c3 e]
    · linarith [mul_pos c1 e]
    · rcases lt_or_ge hk hj with g | g
      · exact Or.inl g
      · refine Or.inr (lt_of_mul_lt_mul_left ?_ D2.le)
        rw [q2, Dj]
        linarith [mul_nonneg H.cj.d0.le (sub_nonneg.2 g), mul_pos c2 f3]
    · rcases lt_or_ge hj hk with g | g
      · exact Or.inl g
      · refine Or.inr (lt_of_mul_lt_mul_left ?_ D1.le)
        rw [q1, Dk]
        linarith [mul_nonneg (sub_nonneg.2 a6) (sub_nonneg.2 g), mul_pos c3 f3]
    · by_contra hc
      linarith [mul_nonneg D2.le (not_lt.1 hc)]
  exact hN ev.exists.choose_spec

/-- **No cycle.** The comparisons `d j < b j k` cannot go around the base. Nothing is assumed about the reverse comparisons: A tie gives an angle that does not fit. -/
theorem no_cycle (H : Tent x d b i j k p q r) (hx : Function.Injective x) (h1 : d k < b k j) (h2 : d j < b j i) (h3 : d i < b i k) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  have e1 := real_inner_comm (x i - x 0) (x k - x 0)
  have e2 := real_inner_comm (x j - x 0) (x k - x 0)
  have e3 := real_inner_comm (x i - x 0) (x j - x 0)
  by_cases c1 : ⟪x i - x 0, x j - x 0⟫ ≤ ⟪x i - x 0, x k - x 0⟫
  · exact cycle_aux H hx hN h1 h2 h3 c1
  by_cases c2 : ⟪x k - x 0, x i - x 0⟫ ≤ ⟪x k - x 0, x j - x 0⟫
  · exact cycle_aux H.rot hx hN h2 h3 h1 c2
  · exact cycle_aux H.rot.rot hx hN h3 h1 h2 (by linarith)

end Minimality.TricappedInterval
