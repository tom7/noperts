module

public import MinimalityExtra.OneBalancedVertex

/-!
# Bipyramids over a pentagon with two neighboring wide angles

Proofs of `BipyramidHasAnOutlineNextToTwoWideAngles`, `BipyramidWithoutAQuadrilateralOutlineIsLocallyRupert` and `BipyramidWithOneBalancedVertexIsLocallyRupert`. The pentagon is `A B C D E`, the apexes are `P`, `Q`, and the wide angles are at `A` and `B`. The notation is that of `OneBalancedVertex`.

- `bend`: The choice of a view between two views, and of its height. This is about real numbers.
- `Arm`: The two pairs of faces at the edges from a vertex to the apexes. The number `k` is the height at which the plane of the vertex and its two neighbors in the pentagon meets the line `PQ`. `turn_eq`: The turn of the pentagon at this vertex in a view.
- `Far`, `far`: The order of the vertices in the projection along `PQ`, if `C` and `E` do not have an outline.
- `outline_of_bends`: An outline around `C` or `E`, from the order of the numbers `k`.
- `order_AB`, `order_D`: The other inequalities between the numbers `k`.
- `outline_next`: An outline around `E`, with a view next to the one along `DE`.
- `Pack`: The solid with names for its vertices. `Pack.mirror`, `Pack.reflect`: The symmetries.
- `Pack.pair`: The outline of the pentagon and an outline around `A`. The conditions are one inequality and the five turns in a limit view.
- `Pack.quads`: Two quadrilateral outlines, if `C` is not on the side of `B` in the projection.
- `Pack.along`: The view along `EA`. `Pack.second`: A view in the plane of the face `EAQ`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TwoWideAngles

open Minimality.TricappedViews (Side side)
open PlaneThroughTwoEdges (outer_of)
open CentersOfABipyramid (Cen)
open OneBalancedVertex

/-! ### Real numbers -/

/-- The point `D` is outside the triangle `O C E`. -/
theorem planar {f f2 f3 p q r s t l : ℝ} (e1 : f * s = f3 * q + f2 * l) (e2 : f * r = f3 * p + f2 * t) (sl : s < l) (rp : r < p) (f20 : 0 < f2) (f30 : 0 < f3)
    (h2 : f2 ≤ f) (h : f < f2 + f3) (l0 : 0 < l) (p0 : 0 < p) (q0 : 0 ≤ q) (t0 : 0 ≤ t) : q < l ∧ t < p ∧ q < s ∧ t < r := by
  have f0 : 0 < f := by linarith
  have ql : q < l := by
    by_contra! k
    linarith [mul_le_mul_of_nonneg_left k f30.le, mul_pos (sub_pos.2 h) l0, mul_pos f0 (sub_pos.2 sl)]
  have tp : t < p := by
    by_contra! k
    linarith [mul_le_mul_of_nonneg_left k f20.le, mul_pos (sub_pos.2 h) p0, mul_pos f0 (sub_pos.2 rp)]
  refine ⟨ql, tp, ?_, ?_⟩
  · refine lt_of_mul_lt_mul_left ?_ f0.le
    linarith [mul_pos f20 (sub_pos.2 ql), mul_nonneg (sub_pos.2 h).le q0]
  · refine lt_of_mul_lt_mul_left ?_ f0.le
    linarith [mul_pos f30 (sub_pos.2 tp), mul_nonneg (sub_pos.2 h).le t0]

/-- Finitely many affine functions are positive at a point of `[0, 1]`, and another one is not zero everywhere. Then there is such a point in `(0, 1)` where the last one is not zero. -/
theorem near_point {ι : Type*} [Finite ι] (f g : ι → ℝ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (h : ∀ i, 0 < (1 - t) * f i + t * g i) {m n : ℝ} (mn : m ≠ 0 ∨ n ≠ 0) :
    ∃ s, 0 < s ∧ s < 1 ∧ (∀ i, 0 < (1 - s) * f i + s * g i) ∧ (1 - s) * m + s * n ≠ 0 := by
  have ev : ∀ c : ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, 0 < (1 - (t + δ * (c - t))) * f i + (t + δ * (c - t)) * g i := fun c => by
    refine eventually_all.2 fun i => ?_
    have k : Continuous fun δ : ℝ => (1 - (t + δ * (c - t))) * f i + (t + δ * (c - t)) * g i := by fun_prop
    exact ((k.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (by simpa using h i))
  obtain ⟨δ, h1, h2, d0, d1⟩ := ((ev (1 / 3)).and ((ev (2 / 3)).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ)))).exists
  have k1 := mul_nonneg (sub_pos.2 d1).le t0
  have k2 := mul_nonneg (sub_pos.2 d1).le (sub_nonneg.2 t1)
  by_cases e : (1 - (t + δ * (1 / 3 - t))) * m + (t + δ * (1 / 3 - t)) * n = 0
  · refine ⟨_, by linarith, by linarith, h2, fun e' => ?_⟩
    have : δ * (n - m) = 0 := by linarith
    have : n - m = 0 := (mul_eq_zero.1 this).resolve_left d0.ne'
    have hn : n = m := by linarith
    rw [hn] at e
    have : m = 0 := by linarith
    rcases mn with h | h
    exacts [h this, h (hn.trans this)]
  · exact ⟨_, by linarith, by linarith, h1, e⟩

/-- Two numbers `x`, `y` between others. In the application, `x`, `u₂`, `u₃` are the values of the faces at the sides `AB`, `CD`, `DE` with the first apex, and `y`, `v₂`, `v₃` are those with the second apex.
They are given at two views, and `h` is a third coordinate. -/
theorem bend {x y u v x' y' u' v' k k' m m' : ℝ} (k0 : 0 < k) (k0' : 0 < k') (m0 : 0 < m) (m0' : 0 < m') (u0 : u < 0) (v0 : v < 0) (u0' : 0 < u') (v0' : 0 < v')
    (h1 : k * y ≤ k' * x) (h2 : m * (x - u) ≤ m' * (y - v)) (h1' : k * (y' - v') ≤ k' * (x' - u')) (h2' : m * x' ≤ m' * y') (ne : x + y ≠ 0 ∨ x' + y' ≠ 0) :
    ∃ s h : ℝ, 0 < s ∧ s < 1 ∧ (1 - s) * u < h ∧ (1 - s) * v < -h ∧ h < s * u' ∧ -h < s * v' ∧
      ((h < (1 - s) * x + s * x' ∧ -h < (1 - s) * y + s * y') ∨ ((1 - s) * x + s * x' < h ∧ (1 - s) * y + s * y' < -h)) := by
  have pos : ∀ {a b : ℝ}, 0 < a → a * b < 0 → b < 0 := fun ha h => by
    by_contra! hb
    linarith [mul_nonneg ha.le hb]
  have pos' : ∀ {a b : ℝ}, 0 < a → 0 < a * b → 0 < b := fun ha h => pos_of_mul_pos_right h ha.le
  rcases le_or_gt x u with c1 | c1
  · have y0 : y < 0 := pos k0 (by linarith [mul_pos k0' (show 0 < -x by linarith)])
    obtain ⟨s, s0, s1, hs, -⟩ := near_point ![-x, -y, -(x + y), -(x + v), -(u + y)] ![u' - x', v' - y', -(x' + y'), -x', -y'] le_rfl zero_le_one (fun i => by fin_cases i <;> simp <;> linarith) ne
    have a0 : 0 < 0 - x + 0 := by linarith
    have p0 := hs 0
    have p1 := hs 1
    have p2 := hs 2
    have p3 := hs 3
    have p4 := hs 4
    simp only [Matrix.cons_val] at p0 p1 p2 p3 p4
    have q1 := mul_pos (sub_pos.2 s1) (neg_pos.2 u0)
    have q2 := mul_pos (sub_pos.2 s1) (neg_pos.2 v0)
    have q3 := mul_pos s0 u0'
    have q4 := mul_pos s0 v0'
    obtain ⟨h, l, r⟩ : ∃ h, max ((1 - s) * x + s * x') (max ((1 - s) * u) (-(s * v'))) < h ∧ h < min (-((1 - s) * y + s * y')) (min (-((1 - s) * v)) (s * u')) :=
      exists_between (max_lt (lt_min (by linarith) (lt_min (by linarith) (by linarith))) (max_lt (lt_min (by linarith) (lt_min (by linarith) (by linarith))) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))))
    simp only [max_lt_iff, lt_min_iff] at l r
    exact ⟨s, h, s0, s1, l.2.1, by linarith, r.2.2, by linarith, .inr ⟨l.1, by linarith⟩⟩
  rcases le_or_gt u' x' with c2 | c2
  · have y0 : 0 < y' := pos' m0' (by linarith [mul_pos m0 (show 0 < x' by linarith)])
    obtain ⟨s, s0, s1, hs, -⟩ := near_point ![x - u, y - v, y, x + y, x] ![x', y', u' + y', x' + y', x' + v'] zero_le_one le_rfl (fun i => by fin_cases i <;> simp <;> linarith) ne
    have p0 := hs 0
    have p1 := hs 1
    have p2 := hs 2
    have p3 := hs 3
    have p4 := hs 4
    simp only [Matrix.cons_val] at p0 p1 p2 p3 p4
    have q1 := mul_pos (sub_pos.2 s1) (neg_pos.2 u0)
    have q2 := mul_pos (sub_pos.2 s1) (neg_pos.2 v0)
    have q3 := mul_pos s0 u0'
    have q4 := mul_pos s0 v0'
    obtain ⟨h, l, r⟩ : ∃ h, max ((1 - s) * u) (max (-((1 - s) * y + s * y')) (-(s * v'))) < h ∧ h < min ((1 - s) * x + s * x') (min (s * u') (-((1 - s) * v))) :=
      exists_between (max_lt (lt_min (by linarith) (lt_min (by linarith) (by linarith))) (max_lt (lt_min (by linarith) (lt_min (by linarith) (by linarith))) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))))
    simp only [max_lt_iff, lt_min_iff] at l r
    exact ⟨s, h, s0, s1, l.1, by linarith, r.2.1, by linarith, .inl ⟨r.1, by linarith⟩⟩
  -- a view with the value of `x` between the two others
  obtain ⟨t, t0, t1, g1, g2⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 < (1 - t) * (x - u) + t * x' ∧ 0 < (1 - t) * (-x) + t * (u' - x') := by
    rcases le_or_gt (2 * x - u) 0 with d1 | d1
    · exact ⟨0, le_rfl, zero_le_one, by linarith, by linarith⟩
    rcases le_or_gt 0 (2 * x' - u') with d2 | d2
    · exact ⟨1, zero_le_one, le_rfl, by linarith, by linarith⟩
    have k : 0 < (2 * x - u) - (2 * x' - u') := by linarith
    have e : (2 * x - u) / ((2 * x - u) - (2 * x' - u')) * ((2 * x - u) - (2 * x' - u')) = 2 * x - u := div_mul_cancel₀ _ k.ne'
    have t0 : 0 < (2 * x - u) / ((2 * x - u) - (2 * x' - u')) := div_pos d1 k
    have t1 : (2 * x - u) / ((2 * x - u) - (2 * x' - u')) < 1 := (div_lt_one k).2 (by linarith)
    set t := (2 * x - u) / ((2 * x - u) - (2 * x' - u'))
    have := mul_pos (sub_pos.2 t1) (neg_pos.2 u0)
    have := mul_pos t0 u0'
    exact ⟨t, t0.le, t1.le, by linarith, by linarith⟩
  obtain ⟨s, s0, s1, hs, hn⟩ := near_point ![x - u, -x] ![x', u' - x'] t0 t1 (fun i => by fin_cases i <;> simp <;> linarith) ne
  have p0 := hs 0
  have p1 := hs 1
  simp only [Matrix.cons_val] at p0 p1
  have q1 := mul_pos (sub_pos.2 s1) (neg_pos.2 u0)
  have q2 := mul_pos (sub_pos.2 s1) (neg_pos.2 v0)
  have q3 := mul_pos s0 u0'
  have q4 := mul_pos s0 v0'
  have L2 : 0 < (1 - s) * (y - v) + s * y' := pos' m0' (by linarith [mul_pos m0 p0, mul_le_mul_of_nonneg_left h2 (sub_pos.2 s1).le, mul_le_mul_of_nonneg_left h2' s0.le])
  have L1 : (1 - s) * y + s * (y' - v') < 0 := pos k0 (by linarith [mul_pos k0' p1, mul_le_mul_of_nonneg_left h1 (sub_pos.2 s1).le, mul_le_mul_of_nonneg_left h1' s0.le])
  rcases lt_or_gt_of_ne hn with n | n
  · obtain ⟨h, l, r⟩ : ∃ h, max ((1 - s) * x + s * x') (max ((1 - s) * u) (-(s * v'))) < h ∧ h < min (-((1 - s) * y + s * y')) (min (-((1 - s) * v)) (s * u')) :=
      exists_between (max_lt (lt_min (by linarith) (lt_min (by linarith) (by linarith))) (max_lt (lt_min (by linarith) (lt_min (by linarith) (by linarith))) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))))
    simp only [max_lt_iff, lt_min_iff] at l r
    exact ⟨s, h, s0, s1, l.2.1, by linarith, r.2.2, by linarith, .inr ⟨l.1, by linarith⟩⟩
  · obtain ⟨h, l, r⟩ : ∃ h, max ((1 - s) * u) (max (-((1 - s) * y + s * y')) (-(s * v'))) < h ∧ h < min ((1 - s) * x + s * x') (min (s * u') (-((1 - s) * v))) :=
      exists_between (max_lt (lt_min (by linarith) (lt_min (by linarith) (by linarith))) (max_lt (lt_min (by linarith) (lt_min (by linarith) (by linarith))) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))))
    simp only [max_lt_iff, lt_min_iff] at l r
    exact ⟨s, h, s0, s1, l.1, by linarith, r.2.1, by linarith, .inl ⟨r.1, by linarith⟩⟩

/-! ### Two faces at an edge to an apex, and the two faces below them -/

variable {A B C D E P Q a b c d e a' b' c' d' e' z w : ℝ³} {kA kB kC kD kE sA sB sC sD sE k s : ℝ}

theorem br_sub (X Y Z : ℝ³) : br P Q X (Y - Z) = br P Q X (Y - Q) - br P Q X (Z - Q) := by simp only [br, det3, PiLp.sub_apply]; ring

theorem br_self (X : ℝ³) : br P Q X (X - Q) = 0 := by simp only [br, det3, PiLp.sub_apply]; ring

theorem br_axis (X : ℝ³) : br P Q X (P - Q) = 0 := by simp only [br, det3, PiLp.sub_apply]; ring

/-- The plane through `X` and its two neighbors in the pentagon divides the segment from `Q` to `P` in the ratio `k : 1 - k`. The normals of the faces at `X` are `a`, `b` and `a'`, `b'`. -/
structure Arm (X P Q a b a' b' : ℝ³) (k s : ℝ) : Prop where
  k0 : 0 < k
  k1 : k < 1
  s0 : 0 < s
  u : ∀ z, ⟪b, z⟫ = ⟪a, z⟫ + (1 - k) * s * br P Q X z
  v : ∀ z, ⟪b', z⟫ = ⟪a', z⟫ + k * s * br P Q X z

theorem arm_of {X : ℝ³} (J : Joint X P Q a b) (J' : Joint X P Q a' b') : ∃ k s, Arm X P Q a b a' b' k s := by
  obtain ⟨m, m0, h⟩ := J
  obtain ⟨m', m0', h'⟩ := J'
  have p : 0 < m + m' := add_pos m0 m0'
  have e : m' / (m + m') * (m + m') = m' := div_mul_cancel₀ _ p.ne'
  refine ⟨m' / (m + m'), m + m', div_pos m0' p, (div_lt_one p).2 (by linarith), p, fun z => ?_, fun z => ?_⟩
  · rw [h, sub_mul, e]; ring
  · rw [h', e]

theorem Arm.mirror {X : ℝ³} (J : Arm X P Q a b a' b' k s) : Arm X Q P b' a' b a (1 - k) s :=
  ⟨by linarith [J.k1], by linarith [J.k0], J.s0, fun z => by rw [J.v, br_flip]; ring, fun z => by rw [J.u, br_flip]; ring⟩

theorem Arm.reflect {X : ℝ³} (J : Arm X P Q a b a' b' k s) : Arm (-X) (-Q) (-P) (-a') (-b') (-a) (-b) (1 - k) s := by
  have f : ∀ z, br (-Q) (-P) (-X) z = -br P Q X z := fun z => by simp only [br, det3, PiLp.sub_apply, PiLp.neg_apply]; ring
  exact ⟨by linarith [J.k1], by linarith [J.k0], J.s0, fun z => by rw [inner_neg_left, inner_neg_left, J.v, f]; ring, fun z => by rw [inner_neg_left, inner_neg_left, J.u, f]; ring⟩

/-- The number `k * ⟪b, z⟫ - (1 - k) * ⟪b', z⟫` is the same for the two sides at `X`. -/
theorem Arm.turn {X : ℝ³} (J : Arm X P Q a b a' b' k s) (z : ℝ³) : k * ⟪b, z⟫ - (1 - k) * ⟪b', z⟫ = k * ⟪a, z⟫ - (1 - k) * ⟪a', z⟫ := by
  rw [J.u, J.v]; ring

theorem parallel {n x y g w : ℝ³} (hx : ⟪n, x⟫ = 0) (hy : ⟪n, y⟫ = 0) : det3 x y w * ⟪n, g⟫ = det3 x y g * ⟪n, w⟫ := by
  have key : det3 x y w * ⟪n, g⟫ - det3 x y g * ⟪n, w⟫ = det3 y w g * ⟪n, x⟫ - det3 x w g * ⟪n, y⟫ := by simp only [FacePlane.in3, det3]; ring
  rw [hx, hy] at key
  linarith

theorem side_w (S : Step A B C D E P Q a a') (z : ℝ³) : br P Q A (B - Q) * (⟪a, z⟫ + ⟪a', z⟫) = br P Q A z - br P Q B z := by
  have := br_inner (P := P) (Q := Q) (a + a') A B z
  simp only [inner_add_left, S.uA, S.uB, S.vA, S.vB, S.ug, S.vg] at this
  linarith

/-- The turn of the pentagon at `B`, in the view `w`. -/
theorem turn_eq (S : Step A B C D E P Q a a') (T : Step B C D E A P Q b b') (J : Arm B P Q a b a' b' k s) (o : 0 < br P Q B (C - Q)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ w, det3 (B - A) (C - B) w = κ * (k * ⟪b, w⟫ - (1 - k) * ⟪b', w⟫) := by
  refine ⟨br P Q B (C - Q) * (1 - (⟪b, A - Q⟫ + ⟪b', A - Q⟫)), mul_pos o (by linarith [T.uE, T.vE]), fun w => ?_⟩
  have ev : ∀ z, ⟪k • b - (1 - k) • b', z⟫ = k * ⟪b, z⟫ - (1 - k) * ⟪b', z⟫ := fun z => by rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have sp : ∀ n X Y : ℝ³, ⟪n, X - Y⟫ = ⟪n, X - Q⟫ - ⟪n, Y - Q⟫ := fun n X Y => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have e := parallel (n := k • b - (1 - k) • b') (x := B - A) (y := C - B) (g := P - Q) (w := w)
    (by rw [ev, J.turn, sp a, sp a', S.uA, S.uB, S.vA, S.vB]; ring) (by rw [ev, sp b, sp b', T.uA, T.uB, T.vA, T.vB]; ring)
  rw [ev, ev, T.ug, T.vg] at e
  have f : det3 (B - A) (C - B) (P - Q) = br P Q B (C - Q) - (br P Q B (A - Q) - br P Q C (A - Q)) := by simp only [br, det3, PiLp.sub_apply]; ring
  rw [f, ← side_w T] at e
  linarith

/-! ### The projection along the line of the apexes, if `C` and `E` do not have an outline -/

/-- The mirror image that exchanges `A` and `B`. -/
theorem _root_.MinimalityExtra.OneBalancedVertex.Ring.other (R : Ring A B C D E P Q a b c d e a' b' c' d' e') : Ring B A E D C Q P a' e' d' c' b' a e d c b := R.mirror.rot

theorem miss (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (q : 0 ≤ br P Q C (A - Q)) (nC : ¬ ∃ z, Cell b c d e a b' c' d' e' a' z) :
    0 ≤ ⟪d, C - Q⟫ + ⟪d', C - Q⟫ ∧ ⟪d, A - Q⟫ + ⟪d', A - Q⟫ < 0 := by
  have hC : 0 ≤ ⟪d, C - Q⟫ + ⟪d', C - Q⟫ := by
    by_contra! hC
    have f : ∀ n : ℝ³, ⟪n, C - P⟫ = ⟪n, C - Q⟫ - ⟪n, P - Q⟫ := fun n => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
    obtain ⟨s, -, -, K⟩ := R.mirror.straight (by rwa [br_flip']) (by rw [f, f, R.s4.ug, R.s4.vg]; linarith)
    exact nC ⟨_, K.mirror⟩
  refine ⟨hC, ?_⟩
  by_contra! hA
  exact nC (R.along hA hC)

/-- The order of the determinants in the projection. -/
structure Far (A B C D E P Q : ℝ³) : Prop where
  s0 : 0 < br P Q D (A - Q)
  r0 : 0 < br P Q B (D - Q)
  sl : br P Q D (A - Q) < br P Q E (A - Q)
  rp : br P Q B (D - Q) < br P Q B (C - Q)
  h2 : br P Q C (D - Q) ≤ br P Q C (E - Q)
  h3 : br P Q D (E - Q) ≤ br P Q C (E - Q)
  h : br P Q C (E - Q) < br P Q C (D - Q) + br P Q D (E - Q)
  ql : br P Q C (A - Q) < br P Q E (A - Q)
  tp : br P Q B (E - Q) < br P Q B (C - Q)
  qs : br P Q C (A - Q) < br P Q D (A - Q)
  tr : br P Q B (E - Q) < br P Q B (D - Q)

theorem miss' (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (t : 0 ≤ br P Q B (E - Q)) (nE : ¬ ∃ z, Cell d e a b c d' e' a' b' c' z) :
    0 ≤ ⟪c, E - Q⟫ + ⟪c', E - Q⟫ ∧ ⟪c, B - Q⟫ + ⟪c', B - Q⟫ < 0 := by
  have f : ∀ n X : ℝ³, ⟪n, X - P⟫ = ⟪n, X - Q⟫ - ⟪n, P - Q⟫ := fun n X => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have m := miss R.other (by rwa [br_flip']) (fun ⟨z, K⟩ => nE ⟨z, K.b', K.a', K.e', K.d', K.c', K.b, K.a, K.e, K.d, K.c⟩)
  rw [f, f, f, f, R.s3.ug, R.s3.vg] at m
  exact ⟨by linarith [m.1], by linarith [m.2]⟩

theorem far (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (q : 0 ≤ br P Q C (A - Q)) (t : 0 ≤ br P Q B (E - Q)) (nC : ¬ ∃ z, Cell b c d e a b' c' d' e' a' z)
    (nE : ¬ ∃ z, Cell d e a b c d' e' a' b' c' z) : Far A B C D E P Q := by
  obtain ⟨m1, m2⟩ := miss R q nC
  obtain ⟨m3, m4⟩ := miss' R t nE
  have e1 := side_w R.s4 (C - Q)
  have e2 := side_w R.s4 (A - Q)
  have e3 := side_w R.s3 (E - Q)
  have e4 := side_w R.s3 (B - Q)
  have x1 := mul_nonneg R.o4.le m1
  have x2 := mul_pos R.o4 (neg_pos.2 m2)
  have x3 := mul_nonneg R.o3.le m3
  have x4 := mul_pos R.o3 (neg_pos.2 m4)
  have x5 := mul_pos R.o4 (show 0 < 1 - (⟪d, C - Q⟫ + ⟪d', C - Q⟫) by linarith [R.s4.uE, R.s4.vE])
  rw [br_anti D C, br_anti E C] at e1
  rw [br_anti C B, br_anti D B] at e4
  have g1 := br_three (P := P) (Q := Q) C D E (A - Q)
  have g2 := br_three (P := P) (Q := Q) C D E (B - Q)
  rw [br_anti E C] at g1 g2
  rw [br_anti E B, br_anti C B, br_anti D B] at g2
  have sl : br P Q D (A - Q) < br P Q E (A - Q) := by linarith
  have rp : br P Q B (D - Q) < br P Q B (C - Q) := by linarith
  obtain ⟨p1, p2, p3, p4⟩ := planar (f := br P Q C (E - Q)) (f2 := br P Q C (D - Q)) (f3 := br P Q D (E - Q)) (by linarith) (by linarith) sl rp R.o3 R.o4 (by linarith) (by linarith) R.o5 R.o2 q t
  exact ⟨by linarith, by linarith, sl, rp, by linarith, by linarith, by linarith, p1, p2, p3, p4⟩

/-! ### The bends of the pentagon -/

/-- The bend at the side `EA` is not to one side, or the bend at `BC` is not to this side. Then `C` or `E` has an outline. -/
theorem outline_of_bends (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (F : Far A B C D E P Q) (hA : Arm A P Q e a e' a' kA sA) (hB : Arm B P Q a b a' b' kB sB) (hC : Arm C P Q b c b' c' kC sC)
    (hD : Arm D P Q c d c' d' kD sD) (hE : Arm E P Q d e d' e' kE sE) (h1 : kE ≤ kA) (h2 : kC ≤ kB) :
    (∃ z, Cell b c d e a b' c' d' e' a' z) ∨ ∃ z, Cell d e a b c d' e' a' b' c' z := by
  have sp : ∀ n X Y : ℝ³, ⟪n, X - Y⟫ = ⟪n, X - Q⟫ - ⟪n, Y - Q⟫ := fun n X Y => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  -- the two views along `DE` and along `CD`
  have A1 : br P Q A (E - D) < 0 := by rw [br_sub, br_anti A E, br_anti A D]; linarith [F.sl]
  have A2 : br P Q A (D - C) < 0 := by rw [br_sub, br_anti A D, br_anti A C]; linarith [F.qs]
  have B1 : br P Q B (E - D) < 0 := by rw [br_sub]; linarith [F.tr]
  have B2 : br P Q B (D - C) < 0 := by rw [br_sub]; linarith [F.rp]
  have C1 : 0 ≤ br P Q C (E - D) := by rw [br_sub]; linarith [F.h2]
  have C2 : 0 < br P Q C (D - C) := by rw [br_sub, br_self]; linarith [R.o3]
  have D1 : 0 < br P Q D (E - D) := by rw [br_sub, br_self]; linarith [R.o4]
  have D2 : 0 < br P Q D (D - C) := by rw [br_sub, br_self, br_anti D C]; linarith [R.o3]
  have E1 : 0 < br P Q E (E - D) := by rw [br_sub, br_self, br_anti E D]; linarith [R.o4]
  have E2 : 0 ≤ br P Q E (D - C) := by rw [br_sub, br_anti E D, br_anti E C]; linarith [F.h3]
  have d1 : ⟪d, E - D⟫ = 0 := by rw [sp, R.s4.uA, R.s4.uB, sub_self]
  have d1' : ⟪d', E - D⟫ = 0 := by rw [sp, R.s4.vA, R.s4.vB, sub_self]
  have c2 : ⟪c, D - C⟫ = 0 := by rw [sp, R.s3.uA, R.s3.uB, sub_self]
  have c2' : ⟪c', D - C⟫ = 0 := by rw [sp, R.s3.vA, R.s3.vB, sub_self]
  have p : ∀ {X n m n' m' : ℝ³} {k s : ℝ}, Arm X P Q n m n' m' k s → 0 < (1 - k) * s ∧ 0 < k * s := fun J => ⟨mul_pos (sub_pos.2 J.k1) J.s0, mul_pos J.k0 J.s0⟩
  have c1 : ⟪c, E - D⟫ < 0 := by linarith [hD.u (E - D), mul_pos (p hD).1 D1]
  have c1' : ⟪c', E - D⟫ < 0 := by linarith [hD.v (E - D), mul_pos (p hD).2 D1]
  have d2 : 0 < ⟪d, D - C⟫ := by linarith [hD.u (D - C), mul_pos (p hD).1 D2]
  have d2' : 0 < ⟪d', D - C⟫ := by linarith [hD.v (D - C), mul_pos (p hD).2 D2]
  have b1 : ⟪b, E - D⟫ ≤ ⟪c, E - D⟫ := by linarith [hC.u (E - D), mul_nonneg (p hC).1.le C1]
  have b1' : ⟪b', E - D⟫ ≤ ⟪c', E - D⟫ := by linarith [hC.v (E - D), mul_nonneg (p hC).2.le C1]
  have b2 : ⟪b, D - C⟫ ≤ 0 := by linarith [hC.u (D - C), mul_nonneg (p hC).1.le C2.le]
  have b2' : ⟪b', D - C⟫ ≤ 0 := by linarith [hC.v (D - C), mul_nonneg (p hC).2.le C2.le]
  have e1 : 0 ≤ ⟪e, E - D⟫ := by linarith [hE.u (E - D), mul_nonneg (p hE).1.le E1.le]
  have e1' : 0 ≤ ⟪e', E - D⟫ := by linarith [hE.v (E - D), mul_nonneg (p hE).2.le E1.le]
  have e2 : ⟪d, D - C⟫ ≤ ⟪e, D - C⟫ := by linarith [hE.u (D - C), mul_nonneg (p hE).1.le E2]
  have e2' : ⟪d', D - C⟫ ≤ ⟪e', D - C⟫ := by linarith [hE.v (D - C), mul_nonneg (p hE).2.le E2]
  have L1 : ∀ z, br P Q A z ≤ 0 → (1 - kE) * (⟪a', z⟫ - ⟪d', z⟫) ≤ kE * (⟪a, z⟫ - ⟪d, z⟫) := fun z hz => by
    rw [hA.u, hA.v, hE.u, hE.v]
    linarith [mul_nonneg (mul_nonneg hA.s0.le (neg_nonneg.2 hz)) (sub_nonneg.2 h1)]
  have L2 : ∀ z, br P Q B z ≤ 0 → kC * (⟪a, z⟫ - ⟪c, z⟫) ≤ (1 - kC) * (⟪a', z⟫ - ⟪c', z⟫) := fun z hz => by
    rw [hC.u, hC.v, hB.u, hB.v]
    linarith [mul_nonneg (mul_nonneg hB.s0.le (neg_nonneg.2 hz)) (sub_nonneg.2 h2)]
  have l1 := L1 _ A1.le
  have l1' := L1 _ A2.le
  have l2 := L2 _ B1.le
  have l2' := L2 _ B2.le
  rw [d1, d1', sub_zero, sub_zero] at l1
  rw [c2, c2', sub_zero, sub_zero] at l2'
  have ne : ⟪a, E - D⟫ + ⟪a', E - D⟫ ≠ 0 ∨ ⟪a, D - C⟫ + ⟪a', D - C⟫ ≠ 0 := by
    by_contra! n
    have w1 := side_w R.s1 (E - D)
    have w2 := side_w R.s1 (D - C)
    rw [n.1, mul_zero, br_sub A, br_sub B, br_anti A E, br_anti A D] at w1
    rw [n.2, mul_zero, br_sub A, br_sub B, br_anti A D, br_anti A C] at w2
    have g1 := br_three (P := P) (Q := Q) C D E (A - Q)
    have g2 := br_three (P := P) (Q := Q) C D E (B - Q)
    rw [br_anti E C] at g1 g2
    rw [br_anti E B, br_anti C B, br_anti D B] at g2
    have := mul_pos (sub_pos.2 F.h) (add_pos F.s0 F.r0)
    have x1 : br P Q E (A - Q) = br P Q D (A - Q) + br P Q B (D - Q) - br P Q B (E - Q) := by linarith
    have x2 : br P Q B (C - Q) = br P Q B (D - Q) + br P Q D (A - Q) - br P Q C (A - Q) := by linarith
    rw [x1] at g1
    rw [x2] at g2
    linarith
  obtain ⟨s, h, s0, s1, r1, r2, r3, r4, r⟩ := bend (sub_pos.2 hE.k1) hE.k0 hC.k0 (sub_pos.2 hC.k1) c1 c1' d2 d2' l1 l2 l1' l2' ne
  have ev : ∀ n : ℝ³, ⟪n, (1 - s) • (E - D) + s • (D - C) - h • (P - Q)⟫ = (1 - s) * ⟪n, E - D⟫ + s * ⟪n, D - C⟫ - h * ⟪n, P - Q⟫ := fun n => by
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
  have t1 := sub_pos.2 s1
  have v1 : ⟪b, (1 - s) • (E - D) + s • (D - C) - h • (P - Q)⟫ < 0 := by rw [ev, R.s2.ug]; linarith [mul_le_mul_of_nonneg_left b1 t1.le, mul_nonneg s0.le (neg_nonneg.2 b2)]
  have v2 : ⟪c, (1 - s) • (E - D) + s • (D - C) - h • (P - Q)⟫ < 0 := by rw [ev, R.s3.ug, c2]; linarith
  have v3 : 0 < ⟪d, (1 - s) • (E - D) + s • (D - C) - h • (P - Q)⟫ := by rw [ev, R.s4.ug, d1]; linarith
  have v4 : 0 < ⟪e, (1 - s) • (E - D) + s • (D - C) - h • (P - Q)⟫ := by rw [ev, R.s5.ug]; linarith [mul_nonneg t1.le e1, mul_le_mul_of_nonneg_left e2 s0.le]
  have v1' : ⟪b', (1 - s) • (E - D) + s • (D - C) - h • (P - Q)⟫ < 0 := by rw [ev, R.s2.vg]; linarith [mul_le_mul_of_nonneg_left b1' t1.le, mul_nonneg s0.le (neg_nonneg.2 b2')]
  have v2' : ⟪c', (1 - s) • (E - D) + s • (D - C) - h • (P - Q)⟫ < 0 := by rw [ev, R.s3.vg, c2']; linarith
  have v3' : 0 < ⟪d', (1 - s) • (E - D) + s • (D - C) - h • (P - Q)⟫ := by rw [ev, R.s4.vg, d1']; linarith
  have v4' : 0 < ⟪e', (1 - s) • (E - D) + s • (D - C) - h • (P - Q)⟫ := by rw [ev, R.s5.vg]; linarith [mul_nonneg t1.le e1', mul_le_mul_of_nonneg_left e2' s0.le]
  rcases r with ⟨r5, r6⟩ | ⟨r5, r6⟩
  · exact .inl ⟨_, v1, v2, v3, v4, by rw [ev, R.s1.ug]; linarith, v1', v2', v3', v4', by rw [ev, R.s1.vg]; linarith⟩
  · refine .inr ⟨-((1 - s) • (E - D) + s • (D - C) - h • (P - Q)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [inner_neg_right]
    · linarith
    · linarith
    · rw [ev, R.s1.ug]; linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · rw [ev, R.s1.vg]; linarith
    · linarith
    · linarith

/-- The five numbers `s * br P Q X z` have the sum zero, also with the weights `k`. -/
theorem closed (hA : Arm A P Q e a e' a' kA sA) (hB : Arm B P Q a b a' b' kB sB) (hC : Arm C P Q b c b' c' kC sC) (hD : Arm D P Q c d c' d' kD sD) (hE : Arm E P Q d e d' e' kE sE) (m : ℝ) (z : ℝ³) :
    (kA - m) * (sA * br P Q A z) + (kB - m) * (sB * br P Q B z) + (kC - m) * (sC * br P Q C z) + (kD - m) * (sD * br P Q D z) + (kE - m) * (sE * br P Q E z) = 0 := by
  linear_combination (m - 1) * (hA.v z + hB.v z + hC.v z + hD.v z + hE.v z) + m * (hA.u z + hB.u z + hC.u z + hD.u z + hE.u z)

theorem order_AB (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (F : Far A B C D E P Q) (hA : Arm A P Q e a e' a' kA sA) (hB : Arm B P Q a b a' b' kB sB) (hC : Arm C P Q b c b' c' kC sC)
    (hD : Arm D P Q c d c' d' kD sD) (hE : Arm E P Q d e d' e' kE sE) (h1 : kE < kA) (h2 : kB < kC) : kB < kA := by
  by_contra! h
  have := closed hA hB hC hD hE kA (D - Q)
  rw [br_self, br_anti E D] at this
  linarith [mul_nonneg (sub_nonneg.2 h) (mul_pos hB.s0 F.r0).le, mul_pos (show 0 < kC - kA by linarith) (mul_pos hC.s0 R.o3), mul_pos (sub_pos.2 h1) (mul_pos hE.s0 R.o4)]

theorem order_D (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (F : Far A B C D E P Q) (q : 0 ≤ br P Q C (A - Q)) (hA : Arm A P Q e a e' a' kA sA) (hB : Arm B P Q a b a' b' kB sB)
    (hC : Arm C P Q b c b' c' kC sC) (hD : Arm D P Q c d c' d' kD sD) (hE : Arm E P Q d e d' e' kE sE) (h2 : kB < kC) : kE ≤ kD ∨ kD ≤ kC := by
  by_contra! h
  have := closed hA hB hC hD hE kB (A - Q)
  rw [br_self] at this
  linarith [mul_nonneg (sub_pos.2 h2).le (mul_nonneg hC.s0.le q), mul_pos (show 0 < kD - kB by linarith [h.2]) (mul_pos hD.s0 F.s0), mul_pos (show 0 < kE - kB by linarith [h.1, h.2]) (mul_pos hE.s0 R.o5)]

/-- A limit of views. -/
theorem limit {z w : ℝ³} (K : Cell a b c d e a' b' c' d' e' z) (h1 : ⟪a, w⟫ ≤ 0) (h2 : ⟪b, w⟫ ≤ 0) (h3 : 0 ≤ ⟪c, w⟫) (h4 : 0 ≤ ⟪d, w⟫) (h5 : 0 ≤ ⟪e, w⟫) (h1' : ⟪a', w⟫ ≤ 0) (h2' : ⟪b', w⟫ ≤ 0)
    (h3' : 0 ≤ ⟪c', w⟫) (h4' : 0 ≤ ⟪d', w⟫) (h5' : 0 ≤ ⟪e', w⟫) : w ∈ closure {w | Cell a b c d e a' b' c' d' e' w} := by
  have t : Tendsto (fun ε : ℝ => w + ε • z) (𝓝[>] 0) (𝓝 w) := by
    have : Continuous fun ε : ℝ => w + ε • z := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have ev : ∀ n : ℝ³, ⟪n, w + ε • z⟫ = ⟪n, w⟫ + ε * ⟪n, z⟫ := fun n => by rw [inner_add_right, real_inner_smul_right]
  have n : ∀ {n : ℝ³}, ⟪n, w⟫ ≤ 0 → ⟪n, z⟫ < 0 → ⟪n, w + ε • z⟫ < 0 := fun h h' => by rw [ev]; linarith [mul_pos hε (neg_pos.2 h')]
  have p : ∀ {n : ℝ³}, 0 ≤ ⟪n, w⟫ → 0 < ⟪n, z⟫ → 0 < ⟪n, w + ε • z⟫ := fun h h' => by rw [ev]; linarith [mul_pos hε h']
  exact ⟨n h1 K.a, n h2 K.b, p h3 K.c, p h4 K.d, p h5 K.e, n h1' K.a', n h2' K.b', p h3' K.c', p h4' K.d', p h5' K.e'⟩

/-- `E` has an outline next to the view along `DE`. -/
theorem outline_next (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (F : Far A B C D E P Q) (q : 0 ≤ br P Q C (A - Q)) (hA : Arm A P Q e a e' a' kA sA) (hB : Arm B P Q a b a' b' kB sB)
    (hC : Arm C P Q b c b' c' kC sC) (hD : Arm D P Q c d c' d' kD sD) (hE : Arm E P Q d e d' e' kE sE)
    (ch : br P Q A (B - Q) + br P Q B (C - Q) ≤ (1 - kB) * sB * (br P Q A (B - Q) * br P Q B (C - Q))) (k1 : kE ≤ kA) (h : ⟪d', A - Q⟫ + 1 < 0)
    (N : kD * (1 - ⟪d, A - Q⟫) < (1 - kD) * (0 - (⟪d', A - Q⟫ + 1))) : ∃ z, Cell d e a b c d' e' a' b' c' z := by
  have p : ∀ {X n m n' m' : ℝ³} {k s : ℝ}, Arm X P Q n m n' m' k s → 0 < (1 - k) * s ∧ 0 < k * s := fun J => ⟨mul_pos (sub_pos.2 J.k1) J.s0, mul_pos J.k0 J.s0⟩
  have f0 : 0 < br P Q C (E - Q) := by linarith [F.h3, R.o4]
  -- the values at `A`, `C` and `E`
  have g1 := hE.u (A - Q)
  have g1' := hE.v (A - Q)
  rw [R.s5.uB] at g1
  rw [R.s5.vB] at g1'
  have g2 := hA.u (E - Q)
  rw [br_anti A E, R.s5.uA] at g2
  have g3 := hB.u (C - Q)
  rw [R.s2.uB] at g3
  have aC : ⟪a, C - Q⟫ < 0 := by
    have : 1 < (1 - kB) * sB * br P Q B (C - Q) := by
      by_contra! k
      linarith [mul_le_mul_of_nonneg_left k R.o1.le, R.o2]
    linarith
  have e1 := br_inner (P := P) (Q := Q) a C A (E - Q)
  have e2 := br_inner (P := P) (Q := Q) d C A (E - Q)
  have e3 := br_inner (P := P) (Q := Q) d' C A (E - Q)
  rw [br_anti A E, R.s1.uA, R.s1.ug] at e1
  rw [br_anti A E, R.s4.uB, R.s4.ug] at e2
  rw [br_anti A E, R.s4.vB, R.s4.vg] at e3
  have tC := hD.turn (C - Q)
  rw [R.s3.uA, R.s3.vA] at tC
  have aE : ⟪a, E - Q⟫ < 0 := by
    have k : 0 < br P Q C (A - Q) * -⟪a, E - Q⟫ := by
      have e4 : br P Q C (A - Q) * kD = br P Q C (E - Q) * (kD * ⟪d, A - Q⟫ - (1 - kD) * ⟪d', A - Q⟫) + br P Q E (A - Q) * kD + det3 (C - Q) (A - Q) (E - Q) := by
        linear_combination kD * e2 - (1 - kD) * e3 + br P Q E (A - Q) * tC
      linarith [mul_pos R.o5 (neg_pos.2 aC), mul_pos hD.k0 (sub_pos.2 F.ql), mul_pos f0 (show 0 < kD * ⟪d, A - Q⟫ - (1 - kD) * ⟪d', A - Q⟫ - 1 by linarith)]
    linarith [pos_of_mul_pos_right k q]
  have w := side_w R.s4 (A - Q)
  set l := br P Q E (A - Q)
  set f3 := br P Q D (E - Q)
  have o4 : 0 < f3 := R.o4
  have x0 := (p hA).1
  have x1 := (p hE).1
  have x2 : f3 * ((1 - kE) * sE * l) < l - br P Q D (A - Q) := by
    have : f3 * (⟪d, A - Q⟫ + ⟪d', A - Q⟫) = f3 * (⟪d', A - Q⟫ + 1) - f3 * ((1 - kE) * sE * l) := by linear_combination (-f3) * g1
    linarith [mul_pos o4 (neg_pos.2 h)]
  have x3 : 0 < (1 - kA) * sA * (l - br P Q D (A - Q)) - (1 - kE) * sE * f3 := by
    linarith [mul_pos x0 (sub_pos.2 x2), mul_pos (mul_pos x1 o4) (show 0 < (1 - kA) * sA * l - 1 by linarith)]
  have x4 : 0 < kA * sA * (l - br P Q D (A - Q)) - kE * sE * f3 := by
    refine pos_of_mul_pos_right (a := 1 - kA) ?_ (sub_pos.2 hA.k1).le
    linarith [mul_pos hA.k0 x3, mul_nonneg (sub_nonneg.2 k1) (mul_pos hE.s0 o4).le]
  have sp : ∀ n X Y : ℝ³, ⟪n, X - Y⟫ = ⟪n, X - Q⟫ - ⟪n, Y - Q⟫ := fun n X Y => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have d1 : ⟪d, D - E⟫ = 0 := by rw [sp, R.s4.uA, R.s4.uB, sub_self]
  have d1' : ⟪d', D - E⟫ = 0 := by rw [sp, R.s4.vA, R.s4.vB, sub_self]
  have yE : br P Q E (D - E) = -f3 := by rw [br_sub, br_self, br_anti E D]; ring
  have yD : br P Q D (D - E) = -f3 := by rw [br_sub, br_self]; ring
  have yC : br P Q C (D - E) ≤ 0 := by rw [br_sub]; linarith [F.h2]
  have yA : br P Q A (D - E) = l - br P Q D (A - Q) := by rw [br_sub, br_anti A D, br_anti A E]; ring
  have r1 := hE.u (D - E)
  have r1' := hE.v (D - E)
  have r2 := hA.u (D - E)
  have r2' := hA.v (D - E)
  have r3 := hD.u (D - E)
  have r3' := hD.v (D - E)
  rw [d1, yE] at r1
  rw [d1', yE] at r1'
  rw [r1, yA] at r2
  rw [r1', yA] at r2'
  rw [d1, yD] at r3
  rw [d1', yD] at r3'
  have q1 := mul_pos x1 o4
  have q1' := mul_pos (p hE).2 o4
  have q2 := mul_pos (p hD).1 o4
  have q2' := mul_pos (p hD).2 o4
  have he : ⟪e, D - E⟫ < 0 := by linarith
  have he' : ⟪e', D - E⟫ < 0 := by linarith
  have ha : 0 < ⟪a, D - E⟫ := by linarith
  have ha' : 0 < ⟪a', D - E⟫ := by linarith
  have hc : 0 < ⟪c, D - E⟫ := by linarith
  have hc' : 0 < ⟪c', D - E⟫ := by linarith
  have hb : 0 < ⟪b, D - E⟫ := by linarith [hC.u (D - E), mul_nonneg (p hC).1.le (neg_nonneg.2 yC)]
  have hb' : 0 < ⟪b', D - E⟫ := by linarith [hC.v (D - E), mul_nonneg (p hC).2.le (neg_nonneg.2 yC)]
  have ev' : ∀ n : ℝ³, ⟪-n, (P - Q) - (2 : ℝ) • (D - Q)⟫ = 2 * ⟪n, D - Q⟫ - ⟪n, P - Q⟫ := fun n => by rw [inner_neg_left, inner_sub_right, real_inner_smul_right]; ring
  have n : ∀ {m z : ℝ³}, 0 < ⟪-m, z⟫ ↔ ⟪m, z⟫ < 0 := fun {m z} => by rw [inner_neg_left, neg_pos]
  refine closure_nonempty_iff (s := {z | Cell d e a b c d' e' a' b' c' z}).1 ⟨D - E, EdgeViewOfABipyramid.near ![-d, -e, a, b, c, -d', -e', a', b', c'] (D - E) ((P - Q) - (2 : ℝ) • (D - Q)) (fun i => ?_)
    fun z hz => ⟨n.1 (hz 0), n.1 (hz 1), hz 2, hz 3, hz 4, n.1 (hz 5), n.1 (hz 6), hz 7, hz 8, hz 9⟩⟩
  fin_cases i
  exacts [.inr ⟨by change ⟪-d, D - E⟫ = 0; rw [inner_neg_left, d1, neg_zero], by change 0 < ⟪-d, _⟫; rw [ev', R.s4.uA, R.s4.ug]; norm_num⟩, .inl (n.2 he), .inl ha, .inl hb, .inl hc,
    .inr ⟨by change ⟪-d', D - E⟫ = 0; rw [inner_neg_left, d1', neg_zero], by change 0 < ⟪-d', _⟫; rw [ev', R.s4.vA, R.s4.vg]; norm_num⟩, .inl (n.2 he'), .inl ha', .inl hb', .inl hc']

/-! ### The solid -/

variable {x : Fin 7 → ℝ³} {iA iB iC iD iE iP iQ : Fin 7}

/-- The edge from `i` to `j` between the faces with the normals `n` and `n'`: If one of them is visible and the other one is hidden, then the edge is a side of the outline. -/
def IsEdge (x : Fin 7 → ℝ³) (i j : Fin 7) (n n' : ℝ³) : Prop := ∀ z, ⟪n, z⟫ * ⟪n', z⟫ < 0 → Side x z i j

theorem IsEdge.swap {i j : Fin 7} {n n' : ℝ³} (h : IsEdge x i j n n') : IsEdge x i j n' n := fun z hz => h z (by rwa [mul_comm])

theorem IsEdge.symm {i j : Fin 7} {n n' : ℝ³} (h : IsEdge x i j n n') : IsEdge x j i n' n := fun z hz => (h z (by rwa [mul_comm])).symm

theorem IsEdge.reflect {i j : Fin 7} {n n' : ℝ³} (h : IsEdge x i j n n') : IsEdge (fun i => -x i) i j (-n') (-n) := fun z hz => by
  obtain ⟨m, h1, h2, h3⟩ := h z (by rw [inner_neg_left, inner_neg_left] at hz; linarith)
  have e : ∀ u v : ℝ³, ⟪-m, -u - -v⟫ = ⟪m, u - v⟫ := fun u v => by rw [← neg_sub', inner_neg_neg]
  exact ⟨-m, by rw [inner_neg_left, h1, neg_zero], by rw [e, h2], fun j a b => by rw [e]; exact h3 j a b⟩

theorem edge {i j : Fin 7} {t t' : Finset (Fin 7)} {n n' : ℝ³} (h : IsOuterNormal x t n) (h' : IsOuterNormal x t' n')
    (ht : i ∈ t ∧ j ∈ t ∧ i ∈ t' ∧ j ∈ t' ∧ ∀ k ∈ t, k ∈ t' → k = i ∨ k = j := by decide) : IsEdge x i j n n' := fun z hz => by
  rcases mul_neg_iff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact side h h' h1 h2 i j ht
  · exact side h' h h2 h1 i j ⟨ht.2.2.1, ht.2.2.2.1, ht.1, ht.2.1, fun k a b => ht.2.2.2.2 k b a⟩

/-- The angles at `A` and at `B` are at least 180 degrees, and `C` and `E` do not have an outline. The vertices have the numbers `iA`, …, `iQ`. -/
structure Pack (x : Fin 7 → ℝ³) (iA iB iC iD iE iP iQ : Fin 7) (a b c d e a' b' c' d' e' : ℝ³) : Prop where
  R : Ring (x iA) (x iB) (x iC) (x iD) (x iE) (x iP) (x iQ) a b c d e a' b' c' d' e'
  inj : Function.Injective ![iA, iB, iC, iD, iE, iP, iQ]
  q : 0 ≤ br (x iP) (x iQ) (x iC) (x iA - x iQ)
  t : 0 ≤ br (x iP) (x iQ) (x iB) (x iE - x iQ)
  nC : ¬ ∃ z, Cell b c d e a b' c' d' e' a' z
  nE : ¬ ∃ z, Cell d e a b c d' e' a' b' c' z
  AB : IsEdge x iA iB a a'
  BC : IsEdge x iB iC b b'
  CD : IsEdge x iC iD c c'
  DE : IsEdge x iD iE d d'
  EA : IsEdge x iE iA e e'
  AP : IsEdge x iA iP e a
  AQ : IsEdge x iA iQ e' a'
  BP : IsEdge x iB iP a b
  BQ : IsEdge x iB iQ a' b'
  CP : IsEdge x iC iP b c
  CQ : IsEdge x iC iQ b' c'
  EP : IsEdge x iE iP d e
  EQ : IsEdge x iE iQ d' e'

theorem Pack.mirror (K : Pack x iA iB iC iD iE iP iQ a b c d e a' b' c' d' e') : Pack x iB iA iE iD iC iQ iP a' e' d' c' b' a e d c b where
  R := K.R.other
  inj := by
    have : ![iB, iA, iE, iD, iC, iQ, iP] = ![iA, iB, iC, iD, iE, iP, iQ] ∘ ![1, 0, 4, 3, 2, 6, 5] := by ext i; fin_cases i <;> rfl
    rw [this]; exact K.inj.comp (by decide)
  q := by rw [br_flip']; exact K.t
  t := by rw [br_flip']; exact K.q
  nC := fun ⟨z, K'⟩ => K.nE ⟨z, K'.b', K'.a', K'.e', K'.d', K'.c', K'.b, K'.a, K'.e, K'.d, K'.c⟩
  nE := fun ⟨z, K'⟩ => K.nC ⟨z, K'.b', K'.a', K'.e', K'.d', K'.c', K'.b, K'.a, K'.e, K'.d, K'.c⟩
  AB := K.AB.symm
  BC := K.EA.symm
  CD := K.DE.symm
  DE := K.CD.symm
  EA := K.BC.symm
  AP := K.BQ.swap
  AQ := K.BP.swap
  BP := K.AQ.swap
  BQ := K.AP.swap
  CP := K.EQ.swap
  CQ := K.EP.swap
  EP := K.CQ.swap
  EQ := K.CP.swap

theorem Step.reflect (S : Step A B C D E P Q a a') : Step (-A) (-B) (-C) (-D) (-E) (-Q) (-P) (-a') (-a) := by
  have h : ∀ n X : ℝ³, ⟪-n, -X - -P⟫ = ⟪n, X - Q⟫ - ⟪n, P - Q⟫ := fun n X => by rw [← neg_sub', inner_neg_neg, ← inner_sub_right, sub_sub_sub_cancel_right]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := S
  constructor <;> simp only [h, sub_self, inner_zero_right, h11, h12] <;> linarith

/-- The solid `-x` with exchanged apexes. -/
theorem Pack.reflect (K : Pack x iA iB iC iD iE iP iQ a b c d e a' b' c' d' e') :
    Pack (fun i => -x i) iA iB iC iD iE iQ iP (-a') (-b') (-c') (-d') (-e') (-a) (-b) (-c) (-d) (-e) := by
  have o : ∀ X Y : ℝ³, br (-x iQ) (-x iP) (-X) (-Y - -x iP) = br (x iP) (x iQ) X (Y - x iQ) := fun X Y => by simp only [br, det3, PiLp.sub_apply, PiLp.neg_apply]; ring
  have j : ∀ {X a b : ℝ³}, Joint X (x iP) (x iQ) a b → Joint (-X) (-x iQ) (-x iP) (-a) (-b) := fun {X a b} ⟨c, c0, h⟩ => ⟨c, c0, fun z => by
    rw [inner_neg_left, inner_neg_left, h]; simp only [br, det3, PiLp.sub_apply, PiLp.neg_apply]; ring⟩
  have n : ∀ {a b c d e a' b' c' d' e' z : ℝ³}, Cell (-a') (-b') (-c') (-d') (-e') (-a) (-b) (-c) (-d) (-e) z → Cell a b c d e a' b' c' d' e' (-z) := fun K => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := K
    simp only [inner_neg_left] at *
    constructor <;> rw [inner_neg_right] <;> assumption
  have R := K.R
  exact {
    R := ⟨Step.reflect R.s1, Step.reflect R.s2, Step.reflect R.s3, Step.reflect R.s4, Step.reflect R.s5, by rw [o]; exact R.o1, by rw [o]; exact R.o2, by rw [o]; exact R.o3, by rw [o]; exact R.o4,
      by rw [o]; exact R.o5, j R.k1, j R.k2, j R.k3, j R.k4, j R.k5, j R.j1, j R.j2, j R.j3, j R.j4, j R.j5⟩
    inj := by
      have : ![iA, iB, iC, iD, iE, iQ, iP] = ![iA, iB, iC, iD, iE, iP, iQ] ∘ ![0, 1, 2, 3, 4, 6, 5] := by ext i; fin_cases i <;> rfl
      rw [this]; exact K.inj.comp (by decide)
    q := by rw [o]; exact K.q
    t := by rw [o]; exact K.t
    nC := fun ⟨_, h⟩ => K.nC ⟨_, n h⟩
    nE := fun ⟨_, h⟩ => K.nE ⟨_, n h⟩
    AB := K.AB.reflect
    BC := K.BC.reflect
    CD := K.CD.reflect
    DE := K.DE.reflect
    EA := K.EA.reflect
    AP := K.AQ.reflect.swap
    AQ := K.AP.reflect.swap
    BP := K.BQ.reflect.swap
    BQ := K.BP.reflect.swap
    CP := K.CQ.reflect.swap
    CQ := K.CP.reflect.swap
    EP := K.EQ.reflect.swap
    EQ := K.EP.reflect.swap }

/-! ### The outline of the pentagon and an outline around `A` -/

theorem mem4 {f : Fin 4 → ℝ} (h0 : f 0 ≤ 0) (h1 : f 1 ≤ 0) (h2 : f 2 ≤ 0) (h3 : f 3 ≤ 0) (i : Fin 4) : f i ≤ 0 := by fin_cases i <;> assumption

theorem all5 {p : Fin 5 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) (i : Fin 5) : p i := by fin_cases i <;> assumption

theorem Pack.pair (K : Pack x iA iB iC iD iE iP iQ a b c d e a' b' c' d' e') (hA : Arm (x iA) (x iP) (x iQ) e a e' a' kA sA) (hB : Arm (x iB) (x iP) (x iQ) a b a' b' kB sB)
    (hC : Arm (x iC) (x iP) (x iQ) b c b' c' kC sC) (hD : Arm (x iD) (x iP) (x iQ) c d c' d' kD sD) (hE : Arm (x iE) (x iP) (x iQ) d e d' e' kE sE)
    (ch : kA * sA * (br (x iP) (x iQ) (x iA) (x iB - x iQ) * br (x iP) (x iQ) (x iE) (x iA - x iQ)) < br (x iP) (x iQ) (x iA) (x iB - x iQ) + br (x iP) (x iQ) (x iE) (x iA - x iQ))
    (w0 : w ≠ 0) (hw : w ∈ closure {w | Cell e a b c d e' a' b' c' d' w}) (tA : 0 ≤ kA * ⟪a, w⟫ - (1 - kA) * ⟪a', w⟫) (tB : 0 ≤ kB * ⟪b, w⟫ - (1 - kB) * ⟪b', w⟫)
    (tC : 0 ≤ kC * ⟪c, w⟫ - (1 - kC) * ⟪c', w⟫) (tD : 0 ≤ kD * ⟪d, w⟫ - (1 - kD) * ⟪d', w⟫) (tE : 0 ≤ kE * ⟪e, w⟫ - (1 - kE) * ⟪e', w⟫) (L : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => L (x i)) := by
  have R := K.R
  have o1 := R.o1
  have o5 := R.o5
  have ht := K.t
  set m := br (x iP) (x iQ) (x iA) (x iB - x iQ) with hm
  set l := br (x iP) (x iQ) (x iE) (x iA - x iQ) with hl
  set v := l • (x iP - x iB) + m • (x iP - x iE) with hv
  have sp : ∀ n X : ℝ³, ⟪n, x iP - X⟫ = ⟪n, x iP - x iQ⟫ - ⟪n, X - x iQ⟫ := fun n X => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have ev : ∀ n : ℝ³, ⟪n, v⟫ = l * (⟪n, x iP - x iQ⟫ - ⟪n, x iB - x iQ⟫) + m * (⟪n, x iP - x iQ⟫ - ⟪n, x iE - x iQ⟫) := fun n => by
    rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right, sp n (x iB), sp n (x iE)]
  -- the point of the segment from `B` to `E` in the plane of `A`, `P`, `Q`
  have dep : ∀ n : ℝ³, m * ⟪n, x iE - x iQ⟫ = -l * ⟪n, x iB - x iQ⟫ - br (x iP) (x iQ) (x iB) (x iE - x iQ) * ⟪n, x iA - x iQ⟫ + det3 (x iA - x iQ) (x iB - x iQ) (x iE - x iQ) * ⟪n, x iP - x iQ⟫ := fun n => by
    have := br_inner (P := x iP) (Q := x iQ) n (x iA) (x iB) (x iE - x iQ)
    rw [br_anti (x iA) (x iE)] at this
    linarith
  have hEA := hA.v (x iE - x iQ)
  rw [br_anti (x iA) (x iE), R.s5.vA] at hEA
  have dp := dep a'
  rw [R.s1.vA, R.s1.vB, R.s1.vg, hEA] at dp
  have n : ∀ n : ℝ³, ⟪n, x iP - x iQ⟫ = -1 → ⟪n, x iA - x iQ⟫ ≤ 0 → ⟪n, v⟫ < 0 := fun n h h' => by
    rw [ev]
    have := dep n
    rw [h] at this ⊢
    linarith [mul_nonneg ht (neg_nonneg.2 h')]
  have a1 : 0 < ⟪a, v⟫ := by rw [ev, R.s1.ug, R.s1.uB]; linarith [mul_pos o1 (sub_pos.2 R.s1.uE)]
  have a2 : 0 < ⟪b, v⟫ := by rw [ev, R.s2.ug, R.s2.uA]; linarith [mul_pos o1 (sub_pos.2 R.s2.uD)]
  have a3 : 0 < ⟪c, v⟫ := by rw [ev, R.s3.ug]; linarith [mul_pos o1 (sub_pos.2 R.s3.uC), mul_pos o5 (sub_pos.2 R.s3.uE)]
  have a4 : 0 < ⟪d, v⟫ := by rw [ev, R.s4.ug, R.s4.uB]; linarith [mul_pos o5 (sub_pos.2 R.s4.uD)]
  have a5 : 0 < ⟪e, v⟫ := by rw [ev, R.s5.ug, R.s5.uA]; linarith [mul_pos o5 (sub_pos.2 R.s5.uC)]
  have a1' := n a' R.s1.vg R.s1.vA.le
  have a2' := n b' R.s2.vg R.s2.vE.le
  have a3' := n c' R.s3.vg R.s3.vD.le
  have a4' := n d' R.s4.vg R.s4.vC.le
  have a5' := n e' R.s5.vg R.s5.vB.le
  have v0 : v ≠ 0 := by intro h; rw [h, inner_zero_right] at a1; exact a1.false
  have O : HasOutline x v ![iA, iB, iC, iD, iE] := ⟨v0, all5 (K.AB v (mul_neg_of_pos_of_neg a1 a1')) (K.BC v (mul_neg_of_pos_of_neg a2 a2')) (K.CD v (mul_neg_of_pos_of_neg a3 a3'))
    (K.DE v (mul_neg_of_pos_of_neg a4 a4')) (K.EA v (mul_neg_of_pos_of_neg a5 a5'))⟩
  have O' : ∀ w, Cell e a b c d e' a' b' c' d' w → HasOutline x w ![iE, iP, iB, iQ] := fun w H => by
    refine ⟨H.ne, fun i => ?_⟩
    fin_cases i
    exacts [K.EP w (mul_neg_of_pos_of_neg H.e H.a), K.BP.symm w (mul_neg_of_pos_of_neg H.c H.b), K.BQ w (mul_neg_of_neg_of_pos H.b' H.c'), K.EQ.symm w (mul_neg_of_neg_of_pos H.a' H.e')]
  have inj5 : Function.Injective ![iA, iB, iC, iD, iE] := by
    have : ![iA, iB, iC, iD, iE] = ![iA, iB, iC, iD, iE, iP, iQ] ∘ ![0, 1, 2, 3, 4] := by ext i; fin_cases i <;> rfl
    rw [this]; exact K.inj.comp (by decide)
  have inj4 : Function.Injective ![iE, iP, iB, iQ] := by
    have : ![iE, iP, iB, iQ] = ![iA, iB, iC, iD, iE, iP, iQ] ∘ ![4, 5, 1, 6] := by ext i; fin_cases i <;> rfl
    rw [this]; exact K.inj.comp (by decide)
  have T : ∀ {A B C D E a b a' b' : ℝ³} {k s : ℝ}, Step A B C D E (x iP) (x iQ) a a' → Step B C D E A (x iP) (x iQ) b b' → Arm B (x iP) (x iQ) a b a' b' k s → 0 < br (x iP) (x iQ) B (C - x iQ) →
      0 < ⟪b, v⟫ → ⟪b', v⟫ < 0 → 0 ≤ k * ⟪b, w⟫ - (1 - k) * ⟪b', w⟫ → 0 ≤ det3 (B - A) (C - B) v * det3 (B - A) (C - B) w := fun S T J o h h' h'' => by
    obtain ⟨κ, κ0, e⟩ := turn_eq S T J o
    rw [e, e]
    have := mul_pos J.k0 h
    have := mul_pos (sub_pos.2 J.k1) (neg_pos.2 h')
    exact mul_nonneg (mul_nonneg κ0.le (by linarith)) (mul_nonneg κ0.le h'')
  suffices sub : ∀ w', Cell e a b c d e' a' b' c' d' w' → ∀ i, PairOfOutlines.turn x (k := 1) ![iE, iP, iB, iQ] i v * PairOfOutlines.turn x (k := 1) ![iE, iP, iB, iQ] i w' ≤ 0 from
    twoOutlinesWithOppositeTurnsAreLocallyRupert 7 2 1 x ![iA, iB, iC, iD, iE] ![iE, iP, iB, iQ] v w inj5 inj4 O
      (all5 (T R.s1 R.s2 hB R.o2 a2 a2' tB) (T R.s2 R.s3 hC R.o3 a3 a3' tC) (T R.s3 R.s4 hD R.o4 a4 a4' tD) (T R.s4 R.s5 hE R.o5 a5 a5' tE) (T R.s5 R.s1 hA R.o1 a1 a1' tA)) w0
      (closure_mono (t := {w' | HasOutline x w' ![iE, iP, iB, iQ] ∧ ∀ i, PairOfOutlines.turn x (k := 1) ![iE, iP, iB, iQ] i v * PairOfOutlines.turn x (k := 1) ![iE, iP, iB, iQ] i w' ≤ 0})
        (fun w' H => ⟨O' w' H, sub w' H⟩) hw) L
  intro w' H
  obtain ⟨σ, hσ⟩ := PentagonOutline.turns_of_outline (k := 3) (by omega) inj4 (O' w' H)
  have pos := PairOfOutlines.turn_pos (k := 1) inj4 hσ
  have f3 : ∀ z, det3 (x iE - x iQ) (x iP - x iE) z = -br (x iP) (x iQ) (x iE) z := fun z => by simp only [br, det3, PiLp.sub_apply]; ring
  have f1 : ∀ z, det3 (x iB - x iP) (x iQ - x iB) z = br (x iP) (x iQ) (x iB) z := fun z => by simp only [br, det3, PiLp.sub_apply]; ring
  have f2 : ∀ z, det3 (x iQ - x iB) (x iE - x iQ) z = det3 (x iB - x iP) (x iQ - x iB) z + det3 (x iE - x iQ) (x iP - x iE) z - det3 (x iP - x iE) (x iB - x iP) z := fun z => by
    simp only [det3, PiLp.sub_apply]; ring
  have f0 : det3 (x iP - x iE) (x iB - x iP) v = 0 := by
    rw [hv]; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have g : ∀ X, br (x iP) (x iQ) X v = -(l * br (x iP) (x iQ) X (x iB - x iQ)) - m * br (x iP) (x iQ) X (x iE - x iQ) := fun X => by
    have := br_axis (P := x iP) (Q := x iQ) X
    rw [hv, br_comb, br_sub, br_sub X _ (x iE), this]; ring
  have g3 : det3 (x iE - x iQ) (x iP - x iE) v ≤ 0 := by
    rw [f3, g, br_self, br_anti (x iE) (x iB)]; linarith [mul_nonneg o5.le ht]
  have g1 : det3 (x iB - x iP) (x iQ - x iB) v ≤ 0 := by
    rw [f1, g, br_self]; linarith [mul_nonneg o1.le ht]
  have σ0 : 0 < σ := by
    have p3 : 0 < σ * det3 (x iE - x iQ) (x iP - x iE) w' := pos 3
    refine pos_of_mul_pos_left p3 (le_of_lt ?_)
    rw [f3]
    have := hE.u w'
    by_contra! k
    linarith [mul_nonneg (mul_pos (sub_pos.2 hE.k1) hE.s0).le (show 0 ≤ br (x iP) (x iQ) (x iE) w' by linarith), H.a, H.e]
  have key : ∀ i, PairOfOutlines.turn x (k := 1) ![iE, iP, iB, iQ] i v ≤ 0 := mem4 f0.le g1 (by
    change det3 (x iQ - x iB) (x iE - x iQ) v ≤ 0
    rw [f2, f0]; linarith) g3
  intro i
  exact mul_nonpos_of_nonpos_of_nonneg (key i) (pos_of_mul_pos_right (pos i) σ0.le).le

/-! ### Two quadrilateral outlines -/

theorem small {ι : Type*} [Finite ι] (f g : ι → ℝ) (h : ∀ i, 0 < f i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 < f i + ε * g i := by
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, 0 < f i + ε * g i := eventually_all.2 fun i => by
    have k : Continuous fun ε : ℝ => f i + ε * g i := by fun_prop
    exact ((k.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds (by simpa using h i))
  obtain ⟨ε, h1, h2⟩ := (ev.and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

/-- There is a view in the direction of `C` with the outline around `A`. -/
theorem Pack.quads (K : Pack x iA iB iC iD iE iP iQ a b c d e a' b' c' d' e') (hA : Arm (x iA) (x iP) (x iQ) e a e' a' kA sA)
    (hD : Arm (x iD) (x iP) (x iQ) c d c' d' kD sD) (hE : Arm (x iE) (x iP) (x iQ) d e d' e' kE sE)
    (h : br (x iP) (x iQ) (x iC) (x iA - x iQ) < br (x iP) (x iQ) (x iC) (x iE - x iQ)) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  have R := K.R
  have F := far R K.q K.t K.nC K.nE
  have q := K.q
  have f : ∀ n X : ℝ³, ⟪n, X - x iP⟫ = ⟪n, X - x iQ⟫ - ⟪n, x iP - x iQ⟫ := fun n X => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have wC := (miss R K.q K.nC).1
  have w4 := side_w R.s5 (x iC - x iQ)
  rw [br_anti (x iE) (x iC), br_anti (x iA) (x iC)] at w4
  have w4 : ⟪e, x iC - x iQ⟫ + ⟪e', x iC - x iQ⟫ < 0 := by
    by_contra! k
    linarith [mul_nonneg R.o5.le k]
  obtain ⟨ε, ε0, hε⟩ := small ![-(⟪e, x iC - x iQ⟫ + ⟪e', x iC - x iQ⟫), ⟪b, x iC - x iQ⟫ - ⟪d, x iC - x iQ⟫, ⟪b', x iC - x iQ⟫ - ⟪d', x iC - x iQ⟫]
    ![-(⟪e, x iD - x iQ⟫ + ⟪e', x iD - x iQ⟫), ⟪b, x iD - x iQ⟫ - ⟪d, x iD - x iQ⟫, ⟪b', x iD - x iQ⟫ - ⟪d', x iD - x iQ⟫] (fun i => by
      fin_cases i <;> simp
      · linarith
      · rw [R.s2.uB]; exact R.s4.uE
      · rw [R.s2.vB]; exact R.s4.vE)
  have h0 := hε 0
  have h1 := hε 1
  have h2 := hε 2
  simp only [Matrix.cons_val] at h0 h1 h2
  set y := (1 : ℝ) • (x iC - x iQ) + ε • (x iD - x iQ) with hy
  have ey : ∀ n : ℝ³, ⟪n, y⟫ = ⟪n, x iC - x iQ⟫ + ε * ⟪n, x iD - x iQ⟫ := fun n => by rw [hy, inner_add_right, real_inner_smul_right, real_inner_smul_right, one_mul]
  have yA : br (x iP) (x iQ) (x iA) y ≤ 0 := by
    rw [hy, br_comb, br_anti (x iA) (x iC), br_anti (x iA) (x iD)]; linarith [mul_pos ε0 F.s0]
  have yB : 0 < br (x iP) (x iQ) (x iB) y := by rw [hy, br_comb]; linarith [mul_pos ε0 F.r0, R.o2]
  have yC : 0 ≤ br (x iP) (x iQ) (x iC) y := by rw [hy, br_comb, br_self]; linarith [mul_pos ε0 R.o3]
  have yD : br (x iP) (x iQ) (x iD) y < 0 := by rw [hy, br_comb, br_self, br_anti (x iD) (x iC)]; linarith [R.o3]
  have yE : br (x iP) (x iQ) (x iE) y < 0 := by
    rw [hy, br_comb, br_anti (x iE) (x iC), br_anti (x iE) (x iD)]; linarith [mul_pos ε0 R.o4, F.h3, R.o4]
  have p : ∀ {X n m n' m' : ℝ³} {k s : ℝ}, Arm X (x iP) (x iQ) n m n' m' k s → 0 < (1 - k) * s ∧ 0 < k * s := fun J => ⟨mul_pos (sub_pos.2 J.k1) J.s0, mul_pos J.k0 J.s0⟩
  have z1 : ⟪a, y⟫ ≤ ⟪e, y⟫ := by linarith [hA.u y, mul_nonneg (p hA).1.le (neg_nonneg.2 yA)]
  have z1' : ⟪a', y⟫ ≤ ⟪e', y⟫ := by linarith [hA.v y, mul_nonneg (p hA).2.le (neg_nonneg.2 yA)]
  have z2 : ⟪d, y⟫ < ⟪c, y⟫ := by linarith [hD.u y, mul_pos (p hD).1 (neg_pos.2 yD)]
  have z2' : ⟪d', y⟫ < ⟪c', y⟫ := by linarith [hD.v y, mul_pos (p hD).2 (neg_pos.2 yD)]
  have z3 : ⟪e, y⟫ < ⟪d, y⟫ := by linarith [hE.u y, mul_pos (p hE).1 (neg_pos.2 yE)]
  have z3' : ⟪e', y⟫ < ⟪d', y⟫ := by linarith [hE.v y, mul_pos (p hE).2 (neg_pos.2 yE)]
  have z4 : ⟪d, y⟫ < ⟪b, y⟫ := by rw [ey, ey]; linarith
  have z4' : ⟪d', y⟫ < ⟪b', y⟫ := by rw [ey, ey]; linarith
  have z5 : ⟪e, y⟫ + ⟪e', y⟫ < 0 := by rw [ey, ey]; linarith
  have z6 : 0 < ⟪d, y⟫ + ⟪d', y⟫ := by rw [ey, ey, R.s4.uA, R.s4.vA]; linarith
  obtain ⟨m, l, r⟩ : ∃ m, max ⟪e, y⟫ (-⟪d', y⟫) < m ∧ m < min ⟪d, y⟫ (-⟪e', y⟫) :=
    exists_between (max_lt (lt_min z3 (by linarith)) (lt_min (by linarith) (by linarith)))
  obtain ⟨l1, l2⟩ := max_lt_iff.1 l
  obtain ⟨r1, r2⟩ := lt_min_iff.1 r
  have ev : ∀ n : ℝ³, ⟪n, (1 : ℝ) • y + (-m) • (x iP - x iQ)⟫ = ⟪n, y⟫ - m * ⟪n, x iP - x iQ⟫ := fun n => by rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  have V : Cell e a b c d e' a' b' c' d' ((1 : ℝ) • y + (-m) • (x iP - x iQ)) := by
    constructor <;> rw [ev]
    · rw [R.s5.ug]; linarith
    · rw [R.s1.ug]; linarith
    · rw [R.s2.ug]; linarith
    · rw [R.s3.ug]; linarith
    · rw [R.s4.ug]; linarith
    · rw [R.s5.vg]; linarith
    · rw [R.s1.vg]; linarith
    · rw [R.s2.vg]; linarith
    · rw [R.s3.vg]; linarith
    · rw [R.s4.vg]; linarith
  have bv : ∀ X, br (x iP) (x iQ) X ((1 : ℝ) • y + (-m) • (x iP - x iQ)) = br (x iP) (x iQ) X y := fun X => by rw [br_comb, br_axis]; ring
  obtain ⟨s, -, -, W⟩ := R.other.straight (by rw [br_flip']; exact K.t) (by rw [f, f, R.s3.ug, R.s3.vg]; linarith [(miss' R K.t K.nE).2])
  have bw : ∀ X, br (x iP) (x iQ) X (s • (x iQ - x iP) - (x iB - x iP)) = -br (x iP) (x iQ) X (x iB - x iQ) := fun X => by simp only [br, det3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have O : HasOutline x ((1 : ℝ) • y + (-m) • (x iP - x iQ)) ![iE, iP, iB, iQ] := by
    refine ⟨V.ne, fun i => ?_⟩
    fin_cases i
    exacts [K.EP _ (mul_neg_of_pos_of_neg V.e V.a), K.BP.symm _ (mul_neg_of_pos_of_neg V.c V.b), K.BQ _ (mul_neg_of_neg_of_pos V.b' V.c'), K.EQ.symm _ (mul_neg_of_neg_of_pos V.a' V.e')]
  have O' : HasOutline x (s • (x iQ - x iP) - (x iB - x iP)) ![iA, iP, iC, iQ] := by
    refine ⟨W.ne, fun i => ?_⟩
    fin_cases i
    exacts [K.AP _ (mul_neg_of_pos_of_neg W.c' W.b'), K.CP.symm _ (mul_neg_of_pos_of_neg W.e' W.a'), K.CQ _ (mul_neg_of_neg_of_pos W.a W.e), K.AQ.symm _ (mul_neg_of_neg_of_pos W.b W.c)]
  have inj1 : Function.Injective ![iE, iP, iB, iQ] := by
    have : ![iE, iP, iB, iQ] = ![iA, iB, iC, iD, iE, iP, iQ] ∘ ![4, 5, 1, 6] := by ext i; fin_cases i <;> rfl
    rw [this]; exact K.inj.comp (by decide)
  have inj2 : Function.Injective ![iA, iP, iC, iQ] := by
    have : ![iA, iP, iC, iQ] = ![iA, iB, iC, iD, iE, iP, iQ] ∘ ![0, 5, 2, 6] := by ext i; fin_cases i <;> rfl
    rw [this]; exact K.inj.comp (by decide)
  have e : ∀ (i : Fin 7) (z : ℝ³), det3 (x iQ - x iP) (x i - x iP) z = -br (x iP) (x iQ) (x i) z := fun i z => by simp only [br, det3, PiLp.sub_apply]; ring
  refine twoQuadrilateralsWithACommonDiagonalAreLocallyRupert 7 x iE iB iA iC iP iQ _ _ inj1 inj2 O O' ?_ ?_ ?_ ?_ L <;>
    change 0 ≤ det3 (x iQ - x iP) _ _ * det3 (x iQ - x iP) _ _ <;> rw [e, e, neg_mul_neg]
  · rw [bv, bv]; exact mul_nonneg_of_nonpos_of_nonpos yE.le yA
  · rw [bv, bv]; exact mul_nonneg yB.le yC
  · rw [bw, bw, br_self]; simp
  · rw [bw, bw, neg_mul_neg, br_anti (x iC) (x iB), br_anti (x iE) (x iB), neg_mul_neg]; exact mul_nonneg R.o2.le K.t

/-! ### The two views -/

/-- The view along `EA`. -/
theorem Pack.along (K : Pack x iA iB iC iD iE iP iQ a b c d e a' b' c' d' e') (hA : Arm (x iA) (x iP) (x iQ) e a e' a' kA sA) (hB : Arm (x iB) (x iP) (x iQ) a b a' b' kB sB)
    (hC : Arm (x iC) (x iP) (x iQ) b c b' c' kC sC) (hD : Arm (x iD) (x iP) (x iQ) c d c' d' kD sD) (hE : Arm (x iE) (x iP) (x iQ) d e d' e' kE sE)
    (ch : kA * sA * (br (x iP) (x iQ) (x iA) (x iB - x iQ) * br (x iP) (x iQ) (x iE) (x iA - x iQ)) < br (x iP) (x iQ) (x iA) (x iB - x iQ) + br (x iP) (x iQ) (x iE) (x iA - x iQ))
    (h : br (x iP) (x iQ) (x iC) (x iE - x iQ) ≤ br (x iP) (x iQ) (x iC) (x iA - x iQ)) (k1 : kE < kA) (k2 : kB < kC) (k3 : kE ≤ kD) (L : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => L (x i)) := by
  have R := K.R
  have F := far R K.q K.t K.nC K.nE
  have k0 := order_AB R F hA hB hC hD hE k1 k2
  have p : ∀ {X n m n' m' : ℝ³} {k s : ℝ}, Arm X (x iP) (x iQ) n m n' m' k s → 0 < (1 - k) * s ∧ 0 < k * s := fun J => ⟨mul_pos (sub_pos.2 J.k1) J.s0, mul_pos J.k0 J.s0⟩
  have sp : ∀ n : ℝ³, ⟪n, x iE - x iA⟫ = ⟪n, x iE - x iQ⟫ - ⟪n, x iA - x iQ⟫ := fun n => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  obtain ⟨s, -, -, Z⟩ := R.straight K.q (miss R K.q K.nC).2
  have e1 : ⟪e, x iE - x iA⟫ = 0 := by rw [sp, R.s5.uA, R.s5.uB, sub_self]
  have e1' : ⟪e', x iE - x iA⟫ = 0 := by rw [sp, R.s5.vA, R.s5.vB, sub_self]
  have a1 : ⟪a, x iE - x iA⟫ < 0 := by rw [sp, R.s1.uA]; linarith [R.s1.uE]
  have a1' : ⟪a', x iE - x iA⟫ < 0 := by rw [sp, R.s1.vA]; linarith [R.s1.vE]
  have d1 : 0 < ⟪d, x iE - x iA⟫ := by rw [sp, R.s4.uB]; linarith [R.s4.uC]
  have d1' : 0 < ⟪d', x iE - x iA⟫ := by rw [sp, R.s4.vB]; linarith [R.s4.vC]
  have wC : br (x iP) (x iQ) (x iC) (x iE - x iA) ≤ 0 := by rw [br_sub]; linarith
  have wD : br (x iP) (x iQ) (x iD) (x iE - x iA) ≤ 0 := by
    rw [br_sub]
    have g := br_three (P := x iP) (Q := x iQ) (x iC) (x iD) (x iE) (x iA - x iQ)
    rw [br_anti (x iE) (x iC)] at g
    have f0 : 0 < br (x iP) (x iQ) (x iC) (x iE - x iQ) := by linarith [F.h3, R.o4]
    by_contra! k
    linarith [mul_pos f0 k, mul_pos R.o3 R.o5, mul_nonneg R.o4.le (sub_nonneg.2 h)]
  have c1 : 0 < ⟪c, x iE - x iA⟫ := by linarith [hD.u (x iE - x iA), mul_nonneg (p hD).1.le (neg_nonneg.2 wD)]
  have c1' : 0 < ⟪c', x iE - x iA⟫ := by linarith [hD.v (x iE - x iA), mul_nonneg (p hD).2.le (neg_nonneg.2 wD)]
  have b1 : 0 < ⟪b, x iE - x iA⟫ := by linarith [hC.u (x iE - x iA), mul_nonneg (p hC).1.le (neg_nonneg.2 wC)]
  have b1' : 0 < ⟪b', x iE - x iA⟫ := by linarith [hC.v (x iE - x iA), mul_nonneg (p hC).2.le (neg_nonneg.2 wC)]
  have tA : kA * ⟪a, x iE - x iA⟫ - (1 - kA) * ⟪a', x iE - x iA⟫ = 0 := by rw [hA.turn, e1, e1']; ring
  have tB : 0 ≤ kB * ⟪a, x iE - x iA⟫ - (1 - kB) * ⟪a', x iE - x iA⟫ := by linarith [mul_nonneg (sub_pos.2 k0).le (show 0 ≤ -(⟪a, x iE - x iA⟫ + ⟪a', x iE - x iA⟫) by linarith)]
  rw [← hB.turn] at tB
  have tC : 0 ≤ kC * ⟪b, x iE - x iA⟫ - (1 - kC) * ⟪b', x iE - x iA⟫ := by linarith [mul_nonneg (sub_pos.2 k2).le (add_pos b1 b1').le]
  rw [← hC.turn] at tC
  have tE : kE * ⟪d, x iE - x iA⟫ - (1 - kE) * ⟪d', x iE - x iA⟫ = 0 := by rw [← hE.turn, e1, e1']; ring
  have tD : 0 ≤ kD * ⟪d, x iE - x iA⟫ - (1 - kD) * ⟪d', x iE - x iA⟫ := by linarith [mul_nonneg (sub_nonneg.2 k3) (add_pos d1 d1').le]
  exact K.pair hA hB hC hD hE ch (fun h => by rw [h, inner_zero_right] at a1; exact a1.false) (limit Z e1.le a1.le b1.le c1.le d1.le e1'.le a1'.le b1'.le c1'.le d1'.le) tA.ge tB tC tD
    (by rw [hE.turn, tE]) L

/-- A view in the plane of the face `EAQ`. -/
theorem Pack.second (K : Pack x iA iB iC iD iE iP iQ a b c d e a' b' c' d' e') (hA : Arm (x iA) (x iP) (x iQ) e a e' a' kA sA) (hB : Arm (x iB) (x iP) (x iQ) a b a' b' kB sB)
    (hC : Arm (x iC) (x iP) (x iQ) b c b' c' kC sC) (hD : Arm (x iD) (x iP) (x iQ) c d c' d' kD sD) (hE : Arm (x iE) (x iP) (x iQ) d e d' e' kE sE)
    (ch : kA * sA * (br (x iP) (x iQ) (x iA) (x iB - x iQ) * br (x iP) (x iQ) (x iE) (x iA - x iQ)) < br (x iP) (x iQ) (x iA) (x iB - x iQ) + br (x iP) (x iQ) (x iE) (x iA - x iQ))
    (ch' : br (x iP) (x iQ) (x iA) (x iB - x iQ) + br (x iP) (x iQ) (x iB) (x iC - x iQ) ≤ (1 - kB) * sB * (br (x iP) (x iQ) (x iA) (x iB - x iQ) * br (x iP) (x iQ) (x iB) (x iC - x iQ)))
    (h : br (x iP) (x iQ) (x iC) (x iE - x iQ) ≤ br (x iP) (x iQ) (x iC) (x iA - x iQ)) (k1 : kE < kA) (k2 : kB < kC) (L : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => L (x i)) := by
  have R := K.R
  have F := far R K.q K.t K.nC K.nE
  have k0 := order_AB R F hA hB hC hD hE k1 k2
  have p : ∀ {X n m n' m' : ℝ³} {k s : ℝ}, Arm X (x iP) (x iQ) n m n' m' k s → 0 < (1 - k) * s ∧ 0 < k * s := fun J => ⟨mul_pos (sub_pos.2 J.k1) J.s0, mul_pos J.k0 J.s0⟩
  have f : ∀ n X : ℝ³, ⟪n, X - x iP⟫ = ⟪n, X - x iQ⟫ - ⟪n, x iP - x iQ⟫ := fun n X => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  obtain ⟨_, -, -, Z⟩ := R.straight K.q (miss R K.q K.nC).2
  have f0 : 0 < br (x iP) (x iQ) (x iC) (x iE - x iQ) := by linarith [F.h3, R.o4]
  -- the condition on the number `σ`
  obtain ⟨σ, σ0, σ1, y1, y2⟩ : ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ 0 ≤ σ - (⟪d', x iA - x iQ⟫ + 1) ∧ (1 - kD) * (σ - (⟪d', x iA - x iQ⟫ + 1)) ≤ kD * (1 - ⟪d, x iA - x iQ⟫) := by
    have dA := R.s4.uC
    have dA' := R.s4.vC
    rcases le_or_gt 0 (⟪d', x iA - x iQ⟫ + 1) with c | c
    · exact ⟨_, c, by linarith, by linarith, by rw [sub_self, mul_zero]; exact mul_nonneg hD.k0.le (by linarith)⟩
    refine ⟨0, le_rfl, one_pos, by linarith, ?_⟩
    by_contra! N
    exact (K.nE (outline_next R F K.q hA hB hC hD hE ch' k1.le c N)).elim
  set y := σ • (x iE - x iP) - (x iA - x iP) with hy
  have ev : ∀ n : ℝ³, ⟪n, y⟫ = σ * (⟪n, x iE - x iQ⟫ - ⟪n, x iP - x iQ⟫) - (⟪n, x iA - x iQ⟫ - ⟪n, x iP - x iQ⟫) := fun n => by rw [hy, inner_sub_right, real_inner_smul_right, f, f]
  have bv : ∀ X, br (x iP) (x iQ) X y = σ * br (x iP) (x iQ) X (x iE - x iQ) - br (x iP) (x iQ) X (x iA - x iQ) := fun X => by
    rw [hy]; simp only [br, det3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have e1 : ⟪e, y⟫ = 0 := by rw [ev, R.s5.uA, R.s5.uB, R.s5.ug]; ring
  have e1' : ⟪e', y⟫ = σ - 1 := by rw [ev, R.s5.vA, R.s5.vB, R.s5.vg]; ring
  have a1 : ⟪a, y⟫ ≤ 0 := by rw [ev, R.s1.uA, R.s1.ug]; linarith [mul_nonneg σ0 (sub_pos.2 R.s1.uE).le]
  have a1' : ⟪a', y⟫ < 0 := by rw [ev, R.s1.vA, R.s1.vg]; linarith [mul_nonneg σ0 (neg_pos.2 R.s1.vE).le]
  have d1 : ⟪d, y⟫ = 1 - ⟪d, x iA - x iQ⟫ := by rw [ev, R.s4.uB, R.s4.ug]; ring
  have d1' : ⟪d', y⟫ = σ - (⟪d', x iA - x iQ⟫ + 1) := by rw [ev, R.s4.vB, R.s4.vg]; ring
  have d0 : 0 < ⟪d, y⟫ := by rw [d1]; linarith [R.s4.uC]
  have d0' : 0 ≤ ⟪d', y⟫ := by rw [d1']; exact y1
  have wC : br (x iP) (x iQ) (x iC) y ≤ 0 := by rw [bv]; linarith [mul_nonneg (sub_pos.2 σ1).le f0.le]
  have wD : br (x iP) (x iQ) (x iD) y ≤ 0 := by
    rw [bv]
    have g := br_three (P := x iP) (Q := x iQ) (x iC) (x iD) (x iE) (x iA - x iQ)
    rw [br_anti (x iE) (x iC)] at g
    have : br (x iP) (x iQ) (x iD) (x iE - x iQ) ≤ br (x iP) (x iQ) (x iD) (x iA - x iQ) := by
      by_contra! k
      linarith [mul_pos f0 (sub_pos.2 k), mul_pos R.o3 R.o5, mul_nonneg R.o4.le (sub_nonneg.2 h)]
    linarith [mul_nonneg (sub_pos.2 σ1).le R.o4.le]
  have c1 : 0 < ⟪c, y⟫ := by linarith [hD.u y, mul_nonneg (p hD).1.le (neg_nonneg.2 wD)]
  have c1' : 0 ≤ ⟪c', y⟫ := by linarith [hD.v y, mul_nonneg (p hD).2.le (neg_nonneg.2 wD)]
  have b1 : 0 < ⟪b, y⟫ := by linarith [hC.u y, mul_nonneg (p hC).1.le (neg_nonneg.2 wC)]
  have b1' : 0 ≤ ⟪b', y⟫ := by linarith [hC.v y, mul_nonneg (p hC).2.le (neg_nonneg.2 wC)]
  have tA : 0 ≤ kA * ⟪a, y⟫ - (1 - kA) * ⟪a', y⟫ := by rw [hA.turn, e1, e1']; linarith [mul_nonneg (sub_pos.2 hA.k1).le (sub_pos.2 σ1).le]
  have tB : 0 ≤ kB * ⟪a, y⟫ - (1 - kB) * ⟪a', y⟫ := by linarith [mul_nonneg (sub_pos.2 k0).le (show 0 ≤ -(⟪a, y⟫ + ⟪a', y⟫) by linarith)]
  rw [← hB.turn] at tB
  have tC : 0 ≤ kC * ⟪b, y⟫ - (1 - kC) * ⟪b', y⟫ := by linarith [mul_nonneg (sub_pos.2 k2).le (add_pos_of_pos_of_nonneg b1 b1').le]
  rw [← hC.turn] at tC
  have tD : 0 ≤ kD * ⟪d, y⟫ - (1 - kD) * ⟪d', y⟫ := by rw [d1, d1']; linarith
  have tE : 0 ≤ kE * ⟪e, y⟫ - (1 - kE) * ⟪e', y⟫ := by rw [e1, e1']; linarith [mul_nonneg (sub_pos.2 hE.k1).le (sub_pos.2 σ1).le]
  exact K.pair hA hB hC hD hE ch (fun h => by rw [h, inner_zero_right] at d0; exact d0.false)
    (limit Z e1.le a1 b1.le c1.le d0.le (by rw [e1']; linarith) a1'.le b1' c1' d0') tA tB tC tD tE L

/-! ### All cases -/

theorem Pack.main (K : Pack x iA iB iC iD iE iP iQ a b c d e a' b' c' d' e') (hA : Arm (x iA) (x iP) (x iQ) e a e' a' kA sA) (hB : Arm (x iB) (x iP) (x iQ) a b a' b' kB sB)
    (hC : Arm (x iC) (x iP) (x iQ) b c b' c' kC sC) (hD : Arm (x iD) (x iP) (x iQ) c d c' d' kD sD) (hE : Arm (x iE) (x iP) (x iQ) d e d' e' kE sE)
    (k1 : kE < kA) (k2 : kB < kC) (k3 : kE ≤ kD) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  have R := K.R
  rcases lt_or_ge (br (x iP) (x iQ) (x iC) (x iA - x iQ)) (br (x iP) (x iQ) (x iC) (x iE - x iQ)) with h | h
  · exact K.quads hA hD hE h L
  rcases lt_or_ge (br (x iP) (x iQ) (x iB) (x iE - x iQ)) (br (x iP) (x iQ) (x iC) (x iE - x iQ)) with h' | h'
  · exact K.mirror.quads hB.mirror hD.mirror hC.mirror (by rwa [br_flip' (x iE) (x iB), br_flip' (x iE) (x iC)]) L
  rcases lt_or_ge (kA * sA * (br (x iP) (x iQ) (x iA) (x iB - x iQ) * br (x iP) (x iQ) (x iE) (x iA - x iQ))) (br (x iP) (x iQ) (x iA) (x iB - x iQ) + br (x iP) (x iQ) (x iE) (x iA - x iQ)) with ch | ch
  · exact K.along hA hB hC hD hE ch h k1 k2 k3 L
  -- the other outline around `B`
  refine K.mirror.second hB.mirror hA.mirror hE.mirror hD.mirror hC.mirror ?_ ?_ (by rwa [br_flip' (x iE) (x iB), br_flip' (x iE) (x iC)]) (by linarith) (by linarith) L
  · rw [br_flip' (x iB) (x iA), br_flip' (x iC) (x iB)]
    by_contra! k
    have o1 := R.o1
    have o2 := R.o2
    have o5 := R.o5
    have hq := K.q
    -- the values at `C`
    have u := hB.u (x iC - x iQ)
    rw [R.s2.uB] at u
    have v := hA.v (x iC - x iQ)
    rw [br_anti (x iA) (x iC)] at v
    have w := side_w R.s1 (x iC - x iQ)
    rw [br_anti (x iA) (x iC)] at w
    have neg := R.s5.vD
    set m := br (x iP) (x iQ) (x iA) (x iB - x iQ)
    set l := br (x iP) (x iQ) (x iE) (x iA - x iQ)
    set r := br (x iP) (x iQ) (x iB) (x iC - x iQ)
    set q := br (x iP) (x iQ) (x iC) (x iA - x iQ)
    have g1 : ⟪a, x iC - x iQ⟫ = 1 - (1 - kB) * sB * r := by linarith
    have g2 : ⟪a', x iC - x iQ⟫ = ⟪e', x iC - x iQ⟫ - kA * sA * q := by linarith
    rw [g1, g2] at w
    have g3 : q ≤ m * (kA * sA * q) := by
      refine le_of_mul_le_mul_left ?_ o5
      linarith [mul_le_mul_of_nonneg_right ch hq, mul_nonneg o1.le hq]
    linarith [mul_pos o1 (neg_pos.2 neg)]
  · rw [br_flip' (x iB) (x iA), br_flip' (x iA) (x iE)]
    linarith

/-- The bends at the sides `EA` and `BC`, in terms of the numbers `k`. -/
theorem Pack.bend_of (K : Pack x iA iB iC iD iE iP iQ a b c d e a' b' c' d' e') (hA : Arm (x iA) (x iP) (x iQ) e a e' a' kA sA) (hB : Arm (x iB) (x iP) (x iQ) a b a' b' kB sB)
    (hC : Arm (x iC) (x iP) (x iQ) b c b' c' kC sC) (hD : Arm (x iD) (x iP) (x iQ) c d c' d' kD sD) (hE : Arm (x iE) (x iP) (x iQ) d e d' e' kE sE) (k1 : kE ≤ kA) : kB < kC := by
  by_contra! k2
  exact (outline_of_bends K.R (far K.R K.q K.t K.nC K.nE) hA hB hC hD hE k1 k2).elim K.nC K.nE

theorem Pack.isLocallyRupert (K : Pack x iA iB iC iD iE iP iQ a b c d e a' b' c' d' e') (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  have key : ∀ {x : Fin 7 → ℝ³} {iP iQ : Fin 7} {a b c d e a' b' c' d' e' : ℝ³} {kA kB kC kD kE sA sB sC sD sE : ℝ}, Pack x iA iB iC iD iE iP iQ a b c d e a' b' c' d' e' →
      Arm (x iA) (x iP) (x iQ) e a e' a' kA sA → Arm (x iB) (x iP) (x iQ) a b a' b' kB sB → Arm (x iC) (x iP) (x iQ) b c b' c' kC sC → Arm (x iD) (x iP) (x iQ) c d c' d' kD sD →
      Arm (x iE) (x iP) (x iQ) d e d' e' kE sE → kE < kA → kB < kC → ∀ L : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => L (x i)) := fun K hA hB hC hD hE k1 k2 L => by
    rcases order_D K.R (far K.R K.q K.t K.nC K.nE) K.q hA hB hC hD hE k2 with h | h
    · exact K.main hA hB hC hD hE k1 k2 h L
    · exact K.mirror.main hB.mirror hA.mirror hE.mirror hD.mirror hC.mirror (by linarith) (by linarith) (by linarith) L
  obtain ⟨kA, sA, hA⟩ := arm_of K.R.j1 K.R.k1
  obtain ⟨kB, sB, hB⟩ := arm_of K.R.j2 K.R.k2
  obtain ⟨kC, sC, hC⟩ := arm_of K.R.j3 K.R.k3
  obtain ⟨kD, sD, hD⟩ := arm_of K.R.j4 K.R.k4
  obtain ⟨kE, sE, hE⟩ := arm_of K.R.j5 K.R.k5
  have b1 := K.bend_of hA hB hC hD hE
  have b2 := K.reflect.bend_of hA.reflect hB.reflect hC.reflect hD.reflect hE.reflect
  rcases lt_or_ge kE kA with h | h
  · exact key K hA hB hC hD hE h (b1 h.le) L
  · have h2 := b2 (by linarith)
    rcases h.lt_or_eq with h | h
    · have := key K.reflect hA.reflect hB.reflect hC.reflect hD.reflect hE.reflect (by linarith) h2 ((LinearEquiv.neg ℝ).trans L)
      simpa using this
    · linarith [b1 h.ge]

/-! ### The theorems -/

/-- If `C` and `E` do not have an outline, then the bends at the sides `EA` and `BC` are to the same side. -/
theorem Pack.bends (K : Pack x iA iB iC iD iE iP iQ a b c d e a' b' c' d' e') :
    0 < det3 (x iE - x iD) (x iA - x iE) (x iB - x iA) * det3 (x iB - x iA) (x iC - x iB) (x iD - x iC) := by
  have R := K.R
  obtain ⟨kA, sA, hA⟩ := arm_of R.j1 R.k1
  obtain ⟨kB, sB, hB⟩ := arm_of R.j2 R.k2
  obtain ⟨kC, sC, hC⟩ := arm_of R.j3 R.k3
  obtain ⟨kD, sD, hD⟩ := arm_of R.j4 R.k4
  obtain ⟨kE, sE, hE⟩ := arm_of R.j5 R.k5
  have sp : ∀ n X Y : ℝ³, ⟪n, X - Y⟫ = ⟪n, X - x iQ⟫ - ⟪n, Y - x iQ⟫ := fun n X Y => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  obtain ⟨κ, κ0, h1⟩ := turn_eq R.s5 R.s1 hA R.o1
  obtain ⟨μ, μ0, h2⟩ := turn_eq R.s1 R.s2 hB R.o2
  have e1 : det3 (x iE - x iD) (x iA - x iE) (x iB - x iA) = κ * (sE * br (x iP) (x iQ) (x iD) (x iE - x iQ)) * (kA - kE) := by
    have cyc : det3 (x iE - x iD) (x iA - x iE) (x iB - x iA) = det3 (x iA - x iE) (x iB - x iA) (x iE - x iD) := by simp only [det3, PiLp.sub_apply]; ring
    rw [cyc, h1, hA.turn, hE.u, hE.v, sp d, sp d', R.s4.uA, R.s4.uB, R.s4.vA, R.s4.vB, br_sub, br_self, br_anti (x iE) (x iD)]; ring
  have e2 : det3 (x iB - x iA) (x iC - x iB) (x iD - x iC) = μ * (sC * br (x iP) (x iQ) (x iC) (x iD - x iQ)) * (kC - kB) := by
    have u := hC.u (x iD - x iC)
    have v := hC.v (x iD - x iC)
    rw [sp c, R.s3.uA, R.s3.uB, br_sub, br_self] at u
    rw [sp c', R.s3.vA, R.s3.vB, br_sub, br_self] at v
    rw [h2]; linear_combination (-(μ * kB)) * u + μ * (1 - kB) * v
  have p1 := mul_pos κ0 (mul_pos hE.s0 R.o4)
  have p2 := mul_pos μ0 (mul_pos hC.s0 R.o3)
  have b1 := K.bend_of hA hB hC hD hE
  have b2 := K.reflect.bend_of hA.reflect hB.reflect hC.reflect hD.reflect hE.reflect
  have : 0 < (kA - kE) * (kC - kB) := by
    rcases lt_or_ge kE kA with h | h
    · exact mul_pos (sub_pos.2 h) (sub_pos.2 (b1 h.le))
    · have h2 := b2 (by linarith)
      rcases h.lt_or_eq with h | h
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · linarith [b1 h.ge]
  rw [e1, e2]
  linarith [mul_pos (mul_pos p1 p2) this]

variable {U V : Fin 5 → ℝ³} {u : ℝ³}

theorem _root_.MinimalityExtra.OneBalancedVertex.Good.pack (G : Good x U V) (F : Faces x U V) (h1 : 0 ≤ br (x 5) (x 6) (x 3) (x 1 - x 6)) (h4 : 0 ≤ br (x 5) (x 6) (x 4) (x 2 - x 6))
    (n1 : ¬ ∃ u, Cen x 0 2 5 6 u) (n4 : ¬ ∃ u, Cen x 3 0 5 6 u) : Pack x 2 3 4 0 1 5 6 (U 2) (U 3) (U 4) (U 0) (U 1) (V 2) (V 3) (V 4) (V 0) (V 1) where
  R := G.rot.rot
  inj := by decide
  q := h4
  t := h1
  nC := fun ⟨z, K⟩ => n4 ⟨z, F.cen4 K⟩
  nE := fun ⟨z, K⟩ => n1 ⟨z, F.cen1 K⟩
  AB := edge F.a2 F.b2
  BC := edge F.a3 F.b3
  CD := edge F.a4 F.b4
  DE := edge F.a0 F.b0
  EA := edge F.a1 F.b1
  AP := edge F.a1 F.a2
  AQ := edge F.b1 F.b2
  BP := edge F.a2 F.a3
  BQ := edge F.b2 F.b3
  CP := edge F.a3 F.a4
  CQ := edge F.b3 F.b4
  EP := edge F.a0 F.a1
  EQ := edge F.b0 F.b1

/-- The solid, or the one with exchanged apexes. -/
theorem pack_of (F : Faces x U V) (h1 : O x 1 2 * O x 1 3 ≤ 0) (h4 : O x 4 3 * O x 4 2 ≤ 0) (n1 : ¬ ∃ u, Cen x 0 2 5 6 u) (n4 : ¬ ∃ u, Cen x 3 0 5 6 u) :
    ∃ a b c d e a' b' c' d' e', Pack x 2 3 4 0 1 5 6 a b c d e a' b' c' d' e' ∨ Pack (fun i => x (CentersOfABipyramid.τ i)) 2 3 4 0 1 5 6 a b c d e a' b' c' d' e' := by
  obtain ⟨U', V', F', G⟩ | ⟨U', V', F', G⟩ := F.ring
  · exact ⟨_, _, _, _, _, _, _, _, _, _, .inl (G.pack F' (Good.bad' G.o2 h1) (Good.bad G.o4 h4) n1 n4)⟩
  · refine ⟨_, _, _, _, _, _, _, _, _, _, .inr (G.pack F' (Good.bad' G.o2 ?_) (Good.bad G.o4 ?_) ?_ ?_)⟩
    · change O (fun i => x (CentersOfABipyramid.τ i)) 1 2 * O (fun i => x (CentersOfABipyramid.τ i)) 1 3 ≤ 0
      rwa [O_swap 1 2, O_swap 1 3, neg_mul_neg]
    · change O (fun i => x (CentersOfABipyramid.τ i)) 4 3 * O (fun i => x (CentersOfABipyramid.τ i)) 4 2 ≤ 0
      rwa [O_swap 4 3, O_swap 4 2, neg_mul_neg]
    · rwa [cen_swap (by decide) (by decide)]
    · rwa [cen_swap (by decide) (by decide)]

theorem isLocallyRupert_of_missing (F : Faces x U V) (h1 : O x 1 2 * O x 1 3 ≤ 0) (h4 : O x 4 3 * O x 4 2 ≤ 0) (n1 : ¬ ∃ u, Cen x 0 2 5 6 u) (n4 : ¬ ∃ u, Cen x 3 0 5 6 u) (L : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => L (x i)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, K | K⟩ := pack_of F h1 h4 n1 n4
  · exact K.isLocallyRupert L
  · exact of_swap L (K.isLocallyRupert L)

theorem _root_.MinimalityExtra.bipyramidHasAnOutlineNextToTwoWideAngles : BipyramidHasAnOutlineNextToTwoWideAngles := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o h1 h4 h
  by_contra! n
  obtain ⟨_, _, _, _, _, _, _, _, _, _, K | K⟩ := pack_of ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩ h1 h4 (fun ⟨u, C⟩ => n.1 u (outline_of C)) fun ⟨u, C⟩ => n.2 u (outline_of C)
  · exact absurd K.bends (not_lt.2 h)
  · exact absurd K.bends (not_lt.2 h)

theorem _root_.MinimalityExtra.bipyramidWithoutAQuadrilateralOutlineIsLocallyRupert : BipyramidWithoutAQuadrilateralOutlineIsLocallyRupert := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o h1 h4 n4 h L
  have F : Faces x U V := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩
  have n4' : ¬ ∃ u, Cen x 3 0 5 6 u := fun ⟨u, C⟩ => n4 ⟨u, outline_of C⟩
  rcases h with ⟨u, C⟩ | h | h
  · exact F.isLocallyRupert h1 h4 n4' (.inl ⟨u, CentersOfABipyramid.cen_of C⟩) L
  · exact F.isLocallyRupert h1 h4 n4' (.inr fun ⟨u, C⟩ => h ⟨u, outline_of C⟩) L
  · exact isLocallyRupert_of_missing F h1 h4 (fun ⟨u, C⟩ => h ⟨u, outline_of C⟩) n4' L

theorem _root_.MinimalityExtra.bipyramidWithOneBalancedVertexIsLocallyRupert : BipyramidWithOneBalancedVertexIsLocallyRupert := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o h1 h4 hw hn h L
  have F : Faces x U V := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩
  by_cases n1 : ∃ u, HasOutline x u ![0, 5, 2, 6]
  · exact F.oneBalanced h1 h4 hw hn (h.imp_right (Or.imp_right fun h => h.resolve_right fun h => h.1 n1)) L
  by_cases n4 : ∃ u, HasOutline x u ![3, 5, 0, 6]
  · exact F.oneBalanced h1 h4 hw hn (h.imp_right (Or.imp_right fun h => h.resolve_right fun h => h.2 n4)) L
  exact isLocallyRupert_of_missing F h1 h4 (fun ⟨u, C⟩ => n1 ⟨u, outline_of C⟩) (fun ⟨u, C⟩ => n4 ⟨u, outline_of C⟩) L

/-! ### Examples -/

/-- An outline around `1` or `4`, in terms of the faces. -/
theorem _root_.MinimalityExtra.OneBalancedVertex.Faces.cell1 (F : Faces x U V) (C : Cen x 0 2 5 6 u) : ∃ v, Cell (U 0) (U 1) (U 2) (U 3) (U 4) (V 0) (V 1) (V 2) (V 3) (V 4) v :=
  F.rot.cell3 (Cen.comp (σ := σ) (b := 2) (d := 4) (p := 5) (q := 6) (by decide) C)

theorem _root_.MinimalityExtra.OneBalancedVertex.Faces.cell4 (F : Faces x U V) (C : Cen x 3 0 5 6 u) : ∃ v, Cell (U 3) (U 4) (U 0) (U 1) (U 2) (V 3) (V 4) (V 0) (V 1) (V 2) v :=
  F.rot.rot.cell3 (Cen.comp (σ := fun i => σ (σ i)) (b := 2) (d := 4) (p := 5) (q := 6) (by decide) C)

local macro "face" d:ident : tactic => `(tactic| (intro j; fin_cases j <;> simp [$d:ident, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))

/-- The outlines around `2` and `3` occur, and no others. -/
noncomputable def exT : Fin 7 → ℝ³ :=
  ![!₂[1, 3, 1], !₂[-1, 2, 1], !₂[-2, -2, -1], !₂[1, -2, 0], !₂[2, 3, 1], !₂[0, 0, 2], !₂[0, 0, -1]]

/-- The outer normals of `exT` at the apex `5`. -/
noncomputable def exTU : Fin 5 → ℝ³ := ![!₂[-1, 2, 5], !₂[-8, -1, 6], !₂[-2, -7, 6], !₂[8, -3, 7], !₂[0, 1, 3]]

/-- The outer normals of `exT` at the apex `6`. -/
noncomputable def exTV : Fin 5 → ℝ³ := ![!₂[-2, 4, -5], !₂[-2, 2, -3], !₂[1, -1, -3], !₂[1, 0, -1], !₂[0, 2, -3]]

theorem exT_faces : Faces exT exTU exTV := by
  refine ⟨outer_of 10 ?_, outer_of 12 ?_, outer_of 12 ?_, outer_of 14 ?_, outer_of 6 ?_, outer_of 5 ?_, outer_of 3 ?_, outer_of 3 ?_, outer_of 1 ?_, outer_of 3 ?_⟩ <;> simp only [exTU, exTV] <;> face exT

theorem exT_side1 : O exT 1 2 * O exT 1 3 ≤ 0 := by simp [O, exT, det3]; norm_num

theorem exT_side4 : O exT 4 3 * O exT 4 2 ≤ 0 := by simp [O, exT, det3]; norm_num

theorem exT_no1 : ¬ ∃ u, HasOutline exT u ![0, 5, 2, 6] := fun ⟨_, C⟩ => by
  obtain ⟨v, K⟩ := exT_faces.cell1 (CentersOfABipyramid.cen_of C)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := K
  simp [exTU, exTV, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  linarith

theorem exT_no4 : ¬ ∃ u, HasOutline exT u ![3, 5, 0, 6] := fun ⟨_, C⟩ => by
  obtain ⟨v, K⟩ := exT_faces.cell4 (CentersOfABipyramid.cen_of C)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := K
  simp [exTU, exTV, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  linarith

theorem exT_no0 : ¬ ∃ u, HasOutline exT u ![4, 5, 1, 6] := fun ⟨_, C⟩ => by
  obtain ⟨v, K⟩ := exT_faces.cell0 (CentersOfABipyramid.cen_of C)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := K
  simp [exTU, exTV, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  linarith

/-- The hypotheses of `BipyramidWithoutAQuadrilateralOutlineIsLocallyRupert` hold for `exT`. -/
theorem exT_isLocallyRupert (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (exT i)) := by
  have F := exT_faces
  exact bipyramidWithoutAQuadrilateralOutlineIsLocallyRupert exT exTU exTV F.a0 F.a1 F.a2 F.a3 F.a4 F.b0 F.b1 F.b2 F.b3 F.b4 exT_side1 exT_side4 exT_no4 (.inr (.inr exT_no1)) L

/-- A solid with two wide angles in which the bends are to different sides. -/
noncomputable def exB : Fin 7 → ℝ³ :=
  ![!₂[2, 1, 0], !₂[2, 0, -1], !₂[0, -1, 0], !₂[-3, 1, 2], !₂[0, 2, 0], !₂[0, 0, 2], !₂[0, 0, -3]]

/-- The outer normals of `exB` at the apex `5`. -/
noncomputable def exBU : Fin 5 → ℝ³ := ![!₂[3, -2, 2], !₂[3, -4, 2], !₂[-2, -6, 3], !₂[1, 3, 3], !₂[1, 2, 2]]

/-- The outer normals of `exB` at the apex `6`. -/
noncomputable def exBV : Fin 5 → ℝ³ := ![!₂[1, 1, -1], !₂[1, -3, -1], !₂[-8, -9, -3], !₂[-7, 9, -6], !₂[3, 6, -4]]

theorem exB_faces : Faces exB exBU exBV := by
  refine ⟨outer_of 4 ?_, outer_of 4 ?_, outer_of 6 ?_, outer_of 6 ?_, outer_of 4 ?_, outer_of 3 ?_, outer_of 3 ?_, outer_of 9 ?_, outer_of 18 ?_, outer_of 12 ?_⟩ <;> simp only [exBU, exBV] <;> face exB

/-- The hypotheses of `BipyramidHasAnOutlineNextToTwoWideAngles` hold for `exB`. -/
theorem exB_outline : (∃ u, HasOutline exB u ![0, 5, 2, 6]) ∨ ∃ u, HasOutline exB u ![3, 5, 0, 6] := by
  have F := exB_faces
  refine bipyramidHasAnOutlineNextToTwoWideAngles exB exBU exBV F.a0 F.a1 F.a2 F.a3 F.a4 F.b0 F.b1 F.b2 F.b3 F.b4 ?_ ?_ ?_ <;> simp [exB, det3] <;> norm_num

theorem exB_no1 : ¬ ∃ u, HasOutline exB u ![0, 5, 2, 6] := fun ⟨_, C⟩ => by
  obtain ⟨v, K⟩ := exB_faces.cell1 (CentersOfABipyramid.cen_of C)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := K
  simp [exBU, exBV, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  linarith

/-- The hypotheses of `BipyramidWithOneBalancedVertexIsLocallyRupert` hold for `ex`. -/
theorem ex_isLocallyRupert (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (ex i)) := by
  have F := ex_faces
  exact bipyramidWithOneBalancedVertexIsLocallyRupert ex exU exV F.a0 F.a1 F.a2 F.a3 F.a4 F.b0 F.b1 F.b2 F.b3 F.b4 ex_side1 ex_side4 ex_wrong ex_noView (.inl ⟨_, outline_of ex_cen0⟩) L

end MinimalityExtra.TwoWideAngles
