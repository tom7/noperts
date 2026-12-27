module

public import MinimalityExtra.SlidingSides
public import MinimalityExtra.RightAngledTip.SecondHeightHigh
public import MinimalityExtra.RightAngledTip.Views
public import MinimalityExtra.VisibleFace

/-!
# Right angles at the tip, and exactly one coefficient that is equal to one

The solid is `tipAndTwoTriangles p q`, with `A l = ∑ m, q l m • p m`. The coefficient that is equal to one is `q k i`. The letters are those of `MinimalityExtra.OneLargeCoefficient`: `(d, x, y) = q i`, `(p, e, z) = q j`, `(1, s, h) = q k`, each in the order `i`, `j`, `k`, and `w`, `1`, `t` are the squared lengths of `p i`, `p j`, `p k`.

- `turn`, `test`, `tests`: a motion for an outline with two sides that are parallel before the tilt.
- `view_aux`, `edge_view`: the view close to an edge, for any lengths and angles. `edge_right`: the same for right angles.
- `segment_right`: the view from `p k` to a point between `p j` and `A i`, for right angles.
- `Data`: the numbers of a solid that is not locally Rupert. `Data.order`: `p j` is higher than `p k` over the plane of the second triangle. `Data.shape`, `Data.facts`: the numbers satisfy the conditions of `NonpositiveProduct.Shape` and `NonpositiveProduct.Numbers.Facts`. `Data.false`: the numbers do not exist if `A k` is higher than `p i` in the view from `p j` to `A i`.
- `data`: from the solid to the numbers. `not_high`, `not_up`: `A k` is not higher than `p i` in this view. `isLocallyRupert`: the result.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Filter

namespace MinimalityExtra.CoefficientEqualOne

/-! ## The motion -/

section Motion

/-- Proves an identity between inner products, cross products and determinants. -/
local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring))

variable {P Q R z X e : ℝ³} {s o A B δ Δ : ℝ}

/-- The view is `z`, and it was tilted by `o` away from `P`. This is the part of the velocity of the point `X` along `R` on the screen: its height, plus a constant, plus a part of size `o`. -/
noncomputable def up (P R z : ℝ³) (o B δ : ℝ) (X : ℝ³) : ℝ := ⟪z, X⟫ + B - o * (δ * ⟪z, R⟫ * (⟪z, z⟫ * ⟪P, X⟫ - ⟪z, X⟫ * ⟪z, P⟫))

/-- The part of the velocity along `P` on the screen, divided by `o`. -/
noncomputable def side (R z : ℝ³) (A δ : ℝ) (X : ℝ³) : ℝ := A - δ * ⟪z, z⟫ * (⟪R, R⟫ * ⟪z, X⟫ - ⟪z, R⟫ * ⟪R, X⟫)

/-- The rotation. The first part moves every point along `R` on the screen, by its height. The second part, of size `o`, does not move the point `R` along `P`. The number `Δ` is the determinant of `P`, `Q`, `R`. -/
noncomputable def turn (P R z : ℝ³) (o δ Δ : ℝ) : ℝ³ := cross z R + o • ((-(δ * (⟪z, z⟫ * ⟪R, R⟫ - ⟪z, R⟫ ^ 2))) • cross z P + (δ * Δ * ⟪z, R⟫) • z)

/-- The test for a rotation of this kind with any two numbers `α`, `β`. -/
theorem det_turn (α β : ℝ) (e : ℝ³) : det3 e (cross (cross z R + o • (α • cross z P + β • z)) X + (B • R + (o * A) • P)) z =
    det3 e R z * (⟪z, X⟫ + B) + o * (det3 e P z * (α * ⟪z, X⟫ + A) + β * (⟪z, z⟫ * ⟪e, X⟫ - ⟪z, X⟫ * ⟪z, e⟫)) := by
  coords

/-- **The test for the side in the direction `e`**, at the point `X`. -/
theorem test (hΔ : Δ = det3 P Q R) (hz : z = Q - s • R - o • P) {a c f : ℝ} (he : e = a • P + c • Q + f • R) :
    det3 e (cross (turn P R z o δ Δ) X + (B • R + (o * A) • P)) z = Δ * ((f + s * c) * (o * side R z A δ X) - (a + o * c) * up P R z o B δ X) := by
  have h1 : ∀ v, det3 e v z = (a + o * c) * det3 P v z + (f + s * c) * det3 R v z := fun v => by rw [he, hz]; coords
  have h2 : det3 P R z = -Δ := by rw [hΔ, hz]; coords
  have h3 : det3 R P z = Δ := by rw [hΔ, hz]; coords
  have h4 : ∀ v, det3 v v z = 0 := fun v => by coords
  rw [h1, turn, det_turn, det_turn, h2, h3, h4, h4, up, side]
  ring

/-- A continuous function that is positive at `0` is positive next to `0`. -/
theorem near {f : ℝ → ℝ} (hf : Continuous f) (h : 0 < f 0) : ∀ᶠ o in 𝓝[>] (0 : ℝ), 0 < f o :=
  nhdsWithin_le_nhds (hf.continuousAt.eventually (lt_mem_nhds h))

/-- A Gram determinant is positive. -/
theorem gram_det (h : det3 P Q R ≠ 0) : 0 < ⟪R, R⟫ * ⟪Q, Q⟫ - ⟪Q, R⟫ * ⟪R, Q⟫ := by
  have k : det3 R P Q ≠ 0 := by convert h using 1; coords
  have := real_inner_self_pos.2 (LevelLine.cross_ne_zero k)
  convert this using 1; coords

/-- **All tests of the motion**, for all small `o`. The points on the outline are `0`, `R`, `Y = d P + y Q + x R`, `Z = P + h Q + s' R`, `P`, or the same without `Y`. The view is `u - o P` with `u = Q - s R`. Why: At `o = 0` all points move along `R`, and `R`, `Y`, `Z` move against the direction of `R`. The sides from `0` to `R` and from `Z` to `P` need the terms of size `o`. For the point `Z` the number `δ` has to be large. -/
theorem tests {Y Z u : ℝ³} {d x y h s' : ℝ} (hD : 0 < det3 P Q R) (hu : u = Q - s • R) (hY : Y = d • P + y • Q + x • R) (hZ : Z = (1 : ℝ) • P + h • Q + s' • R)
    (s0 : 0 < s) (d0 : 0 < d) (d1 : d < 1) (h0 : 0 < h) (s0' : 0 < s') (angle : ⟪Q, R⟫ * ⟪R, P⟫ ≤ ⟪R, R⟫ * ⟪Q, P⟫)
    (R0 : ⟪u, R⟫ < 0 ∧ ⟪u, R⟫ < ⟪u, P⟫) (Y0 : ⟪u, Y⟫ < 0 ∧ ⟪u, Y⟫ < ⟪u, P⟫) (Z0 : ⟪u, Z⟫ < 0 ∧ ⟪u, Z⟫ < ⟪u, P⟫) :
    ∀ᶠ o in 𝓝[>] (0 : ℝ), ∃ ω τ : ℝ³, ∀ z, z = Q - s • R - o • P → let T := fun e X => 0 < det3 e (cross ω X + τ) z
      (T (0 - P) P ∧ T (0 - P) 0) ∧ (T (R - 0) 0 ∧ T (R - 0) R) ∧ (T (Y - R) R ∧ T (Y - R) Y) ∧ (T (Z - Y) Y ∧ T (Z - Y) Z) ∧ (T (P - Z) Z ∧ T (P - Z) P) ∧ (T (Z - R) R ∧ T (Z - R) Z) := by
  have uu : 0 < ⟪u, u⟫ := real_inner_self_pos.2 fun h => by rw [h, inner_zero_left] at R0; exact lt_irrefl _ R0.1
  obtain ⟨B, b1, b2⟩ : ∃ B, max 0 (-⟪u, P⟫) < B ∧ B < min (-⟪u, R⟫) (min (-⟪u, Y⟫) (-⟪u, Z⟫)) := exists_between
    (max_lt (lt_min (neg_pos.2 R0.1) (lt_min (neg_pos.2 Y0.1) (neg_pos.2 Z0.1))) (lt_min (neg_lt_neg R0.2) (lt_min (neg_lt_neg Y0.2) (neg_lt_neg Z0.2))))
  obtain ⟨B0, BP⟩ := max_lt_iff.1 b1
  obtain ⟨BR, b2⟩ := lt_min_iff.1 b2
  obtain ⟨BY, BZ⟩ := lt_min_iff.1 b2
  have K0 : 0 < s' + s * h := by positivity
  obtain ⟨A, A0, A1⟩ : ∃ A, 0 < A ∧ A < h * (⟪u, P⟫ + B) / (s' + s * h) := exists_between (div_pos (mul_pos h0 (by linarith)) K0)
  rw [lt_div_iff₀ K0] at A1
  -- the number that turns `Z` to the inner side
  have eG : ∀ X, ⟪R, R⟫ * ⟪u, X⟫ - ⟪u, R⟫ * ⟪R, X⟫ = ⟪R, R⟫ * ⟪Q, X⟫ - ⟪Q, R⟫ * ⟪R, X⟫ := fun X => by rw [hu]; simp only [inner_sub_left, real_inner_smul_left]; ring
  have GP : 0 ≤ ⟪R, R⟫ * ⟪u, P⟫ - ⟪u, R⟫ * ⟪R, P⟫ := by rw [eG]; linarith
  have GZ : 0 < ⟪R, R⟫ * ⟪u, Z⟫ - ⟪u, R⟫ * ⟪R, Z⟫ := by
    have := mul_pos h0 (gram_det hD.ne')
    rw [eG, hZ, TipPiercing.comb, TipPiercing.comb]; linarith
  obtain ⟨δ, δ0, δ1⟩ : ∃ δ, 0 < δ ∧ (s' + s * h) * A - h * (⟪u, Z⟫ + B) < δ * ((s' + s * h) * ⟪u, u⟫ * (⟪R, R⟫ * ⟪u, Z⟫ - ⟪u, R⟫ * ⟪R, Z⟫)) := by
    have k := mul_pos (mul_pos K0 uu) GZ
    have k1 : 0 < (s' + s * h) * A - h * (⟪u, Z⟫ + B) := by linarith [mul_pos K0 A0, mul_pos h0 (by linarith : 0 < -(⟪u, Z⟫ + B))]
    refine ⟨2 * (((s' + s * h) * A - h * (⟪u, Z⟫ + B)) / ((s' + s * h) * ⟪u, u⟫ * (⟪R, R⟫ * ⟪u, Z⟫ - ⟪u, R⟫ * ⟪R, Z⟫))), by positivity, ?_⟩
    rw [mul_assoc, div_mul_cancel₀ _ k.ne']; linarith
  -- the view after the tilt
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ³, v = fun o => u - o • P := ⟨_, rfl⟩
  have v0 : v 0 = u := by rw [hv]; simp
  have cv : Continuous v := by rw [hv]; fun_prop
  have cu : ∀ X, Continuous fun o => up P R (v o) o B δ X := fun X => by unfold up; fun_prop
  have cs : ∀ X, Continuous fun o => side R (v o) A δ X := fun X => by unfold side; fun_prop
  have U0 : ∀ X, up P R (v 0) 0 B δ X = ⟪u, X⟫ + B := fun X => by rw [v0, up]; ring
  have key : ∀ (a b : ℝ → ℝ) (X : ℝ³), Continuous a → Continuous b → 0 < -(a 0 * (⟪u, X⟫ + B)) → ∀ᶠ o in 𝓝[>] (0 : ℝ), 0 < b o * (o * side R (v o) A δ X) - a o * up P R (v o) o B δ X := fun a b X ha hb k => by
    have := cu X
    have := cs X
    refine near (by fun_prop) ?_
    rw [U0]; linarith
  have key' : ∀ X, 0 < h * (⟪u, X⟫ + B) - (s' + s * h) * side R u A δ X → ∀ᶠ o in 𝓝[>] (0 : ℝ), 0 < h * up P R (v o) o B δ X - (s' + s * h) * side R (v o) A δ X := fun X k => by
    have := cu X
    have := cs X
    refine near (by fun_prop) ?_
    rw [U0, v0]; exact k
  have t1 := key (fun _ => -1) (fun _ => 0) P (by fun_prop) (by fun_prop) (by linarith)
  have t2 := key (fun _ => -1) (fun _ => 0) 0 (by fun_prop) (by fun_prop) (by rw [inner_zero_right]; linarith)
  have t3 := fun X => key (fun o => d + o * y) (fun _ => x - 1 + s * y) X (by fun_prop) (by fun_prop)
  have t4 := fun X => key (fun o => 1 - d + o * (h - y)) (fun _ => s' - x + s * (h - y)) X (by fun_prop) (by fun_prop)
  have t5 := fun X => key (fun o => 1 + o * h) (fun _ => s' - 1 + s * h) X (by fun_prop) (by fun_prop)
  have t3R := t3 R (by linarith [mul_pos d0 (by linarith : 0 < -(⟪u, R⟫ + B))])
  have t3Y := t3 Y (by linarith [mul_pos d0 (by linarith : 0 < -(⟪u, Y⟫ + B))])
  have t4Y := t4 Y (by linarith [mul_pos (sub_pos.2 d1) (by linarith : 0 < -(⟪u, Y⟫ + B))])
  have t4Z := t4 Z (by linarith [mul_pos (sub_pos.2 d1) (by linarith : 0 < -(⟪u, Z⟫ + B))])
  have t5R := t5 R (by linarith)
  have t5Z := t5 Z (by linarith)
  have t6P := key' P (by unfold side; linarith [mul_nonneg (mul_nonneg (mul_pos K0 δ0).le uu.le) GP])
  have t6Z := key' Z (by unfold side; linarith)
  filter_upwards [t1, t2, t3R, t3Y, t4Y, t4Z, t5R, t5Z, t6P, t6Z, self_mem_nhdsWithin] with o t1 t2 t3R t3Y t4Y t4Z t5R t5Z t6P t6Z o0
  have o0 : 0 < o := o0
  refine ⟨turn P R (v o) o δ (det3 P Q R), B • R + (o * A) • P, fun z hz => ?_⟩
  obtain rfl : z = v o := by rw [hv, hz, hu]
  have T : ∀ {e X : ℝ³} (a c f : ℝ), e = a • P + c • Q + f • R → 0 < (f + s * c) * (o * side R (v o) A δ X) - (a + o * c) * up P R (v o) o B δ X → 0 < det3 e (cross (turn P R (v o) o δ (det3 P Q R)) X + (B • R + (o * A) • P)) (v o) :=
    fun a c f he k => by rw [test rfl hz he]; exact mul_pos hD k
  have sR : side R (v o) A δ R = A := by unfold side; ring
  have s00 : side R (v o) A δ 0 = A := by unfold side; simp
  have e1 : 0 - P = (-1 : ℝ) • P + (0 : ℝ) • Q + (0 : ℝ) • R := by module
  have e2 : R - 0 = (0 : ℝ) • P + (0 : ℝ) • Q + (1 : ℝ) • R := by module
  have e3 : Y - R = d • P + y • Q + (x - 1) • R := by rw [hY]; module
  have e4 : Z - Y = (1 - d) • P + (h - y) • Q + (s' - x) • R := by rw [hY, hZ]; module
  have e5 : P - Z = (0 : ℝ) • P + (-h) • Q + (-s') • R := by rw [hZ]; module
  have e6 : Z - R = (1 : ℝ) • P + h • Q + (s' - 1) • R := by rw [hZ]; module
  have oA := mul_pos o0 A0
  have q1 := mul_pos o0 t6P
  have q2 := mul_pos o0 t6Z
  refine ⟨⟨T _ _ _ e1 (by linarith), T _ _ _ e1 (by linarith)⟩, ⟨T _ _ _ e2 (by rw [s00]; linarith), T _ _ _ e2 (by rw [sR]; linarith)⟩, ⟨T _ _ _ e3 t3R, T _ _ _ e3 t3Y⟩, ⟨T _ _ _ e4 t4Y, T _ _ _ e4 t4Z⟩,
    ⟨T _ _ _ e5 (by linarith), T _ _ _ e5 (by linarith)⟩, T _ _ _ e6 t5R, T _ _ _ e6 t5Z⟩

end Motion

/-! ## The view -/

section View

open TipPiercing RightAngledTipBounds
open Below (soon)

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-- **The view close to an edge**, for the indices `0`, `1`, `2` and a positive determinant. The outline is `x 0`, `x 6`, `x 2`, `x 4`, or `x 0`, `x 6`, `x 2`, `x 3`, `x 4`. -/
theorem view_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {s : ℝ} (s0 : 0 < s) (s1 : s < 1) {u : ℝ³} (hu : u = (x 1 - x 6) - s • (x 2 - x 6))
    (r1 : q 1 0 = 1) (d1 : q 0 0 < 1) (g0 : 0 < ⟪g 0, u⟫) (g2 : ⟪g 2, u⟫ ≠ 0) (h0 : 0 < ⟪h, u⟫) (angle : ⟪x 1 - x 6, x 2 - x 6⟫ * ⟪x 2 - x 6, x 0 - x 6⟫ ≤ ⟪x 2 - x 6, x 2 - x 6⟫ * ⟪x 1 - x 6, x 0 - x 6⟫)
    (p2 : ⟪u, x 2 - x 6⟫ < 0 ∧ ⟪u, x 2 - x 6⟫ < ⟪u, x 0 - x 6⟫) (p3 : ⟪u, x 3 - x 6⟫ < 0 ∧ ⟪u, x 3 - x 6⟫ < ⟪u, x 0 - x 6⟫) (p4 : ⟪u, x 4 - x 6⟫ < 0 ∧ ⟪u, x 4 - x 6⟫ < ⟪u, x 0 - x 6⟫) :
    IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨⟨h1, h2, h3⟩, ⟨d0, d1', d2⟩, -⟩ := H.next
  obtain ⟨⟨q00, q01, q02⟩, ⟨-, q11, q12⟩, -⟩ := H.pos
  have vu : ∀ m : ℝ³, ⟪m, u⟫ = ⟪m, x 1 - x 6⟫ - s * ⟪m, x 2 - x 6⟫ := fun m => by rw [hu, inner_sub_right, real_inner_smul_right]
  have φ1 : ⟪f 1, x 1 - x 6⟫ < s := by
    refine lt_of_mul_lt_mul_left (a := q 1 1) ?_ q11.le
    linarith [mul_pos s0 q11]
  have F0 := soon (A := ⟪f 0, u⟫) (B := -⟪f 0, x 0 - x 6⟫) (.inl (by rw [vu, h1, H.nf0]; linarith))
  have F1 := soon (A := -⟪f 1, u⟫) (B := ⟪f 1, x 0 - x 6⟫) (.inl (by rw [vu, H.nf1]; linarith))
  have G0 := soon (B := -⟪g 0, x 0 - x 6⟫) (.inl g0)
  have H0 := soon (B := -⟪h, x 0 - x 6⟫) (.inl h0)
  have G2 : ∀ᶠ o in 𝓝[>] (0 : ℝ), 0 < ⟪g 2, u⟫ + o * -⟪g 2, x 0 - x 6⟫ ∨ 0 < -⟪g 2, u⟫ + o * ⟪g 2, x 0 - x 6⟫ := by
    rcases lt_or_gt_of_ne g2 with k | k
    · exact (soon (.inl (neg_pos.2 k))).mono fun _ => .inr
    · exact (soon (.inl k)).mono fun _ => .inl
  have M := tests hD hu (H.a0) (H.a1.trans (by rw [r1])) s0 q00 d1 q11 q12 angle p2 p3 p4
  obtain ⟨o, ⟨F0, F1⟩, ⟨G0, H0⟩, ⟨G2, o0⟩, ω, τ, M⟩ := ((F0.and F1).and ((G0.and H0).and ((G2.and self_mem_nhdsWithin).and M))).exists
  have o0 : 0 < o := o0
  obtain ⟨z, hz⟩ : ∃ z, z = (x 1 - x 6) - s • (x 2 - x 6) - o • (x 0 - x 6) := ⟨_, rfl⟩
  have M := M z hz
  have vz : ∀ m : ℝ³, ⟪m, z⟫ = ⟪m, u⟫ - o * ⟪m, x 0 - x 6⟫ := fun m => by rw [hz, ← hu, inner_sub_right, real_inner_smul_right]
  have hz' : z = (-o) • (x 0 - x 6) + (1 : ℝ) • (x 1 - x 6) + (-s) • (x 2 - x 6) := by rw [hz]; module
  have f0 : 0 < ⟪f 0, z⟫ := by rw [vz]; linarith
  have f1 : ⟪f 1, z⟫ < 0 := by rw [vz]; linarith
  have g0 : 0 < ⟪g 0, z⟫ := by rw [vz]; linarith
  have h0 : 0 < ⟪h, z⟫ := by rw [vz]; linarith
  have g2 : 0 < ⟪g 2, z⟫ ∨ ⟪g 2, z⟫ < 0 := by rw [vz]; exact G2.imp (fun k => by linarith) fun k => by linarith
  -- the outline
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  have t0 : 0 < ⟪t 0, z⟫ := by rw [hz', TipPiercing.comb, H.nt0, e1, e2]; linarith
  have t1 : ⟪t 1, z⟫ < 0 := by rw [hz', TipPiercing.comb, H.nt1, e3, e4]; linarith
  have t2 : 0 < ⟪t 2, z⟫ := by rw [hz', TipPiercing.comb, H.nt2, e5, e6]; linarith
  have hz0 : z ≠ 0 := fun k => by rw [k, inner_zero_right] at t0; exact lt_irrefl _ t0
  have flip : ∀ {m : ℝ³}, 0 < ⟪m, z⟫ → ⟪m, -z⟫ < 0 := fun k => by rwa [inner_neg_right, neg_lt_zero]
  have flip' : ∀ {m : ℝ³}, ⟪m, z⟫ < 0 → 0 < ⟪m, -z⟫ := fun k => by rwa [inner_neg_right, neg_pos]
  obtain ⟨-, -, -, -, m5, m6, -, -⟩ := H.sides hD z 0
  obtain ⟨-, -, n3, -, -, -, -, n8⟩ := H.sides hD (-z) (-0)
  obtain ⟨-, -, -, n4⟩ := H.top_sides hD hh (-z) (-0)
  have s06 : Side x z 0 0 6 := by
    refine ⟨t 2, t 1, {0, 1, 6}, {0, 2, 6}, H.t2, H.t1, by decide, ?_, .inl t2, .inl t1⟩
    refine orient (p := x 1 - x 6) (q := x 2 - x 6) (inner_eq H.t2 (by decide) (by decide)) (inner_eq H.t1 (by decide) (by decide)) ?_
    rw [e4, e6, H.nt1, H.nt2]
    refine hD.trans_eq ?_
    simp only [det3, PiLp.sub_apply]; ring
  have s62 : Side x z 0 6 2 := Below.side_flip (n8 (.inl (flip' t1)) (.inl (flip t0)))
  have s40 : Side x z 0 4 0 := m6 (.inl g0) (.inl f1)
  have strict : ∀ {m n : Fin 7}, Side x z 0 m n → IsStrictSide (Finset.univ.image x) (x m) (x n) z := fun {m n} k v hv k1 k2 => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hv
    exact Below.side_strict k l (fun e => k1 (by rw [e])) fun e => k2 (by rw [e])
  -- the motion
  have move : ∀ m n l : Fin 7, 0 < det3 ((x n - x 6) - (x m - x 6)) (cross ω (x l - x 6) + τ) z → 0 < det3 (x n - x m) (cross ω (x l) + (τ - cross ω (x 6))) z := fun m n l k => by
    refine k.trans_eq ?_
    simp only [det3, cross, PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [← sub_self (x 6)] at M
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, ⟨a7, a8⟩, ⟨a9, a10⟩, a11, a12⟩ := M
  have hK : det3 (x 6 - x 0) (x 2 - x 6) z ≠ 0 := by
    have : det3 (x 6 - x 0) (x 2 - x 6) z = det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by rw [hz]; simp only [det3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact hD.ne'
  have mem : ∀ l, x l ∈ Finset.univ.image x := fun l => Finset.mem_image_of_mem x (Finset.mem_univ _)
  refine SidePlanes.isLocallyRupert_of_freeAt hz0 ?_
  rcases g2 with g2 | g2
  · have s24 : Side x z 0 2 4 := m5 (.inl g2) (.inl f1)
    refine SlidingSides.freeAt_of_outline (k := 4) (r := fun m : ZMod 4 => x ((![0, 6, 2, 4] : Fin 4 → Fin 7) m)) (ω := ω) (τ := τ - cross ω (x 6)) (fun m => mem _) (fun m => ?_) (i := 0) (j := 1) hK fun m => ?_
    · fin_cases m
      exacts [strict s06, strict s62, strict s24, strict s40]
    · fin_cases m
      exacts [⟨move 0 6 0 a1, move 0 6 6 a2⟩, ⟨move 6 2 6 a3, move 6 2 2 a4⟩, ⟨move 2 4 2 a11, move 2 4 4 a12⟩, ⟨move 4 0 4 a9, move 4 0 0 a10⟩]
  · have s23 : Side x z 0 2 3 := Below.side_flip (n3 (.inl (flip' g2)) (.inl (flip f0)))
    have s34 : Side x z 0 3 4 := Below.side_flip (n4 (.inl (flip' g2)) (.inl (flip h0)))
    refine SlidingSides.freeAt_of_outline (k := 5) (r := fun m : ZMod 5 => x ((![0, 6, 2, 3, 4] : Fin 5 → Fin 7) m)) (ω := ω) (τ := τ - cross ω (x 6)) (fun m => mem _) (fun m => ?_) (i := 0) (j := 1) hK fun m => ?_
    · fin_cases m
      exacts [strict s06, strict s62, strict s23, strict s34, strict s40]
    · fin_cases m
      exacts [⟨move 0 6 0 a1, move 0 6 6 a2⟩, ⟨move 6 2 6 a3, move 6 2 2 a4⟩, ⟨move 2 3 2 a5, move 2 3 3 a6⟩, ⟨move 3 4 3 a7, move 3 4 4 a8⟩, ⟨move 4 0 4 a9, move 4 0 0 a10⟩]

end View

/-! ## Views, in coefficients -/

section Views

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry
open MinimalityExtra.Below (soon)
open MinimalityExtra.OneLargeCoefficient (value vertex_right close_right row_right det_pos d_lt_one)

variable {q n : Fin 3 → Fin 3 → ℝ} {p : Fin 3 → ℝ³} {v : ℝ³} {c h : Fin 3 → ℝ} {i j k : Fin 3} {a : ℝ}

/-- `edge_view` for `a < 1`, if the face `p k`, `A i`, `A j` is not parallel to the view. -/
theorem edge_view_aux (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a0 : 0 < a) (a1 : a < 1) (q1 : q j i = 1) (d1 : q i i < 1)
    (g0 : a * n i k < n i j) (g2 : n k j ≠ a) (h0 : a * h k < h j) (angle : ⟪p j, p k⟫ * ⟪p k, p i⟫ ≤ ⟪p k, p k⟫ * ⟪p j, p i⟫) (hv : v = p j - a • p k)
    (pk : ⟪v, p k⟫ < 0 ∧ ⟪v, p k⟫ < ⟪v, p i⟫) (Ai : ⟪v, ∑ m, q i m • p m⟫ < 0 ∧ ⟪v, ∑ m, q i m • p m⟫ < ⟪v, p i⟫) (Aj : ⟪v, ∑ m, q j m • p m⟫ < 0 ∧ ⟪v, ∑ m, q j m • p m⟫ < ⟪v, p i⟫) :
    IsLocallyRupert (tipAndTwoTriangles p q) := by
  obtain ⟨π, σ, x, t, f, g, ⟨rfl, rfl, rfl⟩, hσ, -, ⟨x0, x1, x2⟩, ⟨x3, x4, -⟩, -, ho, hM⟩ := frame hp S hij hjk hik
  obtain ⟨m, H, S', hD, hm, nm, gn, -, -, m1, m2⟩ := hM h hh
  have e : σ • v = (x 1 - x 6) - a • (x 2 - x 6) := by rw [hv, x1, x2]; module
  have e' : ∀ N : ℝ³, ⟪N, σ • v⟫ = ⟪N, x 1 - x 6⟫ - a * ⟪N, x 2 - x 6⟫ := fun N => by rw [e, inner_sub_right, real_inner_smul_right]
  refine ho (view_aux H hD hm a0 a1 e q1 d1 ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [e', (gn 0).2.1, (gn 0).2.2]; linarith
  · rw [e', (gn 2).2.1, show ⟪g 2, x 2 - x 6⟫ = 1 from (gn 2).2.2.trans (S.one (π 2)), mul_one]; exact sub_ne_zero.2 g2
  · rw [e', m1, m2]; exact sub_pos.2 h0
  · rw [x0, x1, x2, scale_inner hσ, scale_inner hσ, scale_inner hσ, scale_inner hσ]; exact angle
  · rw [x0, x2, scale_inner hσ, scale_inner hσ]; exact pk
  · rw [x0, x3, scale_inner hσ, scale_inner hσ]; exact Ai
  · rw [x0, x4, scale_inner hσ, scale_inner hσ]; exact Aj

/-- **The view close to an edge**, for all orders of the indices, any lengths, and any angle that is not obtuse between the two faces at the edge `p k`. Why: All conditions are strict or do not depend on `a`, so we can make `a` a little smaller. -/
theorem edge_view (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a0 : 0 < a) (a1 : a ≤ 1) (q1 : q j i = 1) (d1 : q i i < 1)
    (g0 : a * n i k < n i j) (h0 : a * h k < h j) (angle : ⟪p j, p k⟫ * ⟪p k, p i⟫ ≤ ⟪p k, p k⟫ * ⟪p j, p i⟫) (hv : v = p j - a • p k)
    (pk : ⟪v, p k⟫ < 0 ∧ ⟪v, p k⟫ < ⟪v, p i⟫) (Ai : ⟪v, ∑ m, q i m • p m⟫ < 0 ∧ ⟪v, ∑ m, q i m • p m⟫ < ⟪v, p i⟫) (Aj : ⟪v, ∑ m, q j m • p m⟫ < 0 ∧ ⟪v, ∑ m, q j m • p m⟫ < ⟪v, p i⟫) :
    IsLocallyRupert (tipAndTwoTriangles p q) := by
  have low : ∀ X : ℝ³, ⟪v, X⟫ < 0 ∧ ⟪v, X⟫ < ⟪v, p i⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -⟪v, X⟫ + ε * -⟪p k, X⟫ ∧ 0 < (⟪v, p i⟫ - ⟪v, X⟫) + ε * (⟪p k, p i⟫ - ⟪p k, X⟫) := fun X hX =>
    (soon (.inl (neg_pos.2 hX.1))).and (soon (.inl (sub_pos.2 hX.2)))
  have G2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), n k j ≠ a - ε := by
    rcases lt_trichotomy (n k j) a with k' | k' | k'
    · exact (soon (B := -1) (.inl (sub_pos.2 k'))).mono fun ε k e => by linarith
    · filter_upwards [self_mem_nhdsWithin] with ε (e0 : 0 < ε) e
      linarith
    · exact (soon (B := 1) (.inl (sub_pos.2 k'))).mono fun ε k e => by linarith
  obtain ⟨ε, ⟨⟨b1, b2⟩, b3, b4⟩, ⟨b5, b6⟩, ⟨b7, b8⟩, ⟨b9, b10⟩, b11⟩ :=
    (((soon (B := -1) (.inl a0)).and G2).and ((soon (B := n i k) (.inl (sub_pos.2 g0))).and (soon (B := h k) (.inl (sub_pos.2 h0))))).and
      ((low _ pk).and ((low _ Ai).and ((low _ Aj).and self_mem_nhdsWithin))) |>.exists
  have b11 : 0 < ε := b11
  obtain ⟨v', hv'⟩ : ∃ v', v' = p j - (a - ε) • p k := ⟨_, rfl⟩
  have e : ∀ X, ⟪v', X⟫ = ⟪v, X⟫ + ε * ⟪p k, X⟫ := fun X => by rw [hv', hv]; simp only [inner_sub_left, real_inner_smul_left]; ring
  refine edge_view_aux hp S hh hij hjk hik (a := a - ε) (by linarith) (by linarith) q1 d1 (by linarith) b2 (by linarith) angle hv' ?_ ?_ ?_ <;> rw [e, e] <;> constructor <;> linarith

/-- `edge_view` for right angles. -/
theorem edge_right (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a0 : 0 < a) (a1 : a ≤ 1) (q1 : q j i = 1) (d1 : q i i < 1)
    (g0 : a * n i k < n i j) (h0 : a * h k < h j) (Ai : q i j * ⟪p j, p j⟫ < a * (q i k * ⟪p k, p k⟫)) (Aj : q j j * ⟪p j, p j⟫ < a * (q j k * ⟪p k, p k⟫)) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  obtain ⟨v, hv⟩ : ∃ v, v = p j - a • p k := ⟨_, rfl⟩
  have ev : v = (0 : ℝ) • p i + (1 : ℝ) • p j + (-a) • p k := by rw [hv]; module
  have A : ∀ l, ⟪v, ∑ m, q l m • p m⟫ = q l j * ⟪p j, p j⟫ - a * (q l k * ⟪p k, p k⟫) := fun l => by
    rw [sum_vec hij hjk hik fun m => q l m • p m, ev, value hr hij hjk hik]; ring
  obtain ⟨h1, -, h3⟩ := right_three hr hij hjk hik 0 1 (-a)
  rw [← ev, real_inner_comm] at h1 h3
  rw [zero_mul] at h1
  have := mul_pos a0 (real_inner_self_pos.2 (hp.ne_zero k))
  refine edge_view hp S hh hij hjk hik a0 a1 q1 d1 g0 h0 (by rw [hr j k hjk, hr j i hij.symm, zero_mul, mul_zero]) hv ?_ ?_ ?_
  · rw [h1, h3]; constructor <;> linarith
  · rw [h1, A]; constructor <;> linarith
  · rw [h1, A]; constructor <;> linarith

/-- The view from `p k` to a point between `p j` and `A i`, for right angles. If the solid is not locally Rupert and `A j` is higher than `p i`, then `A i` is not higher than `A j`. -/
theorem segment_right (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (q1 : q i k < 1) {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (g0 : 0 ≤ l * q i i + n i j * (1 - l + l * q i j) + n i k * (l * q i k - 1)) (h0 : 0 ≤ (1 - l) * h j + l - h k)
    (up : 0 < (q j i - 1) * (l * q i i) * ⟪p i, p i⟫ + q j j * (1 - l + l * q i j) * ⟪p j, p j⟫ + q j k * (l * q i k - 1) * ⟪p k, p k⟫) :
    (q i i - q j i) * (l * q i i) * ⟪p i, p i⟫ + (q i j - q j j) * (1 - l + l * q i j) * ⟪p j, p j⟫ + (q i k - q j k) * (l * q i k - 1) * ⟪p k, p k⟫ ≤ 0 := by
  by_contra! top
  have x0 := S.pos i j
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  have pj : 0 < 1 - l + l * q i j := by
    rcases l0.lt_or_eq with k | k
    · linarith [mul_pos k x0]
    · rw [← k]; norm_num
  obtain ⟨v, hv⟩ : ∃ v, v = (l * q i i) • p i + (1 - l + l * q i j) • p j + (l * q i k - 1) • p k := ⟨_, rfl⟩
  have A : ∀ m, ⟪∑ r, q m r • p r, v⟫ = q m i * (l * q i i) * ⟪p i, p i⟫ + q m j * (1 - l + l * q i j) * ⟪p j, p j⟫ + q m k * (l * q i k - 1) * ⟪p k, p k⟫ := fun m => by
    rw [sum_vec hij hjk hik fun r => q m r • p r, hv, value hr hij hjk hik]
  obtain ⟨h1, h2, h3⟩ := right_three hr hij hjk hik (l * q i i) (1 - l + l * q i j) (l * q i k - 1)
  rw [← hv] at h1 h2 h3
  have Aj := A j
  have Ai := A i
  have eq := sum_vec hij hjk hik fun m => q i m • p m
  obtain ⟨π, σ, x, t, f, g, ⟨rfl, rfl, rfl⟩, hσ, -, ⟨x0, x1, x2⟩, ⟨x3, x4, -⟩, -, ho, hM⟩ := frame hp S hij hjk hik
  obtain ⟨m, H, S', -, hm, nm, gn, -, -, m1, m2⟩ := hM h hh
  have d : ∀ a b : Fin 7, x a - x b = (x a - x 6) - (x b - x 6) := fun a b => by abel
  have e : σ • v = (1 - l) • (x 1 - x 2) + l • (x 3 - x 2) + (0 : ℝ) • (x 4 - x 2) := by rw [d 1 2, d 3 2, x1, x2, x3, hv, eq]; module
  refine hN (ho (Below.triangle_first H hm (a := 1 - l) (b := l) (c := 0) (sub_nonneg.2 l1) l0 le_rfl (by ring) e ?_ ?_ ?_ (.inl rfl) (.inr ?_) ?_ ?_))
  · linarith [mul_le_of_le_one_left (S.pos (π 0) (π 2)).le l1]
  · have e : σ • v = (l * q (π 0) (π 0)) • (x 0 - x 6) + (1 - l + l * q (π 0) (π 1)) • (x 1 - x 6) + (l * q (π 0) (π 2) - 1) • (x 2 - x 6) := by rw [hv, x0, x1, x2]; module
    rw [e, TipPiercing.comb, show ⟪g 0, x 0 - x 6⟫ = 1 from (gn 0).1.trans (S.one (π 0)), show ⟪g 0, x 1 - x 6⟫ = n (π 0) (π 1) from (gn 0).2.1, show ⟪g 0, x 2 - x 6⟫ = n (π 0) (π 2) from (gn 0).2.2]
    linarith
  · rw [e, d 1 2, d 3 2, TipPiercing.comb, inner_sub_right m (x 1 - x 6), inner_sub_right m (x 3 - x 6), m1, m2, nm]
    change 0 ≤ (1 - l) * (h (π 1) - h (π 2)) + l * (1 - h (π 2)) + 0 * _
    linarith
  · rw [x1, scale_inner hσ, h2]; exact mul_pos pj Wj
  · rw [d, x4, x0, ← smul_sub, scale_inner hσ, inner_sub_left, Aj, h1]; linarith
  · rw [d, x4, x3, ← smul_sub, scale_inner hσ, inner_sub_left, Aj, Ai]; linarith

end Views

/-! ## Numbers -/

section Numbers

/-- What is used about the solid. The letters are `(d, x, y) = q i`, `(p, e, z) = q j`, `(1, s, h) = q k`. -/
structure Data (d x y p e z s h w t nij nik nji njk Hi Hj Hk ci cj ck : ℝ) : Prop where
  d0 : 0 < d
  x0 : 0 < x
  y0 : 0 < y
  e0 : 0 < e
  z0 : 0 < z
  s0 : 0 < s
  h0 : 0 < h
  w0 : 0 < w
  t0 : 0 < t
  x1 : x < 1
  y1 : y < 1
  p1 : p < 1
  z1 : z < 1
  s1 : s < 1
  h1 : h < 1
  da : 1 ≤ d + x
  db : 1 ≤ d + y
  ep : 1 ≤ e + p
  eL : 1 ≤ e + z
  hv : 1 ≤ h + s
  sum : ci + cj + ck ≤ 1
  ci0 : 0 < ci
  hci : ci * (d + (x + y - 1)) = d
  hcj : cj * (e + (p + z - 1)) = e
  hck : ck * (h + s) = h
  /-- The faces. -/
  ii : d + x * nij + y * nik < 1
  ij : p + e * nij + z * nik = 1
  ik : 1 + s * nij + h * nik = 1
  ji : d * nji + x + y * njk = 1
  jj : p * nji + e + z * njk < 1
  jk : 1 * nji + s + h * njk = 1
  njk1 : njk < 1
  H0 : d * Hi + x * Hj + y * Hk = 1
  H1 : p * Hi + e * Hj + z * Hk = 1
  H2 : 1 * Hi + s * Hj + h * Hk = 1
  Hi1 : Hi < 1
  Hj1 : Hj < 1
  m12 : e * h < z * s
  /-- The views through two piercing points. -/
  P12 : e * (d + (x + y - 1)) ≤ t * ((x + y - 1) * (p + z - 1) - d * e)
  P21 : t * h * (d + (x + y - 1)) ≤ (x + y - 1) * s - d * h
  P10 : e * (h + s) ≤ w * ((p + z - 1) * s - e * h)
  P01 : w * d * (h + s) ≤ (x + y - 1) * s - d * h
  P02 : w * d * (e + (p + z - 1)) ≤ t * ((x + y - 1) * (p + z - 1) - d * e)
  P20 : t * h * (e + (p + z - 1)) ≤ w * ((p + z - 1) * s - e * h)
  /-- The view from `p j` to a point between `p k` and `A i`. -/
  step : ∀ l, 0 ≤ l → l ≤ 1 → 0 ≤ (1 - l) * Hk + l - Hj → 0 < (1 - l) * (t * h - s) + l * (t * y * h - (1 - x) * s) →
    (1 - l) * (t * (y - h) - (x - s)) - l * (w * d * (1 - d) - t * y * (y - h) + (1 - x) * (x - s)) ≤ 0
  /-- The view next to the edge from `p j` to `p k`. -/
  edge : ∀ a, 0 < a → a ≤ 1 → d < 1 → a * Hj < Hk → t * y < a * x → t * h < a * s → False
  /-- The view next to the edge from `p j` to `p i`. -/
  other : x * (y * (1 - s) - h * (1 - x)) ≤ w * d * (y - d * h) ∨ x * (x * (1 - z) - (1 - y) * e) ≤ w * d * (p * (1 - y) - d * (1 - z))
  /-- The view from `p k` to `A j`. -/
  last : 0 ≤ e + nji * p + njk * (z - 1) → 0 < w * p * d - e * (1 - x) - t * (1 - z) * y → w * p * (p - d) - e * (x - e) - t * (1 - z) * (z - y) ≤ 0

variable {d x y p e z s h w t nij nik nji njk nki nkj Hi Hj Hk ci cj ck : ℝ}

/-- `h < 1`. Why: Otherwise two of the three piercing numbers are too large. -/
theorem h_lt_one (d0 : 0 < d) (x0 : 0 < x) (p0 : 0 < p) (e0 : 0 < e) (s0 : 0 < s) (y1 : y < 1) (z1 : z < 1) (s1 : s < 1)
    (sum : ci + cj + ck ≤ 1) (ci0 : 0 < ci) (cj0 : 0 < cj) (hci : ci * (d + (x + y - 1)) = d) (hcj : cj * (e + (p + z - 1)) = e) (hck : ck * (h + s) = h)
    (ki : d * nki + x * nkj + y = 1) (kj : p * nki + e * nkj + z = 1) (kk : nki + s * nkj + h < 1) : h < 1 := by
  by_contra! c
  have k1 : nki + s * nkj < 0 := by linarith
  have s2 : 0 < 1 + s := by linarith
  have ck1 : 1 ≤ ck * (1 + s) := by
    refine le_of_mul_le_mul_right (a := h + s) ?_ (by linarith)
    have : ck * (1 + s) * (h + s) = h * (1 + s) := by linear_combination (1 + s) * hck
    rw [this]; linarith [mul_nonneg s0.le (sub_nonneg.2 c)]
  rcases le_or_gt nkj 0 with k | k
  · have a1 : 0 < nki := pos_of_mul_pos_right (by linarith [mul_nonneg x0.le (neg_nonneg.2 k)] : 0 < d * nki) d0.le
    have a2 : x < d * s := by
      by_contra! c'
      linarith [mul_le_mul_of_nonneg_right c' (neg_nonneg.2 k), mul_lt_mul_of_pos_left k1 d0]
    have a3 : 1 < ci * (1 + s) := by
      refine lt_of_mul_lt_mul_left (a := d) ?_ d0.le
      have := mul_lt_mul_of_pos_left (by linarith : d + (x + y - 1) < d * (1 + s)) ci0
      linarith
    have := mul_le_mul_of_nonneg_right sum s2.le
    linarith [mul_pos cj0 s2]
  · have a1 : p * s < e := by
      by_contra! c'
      linarith [mul_le_mul_of_nonneg_right c' k.le, mul_lt_mul_of_pos_left k1 p0]
    have a3 : s < cj * (1 + s) := by
      refine lt_of_mul_lt_mul_left (a := e) ?_ e0.le
      have := mul_lt_mul_of_pos_left (by linarith [mul_pos s0 (sub_pos.2 z1)] : s * (e + (p + z - 1)) < e * (1 + s)) cj0
      linarith [congrArg (· * s) hcj]
    have := mul_le_mul_of_nonneg_right sum s2.le
    linarith [mul_pos ci0 s2]

/-- An instance of `Data`. -/
example : Data (1 / 3) (3 / 4) (5 / 6) (3 / 4) (1 / 3) (5 / 6) (5 / 6) (1 / 6) 1 (4 / 3) (-(3 / 46)) (15 / 46) (1 / 8) (1 / 4) (48 / 97) (48 / 97) (54 / 97) (4 / 11) (4 / 11) (1 / 6) := by
  constructor <;> first
  | (norm_num; done)
  | (intro l l0 l1 k1 k2; linarith)
  | (intro a a0 a1 d1 k1 k2 k3; linarith)

namespace Data

variable (D : Data d x y p e z s h w t nij nik nji njk Hi Hj Hk ci cj ck)
include D

/-- The product of the normal at `p i` with `p k` is positive, and the product with `p j` is negative. -/
theorem nik_pos : 0 < nik := by
  refine pos_of_mul_pos_right (a := z * s - e * h) ?_ (sub_pos.2 D.m12).le
  linarith [mul_pos D.s0 (sub_pos.2 D.p1), congrArg (· * s) D.ij, congrArg (· * e) D.ik]

@[inherit_doc nik_pos]
theorem nij_neg : nij < 0 := by
  by_contra! c
  linarith [mul_nonneg D.s0.le c, mul_pos D.h0 D.nik_pos, D.ik]

/-- What follows from the views through two piercing points. -/
theorem dhX : d * h < (x + y - 1) * s := by
  have X : 0 < d + (x + y - 1) := pos_of_mul_pos_right (by rw [D.hci]; exact D.d0) D.ci0.le
  linarith [D.P21, mul_pos (mul_pos D.t0 D.h0) X]

@[inherit_doc dhX]
theorem X0 : 0 < x + y - 1 := pos_of_mul_pos_left ((mul_pos D.d0 D.h0).trans D.dhX) D.s0.le

@[inherit_doc dhX]
theorem deX : d * e < (x + y - 1) * (p + z - 1) := by
  have := pos_of_mul_pos_right ((mul_pos D.e0 (add_pos D.d0 D.X0)).trans_le D.P12) D.t0.le
  linarith

@[inherit_doc dhX]
theorem Y0 : 0 < p + z - 1 := pos_of_mul_pos_right ((mul_pos D.d0 D.e0).trans D.deX) D.X0.le

@[inherit_doc dhX]
theorem ehY : e * h < (p + z - 1) * s := by
  have := pos_of_mul_pos_right ((mul_pos D.e0 (add_pos D.h0 D.s0)).trans_le D.P10) D.w0.le
  linarith

@[inherit_doc dhX]
theorem th : t * h < s := by
  refine lt_of_mul_lt_mul_right (a := d + (x + y - 1)) ?_ (add_pos D.d0 D.X0).le
  linarith [D.P21, mul_pos D.d0 D.h0, mul_pos D.d0 D.s0]

@[inherit_doc dhX]
theorem W_lt : w * d < x + y - 1 := by
  refine lt_of_mul_lt_mul_right (a := h + s) ?_ (add_pos D.h0 D.s0).le
  linarith [D.P01, mul_pos D.d0 D.h0, mul_pos D.X0 D.h0]

/-- `p j` is higher than `p k` over the plane `A 0`, `A 1`, `A 2`. Why: Otherwise one of the views `edge` and `step` works. -/
theorem order (d1 : d < 1) (U : (1 - x) * s < t * y * h) : Hk < Hj := by
  by_contra! c
  have pos : Hk - Hj = 0 → 0 < Hj := fun k => by
    refine pos_of_mul_pos_right (a := x + y) ?_ (add_pos D.x0 D.y0).le
    have k : Hk = Hj := by linarith
    have := D.H0
    rw [k] at this
    linarith [mul_pos D.d0 (sub_pos.2 D.Hi1)]
  rcases lt_or_ge (t * y) x with c1 | c1
  · obtain ⟨ε, ⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := (((Below.soon (A := 1) (B := -1) (.inl one_pos)).and (Below.soon (B := Hj) ((sub_nonneg.2 c).lt_or_eq.imp id fun k => ⟨k.symm, pos k.symm⟩))).and
      (((Below.soon (B := -x) (.inl (sub_pos.2 c1))).and (Below.soon (B := -s) (.inl (sub_pos.2 D.th)))).and self_mem_nhdsWithin)).exists
    have a5 : 0 < ε := a5
    exact D.edge (1 - ε) (by linarith) (by linarith) d1 (by linarith) (by linarith) (by linarith)
  · have s1 : 0 < w * d * (d - 1) + t * y * y - (1 - x) * x := by
      linarith [mul_lt_mul_of_pos_right D.W_lt (sub_pos.2 d1), mul_le_mul_of_nonneg_right c1 D.y0.le, mul_nonneg D.X0.le (by linarith [D.da] : 0 ≤ d - (1 - x))]
    obtain ⟨l, l0, l1, k1, k2⟩ := NonpositiveProduct.crossing (sub_neg.2 D.th) (sub_pos.2 U) (sub_nonneg.2 c1) s1
    have := D.step l l0 l1 (by linarith [mul_nonneg (sub_nonneg.2 l1) (sub_nonneg.2 c), mul_nonneg l0 (sub_pos.2 D.Hj1).le]) k1
    linarith

/-- The numbers satisfy the conditions of `NonpositiveProduct.Shape`. -/
theorem shape (o : Hk < Hj) : NonpositiveProduct.Shape d x y p e z 1 s h nij nik nji njk Hi Hj Hk where
  d0 := D.d0
  e0 := D.e0
  h0 := D.h0
  z0 := D.z0
  s0 := D.s0
  x1 := D.x1
  y1 := D.y1
  p1 := D.p1
  z1 := D.z1
  r1 := le_rfl
  s1 := D.s1
  h1 := D.h1
  dx := D.da
  dy := D.db
  ez := D.eL
  hr := by linarith [D.h0]
  hs := D.hv
  X0 := D.X0
  Y0 := D.Y0
  Z0 := by linarith [D.s0]
  two₀₂ := by linarith [D.dhX]
  two₁₂ := by linarith [D.ehY]
  pierce₁ := by linarith [D.deX, mul_pos (sub_pos.2 D.z1) (add_pos D.d0 D.X0)]
  pierce₂ := by linarith [D.dhX, mul_pos (sub_pos.2 D.s1) (add_pos D.d0 D.X0)]
  sum := by
    have e1 : 1 + s - 1 = s := by ring
    have h1 : 0 < d + (x + y - 1) := add_pos D.d0 D.X0
    have h2 : 0 < e + (p + z - 1) := add_pos D.e0 D.Y0
    have h3 : 0 < h + s := add_pos D.h0 D.s0
    rw [e1, ← eq_div_of_mul_eq h1.ne' D.hci, ← eq_div_of_mul_eq h2.ne' D.hcj, ← eq_div_of_mul_eq h3.ne' D.hck]; exact D.sum
  sign := D.nij_neg.le
  g₀₀ := D.ii
  g₀₁ := D.ij
  g₀₂ := D.ik
  g₁₀ := D.ji
  g₁₁ := D.jj
  g₁₂ := D.jk
  below := D.njk1
  k₀ := D.H0
  k₁ := D.H1
  k₂ := D.H2
  top := D.Hj1
  order := o

/-- `edge` as a comparison of `Hk` and `Hj`. -/
theorem close (d1 : d < 1) (o : Hk < Hj) (c : 0 < Hj) : x * Hk ≤ t * y * Hj ∨ s * Hk ≤ t * h * Hj := by
  by_contra! k
  have x0 := D.x0
  have s0 := D.s0
  obtain ⟨u, u1, u2⟩ := exists_between (max_lt (b := t * y / x) (c := t * h / s) (a := Hk / Hj) (by rw [div_lt_div_iff₀ x0 c]; linarith) (by rw [div_lt_div_iff₀ s0 c]; linarith))
  obtain ⟨u1, u3⟩ := max_lt_iff.1 u1
  have u0 : 0 < u := (div_pos (mul_pos D.t0 D.y0) x0).trans u1
  rw [div_lt_iff₀ x0] at u1
  rw [div_lt_iff₀ s0] at u3
  rw [lt_div_iff₀ c] at u2
  exact D.edge u u0 (by by_contra! c'; linarith [mul_lt_mul_of_pos_right c' c]) d1 u2 u1 u3

/-- The numbers satisfy the conditions of `NonpositiveProduct.Numbers.Facts`. -/
theorem facts (d1 : d < 1) (o : Hk < Hj) (sx : s < x) (U : (1 - x) * s < t * y * h) (V : t * y * (y - h) ≤ w * d * (1 - d) + (1 - x) * (x - s)) : NonpositiveProduct.Numbers.Facts d x y p e z 1 s h w t := by
  have S := D.shape o
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = d * (e * h - z * s) - x * (p * h - z * 1) + y * (p * s - e * 1) := ⟨_, rfl⟩
  have Δ0 := S.det_pos
  rw [← hΔ] at Δ0
  obtain ⟨w1, w2⟩ := S.window hΔ
  have v1 := S.value₁
  have v2 := S.value₂
  rw [← hΔ] at v1 v2
  have ρ := sub_pos.2 S.dr
  have ε0 : 0 < NonpositiveProduct.Numbers.epsR d x y p e z 1 s h := by unfold NonpositiveProduct.Numbers.epsR; linarith [S.slope]
  have hG : (1 - d) * ((1 - Hj) * Δ) = NonpositiveProduct.Numbers.gap d x y p e z 1 s h := by
    rw [w2]; unfold NonpositiveProduct.Numbers.gap NonpositiveProduct.Numbers.DB NonpositiveProduct.Numbers.U1R NonpositiveProduct.Numbers.epsR NonpositiveProduct.Numbers.DD; ring
  have hε : (Hj - Hk) * Δ = NonpositiveProduct.Numbers.epsR d x y p e z 1 s h := by
    rw [w1]; unfold NonpositiveProduct.Numbers.epsR; ring
  have G := mul_pos ρ (mul_pos (sub_pos.2 S.top) Δ0)
  rw [hG] at G
  refine {
    d_pos := D.d0, dp := S.dp, pr := S.pr, r_lt := le_rfl, x_pos := D.x0, x_lt := D.x1, y_lt := D.y1, z_lt := D.z1, s_pos := D.s0, s_lt := D.s1, h_pos := D.h0, hy := S.hy, w_pos := D.w0, t_pos := D.t0,
    da := by linarith [D.da], db := by linarith [D.db], hu := by linarith [D.h0], hv := by linarith [D.hv], eL := by linarith [D.eL], J_lt := by linarith [S.JX], Y_pos := by linarith [D.Y0], Z_pos := by linarith [D.s0], D_pos := S.D_pos,
    eps := by linarith [S.slope], sx := sx, P12 := by linarith [D.P12], P21 := by linarith [D.P21], P10 := by linarith [D.P10], S1 := by linarith, S2 := by linarith,
    alt := by linarith [D.ep], g1 := G, q4 := ?_, cc := fun l hl l1 k => ?_, close := fun c => ?_,
    P01 := by linarith [D.P01], P02 := by linarith [D.P02], P20 := by linarith [D.P20] }
  · rw [one_mul]; exact D.other
  · have l0 : 0 ≤ l := by
      by_contra! c
      linarith [mul_pos (mul_pos ρ ε0) (by linarith : 0 < 1 - l), mul_pos G (neg_pos.2 c)]
    obtain ⟨h1, h2⟩ := k
    unfold NonpositiveProduct.Numbers.SS at h1
    unfold NonpositiveProduct.Numbers.PP NonpositiveProduct.Numbers.QQ at h2
    rw [← hG, ← hε] at hl
    have := D.step l l0 l1 (by
      refine le_of_mul_le_mul_right (a := (1 - d) * Δ) ?_ (mul_pos ρ Δ0)
      linarith) (by linarith)
    linarith
  · rw [← v1] at c ⊢
    rw [← v2]
    rcases D.close d1 o (pos_of_mul_pos_left c Δ0.le) with a | a
    · left; linarith [mul_le_mul_of_nonneg_right a Δ0.le]
    · right; linarith [mul_le_mul_of_nonneg_right a Δ0.le]

/-- **The numbers do not exist**, if `A k` is higher than `p i` and not lower than `A i` in the view from `p j` to `A i`. -/
theorem false (U : (1 - x) * s < t * y * h) (V : t * y * (y - h) ≤ w * d * (1 - d) + (1 - x) * (x - s)) : False := by
  have d1 := OneLargeCoefficient.d_lt_one D.x1 D.d0 D.h0 D.y0 D.s0 D.s1 D.w0 D.X0 D.dhX U V
  have o := D.order d1 U
  have S := D.shape o
  have g : 0 ≤ e + nji * p + njk * (z - 1) := by linarith [S.guard]
  rcases lt_or_ge s x with sx | sx
  · have F := D.facts d1 o sx U V
    linarith [D.last g F.first, F.second NonpositiveProduct.Numbers.leftIsPositive]
  · have close : 0 < Hj → x * Hk ≤ t * y * Hj := fun c => by
      rcases D.close d1 o c with a | a
      · exact a
      rcases le_or_gt Hk 0 with n | n
      · linarith [mul_nonneg D.x0.le (neg_nonneg.2 n), mul_pos (mul_pos D.t0 D.y0) c]
      · linarith [mul_le_mul_of_nonneg_right sx n.le, mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left S.hy D.t0) c]
    obtain ⟨α, F, M⟩ := S.mid (w := w) D.t0 (by linarith [D.P12]) (by linarith [D.P21]) sx (by linarith)
    linarith [D.last g (S.first D.t0 M), S.second D.t0 M (by linarith [D.P01]) sx close]

end Data

end Numbers

/-! ## From the solid to the numbers -/

section Solid

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry
open MinimalityExtra.OneLargeCoefficient (vertex_right close_right row_right)

variable {q n : Fin 3 → Fin 3 → ℝ} {p : Fin 3 → ℝ³} {c h : Fin 3 → ℝ} {i j k : Fin 3} {w t : ℝ}

/-- **From the solid to the numbers.** -/
theorem data (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (q1 : q k i = 1) (B : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) (alt : ∀ l m, l ≠ m → 1 ≤ q l l + q l m) (hw : ⟪p i, p i⟫ = w * ⟪p j, p j⟫) (ht : ⟪p k, p k⟫ = t * ⟪p j, p j⟫) :
    Data (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k j) (q k k) w t (n i j) (n i k) (n j i) (n j k) (h i) (h j) (h k) (c i) (c j) (c k) := by
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  have w0 : 0 < w := pos_of_mul_pos_left (hw ▸ real_inner_self_pos.2 (hp.ne_zero i)) Wj.le
  have t0 : 0 < t := pos_of_mul_pos_left (ht ▸ real_inner_self_pos.2 (hp.ne_zero k)) Wj.le
  have xij := B i j hij (.inl hik)
  have xik := B i k hik (.inl hik)
  have xji := B j i hij.symm (.inl hjk)
  have xjk := B j k hjk (.inl hjk)
  have xkj := B k j hjk.symm (.inr hij.symm)
  have hs := sum_le hp S hij hjk hik fun h => hN h.self
  have di := S.diag i
  have dj := S.diag j
  have dk := S.diag k
  have si : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have sj : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
  have sk : ∑ m, q k m = 1 + q k j + q k k := (sum_three hij hjk hik _).trans (by rw [q1])
  have r12 := row_right hp S hr hN hij.symm hik hjk (.inl xij.le) xji.le
  have r10 := row_right hp S hr hN hjk hik.symm hij.symm (.inl xkj.le) xjk.le
  have r01 := row_right hp S hr hN hik hjk.symm hij (.inl q1.le) xik.le
  have r21 := row_right hp S hr hN hik.symm hij hjk.symm (.inl xik.le) q1.le
  have r02 := row_right hp S hr hN hij hjk hik (.inl xji.le) xij.le
  have r20 := row_right hp S hr hN hjk.symm hij.symm hik.symm (.inl xjk.le) xkj.le
  have fe : ∀ a b, a ≠ b → n a i * q b i + n a j * q b j + n a k * q b k = 1 := fun a b hab => by
    rw [← sum_three hij hjk hik fun m => n a m * q b m]; exact (S.face a b hab).2
  have fl : ∀ a, n a i * q a i + n a j * q a j + n a k * q a k < 1 := fun a => by
    rw [← sum_three hij hjk hik fun m => n a m * q a m]; exact S.below a
  have he : ∀ a, h i * q a i + h j * q a j + h k * q a k = 1 := fun a => by
    rw [← sum_three hij hjk hik fun m => h m * q a m]; exact (hh a).2
  have oi := S.one i
  have oj := S.one j
  have ok := S.one k
  have f1 := fe i j hij
  have f2 := fe i k hik
  have f3 := fe j i hij.symm
  have f4 := fe j k hjk
  have f5 := fe k i hik.symm
  have f6 := fe k j hjk.symm
  have f7 := fl i
  have f8 := fl j
  have f9 := fl k
  have e2 := he k
  rw [oi] at f1 f2 f7
  rw [oj] at f3 f4 f8
  rw [ok] at f5 f6 f9
  rw [q1] at f2 f4 f9 e2
  rw [si, sj, ht] at r12
  rw [sj, sk, hw] at r10
  rw [si, sk, hw] at r01
  rw [si, sk, ht] at r21
  rw [si, sj, hw, ht] at r02
  rw [sj, sk, hw, ht] at r20
  rw [si] at di
  rw [sj] at dj
  rw [sk] at dk
  have m01 := minor S hij
  have m12 := minor S hjk
  have m02 := minor S hik
  rw [q1] at m02
  have h1 := h_lt_one (S.pos i i) (S.pos i j) (S.pos j i) (S.pos j j) (S.pos k j) xik xjk xkj hs (S.c_pos i) (S.c_pos j) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith : n k i + q k j * n k j + q k k < 1)
  -- two signs
  have nik : 0 < n i k := by
    refine pos_of_mul_pos_right (a := q j k * q k j - q j j * q k k) ?_ (sub_pos.2 m12).le
    linarith [mul_pos (S.pos k j) (sub_pos.2 xji), congrArg (· * q k j) f1, congrArg (· * q j j) f2]
  have nij : n i j < 0 := by
    by_contra! c
    linarith [mul_nonneg (S.pos k j).le c, mul_pos (S.pos k k) nik]
  have R := Shape.R_pos S i
  rw [si] at R
  have P21 : q k k * t * (q i i + (q i j + q i k - 1)) ≤ (q i j + q i k - 1) * q k j - q i i * q k k := le_of_mul_le_mul_right (by linarith) Wj
  have X0 : 0 < q i j + q i k - 1 := by
    refine pos_of_mul_pos_left (b := q k j) ?_ (S.pos k j).le
    linarith [mul_pos (S.pos i i) (S.pos k k), mul_pos (mul_pos (S.pos k k) t0) R]
  refine {
    d0 := S.pos i i, x0 := S.pos i j, y0 := S.pos i k, e0 := S.pos j j, z0 := S.pos j k, s0 := S.pos k j, h0 := S.pos k k, w0 := w0, t0 := t0, x1 := xij, y1 := xik, p1 := xji, z1 := xjk, s1 := xkj, h1 := h1,
    da := alt i j hij, db := alt i k hik, ep := alt j i hij.symm, eL := alt j k hjk, hv := alt k j hjk.symm, sum := hs, ci0 := S.c_pos i, hci := by linarith, hcj := by linarith, hck := by linarith,
    ii := by linarith, ij := by linarith, ik := by linarith, ji := by linarith, jj := by linarith, jk := by linarith, njk1 := (S.face j k hjk).1, H0 := by linarith [he i], H1 := by linarith [he j], H2 := by linarith, Hi1 := (hh i).1, Hj1 := (hh j).1,
    m12 := m12, P12 := le_of_mul_le_mul_right (by linarith) Wj, P21 := by linarith, P10 := le_of_mul_le_mul_right (by linarith) Wj, P01 := le_of_mul_le_mul_right (by linarith) Wj,
    P02 := le_of_mul_le_mul_right (by linarith) Wj, P20 := le_of_mul_le_mul_right (by linarith) Wj, step := fun l l0 l1 g up => ?_, edge := fun a a0 a1 d1 g c1 c2 => ?_, other := ?_, last := fun g up => ?_ }
  · have k := segment_right hp S hh hr hN hik hjk.symm hij xij l0 l1 ?_ g ?_
    · rw [hw, ht, q1] at k
      refine le_of_mul_le_mul_right ?_ Wj
      linarith
    · linarith [mul_nonneg l0 (S.pos i i).le, mul_nonneg nik.le (add_nonneg (sub_nonneg.2 l1) (mul_nonneg l0 (S.pos i k).le)), mul_nonneg (neg_pos.2 nij).le (by linarith [mul_le_of_le_one_left (S.pos i j).le l1] : 0 ≤ 1 - l * q i j)]
    · rw [ht, q1]; linarith [mul_pos up Wj]
  · refine hN (edge_right hp S hh hr hik hjk.symm hij a0 a1 q1 d1 ?_ g ?_ ?_)
    · linarith [mul_pos a0 (neg_pos.2 nij)]
    · rw [ht]; linarith [mul_lt_mul_of_pos_right c1 Wj]
    · rw [ht]; linarith [mul_lt_mul_of_pos_right c2 Wj]
  · by_contra! C
    obtain ⟨c1, c2⟩ := C
    have x0 := S.pos i j
    have D0 : 0 < q i k - q i i * q k k := by linarith
    have K0 := sub_pos.2 m01
    have b1 : n j i * (q i k - q i i * q k k) = q i k * (1 - q k j) - q k k * (1 - q i j) := by linear_combination (-q k k) * f3 + q i k * f4
    have b2 : n k i * (q i j * q j i - q i i * q j j) = q i j * (1 - q j k) - (1 - q i k) * q j j := by linear_combination (-q j j) * f5 + q i j * f6
    have b3 : n k j * (q i j * q j i - q i i * q j j) = q j i * (1 - q i k) - q i i * (1 - q j k) := by linear_combination q j i * f5 - q i i * f6
    have m0 : 0 < w * q i i / q i j := div_pos (mul_pos w0 (S.pos i i)) x0
    have m1 : w * q i i / q i j < n j i := by
      rw [div_lt_iff₀ x0]
      refine lt_of_mul_lt_mul_right (a := q i k - q i i * q k k) ?_ D0.le
      have : n j i * q i j * (q i k - q i i * q k k) = q i j * (n j i * (q i k - q i i * q k k)) := by ring
      rw [this, b1]; exact c1
    have m2 : 0 < n k i - w * q i i / q i j * n k j := by
      refine pos_of_mul_pos_left (b := q i j * (q i j * q j i - q i i * q j j)) ?_ (mul_pos x0 K0).le
      have : (n k i - w * q i i / q i j * n k j) * (q i j * (q i j * q j i - q i i * q j j)) = q i j * (n k i * (q i j * q j i - q i i * q j j)) - w * q i i * (n k j * (q i j * q j i - q i i * q j j)) := by field_simp
      rw [this, b2, b3]; linarith
    obtain ⟨l, l1, l2, l3⟩ := NonpositiveProduct.exists_edge m1 m2
    rw [div_lt_iff₀ x0] at l1
    refine close_right hp S hh hr hN hik.symm hij hjk.symm (a := l) (pos_of_mul_pos_left ((mul_pos w0 (S.pos i i)).trans l1) x0.le) (l2.trans (S.face j i hij.symm).1).le ?_ (fun _ => ?_) (by linarith) ?_ (.inl l2)
    · linarith [mul_pos (pos_of_mul_pos_left ((mul_pos w0 (S.pos i i)).trans l1) x0.le : 0 < l) (S.pos i i)]
    · rw [q1]; linarith [S.pos k j]
    · rw [hw]; linarith [mul_lt_mul_of_pos_right l1 Wj]
  · have k := vertex_right hp S hh hr hN hij.symm hik hjk xjk (by linarith) (by rw [hw, ht]; linarith [mul_pos up Wj])
    rw [hw, ht] at k
    refine le_of_mul_le_mul_right ?_ Wj
    linarith

/-- In the view from `p j` to `A i`, the vertex `A k` is not both higher than `p i` and at least as high as `A i`. The two conditions are written as inequalities for the squared lengths. -/
theorem not_high (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (q1 : q k i = 1) (B : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) (alt : ∀ l m, l ≠ m → 1 ≤ q l l + q l m)
    (U : (1 - q i j) * q k j * ⟪p j, p j⟫ < q i k * q k k * ⟪p k, p k⟫) (V : q i k * (q i k - q k k) * ⟪p k, p k⟫ ≤ q i i * (1 - q i i) * ⟪p i, p i⟫ + (1 - q i j) * (q i j - q k j) * ⟪p j, p j⟫) : False := by
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  obtain ⟨w, hw⟩ : ∃ w, ⟪p i, p i⟫ = w * ⟪p j, p j⟫ := ⟨_, (div_mul_cancel₀ _ Wj.ne').symm⟩
  obtain ⟨t, ht⟩ : ∃ t, ⟪p k, p k⟫ = t * ⟪p j, p j⟫ := ⟨_, (div_mul_cancel₀ _ Wj.ne').symm⟩
  rw [ht] at U
  rw [hw, ht] at V
  exact (data hp S hh hr hN hij hjk hik q1 B alt hw ht).false (lt_of_mul_lt_mul_right (by linarith) Wj.le) (le_of_mul_le_mul_right (by linarith) Wj)

/-- **`A k` is not higher than `p i`** in the view from `p j` to `A i`. Why: Otherwise it is at least as high as `A i`, because of this view. -/
theorem not_up (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (q1 : q k i = 1) (B : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) (alt : ∀ l m, l ≠ m → 1 ≤ q l l + q l m) : q i k * q k k * ⟪p k, p k⟫ ≤ (1 - q i j) * q k j * ⟪p j, p j⟫ := by
  by_contra! U
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  have D := data hp S hh hr hN hij hjk hik q1 B alt (div_mul_cancel₀ _ Wj.ne').symm (div_mul_cancel₀ _ Wj.ne').symm
  have g : 0 ≤ q i i + n i k * q i k + n i j * (q i j - 1) := by
    linarith [mul_pos D.nik_pos D.y0, mul_pos_of_neg_of_neg D.nij_neg (sub_neg.2 D.x1), D.d0]
  refine not_high hp S hh hr hN hij hjk hik q1 B alt U ?_
  have := vertex_right hp S hh hr hN hik hjk.symm hij D.x1 g (by rw [q1]; linarith)
  rw [q1] at this
  linarith

/-- **A coefficient equal to one.** The solid is locally Rupert, for all lengths. -/
theorem isLocallyRupert (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (q1 : q k i = 1) (B : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) (alt : ∀ l m, l ≠ m → 1 ≤ q l l + q l m) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  by_contra hN
  have U := (OneLargeCoefficient.heights hp S hh hr hN hij hjk hik q1.ge B alt (OneLargeCoefficient.guard hp S hh hr hN hij hjk hik q1.ge B alt)).1
  rw [q1, sub_self, mul_zero, zero_mul, add_zero] at U
  exact (not_up hp S hh hr hN hij hjk hik q1 B alt).not_gt U

end Solid

/-! ## The statements -/

section Statements

open MinimalityExtra.LargeCoordinates
open MinimalityExtra.OneLargeCoefficient (equal equal_faces)

theorem _root_.MinimalityExtra.viewCloseToAnEdgeAtACoefficientOneIsLocallyRupert : ViewCloseToAnEdgeAtACoefficientOneIsLocallyRupert := by
  intro p q b c H i j k hp S hH hij hjk hik q1 d1 angle a a0 a1 g0 h0 A v low
  exact edge_view hp (shape_of S) hH hij hjk hik a0 a1 q1 d1 g0 h0 angle rfl (low _ (by simp)) (low _ (by simp [A])) (low _ (by simp [A]))

theorem _root_.MinimalityExtra.aCoefficientOneAtARightAngledTipIsLocallyRupert : ACoefficientOneAtARightAngledTipIsLocallyRupert := by
  intro p q b c H i j k hp S hH hr hij hjk hik q1 B alt
  exact isLocallyRupert hp (shape_of S) hH hr hij hjk hik q1 B alt

/-! ## Examples -/

theorem equal_top (l : Fin 3) : (![8 / 17, 8 / 17, 12 / 17] : Fin 3 → ℝ) l < 1 ∧ ∑ m, (![8 / 17, 8 / 17, 12 / 17] : Fin 3 → ℝ) m * equal l m = 1 := by
  fin_cases l <;> norm_num [equal, Fin.sum_univ_three]

/-- An example for `viewCloseToAnEdgeAtACoefficientOneIsLocallyRupert`: three perpendicular edges of the lengths `1`, `2`, `1`. -/
theorem equal_view {p : Fin 3 → ℝ³} (hp : LinearIndependent ℝ p) (hr : ∀ l m, ⟪p l, p m⟫ = if l = m then (![1, 4, 1] : Fin 3 → ℝ) l else 0) : IsLocallyRupert (tipAndTwoTriangles p equal) := by
  refine viewCloseToAnEdgeAtACoefficientOneIsLocallyRupert p equal _ _ _ 0 2 1 hp equal_faces equal_top (by decide) (by decide) (by decide) ?_ ?_ ?_ 1 one_pos le_rfl ?_ ?_ fun X hX => ?_
  · norm_num [equal]
  · norm_num [equal]
  · norm_num [hr]
  · norm_num
  · norm_num
  · rcases hX with rfl | rfl | rfl <;> simp only [Fin.sum_univ_three, one_smul, inner_sub_left, inner_add_right, real_inner_smul_right, hr] <;> norm_num [equal]

/-- An example for `aCoefficientOneAtARightAngledTipIsLocallyRupert`: With right angles at the tip, the solid for the matrix `equal` is locally Rupert for all lengths of the three edges. -/
theorem equal_isLocallyRupert {p : Fin 3 → ℝ³} (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) : IsLocallyRupert (tipAndTwoTriangles p equal) := by
  refine aCoefficientOneAtARightAngledTipIsLocallyRupert p equal _ _ _ 0 1 2 hp equal_faces equal_top hr (by decide) (by decide) (by decide) (by norm_num [equal]) (fun l m h h' => ?_) fun l m h => ?_
  · fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | (norm_num [equal]; done) | (norm_num at h')
  · fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | norm_num [equal]

end Statements

end MinimalityExtra.CoefficientEqualOne
