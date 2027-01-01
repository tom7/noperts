module

public import MinimalityExtra.LargeCycle
public import MinimalityExtra.LinearMotion
public import MinimalityExtra.CappedOctahedron.Statements3

/-!
# A motion at a view with the tip as a corner

The setting is that of `MinimalityExtra.LargeCycle`: the solid is `tipAndTwoTriangles p q`, with right angles at the tip. The view is close to `l • p j - p k`, and the outline is the tip, `p i`, `A k`, `A i`, `p j`. The heights can have two peaks. One motion shows that the solid is locally Rupert.

- `between_sides`: the outline.
- `exists_shift`, `exists_motion`: the numbers of the motion. `turn_one`, `turn_two`: two corners of the outline, as inequalities for the coefficients.
- `Moves`, `near`, `model_motion`: the ten tests, for small tilts of the view.
- `motion`: the result for all orders of the indices. `motion_ratio`: a lower bound for the ratio of two lengths, if the solid is not locally Rupert.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.LargeCycle

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry

variable {x : Fin 7 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³} {p : Fin 3 → ℝ³} {u v m : ℝ³} {c h : Fin 3 → ℝ} {i j k : Fin 3}

/-! ## The outline -/

/-- The outline is `x 6`, `x 0`, `x 4`, `x 3`, `x 2`, and no face is edge-on. -/
theorem between_sides (M : Model x q n c h t f g m) {e s : ℝ} (e0 : 0 < e) (s0 : 0 < s) (s1 : s < 1) (c1 : c 0 < 1) (c2 : c 1 < 1) (hn : e * n 0 0 - n 0 1 + s * n 0 2 < 0) (hg : 0 < e * n 2 0 - n 2 1 + s)
    (hH : e * h 0 - h 1 + s * h 2 < 0) (hu : u = e • (x 0 - x 6) + (-1 : ℝ) • (x 1 - x 6) + s • (x 2 - x 6)) :
    Side x u 0 6 0 ∧ Side x u 0 0 4 ∧ Side x u 0 4 3 ∧ Side x u 0 3 2 ∧ Side x u 0 2 6 := by
  obtain ⟨H, S, hD, hm, -, gn, ⟨f0, f1, -⟩, m0, m1, m2⟩ := M
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := H.next
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩, t5, t6⟩ := H.tip
  have i0 : 1 < 1 / c 0 := by rw [lt_div_iff₀ (S.c_pos 0)]; linarith
  have i1 : 1 < 1 / c 1 := by rw [lt_div_iff₀ (S.c_pos 1)]; linarith
  have hu' : ∀ N : ℝ³, ⟪N, u⟫ = e * ⟪N, x 0 - x 6⟫ - ⟪N, x 1 - x 6⟫ + s * ⟪N, x 2 - x 6⟫ := fun N => by
    rw [hu, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]; ring
  have T0 : ⟪t 0, u⟫ < 0 := by rw [hu', H.nt0, t1, t2]; linarith
  have T1 : 0 < ⟪t 1, u⟫ := by rw [hu', H.nt1, t3, t4]; linarith
  have T2 : ⟪t 2, u⟫ < 0 := by rw [hu', H.nt2, t5, t6]; linarith
  have F0 : ⟪f 0, u⟫ < 0 := by rw [hu', a1, H.nf0, f0]; linarith [mul_pos e0 (sub_pos.2 i0)]
  have F1 : 0 < ⟪f 1, u⟫ := by rw [hu', H.nf1, a2, f1]; linarith
  have G0 : ⟪g 0, u⟫ < 0 := by rw [hu', (gn 0).1, (gn 0).2.1, (gn 0).2.2]; exact hn
  have G2 : 0 < ⟪g 2, u⟫ := by rw [hu', (gn 2).1, (gn 2).2.1, (gn 2).2.2, S.one]; linarith
  have M0 : ⟪m, u⟫ < 0 := by rw [hu', m0, m1, m2]; exact hH
  obtain ⟨-, -, m32, -, -, -, -, m26⟩ := H.sides hD u 0
  obtain ⟨-, -, -, -, -, m40, -⟩ := H.sides hD (-u) (-0)
  obtain ⟨-, -, -, m60⟩ := H.sides' hD u 0
  obtain ⟨-, -, -, m43⟩ := H.top_sides hD hm u 0
  exact ⟨m60 (.inl T1) (.inl T2), side_rev (m40 (.inl (by rw [inner_neg_right]; linarith)) (.inl (by rw [inner_neg_right]; linarith))), m43 (.inl G2) (.inl M0), m32 (.inl G2) (.inl F0), m26 (.inl T1) (.inl T0)⟩

/-- All other vertices are on the inner side of a side of the outline. -/
theorem strict_side {a b : Fin 7} (s : Side x u 0 a b) : IsStrictSide (univ.image x) (x a) (x b) u := by
  intro y hy y1 y2
  obtain ⟨j, -, rfl⟩ := mem_image.1 hy
  have := turn_pos s (k := j) (fun h => y1 (by rw [h])) fun h => y2 (by rw [h])
  refine this.trans_eq ?_
  simp only [det3, PiLp.sub_apply]; ring

/-! ## The numbers of the motion -/

/-- A continuous function that is positive at zero. -/
theorem near {φ : ℝ → ℝ} (hφ : Continuous φ) (h : 0 < φ 0) : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < φ e :=
  nhdsWithin_le_nhds ((hφ.tendsto 0).eventually (lt_mem_nhds h))

/-- The shift `B`. `M` and `B₀` are two differences of heights, and `X / N` compares two slopes. -/
theorem exists_shift {M B₀ c' X N : ℝ} (M0 : 0 < M) (N0 : 0 < N) (hc : c' ≤ 1) (hB : c' * M < B₀) (hX : c' = 1 ∨ X ≤ c' * N) : ∃ B, 0 < B ∧ B < M ∧ 0 < B₀ - B - (M - B) / N * X := by
  rcases hX with rfl | hX
  · have k : Continuous fun e : ℝ => B₀ - (M - e) - (M - (M - e)) / N * X := by fun_prop
    obtain ⟨e, h1, h2, h3⟩ := ((near k (by simp only [sub_zero, sub_self, zero_div, zero_mul]; linarith)).and ((near_pos (-1) M0).and self_mem_nhdsWithin)).exists
    have h3 : 0 < e := h3
    exact ⟨M - e, by linarith, by linarith, h1⟩
  · obtain ⟨B, h1, h2, h3⟩ := ((near_pos (-(1 - c')) (sub_pos.2 hB)).and ((near_pos (-1) M0).and self_mem_nhdsWithin)).exists
    have h3 : 0 < B := h3
    have h4 : 0 ≤ (M - B) / N := (div_pos (by linarith) N0).le
    have h5 := mul_le_mul_of_nonneg_left hX h4
    have h6 : (M - B) / N * (c' * N) = c' * (M - B) := by field_simp
    exact ⟨B, h3, by linarith, by linarith⟩

/-- **The shift and the rotation.** `K` and `Y` are the heights of two corners on the screen, and `a` is the speed of the rotation. The last four inequalities say that the ends of two sides move to the inner side. -/
theorem exists_motion {d r K Y h' y' M B₀ c' z : ℝ} (d0 : 0 < d) (r1 : 1 < r) (K0 : 0 < K) (h0 : 0 < h') (y0 : 0 < y') (z0 : 0 < z) (M0 : 0 < M) (hc : c' ≤ 1) (hB : c' * M < B₀) (hd : d ≤ c' * r) (hY : c' = 1 ∨ (r - 1) * y' * (Y - 1) ≤ c' * (d * h' * K))
    (t1 : 0 < (r - 1) * Y - K * (d - 1)) (t2 : 0 < (Y - 1) * r + d - d * K) :
    ∃ B a, 0 < B ∧ B < M ∧ 0 < a ∧ 0 < (r - 1) * (B - M + z * a * r) + K * (a * h') ∧ 0 < (d - r) * (B - M + z * a * r) + (Y - K) * (a * h') ∧ 0 < (d - r) * (B - B₀ + z * a * d) + (Y - K) * (a * y') ∧
      0 < -d * (B - B₀ + z * a * d) - (Y - 1) * (a * y') := by
  have R0 := sub_pos.2 r1
  have r0 : 0 < r := by linarith
  have N0 : 0 < K * h' + z * r * (r - 1) := by positivity
  have dr : d ≤ r := hd.trans (mul_le_of_le_one_left r0.le hc)
  obtain ⟨B, b0, b1, b2⟩ := exists_shift (X := (r - 1) * (z * d + y' * (Y - 1) / d)) M0 N0 hc hB (by
    refine hY.imp id fun hY => ?_
    have e1 : (r - 1) * (y' * (Y - 1) / d) ≤ c' * (h' * K) := by
      rw [show (r - 1) * (y' * (Y - 1) / d) = (r - 1) * y' * (Y - 1) / d by ring, div_le_iff₀ d0]; linarith
    have e2 := mul_le_mul_of_nonneg_left hd (mul_pos z0 R0).le
    linarith)
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 = (r - 1) * (M - B) / (K * h' + z * r * (r - 1)) := ⟨_, rfl⟩
  have a1 : a0 * (K * h' + z * r * (r - 1)) = (r - 1) * (M - B) := by rw [ha0]; exact div_mul_cancel₀ _ N0.ne'
  have a2 : 0 < a0 := by rw [ha0]; exact div_pos (mul_pos R0 (sub_pos.2 b1)) N0
  have k1 : 0 < (d - r) * (B - M + z * a0 * r) + (Y - K) * (a0 * h') := by
    refine pos_of_mul_pos_right (a := r - 1) ?_ R0.le
    have : (r - 1) * ((d - r) * (B - M + z * a0 * r) + (Y - K) * (a0 * h')) = a0 * h' * ((r - 1) * Y - K * (d - 1)) := by linear_combination (d - r) * a1
    rw [this]; exact mul_pos (mul_pos a2 h0) t1
  have k2 : 0 < -d * (B - B₀ + z * a0 * d) - (Y - 1) * (a0 * y') := by
    have : -d * (B - B₀ + z * a0 * d) - (Y - 1) * (a0 * y') = d * (B₀ - B - (M - B) / (K * h' + z * r * (r - 1)) * ((r - 1) * (z * d + y' * (Y - 1) / d))) := by
      rw [show (M - B) / (K * h' + z * r * (r - 1)) * ((r - 1) * (z * d + y' * (Y - 1) / d)) = a0 * (z * d + y' * (Y - 1) / d) by rw [ha0]; ring]
      field_simp; ring
    rw [this]; exact mul_pos d0 b2
  have c1 : Continuous fun e : ℝ => (d - r) * (B - M + z * (a0 + e) * r) + (Y - K) * ((a0 + e) * h') := by fun_prop
  have c2 : Continuous fun e : ℝ => -d * (B - B₀ + z * (a0 + e) * d) - (Y - 1) * ((a0 + e) * y') := by fun_prop
  obtain ⟨e, h1, h2, e0⟩ := ((near c1 (by simpa only [add_zero] using k1)).and ((near c2 (by simpa only [add_zero] using k2)).and self_mem_nhdsWithin)).exists
  have e0 : 0 < e := e0
  have a3 := add_pos a2 e0
  refine ⟨B, a0 + e, b0, b1, a3, ?_, h1, ?_, h2⟩
  · have := mul_pos e0 N0
    linarith
  · refine pos_of_mul_pos_right (a := d) ?_ d0.le
    have k3 := mul_nonneg (sub_nonneg.2 dr) h2.le
    have k4 := mul_pos (mul_pos a3 y0) t2
    linarith

/-- The corner `p i` of the outline is convex. -/
theorem turn_one {a b g l d x y r s h : ℝ} (g1 : 1 < g) (l0 : 0 < l) (s0 : 0 < s) (h0 : 0 < h) (hN : l * b < a) (e1 : r + a * h + b * s = 1) (e2 : g * h = r + s + h - 1) (less : d + x + y - 1 < g * y) (below : d + a * y + b * x < 1) :
    0 < (r - 1) * (x + l * y) - (s + l * h) * (d - 1) := by
  have k : 0 < (a - l * b - 1 + l + g) * ((r - 1) * (x + l * y) - (s + l * h) * (d - 1)) := by
    have e : (a - l * b - 1 + l + g) * ((r - 1) * (x + l * y) - (s + l * h) * (d - 1)) = (s + l * h) * ((a - l * b) * (g * y - (d + x + y - 1)) + (1 - l - g) * (d + a * y + b * x - 1)) := by
      linear_combination -((a - l * b) * (x + l * y)) * e2 - (1 - l - g) * (x + l * y) * e1
    rw [e]
    have k1 := mul_pos (sub_pos.2 hN) (sub_pos.2 less)
    have k2 := mul_pos (show 0 < l + g - 1 by linarith) (sub_pos.2 below)
    exact mul_pos (by positivity) (by linarith)
  exact pos_of_mul_pos_right k (by linarith)

/-- The corner `A i` of the outline is convex. -/
theorem turn_two {a b g l d x y r s h : ℝ} (l1 : l ≤ 1) (d0 : 0 < d) (hN : b < l) (e1 : a * d + b * y + x = 1) (e2 : a * r + b * h + s = 1) (e3 : g * d = d + x + y - 1) (less : r + s + h - 1 < g * r) :
    0 < (x + l * y - 1) * r + d - d * (s + l * h) := by
  have k : 0 < (1 - b) * ((x + l * y - 1) * r + d - d * (s + l * h)) := by
    have e : (1 - b) * ((x + l * y - 1) * r + d - d * (s + l * h)) = (l - b) * (g * r - (r + s + h - 1)) * d := by
      linear_combination -(1 - l) * d * e2 + (1 - l) * r * e1 + (b - l) * r * e3
    rw [e]; exact mul_pos (mul_pos (sub_pos.2 hN) (sub_pos.2 less)) d0
  exact pos_of_mul_pos_right k (by linarith)

/-! ## The motion -/

/-- A determinant on the screen. The view is `e • P - Q + s • R`. -/
theorem det_view (P Q R : ℝ³) (e s a0 a1 a2 b0 b1 b2 : ℝ) : det3 (a0 • P + a1 • Q + a2 • R) (b0 • P + b1 • Q + b2 • R) (e • P + (-1 : ℝ) • Q + s • R) =
    ((a0 + e * a1) * (b2 + s * b1) - (a2 + s * a1) * (b0 + e * b1)) * det3 P Q R := by
  rw [det_lin]; ring

/-- **The motion**, for a model. -/
theorem model_motion (M : Model x q n c h t f g m) (h01 : ⟪x 0 - x 6, x 1 - x 6⟫ = 0) (h02 : ⟪x 0 - x 6, x 2 - x 6⟫ = 0) (h12 : ⟪x 1 - x 6, x 2 - x 6⟫ = 0) (c1 : c 0 < 1) (c2 : c 1 < 1) {l c' : ℝ} (l0 : 0 < l) (l1 : l ≤ 1)
    (r1 : 1 < q 1 0) (p1 : q 2 0 ≤ 1) (s1 : q 1 2 ≤ 1) (hg : n 2 1 < l) (hH : l * h 2 ≤ h 1) (h2 : ∑ l, h l * q 2 l = 1) (h0 : h 0 < 1) (hc : c' ≤ 1) (hd : q 0 0 ≤ c' * q 1 0)
    (hY : c' = 1 ∨ (q 1 0 - 1) * q 0 1 * (q 0 2 + l * q 0 1 - 1) ≤ c' * (q 0 0 * q 1 1 * (q 1 2 + l * q 1 1))) (hM : q 1 1 * ⟪x 1 - x 6, x 1 - x 6⟫ < l * q 1 2 * ⟪x 2 - x 6, x 2 - x 6⟫)
    (hB : c' * (l * q 1 2 * ⟪x 2 - x 6, x 2 - x 6⟫ - q 1 1 * ⟪x 1 - x 6, x 1 - x 6⟫) < l * q 0 2 * ⟪x 2 - x 6, x 2 - x 6⟫ - q 0 1 * ⟪x 1 - x 6, x 1 - x 6⟫) : IsLocallyRupert (univ.image x) := by
  have S := M.shape
  have hD := M.det
  have H := M.solid
  obtain ⟨P, hP⟩ : ∃ P, P = x 0 - x 6 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = x 1 - x 6 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = x 2 - x 6 := ⟨_, rfl⟩
  have a3 := H.a0
  have a4 := H.a1
  simp only [← hP, ← hQ, ← hR] at h01 h02 h12 hD hM hB a3 a4
  have ne : ∀ {y : ℝ³}, (y = P ∨ y = Q ∨ y = R) → 0 < ⟪y, y⟫ := fun {y} hy => real_inner_self_pos.2 fun h0 => by
    rcases hy with rfl | rfl | rfl <;> rw [h0] at hD <;> simp [det3] at hD
  have W0 := ne (.inl rfl)
  have W1 := ne (.inr (.inl rfl))
  have W2 := ne (.inr (.inr rfl))
  obtain ⟨w0, e0⟩ : ∃ w, w = ⟪P, P⟫ := ⟨_, rfl⟩
  obtain ⟨w1, e1⟩ : ∃ w, w = ⟪Q, Q⟫ := ⟨_, rfl⟩
  obtain ⟨w2, e2⟩ : ∃ w, w = ⟪R, R⟫ := ⟨_, rfl⟩
  rw [← e0] at W0
  rw [← e1] at W1 hM hB
  rw [← e2] at W2 hM hB
  obtain ⟨n1, n2⟩ := face_signs S (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) p1 r1
  -- the faces
  have f1 := (S.face 0 1 (by decide)).2
  have f2 := S.below 0
  have f3 := (S.face 2 0 (by decide)).2
  have f4 := (S.face 2 1 (by decide)).2
  have o1 := S.off 1 0 (by decide)
  have o2 := S.off 0 1 (by decide)
  have d1 := S.diag 1
  have d0 := S.diag 0
  have C0 := S.c_pos 0
  have C1 := S.c_pos 1
  have ps := S.pos
  have one := S.one
  simp only [Fin.sum_univ_three, one, one_mul] at f1 f2 f3 f4 o1 o2 d0 d1 h2
  have t1 := turn_one (g := 1 / c 1) (a := n 0 1) (b := n 0 2) (d := q 0 0) (x := q 0 2) (y := q 0 1) (r := q 1 0) (s := q 1 2) (h := q 1 1) (by rw [lt_div_iff₀ C1]; linarith) l0 (ps 1 2) (ps 1 1) ((mul_neg_of_pos_of_neg l0 n1).trans n2) f1
    (by field_simp; linarith) (by rw [one_div_mul_eq_div, lt_div_iff₀ C1]; linarith) (by linarith)
  have t2 := turn_two (g := 1 / c 0) (a := n 2 0) (b := n 2 1) (d := q 0 0) (x := q 0 2) (y := q 0 1) (r := q 1 0) (s := q 1 2) (h := q 1 1) l1 (ps 0 0) hg (by linarith) (by linarith) (by field_simp; linarith)
    (by rw [one_div_mul_eq_div, lt_div_iff₀ C0]; linarith)
  -- the tilt
  obtain ⟨μ, μ0, hμ⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < -(e * h 0 - h 1 + (l - μ * e) * h 2) := by
    rcases hH.lt_or_eq with e | e
    · exact ⟨1, one_pos, near (φ := fun e => -(e * h 0 - h 1 + (l - 1 * e) * h 2)) (by fun_prop) (by simp only [zero_mul, mul_zero, sub_zero]; linarith)⟩
    · have h3 : 0 < h 2 := by
        rw [← e] at h2
        have k1 := mul_lt_mul_of_pos_right h0 (ps 2 0)
        refine pos_of_mul_pos_left (b := l * q 2 1 + q 2 2) ?_ (add_pos (mul_pos l0 (ps 2 1)) (ps 2 2)).le
        linarith
      refine ⟨|h 0| / h 2 + 1, by positivity, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s s0
      have k1 : (|h 0| / h 2 + 1) * h 2 = |h 0| + h 2 := by field_simp
      have k2 : -(s * h 0 - h 1 + (l - (|h 0| / h 2 + 1) * s) * h 2) = s * (|h 0| - h 0 + h 2) := by linear_combination s * k1 - e
      rw [k2]; exact mul_pos s0 (by linarith [le_abs_self (h 0)])
  -- the numbers of the motion
  obtain ⟨T, hT⟩ : ∃ T, T = w1 / w2 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = w0 / w1 := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; exact div_pos W0 W1
  have T0 : 0 < T := by rw [hT]; exact div_pos W1 W2
  have eT : T * w2 = w1 := by rw [hT]; field_simp
  have M0 : 0 < l * q 1 2 - T * q 1 1 := by
    refine pos_of_mul_pos_left (b := w2) ?_ W2.le
    rw [show (l * q 1 2 - T * q 1 1) * w2 = l * q 1 2 * w2 - q 1 1 * w1 by rw [← eT]; ring]; linarith
  have B1 : c' * (l * q 1 2 - T * q 1 1) < l * q 0 2 - T * q 0 1 := by
    refine lt_of_mul_lt_mul_right (a := w2) ?_ W2.le
    rw [← eT] at hB; linarith
  obtain ⟨B, a, b0, b1, a0, k1, k2, k3, k4⟩ := exists_motion (z := l * ρ) (K := q 1 2 + l * q 1 1) (Y := q 0 2 + l * q 0 1) (ps 0 0) r1 (add_pos (ps 1 2) (mul_pos l0 (ps 1 1))) (ps 1 1) (ps 0 1) (mul_pos l0 ρ0) M0 hc B1 hd hY t1 t2
  have b2 : B < l := by
    have := mul_le_mul_of_nonneg_left s1 l0.le
    linarith [mul_pos T0 (ps 1 1)]
  -- the ten tests for small tilts
  have c5 : Continuous fun e : ℝ => (q 1 0 + e * q 1 1 - 1) * (B + (l - μ * e) * (a * ρ)) - (q 1 2 + (l - μ * e) * q 1 1) * (2 * e + e * (a * ρ)) := by fun_prop
  have c6 : Continuous fun e : ℝ => (q 1 0 + e * q 1 1 - 1) * (B + T * q 1 1 + (l - μ * e) * (a * ρ * q 1 0 - q 1 2)) - (q 1 2 + (l - μ * e) * q 1 1) * (2 * e - a * q 1 1 + e * (a * ρ * q 1 0 - q 1 2)) := by fun_prop
  have c7 : Continuous fun e : ℝ => (q 0 0 + e * q 0 1 - (q 1 0 + e * q 1 1)) * (B + T * q 1 1 + (l - μ * e) * (a * ρ * q 1 0 - q 1 2)) -
      (q 0 2 + (l - μ * e) * q 0 1 - (q 1 2 + (l - μ * e) * q 1 1)) * (2 * e - a * q 1 1 + e * (a * ρ * q 1 0 - q 1 2)) := by fun_prop
  have c8 : Continuous fun e : ℝ => (q 0 0 + e * q 0 1 - (q 1 0 + e * q 1 1)) * (B + T * q 0 1 + (l - μ * e) * (a * ρ * q 0 0 - q 0 2)) -
      (q 0 2 + (l - μ * e) * q 0 1 - (q 1 2 + (l - μ * e) * q 1 1)) * (2 * e - a * q 0 1 + e * (a * ρ * q 0 0 - q 0 2)) := by fun_prop
  have c9 : Continuous fun e : ℝ => -(q 0 0 + e * q 0 1) * (B + T * q 0 1 + (l - μ * e) * (a * ρ * q 0 0 - q 0 2)) - (1 - (q 0 2 + (l - μ * e) * q 0 1)) * (2 * e - a * q 0 1 + e * (a * ρ * q 0 0 - q 0 2)) := by fun_prop
  have c10 : Continuous fun e : ℝ => -(q 0 0 + e * q 0 1) * (B - (l - μ * e)) - (1 - (q 0 2 + (l - μ * e) * q 0 1)) * e := by fun_prop
  have z5 := near c5 (by simp only [zero_mul, mul_zero, sub_zero, add_zero]; have := mul_pos (sub_pos.2 r1) (add_pos b0 (mul_pos l0 (mul_pos a0 ρ0))); linarith)
  have z6 := near c6 (by simp only [zero_mul, mul_zero, sub_zero, add_zero]; linarith)
  have z7 := near c7 (by simp only [zero_mul, mul_zero, sub_zero, add_zero]; linarith)
  have z8 := near c8 (by simp only [zero_mul, mul_zero, sub_zero, add_zero]; linarith)
  have z9 := near c9 (by simp only [zero_mul, mul_zero, sub_zero, add_zero]; linarith)
  have z10 := near c10 (by simp only [zero_mul, mul_zero, sub_zero, add_zero]; linarith [mul_pos (ps 0 0) (sub_pos.2 b2)])
  have y1 := near (φ := fun e : ℝ => -(e * n 0 0 - n 0 1 + (l - μ * e) * n 0 2)) (by fun_prop) (by simp only [zero_mul, mul_zero, sub_zero]; linarith [mul_neg_of_pos_of_neg l0 n1])
  have y2 := near (φ := fun e : ℝ => e * n 2 0 - n 2 1 + (l - μ * e)) (by fun_prop) (by simp only [zero_mul, mul_zero, sub_zero]; linarith)
  obtain ⟨e, ep, s0, h1', h2', h3', v5, v6, v7, v8, v9, v10⟩ := (Filter.Eventually.and (show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin) ((near_pos (-μ) l0).and (y1.and (y2.and (hμ.and (z5.and (z6.and (z7.and (z8.and (z9.and z10)))))))))).exists
  obtain ⟨s, hs⟩ : ∃ s, s = l - μ * e := ⟨_, rfl⟩
  rw [← hs] at h1' h2' h3' v5 v6 v7 v8 v9 v10
  have s0 : 0 < s := by rw [hs]; linarith
  have s2 : s < 1 := by rw [hs]; linarith [mul_pos μ0 ep]
  obtain ⟨u, hu⟩ : ∃ u, u = e • P + (-1 : ℝ) • Q + s • R := ⟨_, rfl⟩
  obtain ⟨o60, o04, o43, o32, o26⟩ := between_sides (u := u) M ep s0 s2 c1 c2 (by linarith) h2' (by linarith) (by rw [← hP, ← hQ, ← hR]; exact hu)
  -- the velocity
  obtain ⟨ω, hω⟩ : ∃ ω, ω = (1 / w2) • cross Q R + (0 : ℝ) • cross R P + (a / w1) • cross P Q := ⟨_, rfl⟩
  have vel : ∀ (j : Fin 7) (I K J : ℝ), x j - x 6 = I • P + K • Q + J • R → cross ω (x j) + ((2 * e) • P + B • R - cross ω (x 6)) = (2 * e - a * K) • P + (a * ρ * I - J) • Q + (B + T * K) • R := fun j I K J hj => by
    have k := Minimality.LinearMotion.velocity P Q R (x j) (x 6) ((2 * e) • P + B • R) (1 / w2) 0 (a / w1)
    rw [← hω] at k
    have i1 : ⟪P, x j - x 6⟫ = I * w0 := by rw [hj, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, h01, h02, e0]; ring
    have i2 : ⟪Q, x j - x 6⟫ = K * w1 := by rw [hj, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm, h01, h12, e1]; ring
    have i3 : ⟪R, x j - x 6⟫ = J * w2 := by rw [hj, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm, h02, real_inner_comm, h12, e2]; ring
    rw [i1, i2, i3] at k
    refine k.trans ?_
    have j1 : a / w1 * (K * w1) = a * K := by field_simp
    have j2 : a / w1 * (I * w0) = a * ρ * I := by rw [hρ]; ring
    have j3 : 1 / w2 * (J * w2) = J := by field_simp
    have j4 : 1 / w2 * (K * w1) = T * K := by rw [hT]; ring
    rw [j1, j2, j3, j4]; module
  have x6 : x 6 - x 6 = (0 : ℝ) • P + (0 : ℝ) • Q + (0 : ℝ) • R := by module
  have x0 : x 0 - x 6 = (1 : ℝ) • P + (0 : ℝ) • Q + (0 : ℝ) • R := by rw [← hP]; module
  have x2 : x 2 - x 6 = (0 : ℝ) • P + (0 : ℝ) • Q + (1 : ℝ) • R := by rw [← hR]; module
  -- one end of one side
  have test : ∀ (i i' j : Fin 7) (I K J I' K' J' I₀ K₀ J₀ z : ℝ), x i - x 6 = I • P + K • Q + J • R → x i' - x 6 = I' • P + K' • Q + J' • R → x j - x 6 = I₀ • P + K₀ • Q + J₀ • R → 0 < z →
      z = ((I' - I) + e * (K' - K)) * ((B + T * K₀) + s * (a * ρ * I₀ - J₀)) - ((J' - J) + s * (K' - K)) * ((2 * e - a * K₀) + e * (a * ρ * I₀ - J₀)) →
      0 < det3 (x i' - x i) (cross ω (x j) + ((2 * e) • P + B • R - cross ω (x 6))) u := fun i i' j I K J I' K' J' I₀ K₀ J₀ z h1 h2 h3 z0 hz => by
    have k : x i' - x i = (I' - I) • P + (K' - K) • Q + (J' - J) • R := by rw [show x i' - x i = (x i' - x 6) - (x i - x 6) by abel, h1, h2]; module
    rw [vel j _ _ _ h3, k, hu, det_view, ← hz]; exact mul_pos z0 hD
  have mem : ∀ j, x j ∈ univ.image x := fun j => mem_image_of_mem x (mem_univ _)
  have hu0 : u ≠ 0 := fun h => by
    have := turn_pos o60 (k := 4) (by decide) (by decide)
    rw [h] at this; simp [det3] at this
  refine SidePlanes.isLocallyRupert_of_freeAt hu0 ?_
  refine SlidingSides.freeAt_of_outline (k := 5) (r := fun i : ZMod 5 => x ((![6, 0, 4, 3, 2] : Fin 5 → Fin 7) i)) (ω := ω) (τ := (2 * e) • P + B • R - cross ω (x 6)) (fun i => mem _) (fun i => ?_) (i := 0) (j := 1)
    (turn_pos o60 (k := 4) (by decide) (by decide)).ne' fun i => ?_
  · fin_cases i
    exacts [strict_side o60, strict_side o04, strict_side o43, strict_side o32, strict_side o26]
  · fin_cases i
    · exact ⟨test 6 0 6 _ _ _ _ _ _ _ _ _ _ x6 x0 x6 b0 (by ring), test 6 0 0 _ _ _ _ _ _ _ _ _ _ x6 x0 x0 (add_pos b0 (mul_pos s0 (mul_pos a0 ρ0))) (by ring)⟩
    · exact ⟨test 0 4 0 _ _ _ _ _ _ _ _ _ _ x0 a4 x0 v5 (by ring), test 0 4 4 _ _ _ _ _ _ _ _ _ _ x0 a4 a4 v6 (by ring)⟩
    · exact ⟨test 4 3 4 _ _ _ _ _ _ _ _ _ _ a4 a3 a4 v7 (by ring), test 4 3 3 _ _ _ _ _ _ _ _ _ _ a4 a3 a3 v8 (by ring)⟩
    · exact ⟨test 3 2 3 _ _ _ _ _ _ _ _ _ _ a3 x2 a3 v9 (by ring), test 3 2 2 _ _ _ _ _ _ _ _ _ _ a3 x2 x2 v10 (by ring)⟩
    · exact ⟨test 2 6 2 _ _ _ _ _ _ _ _ _ _ x2 x6 x2 ep (by ring), test 2 6 6 _ _ _ _ _ _ _ _ _ _ x2 x6 x6 (mul_pos two_pos ep) (by ring)⟩

/-- **The motion**, for all orders of the indices. `W l = ⟪p l, p l⟫` are the squares of the lengths. -/
theorem motion (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {l c' : ℝ} (l0 : 0 < l) (l1 : l ≤ 1)
    (r1 : 1 < q k i) (p1 : q j i ≤ 1) (s1 : q k j ≤ 1) (hg : n j k < l) (hH : l * h j ≤ h k) (hc : c' ≤ 1) (hd : q i i ≤ c' * q k i) (hY : c' = 1 ∨ (q k i - 1) * q i k * (q i j + l * q i k - 1) ≤ c' * (q i i * q k k * (q k j + l * q k k)))
    (hM : q k k * ⟪p k, p k⟫ < l * q k j * ⟪p j, p j⟫) (hB : c' * (l * q k j * ⟪p j, p j⟫ - q k k * ⟪p k, p k⟫) < l * q i j * ⟪p j, p j⟫ - q i k * ⟪p k, p k⟫) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  by_contra hN
  have hs := sum_le hp S hij hjk hik fun h => hN h.self
  have ci := S.c_pos i
  have cj := S.c_pos j
  have ck := S.c_pos k
  obtain ⟨π, σ, x, t, f, g, ⟨rfl, rfl, rfl⟩, hσ, N, ⟨x0, x1, x2⟩, -, -, ho, hM'⟩ := frame hp S hik hjk.symm hij
  obtain ⟨m, M⟩ := hM' h hh
  refine hN (ho (model_motion M (l := l) (c' := c') ?_ ?_ ?_ (by change c (π 0) < 1; linarith) (by change c (π 1) < 1; linarith) l0 l1 r1 p1 s1 hg hH ?_ (hh _).1 hc hd hY ?_ ?_))
  · rw [x0, x1, scale_inner hσ]; exact hr _ _ hik
  · rw [x0, x2, scale_inner hσ]; exact hr _ _ hij
  · rw [x1, x2, scale_inner hσ]; exact hr _ _ hjk.symm
  · rw [← (hh (π 2)).2]; exact Equiv.sum_comp π fun l => h l * q (π 2) l
  · rw [x1, x2, scale_inner hσ, scale_inner hσ]; exact hM
  · rw [x1, x2, scale_inner hσ, scale_inner hσ]; exact hB

/-- **A lower bound for a ratio of lengths.** If the solid is not locally Rupert, then `L * W j ≤ W k`. The number `L` depends only on the coefficients. -/
theorem motion_ratio (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {l c' L : ℝ} (l0 : 0 < l) (l1 : l ≤ 1) (r1 : 1 < q k i) (p1 : q j i ≤ 1) (s1 : q k j ≤ 1) (hg : n j k < l) (hH : l * h j ≤ h k) (hc : c' ≤ 1) (hd : q i i ≤ c' * q k i)
    (hY : c' = 1 ∨ (q k i - 1) * q i k * (q i j + l * q i k - 1) ≤ c' * (q i i * q k k * (q k j + l * q k k))) (hx : c' * q k j < q i j) (L1 : L * q k k ≤ l * q k j) (L2 : L * (q i k - c' * q k k) ≤ l * (q i j - c' * q k j)) :
    L * ⟪p j, p j⟫ ≤ ⟪p k, p k⟫ := by
  by_contra! C
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  have Wk : 0 < ⟪p k, p k⟫ := real_inner_self_pos.2 (hp.ne_zero k)
  have k1 := mul_lt_mul_of_pos_left C (S.pos k k)
  have k2 := mul_le_mul_of_nonneg_right L1 Wj.le
  have k3 := mul_le_mul_of_nonneg_right L2 Wj.le
  have k4 := mul_pos (mul_pos l0 (sub_pos.2 hx)) Wj
  refine hN (motion hp S hh hr hij hjk hik l0 l1 r1 p1 s1 hg hH hc hd hY (by linarith) ?_)
  rcases le_or_gt (q i k - c' * q k k) 0 with Z | Z
  · have := mul_nonneg (neg_nonneg.2 Z) Wk.le
    linarith
  · have := mul_lt_mul_of_pos_left C Z
    linarith

/-! ## The statement -/

theorem _root_.MinimalityExtra.tipAsACornerWithAMotionLocally : TipAsACornerWithAMotionLocally := by
  intro p q b c H i j k s t hp S hH hr hij hjk hik s0 s1 t1 r1 p1 q1 hb hk hd hY hM hB
  exact motion hp (shape_of S) hH hr hij hjk hik s0 s1 r1 p1 q1 hb hk t1 hd hY hM hB

/-- An example for `tipAsACornerWithAMotionLocally`, with `s = 1` and `t = 1 / 3`. -/
theorem closeRows_motion (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (short : ⟪p 2, p 2⟫ < 2 * ⟪p 1, p 1⟫) : IsLocallyRupert (tipAndTwoTriangles p closeRows) := by
  have W1 : 0 < ⟪p 1, p 1⟫ := real_inner_self_pos.2 (hp.ne_zero 1)
  have top : ∀ l : Fin 3, (![0, 2 / 3, 2 / 3] : Fin 3 → ℝ) l < 1 ∧ ∑ m, (![0, 2 / 3, 2 / 3] : Fin 3 → ℝ) m * closeRows l m = 1 := fun l => by
    fin_cases l <;> norm_num [closeRows, Fin.sum_univ_three]
  refine tipAsACornerWithAMotionLocally p closeRows _ _ _ 0 1 2 1 (1 / 3) hp closeRows_faces top hr (by decide) (by decide) (by decide) one_pos le_rfl (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  on_goal 7 => right
  on_goal 8 => simp only [closeRows, Matrix.cons_val]; linarith
  on_goal 8 => simp only [closeRows, Matrix.cons_val]; linarith
  all_goals norm_num [closeRows]

end MinimalityExtra.LargeCycle
