module

public import MinimalityExtra.TricappedInequalities.OrdersAtOneView
public import MinimalityExtra.TricappedEdgeViewPencil
public import MinimalityExtra.CapLevelAndOneDeterminant
public import MinimalityExtra.TricappedInequalities.Statements1

@[expose] public section

/-!
# Three more inequalities for a tetrahedron with three caps

The notation is that of `TricappedOrdersAtOneView`: `l`, `m`, `w` are the edges from the hub to the corners `1`, `2`, `3`, and `L.uL`, `L.uM`, `L.uW`
are positive multiples of the edges to the caps `5`, `6`, `4`. Suppose that the solid is not locally Rupert.

* `cap_four_above_two`: in the direction from the hub to the cap `6`, the cap `4` is higher than the corner `2`, if `b₂₁ ≤ d₁ (b₂₁ - d₂ + b₂₃)`.
* `level_lt_of_distances`: this condition is true, and strict, if `4` is not closer to the line `35` on the screen than `1`.
* `cap_six_le_cap_four`: so there only one comparison of heights is left, and it is wrong.
* `cap_product_le`, `cap_product_le_max`: a linear upper bound for the product of the edges to the caps `5` and `6`, by the product of `l` with
  the edge to the cap `6`.
* `corner_row`: the corner `3` is not below the hub in the view `r l + q m - r q w`, where `r = b₂₃ / d₂` and `q = b₁₃ / d₁`.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TricappedCapRowsAtOneView

open Minimality.TricappedRows Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.TricappedViews
  SeparatedHeights TricappedOrdersAtOneView TricappedSignsAlongAHubEdge

variable {x : Fin 7 → ℝ³} {L : Letters}

/-! ### The cap `4` and the corner `2` -/

/-- The direction from the hub to the cap `6`. -/
theorem cap_six_eq (M : Model x L) : U x L.b21 (-L.d2) L.b23 = L.D2 • (x 6 - x 0) := by
  have k := M.k2
  unfold IsCapWithNumbers at k
  unfold U Letters.D2
  linear_combination (norm := module) k

/-- **The cap `4` is higher than the corner `2`** in the direction from the hub to the cap `6`. -/
theorem cap_four_above_two (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x))
    (o1 : L.b21 ≤ L.d1 * (L.b21 - L.d2 + L.b23)) : ⟪U x L.b21 (-L.d2) L.b23, x 2⟫ < ⟪U x L.b21 (-L.d2) L.b23, x 4⟫ := by
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame M.solid
  obtain ⟨a1, a2, a3⟩ := numbers F.T M.k1
  obtain ⟨a4, a5, a6⟩ := numbers F.T.rot.swap M.k2
  obtain ⟨a7, -, -⟩ := numbers F.T.rot M.k3
  have k := (Minimality.CapLevelAndOneDeterminant.of_not_locallyRupert M.solid F (by rw [← a1, ← a2]; exact S.h12)
    (by rw [← a1, ← a3]; exact S.h13) (by rw [← a4, ← a6]; exact S.h23) (a4 ▸ S.d2) (a7 ▸ S.d3.le)
    (by rw [← a1, ← a4, ← a5, ← a6]; exact o1) hN).2.1
  have j := mul_pos (zero_lt_one.trans S.D2) k
  rw [← real_inner_smul_left, ← cap_six_eq M, inner_sub_right] at j
  exact sub_pos.1 j

/-- The same as an inequality for the inner products of the edges. -/
theorem cap_four_row (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x))
    (o1 : L.b21 ≤ L.d1 * (L.b21 - L.d2 + L.b23)) : L.om * L.dot L.uM (0, 1, 0) < L.dot L.uM L.uW := by
  have P := S.pos
  have k := cap_four_above_two M S hN o1
  simp only [M.lt_iff, h_view S, mul_lt_mul_iff_right₀ P.b21, h_two, h_four P, sub_self, zero_div, add_zero] at k
  rw [lt_div_iff₀ P.om] at k
  have e1 : L.dot L.uM (0, 1, 0) = L.dot (0, 1, 0) (1, -L.s, L.s * L.r) := by simp only [Letters.dot, Letters.uM]; ring
  have e2 : L.dot L.uM L.uW = L.dot L.uW (1, -L.s, L.s * L.r) := by simp only [Letters.dot, Letters.uM, Letters.uW]; ring
  rw [e1, e2]; linarith

/-- If the cap `4` is not closer to the line `35` on the screen than the corner `1`, in the direction from the hub to the cap `6`, then the outline
there is the hexagon. This is a statement about the numbers of the caps alone. -/
theorem level_lt_of_distances (S : Shape L) (fl : L.fl L.b21 (-L.d2) L.b23 ≤ L.fW L.b21 (-L.d2) L.b23) :
    L.b21 < L.d1 * (L.b21 - L.d2 + L.b23) := by
  by_contra h
  rw [not_lt] at h
  have d1 := S.pos.d1
  have q : L.d1 * (L.b21 / L.d1) = L.b21 := mul_div_cancel₀ _ d1.ne'
  have n := excess_neg S h
  have e0 : 0 ≤ L.d2 - L.b21 + L.b21 / L.d1 - L.b23 := by
    refine nonneg_of_mul_nonneg_right (a := L.d1) ?_ d1
    linarith
  have k := excess_add S L.b23 (L.d2 - L.b21 + L.b21 / L.d1 - L.b23)
  rw [add_sub_cancel] at k
  have z : 0 ≤ excess L L.b23 := mul_nonneg (zero_lt_one.trans S.D3).le (sub_nonneg.2 fl)
  linarith [mul_nonneg e0 (slope_pos S).le]

/-- **One comparison is wrong at the cap `6`.** In the direction from the hub to the cap `6`, let `4` be at least as far from the line `35` on the
screen as `1`. If the solid is not locally Rupert, then the cap `6` is not higher than `4`. -/
theorem cap_six_le_cap_four (M : Model x L) (S : Shape L) (d2 : 1 < L.d2) (hN : ¬ IsLocallyRupert (univ.image x))
    (fl : L.fl L.b21 (-L.d2) L.b23 ≤ L.fW L.b21 (-L.d2) L.b23) :
    ⟪U x L.b21 (-L.d2) L.b23, x 6⟫ ≤ ⟪U x L.b21 (-L.d2) L.b23, x 4⟫ := by
  have o1 := level_lt_of_distances S fl
  exact (comparison_of_farthest_corner M S d2 hN o1.le fl).resolve_left (not_le.2 (cap_four_above_two M S hN o1.le))

/-! ### The product of two caps -/

/-- The direction of the line in which the planes of the faces `136` and `235` meet, up to a translation. -/
noncomputable def ridge (L : Letters) : ℝ × ℝ × ℝ := (L.r, L.q, -(L.r * L.q))

/-- The caps `5` and `6` are not lower than the corner `3` in the view `ridge`. -/
theorem ridge_rows (S : Shape L) (R : Rows30 L) :
    0 ≤ L.dot L.uL (ridge L) - L.lam * L.dot vw (ridge L) ∧ 0 ≤ L.dot L.uM (ridge L) - L.mu * L.dot vw (ridge L) := by
  have P := S.pos
  have T := S.ratios
  have q0 : 0 < L.q := T.t0.trans T.tq
  have r0 : 0 < L.r := T.h0.trans T.hr
  have q1 : 1 < 1 / L.q := (one_lt_div q0).2 T.q1
  have r1 : 1 < 1 / L.r := (one_lt_div r0).2 T.r1
  obtain ⟨ε, e0, e1⟩ := exists_between (lt_min (sub_pos.2 q1) (sub_pos.2 r1))
  obtain ⟨e1, e2⟩ := lt_min_iff.1 e1
  have view : ∀ θ, 0 < θ → θ ≤ 1 →
      L.dot vw (1 / L.q - θ * ε, 1 / L.r - θ * ε, -1) ≤ L.dot L.uL (1 / L.q - θ * ε, 1 / L.r - θ * ε, -1) / L.lam ∧
        L.dot vw (1 / L.q - θ * ε, 1 / L.r - θ * ε, -1) ≤ L.dot L.uM (1 / L.q - θ * ε, 1 / L.r - θ * ε, -1) / L.mu := by
    intro θ θ0 θ1
    have p0 : 0 < θ * ε := mul_pos θ0 e0
    have p1 : θ * ε ≤ ε := mul_le_of_le_one_left e0.le θ1
    have a1 : 1 < 1 / L.q - θ * ε := by linarith
    have c1 : 1 < 1 / L.r - θ * ε := by linarith
    have qa : L.q * (1 / L.q - θ * ε) < 1 := by
      rw [mul_sub, mul_one_div_cancel q0.ne']; linarith [mul_pos q0 p0]
    have rc : L.r * (1 / L.r - θ * ε) < 1 := by
      rw [mul_sub, mul_one_div_cancel r0.ne']; linarith [mul_pos r0 p0]
    have ta : L.t * (1 / L.q - θ * ε) < 1 := (mul_lt_mul_of_pos_right T.tq (by linarith)).trans qa
    have hc : L.η * (1 / L.r - θ * ε) < 1 := (mul_lt_mul_of_pos_right T.hr (by linarith)).trans rc
    have f : ∀ {n d a : ℝ}, 0 < d → n / d * a < 1 → n * a < d := fun {n d a} d0 h => by
      rw [div_mul_eq_mul_div, div_lt_one d0] at h; exact h
    have k := R.p123.hubQuad _ _ (zero_lt_one.trans a1) (zero_lt_one.trans c1)
      (by linarith [mul_le_mul_of_nonneg_right S.d1 (show 0 ≤ 1 / L.q - θ * ε + (1 / L.r - θ * ε) - 1 by linarith)])
      (by linarith [mul_le_mul_of_nonneg_right S.d2 (show 0 ≤ 1 / L.q - θ * ε + (1 / L.r - θ * ε) - 1 by linarith)])
      (f P.d1 qa) (f P.d2 rc) (f P.b31 ta) (f P.b32 hc)
    simp only [h_three, h_five P, h_six P] at k
    exact ⟨k.2.2.1, k.2.2.2⟩
  have lim : ∀ (g : ℝ × ℝ × ℝ) (n : ℝ), 0 < n → (∀ θ, 0 < θ → θ ≤ 1 →
      L.dot vw (1 / L.q - θ * ε, 1 / L.r - θ * ε, -1) ≤ L.dot g (1 / L.q - θ * ε, 1 / L.r - θ * ε, -1) / n) →
      0 ≤ L.dot g (ridge L) - n * L.dot vw (ridge L) := by
    intro g n n0 h
    refine lim0 (b := L.q * L.r * (L.dot g (-ε, -ε, 0) - n * L.dot vw (-ε, -ε, 0))) fun θ θ0 θ1 => ?_
    have k := mul_nonneg (mul_pos q0 r0).le (sub_nonneg.2 ((le_div_iff₀ n0).1 (h θ θ0 θ1)))
    refine k.trans_eq ?_
    have hq := mul_one_div_cancel q0.ne'
    have hr := mul_one_div_cancel r0.ne'
    have e : ∀ v : ℝ × ℝ × ℝ, L.q * L.r * L.dot v (1 / L.q - θ * ε, 1 / L.r - θ * ε, -1) =
        L.dot v (ridge L) + θ * (L.q * L.r * L.dot v (-ε, -ε, 0)) := by
      intro v
      simp only [Letters.dot, ridge]
      linear_combination L.r * (v.1 * L.g11 + v.2.1 * L.g12 + v.2.2 * L.g13) * hq + L.q * (v.1 * L.g12 + v.2.1 * L.g22 + v.2.2 * L.g23) * hr
    linear_combination e g - n * e vw
  exact ⟨lim _ _ P.lam fun θ θ0 θ1 => (view θ θ0 θ1).1, lim _ _ P.mu fun θ θ0 θ1 => (view θ θ0 θ1).2⟩

/-- **The product along the edge `l`.** The parts of the edges to the caps `5` and `6` perpendicular to `l` have no acute angle. -/
theorem product_along_edge (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) :
    L.dot L.uM L.uL * L.g11 ≤ L.dot L.uL (1, 0, 0) * L.dot L.uM (1, 0, 0) := by
  have P := S.pos
  have k : ⟪x 5 - x 0, x 6 - x 0⟫ * ⟪x 1 - x 0, x 1 - x 0⟫ ≤ ⟪x 5 - x 0, x 1 - x 0⟫ * ⟪x 6 - x 0, x 1 - x 0⟫ :=
    not_lt.1 fun h => hN (tricappedPositiveProductHubEdgeLocally x _ _ _ _ _ _ _ _ _ M.solid M.k1 M.k2 M.k3 S.d1 S.h12 S.h13 S.h23
        h)
  have D := zero_lt_one.trans S.D2
  have a1 : ⟪x 5 - x 0, x 1 - x 0⟫ * L.lam = L.dot L.uL (1, 0, 0) := by
    have h := M.height 1 0 0 5
    rw [show U x 1 0 0 = x 1 - x 0 by simp [U], h_five P, real_inner_comm] at h
    rw [h, div_mul_cancel₀ _ P.lam.ne']
  have a2 : L.D2 * ⟪x 6 - x 0, x 1 - x 0⟫ = L.b21 * L.dot L.uM (1, 0, 0) := by
    have h := M.height L.b21 (-L.d2) L.b23 1
    rw [cap_six_eq M, real_inner_smul_left, h_view S, h_one] at h
    rw [h]; simp only [Letters.dot, Letters.uM, sub_self, zero_div]; ring
  have a3 : L.D2 * ⟪x 5 - x 0, x 6 - x 0⟫ * L.lam = L.b21 * L.dot L.uM L.uL := by
    have h := M.height L.b21 (-L.d2) L.b23 5
    rw [cap_six_eq M, real_inner_smul_left, h_view S, h_five P, real_inner_comm] at h
    rw [h, mul_assoc, div_mul_cancel₀ _ P.lam.ne']; simp only [Letters.dot, Letters.uM, Letters.uL, sub_self, zero_div]; ring
  rw [← M.g11] at k
  refine le_of_mul_le_mul_left ?_ P.b21
  have j := mul_le_mul_of_nonneg_left k (mul_pos D P.lam).le
  linear_combination j + L.g11 * (-a3) + L.b21 * L.dot L.uM (1, 0, 0) * a1 + ⟪x 5 - x 0, x 1 - x 0⟫ * L.lam * a2

/-- **The elimination.** Here `C = M·l`, `v = M·w`, `Z = M·L`, `n = l·w`, `g = l·l`, `X = L·l`, `K = V·w` and `N = V·M` for the direction `V` of
`ridge`. -/
theorem elimination {s p q r P B C v Z n g X K N E : ℝ} (s0 : 0 < s) (sp : s < p) (q0 : 0 < q) (r0 : 0 < r) (v0 : 0 < v) (g0 : 0 < g)
    (hC : q * v ≤ C) (eK : s * K = (r * s + q) * n - q * v) (eX : s * X = (p - s) * g - p * C + s * (q + p * r) * n)
    (eE : (r * s + q) * X = q * Z + s * P * K + s * E) (eN : p * N = q * Z + (q + p * r) * C - q * (q + p * r) * v) (E0 : 0 ≤ E)
    (N0 : B * K ≤ N) (f : Z * g ≤ X * C) : s * Z ≤ (p - s) * C ∨ (p * B + s * (P - (q + p * r))) * Z ≤ (p - s) * P * C := by
  rcases le_or_gt (s * Z) ((p - s) * C) with h | F
  · exact Or.inl h
  refine Or.inr ?_
  have a0 : 0 < p - s := sub_pos.2 sp
  have p0 : 0 < p := s0.trans sp
  have J0 : 0 < r * s + q := add_pos (mul_pos r0 s0) q0
  have C0 : 0 < C := (mul_pos q0 v0).trans_le hC
  have Z0 : 0 < Z := pos_of_mul_pos_right ((mul_pos a0 C0).trans F) s0.le
  have F0 : 0 < s * Z - (p - s) * C := sub_pos.2 F
  have h1 : (s * Z - (p - s) * C) * g ≤ C * (s * (q + p * r) * n - p * C) := by
    linear_combination s * f + C * eX
  have h2 : 0 < s * (q + p * r) * n - p * C := pos_of_mul_pos_right ((mul_pos F0 g0).trans_le h1) C0.le
  have K0 : 0 < K := by
    have t1 := mul_pos J0 h2
    have t2 := mul_nonneg (mul_pos p0 J0).le (sub_nonneg.2 hC)
    have t3 := mul_pos (mul_pos a0 (mul_pos q0 q0)) v0
    have Q0 : 0 < s * (q + p * r) * s := mul_pos (mul_pos s0 (add_pos q0 (mul_pos p0 r0))) s0
    refine pos_of_mul_pos_right (a := s * (q + p * r) * s) ?_ Q0.le
    linear_combination t1 + t2 + t3 - s * (q + p * r) * eK
  have h3 : (s * Z - (p - s) * C) * X ≤ Z * (s * (q + p * r) * n - p * C) := by
    linear_combination (p - s) * f + Z * eX
  have h4 : p * Z * N + (s * Z - (p - s) * C) * E ≤ ((p - s) * P * C - s * (P - (q + p * r)) * Z) * K := by
    refine le_of_mul_le_mul_left ?_ s0
    have h := mul_le_mul_of_nonneg_left h3 J0.le
    linear_combination h - (s * Z - (p - s) * C) * eE - Z * s * (q + p * r) * eK + s * Z * eN
  refine le_of_mul_le_mul_right ?_ K0
  linear_combination h4 + mul_nonneg F0.le E0 + p * Z * N0

/-- **The product of two caps.** The solid is not locally Rupert. With `p = b₁₂ / d₁`, `s = d₂ / b₂₁`, `L.dlt = 1 / d₁` and `L.gee = s / d₂`,
one of two
linear bounds for the product of `L.uM` and `L.uL` is true. -/
theorem cap_product_le (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) :
    L.s * L.dot L.uM L.uL ≤ (L.p - L.s) * L.dot L.uM (1, 0, 0) ∨
      (L.p - L.s + L.s * L.dlt + L.p * L.gee) * L.dot L.uM L.uL ≤ (L.p - L.s) * L.lam * L.dot L.uM (1, 0, 0) := by
  have T := S.ratios
  have C := capRows M S hN
  obtain ⟨R1, R2⟩ := ridge_rows S (rows30 M hN)
  have g0 : 0 < L.g11 := by
    have k := M.gram 1 0 0 (by norm_num)
    linarith
  have hC : L.q * L.dot L.uM vw ≤ L.dot L.uM (1, 0, 0) := by
    have e : L.dot L.uM (1, 0, 0) = L.dot L.uM (1, -(1 - L.q), -L.q) + (1 - L.q) * L.dot L.uM (0, 1, 0) + L.q * L.dot L.uM vw := by
      simp only [Letters.dot, vw]; ring
    linarith [C.high, mul_nonneg (sub_nonneg.2 T.q1.le) C.Mm]
  have k := elimination (P := L.lam) (B := L.mu) (Z := L.dot L.uM L.uL) (n := L.g13) (X := L.dot L.uL (1, 0, 0)) (K := L.dot vw (ridge L))
    (N := L.dot L.uM (ridge L)) T.s0 T.sp (T.t0.trans T.tq) (T.h0.trans T.hr) C.Mw g0 hC
    (by simp only [Letters.dot, Letters.uM, ridge, vw]; ring) (by simp only [Letters.dot, Letters.uM, Letters.uL]; ring)
    (by simp only [Letters.dot, Letters.uM, Letters.uL, ridge, vw]; ring)
    (by simp only [Letters.dot, Letters.uM, Letters.uL, ridge, vw]; ring) R1 (sub_nonneg.1 R2) (product_along_edge M S hN)
  have e : L.p * L.mu + L.s * (L.lam - (L.q + L.p * L.r)) = L.p - L.s + L.s * L.dlt + L.p * L.gee := by
    rw [lam_eq S, mu_gee S]; unfold Letters.E Letters.c; ring
  rwa [e] at k

/-- **The linear bound for the product of two caps**, with one factor: the larger of `(p - s) / s` and `(p - s) P / (p - s + s / d₁ + p s / d₂)`,
where `P = L.lam`. -/
theorem cap_product_le_max (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) :
    L.dot L.uM L.uL ≤ max ((L.p - L.s) / L.s) ((L.p - L.s) * L.lam / (L.p - L.s + L.s * L.dlt + L.p * L.gee)) * L.dot L.uM (1, 0, 0) := by
  have T := S.ratios
  have C := capRows M S hN
  have C0 : 0 ≤ L.dot L.uM (1, 0, 0) := by
    have e : L.dot L.uM (1, 0, 0) = L.dot L.uM (1, -(1 - L.q), -L.q) + (1 - L.q) * L.dot L.uM (0, 1, 0) + L.q * L.dot L.uM vw := by
      simp only [Letters.dot, vw]; ring
    linarith [C.high, mul_nonneg (sub_nonneg.2 T.q1.le) C.Mm, mul_pos (T.t0.trans T.tq) C.Mw]
  rcases cap_product_le M S hN with k | k
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) C0)
    rw [div_mul_eq_mul_div, le_div_iff₀ T.s0]; linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) C0)
    have c0 : 0 < L.p - L.s + L.s * L.dlt + L.p * L.gee := by
      linarith [sub_pos.2 T.sp, mul_pos T.s0 (dlt_pos S), mul_pos (T.s0.trans T.sp) (show 0 < L.gee from div_pos T.s0 S.pos.d2)]
    rw [div_mul_eq_mul_div, le_div_iff₀ c0]; linarith

/-! ### A row of the corner `3` -/

/-- **The corner `3` is not below the hub** in the view `r l + q m - r q w`, if the solid is not locally Rupert. Next to the view along `w`, at
`ε l + ε m + w`, the outline is a hexagon, and its six turns have the same signs as in the view `r l + q m - r q w`. -/
theorem corner_row (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) : 0 ≤ L.dot vw (ridge L) := by
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame M.solid
  obtain ⟨a1, a2, a3⟩ := numbers F.T M.k1
  obtain ⟨a4, a5, a6⟩ := numbers F.T.rot.swap M.k2
  obtain ⟨a7, a8, a9⟩ := numbers F.T.rot M.k3
  obtain ⟨p, q, s, r, t, T, P, D, R, K, v0, v1, v2, v3, v4, v5, v6⟩ := exists_ratios F (by rw [← a4, ← a6]; exact S.h23)
  have W := positive M
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have d3 := F.T.ck.d0
  have eq : L.q = q := by unfold Letters.q; rw [a1, a3, K.b13, mul_div_assoc, div_self d1.ne', mul_one]
  have er : L.r = r := by 
    have D0 := K.D0.ne'
    have c := coords_vec F (1 / D, -s / D, s * r / D)
    rw [← v6] at c
    have k := cap_six_eq M
    have c1 := congrArg (fun z => ⟪e, z⟫) k
    have c3 := congrArg (fun z => ⟪g, z⟫) k
    simp only [U, inner_add_right, real_inner_smul_right, F.e1, F.e2, F.e3, F.g1, F.g2, F.g3, c.1, c.2.2] at c1 c3
    have h : L.b23 = r * L.d2 := by
      rw [a4, K.b21, ← a5]
      linear_combination c3 - s * r * c1
    unfold Letters.r
    rw [h, mul_div_assoc, div_self (a4 ▸ d2.ne'), mul_one]
  have q1 : q < 1 := eq ▸ S.ratios.q1
  have p1 : p < 1 := by
    have h := S.ratios.p1
    unfold Letters.p at h; rwa [a1, a2, K.b12, mul_div_assoc, div_self d1.ne', mul_one] at h
  have s0 := K.s0
  have t0 := K.t0
  have r0 := K.r0
  have r1 := K.r1
  have sp := K.sp
  have tq := K.tq
  have q0 := t0.trans tq
  have p0 := s0.trans sp
  have rT : 0 < r * T - t := sub_pos.2 K.tT
  have T0 : 0 < T := pos_of_mul_pos_right (t0.trans K.tT) r0.le
  have i1 : 0 ≤ 1 - 1 / d 1 := sub_nonneg.2 ((div_le_one d1).2 (a1 ▸ S.d1))
  have i2 : 0 ≤ 1 - 1 / d 2 := sub_nonneg.2 ((div_le_one d2).2 (a4 ▸ S.d2))
  have i3 : 0 ≤ 1 - 1 / d 3 := sub_nonneg.2 ((div_le_one d3).2 (a7 ▸ S.d3.le))
  have j1 : 0 < 1 - (1 - 1 / d 1) := by rw [sub_sub_cancel]; exact one_div_pos.2 d1
  have j2 : 0 < 1 - (1 - 1 / d 2) := by rw [sub_sub_cancel]; exact one_div_pos.2 d2
  have j3 : 0 < 1 - (1 - 1 / d 3) := by rw [sub_sub_cancel]; exact one_div_pos.2 d3
  have P0 := K.P0.ne'
  have D0 := K.D0.ne'
  have R0 := K.R0.ne'
  have hP := K.eP
  have hD := K.eD
  have hR := K.eR
  set l := x 1 - x 0 with hl
  set m := x 2 - x 0 with hm
  set w := x 3 - x 0 with hw
  have rq : 0 < r * (1 - q) := mul_pos r0 (sub_pos.2 q1)
  have qr : 0 < q * (1 - r) := mul_pos q0 (sub_pos.2 r1)
  have key : ∀ ε : ℝ, 0 < ε → 0 ≤ ⟪vec l m w (ε, ε, 1), vec l m w (r, q, -(r * q))⟫ := by
    intro ε ε0
    have cell : InCell L ε ε 1 := by
      have := W.d1; have := W.d2; have := W.d3; have := W.b12; have := W.b13; have := W.b21; have := W.b23; have := W.b31; have := W.b32
      refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
      · linarith [mul_le_mul_of_nonneg_right S.d1 (show 0 ≤ ε + ε + 1 by linarith)]
      · linarith [mul_le_mul_of_nonneg_right S.d2 (show 0 ≤ ε + ε + 1 by linarith)]
      · linarith [mul_le_mul_of_nonneg_right S.d3.le (show 0 ≤ ε + ε + 1 by linarith)]
    have near : ∀ n1 n2 n3 : ℝ, 0 ≤ n1 → 0 ≤ n2 → 0 ≤ n3 → 0 ≤ dotc (n1, n2, n3) (ε, ε, 1) := fun n1 n2 n3 h1 h2 h3 => by
      simp only [dotc]
      linarith [mul_nonneg h1 ε0.le, mul_nonneg h2 ε0.le]
    have T253 : 0 ≤ det3 (x 5 - x 2) (x 3 - x 5) (vec l m w (ε, ε, 1)) * det3 (x 5 - x 2) (x 3 - x 5) (vec l m w (r, q, -(r * q))) :=
      same_turn (1 - 1 / d 1, 1, 1) (1 / P) v2 v5 v3 rfl rfl (fun ξ => by
        simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; generalize 1 - 1 / d 1 = i at hP ⊢; subst hP; field_simp; ring)
        (near _ _ _ i1 zero_le_one zero_le_one) (by simp only [dotc]; linarith [mul_nonneg i1 r0.le])
    have T536 : 0 ≤ det3 (x 3 - x 5) (x 6 - x 3) (vec l m w (ε, ε, 1)) * det3 (x 3 - x 5) (x 6 - x 3) (vec l m w (r, q, -(r * q))) := by
      have g0 : 0 < s * (1 - (1 - 1 / d 2)) := mul_pos s0 j2
      have n1 : 0 < p * (1 - s + s * (1 - (1 - 1 / d 2))) + s * (p - (1 - 1 / d 1)) := by
        linarith [mul_pos p0 g0, mul_pos s0 j1]
      have n2 : p - s < 1 - s + s * (1 - (1 - 1 / d 2)) + p - (1 - 1 / d 1) := by linarith
      refine same_turn (p * (1 - s + s * (1 - (1 - 1 / d 2))) + s * (p - (1 - 1 / d 1)),
        1 - s + s * (1 - (1 - 1 / d 2)) + p - (1 - 1 / d 1), p - s) (1 / (D * P)) v5 v3 v6 rfl rfl (fun ξ => ?_)
        (near _ _ _ n1.le (by linarith) (by linarith)) ?_
      · simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; generalize 1 - 1 / d 1 = i at hP ⊢
        generalize 1 - 1 / d 2 = j at hD ⊢; subst hP hD; field_simp; ring
      · simp only [dotc]
        linarith [mul_pos r0 n1, mul_pos q0 (sub_pos.2 n2), mul_pos qr (sub_pos.2 sp)]
    have T361 : 0 ≤ det3 (x 6 - x 3) (x 1 - x 6) (vec l m w (ε, ε, 1)) * det3 (x 6 - x 3) (x 1 - x 6) (vec l m w (r, q, -(r * q))) :=
      same_turn (1, 1 - 1 / d 2, 1) (s / D) v3 v6 v1 rfl rfl (fun ξ => by
        simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; generalize 1 - 1 / d 2 = i at hD ⊢; subst hD; field_simp; ring)
        (near _ _ _ zero_le_one i2 zero_le_one) (by simp only [dotc]; linarith [mul_nonneg i2 q0.le])
    have T614 : 0 ≤ det3 (x 1 - x 6) (x 4 - x 1) (vec l m w (ε, ε, 1)) * det3 (x 1 - x 6) (x 4 - x 1) (vec l m w (r, q, -(r * q))) := by
      have n2 : 0 ≤ r * (T - t * (1 - 1 / d 3)) + t * (r - (1 - 1 / d 2)) := by
        linarith [mul_nonneg t0.le (add_nonneg (mul_nonneg r0.le j3.le) j2.le)]
      have n3 : 0 ≤ (r - (1 - 1 / d 2)) * T + (T - t * (1 - 1 / d 3)) := by
        linarith [mul_nonneg j2.le T0.le, mul_nonneg t0.le j3.le]
      refine same_turn (r * T - t, r * (T - t * (1 - 1 / d 3)) + t * (r - (1 - 1 / d 2)),
        (r - (1 - 1 / d 2)) * T + (T - t * (1 - 1 / d 3))) (s / (D * R)) v6 v1 v4 rfl rfl (fun ξ => ?_) (near _ _ _ rT.le n2 n3) ?_
      · simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; generalize 1 - 1 / d 2 = i at hD ⊢
        generalize 1 - 1 / d 3 = j at hR ⊢; subst hD hR; field_simp; ring
      · simp only [dotc]
        linear_combination mul_nonneg rT.le (add_nonneg rq.le (mul_nonneg q0.le i2))
    have T142 : 0 ≤ det3 (x 4 - x 1) (x 2 - x 4) (vec l m w (ε, ε, 1)) * det3 (x 4 - x 1) (x 2 - x 4) (vec l m w (r, q, -(r * q))) :=
      same_turn (1, 1, 1 - 1 / d 3) (t / R) v1 v4 v2 rfl rfl (fun ξ => by
        simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; generalize 1 - 1 / d 3 = j at hR ⊢; subst hR; field_simp; ring)
        (near _ _ _ zero_le_one zero_le_one i3) (by
          simp only [dotc]; linarith [mul_nonneg (mul_pos r0 q0).le j3.le])
    have T425 : 0 ≤ det3 (x 2 - x 4) (x 5 - x 2) (vec l m w (ε, ε, 1)) * det3 (x 2 - x 4) (x 5 - x 2) (vec l m w (r, q, -(r * q))) := by
      have n1 : 0 ≤ q * (1 - t * (1 - 1 / d 3)) + t * (q - (1 - 1 / d 1)) := by
        linarith [mul_nonneg (mul_pos q0 t0).le j3.le, mul_nonneg t0.le j1.le]
      have n3 : 0 ≤ 1 + q - (1 - 1 / d 1) - t * (1 - 1 / d 3) := by linarith [mul_nonneg t0.le j3.le]
      refine same_turn (q * (1 - t * (1 - 1 / d 3)) + t * (q - (1 - 1 / d 1)), q - t, 1 + q - (1 - 1 / d 1) - t * (1 - 1 / d 3))
        (1 / (P * R)) v4 v2 v5 rfl rfl (fun ξ => ?_) (near _ _ _ n1 (sub_pos.2 tq).le n3) ?_
      · simp only [det3c, dotc, Prod.fst_sub, Prod.snd_sub]; generalize 1 - 1 / d 1 = i at hP ⊢
        generalize 1 - 1 / d 3 = j at hR ⊢; subst hP hR; field_simp; ring
      · simp only [dotc]
        linear_combination mul_nonneg (sub_pos.2 tq).le (add_nonneg qr.le (mul_nonneg r0.le i1))
    refine outline_row hN (k := 3) ![2, 5, 3, 6, 1, 4] (by decide) (cell.outline M) (fun i => ?_)
    fin_cases i
    exacts [T253, T536, T361, T614, T142, T425]
  have flip : ∀ a b c : ℝ, ⟪vec l m w (a, b, c), vec l m w (r, q, -(r * q))⟫ = L.dot (a, b, c) (ridge L) := by
    intro a b c
    have h1 := M.height a b c 1
    have h2 := M.height a b c 2
    have h3 := M.height a b c 3
    rw [h_one] at h1; rw [h_two] at h2; rw [h_three] at h3
    change ⟪U x a b c, r • (x 1 - x 0) + q • (x 2 - x 0) + (-(r * q)) • (x 3 - x 0)⟫ = _
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, h1, h2, h3]
    simp only [Letters.dot, ridge, vw, eq, er]; ring
  refine lim0 (b := L.dot (1, 1, 0) (ridge L)) fun θ θ0 _ => ?_
  have k := key θ θ0
  rw [flip] at k
  refine k.trans_eq ?_
  simp only [Letters.dot, vw]; ring

/-! ### Example: the conditions on the numbers can be satisfied -/

/-- The numbers of the example in `TricappedOrdersAtOneView`. -/
example : let L : Letters := ⟨11 / 10, 77 / 100, 209 / 200, 2, 4, 8 / 5, 2, 10 / 3, 8 / 3, 1, 1, 1, 0, 0, 0⟩
    Shape L ∧ 1 < L.d2 ∧ L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    norm_num [Letters.D1, Letters.D2, Letters.D3]

end MinimalityExtra.TricappedCapRowsAtOneView
