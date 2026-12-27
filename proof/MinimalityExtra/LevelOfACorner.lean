module

public import MinimalityExtra.NextToAHubEdge

/-!
# The level of a corner of the base of a tetrahedron with three caps

Proofs of `TricappedWithHillAtTheLevelOfACornerIsLocallyRupert`, `TricappedWithAnAcuteAngleIsLocallyRupert` and `TricappedWithTwoCloseOuterFacesIsLocallyRupert`. The notation is that of `MinimalityExtra.NextToAHubEdge`. We write `w = x 3 - x 0`, `y = x 3 - x 2`, and `r = turn x β` with `β = b 1 2 / d 1`. This is
the direction of the line in which the plane of `035` meets the plane of the base.

* `outline_cap`, `outline_corner`, `outline_hill`: The outlines `0 6 3 5`, `0 3 1 2` and `4 0 3 1 2`, from the signs of the faces.
* `diagonal`: If the outline is a quadrilateral, then the ends of the diagonal in front are not lower than the hub.
* `cap_angle_of`: The angle at the cap `5` between the hub and the corner `2` is not acute.
* `Prods`: The inequalities between the products of `w`, `r`, `y`, and what follows from them.
* `level_row`: The view in which `3` is at the level of the hub comes before the face `024` is hidden.
* `isLocallyRupert_of_hill`, `isLocallyRupert_of_angle`, `isLocallyRupert_of_close`: The three theorems.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.LevelOfACorner

open Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g u : ℝ³} {β t : ℝ}

/-! ### Outlines -/

/-- The outline `0 6 3 5`. The faces `016`, `136`, `235`, `025` are visible, and `036`, `035` are hidden. -/
theorem outline_cap (hS : Solid x) (F : Frame x d b e f g) (h1 : d 2 * ⟪g, u⟫ + b 2 3 * ⟪f, u⟫ < 0) (h2 : ⟪f, u⟫ < d 2 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫))
    (h3 : ⟪e, u⟫ < d 1 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫)) (h4 : d 1 * ⟪g, u⟫ + b 1 3 * ⟪e, u⟫ < 0) (h5 : 0 < d 2 * ⟪e, u⟫ + b 2 1 * ⟪f, u⟫) (h6 : 0 < d 1 * ⟪f, u⟫ + b 1 2 * ⟪e, u⟫) :
    HasOutline x u ![0, 6, 3, 5] := by
  obtain ⟨-, s2, s3, s4, s5, -, -, s8, s9, -⟩ := F.signs
  obtain ⟨m2, n2⟩ := hS {0, 3, 5} (by decide)
  obtain ⟨m3, n3⟩ := hS {0, 2, 5} (by decide)
  obtain ⟨m4, n4⟩ := hS {0, 3, 6} (by decide)
  obtain ⟨m5, n5⟩ := hS {0, 1, 6} (by decide)
  obtain ⟨m8, n8⟩ := hS {2, 3, 5} (by decide)
  obtain ⟨m9, n9⟩ := hS {1, 3, 6} (by decide)
  obtain ⟨K2, K20, k2⟩ := s2 _ n2
  obtain ⟨K3, K30, k3⟩ := s3 _ n3
  obtain ⟨K4, K40, k4⟩ := s4 _ n4
  obtain ⟨K5, K50, k5⟩ := s5 _ n5
  obtain ⟨K8, K80, k8⟩ := s8 _ n8
  obtain ⟨K9, K90, k9⟩ := s9 _ n9
  have p2 : ⟪m2, u⟫ < 0 := by rw [k2]; linarith [mul_pos K20 h6]
  have p3 : 0 < ⟪m3, u⟫ := by rw [k3]; linarith [mul_pos K30 (neg_pos.2 h4)]
  have p4 : ⟪m4, u⟫ < 0 := by rw [k4]; linarith [mul_pos K40 h5]
  have p5 : 0 < ⟪m5, u⟫ := by rw [k5]; linarith [mul_pos K50 (neg_pos.2 h1)]
  have p8 : 0 < ⟪m8, u⟫ := by rw [k8]; linarith [mul_pos K80 (sub_pos.2 h3)]
  have p9 : 0 < ⟪m9, u⟫ := by rw [k9]; linarith [mul_pos K90 (sub_pos.2 h2)]
  refine ⟨by rintro rfl; simp at p3, fun l => ?_⟩
  fin_cases l
  exacts [side n5 n4 p5 p4 0 6, side n9 n4 p9 p4 6 3, side n8 n2 p8 p2 3 5, side n3 n2 p3 p2 5 0]

/-- The outline `0 3 1 2`. The faces `035`, `123`, `025` are visible, and `036`, `136`, `124`, `024` are hidden. -/
theorem outline_corner (hS : Solid x) (F : Frame x d b e f g) (h0 : 0 < ⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) (h1 : d 1 * ⟪f, u⟫ + b 1 2 * ⟪e, u⟫ < 0) (h2 : 0 < d 2 * ⟪e, u⟫ + b 2 1 * ⟪f, u⟫)
    (h3 : d 2 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) < ⟪f, u⟫) (h4 : d 3 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) < ⟪g, u⟫) (h5 : d 1 * ⟪g, u⟫ + b 1 3 * ⟪e, u⟫ < 0) (h6 : 0 < d 3 * ⟪e, u⟫ + b 3 1 * ⟪g, u⟫) :
    HasOutline x u ![0, 3, 1, 2] := by
  obtain ⟨s1, s2, s3, s4, -, s6, -, -, s9, s10⟩ := F.signs
  obtain ⟨m1, n1⟩ := hS {1, 2, 3} (by decide)
  obtain ⟨m2, n2⟩ := hS {0, 3, 5} (by decide)
  obtain ⟨m3, n3⟩ := hS {0, 2, 5} (by decide)
  obtain ⟨m4, n4⟩ := hS {0, 3, 6} (by decide)
  obtain ⟨m6, n6⟩ := hS {0, 2, 4} (by decide)
  obtain ⟨m9, n9⟩ := hS {1, 3, 6} (by decide)
  obtain ⟨m10, n10⟩ := hS {1, 2, 4} (by decide)
  obtain ⟨K1, K10, k1⟩ := s1 _ n1
  obtain ⟨K2, K20, k2⟩ := s2 _ n2
  obtain ⟨K3, K30, k3⟩ := s3 _ n3
  obtain ⟨K4, K40, k4⟩ := s4 _ n4
  obtain ⟨K6, K60, k6⟩ := s6 _ n6
  obtain ⟨K9, K90, k9⟩ := s9 _ n9
  obtain ⟨K10', K100, k10⟩ := s10 _ n10
  have p1 : 0 < ⟪m1, u⟫ := by rw [k1]; linarith [mul_pos K10 h0]
  have p2 : 0 < ⟪m2, u⟫ := by rw [k2]; linarith [mul_pos K20 (neg_pos.2 h1)]
  have p3 : 0 < ⟪m3, u⟫ := by rw [k3]; linarith [mul_pos K30 (neg_pos.2 h5)]
  have p4 : ⟪m4, u⟫ < 0 := by rw [k4]; linarith [mul_pos K40 h2]
  have p6 : ⟪m6, u⟫ < 0 := by rw [k6]; linarith [mul_pos K60 h6]
  have p9 : ⟪m9, u⟫ < 0 := by rw [k9]; linarith [mul_pos K90 (sub_pos.2 h3)]
  have p10 : ⟪m10, u⟫ < 0 := by rw [k10]; linarith [mul_pos K100 (sub_pos.2 h4)]
  refine ⟨by rintro rfl; simp at p1, fun l => ?_⟩
  fin_cases l
  exacts [side n2 n4 p2 p4 0 3, side n1 n9 p1 p9 3 1, side n1 n10 p1 p10 1 2, side n3 n6 p3 p6 2 0]

/-- The outline `4 0 3 1 2`. The faces `024`, `035`, `123` are visible, and `014`, `036`, `136`, `124` are hidden. -/
theorem outline_hill (hS : Solid x) (F : Frame x d b e f g) (h0 : 0 < ⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) (h1 : d 1 * ⟪f, u⟫ + b 1 2 * ⟪e, u⟫ < 0) (h2 : 0 < d 2 * ⟪e, u⟫ + b 2 1 * ⟪f, u⟫)
    (h3 : d 2 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) < ⟪f, u⟫) (h4 : d 3 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) < ⟪g, u⟫) (h5 : 0 < d 3 * ⟪f, u⟫ + b 3 2 * ⟪g, u⟫) (h6 : d 3 * ⟪e, u⟫ + b 3 1 * ⟪g, u⟫ < 0) :
    HasOutline x u ![4, 0, 3, 1, 2] := by
  obtain ⟨s1, s2, -, s4, -, s6, s7, -, s9, s10⟩ := F.signs
  obtain ⟨m1, n1⟩ := hS {1, 2, 3} (by decide)
  obtain ⟨m2, n2⟩ := hS {0, 3, 5} (by decide)
  obtain ⟨m4, n4⟩ := hS {0, 3, 6} (by decide)
  obtain ⟨m6, n6⟩ := hS {0, 2, 4} (by decide)
  obtain ⟨m7, n7⟩ := hS {0, 1, 4} (by decide)
  obtain ⟨m9, n9⟩ := hS {1, 3, 6} (by decide)
  obtain ⟨m10, n10⟩ := hS {1, 2, 4} (by decide)
  obtain ⟨K1, K10, k1⟩ := s1 _ n1
  obtain ⟨K2, K20, k2⟩ := s2 _ n2
  obtain ⟨K4, K40, k4⟩ := s4 _ n4
  obtain ⟨K6, K60, k6⟩ := s6 _ n6
  obtain ⟨K7, K70, k7⟩ := s7 _ n7
  obtain ⟨K9, K90, k9⟩ := s9 _ n9
  obtain ⟨K10', K100, k10⟩ := s10 _ n10
  have p1 : 0 < ⟪m1, u⟫ := by rw [k1]; linarith [mul_pos K10 h0]
  have p2 : 0 < ⟪m2, u⟫ := by rw [k2]; linarith [mul_pos K20 (neg_pos.2 h1)]
  have p4 : ⟪m4, u⟫ < 0 := by rw [k4]; linarith [mul_pos K40 h2]
  have p6 : 0 < ⟪m6, u⟫ := by rw [k6]; linarith [mul_pos K60 (neg_pos.2 h6)]
  have p7 : ⟪m7, u⟫ < 0 := by rw [k7]; linarith [mul_pos K70 h5]
  have p9 : ⟪m9, u⟫ < 0 := by rw [k9]; linarith [mul_pos K90 (sub_pos.2 h3)]
  have p10 : ⟪m10, u⟫ < 0 := by rw [k10]; linarith [mul_pos K100 (sub_pos.2 h4)]
  refine ⟨by rintro rfl; simp at p1, fun l => ?_⟩
  fin_cases l
  exacts [side n6 n7 p6 p7 4 0, side n2 n4 p2 p4 0 3, side n1 n9 p1 p9 3 1, side n1 n10 p1 p10 1 2, side n6 n10 p6 p10 2 4]

/-- **The diagonal in front.** The outline is the quadrilateral `0 i j k`, and a point of the segment `ik` is in front of a point of the segment `0j`. Then `i` and `k` are not lower than the hub. -/
theorem diagonal {i j k : Fin 7} (inj : Function.Injective ![0, i, j, k]) (hO : HasOutline x u ![0, i, j, k]) (hN : ¬ IsLocallyRupert (univ.image x)) {A B C : ℝ} (A0 : 0 < A) (B0 : 0 < B) (C0 : 0 < C)
    (hs : C < A + B) (h : A * ⟪u, x i - x 0⟫ + B * ⟪u, x k - x 0⟫ = C * ⟪u, x j - x 0⟫ + ⟪u, u⟫) : 0 ≤ ⟪u, x i - x 0⟫ ∧ 0 ≤ ⟪u, x k - x 0⟫ := by
  have uu : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hO.1
  have low : (0 < ⟪u, x i - x 0⟫ ∨ 0 < ⟪u, x k - x 0⟫) ∨ (⟪u, x j - x 0⟫ < ⟪u, x i - x 0⟫ ∨ ⟪u, x j - x 0⟫ < ⟪u, x k - x 0⟫) := by
    by_contra hn
    push Not at hn
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hn
    rcases le_or_gt 0 ⟪u, x j - x 0⟫ with hj | hj
    · linarith [mul_nonneg A0.le (neg_nonneg.2 n1), mul_nonneg B0.le (neg_nonneg.2 n2), mul_nonneg C0.le hj]
    · linarith [mul_nonneg A0.le (sub_nonneg.2 n3), mul_nonneg B0.le (sub_nonneg.2 n4), mul_pos (sub_pos.2 hs) (neg_pos.2 hj)]
  have L0 : ⟪u, x 0 - x 0⟫ = 0 := by simp
  have L : ∀ a c, ⟪u, x a - x 0⟫ < ⟪u, x c - x 0⟫ → ⟪x a, u⟫ < ⟪x c, u⟫ := fun a c h => by
    rw [real_inner_comm, real_inner_comm u (x c)]; exact abs_height u a c h
  have T : ∀ t : Fin 4, ¬ ∀ l, l ≠ t → l ≠ t + 1 → ⟪x (![0, i, j, k] l), u⟫ < ⟪x (![0, i, j, k] (l - 1)), u⟫ ∨ ⟪x (![0, i, j, k] l), u⟫ < ⟪x (![0, i, j, k] (l + 1)), u⟫ :=
    fun t ht => hN (LeverPentagon.locallyRupert_of_outline (k := 3) (by norm_num) inj hO t ht)
  by_contra hg
  have hg' : ⟪u, x i - x 0⟫ < 0 ∨ ⟪u, x k - x 0⟫ < 0 := by
    by_contra hn; push Not at hn; exact hg hn
  rw [← L0] at hg' low
  replace hg' := hg'.imp (L _ _) (L _ _)
  replace low := low.imp (Or.imp (L _ _) (L _ _)) (Or.imp (L _ _) (L _ _))
  rcases hg' with g | g <;> rcases low with l | l
  · refine T 2 fun t t1 t2 => ?_
    fin_cases t
    exacts [l.symm, Or.inl g, absurd rfl t1, absurd rfl t2]
  · refine T 3 fun t t1 t2 => ?_
    fin_cases t
    exacts [absurd rfl t2, Or.inl g, l, absurd rfl t1]
  · refine T 1 fun t t1 t2 => ?_
    fin_cases t
    exacts [l.symm, absurd rfl t1, absurd rfl t2, Or.inr g]
  · refine T 0 fun t t1 t2 => ?_
    fin_cases t
    exacts [absurd rfl t1, absurd rfl t2, l, Or.inr g]

/-! ### The angle at the cap `5` -/

/-- The angle at the cap `5` between the hub and the corner `2` is not acute. -/
theorem cap_angle_of (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h1 : 1 + b 1 3 - d 1 < d 2) (h2 : b 2 3 * (1 + b 1 3 - d 1) < d 2 * b 1 3)
    (h3 : 0 < d 1 * d 2 + b 2 1 * (1 + b 1 3 - d 1)) : 0 ≤ ⟪x 5 - x 0, x 2 - x 5⟫ := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have b12 := F.T.ci.b0
  have b13 := F.T.ci.b1
  have b21 := F.T.cj.b0
  have b23 := F.T.cj.b1
  have D10 := F.T.ci.D0
  have D20 := F.T.cj.D0
  have hD : D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 := rfl
  have Δ := sub_pos.2 F.T.ij
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, ε0, a1, a2, a3, a4, a5⟩ := (pos.and
    ((ev0 (f := fun ε => -⟪D d b 1 2 3 • (x 2 - x 5) + ε • (x 2 - x 1), x 5 - x 0⟫) (by fun_prop) (by
      simp only [zero_smul, add_zero, real_inner_smul_left]; rw [real_inner_comm]; linarith [mul_pos D10 (neg_pos.2 hlt)])).and
    ((ev0 (f := fun ε => d 2 - (1 + b 1 3 - d 1 + ε)) (by fun_prop) (by linarith)).and
    ((ev0 (f := fun ε => d 2 * b 1 3 - b 2 3 * (1 + b 1 3 - d 1 + ε)) (by fun_prop) (by simpa using h2)).and
    ((ev0 (f := fun ε => d 2 * (d 1 - ε) + b 2 1 * (1 + b 1 3 - d 1 + ε)) (by fun_prop) (by simp only [sub_zero, add_zero]; linarith)).and
      (ev0 (f := fun ε => d 1 * (1 + b 1 3 - d 1 + ε) + b 1 2 * (d 1 - ε)) (by fun_prop) (by
        have := mul_pos d1 D10
        rw [hD] at this
        simp only [sub_zero, add_zero]; linarith))))))).exists
  have w25 : ∀ m : ℝ³, D d b 1 2 3 * ⟪m, x 2 - x 5⟫ = D d b 1 2 3 * ⟪m, x 2 - x 0⟫ - (-(d 1) * ⟪m, x 1 - x 0⟫ + b 1 2 * ⟪m, x 2 - x 0⟫ + b 1 3 * ⟪m, x 3 - x 0⟫) := fun m => by
    rw [diff m 2 5, ← F.T.ci.inner]; ring
  have val : ∀ m : ℝ³, ⟪m, D d b 1 2 3 • (x 2 - x 5) + ε • (x 2 - x 1)⟫ = (d 1 - ε) * ⟪m, x 1 - x 0⟫ + (1 + b 1 3 - d 1 + ε) * ⟪m, x 2 - x 0⟫ - b 1 3 * ⟪m, x 3 - x 0⟫ := fun m => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, w25, diff m 2 1, hD]; ring
  set u := D d b 1 2 3 • (x 2 - x 5) + ε • (x 2 - x 1) with hu
  have e0 : ⟪e, u⟫ = d 1 - ε := by rw [val, F.e1, F.e2, F.e3]; ring
  have f0 : ⟪f, u⟫ = 1 + b 1 3 - d 1 + ε := by rw [val, F.f1, F.f2, F.f3]; ring
  have g0 : ⟪g, u⟫ = -b 1 3 := by rw [val, F.g1, F.g2, F.g3]; ring
  have O : HasOutline x u ![0, 6, 3, 5] := by
    apply outline_cap hS F <;> simp only [e0, f0, g0] <;> linarith [mul_pos b13 ε0]
  -- the point where the diagonals cross
  obtain ⟨p, hp⟩ : ∃ p, (b 1 2 * b 2 1 - d 1 * d 2) * p = d 1 * (1 + b 1 3 - d 1 + ε) + b 1 2 * (d 1 - ε) := ⟨_, mul_div_cancel₀ _ Δ.ne'⟩
  obtain ⟨q, hq⟩ : ∃ q, (b 1 2 * b 2 1 - d 1 * d 2) * q = d 2 * (d 1 - ε) + b 2 1 * (1 + b 1 3 - d 1 + ε) := ⟨_, mul_div_cancel₀ _ Δ.ne'⟩
  have p0 : 0 < p := pos_of_mul_pos_right (hp ▸ a5) Δ.le
  have q0 : 0 < q := pos_of_mul_pos_right (hq ▸ a4) Δ.le
  have c1 : p * b 2 1 - q * d 1 = d 1 - ε := mul_left_cancel₀ Δ.ne' (by linear_combination b 2 1 * hp - d 1 * hq)
  have c2 : -(p * d 2) + q * b 1 2 = 1 + b 1 3 - d 1 + ε := mul_left_cancel₀ Δ.ne' (by linear_combination -(d 2) * hp + b 1 2 * hq)
  have k6 := F.T.cj.inner u
  have k5 := F.T.ci.inner u
  have uu := val u
  have := (diagonal (i := 6) (j := 3) (k := 5) (by decide) O hN (A := p * D d b 2 1 3) (B := q * D d b 1 2 3) (C := p * b 2 3 + q * b 1 3 + b 1 3) (mul_pos p0 D20) (mul_pos q0 D10) (by positivity)
    (by simp only [D]; linarith) (by rw [uu]; linear_combination p * k6 + q * k5 + ⟪u, x 1 - x 0⟫ * c1 + ⟪u, x 2 - x 0⟫ * c2)).2
  linarith

/-- The conditions of `cap_angle_of` follow if the caps are not similar. -/
theorem cap_angle_row (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : d 3 < 1) (hj : 1 + b 1 3 - d 1 < d 2) :
    0 ≤ ⟪x 5 - x 0, x 2 - x 5⟫ := by
  have b21 := F.T.cj.b0
  have b23 := F.T.cj.b1
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have h2 := lt_of_fold F h12
  have hE := not_le.1 fun h => hN (isLocallyRupert_of_similar hS F h12 h3 h)
  have s1 : 0 < 1 - d 2 / b 2 1 := sub_pos.2 ((div_lt_one b21).2 h2)
  have hs : b 2 1 * (d 2 / b 2 1) = d 2 := mul_div_cancel₀ _ b21.ne'
  have k1 := mul_pos s1 b21
  have k2 := mul_pos s1 d1
  refine cap_angle_of hS F hN hj ?_ ?_
  · have h1 := mul_lt_mul_of_pos_left hj b23
    have h2 := mul_lt_mul_of_pos_left (by linarith : b 2 3 < b 1 3) d2
    linarith
  · have h1 := mul_lt_mul_of_pos_left (by linarith : (1 - d 2 / b 2 1) * d 1 < b 1 3) b21
    have e1 : b 2 1 * ((1 - d 2 / b 2 1) * d 1) = b 2 1 * d 1 - d 2 * d 1 := by linear_combination (-d 1) * hs
    linarith

/-! ### The basis `w`, `r`, `y` -/

/-- The products with all vertices, in the basis `x 3 - x 0`, `turn x β`, `x 3 - x 2`. -/
theorem coords_r (F : Frame x d b e f g) (hβ : d 1 * β = b 1 2) (m : ℝ³) :
    ⟪m, x 1 - x 0⟫ = ⟪m, x 3 - x 0⟫ + ⟪m, turn x β⟫ - β * ⟪m, x 3 - x 2⟫ ∧ ⟪m, x 2 - x 0⟫ = ⟪m, x 3 - x 0⟫ - ⟪m, x 3 - x 2⟫ ∧
    D d b 1 2 3 * ⟪m, x 5 - x 0⟫ = (D d b 1 2 3 - 1) * ⟪m, x 3 - x 0⟫ - d 1 * ⟪m, turn x β⟫ ∧
    D d b 2 1 3 * ⟪m, x 6 - x 0⟫ = (D d b 2 1 3 - 1) * ⟪m, x 3 - x 0⟫ + b 2 1 * ⟪m, turn x β⟫ - (b 2 1 * β - d 2) * ⟪m, x 3 - x 2⟫ ∧
    D d b 3 1 2 * ⟪m, x 4 - x 0⟫ = (D d b 3 1 2 - 1) * ⟪m, x 3 - x 0⟫ + b 3 1 * ⟪m, turn x β⟫ - (b 3 1 * β + b 3 2) * ⟪m, x 3 - x 2⟫ := by
  rw [inner_turn, diff m 3 2, F.T.ci.inner, F.T.cj.inner, F.T.ck.inner]
  simp only [D]
  refine ⟨by ring, by ring, ?_, by ring, by ring⟩
  linear_combination (⟪m, x 3 - x 0⟫ - ⟪m, x 2 - x 0⟫) * hβ

/-- Here `Z`, `a`, `V` are the products of `w` with `w`, `r`, `y`, and `A = ⟪r, r⟫`, `C = ⟪r, y⟫`, and `n + 1` is the denominator of the cap `5`. The numbers `n Z - d a`, `n a - d A`, `n V - d C` are the products of the cap `5` with `w`, `r`, `y`, times `n + 1`. -/
structure Prods (d n β τ Z a V A C : ℝ) : Prop where
  Z0 : 0 < Z
  V0 : 0 < V
  a0 : 0 < a
  G : 0 < A * Z - a * a
  len : 0 < n * (n * Z - d * a) - d * (n * a - d * A)
  y : 0 ≤ n * V - d * C
  T : 0 ≤ -(1 - τ) * (n * a - d * A) - (1 - β * (1 - τ)) * (n * V - d * C)
  J : 0 ≤ (n + 1) * V - Z - d * a
  Q : 0 ≤ (n * Z - d * a) + d * (n * a - d * A) - (n + 1) * (n * V - d * C)

section
variable {d₁ n τ Z a V A C d₂ b₂₁ b₂₃ b₃₁ b₃₂ d₃ Y : ℝ}

theorem Prods.r (P : Prods d₁ n β τ Z a V A C) (τ1 : τ < 1) (B : 0 < 1 - β * (1 - τ)) : n * a - d₁ * A ≤ 0 := by
  have h := mul_nonneg B.le P.y
  have := P.T
  by_contra hn
  linarith [mul_pos (sub_pos.2 τ1) (not_le.1 hn)]

/-- `3` is on the same side of the hub as the cap `5`. -/
theorem Prods.w (P : Prods d₁ n β τ Z a V A C) (d0 : 0 < d₁) (n0 : 0 < n) (τ1 : τ < 1) (B : 0 < 1 - β * (1 - τ)) : 0 < n * Z - d₁ * a := by
  have h1 := mul_nonneg d0.le (neg_nonneg.2 (P.r τ1 B))
  have h2 := mul_nonneg (by linarith : 0 ≤ n + 1) P.y
  have := P.Q
  have := P.len
  by_contra hn
  linarith [mul_nonneg n0.le (neg_nonneg.2 (not_lt.1 hn))]

/-- `2` is above the hub in the view `-r`. -/
theorem Prods.lt (P : Prods d₁ n β τ Z a V A C) (d0 : 0 < d₁) (n0 : 0 < n) (τ1 : τ < 1) (B : 0 < 1 - β * (1 - τ)) : a < C := by
  have r := P.r τ1 B
  have h1 := mul_nonneg d0.le (neg_nonneg.2 r)
  have h3 := mul_nonneg n0.le P.J
  have w := P.w d0 n0 τ1 B
  have q := P.Q
  have T := P.T
  by_contra hn
  have h4 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ n + 1) d0.le) (sub_nonneg.2 (not_lt.1 hn))
  have r0 : n * a - d₁ * A = 0 := le_antisymm r (nonneg_of_mul_nonneg_right (a := d₁) (by linarith) d0)
  have y0 : n * V - d₁ * C ≤ 0 := by
    rw [r0] at T
    by_contra h
    linarith [mul_pos B (not_le.1 h)]
  have y1 : n * V - d₁ * C = 0 := le_antisymm y0 P.y
  rw [r0, y1] at q
  have e : (n + 1) * d₁ * (a - C) = d₁ * (n * a - d₁ * A) - n * ((n + 1) * V - Z - d₁ * a) - ((n * Z - d₁ * a) + d₁ * (n * a - d₁ * A) - (n + 1) * (n * V - d₁ * C)) := by ring
  rw [r0, y1] at e
  linarith

/-- The products with the direction `r - (a / Z) w`, which is perpendicular to `w`. -/
theorem Prods.perp (P : Prods d₁ n β τ Z a V A C) (d0 : 0 < d₁) (n0 : 0 < n) (τ1 : τ < 1) (B : 0 < 1 - β * (1 - τ)) : d₁ * (A * Z - a * a) ≤ (n + 1) * (C * Z - a * V) := by
  have h1 := mul_nonneg (P.w d0 n0 τ1 B).le P.J
  have h2 := mul_nonneg P.Z0.le P.Q
  exact le_of_mul_le_mul_left (a := d₁) (by linarith) d0

theorem Prods.corner (P : Prods d₁ n β τ Z a V A C) (d0 : 0 < d₁) (n0 : 0 < n) (τ1 : τ < 1) (B : 0 < 1 - β * (1 - τ)) : 0 < C * Z - a * V :=
  pos_of_mul_pos_right ((mul_pos d0 P.G).trans_le (P.perp d0 n0 τ1 B)) (by linarith)

/-- The cap `4` is above the hub when `3` is at the level of the hub. -/
theorem Prods.cap (P : Prods d₁ n β τ Z a V A C) (d0 : 0 < d₁) (n0 : 0 < n) (τ1 : τ < 1) (B : 0 < 1 - β * (1 - τ)) {ω : ℝ} (ω0 : 0 < ω) (h : (n + 1) * b₃₁ < d₁ * ω) :
    b₃₁ * (A * Z - a * a) < ω * (C * Z - a * V) := by
  have h1 := mul_le_mul_of_nonneg_left (P.perp d0 n0 τ1 B) ω0.le
  have h2 := mul_lt_mul_of_pos_right h P.G
  exact lt_of_mul_lt_mul_left (a := n + 1) (by linarith) (by linarith)

/-- The outer face `136` is hidden until `3` is at the level of the hub. -/
theorem Prods.bound (P : Prods d₁ n β τ Z a V A C) (d0 : 0 < d₁) (n0 : 0 < n) (β0 : 0 < β) (β1 : β ≤ 1) (h2 : 0 < d₂) (h23 : 0 < b₂₃) (hn : n ≤ d₁ * β) (w : 0 < n * Z - d₁ * a)
    (hM : (b₂₁ + b₂₃ - d₂) * Z + b₂₁ * a - (b₂₁ * β - d₂) * V ≤ (1 - d₂ + b₂₁ + b₂₃) * (Z + a - β * V)) : d₂ * a < β * Z := by
  have a1 : a < β * V := by
    have J := mul_nonneg n0.le P.J
    refine lt_of_mul_lt_mul_left (a := (n + 1) * d₁) ?_ (by positivity)
    have := mul_nonneg (by linarith : 0 ≤ n + 1) (mul_nonneg (sub_nonneg.2 hn) P.V0.le)
    linarith
  have h := mul_pos (sub_pos.2 a1) (by have := mul_nonneg h2.le (sub_nonneg.2 β1); positivity : 0 < β * (1 + b₂₃) + d₂ * (1 - β))
  have h' := mul_le_mul_of_nonneg_left hM β0.le
  linarith

/-- A linear function that is positive at the end passes the level `0` while another one is positive. -/
theorem crossing {p0 p1 m0 m1 T : ℝ} (T0 : 0 < T) (h1 : p0 ≤ 0) (h2 : 0 < p0 + T * p1) (h3 : 0 < m0) (h4 : 0 < m0 + T * m1) : ∃ t, 0 < t ∧ t < T ∧ 0 < p0 + t * p1 ∧ p0 + t * p1 < m0 + t * m1 := by
  have q : 0 < p1 := pos_of_mul_pos_right (a := T) (by linarith) T0.le
  obtain ⟨δ, δ0, hδ⟩ := exists_between (lt_min h2 (lt_min h3 h4))
  rw [lt_min_iff, lt_min_iff] at hδ
  obtain ⟨t, ht⟩ : ∃ t, p1 * t = δ - p0 := ⟨_, mul_div_cancel₀ _ q.ne'⟩
  have t0 : 0 < t := pos_of_mul_pos_right (a := p1) (by linarith) q.le
  have t1 : t < T := lt_of_mul_lt_mul_left (a := p1) (by linarith) q.le
  have e : p0 + t * p1 = δ := by linarith
  refine ⟨t, t0, t1, by linarith, ?_⟩
  rw [e]
  refine lt_of_mul_lt_mul_left (a := T) ?_ T0.le
  linarith [mul_pos (sub_pos.2 t1) (sub_pos.2 hδ.2.1), mul_pos t0 (sub_pos.2 hδ.2.2)]

/-- The angle at `1` between the hub and `2` is acute, by a condition for the numbers. Here `h = 1 - β`, `β = s + κ`, `Y = ⟪y, y⟫`. The last hypothesis but one says that the cap `4` is not above the hub in the view `-r`. -/
theorem Prods.acute (P : Prods d₁ n β τ Z a V A C) {s κ : ℝ} (n0 : 0 < n) (hβ : β = s + κ) (κ0 : 0 < κ) (β0 : 0 ≤ β) (β1 : β ≤ 1) (lt : a < C) (h31 : 0 < b₃₁) (h32 : d₃ < b₃₂)
    (q : κ * Y ≤ C) (hW : 0 ≤ (b₃₁ + b₃₂ - d₃) * a + b₃₁ * A - (b₃₁ * β + b₃₂) * C) (h : (b₃₁ * (1 - β) * s - d₃ * κ) * n ≤ b₃₁ * (1 - β) * κ * d₁) :
    0 < a + (1 - β) * V + A + (1 - β) * C - β * C - β * (1 - β) * Y := by
  by_contra hn
  have C0 := P.a0.trans lt
  have h1 := mul_nonneg h31.le (neg_nonneg.2 (not_lt.1 hn))
  have h2 := mul_pos (sub_pos.2 h32) (sub_pos.2 lt)
  -- `d₃ C < b₃₁ h B` with `B = β Y - C - V`
  have h3 : d₃ * C < b₃₁ * (1 - β) * (β * Y - C - V) := by linarith
  have bh := mul_nonneg h31.le (sub_nonneg.2 β1)
  have h4 : d₃ * κ * C < b₃₁ * (1 - β) * (s * C - κ * V) := by
    have := mul_lt_mul_of_pos_left h3 κ0
    have := mul_nonneg bh (mul_nonneg β0 (sub_nonneg.2 q))
    rw [hβ] at *
    linarith
  have h5 := mul_lt_mul_of_pos_left h4 n0
  have h6 := mul_le_mul_of_nonneg_right h C0.le
  have h7 := mul_nonneg (mul_nonneg bh κ0.le) P.y
  linarith

end

/-! ### The products of a solid that is not locally Rupert -/

/-- The direction `r` in the basis of `rows`. -/
theorem turn_eq (β s : ℝ) : turn x β = turn x s + (β - s) • (x 3 - x 2) := by simp only [turn, view]; module

theorem turn_ne (F : Frame x d b e f g) (c : ℝ) : turn x β - c • (x 3 - x 0) ≠ 0 := by
  intro h
  have h' : ⟪e, turn x β⟫ - c * ⟪e, x 3 - x 0⟫ = 0 := by rw [← real_inner_smul_right, ← inner_sub_right, h, inner_zero_right]
  rw [inner_turn, F.e1, F.e2, F.e3] at h'
  linarith

theorem prods (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (hβ : d 1 * β = b 1 2) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 < d 2) (h3 : d 3 < 1)
    (hL : 0 ≤ ⟪x 5 - x 0, x 2 - x 5⟫) :
    Prods (d 1) (D d b 1 2 3 - 1) β (b 2 3 / d 2) ⟪x 3 - x 0, x 3 - x 0⟫ ⟪x 3 - x 0, turn x β⟫ ⟪x 3 - x 0, x 3 - x 2⟫ ⟪turn x β, turn x β⟫ ⟪turn x β, x 3 - x 2⟫ := by
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have D1 := F.T.ci.D0
  have h2 := lt_of_fold F h12
  have h32 : d 3 < b 3 2 := one_lt_of_fold F.T.jk h23.le F.T.cj.b1 F.T.ck.b1
  have S := exists_turn F h2
  have R := rows hS F hN h3 h2 S
  have κ0 : 0 < β - d 2 / b 2 1 := pos_of_mul_pos_right (a := d 1) (by linarith [S.c0]) d1.le
  have hτ : d 2 * (b 2 3 / d 2) = b 2 3 := mul_div_cancel₀ _ d2.ne'
  have τ1 : b 2 3 / d 2 < 1 := (div_lt_one d2).2 h23
  -- the products with the cap `5`
  have k : ∀ m, D d b 1 2 3 * ⟪x 5 - x 0, m⟫ = (D d b 1 2 3 - 1) * ⟪x 3 - x 0, m⟫ - d 1 * ⟪turn x β, m⟫ := fun m => by
    rw [real_inner_comm, (coords_r F hβ m).2.2.1, real_inner_comm m, real_inner_comm m]
  have c1 := real_inner_comm (x 3 - x 0) (turn x β)
  have Z0 := R.Z0
  refine ⟨Z0, R.V0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [turn_eq β (d 2 / b 2 1), inner_add_right, real_inner_smul_right]
    linarith [R.p0, mul_pos κ0 R.V0]
  · have h := real_inner_self_pos.2 (turn_ne F (β := β) (⟪x 3 - x 0, turn x β⟫ / ⟪x 3 - x 0, x 3 - x 0⟫))
    generalize hc : ⟪x 3 - x 0, turn x β⟫ / ⟪x 3 - x 0, x 3 - x 0⟫ = c at h
    have hc' : c * ⟪x 3 - x 0, x 3 - x 0⟫ = ⟪x 3 - x 0, turn x β⟫ := by rw [← hc]; exact div_mul_cancel₀ _ Z0.ne'
    rw [inner_sub_left, inner_sub_right (turn x β) (turn x β), inner_sub_right (c • (x 3 - x 0)) (turn x β), real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, c1] at h
    have h' := mul_pos h Z0
    have e1 : ⟪turn x β, turn x β⟫ * ⟪x 3 - x 0, x 3 - x 0⟫ - ⟪x 3 - x 0, turn x β⟫ * ⟪x 3 - x 0, turn x β⟫ =
        (⟪turn x β, turn x β⟫ - c * ⟪x 3 - x 0, turn x β⟫ - (c * ⟪x 3 - x 0, turn x β⟫ - c * (c * ⟪x 3 - x 0, x 3 - x 0⟫))) * ⟪x 3 - x 0, x 3 - x 0⟫ := by
      rw [← hc']; ring
    rw [e1]
    refine lt_of_lt_of_eq h' ?_
    ring
  · have h := mul_pos (mul_pos D1 D1) (real_inner_self_pos.2 (sub_ne_zero.2 (hS.injective.ne (show (5 : Fin 7) ≠ 0 by decide))))
    have k3 := k (x 3 - x 0)
    have kr := k (turn x β)
    have k5 := k (x 5 - x 0)
    rw [real_inner_comm (x 5 - x 0) (x 3 - x 0), real_inner_comm (x 5 - x 0) (turn x β)] at k5
    rw [c1] at k3
    rw [← k3, ← kr]
    refine lt_of_lt_of_eq h ?_
    linear_combination D d b 1 2 3 * k5
  · rw [← k]; exact mul_nonneg D1.le (inner_cap_nonneg F.T.rot.rot.swap hS.injective hN h32.le)
  · obtain ⟨-, o2, -, -⟩ := interval F.T hS.injective hN h32 (s := b 2 3 / d 2) (le_of_mul_le_mul_left (a := d 2) (by
      have := F.T.jk
      have e : d 2 * (b 3 2 * (b 2 3 / d 2)) = b 2 3 * b 3 2 := by linear_combination b 3 2 * hτ
      rw [e]; exact this.le) d2) τ1.le hτ.le
    have v1 : view x 1 2 3 (1 - b 2 3 / d 2) (b 2 3 / d 2) = (-(1 - b 2 3 / d 2)) • turn x β + (-(1 - β * (1 - b 2 3 / d 2))) • (x 3 - x 2) := by simp only [turn, view]; module
    have o2' := mul_nonneg D1.le o2
    rw [k, v1] at o2'
    simp only [inner_add_right, real_inner_smul_right] at o2'
    refine o2'.trans_eq ?_; ring
  · have h := mul_nonneg D1.le (sub_nonneg.2 (cap_not_below hS F hN h3 h2))
    rw [mul_sub, (coords_r F hβ _).2.2.1, (coords_r F hβ _).2.1] at h
    linarith
  · have h := mul_nonneg D1.le (mul_nonneg D1.le hL)
    have e1 : D d b 1 2 3 * ⟪x 5 - x 0, x 2 - x 5⟫ = ⟪x 5 - x 0, x 3 - x 0⟫ + d 1 * ⟪x 5 - x 0, turn x β⟫ - D d b 1 2 3 * ⟪x 5 - x 0, x 3 - x 2⟫ := by
      rw [diff _ 2 5, mul_sub, (coords_r F hβ _).2.2.1, (coords_r F hβ _).2.1]; ring
    rw [e1] at h
    have k1 := k (x 3 - x 0)
    have k2 := k (turn x β)
    have k3 := k (x 3 - x 2)
    rw [c1] at k1
    rw [← k1, ← k2, ← k3]
    refine h.trans_eq ?_; ring

/-! ### The view in which `3` is at the level of the hub -/

/-- The products with the views `-r + t w - ε (x 2 - x 0)`. -/
theorem inner_path (m : ℝ³) (t ε : ℝ) : ⟪m, -turn x β + t • (x 3 - x 0) - ε • (x 2 - x 0)⟫ = -⟪m, turn x β⟫ + t * ⟪m, x 3 - x 0⟫ - ε * ⟪m, x 2 - x 0⟫ := by
  rw [inner_sub_right m (-turn x β + t • (x 3 - x 0)), inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right]

theorem path_coords (F : Frame x d b e f g) (t ε : ℝ) : ⟪e, -turn x β + t • (x 3 - x 0) - ε • (x 2 - x 0)⟫ = -1 ∧ ⟪f, -turn x β + t • (x 3 - x 0) - ε • (x 2 - x 0)⟫ = β - ε ∧
    ⟪g, -turn x β + t • (x 3 - x 0) - ε • (x 2 - x 0)⟫ = 1 - β + t := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_path, inner_turn, F.e1, F.e2, F.e3]; ring
  · rw [inner_path, inner_turn, F.f1, F.f2, F.f3]; ring
  · rw [inner_path, inner_turn, F.g1, F.g2, F.g3]; ring

/-- `3` is at the level of the hub before the face `024` is hidden. -/
theorem level_row (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (hβ : d 1 * β = b 1 2) (β1 : β ≤ 1) (h2 : d 2 < b 2 1 * β) (h3 : d 3 < 1)
    (h : d 2 * ⟪x 3 - x 0, turn x β⟫ < β * ⟪x 3 - x 0, x 3 - x 0⟫) : ⟪x 3 - x 0, turn x β⟫ ≤ (d 3 / b 3 1 - (1 - β)) * ⟪x 3 - x 0, x 3 - x 0⟫ := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have b31 := F.T.ck.b0
  have b13 := F.T.ci.b1
  have b21 := F.T.cj.b0
  have Z0 : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hS.injective.ne (by decide)))
  have K0 : 0 < d 3 / b 3 1 - (1 - β) := by
    have h1 := folds F.T.rot hS.injective hN
    have h2 : d 2 / b 2 1 < β := by rw [div_lt_iff₀ b21]; linarith
    linarith
  have K1 : d 3 / b 3 1 - (1 - β) < b 1 3 / d 1 - (1 - β) := by
    have : d 3 / b 3 1 < b 1 3 / d 1 := by rw [div_lt_div_iff₀ b31 d1]; linarith [F.T.ik]
    linarith
  obtain ⟨t, t0, t1⟩ := exists_between (lt_min ((lt_div_iff₀ Z0).2 hlt) K1)
  rw [lt_min_iff, lt_div_iff₀ Z0] at t1
  have t2 : 0 < t := K0.trans t0
  have g1 : d 3 < b 3 1 * (1 - β + t) := by
    have : d 3 / b 3 1 < 1 - β + t := by linarith
    rw [div_lt_iff₀ b31] at this; linarith
  have g2 : d 1 * (1 - β + t) < b 1 3 := by
    have : 1 - β + t < b 1 3 / d 1 := by linarith [t1.2]
    rw [lt_div_iff₀ d1] at this; linarith
  have g3 : d 2 * t < β := lt_of_mul_lt_mul_right (a := ⟪x 3 - x 0, x 3 - x 0⟫) (by linarith [mul_lt_mul_of_pos_left t1.1 d2]) Z0.le
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, ε0, a1, a2, a3, a4, a5⟩ := (pos.and
    ((ev0 (f := fun ε => -(-⟪x 3 - x 0, turn x β⟫ + t * ⟪x 3 - x 0, x 3 - x 0⟫ - ε * ⟪x 3 - x 0, x 2 - x 0⟫)) (by fun_prop) (by simp only [zero_mul]; linarith [t1.1])).and
    ((ev0 (f := fun ε => t - ε) (by fun_prop) (by linarith)).and
    ((ev0 (f := fun ε => b 2 1 * (β - ε) - d 2) (by fun_prop) (by simp only [sub_zero]; linarith)).and
    ((ev0 (f := fun ε => β - ε - d 2 * (t - ε)) (by fun_prop) (by simp only [sub_zero]; linarith)).and
      (ev0 (f := fun ε => 1 - β + t - d 3 * (t - ε)) (by fun_prop) (by simp only [sub_zero]; linarith [mul_pos (sub_pos.2 h3) t2]))))))).exists
  obtain ⟨e0, f0, g0⟩ := path_coords (β := β) F t ε
  have val := fun m => inner_path (x := x) (β := β) m t ε
  set u := -turn x β + t • (x 3 - x 0) - ε • (x 2 - x 0) with hu
  have O : HasOutline x u ![0, 3, 1, 2] := by
    apply outline_corner hS F <;> simp only [e0, f0, g0] <;> linarith [mul_pos d1 ε0]
  have β2 : 0 < β - ε := pos_of_mul_pos_right (a := b 2 1) (by linarith) b21.le
  have uu := F.inner_eq u u
  rw [e0, f0, g0] at uu
  have := (diagonal (i := 3) (j := 1) (k := 2) (by decide) O hN (A := 1 - β + t) (B := β - ε) (C := 1) (by linarith) β2 one_pos (by linarith) (by rw [uu]; ring)).1
  rw [real_inner_comm, val] at this
  linarith

/-- **The hill.** With the strict inequalities. -/
theorem isLocallyRupert_of_hill (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 < d 2) (h13 : b 1 3 ≤ d 1) (h3 : d 3 < 1) (hj : 1 + b 1 3 - d 1 < d 2)
    (h : (1 + b 1 3 - d 1) * b 3 1 < d 1 * b 3 2) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have d3 := F.T.ck.d0
  have b12 := F.T.ci.b0
  have b13 := F.T.ci.b1
  have b21 := F.T.cj.b0
  have b23 := F.T.cj.b1
  have b31 := F.T.ck.b0
  have b32 := F.T.ck.b1
  obtain ⟨β, hβ⟩ : ∃ β, d 1 * β = b 1 2 := ⟨_, mul_div_cancel₀ _ d1.ne'⟩
  have β0 : 0 < β := pos_of_mul_pos_right (hβ ▸ b12) d1.le
  have β1 : β ≤ 1 := le_of_mul_le_mul_left (a := d 1) (by linarith) d1
  have h2 : d 2 < b 2 1 * β := lt_of_mul_lt_mul_left (a := d 1) (by
    have e : d 1 * (b 2 1 * β) = b 1 2 * b 2 1 := by rw [← hβ]; ring
    rw [e]; exact F.T.ij) d1.le
  have hL := cap_angle_row hS F hN h12 h23.le h3 hj
  have P := prods hS F hN hβ h12 h23 h3 hL
  have n0 : 0 < D d b 1 2 3 - 1 := sub_pos.2 (by rw [D_symm]; exact one_lt_D F.T.rot hS.injective hN)
  have hD : D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 := rfl
  have τ1 : b 2 3 / d 2 < 1 := (div_lt_one d2).2 h23
  have τ0 : 0 < b 2 3 / d 2 := div_pos b23 d2
  have B : 0 < 1 - β * (1 - b 2 3 / d 2) := by linarith [mul_nonneg (sub_nonneg.2 β1) (sub_pos.2 τ1).le]
  have w := P.w d1 n0 τ1 B
  have h2' := lt_of_fold F h12
  have hM : (b 2 1 + b 2 3 - d 2) * ⟪x 3 - x 0, x 3 - x 0⟫ + b 2 1 * ⟪x 3 - x 0, turn x β⟫ - (b 2 1 * β - d 2) * ⟪x 3 - x 0, x 3 - x 2⟫ ≤
      (1 - d 2 + b 2 1 + b 2 3) * (⟪x 3 - x 0, x 3 - x 0⟫ + ⟪x 3 - x 0, turn x β⟫ - β * ⟪x 3 - x 0, x 3 - x 2⟫) := by
    have h := (cap_not_above hS F hN h3 h2').1
    have h' : ⟪x 3 - x 0, x 6 - x 0⟫ ≤ ⟪x 3 - x 0, x 1 - x 0⟫ := by rw [inner_sub_right _ (x 6), inner_sub_right _ (x 1)]; linarith
    have := mul_le_mul_of_nonneg_left h' F.T.cj.D0.le
    rw [(coords_r F hβ _).2.2.2.1, (coords_r F hβ _).1] at this
    simp only [D] at this
    linarith
  have bd := P.bound d1 n0 β0 β1 d2 b23 (by rw [hβ, hD]; linarith) w hM
  have lr := level_row hS F hN hβ β1 h2 h3 bd
  have lt := P.lt d1 n0 τ1 B
  have co := P.corner d1 n0 τ1 B
  have ω0 : 0 < b 3 1 * β + b 3 2 := by positivity
  have cp := P.cap (b₃₁ := b 3 1) d1 n0 τ1 B ω0 (by rw [hD, ← hβ]; linarith)
  -- the cap `4` in the view `-r`
  obtain ⟨-, o4, -, -⟩ := interval F.T.rot hS.injective hN h2' (s := β) h2.le β1 hβ.le
  have o4' := mul_nonneg F.T.ck.D0.le o4
  have k4 := fun m => (coords_r F hβ m).2.2.2.2
  rw [real_inner_comm, k4, real_inner_comm (x 3 - x 0) (turn x β)] at o4'
  have kw := k4 (x 3 - x 0)
  have kr := k4 (turn x β)
  rw [real_inner_comm (x 3 - x 0) (turn x β)] at kr
  rw [real_inner_comm] at kw kr
  have D3 := F.T.ck.D0
  have m2w := (coords_r F hβ (x 3 - x 0)).2.1
  have m2r := (coords_r F hβ (turn x β)).2.1
  rw [real_inner_comm (x 3 - x 0) (turn x β)] at m2r
  rw [real_inner_comm] at m2w m2r
  have Z0 := P.Z0
  generalize hzz : ⟪x 3 - x 0, x 3 - x 0⟫ = Z at *
  generalize haa : ⟪x 3 - x 0, turn x β⟫ = a at *
  generalize ⟪x 3 - x 0, x 3 - x 2⟫ = V at *
  generalize ⟪turn x β, turn x β⟫ = A at *
  generalize ⟪turn x β, x 3 - x 2⟫ = C at *
  obtain ⟨T, hT⟩ : ∃ T, T * Z = a := ⟨_, div_mul_cancel₀ _ Z0.ne'⟩
  have T0 : 0 < T := pos_of_mul_pos_left (hT ▸ P.a0) Z0.le
  obtain ⟨t, t0, t1, t2, t3⟩ := crossing (p0 := -⟪x 4 - x 0, turn x β⟫) (p1 := ⟪x 4 - x 0, x 3 - x 0⟫) (m0 := -⟪x 2 - x 0, turn x β⟫) (m1 := ⟪x 2 - x 0, x 3 - x 0⟫) T0
    (neg_nonpos.2 (nonneg_of_mul_nonneg_right (a := D d b 3 1 2) (by rw [kr]; exact o4') D3))
    (pos_of_mul_pos_right (a := D d b 3 1 2 * Z) (by
      have e1 : D d b 3 1 2 * Z * (-⟪x 4 - x 0, turn x β⟫ + T * ⟪x 4 - x 0, x 3 - x 0⟫) = (b 3 1 * β + b 3 2) * (C * Z - a * V) - b 3 1 * (A * Z - a * a) := by
        linear_combination (-Z) * kr + T * Z * kw + ((D d b 3 1 2 - 1) * Z + b 3 1 * a - (b 3 1 * β + b 3 2) * V) * hT
      rw [e1]; linarith) (mul_pos D3 Z0).le)
    (by rw [m2r]; linarith)
    (pos_of_mul_pos_right (a := Z) (by
      have e1 : Z * (-⟪x 2 - x 0, turn x β⟫ + T * ⟪x 2 - x 0, x 3 - x 0⟫) = C * Z - a * V := by
        rw [m2w, m2r]; linear_combination (Z - V) * hT
      rw [e1]; exact co) Z0.le)
  have t4 : t * Z < a := by rw [← hT]; exact mul_lt_mul_of_pos_right t1 Z0
  have g1 : b 3 1 * (1 - β + t) < d 3 := by
    have : 1 - β + t < d 3 / b 3 1 := by
      have := lt_of_mul_lt_mul_right (t4.trans_le lr) Z0.le
      linarith
    rw [lt_div_iff₀ b31] at this; linarith
  have g3 : d 2 * t < β := lt_of_mul_lt_mul_right (a := Z) (by linarith [mul_lt_mul_of_pos_left t4 d2]) Z0.le
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, ε0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := (pos.and
    ((ev0 (f := fun ε => -(-a + t * Z - ε * ⟪x 3 - x 0, x 2 - x 0⟫)) (by fun_prop) (by simp only [zero_mul]; linarith)).and
    ((ev0 (f := fun ε => t - ε) (by fun_prop) (by linarith)).and
    ((ev0 (f := fun ε => b 2 1 * (β - ε) - d 2) (by fun_prop) (by simp only [sub_zero]; linarith)).and
    ((ev0 (f := fun ε => β - ε - d 2 * (t - ε)) (by fun_prop) (by simp only [sub_zero]; linarith)).and
    ((ev0 (f := fun ε => 1 - β + t - d 3 * (t - ε)) (by fun_prop) (by simp only [sub_zero]; linarith [mul_pos (sub_pos.2 h3) t0])).and
    ((ev0 (f := fun ε => β - ε) (by fun_prop) (by linarith)).and
    ((ev0 (f := fun ε => -⟪x 4 - x 0, turn x β⟫ + t * ⟪x 4 - x 0, x 3 - x 0⟫ - ε * ⟪x 4 - x 0, x 2 - x 0⟫) (by fun_prop) (by simp only [zero_mul]; linarith)).and
      (ev0 (f := fun ε => -⟪x 2 - x 0, turn x β⟫ + t * ⟪x 2 - x 0, x 3 - x 0⟫ - ε * ⟪x 2 - x 0, x 2 - x 0⟫ -
        (-⟪x 4 - x 0, turn x β⟫ + t * ⟪x 4 - x 0, x 3 - x 0⟫ - ε * ⟪x 4 - x 0, x 2 - x 0⟫)) (by fun_prop) (by simp only [zero_mul]; linarith)))))))))).exists
  obtain ⟨e0, f0, g0⟩ := path_coords (β := β) F t ε
  have val := fun m => inner_path (x := x) (β := β) m t ε
  set u := -turn x β + t • (x 3 - x 0) - ε • (x 2 - x 0) with hu
  have O : HasOutline x u ![4, 0, 3, 1, 2] := by
    apply outline_hill hS F <;> simp only [e0, f0, g0] <;> linarith [mul_pos d1 ε0, mul_pos d3 a6, mul_pos b32 (by linarith : 0 < 1 - β + t)]
  have l0 : ⟪x 0 - x 0, u⟫ = 0 := by simp
  refine hN (LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) O 3 fun l l1 l2 => ?_)
  fin_cases l
  · exact Or.inl (inner_lt (a := 4) (c := 2) (by rw [val, val]; linarith))
  · exact Or.inl (inner_lt (a := 0) (c := 4) (by rw [l0, val]; linarith))
  · exact Or.inl (inner_lt (a := 3) (c := 0) (by rw [l0, val, haa, hzz]; linarith))
  · exact absurd rfl l1
  · exact absurd rfl l2

/-- The other conditions of the ranking: if `x` is not locally Rupert, then two of the numbers are not too large. -/
theorem ranking (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) : b 1 3 ≤ d 1 ∧ 1 + b 1 3 ≤ d 1 + d 2 := by
  have h13 : b 1 3 ≤ d 1 := not_lt.1 fun h => hN (no_cycle F.T hS.injective (one_lt_of_fold F.T.jk h23 F.T.cj.b1 F.T.ck.b1) (lt_of_fold F h12) h)
  exact ⟨h13, not_lt.1 fun h => hN (isLocallyRupert_of_caps F.T.rot.rot.swap hS.injective h13 h23 (Or.inl (Or.inl h)))⟩

/-- `isLocallyRupert_of_hill` with the ties, and without the ranking of `1` and `3`. -/
theorem isLocallyRupert_of_hill' (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : d 3 < 1) (hj : d 1 + d 2 ≠ 1 + b 1 3)
    (h : (1 + b 1 3 - d 1) * b 3 1 < d 1 * b 3 2) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have ⟨h13, hj'⟩ := ranking hS F hN h12 h23
  have hj'' : 1 + b 1 3 - d 1 < d 2 := by
    rcases hj'.lt_or_eq with h | h
    · linarith
    · exact absurd h.symm hj
  rcases h23.eq_or_lt with e | h23
  · -- the face `016` is parallel to `23`
    have hE := not_le.1 fun h => hN (isLocallyRupert_of_similar hS F h12 h3 h)
    have h2 := lt_of_fold F h12
    have := mul_pos (sub_pos.2 ((div_lt_one F.T.cj.b0).2 h2)) (add_pos F.T.ci.d0 F.T.cj.b0)
    exact hN (FaceParallelToABaseEdge.isLocallyRupert_of_parallel F.T.rot.rot hS.injective e (Or.inr (by linarith)))
  · exact hN (isLocallyRupert_of_hill hS F h12 h23 h13 h3 hj'' h)

/-! ### The level of `1` or `3` in the view along `12` -/

section
variable {i j k p q r : Fin 7}

/-- The two comparisons of distances, for `a = 1 - ε`, `c = τ ε`. The number `s` is `1 + bij - di - dk`. -/
theorem far {di dk bij bkj ε τ : ℝ} (h1 : 0 < bkj) (ε0 : 0 < ε) (τ1 : τ < 1) (s : 0 ≤ 1 + bij - di - dk)
    (h : 0 ≤ (1 + bij - di - dk) + (bkj - bij) * ε * ((1 - dk) * τ + dk) ∧ 0 ≤ (1 + bij - di - dk) + (bkj - bij) * ε * (dk * (1 - τ) + τ)) :
    (1 + bkj * (1 - (1 - ε) - τ * ε)) * (di - bij * (1 - ε)) ≤ (1 + bij * (1 - (1 - ε) - τ * ε)) * (1 - dk + bkj * (1 - (1 - ε))) ∧
      (1 + bij * (1 - τ * ε - (1 - ε))) * (dk - bkj * (τ * ε)) ≤ (1 + bkj * (1 - τ * ε - (1 - ε))) * (1 - di + bij * (1 - τ * ε)) := by
  have g := mul_nonneg s (mul_pos h1 (mul_pos (sub_pos.2 τ1) ε0)).le
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **An acute angle at a corner of the base.** -/
theorem isLocallyRupert_of_angle (H : Tent x d b i j k p q r) (hx : Function.Injective x) (h1 : b i j ≤ d i) (hd : d i + d k < 1 + b i j ∨ d i + d k = 1 + b i j ∧ b i j ≤ b k j)
    (hl : ⟪x i - x 0, x j - x 0⟫ < ⟪x i - x 0, x i - x 0⟫) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have hV : d j < b j i := one_lt_of_fold H.ij h1 H.ci.b0 H.cj.b0
  have hk : ⟪x k - x 0, x j - x i⟫ < 0 := by
    have := inner_lt_inner H.rot hx hN hV
    rw [show x j - x i = (x j - x 0) - (x i - x 0) by abel, inner_sub_right]; linarith
  have hi : ⟪x i - x 0, x j - x i⟫ < 0 := by
    rw [show x j - x i = (x j - x 0) - (x i - x 0) by abel, inner_sub_right]; linarith
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have di := H.ci.d0
  have dk := H.ck.d0
  have b1 := H.ci.b0
  have b2 := H.ck.b1
  have N : 0 < ⟪x i - x k, x i - x k⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne hn.2.1.2.1))
  -- the direction in which we tilt
  obtain ⟨τ, τ0, τ1, hτ⟩ := FaceParallelToABaseEdge.pick_tilt (A := ⟪x i - x 0, x i - x 0⟫ - ⟪x k - x 0, x i - x 0⟫) (B := ⟪x i - x 0, x k - x 0⟫ - ⟪x k - x 0, x k - x 0⟫) (by
    have E : ⟪x i - x k, x i - x k⟫ = ⟪x i - x 0, x i - x 0⟫ - ⟪x k - x 0, x i - x 0⟫ - (⟪x i - x 0, x k - x 0⟫ - ⟪x k - x 0, x k - x 0⟫) := by
      rw [show x i - x k = (x i - x 0) - (x k - x 0) by abel, inner_sub_left, inner_sub_right _ (x i - x 0) (x k - x 0), inner_sub_right _ (x i - x 0) (x k - x 0)]; ring
    exact (E ▸ N).ne')
  have hv : ∀ (l : Fin 7) (ε : ℝ), ⟪x l - x 0, view x i j k (1 - ε) (τ * ε)⟫ =
      ⟪x l - x 0, x j - x i⟫ + ε * (⟪x l - x 0, x i - x 0⟫ - τ * ⟪x l - x 0, x k - x 0⟫) := fun l ε => by
    rw [inner_view', show x j - x i = (x j - x 0) - (x i - x 0) by abel, inner_sub_right _ (x j - x 0) (x i - x 0)]; ring
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪x i - x 0, view x i j k (1 - ε) (τ * ε)⟫ ≠ ⟪x k - x 0, view x i j k (1 - ε) (τ * ε)⟫ :=
    (FaceParallelToABaseEdge.ne_near (g := ⟪x i - x 0, x j - x i⟫ - ⟪x k - x 0, x j - x i⟫) (Or.inr hτ)).mono fun ε h h' => h (by rw [hv, hv] at h'; linarith)
  have li : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -⟪x i - x 0, view x i j k (1 - ε) (τ * ε)⟫ := by
    simp only [hv]; exact ev0 (by fun_prop) (by simpa using hi)
  have lk : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -⟪x k - x 0, view x i j k (1 - ε) (τ * ε)⟫ := by
    simp only [hv]; exact ev0 (by fun_prop) (by simpa using hk)
  have hs : 0 ≤ 1 + b i j - d i - d k := by rcases hd with h | h <;> linarith [h]
  have hQ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ (1 + b i j - d i - d k) + (b k j - b i j) * ε * ((1 - d k) * τ + d k) ∧ 0 ≤ (1 + b i j - d i - d k) + (b k j - b i j) * ε * (d k * (1 - τ) + τ) := by
    rcases hd with h | ⟨h, h'⟩
    · filter_upwards [ev0 (f := fun ε => (1 + b i j - d i - d k) + (b k j - b i j) * ε * ((1 - d k) * τ + d k)) (by fun_prop) (by simp only [mul_zero, zero_mul, add_zero]; linarith),
        ev0 (f := fun ε => (1 + b i j - d i - d k) + (b k j - b i j) * ε * (d k * (1 - τ) + τ)) (by fun_prop) (by simp only [mul_zero, zero_mul, add_zero]; linarith)] with ε g1 g2
      exact ⟨g1.le, g2.le⟩
    · filter_upwards [pos] with ε e0
      have g := mul_nonneg (sub_nonneg.2 h') e0.le
      have k1 : 0 ≤ (1 - d k) * τ + d k := by linarith [mul_pos dk (sub_pos.2 τ1)]
      have k2 : 0 ≤ d k * (1 - τ) + τ := by linarith [mul_pos dk (sub_pos.2 τ1)]
      exact ⟨add_nonneg hs (mul_nonneg g k1), add_nonneg hs (mul_nonneg g k2)⟩
  have base : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Inside d j (1 - ε) (τ * ε) ∧ b i j * (1 - ε) < d i ∧ b k j * (τ * ε) < d k ∧ d j * (1 - ε) < b j i ∧ d j * (τ * ε) < b j k := by
    filter_upwards [pos, ev0 (f := fun ε => 1 - ε) (by fun_prop) (by simp), ev0 (f := fun ε => 1 - d j * (1 - (1 - ε) - τ * ε)) (by fun_prop) (by simp),
      ev0 (f := fun ε => d k - b k j * (τ * ε)) (by fun_prop) (by simpa using dk), ev0 (f := fun ε => b j k - d j * (τ * ε)) (by fun_prop) (by simpa using H.cj.b1)]
      with ε e0 e1 e2 e3 e4
    refine ⟨⟨e1, mul_pos τ0 e0, by linarith [mul_pos (sub_pos.2 τ1) e0], by linarith⟩, ?_, by linarith, ?_, by linarith⟩
    · linarith [mul_pos b1 e0]
    · linarith [mul_pos H.cj.d0 e0]
  obtain ⟨ε, ⟨hI, a1, a2, a3, a4⟩, hQ, li, lk, ne, ε0⟩ := (base.and (hQ.and (li.and (lk.and (ne.and pos))))).exists
  obtain ⟨D1, D2⟩ := far b2 ε0 τ1 hs hQ
  rcases lt_or_gt_of_ne ne with g | g
  · refine hN (level_i H.swap hx hI.symm a2 a1 a4 a3 ?_ ?_ D2) <;> rw [view_symm]
    · linarith
    · exact g
  · exact hN (level_i H hx hI a1 a2 a3 a4 (by linarith) g D1)

end

/-! ### Other numberings -/

theorem cap_numbers {i j k p : Fin 7} (C : Cap x d b i j k p) : IsCapWithNumbers x i j k p (d i) (b i j) (b i k) := by
  have h := C.eq
  have e : (1 + b i j + b i k - d i) = D d b i j k := by simp only [D]; ring
  have e2 : D d b i j k • x p = D d b i j k • (x p - x 0) + D d b i j k • x 0 := by module
  rw [IsCapWithNumbers, e, e2, h]
  simp only [D]; module

theorem image_comp (π : Equiv.Perm (Fin 7)) : univ.image (x ∘ π) = univ.image x := by
  rw [← image_image, image_univ_equiv]

/-- `isLocallyRupert_of_similar` for the numbering `1, 3, 2`. -/
theorem similar_132 (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 3 ≤ d 1) (h3 : d 2 < 1) (h : b 1 2 - b 3 2 ≤ (1 - d 3 / b 3 1) * (d 1 + b 3 1)) : IsLocallyRupert (univ.image x) := by
  have T := F.T.rot.rot.swap
  rw [← image_comp s23]
  exact tricappedWithTwoSimilarCapsIsLocallyRupert (x ∘ s23) (d 1) (b 1 3) (b 1 2) (d 3) (b 3 1) (b 3 2) (d 2) (b 2 1) (b 2 3) hS.s23 (cap_numbers T.ci :) (cap_numbers T.cj :) (cap_numbers T.ck :) h12 h3 h

/-- `isLocallyRupert_of_similar` for the numbering `2, 3, 1`. -/
theorem similar_231 (hS : Solid x) (F : Frame x d b e f g) (h12 : b 2 3 ≤ d 2) (h3 : d 1 < 1) (h : b 2 1 - b 3 1 ≤ (1 - d 3 / b 3 2) * (d 2 + b 3 2)) : IsLocallyRupert (univ.image x) := by
  have T := F.T.rot.rot
  rw [← image_comp s12, ← image_comp s23]
  exact tricappedWithTwoSimilarCapsIsLocallyRupert ((x ∘ s12) ∘ s23) (d 2) (b 2 3) (b 2 1) (d 3) (b 3 2) (b 3 1) (d 1) (b 1 2) (b 1 3) hS.s12.s23 (cap_numbers T.ci :) (cap_numbers T.cj :) (cap_numbers T.ck :) h12 h3 h

/-! ### Two outer faces that are closer to the hub -/

/-- The angle at `1` between the hub and `2` is acute. -/
theorem acute_corner (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (hβ : d 1 * β = b 1 2) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 < d 2) (h3 : d 3 < 1) (hj : 1 + b 1 3 - d 1 < d 2)
    {s κ : ℝ} (hs : s = d 2 / b 2 1) (hκ : β = s + κ) (h : (b 3 1 * (1 - β) * s - d 3 * κ) * (b 1 2 + b 1 3 - d 1) ≤ b 3 1 * (1 - β) * κ * d 1) :
    ⟪x 1 - x 0, x 2 - x 0⟫ < ⟪x 1 - x 0, x 1 - x 0⟫ := by
  subst hs
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have h2 := lt_of_fold F h12
  have β0 : 0 < β := pos_of_mul_pos_right (hβ ▸ F.T.ci.b0) d1.le
  have β1 : β ≤ 1 := le_of_mul_le_mul_left (a := d 1) (by linarith) d1
  have S := exists_turn F h2
  have R := rows hS F hN h3 h2 S
  have κe : κ = β - d 2 / b 2 1 := by linarith
  have κ0 : 0 < κ := pos_of_mul_pos_right (a := d 1) (by rw [κe]; linarith [S.c0]) d1.le
  have P := prods hS F hN hβ h12 h23 h3 (cap_angle_row hS F hN h12 h23.le h3 hj)
  have n0 : 0 < D d b 1 2 3 - 1 := sub_pos.2 (by rw [D_symm]; exact one_lt_D F.T.rot hS.injective hN)
  have τ1 : b 2 3 / d 2 < 1 := (div_lt_one d2).2 h23
  have τ0 : 0 < b 2 3 / d 2 := div_pos F.T.cj.b1 d2
  have B : 0 < 1 - β * (1 - b 2 3 / d 2) := by linarith [mul_nonneg (sub_nonneg.2 β1) (sub_pos.2 τ1).le]
  have q : κ * ⟪x 3 - x 2, x 3 - x 2⟫ ≤ ⟪turn x β, x 3 - x 2⟫ := by
    rw [turn_eq β (d 2 / b 2 1), inner_add_left, real_inner_smul_left, κe]; linarith [R.q0]
  have bs : b 2 1 * (d 2 / b 2 1) = d 2 := S.hs
  obtain ⟨-, o4, -, -⟩ := interval F.T.rot hS.injective hN h2 (s := β) (by linarith [mul_pos F.T.cj.b0 (sub_pos.2 (by linarith : d 2 / b 2 1 < β))]) β1 hβ.le
  have o4' := mul_nonneg F.T.ck.D0.le o4
  rw [real_inner_comm, (coords_r F hβ _).2.2.2.2, real_inner_comm (x 3 - x 0) (turn x β)] at o4'
  have fin := P.acute (b₃₁ := b 3 1) (b₃₂ := b 3 2) (d₃ := d 3) n0 hκ κ0 β0.le β1 (P.lt d1 n0 τ1 B) F.T.ck.b0 (one_lt_of_fold F.T.jk h23.le F.T.cj.b1 F.T.ck.b1) q
    (by simp only [D] at o4'; linarith) (by simp only [D]; linarith)
  have k1 := coords_r F hβ (x 1 - x 0)
  have k3 := (coords_r F hβ (x 3 - x 0)).1
  have kr := (coords_r F hβ (turn x β)).1
  have ky := (coords_r F hβ (x 3 - x 2)).1
  rw [real_inner_comm] at k3 kr ky
  rw [real_inner_comm (x 3 - x 0) (turn x β)] at kr
  rw [real_inner_comm (x 3 - x 0) (x 3 - x 2), real_inner_comm (turn x β) (x 3 - x 2)] at ky
  rw [k1.2.1, k1.1, kr, ky]
  linarith

/-- The distance condition of `isLocallyRupert_of_angle` follows if the other criteria fail. -/
theorem distance {d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ s : ℝ} (d30 : 0 < d₃) (b310 : 0 < b₃₁) (h31 : d₃ < b₃₁) (h32 : d₃ < b₃₂) (f23 : d₂ * d₃ < b₂₃ * b₃₂)
    (h13 : b₁₃ ≤ d₁) (hj : 1 + b₁₃ - d₁ < d₂) (hs : b₂₁ * s = d₂) (s1 : d₁ * s < b₁₂) (hE : (1 - s) * (d₁ + b₂₁) < b₁₃ - b₂₃) (h : d₁ * b₃₂ ≤ (1 + b₁₃ - d₁) * b₃₁)
    (h' : d₁ < 1 ∧ (1 - d₃ / b₃₂) * (d₂ + b₃₂) < b₂₁ - b₃₁ ∨ d₂ < 1 ∧ (1 - d₃ / b₃₁) * (d₁ + b₃₁) < b₁₂ - b₃₂) : d₁ + d₃ < 1 + b₁₂ := by
  have b320 := d30.trans h32
  rcases h' with ⟨h1, g⟩ | ⟨h2, g⟩
  · have e1 : b₃₂ * (d₃ / b₃₂) = d₃ := mul_div_cancel₀ _ b320.ne'
    have g1 : d₂ * (d₃ / b₃₂) < b₂₃ := by rw [← mul_div_assoc, div_lt_iff₀ b320]; exact f23
    linarith
  · have e1 : b₃₁ * (d₃ / b₃₁) = d₃ := mul_div_cancel₀ _ b310.ne'
    have g1 : d₁ * (d₃ / b₃₁) < 1 := by
      rw [← mul_div_assoc, div_lt_one b310]
      have k1 := mul_le_mul_of_nonneg_right h d30.le
      have k2 := mul_lt_mul_of_pos_right hj (mul_pos b310 d30)
      have k3 := mul_lt_mul_of_pos_right h2 (mul_pos b310 d30)
      have k4 := mul_lt_mul_of_pos_left h32 b310
      exact lt_of_mul_lt_mul_right (a := b₃₂) (by linarith) b320.le
    linarith

theorem isLocallyRupert_of_close (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : d 3 < 1) (h' : d 1 < 1 ∨ d 2 < 1) (hj : d 1 + d 2 ≠ 1 + b 1 3)
    {s β' κ : ℝ} (hs : s = d 2 / b 2 1) (hβ' : β' = b 1 2 / d 1) (hκ : κ = β' - s) (h : (b 3 1 * (1 - β') * s - d 3 * κ) * (b 1 2 + b 1 3 - d 1) ≤ b 3 1 * (1 - β') * κ * d 1) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have d1 := F.T.ci.d0
  have h1 := not_lt.1 fun h => hN (isLocallyRupert_of_hill' hS F h12 h23 h3 hj h)
  have ⟨h13, hj'⟩ := ranking hS F hN h12 h23
  have hj'' : 1 + b 1 3 - d 1 < d 2 := by
    rcases hj'.lt_or_eq with h | h
    · linarith
    · exact absurd h.symm hj
  have h2 := lt_of_fold F h12
  have S := exists_turn F h2
  rw [← hs] at S
  have hE := not_le.1 fun h => hN (isLocallyRupert_of_similar hS F h12 h3 h)
  rw [← hs] at hE
  have hβ : d 1 * β' = b 1 2 := by rw [hβ']; exact mul_div_cancel₀ _ d1.ne'
  have h23' : b 2 3 < d 2 := by
    rcases h23.eq_or_lt with e | h
    · have := mul_pos (sub_pos.2 S.s1) (add_pos d1 F.T.cj.b0)
      exact absurd (FaceParallelToABaseEdge.isLocallyRupert_of_parallel F.T.rot.rot hS.injective e (Or.inr (by linarith))) hN
    · exact h
  have hd := distance F.T.ck.d0 F.T.ck.b0 (one_lt_of_fold F.T.ik h13 F.T.ci.b1 F.T.ck.b0) (one_lt_of_fold F.T.jk h23 F.T.cj.b1 F.T.ck.b1) F.T.jk h13 hj'' S.hs (by linarith [S.c0, S.hc]) hE h1
    (h'.imp (fun h => ⟨h, not_le.1 fun g => hN (similar_231 hS F h23 h g)⟩) fun h => ⟨h, not_le.1 fun g => hN (similar_132 hS F h13 h g)⟩)
  exact hN (isLocallyRupert_of_angle F.T hS.injective h12 (Or.inl hd) (acute_corner hS F hN hβ h12 h23' h3 hj'' hs (by linarith) h))

/-! ### The theorems -/

theorem _root_.MinimalityExtra.tricappedWithHillAtTheLevelOfACornerIsLocallyRupert : TricappedWithHillAtTheLevelOfACornerIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h12 h23 h3 hj h
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  exact isLocallyRupert_of_hill' hS F h12 h23 h3 hj h

theorem _root_.MinimalityExtra.tricappedWithAnAcuteAngleIsLocallyRupert : TricappedWithAnAcuteAngleIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₃ b₃₁ b₃₂ hS c1 c3 h12 hd hl
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  rcases hl with e | hl
  · by_contra hN
    obtain ⟨-, -, -, hi⟩ := FaceParallelToABaseEdge.heights F.T hS.injective hN e
    rw [show x 2 - x 1 = (x 2 - x 0) - (x 1 - x 0) by abel, inner_sub_right] at hi
    exact hN (isLocallyRupert_of_angle F.T hS.injective h12 hd (by linarith))
  · exact isLocallyRupert_of_angle F.T hS.injective h12 hd hl

theorem _root_.MinimalityExtra.tricappedWithTwoCloseOuterFacesIsLocallyRupert : TricappedWithTwoCloseOuterFacesIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 s h κ h12 h23 h3 h' hj hh
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  exact isLocallyRupert_of_close hS F h12 h23 h3 h' hj rfl rfl rfl hh

/-! ### Examples -/

/-- An example for `TricappedWithHillAtTheLevelOfACornerIsLocallyRupert` and `TricappedWithAnAcuteAngleIsLocallyRupert`. -/
noncomputable def ex1 : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[4 / 15, 8 / 15, -1 / 15], !₂[-6 / 5, 1, 4 / 5], !₂[5 / 7, -4 / 7, 2 / 7]]

/-- An example for `TricappedWithTwoCloseOuterFacesIsLocallyRupert`. -/
noncomputable def ex2 : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1 / 8, 1 / 12, -1 / 24], !₂[-50 / 89, 49 / 89, 40 / 89], !₂[5 / 8, -9 / 16, 5 / 16]]

theorem ex1_solid : Solid ex1 := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], ex1 j⟫ = ⟪!₂[a, c, e], ex1 i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], ex1 j⟫ < ⟪!₂[a, c, e], ex1 i⟫)) →
      ∃ m, IsOuterNormal ex1 t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-1) (-8) ?_
  on_goal 2 => refine key _ 0 (-1) (-2) ?_
  on_goal 3 => refine key _ (-1) 0 (-4) ?_
  on_goal 4 => refine key _ (-2) 0 (-3) ?_
  on_goal 5 => refine key _ (-5) (-6) 0 ?_
  on_goal 6 => refine key _ (-4) (-5) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 1 1 (-3) ?_
  on_goal 9 => refine key _ 1 0 1 ?_
  on_goal 10 => refine key _ 2 3 3 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [ex1, inner3] <;> norm_num)

theorem ex2_solid : Solid ex2 := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], ex2 j⟫ = ⟪!₂[a, c, e], ex2 i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], ex2 j⟫ < ⟪!₂[a, c, e], ex2 i⟫)) →
      ∃ m, IsOuterNormal ex2 t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-1) (-2) ?_
  on_goal 2 => refine key _ 0 (-5) (-9) ?_
  on_goal 3 => refine key _ (-1) 0 (-3) ?_
  on_goal 4 => refine key _ (-4) 0 (-5) ?_
  on_goal 5 => refine key _ (-49) (-50) 0 ?_
  on_goal 6 => refine key _ (-9) (-10) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 1 1 (-19) ?_
  on_goal 9 => refine key _ 9 (-1) 9 ?_
  on_goal 10 => refine key _ 0 1 1 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [ex2, inner3] <;> norm_num)

theorem ex1_isLocallyRupert : IsLocallyRupert (univ.image ex1) := by
  refine tricappedWithHillAtTheLevelOfACornerIsLocallyRupert ex1 3 (5 / 2) 2 1 (5 / 4) (1 / 2) (1 / 4) 1 2 ex1_solid ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  all_goals ext l; fin_cases l <;> norm_num [ex1]

/-- The same solid, with the other theorem. -/
theorem ex1_isLocallyRupert' : IsLocallyRupert (univ.image ex1) := by
  refine tricappedWithAnAcuteAngleIsLocallyRupert ex1 3 (5 / 2) 2 (1 / 4) 1 2 ex1_solid ?_ ?_ (by norm_num) (by norm_num) (Or.inr ?_)
  on_goal 3 => simp [ex1, inner3]
  all_goals ext l; fin_cases l <;> norm_num [ex1]

theorem ex2_isLocallyRupert : IsLocallyRupert (univ.image ex2) := by
  refine tricappedWithTwoCloseOuterFacesIsLocallyRupert ex2 1 (49 / 50) (4 / 5) (9 / 10) 1 (1 / 2) (1 / 20) (3 / 20) (1 / 10) ex2_solid ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  all_goals ext l; fin_cases l <;> norm_num [ex2]

end Minimality.LevelOfACorner
