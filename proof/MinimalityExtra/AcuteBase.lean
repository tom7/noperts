module

public import MinimalityExtra.BelowRightAngles
public import MinimalityExtra.RightAngledComparison
public import MinimalityExtra.TipBelow

/-!
# The base triangle is acute, if the coordinates are below one

The solid has the type of the Septopert with all ten faces, and `q i l < 1` for `i ≠ l`. The outer normals may have negative products with the edges at the tip, and the angles and lengths are arbitrary.

- `slope_lt`, `no_valley`: `x 5` is not lower than both of its neighbors `x 0` and `x 4` on the outline.
- `outline_flat`: the view in which the face `x 0`, `x 2`, `x 4` is seen as a line. `outline_down`: a view in which the heights go down from `x 0` over `x 1`, `x 3` to `x 2`.
- `piercing_side_first`, `piercingNumberAndSideForCoordinatesBelowOne`: the piercing number and the side.
- `altitude_any_first`, `altitudeForCoordinatesBelowOneAtAnyMetric`: the view next to an altitude.
- `strict_of_guard`, `baseIsAcuteForCoordinatesBelowOne`, `exists_tip_of_acute`, `rightAngledTipExistsForCoordinatesBelowOne`: the base is acute, and the right-angled tip exists.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.AcuteBase

open TipPiercing Below

/-! ## The hidden valley -/

/-- `(p, e, z)` and `(r, w, h)` are the coordinates of `x 4` and `x 5`, `(1, α, β)` is the normal at `x 0`, and `(γ, δ, 1)` is the normal at `x 2`. The view is `(σ, ρ, 0)`. -/
theorem slope_lt {p e z r w h α β γ δ σ ρ : ℝ} (p1 : p < 1) (z1 : z < 1) (r0 : 0 < r) (r1 : r < 1) (e0 : 0 < e) (p0 : 0 < p) (h0 : 0 < h) (w0 : 0 < w) (P : 1 < p + z) (Q : 1 < r + w) (D : e * h < (p + z - 1) * (r + w - 1))
    (E1 : p + e * α + z * β = 1) (E2 : r + w * α + h * β = 1) (β1 : β < 1) (F1 : p * γ + e * δ + z = 1) (F2 : r * γ + w * δ + h < 1) (γ1 : γ < 1) (t0 : 0 < ρ) (V1 : σ + ρ * α < 0) (V2 : 0 < σ * γ + ρ * δ) : h < z := by
  by_contra! c
  have d2 := sub_nonneg.2 c
  have hQ : 0 < r + w - 1 := by linarith
  have hP : 0 < p + z - 1 := by linarith
  have d1 : e < w := by
    have a : e * h < (r + w - 1) * h := by linarith [mul_nonneg (show 0 ≤ h - (p + z - 1) by linarith) hQ.le]
    linarith [lt_of_mul_lt_mul_right a h0.le]
  have d1' := sub_pos.2 d1
  rcases le_or_gt 0 γ with g | g
  · have K : 0 < δ - α * γ := by
      refine pos_of_mul_pos_right (a := ρ) ?_ t0.le
      linarith [mul_nonneg (show 0 ≤ -(σ + ρ * α) by linarith only [V1]) g]
    have E3 : γ * (r + w * α + h * β - (p + e * α + z * β)) = 0 := by rw [E1, E2]; ring
    linarith [mul_pos d1' K, mul_nonneg d2 (sub_pos.2 γ1).le, mul_nonneg d2 (mul_nonneg g (sub_pos.2 β1).le)]
  · have g' := neg_pos.2 g
    have k1 : p * w < e * r := by
      refine lt_of_mul_lt_mul_left (a := -γ) ?_ g'.le
      have a := mul_pos e0 (sub_pos.2 F2)
      have b : (w - e) * (p * γ + e * δ + z - 1) = 0 := by rw [F1]; ring
      have b' : e * (p * γ + e * δ + z - 1) = 0 := by rw [F1]; ring
      linarith [mul_nonneg e0.le d2, mul_pos d1' (sub_pos.2 z1)]
    have k2 := mul_lt_mul_of_pos_right D r0
    have k3 := mul_lt_mul_of_pos_left k1 h0
    have k4 : h < r := by
      have a := mul_pos (sub_pos.2 z1) (mul_pos hQ r0)
      have b := mul_pos (sub_pos.2 r1) (mul_pos p0 r0)
      refine lt_of_mul_lt_mul_right (a := p * w) ?_ (mul_pos p0 w0).le
      linarith
    have k5 : 0 < (h - (1 - p)) * r - h * p := by
      refine pos_of_mul_pos_right (a := r + w - 1) ?_ hQ.le
      linarith [mul_nonneg d2 (mul_pos hQ r0).le, mul_pos (mul_pos h0 p0) (sub_pos.2 r1)]
    rcases le_total r p with l | l
    · linarith [mul_nonneg h0.le (sub_nonneg.2 l), mul_pos (sub_pos.2 p1) r0]
    · linarith [mul_nonneg (sub_pos.2 k4).le (sub_nonneg.2 l), mul_pos (sub_pos.2 r1) r0]

/-- **No valley.** `b₀`, `b₁`, `b₂` are the heights of the edges at the tip. -/
theorem no_valley {p e z r w h α β γ δ σ ρ b₀ b₁ b₂ : ℝ} (p1 : p < 1) (z1 : z < 1) (r0 : 0 < r) (r1 : r < 1) (e0 : 0 < e) (p0 : 0 < p) (h0 : 0 < h) (w0 : 0 < w) (P : 1 < p + z) (Q : 1 < r + w)
    (D : e * h < (p + z - 1) * (r + w - 1)) (E1 : p + e * α + z * β = 1) (E2 : r + w * α + h * β = 1) (β1 : β < 1) (F1 : p * γ + e * δ + z = 1) (F2 : r * γ + w * δ + h < 1) (γ1 : γ < 1) (t0 : 0 < ρ)
    (V1 : σ + ρ * α < 0) (V2 : 0 < σ * γ + ρ * δ) (hb : 0 < b₀) (hu : 0 < σ * b₀ + ρ * b₁) (k1 : r * b₀ + w * b₁ + h * b₂ ≤ p * b₀ + e * b₁ + z * b₂) (k2 : r * b₀ + w * b₁ + h * b₂ ≤ b₀) : False := by
  have l := slope_lt p1 z1 r0 r1 e0 p0 h0 w0 P Q D E1 E2 β1 F1 F2 γ1 t0 V1 V2
  have D' : 0 < z * w - e * h := by
    linarith [mul_pos (sub_pos.2 p1) (sub_pos.2 Q), mul_pos (sub_pos.2 P) (sub_pos.2 r1), mul_pos (sub_pos.2 p1) (sub_pos.2 r1)]
  have a : 0 < b₁ - α * b₀ := by
    refine pos_of_mul_pos_right (a := ρ) ?_ t0.le
    linarith [mul_pos (neg_pos.2 V1) hb]
  have e1 : h * (p + e * α + z * β - 1) * b₀ = 0 := by rw [E1]; ring
  have e2 : z * (r + w * α + h * β - 1) * b₀ = 0 := by rw [E2]; ring
  linarith [mul_pos D' a, mul_nonneg h0.le (sub_nonneg.2 k1), mul_nonneg (sub_pos.2 l).le (sub_nonneg.2 k2)]

/-! ## The outlines -/

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-- The values of the normals `g` at the vertices away from the tip. -/
theorem values (H : Solid x q t f g) :
    (q 1 0 + q 1 1 * ⟪g 0, x 1 - x 6⟫ + q 1 2 * ⟪g 0, x 2 - x 6⟫ = 1 ∧ q 2 0 + q 2 1 * ⟪g 0, x 1 - x 6⟫ + q 2 2 * ⟪g 0, x 2 - x 6⟫ = 1 ∧ ⟪g 0, x 2 - x 6⟫ < 1) ∧
    (q 0 0 * ⟪g 1, x 0 - x 6⟫ + q 0 1 + q 0 2 * ⟪g 1, x 2 - x 6⟫ = 1 ∧ q 2 0 * ⟪g 1, x 0 - x 6⟫ + q 2 1 + q 2 2 * ⟪g 1, x 2 - x 6⟫ = 1 ∧ ⟪g 1, x 2 - x 6⟫ < 1) ∧
    q 0 0 * ⟪g 2, x 0 - x 6⟫ + q 0 1 * ⟪g 2, x 1 - x 6⟫ + q 0 2 = 1 ∧ q 1 0 * ⟪g 2, x 0 - x 6⟫ + q 1 1 * ⟪g 2, x 1 - x 6⟫ + q 1 2 = 1 ∧
      q 2 0 * ⟪g 2, x 0 - x 6⟫ + q 2 1 * ⟪g 2, x 1 - x 6⟫ + q 2 2 < 1 ∧ ⟪g 2, x 0 - x 6⟫ < 1 ∧ ⟪g 2, x 1 - x 6⟫ < 1 := by
  have g01 := (same H.g0 (i := 0) (j := 4) (by decide) (by decide)).trans H.ng0
  have g02 := (same H.g0 (i := 0) (j := 5) (by decide) (by decide)).trans H.ng0
  have g10 := (same H.g1 (i := 1) (j := 3) (by decide) (by decide)).trans H.ng1
  have g12 := (same H.g1 (i := 1) (j := 5) (by decide) (by decide)).trans H.ng1
  have g20 := (same H.g2 (i := 2) (j := 3) (by decide) (by decide)).trans H.ng2
  have g21 := (same H.g2 (i := 2) (j := 4) (by decide) (by decide)).trans H.ng2
  have g22 := (less H.g2 (i := 2) (j := 5) (by decide) (by decide)).trans_eq H.ng2
  rw [H.a0, TipPiercing.comb] at g10 g20
  rw [H.a1, TipPiercing.comb] at g01 g21
  rw [H.a2, TipPiercing.comb] at g02 g12 g22
  rw [H.ng0, mul_one] at g01 g02
  rw [H.ng1, mul_one] at g10 g12
  rw [H.ng2, mul_one] at g20 g21 g22
  exact ⟨⟨g01, g02, (less H.g0 (i := 0) (j := 2) (by decide) (by decide)).trans_eq H.ng0⟩, ⟨g10, g12, (less H.g1 (i := 1) (j := 2) (by decide) (by decide)).trans_eq H.ng1⟩, g20, g21, g22,
    (less H.g2 (i := 2) (j := 0) (by decide) (by decide)).trans_eq H.ng2, (less H.g2 (i := 2) (j := 1) (by decide) (by decide)).trans_eq H.ng2⟩

/-- Six corners. The heights go down from `a` to `d`, and `e'` is not lower than both of its neighbors. -/
theorem rim6_down {u v : ℝ³} (hx : Function.Injective x) (hu : u ≠ 0) (a b c d e e' : Fin 7) (hn : Function.Injective ![a, b, c, d, e, e'])
    (h1 : Side x u v a b) (h2 : Side x u v b c) (h3 : Side x u v c d) (h4 : Side x u v d e) (h5 : Side x u v e e') (h6 : Side x u v e' a)
    (p1 : ⟪x b - x 6, u⟫ < ⟪x a - x 6, u⟫) (p2 : ⟪x c - x 6, u⟫ < ⟪x b - x 6, u⟫) (p3 : ⟪x d - x 6, u⟫ < ⟪x c - x 6, u⟫)
    (p4 : ⟪x e' - x 6, u⟫ ≤ ⟪x e - x 6, u⟫ → ⟪x e' - x 6, u⟫ ≤ ⟪x a - x 6, u⟫ → False) : IsLocallyRupert (Finset.univ.image x) := by
  simp only [← heights] at p4
  have q1 := lt_of_not_ge fun h => not_le.2 p1 ((heights _ _).1 h)
  have q2 := lt_of_not_ge fun h => not_le.2 p2 ((heights _ _).1 h)
  have q3 := lt_of_not_ge fun h => not_le.2 p3 ((heights _ _).1 h)
  refine rim (v := v) hx hu 6 (by norm_num) (![a, b, c, d, e, e'] : Fin 6 → Fin 7) hn ?_ ?_
  · intro i; fin_cases i
    exacts [h1, h2, h3, h4, h5, h6]
  · intro i j e1 e2 e3
    fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl e1
    | exact absurd rfl e2
    | exact absurd rfl e3
    | exact fun k1 k2 k3 k4 => not_le.2 q1 k1
    | exact fun k1 k2 k3 k4 => not_le.2 q1 k3
    | exact fun k1 k2 k3 k4 => not_le.2 q2 k1
    | exact fun k1 k2 k3 k4 => not_le.2 q2 k3
    | exact fun k1 k2 k3 k4 => not_le.2 q3 k1
    | exact fun k1 k2 k3 k4 => not_le.2 q3 k3
    | exact fun k1 k2 k3 k4 => p4 k2 k3
    | exact fun k1 k2 k3 k4 => p4 k4 k1

/-- The view in which the face `x 0`, `x 2`, `x 4` is seen as a line. The corners are `x 0`, `x 1`, `x 3`, `x 2`, and `x 5` between `x 1` and `x 3` if the product with `g 1` is negative. -/
theorem outline_flat_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {u : ℝ³} (t1 : ⟪t 1, u⟫ < 0) (t2 : ⟪t 2, u⟫ = 0) (f0 : ⟪f 0, u⟫ < 0)
    (f1 : ⟪f 1, u⟫ = 0) (f2 : 0 < ⟪f 2, u⟫) (g2 : 0 < ⟪g 2, u⟫) (h0 : 0 < ⟪h, u⟫) (g1 : ⟪g 1, u⟫ = 0 → 0 < ⟪g 1, x 2 - x 6⟫) (p1 : ⟪x 0 - x 6, u⟫ < ⟪x 1 - x 6, u⟫) (p2 : ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫)
    (p3 : ⟪g 1, u⟫ < 0 → ⟪x 5 - x 6, u⟫ ≤ ⟪x 1 - x 6, u⟫ → ⟪x 5 - x 6, u⟫ ≤ ⟪x 3 - x 6, u⟫ → False) : IsLocallyRupert (Finset.univ.image x) := by
  have hu0 : u ≠ 0 := fun k => by rw [k, inner_zero_right] at f0; exact lt_irrefl _ f0
  obtain ⟨m1, m2, m3, m4, -⟩ := H.sides hD u (x 2 - x 6)
  obtain ⟨n1, n2, -⟩ := H.top_sides hD hh u (x 2 - x 6)
  have s01 := m1 (.inl f2) (.inr ⟨t2, by rw [H.nt2]; norm_num⟩)
  have s20 := m4 (.inr ⟨f1, by rw [H.nf1]; norm_num⟩) (.inl t1)
  rcases lt_or_ge ⟪g 1, u⟫ 0 with s | s
  · refine rim5_pairs (v := x 2 - x 6) H.injective hu0 0 1 5 3 2 (by decide) s01 (n1 (.inl f2) (.inl s)) (n2 (.inl h0) (.inl s)) (m3 (.inl g2) (.inl f0)) s20 ?_ ?_ ?_ ?_ ?_
    · intro a b c d; linarith
    · intro a b c d; linarith
    · intro a b c d; exact p3 s b c
    · intro a b c d; linarith
    · intro a b c d; linarith
  · refine rim4 (v := x 2 - x 6) H.injective hu0 0 1 3 2 (by decide) s01 (m2 (s.lt_or_eq.imp id fun e => ⟨e.symm, g1 e.symm⟩) (.inl f0)) (m3 (.inl g2) (.inl f0)) s20 ?_ ?_
    · intro a b c d; linarith
    · intro a b c d; linarith

theorem outline_flat (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {u : ℝ³} (t1 : ⟪t 1, u⟫ < 0) (t2 : ⟪t 2, u⟫ = 0) (f0 : ⟪f 0, u⟫ < 0)
    (f1 : ⟪f 1, u⟫ = 0) (f2 : 0 < ⟪f 2, u⟫) (g2 : 0 < ⟪g 2, u⟫) (h0 : 0 < ⟪h, u⟫) (g1 : ⟪g 1, u⟫ = 0 → 0 < ⟪g 1, x 2 - x 6⟫) (p1 : ⟪x 0 - x 6, u⟫ < ⟪x 1 - x 6, u⟫) (p2 : ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫)
    (p3 : ⟪g 1, u⟫ < 0 → ⟪x 5 - x 6, u⟫ ≤ ⟪x 1 - x 6, u⟫ → ⟪x 5 - x 6, u⟫ ≤ ⟪x 3 - x 6, u⟫ → False) : IsLocallyRupert (Finset.univ.image x) := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine of_neg (outline_flat_aux H.neg ?_ (neg_normal hh) (u := -u) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [TipPiercing.neg_sub', det_neg]; linarith
    all_goals simp only [TipPiercing.neg_sub', inner_neg_neg]; assumption
  · exact outline_flat_aux H hD hh t1 t2 f0 f1 f2 g2 h0 g1 p1 p2 p3

/-- The heights go down from `x 0` over `x 1`, `x 3` to `x 2`. The other corners are none, or `x 4`, or `x 4` and `x 5`. -/
theorem outline_down_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {u : ℝ³} (t1 : ⟪t 1, u⟫ < 0) (t2 : ⟪t 2, u⟫ = 0) (f0 : ⟪f 0, u⟫ < 0)
    (f2 : 0 < ⟪f 2, u⟫) (g1 : 0 < ⟪g 1, u⟫) (g2 : 0 < ⟪g 2, u⟫) (g0 : ⟪g 0, u⟫ = 0 → 0 < ⟪g 0, x 2 - x 6⟫) (p1 : ⟪x 1 - x 6, u⟫ < ⟪x 0 - x 6, u⟫) (p2 : ⟪x 3 - x 6, u⟫ < ⟪x 1 - x 6, u⟫) (p3 : ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫)
    (p4 : ⟪g 0, u⟫ < 0 → ⟪x 5 - x 6, u⟫ ≤ ⟪x 4 - x 6, u⟫ → ⟪x 5 - x 6, u⟫ ≤ ⟪x 0 - x 6, u⟫ → False) : IsLocallyRupert (Finset.univ.image x) := by
  have hu0 : u ≠ 0 := fun k => by rw [k, inner_zero_right] at f0; exact lt_irrefl _ f0
  obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := H.sides hD u (x 2 - x 6)
  have s01 := m1 (.inl f2) (.inr ⟨t2, by rw [H.nt2]; norm_num⟩)
  have s13 := m2 (.inl g1) (.inl f0)
  have s32 := m3 (.inl g2) (.inl f0)
  rcases lt_or_ge ⟪f 1, u⟫ 0 with f1 | f1
  swap
  · refine rim4 (v := x 2 - x 6) H.injective hu0 0 1 3 2 (by decide) s01 s13 s32 (m4 (f1.lt_or_eq.imp id fun e => ⟨e.symm, by rw [H.nf1]; norm_num⟩) (.inl t1)) ?_ ?_
    · intro a b c d; linarith
    · intro a b c d; linarith
  have s24 := m5 (.inl g2) (.inl f1)
  rcases lt_or_ge ⟪g 0, u⟫ 0 with s | s
  swap
  · exact rim5 (v := x 2 - x 6) H.injective hu0 0 1 3 2 4 (by decide) s01 s13 s32 s24 (m6 (s.lt_or_eq.imp id fun e => ⟨e.symm, g0 e.symm⟩) (.inl f1)) p1 p2 p3
  obtain ⟨-, ⟨q10, q11, q12⟩, q20, q21, q22⟩ := H.pos
  obtain ⟨⟨-, R1, R2⟩, -, ⟨-, x12⟩, -, x21⟩ := H.excess
  have M1 : 0 < q 1 2 * q 2 1 - q 1 1 * q 2 2 := by
    refine (mul_pos_iff_of_pos_left (mul_pos R1 R2)).1 (lt_of_lt_of_eq (add_pos (mul_pos (mul_pos q12 R2) (sub_pos.2 x21)) (mul_pos (mul_pos R2 q11) (sub_pos.2 x12))) ?_); ring
  have η : 0 < ⟪h, x 3 - x 6⟫ := by have := less hh (i := 3) (j := 6) (by decide) (by decide); simpa using this
  have h4 : ⟪h, x 4 - x 6⟫ = ⟪h, x 3 - x 6⟫ := same hh (by decide) (by decide)
  have K : 0 < ⟪h, u⟫ := by
    refine fourth_pos (A₀ := x 3 - x 6) (A₁ := x 4 - x 6) (A₂ := x 5 - x 6) (F := f 0) (G₁ := g 1) (G₂ := g 2) (s := x 2 - x 6) η ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl h4 (same hh (by decide) (by decide)) H.next.1.1 ?_ H.ng2 (less hh (by decide) (by decide)) f0 g1 g2
    · exact (same H.f0 (i := 1) (by decide) (by decide)).trans H.nf0
    · exact (less H.f0 (i := 1) (by decide) (by decide)).trans_eq H.nf0
    · exact (less H.f0 (i := 1) (by decide) (by decide)).trans_eq H.nf0
    · exact (same H.g1 (i := 1) (by decide) (by decide)).trans H.ng1
    · exact (less H.g1 (i := 1) (by decide) (by decide)).trans_eq H.ng1
    · exact (same H.g1 (i := 1) (by decide) (by decide)).trans H.ng1
    · exact (same H.g2 (i := 2) (by decide) (by decide)).trans H.ng2
    · exact (same H.g2 (i := 2) (by decide) (by decide)).trans H.ng2
    · exact (less H.g2 (i := 2) (by decide) (by decide)).trans_eq H.ng2
    · exact (less H.g1 (i := 1) (by decide) (by decide)).trans_eq H.ng1
  have s45 : Side x u (x 2 - x 6) 4 5 := by
    refine ⟨h, g 0, {3, 4, 5}, {0, 4, 5}, hh, H.g0, by decide, ?_, .inl K, .inl s⟩
    refine orient (p := x 4 - x 6) (q := x 0 - x 6) (inner_eq hh (by decide) (by decide)) (inner_eq H.g0 (by decide) (by decide)) ?_
    have d : det3 (x 4 - x 6) (x 0 - x 6) (x 5 - x 4) = (q 1 2 * q 2 1 - q 1 1 * q 2 2) * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by
      rw [show x 5 - x 4 = (x 5 - x 6) - (x 4 - x 6) by abel, H.a2, H.a1]
      simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e : ⟪g 0, x 4 - x 6⟫ = 1 := (same H.g0 (i := 0) (by decide) (by decide)).trans H.ng0
    have l := less hh (i := 4) (j := 0) (by decide) (by decide)
    rw [d, e, H.ng0]
    exact mul_pos (by linarith) (mul_pos M1 hD)
  have s50 : Side x u (x 2 - x 6) 5 0 := by
    refine ⟨f 2, g 0, {0, 1, 5}, {0, 4, 5}, H.f2, H.g0, by decide, ?_, .inl f2, .inl s⟩
    refine orient (p := x 0 - x 6) (q := x 1 - x 6) (inner_eq H.f2 (by decide) (by decide)) (inner_eq H.g0 (by decide) (by decide)) ?_
    have d : x 0 - x 5 = (1 - q 2 0) • (x 0 - x 6) + (-q 2 1) • (x 1 - x 6) + (-q 2 2) • (x 2 - x 6) := by
      rw [show x 0 - x 5 = (x 0 - x 6) - (x 5 - x 6) by abel, H.a2]; module
    have l := (less H.g0 (i := 0) (j := 1) (by decide) (by decide)).trans_eq H.ng0
    rw [d, (det_comb _ _ _ _ _ _).2.2, H.nf2, H.ng0, H.next.1.2.2]
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith [mul_pos q22 hD])
  exact rim6_down (v := x 2 - x 6) H.injective hu0 0 1 3 2 4 5 (by decide) s01 s13 s32 s24 s45 s50 p1 p2 p3 (p4 s)

theorem outline_down (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {u : ℝ³} (t1 : ⟪t 1, u⟫ < 0) (t2 : ⟪t 2, u⟫ = 0) (f0 : ⟪f 0, u⟫ < 0)
    (f2 : 0 < ⟪f 2, u⟫) (g1 : 0 < ⟪g 1, u⟫) (g2 : 0 < ⟪g 2, u⟫) (g0 : ⟪g 0, u⟫ = 0 → 0 < ⟪g 0, x 2 - x 6⟫) (p1 : ⟪x 1 - x 6, u⟫ < ⟪x 0 - x 6, u⟫) (p2 : ⟪x 3 - x 6, u⟫ < ⟪x 1 - x 6, u⟫) (p3 : ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫)
    (p4 : ⟪g 0, u⟫ < 0 → ⟪x 5 - x 6, u⟫ ≤ ⟪x 4 - x 6, u⟫ → ⟪x 5 - x 6, u⟫ ≤ ⟪x 0 - x 6, u⟫ → False) : IsLocallyRupert (Finset.univ.image x) := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine of_neg (outline_down_aux H.neg ?_ (neg_normal hh) (u := -u) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [TipPiercing.neg_sub', det_neg]; linarith
    all_goals simp only [TipPiercing.neg_sub', inner_neg_neg]; assumption
  · exact outline_down_aux H hD hh t1 t2 f0 f2 g1 g2 g0 p1 p2 p3 p4

/-! ## The piercing number and the side -/

/-- The products of a view in the plane of `x 0`, `x 1`, `x 6` with the normals at the tip and next to it. -/
theorem view_values (H : Solid x q t f g) {s r : ℝ} {u : ℝ³} (hu : u = s • (x 0 - x 6) + r • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6)) :
    ⟪t 1, u⟫ = -r ∧ ⟪t 2, u⟫ = 0 ∧ ⟪f 0, u⟫ = s * ⟪f 0, x 0 - x 6⟫ + r ∧ ⟪f 1, u⟫ = s + r * ⟪f 1, x 1 - x 6⟫ ∧ ⟪f 2, u⟫ = s + r ∧
      ⟪g 0, u⟫ = s + r * ⟪g 0, x 1 - x 6⟫ ∧ ⟪g 1, u⟫ = s * ⟪g 1, x 0 - x 6⟫ + r ∧ ⟪g 2, u⟫ = s * ⟪g 2, x 0 - x 6⟫ + r * ⟪g 2, x 1 - x 6⟫ := by
  obtain ⟨-, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := H.next
  subst hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [TipPiercing.comb]
  · rw [H.nt1, e3]; ring
  · rw [e5, e6]; ring
  · rw [H.nf0]; ring
  · rw [h2]; ring
  · rw [H.nf2, h3]; ring
  · rw [H.ng0]; ring
  · rw [H.ng1]; ring
  · ring

/-- **The piercing number of `x 4` and the side from `x 0` to `x 1`.** -/
theorem piercing_side_first (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1) :
    q 1 1 * (⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫) ≤ (q 1 0 + q 1 2 - 1) * (⟪x 0 - x 6, x 0 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫) := by
  by_contra! hI
  obtain ⟨-, h02, h12⟩ := H.no_acute hh B hN
  wlog n : ⟪h, x 4 - x 6⟫ = 1 generalizing h
  · obtain ⟨m, a, c⟩ := normal_top ⟨h, hh⟩ 4 (by decide) (by decide)
    exact this a c
  have N := H.nums
  have hs := Below.sum_le H.toCap (not_opens hN)
  have T01 := N.two (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) hs
  have T02 := N.two (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) hs
  have O0 := N.one (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) hs
  have O1 := N.one (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) hs
  have O2 := N.one (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) hs
  obtain ⟨-, ⟨d0, d1, -⟩, -⟩ := H.next
  obtain ⟨⟨q00, q01, q02⟩, ⟨q10, q11, q12⟩, q20, q21, q22⟩ := H.pos
  obtain ⟨-, ⟨g10, g12, l12⟩, g20, g21, g22, l20, l21⟩ := values H
  have z1 := B 1 2 (by decide)
  have z0 := B 0 2 (by decide)
  have y0 := B 0 1 (by decide)
  have y2 := B 2 1 (by decide)
  obtain ⟨s, es⟩ : ∃ s, s = q 1 0 + q 1 2 - 1 := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [es]; linarith only [O1]
  rw [← es] at hI
  obtain ⟨u, hu⟩ : ∃ u, u = s • (x 0 - x 6) + q 1 1 • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6) := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, v4, v5, -, v7, v8⟩ := view_values H hu
  have hhu : 0 < ⟪h, u⟫ := by
    have l0 := (less hh (i := 4) (j := 0) (by decide) (by decide)).trans_eq n
    have l2 := (less hh (i := 4) (j := 2) (by decide) (by decide)).trans_eq n
    rw [H.a1, TipPiercing.comb] at n
    rw [hu, TipPiercing.comb, es]
    linarith only [n, mul_pos (sub_pos.2 z1) (sub_pos.2 l0), mul_pos q12 (sub_pos.2 l2)]
  have b0 : ⟪x 0 - x 6, u⟫ = s * ⟪x 0 - x 6, x 0 - x 6⟫ + q 1 1 * ⟪x 0 - x 6, x 1 - x 6⟫ := by rw [hu, TipPiercing.comb]; ring
  have b1 : ⟪x 1 - x 6, u⟫ = s * ⟪x 0 - x 6, x 1 - x 6⟫ + q 1 1 * ⟪x 1 - x 6, x 1 - x 6⟫ := by rw [hu, TipPiercing.comb, real_inner_comm (x 0 - x 6) (x 1 - x 6)]; ring
  have b2 : ⟪x 2 - x 6, u⟫ = s * ⟪x 0 - x 6, x 2 - x 6⟫ + q 1 1 * ⟪x 1 - x 6, x 2 - x 6⟫ := by rw [hu, TipPiercing.comb, real_inner_comm (x 0 - x 6) (x 2 - x 6), real_inner_comm (x 1 - x 6) (x 2 - x 6)]; ring
  have b2' : ⟪x 2 - x 6, u⟫ ≤ 0 := by rw [b2]; linarith only [mul_nonneg s0.le (neg_nonneg.2 h02), mul_nonneg q11.le (neg_nonneg.2 h12)]
  have p1 : ⟪x 0 - x 6, u⟫ < ⟪x 1 - x 6, u⟫ := by rw [b0, b1]; linarith only [hI]
  have uu : 0 < s * ⟪x 0 - x 6, u⟫ + q 1 1 * ⟪x 1 - x 6, u⟫ := by
    have : 0 < ⟪u, u⟫ := real_inner_self_pos.2 fun k => by rw [k, inner_zero_right] at v1; linarith only [q11, v1]
    nth_rewrite 1 [hu] at this
    rw [comb'] at this; linarith only [this]
  have b1' : 0 < ⟪x 1 - x 6, u⟫ := by
    by_contra! k
    linarith only [uu, mul_nonneg s0.le (neg_nonneg.2 (p1.le.trans k)), mul_nonneg q11.le (neg_nonneg.2 k)]
  obtain ⟨c3, -, c5⟩ := H.heights_eq u
  have p2 : ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫ := by
    have k : 0 < q 0 1 * s - q 0 0 * q 1 1 := by rw [es]; linarith only [T01, mul_pos (sub_pos.2 z0) (sub_pos.2 O1)]
    have : 0 < s * (⟪x 3 - x 6, u⟫ - ⟪x 2 - x 6, u⟫) := by
      rw [c3]
      linarith only [mul_pos q00 uu, mul_pos k b1', mul_nonneg s0.le (mul_nonneg (sub_pos.2 z0).le (neg_nonneg.2 b2'))]
    exact sub_pos.1 (pos_of_mul_pos_right this s0.le)
  refine hN (outline_flat H hh (u := u) ?_ v2 ?_ ?_ ?_ ?_ hhu ?_ p1 p2 fun k k1 k2 => ?_)
  · rw [v1]; linarith only [q11]
  · refine neg_of_mul_neg_right (a := q 0 0) ?_ q00.le
    rw [v3]
    have : s * (q 0 0 * ⟪f 0, x 0 - x 6⟫ + q 0 1 + q 0 2 - 1) = 0 := by rw [d0]; ring
    rw [es] at this ⊢
    linarith only [T01, this]
  · rw [v4, es]; linarith only [d1]
  · rw [v5]; linarith only [O1, q11, es]
  · rw [v8, es]; linarith only [g21, mul_pos (sub_pos.2 z1) (sub_pos.2 l20)]
  · intro k
    rw [v7] at k
    by_contra! k'
    have a : ⟪g 1, x 0 - x 6⟫ < 0 := by
      by_contra! k''
      linarith only [q11, k, mul_nonneg s0.le k'']
    linarith only [g10, y0, mul_pos q00 (neg_pos.2 a), mul_nonneg q02.le (neg_nonneg.2 k')]
  · rw [c5] at k1 k2
    rw [c3] at k2
    rw [v7] at k
    exact no_valley (p := q 0 1) (e := q 0 0) (z := q 0 2) (r := q 2 1) (w := q 2 0) (h := q 2 2) (α := ⟪g 1, x 0 - x 6⟫) (β := ⟪g 1, x 2 - x 6⟫) (γ := ⟪g 2, x 1 - x 6⟫) (δ := ⟪g 2, x 0 - x 6⟫) (σ := q 1 1) (ρ := s)
      (b₀ := ⟪x 1 - x 6, u⟫) (b₁ := ⟪x 0 - x 6, u⟫) (b₂ := ⟪x 2 - x 6, u⟫) y0 z0 q21 y2 q00 q01 q22 q20 O0 (by linarith only [O2])
        (by linarith only [T02]) (by linarith only [g10]) (by linarith only [g12]) l12 (by linarith only [g20])
        (by linarith only [g22]) l21 s0 (by linarith only [k])
      (by rw [es]; linarith only [g21, mul_pos (sub_pos.2 z1) (sub_pos.2 l20)]) b1' (by linarith only [uu]) (by linarith only [k2])
        (by linarith only [k1])

section Order

variable {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
include hij hjk hik

theorem below_perm (B : ∀ i l, i ≠ l → q i l < 1) : ∀ l m, l ≠ m → q (![i, j, k] l) (![i, j, k] m) < 1 := by
  have inj : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ∀ l m, l ≠ m → ![i, j, k] l ≠ ![i, j, k] m := by decide
  exact fun l m h => B _ _ (inj i j k hij hjk hik l m h)

theorem not_perm (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : ¬ IsLocallyRupert (Finset.univ.image (perm x i j k)) := by
  rwa [image_perm hij hjk hik]

theorem piercing_side (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1) :
    q i i * (⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] i - x 6⟫ - ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫) ≤
      (q i j + q i k - 1) * (⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] j - x 6⟫ - ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫) := by
  rw [real_inner_comm (![x 0, x 1, x 2] j - x 6) (![x 0, x 1, x 2] i - x 6)]
  exact piercing_side_first (H.perm hij.symm hik hjk) (top_perm hh j i k hij.symm hik hjk) (not_perm hij.symm hik hjk hN) (below_perm hij.symm hik hjk B)

theorem no_acute_perm (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1) :
    ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0 :=
  ((H.perm hij hjk hik).no_acute (top_perm hh i j k hij hjk hik) (below_perm hij hjk hik B) (not_perm hij hjk hik hN)).1

end Order

theorem nine_of_ten (h : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) :
    ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m :=
  fun s hs => h s (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; tauto)

theorem _root_.MinimalityExtra.piercingNumberAndSideForCoordinatesBelowOne : PiercingNumberAndSideForCoordinatesBelowOne := by
  intro x q R c h hq hR hc B hN i j hij
  obtain ⟨k, hjk, hik⟩ := RightAngledComparison.third hij
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten h) hq
  obtain ⟨n, hn⟩ := h {3, 4, 5} (by decide)
  have a := piercing_side hij hjk hik H hn hN B
  have R0 := H.nums.height i
  rw [hc, hR, div_mul_eq_mul_div, div_le_iff₀ R0, RightAngledTipBounds.sum_three _ hij hjk hik, ← real_inner_self_eq_norm_sq, ← sub_sub_sub_cancel_right (![x 0, x 1, x 2] i) (![x 0, x 1, x 2] j) (x 6),
    ← sub_sub_sub_cancel_right (![x 0, x 1, x 2] j) (![x 0, x 1, x 2] i) (x 6)]
  simp only [inner_sub_left (![x 0, x 1, x 2] i - x 6) (![x 0, x 1, x 2] j - x 6), inner_sub_right _ (![x 0, x 1, x 2] i - x 6) (![x 0, x 1, x 2] j - x 6), inner_sub_right _ (![x 0, x 1, x 2] j - x 6) (![x 0, x 1, x 2] i - x 6),
    real_inner_comm (![x 0, x 1, x 2] i - x 6) (![x 0, x 1, x 2] j - x 6)]
  linarith

/-! ## The view next to an altitude -/

/-- **The altitude in the face with the edges `0` and `1`.** -/
theorem altitude_any_first (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1) {a b : ℝ}
    (ha : a = ⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫) (hb : b = ⟪x 0 - x 6, x 0 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫) (hg : 0 < a * ⟪g 1, x 0 - x 6⟫ + b) :
    0 < ⟪x 0 - x 6, x 0 - x 6⟫ * ⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫ ^ 2 ∧
    0 ≤ (q 0 0 + q 0 1 - 1) * (⟪x 0 - x 6, x 0 - x 6⟫ * ⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫ ^ 2) + q 0 2 * (a * ⟪x 0 - x 6, x 2 - x 6⟫ + b * ⟪x 1 - x 6, x 2 - x 6⟫) := by
  obtain ⟨h01, h02, h12⟩ := H.no_acute hh B hN
  have I1 := piercing_side_first H hh hN B
  have I0 : q 0 0 * (⟪x 0 - x 6, x 0 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫) ≤ (q 0 1 + q 0 2 - 1) * (⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫) :=
    piercing_side (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) H hh hN B
  rw [← ha, ← hb] at I1 I0
  have N := H.nums
  have hs := Below.sum_le H.toCap (not_opens hN)
  have T01 := N.two (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) hs
  have T12 := N.two (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) hs
  have O0 := N.one (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) hs
  have O1 := N.one (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) hs
  have O2 := N.one (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) hs
  obtain ⟨-, ⟨d0, d1, -⟩, -⟩ := H.next
  obtain ⟨⟨q00, q01, q02⟩, ⟨q10, q11, q12⟩, q20, q21, q22⟩ := H.pos
  obtain ⟨⟨g01, g02, l02⟩, -, g20, g21, g22, l20, l21⟩ := values H
  have z1 := B 1 2 (by decide)
  have z0 := B 0 2 (by decide)
  have x1 := B 1 0 (by decide)
  have x2 := B 2 0 (by decide)
  have W0 : 0 < ⟪x 0 - x 6, x 0 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (H.injective.ne (by decide)))
  have W1 : 0 < ⟪x 1 - x 6, x 1 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (H.injective.ne (by decide)))
  have a0 : 0 < a := by rw [ha]; linarith only [h01, W1]
  have b0 : 0 < b := by rw [hb]; linarith only [h01, W0]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = ⟪x 0 - x 6, x 0 - x 6⟫ * ⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = a * ⟪x 0 - x 6, x 2 - x 6⟫ + b * ⟪x 1 - x 6, x 2 - x 6⟫ := ⟨_, rfl⟩
  have Z0 : Z ≤ 0 := by rw [hZ]; linarith only [mul_nonneg a0.le (neg_nonneg.2 h02), mul_nonneg b0.le (neg_nonneg.2 h12)]
  rw [← hΔ, ← hZ]
  have heights : ∀ ε : ℝ, ∀ u, u = (a + ε) • (x 0 - x 6) + b • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6) → ⟪x 0 - x 6, u⟫ = Δ + ε * ⟪x 0 - x 6, x 0 - x 6⟫ ∧ ⟪x 1 - x 6, u⟫ = Δ + ε * ⟪x 0 - x 6, x 1 - x 6⟫ ∧
      ⟪x 2 - x 6, u⟫ = Z + ε * ⟪x 0 - x 6, x 2 - x 6⟫ := fun ε u hu => by
    subst hu
    rw [TipPiercing.comb, TipPiercing.comb, TipPiercing.comb, real_inner_comm (x 0 - x 6) (x 1 - x 6), real_inner_comm (x 0 - x 6) (x 2 - x 6), real_inner_comm (x 1 - x 6) (x 2 - x 6), hΔ, hZ, ha, hb]
    exact ⟨by ring, by ring, by ring⟩
  have Δ0 : 0 < Δ := by
    obtain ⟨u, hu⟩ : ∃ u, u = (a + 0) • (x 0 - x 6) + b • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6) := ⟨_, rfl⟩
    obtain ⟨k0, k1, -⟩ := heights 0 u hu
    have v1 := (view_values H hu).1
    have : 0 < ⟪u, u⟫ := real_inner_self_pos.2 fun k => by rw [k, inner_zero_right] at v1; linarith only [hb, h01, W0, v1]
    nth_rewrite 1 [hu] at this
    rw [comb', k0, k1] at this
    refine pos_of_mul_pos_right (a := a + b) ?_ (by linarith only [ha, hb, h01, W0, W1])
    linarith only [this]
  refine ⟨Δ0, ?_⟩
  by_contra! c
  have top : 0 < a * ⟪g 2, x 0 - x 6⟫ + b * ⟪g 2, x 1 - x 6⟫ := by
    refine TipPiercing.cone (a := q 0 0) (l := q 0 1) (r := q 1 0) (b := q 1 1) ?_ ?_ ?_ ?_ ?_
    · linarith only [T01, mul_pos (sub_pos.2 z0) (sub_pos.2 O1), mul_pos q01 (sub_pos.2 z1)]
    · linarith only [g20, z0]
    · linarith only [g21, z1]
    · linarith [mul_pos (sub_pos.2 z1) b0]
    · linarith [mul_pos (sub_pos.2 z0) a0]
  obtain ⟨ε, e0, E1, E2, E3, E4, E5⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    ((soon (A := a * ⟪g 1, x 0 - x 6⟫ + b) (B := ⟪g 1, x 0 - x 6⟫) (.inl hg)).and
    ((soon (A := a * ⟪g 2, x 0 - x 6⟫ + b * ⟪g 2, x 1 - x 6⟫) (B := ⟪g 2, x 0 - x 6⟫) (.inl top)).and
    ((soon (A := Δ - (q 0 0 * Δ + q 0 1 * Δ + q 0 2 * Z)) (B := ⟪x 0 - x 6, x 1 - x 6⟫ - (q 0 0 * ⟪x 0 - x 6, x 0 - x 6⟫ + q 0 1 * ⟪x 0 - x 6, x 1 - x 6⟫ + q 0 2 * ⟪x 0 - x 6, x 2 - x 6⟫)) (.inl (by linarith))).and
    ((soon (A := q 0 0 * Δ + q 0 1 * Δ + q 0 2 * Z - Z) (B := q 0 0 * ⟪x 0 - x 6, x 0 - x 6⟫ + q 0 1 * ⟪x 0 - x 6, x 1 - x 6⟫ + q 0 2 * ⟪x 0 - x 6, x 2 - x 6⟫ - ⟪x 0 - x 6, x 2 - x 6⟫)
      (.inl (by linarith only [mul_pos q00 Δ0, mul_pos q01 Δ0, mul_nonneg (sub_pos.2 z0).le (neg_nonneg.2 Z0)]))).and
    (soon (A := Δ) (B := ⟪x 0 - x 6, x 1 - x 6⟫) (.inl Δ0))))))).exists
  have e0 : 0 < ε := e0
  obtain ⟨u, hu⟩ : ∃ u, u = (a + ε) • (x 0 - x 6) + b • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6) := ⟨_, rfl⟩
  obtain ⟨v1, v2, v3, -, v5, v6, v7, v8⟩ := view_values H hu
  obtain ⟨k0, k1, k2⟩ := heights ε u hu
  obtain ⟨c3, c4, c5⟩ := H.heights_eq u
  have K0 : 0 < ⟪x 0 - x 6, u⟫ := by rw [k0]; linarith only [Δ0, mul_pos e0 W0]
  have K1 : 0 < ⟪x 1 - x 6, u⟫ := by rw [k1]; exact E5
  refine hN (outline_down H hh (u := u) ?_ v2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun k m1 m2 => ?_)
  · rw [v1]; linarith only [hb, h01, W0]
  · refine neg_of_mul_neg_right (a := q 0 0) ?_ q00.le
    rw [v3]
    have : (a + ε) * (q 0 0 * ⟪f 0, x 0 - x 6⟫ + q 0 1 + q 0 2 - 1) = 0 := by rw [d0]; ring
    linarith only [I0, this, mul_pos e0 (sub_pos.2 O0)]
  · rw [v5]; linarith only [ha, hb, h01, W0, W1, e0]
  · rw [v7]; linarith only [E1]
  · rw [v8]; linarith only [E2]
  · intro k
    rw [v6] at k
    have l : ⟪g 0, x 1 - x 6⟫ < 0 := by
      by_contra! k'
      linarith only [ha, h01, W1, e0, k, mul_nonneg b0.le k']
    refine pos_of_mul_pos_right (a := q 1 2) ?_ q12.le
    linarith only [g01, x1, mul_pos q11 (neg_pos.2 l)]
  · rw [k0, k1]; linarith only [mul_pos e0 W0, mul_nonneg e0.le (neg_nonneg.2 h01)]
  · rw [c3, k0, k1, k2]; linarith only [E3]
  · rw [c3, k0, k1, k2]; linarith only [E4]
  · rw [c5] at m1 m2
    rw [c4] at m1
    rw [v6] at k
    exact no_valley (σ := a + ε) (ρ := b) x1 z1 q20 x2 q11 q10 q22 q21 O1 O2 (by linarith only [T12]) g01 g02 l02 g21 g22 l20 b0 k
      (by linarith only [E2]) K0 (by linarith only [mul_pos (add_pos a0 e0) K0, mul_pos b0 K1]) m1 m2

/-- The altitude in the face with the edges `i` and `j`. -/
theorem altitude_any (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1) {p : Fin 3 → ℝ³} (hp : p = fun l => ![x 0, x 1, x 2] l - x 6)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {a b : ℝ} (ha : a = ⟪p j, p j⟫ - ⟪p i, p j⟫) (hb : b = ⟪p i, p i⟫ - ⟪p i, p j⟫) (hg : 0 < a * ⟪g j, p i⟫ + b) :
    0 < ⟪p i, p i⟫ * ⟪p j, p j⟫ - ⟪p i, p j⟫ ^ 2 ∧ 0 ≤ (q i i + q i j - 1) * (⟪p i, p i⟫ * ⟪p j, p j⟫ - ⟪p i, p j⟫ ^ 2) + q i k * (a * ⟪p i, p k⟫ + b * ⟪p j, p k⟫) := by
  subst hp
  exact altitude_any_first (H.perm hij hjk hik) (top_perm hh i j k hij hjk hik) (not_perm hij hjk hik hN) (below_perm hij hjk hik B) ha hb hg

theorem _root_.MinimalityExtra.altitudeForCoordinatesBelowOneAtAnyMetric : AltitudeForCoordinatesBelowOneAtAnyMetric := by
  intro x q h hq B hN i j hij u m hu hm hg
  obtain ⟨k, hjk, hik⟩ := RightAngledComparison.third hij
  obtain ⟨m0, t, f, g, H, hgj⟩ := exists_solid_with (nine_of_ten h) hq j hm
  obtain ⟨n, hn⟩ := h {3, 4, 5} (by decide)
  obtain ⟨p, hp⟩ : ∃ p, p = fun l => ![x 0, x 1, x 2] l - x 6 := ⟨_, rfl⟩
  have e' : ∀ l, ![x 0, x 1, x 2] l - x 6 = p l := fun l => by rw [hp]
  have e2 : ∀ l m, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] m = p l - p m := fun l m => by rw [hp]; exact (sub_sub_sub_cancel_right _ _ _).symm
  have gj : ⟪g j, p j⟫ = 1 := by rw [← e']; exact H.nums.diag j
  simp only [e', e2, inner_sub_right, real_inner_comm (p i) (p j)] at hu
  have hg' : 0 < ⟪g j, u⟫ := by rw [hgj, real_inner_smul_left]; exact mul_pos (inv_pos.2 m0) hg
  rw [hu, inner_add_right, real_inner_smul_right, real_inner_smul_right, gj, mul_one] at hg'
  have A := (altitude_any H hn hN B hp hij hjk hik rfl rfl hg').2
  have ea : ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] i = q i i • p i + q i j • p j + q i k • p k - p i := by
    rw [← sub_sub_sub_cancel_right (![x 3, x 4, x 5] i) (![x 0, x 1, x 2] i) (x 6), hp]
    exact congrArg (· - (![x 0, x 1, x 2] i - x 6)) (H.perm hij hjk hik).a0
  rw [ea, hu]
  simp only [inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm (p i) (p j), real_inner_comm (p i) (p k), real_inner_comm (p j) (p k)] at A ⊢
  linarith

/-! ## The base -/

/-- The altitude gives the bound that `RightAngledComparison.acute_aux` needs. Here `j` is the vertex whose row is used. -/
theorem strict_aux {Li Lj G Gik Gjk qj qi qk : ℝ} (li : 0 < Li) (lj : 0 < Lj) (hG : G ≤ 0) (hi : Gik ≤ 0) (hk : Gjk ≤ 0) (k0 : 0 < qk) (i1 : qi < 1) (D : 0 < Lj * Li - G ^ 2)
    (A : 0 ≤ (qj + qi - 1) * (Lj * Li - G ^ 2) + qk * ((Li - G) * Gjk + (Lj - G) * Gik)) : -Gjk * (qi + qk - 1) < qj * Lj := by
  have s : 0 < Li - G := by linarith
  have a := mul_nonneg k0.le (mul_nonneg s.le (neg_nonneg.2 hk))
  have b := mul_nonneg k0.le (mul_nonneg (show 0 ≤ Lj - G by linarith) (neg_nonneg.2 hi))
  have r : 0 ≤ qj + qi - 1 := by
    by_contra! n
    linarith [mul_pos (neg_pos.2 n) D]
  have c : 0 ≤ (Li - G) * ((qj + qi - 1) * Lj - qk * -Gjk) := by
    linarith [mul_nonneg r (mul_nonneg (neg_nonneg.2 hG) (show 0 ≤ Lj - G by linarith))]
  have d := nonneg_of_mul_nonneg_right c s
  linarith [mul_nonneg (sub_pos.2 i1).le (neg_nonneg.2 hk), mul_pos (sub_pos.2 i1) lj]

/-- The first part of `BaseIsAcuteForCoordinatesBelowOne`. -/
theorem strict_of_guard (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1) {p : Fin 3 → ℝ³} (hp : p = fun l => ![x 0, x 1, x 2] l - x 6)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hg : 0 < ⟪g i, p j⟫) : -⟪p j, p k⟫ < ⟪p i, p i⟫ - ⟪p i, p j⟫ := by
  have G1 : ⟪p i, p j⟫ ≤ 0 := by rw [hp]; exact no_acute_perm hij hjk hik H hh hN B
  have G2 : ⟪p i, p k⟫ ≤ 0 := by rw [hp]; exact no_acute_perm hik hjk.symm hij H hh hN B
  have G3 : ⟪p j, p k⟫ ≤ 0 := by rw [hp]; exact no_acute_perm hjk hik.symm hij.symm H hh hN B
  have L : ∀ l, 0 < ⟪p l, p l⟫ := fun l => by
    rw [hp]; exact real_inner_self_pos.2 (sub_ne_zero.2 (by fin_cases l <;> exact H.injective.ne (by decide)))
  have N := H.nums
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, ∀ i, c i = q i i / (∑ l, q i l - 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨c0, cs⟩ := piercing H (not_opens hN) hc
  have v := two_general H B (not_opens hN) hjk hik.symm hij.symm hc
  have e' : ∀ l, ![x 0, x 1, x 2] l - x 6 = p l := fun l => by rw [hp]
  simp only [e'] at v
  rw [TipPiercing.comb, TipPiercing.comb, real_inner_comm (p i) (p j)] at v
  have g1 : 0 < (⟪p i, p i⟫ - ⟪p j, p i⟫) * ⟪g i, p j⟫ + (⟪p j, p j⟫ - ⟪p j, p i⟫) := by
    rw [real_inner_comm (p i) (p j)]
    linarith [mul_pos (show 0 < ⟪p i, p i⟫ - ⟪p i, p j⟫ by linarith [L i]) hg, L j]
  obtain ⟨D, A⟩ := altitude_any H hh hN B hp hij.symm hik hjk rfl rfl g1
  rw [real_inner_comm (p i) (p j)] at D A
  have S := strict_aux (L i) (L j) G1 G2 G3 (N.pos j k) (B j i hij.symm) D A
  refine RightAngledComparison.acute_aux (c0 i) (c0 j) (c0 k) (cs i j k hij hjk hik) G1 G2 (Lj := ⟪p j, p j⟫) ?_ v
  have R := N.height j
  have e : 1 - c j = (q j i + q j k - 1) / (∑ l, q j l - 1) := by
    rw [hc, eq_div_iff R.ne', sub_mul, div_mul_cancel₀ _ R.ne', RightAngledTipBounds.sum_three _ hij.symm hik hjk]; ring
  rw [e, hc, ← mul_div_assoc, div_mul_eq_mul_div]
  exact div_lt_div_of_pos_right S R

theorem _root_.MinimalityExtra.baseIsAcuteForCoordinatesBelowOne : BaseIsAcuteForCoordinatesBelowOne := by
  intro x q h hq B hN i j k hij hjk hik
  obtain ⟨n, hn⟩ := h {3, 4, 5} (by decide)
  obtain ⟨p, hp⟩ : ∃ p, p = fun l => ![x 0, x 1, x 2] l - x 6 := ⟨_, rfl⟩
  have e' : ∀ l, ![x 0, x 1, x 2] l - x 6 = p l := fun l => by rw [hp]
  have e2 : ∀ l m, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] m = p l - p m := fun l m => by rw [hp]; exact (sub_sub_sub_cancel_right _ _ _).symm
  refine ⟨fun m hm hg => ?_, ?_⟩
  · obtain ⟨m0, t, f, g, H, hgi⟩ := exists_solid_with (nine_of_ten h) hq i hm
    have := strict_of_guard H hn hN B hp hij hjk hik (by rw [hgi, real_inner_smul_left, ← e']; exact mul_pos (inv_pos.2 m0) hg)
    rwa [e', e', e', e2, inner_sub_right]
  · obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten h) hq
    have G1 : ⟪p i, p j⟫ ≤ 0 := by rw [hp]; exact no_acute_perm hij hjk hik H hn hN B
    have G2 : ⟪p i, p k⟫ ≤ 0 := by rw [hp]; exact no_acute_perm hik hjk.symm hij H hn hN B
    have s : -⟪p j, p k⟫ < ⟪p i, p i⟫ - ⟪p i, p j⟫ ∨ -⟪p j, p k⟫ < ⟪p i, p i⟫ - ⟪p i, p k⟫ := by
      rcases H.nums.not_both hij hjk hik (B j i hij.symm) with a | a
      · exact .inl (strict_of_guard H hn hN B hp hij hjk hik (by rw [hp]; exact a))
      · refine .inr ?_
        rw [real_inner_comm]
        exact strict_of_guard H hn hN B hp hik hjk.symm hij (by rw [hp]; exact a)
    simp only [e2, inner_sub_left, inner_sub_right, real_inner_comm (p i) (p j)]
    rcases s with s | s <;> linarith

/-! ## The right-angled tip -/

/-- If the base is acute, then the right-angled tip exists. The proof is that of `RightAngledComparison.Nopert.exists_tip`, which uses only this. -/
theorem exists_tip_of_acute (H : Solid x q t f g) (w0 : 0 < ⟪x 1 - x 0, x 2 - x 0⟫) (w1 : 0 < ⟪x 0 - x 1, x 2 - x 1⟫) (w2 : 0 < ⟪x 0 - x 2, x 1 - x 2⟫) :
    ∃ (O : ℝ³) (s : Fin 3 → ℝ), (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - O, ![x 0, x 1, x 2] j - O⟫ = 0) ∧ x 6 - O = ∑ l, s l • (![x 0, x 1, x 2] l - O) ∧ ∑ l, s l < 1 := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := H.tip
  obtain ⟨n, hn⟩ : ∃ n, n = t 0 + t 1 + t 2 := ⟨_, rfl⟩
  have n0 : ⟪n, x 0 - x 6⟫ = -1 := by rw [hn, inner_add_left, inner_add_left, H.nt0, a3, a5]; norm_num
  have n1 : ⟪n, x 1 - x 6⟫ = -1 := by rw [hn, inner_add_left, inner_add_left, H.nt1, a1, a6]; norm_num
  have n2 : ⟪n, x 2 - x 6⟫ = -1 := by rw [hn, inner_add_left, inner_add_left, H.nt2, a2, a4]; norm_num
  have ne : n ≠ 0 := by rintro rfl; simp at n0
  obtain ⟨v, v1, v2, v3, v0⟩ := RightAngledComparison.exists_right (e := x 1 - x 0) (f := x 2 - x 0) (n := n) w0 w1 w2 rfl
    (by simp only [inner_sub_left, inner_sub_right, real_inner_comm (x 0) (x 1)]; ring)
    (by simp only [inner_sub_left, inner_sub_right, real_inner_comm (x 0) (x 1), real_inner_comm (x 0) (x 2), real_inner_comm (x 1) (x 2)]; ring) ne
    (by rw [← sub_sub_sub_cancel_right (x 1) (x 0) (x 6), inner_sub_right, n0, n1, sub_self]) (by rw [← sub_sub_sub_cancel_right (x 2) (x 0) (x 6), inner_sub_right, n0, n2, sub_self])
  obtain ⟨c, hc⟩ := RightAngledComparison.expand_edges (p := fun l => ![x 0, x 1, x 2] l - x 6) H.det_ne (x 0 + v - x 6)
  change _ = c 0 • (x 0 - x 6) + c 1 • (x 1 - x 6) + c 2 • (x 2 - x 6) at hc
  have F0 : 0 < 1 - (c 0 + c 1 + c 2) := by
    have h1 : ⟪n, x 0 + v - x 6⟫ = -1 + ⟪n, v⟫ := by rw [add_sub_right_comm, inner_add_right, n0]
    rw [hc, TipPiercing.comb, n0, n1, n2] at h1
    linarith
  obtain ⟨F, hF⟩ : ∃ F, F = (1 - (c 0 + c 1 + c 2))⁻¹ := ⟨_, rfl⟩
  have hF' : F * (1 - (c 0 + c 1 + c 2)) = 1 := by rw [hF, inv_mul_cancel₀ F0.ne']
  have F1 : 0 < F := by rw [hF]; exact inv_pos.2 F0
  refine ⟨x 0 + v, fun l => -(c l * F), ?_, ?_, ?_⟩
  · have e0 : x 0 - (x 0 + v) = -v := by abel
    have e1 : x 1 - (x 0 + v) = -(v - (x 1 - x 0)) := by abel
    have e2 : x 2 - (x 0 + v) = -(v - (x 2 - x 0)) := by abel
    have o1 : ⟪x 0 - (x 0 + v), x 1 - (x 0 + v)⟫ = 0 := by rw [e0, e1, inner_neg_neg, v1]
    have o2 : ⟪x 0 - (x 0 + v), x 2 - (x 0 + v)⟫ = 0 := by rw [e0, e2, inner_neg_neg, v2]
    have o3 : ⟪x 1 - (x 0 + v), x 2 - (x 0 + v)⟫ = 0 := by rw [e1, e2, inner_neg_neg, v3]
    have o1' := (real_inner_comm _ _).trans o1
    have o2' := (real_inner_comm _ _).trans o2
    have o3' := (real_inner_comm _ _).trans o3
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
  · rw [Fin.sum_univ_three]
    change x 6 - (x 0 + v) = -(c 0 * F) • (x 0 - (x 0 + v)) + -(c 1 * F) • (x 1 - (x 0 + v)) + -(c 2 * F) • (x 2 - (x 0 + v))
    linear_combination (norm := module) (-F) • hc - hF' • (x 6 - (x 0 + v))
  · rw [Fin.sum_univ_three]
    linarith

theorem _root_.MinimalityExtra.rightAngledTipExistsForCoordinatesBelowOne : RightAngledTipExistsForCoordinatesBelowOne := by
  intro x q h hq B hN
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten h) hq
  have A := baseIsAcuteForCoordinatesBelowOne x q h hq B hN
  obtain ⟨O, s, h1, h2, h3⟩ := exists_tip_of_acute H (A 0 1 2 (by decide) (by decide) (by decide)).2 (A 1 0 2 (by decide) (by decide) (by decide)).2 (A 2 0 1 (by decide) (by decide) (by decide)).2
  refine ⟨O, s, fun i l => q i l - (q i 0 + q i 1 + q i 2 - 1) * s l, h1, h2, h3, fun i => ?_⟩
  have h := hq i
  rw [Fin.sum_univ_three] at h h2 ⊢
  exact RightAngledComparison.new_coordinates (b := fun l => ![x 0, x 1, x 2] l - O) (v := x 6 - O) h2 (by simpa only [sub_sub_sub_cancel_right] using h)

/-- The acute base for positive products, if the tenth face is there. -/
theorem old_base (h : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m)
    (hp : ∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      -⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] k - x 6⟫ < ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] i - ![x 0, x 1, x 2] j⟫ ∧ 0 < ⟪![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] i⟫ := by
  intro i j k hij hjk hik
  obtain ⟨q, hq⟩ := exists_coordinates fun s hs => h s (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; tauto)
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten h) hq
  have A := baseIsAcuteForCoordinatesBelowOne x q h hq (fun i l hil => H.coordinates_lt_one (H.positive hp) i l hil) hN i j k hij hjk hik
  refine ⟨A.1 (g i) (face_normal H i) ?_, A.2⟩
  have a : ∀ i : Fin 3, (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] : Fin 3 → Finset (Fin 7)) i ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))) := by decide
  have b := hp _ (a i) _ (face_normal H i)
  fin_cases j
  exacts [b 0 (by decide), b 1 (by decide), b 2 (by decide)]

/-! ## Examples -/

/-- A solid with a negative product of a normal and a base with an obtuse angle at `x 1`. It has the coordinates of `Below.exampleBelow`, with other edges at the tip. -/
noncomputable def exampleObtuse : Fin 7 → ℝ³ := ![!₂[2000, 0, 0], !₂[0, 0, 1000], !₂[-1000, 2000, 0], !₂[583, 1450, 917], !₂[920, 1904, 65], !₂[1161, 662, 796], !₂[0, 0, 0]]

theorem exampleObtuse_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal exampleObtuse t m := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨!₂[(-1 / 2000), (-1 / 4000), (0)], TipPiercing.normal_of_values 0 ?_⟩
    intro j; fin_cases j <;> simp [exampleObtuse, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[(0), (0), (-1 / 1000)], TipPiercing.normal_of_values 0 ?_⟩
    intro j; fin_cases j <;> simp [exampleObtuse, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[(0), (-1 / 2000), (0)], TipPiercing.normal_of_values 0 ?_⟩
    intro j; fin_cases j <;> simp [exampleObtuse, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[(-107 / 218000), (111 / 436000), (1 / 1000)], TipPiercing.normal_of_values 1 ?_⟩
    intro j; fin_cases j <;> simp [exampleObtuse, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[(1 / 2000), (3 / 4000), (-111 / 8125)], TipPiercing.normal_of_values 1 ?_⟩
    intro j; fin_cases j <;> simp [exampleObtuse, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[(1 / 2000), (-753 / 1324000), (1 / 1000)], TipPiercing.normal_of_values 1 ?_⟩
    intro j; fin_cases j <;> simp [exampleObtuse, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[(1 / 2000), (161029 / 589021600), (27578 / 92034625)], TipPiercing.normal_of_values 1 ?_⟩
    intro j; fin_cases j <;> simp [exampleObtuse, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[(120427 / 648752000), (-22569 / 1297504000), (1 / 1000)], TipPiercing.normal_of_values 1 ?_⟩
    intro j; fin_cases j <;> simp [exampleObtuse, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[(26141 / 1631604000), (331549 / 652641600), (9417 / 33991750)], TipPiercing.normal_of_values 1 ?_⟩
    intro j; fin_cases j <;> simp [exampleObtuse, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[(363155 / 781259968), (451679 / 1562519936), (16499 / 48828748)], TipPiercing.normal_of_values 1 ?_⟩
    intro j; fin_cases j <;> simp [exampleObtuse, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem exampleObtuse_coordinates : Coordinates exampleObtuse exampleBelowCoordinates := by
  intro i
  ext l
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases l <;> simp [exampleObtuse, exampleBelowCoordinates] <;> norm_num

theorem exampleObtuse_negative : ∃ m, IsOuterNormal exampleObtuse {1, 3, 5} m ∧ ⟪m, exampleObtuse 2 - exampleObtuse 6⟫ < 0 := by
  refine ⟨!₂[(120427 / 648752000), (-22569 / 1297504000), (1 / 1000)], TipPiercing.normal_of_values 1 ?_, ?_⟩
  · intro j; fin_cases j <;> simp [exampleObtuse, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · simp [exampleObtuse, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- The base is not acute, so the solid is locally Rupert. The statements for positive products do not apply. -/
theorem exampleObtuse_isLocallyRupert : IsLocallyRupert (Finset.univ.image exampleObtuse) := by
  by_contra hN
  have a := (baseIsAcuteForCoordinatesBelowOne _ _ exampleObtuse_faces exampleObtuse_coordinates example_below hN 1 0 2 (by decide) (by decide) (by decide)).2
  simp [exampleObtuse, PiLp.inner_apply, Fin.sum_univ_three] at a
  norm_num at a

/-- All conditions of the four statements can hold together, for the SeptopertM18. Its products are positive. -/
theorem exampleM18_conditions_below (h : RightAngledSolidsAroundSeptopertM18AreNotLocallyRupert) :
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal RightAngledTipBounds.exampleM18 t m) ∧
    (∃ q, Coordinates RightAngledTipBounds.exampleM18 q ∧ ∀ i l, i ≠ l → q i l < 1) ∧ ¬ IsLocallyRupert (Finset.univ.image RightAngledTipBounds.exampleM18) := by
  have c := RightAngledTipBounds.exampleM18_conditions
  obtain ⟨q, hq⟩ := exists_coordinates fun s hs => c.1 s (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; tauto)
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten c.1) hq
  exact ⟨c.1, ⟨q, hq, H.coordinates_lt_one (H.positive c.2.1)⟩, RightAngledTipBounds.exampleM18_not_isLocallyRupert h⟩

end MinimalityExtra.AcuteBase
