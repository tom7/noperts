module

public import MinimalityExtra.CappedOctahedron.Statements10
public import MinimalityExtra.AcuteBase
public import MinimalityExtra.SameFacesBelowOne

/-!
# Three vertices at one height

The solid has the type of the Septopert: an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`. In a view in which `x i`, `x j` and `x (3 + i)` have the same height, `x k` is lower, and the outline is `x i`, `x j`, `x (3 + i)`, `x k`, `x (3 + j)`,
a small turn of the view puts the three vertices in order. Then the outline is unimodal.

- `level_first`, `locallyForThreeVerticesAtOneHeight`: this statement, for all lengths and angles.
- `foot_view`: the direction of the view from the foot of the altitude of the tip.
- `equal_heights_first`, `locallyForThreeVerticesAtOneHeightOverTheFoot`: the three lines from the tip meet the plane of the base such that the piercing numbers have the sum `1`, and the point with these coordinates is the foot of the altitude.
- `cot_le`, `numbers`, `locallyForTwoCoordinatesAndTwoProducts`: conditions without the metric.
- `exampleLevel`: a solid to which all this applies.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

namespace ThreeAtOneHeight

open TipPiercing Below AcuteBase

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-! ## The view -/

theorem strict_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {u : ℝ³} (t2 : ⟪t 2, u⟫ < 0) (f0 : ⟪f 0, u⟫ < 0) (f1 : ⟪f 1, u⟫ < 0) (f2 : 0 < ⟪f 2, u⟫)
    (g0 : 0 < ⟪g 0, u⟫) (g1 : 0 < ⟪g 1, u⟫) (g2 : 0 < ⟪g 2, u⟫) (p1 : ⟪x 1 - x 6, u⟫ < ⟪x 0 - x 6, u⟫) (p2 : ⟪x 3 - x 6, u⟫ < ⟪x 1 - x 6, u⟫) (p3 : ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) :
    IsLocallyRupert (Finset.univ.image x) := by
  have hu0 : u ≠ 0 := fun k => by rw [k, inner_zero_right] at f0; exact lt_irrefl _ f0
  obtain ⟨m1, m2, m3, -, m5, m6, -⟩ := H.sides hD u 0
  exact rim5 (v := 0) H.injective hu0 0 1 3 2 4 (by decide) (m1 (.inl f2) (.inl t2)) (m2 (.inl g1) (.inl f0)) (m3 (.inl g2) (.inl f0)) (m5 (.inl g2) (.inl f1)) (m6 (.inl g0) (.inl f1)) p1 p2 p3

/-- The heights go down from `x 0` over `x 1`, `x 3` to `x 2`, and the outline has the fifth corner `x 4`. -/
theorem strict (H : Solid x q t f g) {u : ℝ³} (t2 : ⟪t 2, u⟫ < 0) (f0 : ⟪f 0, u⟫ < 0) (f1 : ⟪f 1, u⟫ < 0) (f2 : 0 < ⟪f 2, u⟫)
    (g0 : 0 < ⟪g 0, u⟫) (g1 : 0 < ⟪g 1, u⟫) (g2 : 0 < ⟪g 2, u⟫) (p1 : ⟪x 1 - x 6, u⟫ < ⟪x 0 - x 6, u⟫) (p2 : ⟪x 3 - x 6, u⟫ < ⟪x 1 - x 6, u⟫) (p3 : ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) :
    IsLocallyRupert (Finset.univ.image x) := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine of_neg (strict_aux H.neg ?_ (u := -u) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [TipPiercing.neg_sub', det_neg]; linarith
    all_goals simp only [TipPiercing.neg_sub', inner_neg_neg]; assumption
  · exact strict_aux H hD t2 f0 f1 f2 g0 g1 g2 p1 p2 p3

/-- A direction in which `x 0`, `x 1`, `x 3` are in strict order. -/
theorem turn (H : Solid x q t f g) : ∃ w : ℝ³, ⟪x 0 - x 6, w⟫ = 1 ∧ ⟪x 1 - x 6, w⟫ = 0 ∧ ⟪x 3 - x 6, w⟫ = -1 := by
  obtain ⟨⟨e1, e2⟩, -, e5, e6⟩ := H.tip
  have q02 := H.pos.1.2.2
  obtain ⟨w, hw⟩ : ∃ w, w = (-1 : ℝ) • t 0 + ((q 0 0 + 1) / q 0 2) • t 2 := ⟨_, rfl⟩
  have k0 : ⟪x 0 - x 6, w⟫ = 1 := by
    rw [hw, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm, H.nt0, real_inner_comm, e5]; ring
  have k1 : ⟪x 1 - x 6, w⟫ = 0 := by
    rw [hw, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm, e1, real_inner_comm, e6]; ring
  have k2 : ⟪x 2 - x 6, w⟫ = -((q 0 0 + 1) / q 0 2) := by
    rw [hw, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm, e2, real_inner_comm, H.nt2]; ring
  refine ⟨w, k0, k1, ?_⟩
  rw [H.a0, TipPiercing.comb', k0, k1, k2]
  field_simp
  ring

/-- `LocallyForThreeVerticesAtOneHeight` for the order `0`, `1`, `2`. -/
theorem level_first (H : Solid x q t f g) {u : ℝ³} (t2 : ⟪t 2, u⟫ < 0) (f0 : ⟪f 0, u⟫ < 0) (f1 : ⟪f 1, u⟫ < 0) (f2 : 0 < ⟪f 2, u⟫)
    (g0 : 0 < ⟪g 0, u⟫) (g1 : 0 < ⟪g 1, u⟫) (g2 : 0 < ⟪g 2, u⟫) (p1 : ⟪x 1 - x 6, u⟫ ≤ ⟪x 0 - x 6, u⟫) (p2 : ⟪x 3 - x 6, u⟫ ≤ ⟪x 1 - x 6, u⟫) (p3 : ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) :
    IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨w, w0, w1, w3⟩ := turn H
  obtain ⟨ε, e0, E1, E2, E3, E4, E5, E6, E7, E8⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    ((soon (B := -⟪t 2, w⟫) (.inl (neg_pos.2 t2))).and ((soon (B := -⟪f 0, w⟫) (.inl (neg_pos.2 f0))).and ((soon (B := -⟪f 1, w⟫) (.inl (neg_pos.2 f1))).and
    ((soon (B := ⟪f 2, w⟫) (.inl f2)).and ((soon (B := ⟪g 0, w⟫) (.inl g0)).and ((soon (B := ⟪g 1, w⟫) (.inl g1)).and ((soon (B := ⟪g 2, w⟫) (.inl g2)).and
    (soon (B := ⟪x 3 - x 6, w⟫ - ⟪x 2 - x 6, w⟫) (.inl (sub_pos.2 p3))))))))))).exists
  have e0 : 0 < ε := e0
  have k : ∀ m : ℝ³, ⟪m, u + ε • w⟫ = ⟪m, u⟫ + ε * ⟪m, w⟫ := fun m => by rw [inner_add_right, real_inner_smul_right]
  refine strict H (u := u + ε • w) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [k]
  · linarith only [E1]
  · linarith only [E2]
  · linarith only [E3]
  · exact E4
  · exact E5
  · exact E6
  · exact E7
  · rw [k, w0, w1]; linarith only [p1, e0]
  · rw [k, w3, w1]; linarith only [p2, e0]
  · rw [k]; linarith only [E8]

theorem _root_.MinimalityExtra.locallyForThreeVerticesAtOneHeight : LocallyForThreeVerticesAtOneHeight := by
  intro x q h hq i j k hij hjk hik u p1 p2 p3 ht fi fj fk hg
  obtain ⟨t, f, g, H⟩ := exists_solid h hq
  have nt : ∀ l, IsOuterNormal x (![{1, 2, 6}, {0, 2, 6}, {0, 1, 6}] l) (t l) := fun l => by fin_cases l; exacts [H.t0, H.t1, H.t2]
  have nf : ∀ l, IsOuterNormal x (![{1, 2, 3}, {0, 2, 4}, {0, 1, 5}] l) (f l) := fun l => by fin_cases l; exacts [H.f0, H.f1, H.f2]
  have ng : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (g l) := fun l => by fin_cases l; exacts [H.g0, H.g1, H.g2]
  rw [← image_perm hij hjk hik]
  refine level_first (H.perm hij hjk hik) (u := u) (ht _ (nt k)) (fi _ (nf i)) (fj _ (nf j)) (fk _ (nf k)) (hg i _ (ng i)) (hg j _ (ng j)) (hg k _ (ng k)) ?_ ?_ ?_
  · rw [inner_sub_left, inner_sub_left]; exact sub_le_sub_right p1 _
  · rw [inner_sub_left, inner_sub_left]; exact sub_le_sub_right p2 _
  · rw [inner_sub_left, inner_sub_left]; exact sub_lt_sub_right p3 _

/-! ## The direction from the foot of the altitude -/

/-- The heights. `p`, `p'`, `p''` are the edges at the tip and `F` is the altitude. -/
theorem foot_heights {p p' p'' F u : ℝ³} {a b c D₀ D₁ D₂ L K : ℝ} (hc : a + b + c = 1) (hF : F = a • p + b • p' + c • p'') (F0 : ⟪F, p - p''⟫ = 0) (F1 : ⟪F, p' - p''⟫ = 0)
    (d0 : D₀ = ⟪p' - p, p'' - p⟫) (d1 : D₁ = ⟪p - p', p'' - p'⟫) (d2 : D₂ = ⟪p - p'', p' - p''⟫) (hu : u = L • F + K • (D₁ • (p - p'') + D₀ • (p' - p''))) :
    ⟪p, u⟫ = L * ⟪F, F⟫ + c * (K * (D₀ * D₁ + D₁ * D₂ + D₂ * D₀)) ∧ ⟪p', u⟫ = L * ⟪F, F⟫ + c * (K * (D₀ * D₁ + D₁ * D₂ + D₂ * D₀)) ∧
      ⟪p'', u⟫ = L * ⟪F, F⟫ + c * (K * (D₀ * D₁ + D₁ * D₂ + D₂ * D₀)) - K * (D₀ * D₁ + D₁ * D₂ + D₂ * D₀) := by
  have s02 : ⟪p - p'', p - p''⟫ = D₀ + D₂ := by rw [d0, d2]; simp only [inner_sub_left, inner_sub_right, real_inner_comm p p', real_inner_comm p p'', real_inner_comm p' p'']; ring
  have s12 : ⟪p' - p'', p' - p''⟫ = D₁ + D₂ := by rw [d1, d2]; simp only [inner_sub_left, inner_sub_right, real_inner_comm p' p'']; ring
  have a1 : ⟪p - p'', u⟫ = K * (D₀ * D₁ + D₁ * D₂ + D₂ * D₀) := by
    rw [hu]; simp only [inner_add_right, real_inner_smul_right]
    rw [real_inner_comm, F0, s02, ← d2]; ring
  have a2 : ⟪p' - p'', u⟫ = K * (D₀ * D₁ + D₁ * D₂ + D₂ * D₀) := by
    rw [hu]; simp only [inner_add_right, real_inner_smul_right]
    rw [real_inner_comm, F1, s12, real_inner_comm, ← d2]; ring
  have a3 : ⟪F, u⟫ = L * ⟪F, F⟫ := by
    rw [hu]; simp only [inner_add_right, real_inner_smul_right]
    rw [F0, F1]; ring
  have a4 : ⟪F, u⟫ = a * ⟪p, u⟫ + b * ⟪p', u⟫ + c * ⟪p'', u⟫ := by nth_rewrite 1 [hF]; exact TipPiercing.comb' _ _ _ _ _ _ _
  rw [inner_sub_left] at a1 a2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination a3 - a4 + (1 - a) * a1 - b * a2 - ⟪p'', u⟫ * hc - (K * (D₀ * D₁ + D₁ * D₂ + D₂ * D₀)) * hc
  · linear_combination a3 - a4 - a * a1 + (1 - b) * a2 - ⟪p'', u⟫ * hc - (K * (D₀ * D₁ + D₁ * D₂ + D₂ * D₀)) * hc
  · linear_combination a3 - a4 - a * a1 - b * a2 - ⟪p'', u⟫ * hc - (K * (D₀ * D₁ + D₁ * D₂ + D₂ * D₀)) * hc

/-- **The view from the foot of the altitude.** The foot has the coordinates `a`, `b`, `c` in the triangle, which need not be the piercing numbers. The three vertices `x 0`, `x 1`, `x 3` have the same height. -/
theorem foot_view (H : Solid x q t f g) {F : ℝ³} {a b c D₀ D₁ D₂ R E Δ K S₀ S₁ S₂ : ℝ} (hc : a + b + c = 1) (hF : F = a • (x 0 - x 6) + b • (x 1 - x 6) + c • (x 2 - x 6))
    (F0 : ⟪F, (x 0 - x 6) - (x 2 - x 6)⟫ = 0) (F1 : ⟪F, (x 1 - x 6) - (x 2 - x 6)⟫ = 0)
    (d0 : D₀ = ⟪(x 1 - x 6) - (x 0 - x 6), (x 2 - x 6) - (x 0 - x 6)⟫) (d1 : D₁ = ⟪(x 0 - x 6) - (x 1 - x 6), (x 2 - x 6) - (x 1 - x 6)⟫) (d2 : D₂ = ⟪(x 0 - x 6) - (x 2 - x 6), (x 1 - x 6) - (x 2 - x 6)⟫)
    (hR : R = q 0 0 + q 0 1 + q 0 2 - 1) (hE : E = q 0 2 - c * R) (hΔ : Δ = D₀ * D₁ + D₁ * D₂ + D₂ * D₀) (hK : K = R * ⟪F, F⟫) (K0 : 0 < K * Δ)
    (h0 : S₀ = E * Δ * a + K * D₁) (h1 : S₁ = E * Δ * b + K * D₀) (h2 : S₂ = E * Δ * c - K * (D₀ + D₁))
    (t2 : 0 < S₂) (f0 : q 0 0 * (E * Δ) < S₀ * R) (f1 : q 1 1 * (E * Δ) < S₁ * (q 1 0 + q 1 1 + q 1 2 - 1)) (f2 : S₂ * (q 2 0 + q 2 1 + q 2 2 - 1) < q 2 2 * (E * Δ))
    (g0 : 0 < S₀ + S₁ * ⟪g 0, x 1 - x 6⟫ + S₂ * ⟪g 0, x 2 - x 6⟫) (g1 : 0 < S₀ * ⟪g 1, x 0 - x 6⟫ + S₁ + S₂ * ⟪g 1, x 2 - x 6⟫) (g2 : 0 < S₀ * ⟪g 2, x 0 - x 6⟫ + S₁ * ⟪g 2, x 1 - x 6⟫ + S₂) :
    IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨u, hu⟩ : ∃ u, u = S₀ • (x 0 - x 6) + S₁ • (x 1 - x 6) + S₂ • (x 2 - x 6) := ⟨_, rfl⟩
  have hu' : u = (E * Δ) • F + K • (D₁ • ((x 0 - x 6) - (x 2 - x 6)) + D₀ • ((x 1 - x 6) - (x 2 - x 6))) := by
    rw [hu, hF, h0, h1, h2]; module
  obtain ⟨k0, k1, k2⟩ := foot_heights hc hF F0 F1 d0 d1 d2 hu'
  rw [← hΔ] at k0 k1 k2
  have k3 : ⟪x 3 - x 6, u⟫ = E * Δ * ⟪F, F⟫ + c * (K * Δ) := by
    rw [H.a0, TipPiercing.comb', k0, k1, k2, hE, hK, hR]; ring
  obtain ⟨-, -, e5, e6⟩ := H.tip
  obtain ⟨⟨n1, n2, n3⟩, ⟨m0, m1, m2⟩, -⟩ := H.next
  obtain ⟨⟨q00, -, -⟩, ⟨-, q11, -⟩, -, -, q22⟩ := H.pos
  have s : S₀ + S₁ + S₂ = E * Δ := by rw [h0, h1, h2]; linear_combination E * Δ * hc
  refine level_first H (u := u) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by rw [k0, k1]) (by rw [k3, k1]) (by rw [k3, k2]; linarith only [K0]) <;> rw [hu, TipPiercing.comb]
  · rw [e5, e6, H.nt2]; linarith only [t2]
  · rw [H.nf0, n1]
    refine neg_of_mul_neg_right (a := q 0 0) ?_ q00.le
    have : q 0 0 * (S₀ * ⟪f 0, x 0 - x 6⟫ + S₁ * 1 + S₂ * 1) = q 0 0 * (E * Δ) - S₀ * R := by rw [hR]; linear_combination S₀ * m0 + q 0 0 * s
    linarith only [this, f0]
  · rw [H.nf1, n2]
    refine neg_of_mul_neg_right (a := q 1 1) ?_ q11.le
    have : q 1 1 * (S₀ * 1 + S₁ * ⟪f 1, x 1 - x 6⟫ + S₂ * 1) = q 1 1 * (E * Δ) - S₁ * (q 1 0 + q 1 1 + q 1 2 - 1) := by linear_combination S₁ * m1 + q 1 1 * s
    linarith only [this, f1]
  · rw [H.nf2, n3]
    refine pos_of_mul_pos_right (a := q 2 2) ?_ q22.le
    have : q 2 2 * (S₀ * 1 + S₁ * 1 + S₂ * ⟪f 2, x 2 - x 6⟫) = q 2 2 * (E * Δ) - S₂ * (q 2 0 + q 2 1 + q 2 2 - 1) := by linear_combination S₂ * m2 + q 2 2 * s
    linarith only [this, f2]
  · rw [H.ng0]; linarith only [g0]
  · rw [H.ng1]; linarith only [g1]
  · rw [H.ng2]; linarith only [g2]

/-! ## The foot is the point of the piercing numbers -/

/-- The product of a direction with the normal of a face at a vertex of the base. `n`, `n'` are the values of the normal at the other two vertices, `a`, `b` are the piercing numbers there, and `r`, `s` are the ratios `R / (q - c * R)`. -/
theorem face_pos {L A B a b n n' r s e e' R R' : ℝ} (a0 : 0 < a) (b0 : 0 < b) (e0 : 0 < e) (e1 : 0 < e') (R0 : 0 < R) (R1 : 0 < R') (hr : r = R' / e') (hs : s = R / e)
    (h : a * R * (1 - n) + (e + b * R) * (1 - n') = R) (h' : (e' + a * R') * (1 - n) + b * R' * (1 - n') = R') (k : A * r + B * s < L) :
    0 < L - (a * L + A) * (1 - n) - (b * L + B) * (1 - n') := by
  have r0 : 0 < r := by rw [hr]; exact div_pos R1 e1
  have s0 : 0 < s := by rw [hs]; exact div_pos R0 e0
  have hr' : r * e' = R' := by rw [hr]; exact div_mul_cancel₀ _ e1.ne'
  have hs' : s * e = R := by rw [hs]; exact div_mul_cancel₀ _ e0.ne'
  obtain ⟨y, hy⟩ : ∃ y, y = 1 - a * (1 - n) - b * (1 - n') := ⟨_, rfl⟩
  have k1 : 1 - n = r * y := mul_left_cancel₀ e1.ne' (by rw [hy]; linear_combination h' - (1 - a * (1 - n) - b * (1 - n')) * hr')
  have k2 : 1 - n' = s * y := mul_left_cancel₀ e0.ne' (by rw [hy]; linear_combination h - (1 - a * (1 - n) - b * (1 - n')) * hs')
  have y0 : 0 < y := by
    refine pos_of_mul_pos_right (a := 1 + a * r + b * s) ?_ (by positivity)
    have : (1 + a * r + b * s) * y = 1 := by linear_combination hy - a * k1 - b * k2
    rw [this]; exact one_pos
  have : L - (a * L + A) * (1 - n) - (b * L + B) * (1 - n') = y * (L - (A * r + B * s)) := by linear_combination -L * hy - A * k1 - B * k2
  rw [this]; exact mul_pos y0 (sub_pos.2 k)

/-- `c * r < 1` for a ratio `r`. -/
theorem ratio_lt {c R e : ℝ} (e0 : 0 < e) (h : c * R < e) : c * (R / e) < 1 := by rw [← mul_div_assoc]; exact (div_lt_one e0).2 h

/-- The coordinates without the part of the foot are positive, and the other coordinate below one gives a bound. -/
theorem parts (H : Solid x q t f g) {R c : Fin 3 → ℝ} (hR : ∀ i, R i = ∑ j, q i j - 1) (hc : ∀ i, c i = q i i / R i) (h1 : ∑ l, c l = 1) (B : ∀ i l, i ≠ l → q i l < 1) :
    (∀ i, 0 < R i) ∧ (∀ i, c i * R i = q i i) ∧ (∀ i, 0 < c i) ∧ ∀ i j k, i ≠ j → j ≠ k → i ≠ k → c j * R i < q i k - c k * R i := by
  have R0 : ∀ i, 0 < R i := fun i => by rw [hR]; exact H.nums.height i
  have m : ∀ i, c i * R i = q i i := fun i => by rw [hc]; exact div_mul_cancel₀ _ (R0 i).ne'
  refine ⟨R0, m, fun i => by rw [hc]; exact div_pos (H.nums.pos i i) (R0 i), fun i j k hij hjk hik => ?_⟩
  have a := hR i
  rw [RightAngledTipBounds.sum_three _ hij hjk hik] at a h1
  have b : (c i + c j + c k) * R i = R i := by rw [h1, one_mul]
  linarith only [a, b, m i, B i j hij]

/-- `LocallyForThreeVerticesAtOneHeightOverTheFoot` for the order `0`, `1`, `2`, if the triangle is acute at `x 0` and `x 1`. -/
theorem equal_heights_first (H : Solid x q t f g) {R c : Fin 3 → ℝ} {F : ℝ³} {D₀ D₁ D₂ W Δ : ℝ} (hR : ∀ i, R i = ∑ j, q i j - 1) (hc : ∀ i, c i = q i i / R i) (hs : ∑ l, c l = 1) (B : ∀ i l, i ≠ l → q i l < 1)
    (hF : F = c 0 • (x 0 - x 6) + c 1 • (x 1 - x 6) + c 2 • (x 2 - x 6)) (F0 : ⟪F, (x 0 - x 6) - (x 2 - x 6)⟫ = 0) (F1 : ⟪F, (x 1 - x 6) - (x 2 - x 6)⟫ = 0) (hW : W = ⟪F, F⟫)
    (d0 : D₀ = ⟪(x 1 - x 6) - (x 0 - x 6), (x 2 - x 6) - (x 0 - x 6)⟫) (d1 : D₁ = ⟪(x 0 - x 6) - (x 1 - x 6), (x 2 - x 6) - (x 1 - x 6)⟫) (d2 : D₂ = ⟪(x 0 - x 6) - (x 2 - x 6), (x 1 - x 6) - (x 2 - x 6)⟫)
    (D0 : 0 < D₀) (D1 : 0 < D₁) (hΔ : Δ = D₀ * D₁ + D₁ * D₂ + D₂ * D₀)
    (k1 : R 0 * W * (D₀ + D₁) < c 2 * (q 0 2 - c 2 * R 0) * Δ)
    (k2 : R 0 * W * (D₁ * (R 2 / (q 2 0 - c 0 * R 2)) - (D₀ + D₁) * (R 0 / (q 0 2 - c 2 * R 0))) < (q 0 2 - c 2 * R 0) * Δ)
    (k3 : R 0 * W * (D₀ * (R 2 / (q 2 1 - c 1 * R 2)) - (D₀ + D₁) * (R 1 / (q 1 2 - c 2 * R 1))) < (q 0 2 - c 2 * R 0) * Δ) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨R0, m, c0, P⟩ := parts H hR hc hs B
  rw [Fin.sum_univ_three] at hs
  have E : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < q i k - c k * R i := fun i j k a b d => (mul_pos (c0 j) (R0 i)).trans (P i j k a b d)
  have W0 : 0 < W := by
    rw [hW]
    refine real_inner_self_pos.2 fun h => ?_
    have : ⟪t 2, F⟫ = -c 2 := by rw [hF, TipPiercing.comb, H.tip.2.2.1, H.tip.2.2.2, H.nt2]; ring
    rw [h, inner_zero_right] at this
    linarith only [this, c0 2]
  have e02 := E 0 1 2 (by decide) (by decide) (by decide)
  have e01 := E 0 2 1 (by decide) (by decide) (by decide)
  have e12 := E 1 0 2 (by decide) (by decide) (by decide)
  have e10 := E 1 2 0 (by decide) (by decide) (by decide)
  have e20 := E 2 1 0 (by decide) (by decide) (by decide)
  have e21 := E 2 0 1 (by decide) (by decide) (by decide)
  have K0 : 0 < R 0 * W := mul_pos (R0 0) W0
  have Δ0 : 0 < Δ := by
    refine pos_of_mul_pos_right (a := c 2 * (q 0 2 - c 2 * R 0)) ?_ (mul_pos (c0 2) e02).le
    exact (mul_pos K0 (add_pos D0 D1)).trans k1
  have r0 := hR 0
  have r1 := hR 1
  have r2 := hR 2
  rw [Fin.sum_univ_three] at r0 r1 r2
  obtain ⟨⟨g01, g02, -⟩, ⟨g10, g12, -⟩, g20, g21, -⟩ := values H
  have m0 := m 0
  have m1 := m 1
  have m2 := m 2
  have u01 := ratio_lt e01 (P 0 2 1 (by decide) (by decide) (by decide))
  have u10 := ratio_lt e10 (P 1 2 0 (by decide) (by decide) (by decide))
  refine foot_view H hs hF F0 F1 d0 d1 d2 r0 rfl hΔ (by rw [← hW]) (mul_pos K0 Δ0) rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linarith only [k1]
  · rw [← m0]; linarith only [mul_pos (mul_pos K0 D1) (R0 0)]
  · rw [← r1, ← m1]; linarith only [mul_pos (mul_pos K0 D0) (R0 1)]
  · rw [← r2, ← m2]; linarith only [mul_pos (mul_pos K0 (add_pos D0 D1)) (R0 2)]
  · have := face_pos (L := (q 0 2 - c 2 * R 0) * Δ) (A := R 0 * W * D₀) (B := -(R 0 * W * (D₀ + D₁))) (n := ⟪g 0, x 1 - x 6⟫) (n' := ⟪g 0, x 2 - x 6⟫) (c0 1) (c0 2) e12 e21 (R0 1) (R0 2) rfl rfl
      (by linear_combination (1 - ⟪g 0, x 1 - x 6⟫) * m1 - g01 - r1) (by linear_combination (1 - ⟪g 0, x 2 - x 6⟫) * m2 - g02 - r2) (by linarith only [k3])
    refine this.trans_eq ?_
    linear_combination -((q 0 2 - c 2 * R 0) * Δ) * hs
  · have := face_pos (L := (q 0 2 - c 2 * R 0) * Δ) (A := R 0 * W * D₁) (B := -(R 0 * W * (D₀ + D₁))) (n := ⟪g 1, x 0 - x 6⟫) (n' := ⟪g 1, x 2 - x 6⟫) (c0 0) (c0 2) e02 e20 (R0 0) (R0 2) rfl rfl
      (by linear_combination (1 - ⟪g 1, x 0 - x 6⟫) * m0 - g10 - r0) (by linear_combination (1 - ⟪g 1, x 2 - x 6⟫) * m2 - g12 - r2) (by linarith only [k2])
    refine this.trans_eq ?_
    linear_combination -((q 0 2 - c 2 * R 0) * Δ) * hs
  · have := face_pos (L := (q 0 2 - c 2 * R 0) * Δ) (A := R 0 * W * D₁) (B := R 0 * W * D₀) (n := ⟪g 2, x 0 - x 6⟫) (n' := ⟪g 2, x 1 - x 6⟫) (c0 0) (c0 1) e01 e10 (R0 0) (R0 1) rfl rfl
      (by linear_combination (1 - ⟪g 2, x 0 - x 6⟫) * m0 - g20 - r0) (by linear_combination (1 - ⟪g 2, x 1 - x 6⟫) * m1 - g21 - r1) ?_
    · refine this.trans_eq ?_
      linear_combination -((q 0 2 - c 2 * R 0) * Δ) * hs
    · refine lt_of_mul_lt_mul_left (a := c 2) ?_ (c0 2).le
      linarith only [k1, mul_pos (mul_pos K0 D1) (sub_pos.2 u10), mul_pos (mul_pos K0 D0) (sub_pos.2 u01)]

/-- Differences from the tip. -/
theorem diff (x : Fin 7 → ℝ³) (l m : Fin 3) : (![x 0, x 1, x 2] l - x 6) - (![x 0, x 1, x 2] m - x 6) = ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] m := sub_sub_sub_cancel_right _ _ _

theorem delta_perm (D : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : D 0 * D 1 + D 1 * D 2 + D 2 * D 0 = D i * D j + D j * D k + D k * D i := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik | rfl | (simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; ring)

theorem sums_perm (q : Fin 3 → Fin 3 → ℝ) {R : Fin 3 → ℝ} (hR : ∀ i, R i = ∑ j, q i j - 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (l : Fin 3) :
    R (![i, j, k] l) = ∑ m, q (![i, j, k] l) (![i, j, k] m) - 1 := by
  rw [hR, RightAngledTipBounds.sum_three _ hij hjk hik, Fin.sum_univ_three]; rfl

theorem _root_.MinimalityExtra.locallyForThreeVerticesAtOneHeightOverTheFoot : LocallyForThreeVerticesAtOneHeightOverTheFoot := by
  intro x q R c D F W Δ h hq hR hc B hs hF F0 hW hD hΔ i j k hij hjk hik k1 k2 k3
  by_contra hN
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten h) hq
  have pos : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < D i := fun i j k a b d => by rw [hD i j k a b d]; exact (baseIsAcuteForCoordinatesBelowOne x q h hq B hN i j k a b d).2
  refine not_perm hij hjk hik hN (equal_heights_first (H.perm hij hjk hik) (R := fun l => R (![i, j, k] l)) (c := fun l => c (![i, j, k] l)) (F := F) (D₀ := D i) (D₁ := D j) (D₂ := D k) (W := W) (Δ := Δ)
    (sums_perm q hR hij hjk hik) (fun l => hc _) ?_ (below_perm hij hjk hik B) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (pos i j k hij hjk hik) (pos j i k hij.symm hik hjk) ?_ k1 k2 k3)
  · rw [Fin.sum_univ_three, ← hs, RightAngledTipBounds.sum_three _ hij hjk hik]; rfl
  · rw [hF, SameFaces.sum_three hij hjk hik]; rfl
  · exact (congrArg (fun v => ⟪F, v⟫) (diff x i k)).trans (F0 i k)
  · exact (congrArg (fun v => ⟪F, v⟫) (diff x j k)).trans (F0 j k)
  · rw [hW, real_inner_self_eq_norm_sq]
  · exact (hD i j k hij hjk hik).trans (congrArg₂ (fun v w => ⟪v, w⟫) (diff x j i) (diff x k i)).symm
  · exact (hD j i k hij.symm hik hjk).trans (congrArg₂ (fun v w => ⟪v, w⟫) (diff x i j) (diff x k j)).symm
  · exact (hD k i j hik.symm hij hjk.symm).trans (congrArg₂ (fun v w => ⟪v, w⟫) (diff x i k) (diff x j k)).symm
  · rw [hΔ, delta_perm D hij hjk hik]

/-! ## Conditions without the metric -/

/-- **An angle of the base, if the angles at the tip are not acute.** `W` is the square of the altitude, `D₀`, `D₁`, `D₂` are the products of the sides of the triangle, and the foot has the coordinates `a`, `b`, `c`. -/
theorem cot_le {p p' p'' F : ℝ³} {a b c D₀ D₁ D₂ : ℝ} (a0 : 0 < a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (hc : a + b + c = 1) (hF : F = a • p + b • p' + c • p'') (F0 : ⟪F, p - p''⟫ = 0) (F1 : ⟪F, p' - p''⟫ = 0)
    (d0 : D₀ = ⟪p' - p, p'' - p⟫) (d1 : D₁ = ⟪p - p', p'' - p'⟫) (d2 : D₂ = ⟪p - p'', p' - p''⟫) (g1 : ⟪p, p'⟫ ≤ 0) (g2 : ⟪p, p''⟫ ≤ 0) (g3 : ⟪p', p''⟫ ≤ 0) :
    ⟪F, F⟫ * D₀ ≤ b * c * (D₀ * D₁ + D₁ * D₂ + D₂ * D₀) := by
  obtain ⟨W, hW⟩ : ∃ W, W = ⟪F, F⟫ := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; exact real_inner_self_nonneg
  have s : W = a * ⟪F, p⟫ + b * ⟪F, p'⟫ + c * ⟪F, p''⟫ := by rw [hW]; nth_rewrite 2 [hF]; exact TipPiercing.comb _ _ _ _ _ _ _
  rw [inner_sub_right] at F0 F1
  have e0 : ⟪F, p⟫ = W := by linear_combination -s + (1 - a) * F0 - b * F1 - ⟪F, p''⟫ * hc
  have e1 : ⟪F, p'⟫ = W := by linear_combination -s - a * F0 + (1 - b) * F1 - ⟪F, p''⟫ * hc
  have e2 : ⟪F, p''⟫ = W := by linear_combination -s - a * F0 - b * F1 - ⟪F, p''⟫ * hc
  rw [hF, TipPiercing.comb'] at e0 e1 e2
  simp only [inner_sub_left, inner_sub_right, real_inner_comm p p', real_inner_comm p p'', real_inner_comm p' p''] at d0 d1 d2 e0 e1 e2
  rw [← hW]
  obtain ⟨S, hS⟩ : ∃ S, S = a * (b + c) * D₀ + b * (a + c) * D₁ + c * (a + b) * D₂ := ⟨_, rfl⟩
  have hS' : S = a * ⟪p, p⟫ + b * ⟪p', p'⟫ + c * ⟪p'', p''⟫ - W := by
    rw [hS, d0, d1, d2]; linear_combination -(a * e0 + b * e1 + c * e2) + (a * ⟪p, p⟫ + b * ⟪p', p'⟫ + c * ⟪p'', p''⟫ - W) * hc
  have l1 : ⟪p, p'⟫ = W + c * D₂ - S := by rw [hS', d2]; linear_combination e0 + e1 - ⟪p, p'⟫ * hc
  have l2 : ⟪p, p''⟫ = W + b * D₁ - S := by rw [hS', d1]; linear_combination e0 + e2 - ⟪p, p''⟫ * hc
  have l3 : ⟪p', p''⟫ = W + a * D₀ - S := by rw [hS', d0]; linear_combination e1 + e2 - ⟪p', p''⟫ * hc
  have key : a * (b * c * (D₀ * D₁ + D₁ * D₂ + D₂ * D₀) - W * D₀) =
      a * (⟪p, p'⟫ * ⟪p, p''⟫ + W * -⟪p', p''⟫) + b * ((W - ⟪p, p'⟫) * -⟪p', p''⟫) + c * ((W - ⟪p, p''⟫) * -⟪p', p''⟫) := by
    have ha : a = 1 - b - c := by linarith only [hc]
    rw [l1, l2, l3, hS, ha]; ring
  refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := a) ?_ a0)
  rw [key]
  have n1 := neg_nonneg.2 g1
  have n2 := neg_nonneg.2 g2
  have n3 := neg_nonneg.2 g3
  have := mul_nonneg a0.le (add_nonneg (mul_nonneg_of_nonpos_of_nonpos g1 g2) (mul_nonneg W0 n3))
  have := mul_nonneg b0 (mul_nonneg (show 0 ≤ W - ⟪p, p'⟫ by linarith only [W0, n1]) n3)
  have := mul_nonneg c0 (mul_nonneg (show 0 ≤ W - ⟪p, p''⟫ by linarith only [W0, n2]) n3)
  linarith

/-- The three inequalities from the bounds for `W * D₀` and `W * D₁`. Here `E = q 0 2 - c * R`, and `r`, `r'`, `s`, `s'` are ratios. -/
theorem numbers {a b c R E W D₀ D₁ Δ r r' s s' : ℝ} (c0 : 0 < c) (R0 : 0 < R) (E0 : 0 < E) (W0 : 0 < W) (D0 : 0 < D₀) (D1 : 0 < D₁) (Δ0 : 0 < Δ)
    (r0 : 0 < r) (r1 : b * r < 1) (r0' : 0 < r') (r1' : a * r' < 1) (s0 : 0 < s) (s0' : 0 < s') (w0 : W * D₀ ≤ b * c * Δ) (w1 : W * D₁ ≤ a * c * Δ)
    (h : R * (a + b) < E) (h1 : R * (a * c) ≤ b * E) (h2 : R * (b * c) ≤ a * E) :
    R * W * (D₀ + D₁) < c * E * Δ ∧ R * W * (D₁ * r - (D₀ + D₁) * s) < E * Δ ∧ R * W * (D₀ * r' - (D₀ + D₁) * s') < E * Δ := by
  have K : 0 < R * W * (D₀ + D₁) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left (add_le_add w0 w1) R0.le, mul_lt_mul_of_pos_right h (mul_pos c0 Δ0)]
  · have i1 := mul_le_mul_of_nonneg_left w1 (mul_pos R0 r0).le
    have i2 := mul_le_mul_of_nonneg_right h1 (mul_pos Δ0 r0).le
    have i3 := mul_lt_mul_of_pos_right r1 (mul_pos E0 Δ0)
    linarith only [i1, i2, i3, mul_pos K s0]
  · have i1 := mul_le_mul_of_nonneg_left w0 (mul_pos R0 r0').le
    have i2 := mul_le_mul_of_nonneg_right h2 (mul_pos Δ0 r0').le
    have i3 := mul_lt_mul_of_pos_right r1' (mul_pos E0 Δ0)
    linarith only [i1, i2, i3, mul_pos K s0']

theorem _root_.MinimalityExtra.locallyForTwoCoordinatesAndTwoProducts : LocallyForTwoCoordinatesAndTwoProducts := by
  intro x q R c h hq hR hc B hs hF i j k hij hjk hik k1 k2 k3
  by_contra hN
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten h) hq
  obtain ⟨n, hn⟩ := h {3, 4, 5} (by decide)
  obtain ⟨R0, m, c0, P⟩ := parts H hR hc hs B
  have E : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < q i k - c k * R i := fun i j k a b d => (mul_pos (c0 j) (R0 i)).trans (P i j k a b d)
  obtain ⟨F, eF⟩ : ∃ F, F = ∑ l, c l • (![x 0, x 1, x 2] l - x 6) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin 3 → ℝ, ∀ i j k, i ≠ j → j ≠ k → i ≠ k → D i = ⟪![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] i⟫ := by
    refine ⟨![⟪x 1 - x 0, x 2 - x 0⟫, ⟪x 0 - x 1, x 2 - x 1⟫, ⟪x 0 - x 2, x 1 - x 2⟫], fun i j k a b d => ?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl a | exact absurd rfl b | exact absurd rfl d | rfl | exact real_inner_comm _ _
  rw [← eF] at hF
  have pos : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < D i := fun i j k a b d => by rw [hD i j k a b d]; exact (baseIsAcuteForCoordinatesBelowOne x q h hq B hN i j k a b d).2
  have D0 := pos i j k hij hjk hik
  have D1 := pos j i k hij.symm hik hjk
  have D2 := pos k i j hik.symm hij hjk.symm
  have bound : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ‖F‖ ^ 2 * D i ≤ c j * c k * (D 0 * D 1 + D 1 * D 2 + D 2 * D 0) := fun i j k a b d => by
    rw [delta_perm D a b d, ← real_inner_self_eq_norm_sq]
    refine cot_le (p := ![x 0, x 1, x 2] i - x 6) (p' := ![x 0, x 1, x 2] j - x 6) (p'' := ![x 0, x 1, x 2] k - x 6) (c0 i) (c0 j).le (c0 k).le ?_ ?_ ?_ ?_ ?_ ?_ ?_ (no_acute_perm a b d H hn hN B) (no_acute_perm d b.symm a H hn hN B) (no_acute_perm b d.symm a.symm H hn hN B)
    · rw [← hs, RightAngledTipBounds.sum_three _ a b d]
    · rw [eF, SameFaces.sum_three a b d]
    · rw [diff]; exact hF i k
    · rw [diff]; exact hF j k
    · rw [diff, diff]; exact hD i j k a b d
    · rw [diff, diff]; exact hD j i k a.symm d b
    · rw [diff, diff]; exact hD k i j d.symm a b.symm
  have w0 := bound i j k hij hjk hik
  have w1 := bound j i k hij.symm hik hjk
  have W0 : 0 < ‖F‖ ^ 2 := by
    have n : F ≠ 0 := fun n => by
      have e : F = c 0 • (x 0 - x 6) + c 1 • (x 1 - x 6) + c 2 • (x 2 - x 6) := by rw [eF, Fin.sum_univ_three]; rfl
      have : ⟪t 2, F⟫ = -c 2 := by rw [e, TipPiercing.comb, H.tip.2.2.1, H.tip.2.2.2, H.nt2]; ring
      rw [n, inner_zero_right] at this
      linarith only [this, c0 2]
    have := norm_pos_iff.2 n
    positivity
  have hs' := hs
  rw [RightAngledTipBounds.sum_three _ hij hjk hik] at hs'
  have a := hR i
  rw [RightAngledTipBounds.sum_three _ hij hjk hik] at a
  have eki := E k j i hjk.symm hij.symm hik.symm
  have ekj := E k i j hik.symm hij hjk.symm
  have Δ0 : 0 < D 0 * D 1 + D 1 * D 2 + D 2 * D 0 := by rw [delta_perm D hij hjk hik]; positivity
  obtain ⟨n1, n2, n3⟩ := numbers (c0 k) (R0 i) (E i j k hij hjk hik) W0 D0 D1 Δ0 (div_pos (R0 k) eki) (ratio_lt eki (P k j i hjk.symm hij.symm hik.symm)) (div_pos (R0 k) ekj) (ratio_lt ekj (P k i j hik.symm hij hjk.symm))
    (div_pos (R0 i) (E i j k hij hjk hik)) (div_pos (R0 j) (E j i k hij.symm hik hjk)) w0 w1 (by linarith only [a, k1, congrArg (· * R i) hs']) k2 k3
  exact hN (locallyForThreeVerticesAtOneHeightOverTheFoot x q R c D F (‖F‖ ^ 2) _ h hq hR hc B hs eF hF rfl hD rfl i j k hij hjk hik n1 n2 n3)

/-! ## An example -/

/-- A solid with a threefold axis. The tip is the origin. -/
noncomputable def exampleLevel : Fin 7 → ℝ³ := ![!₂[12, 0, 0], !₂[0, 12, 0], !₂[0, 0, 12], !₂[1, 7, 7], !₂[7, 1, 7], !₂[7, 7, 1], !₂[0, 0, 0]]

noncomputable def exampleCoordinates : Fin 3 → Fin 3 → ℝ := ![![1 / 12, 7 / 12, 7 / 12], ![7 / 12, 1 / 12, 7 / 12], ![7 / 12, 7 / 12, 1 / 12]]

theorem example_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal exampleLevel t m := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine RightAngledTipBounds.normal_of_values (-1) 0 0 0 ?_
    intro j; fin_cases j <;> simp [exampleLevel, PiLp.inner_apply, Fin.sum_univ_three]
  · refine RightAngledTipBounds.normal_of_values 0 (-1) 0 0 ?_
    intro j; fin_cases j <;> simp [exampleLevel, PiLp.inner_apply, Fin.sum_univ_three]
  · refine RightAngledTipBounds.normal_of_values 0 0 (-1) 0 ?_
    intro j; fin_cases j <;> simp [exampleLevel, PiLp.inner_apply, Fin.sum_univ_three]
  · refine RightAngledTipBounds.normal_of_values (-2) 1 1 12 ?_
    intro j; fin_cases j <;> simp [exampleLevel, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine RightAngledTipBounds.normal_of_values 1 (-2) 1 12 ?_
    intro j; fin_cases j <;> simp [exampleLevel, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine RightAngledTipBounds.normal_of_values 1 1 (-2) 12 ?_
    intro j; fin_cases j <;> simp [exampleLevel, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine RightAngledTipBounds.normal_of_values 8 5 5 96 ?_
    intro j; fin_cases j <;> simp [exampleLevel, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine RightAngledTipBounds.normal_of_values 5 8 5 96 ?_
    intro j; fin_cases j <;> simp [exampleLevel, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine RightAngledTipBounds.normal_of_values 5 5 8 96 ?_
    intro j; fin_cases j <;> simp [exampleLevel, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine RightAngledTipBounds.normal_of_values 1 1 1 15 ?_
    intro j; fin_cases j <;> simp [exampleLevel, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem exampleLevel_isLocallyRupert : IsLocallyRupert (Finset.univ.image exampleLevel) := by
  refine locallyForTwoCoordinatesAndTwoProducts exampleLevel exampleCoordinates (fun _ => 1 / 4) (fun _ => 1 / 3) example_faces ?_ ?_ ?_ ?_ ?_ ?_ 0 1 2 (by decide) (by decide) (by decide) ?_ ?_ ?_
  · intro i
    ext l
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases l <;> simp [exampleLevel, exampleCoordinates]
  · intro i; fin_cases i <;> simp [exampleCoordinates, Fin.sum_univ_three] <;> norm_num
  · intro i; fin_cases i <;> simp [exampleCoordinates] <;> norm_num
  · intro i l h
    fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [exampleCoordinates]; norm_num)
  · rw [Fin.sum_univ_three]; norm_num
  · intro i j
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [exampleLevel, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals simp [exampleCoordinates]; norm_num

end ThreeAtOneHeight

end MinimalityExtra
