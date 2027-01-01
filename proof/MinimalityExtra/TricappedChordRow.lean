module

public import MinimalityExtra.TricappedSweepAtTheLevelOfTwoCorners
public import MinimalityExtra.PerpendicularChords
public import Rupert.Local
public import MinimalityExtra.TricappedInequalities.Statements1
public import MinimalityExtra.TricappedInequalities.Statements2

@[expose] public section

/-!
# Two perpendicular chords of a tetrahedron with three caps

`l`, `m`, `w` are the edges from the hub to the corners `1`, `2`, `3`, and `e = m - w`. We split along `e`, as in `TricappedViewsAtTheLevelOfTwoCorners`:
`w = n - β e`, `m = n + (1 - β) e`, `l = a + n + (b - β) e` with `a`, `n` perpendicular to `e`. The edge `23` and the segment from the hub to the point
`β m + (1 - β) w` of this edge are perpendicular chords. Looking along `e`, a shadow lies in a box whose sides are parallel to `a + α n` and perpendicular to
it, and for `0 ≤ α ≤ min (c, 1 / d₁)` the second side is known exactly. So a solid that is not Rupert has an inequality for its lengths and angles. Together
    with
rows from views that show that a solid is locally Rupert, this gives a condition on the numbers of the caps alone under which the solid is Rupert.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval

open Minimality.HubW Minimality.HubInFront Minimality.NextToAHubEdge Minimality.ViewsAlongAHubFace Minimality.FourViews

namespace Minimality.TricappedRows

variable {x : Fin 7 → ℝ³} {L : Letters} {Q A P T b β : ℝ}

/-! ### More rows from views -/

/-- The cap `6` is not lower than the hub in the view `l - (1 - q) m - q w`. -/
theorem chordRowLow (S : Shape L) (R : Rows30 L) : 0 ≤ L.dot L.uM (1, -(1 - L.q), -L.q) := by
  have P' := S.pos
  have T' := S.ratios
  have E0 : 0 < L.p + L.q - 1 := T'.EU.1.trans T'.EU.2.1
  have z0 : 0 < L.s + L.q - 1 := T'.EU.1
  have q1 : L.q < 1 := T'.q1
  obtain ⟨ε, e0, e1⟩ := exists_between (show (0 : ℝ) < min ((L.s + L.q - 1) / 2) (min ((L.p + L.q - 1) / 2) (min ((L.q - L.t) / 4) (1 / (2 * L.d1)))) from
    lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith [T'.tq]) (by have := P'.d1; positivity))))
  obtain ⟨e1, e2⟩ := lt_min_iff.1 e1
  obtain ⟨e2, e3⟩ := lt_min_iff.1 e2
  obtain ⟨e3, e4⟩ := lt_min_iff.1 e3
  rw [lt_div_iff₀ (by have := P'.d1; positivity)] at e4
  refine lim0 (b := L.dot L.uM (0, -ε, 2 * ε)) fun θ θ0 θ1 => ?_
  have p0 : 0 < θ * ε := mul_pos θ0 e0
  have p1 : θ * ε ≤ ε := mul_le_of_le_one_left e0.le θ1
  have p2 := mul_le_mul_of_nonneg_left p1 P'.d1.le
  have a0 : 0 < 1 - L.q + θ * ε := by linarith
  have c1 : L.d1 * (1 - (1 - L.q + θ * ε) - (L.q - 2 * (θ * ε))) < 1 := by
    have e : 1 - (1 - L.q + θ * ε) - (L.q - 2 * (θ * ε)) = θ * ε := by ring
    rw [e]; linarith
  have c2 : L.b21 * (1 - L.q + θ * ε) < L.d2 := by
    have := (lt_div_iff₀ P'.b21).1 (show 1 - L.q + θ * ε < L.s by linarith)
    linarith
  have c3 : L.d3 < L.b31 * (L.q - 2 * (θ * ε)) := by
    have := (div_lt_iff₀ P'.b31).1 (show L.t < L.q - 2 * (θ * ε) by linarith)
    linarith
  have c4 : L.d1 * (1 - L.q + θ * ε) < L.b12 := by
    have := (lt_div_iff₀ P'.d1).1 (show 1 - L.q + θ * ε < L.p by linarith)
    linarith
  have c5 : L.d1 * (L.q - 2 * (θ * ε)) < L.b13 := by
    have := (lt_div_iff₀ P'.d1).1 (show L.q - 2 * (θ * ε) < L.q by linarith)
    linarith
  have k := (R.p213.quad _ _ a0 (by linarith [T'.t0]) (by linarith) c1 c2 c3 c4 c5).2.1
  simp only [h_swap, h_rot] at k
  rw [show perm231 (perm132 5) = 6 by decide, h_six P'] at k
  have := mul_nonneg k P'.mu.le
  rw [div_mul_cancel₀ _ P'.mu.ne'] at this
  refine this.trans_eq ?_
  simp only [Letters.dot]; ring

/-- The cap `6` is not higher than the hub in the view `l - w`. -/
theorem chordRowHigh (S : Shape L) (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) : L.dot L.uM (1, 0, -1) ≤ 0 := by
  have P' := S.pos
  have e1 : univ.image (x ∘ perm231) = univ.image x := by
    rw [← image_image, image_univ_equiv]
  have k := (rows M.rot (e1 ▸ hN)).capAgainstBase (show L.d3 ≤ L.b31 from S.h31.le)
  simp only [h_rot] at k
  rw [show perm231 5 = 6 by decide, h_six P'] at k
  have := mul_nonneg k P'.mu.le
  rw [div_mul_cancel₀ _ P'.mu.ne'] at this
  refine neg_nonneg.1 (this.trans_eq ?_)
  simp only [Letters.dot]; ring

/-- The cap `5` is not lower than the hub in the view `m - (1 - r) l - r w`. -/
theorem chordRowCap (S : Shape L) (R : Rows30 L) : 0 ≤ L.dot L.uL (-(1 - L.r), 1, -L.r) := by
  have P' := S.pos
  have T' := S.ratios
  have r1 : L.r < 1 := T'.r1
  have hr : L.η < L.r := T'.hr
  obtain ⟨ε, e0, e1⟩ := exists_between (show (0 : ℝ) < min ((L.r - L.η) / 2) (1 / (2 * L.d2)) from
    lt_min (by linarith) (by have := P'.d2; positivity))
  obtain ⟨e1, e2⟩ := lt_min_iff.1 e1
  rw [lt_div_iff₀ (by have := P'.d2; positivity)] at e2
  refine lim0 (b := L.dot L.uL (0, 0, ε)) fun θ θ0 θ1 => ?_
  have p0 : 0 < θ * ε := mul_pos θ0 e0
  have p1 : θ * ε ≤ ε := mul_le_of_le_one_left e0.le θ1
  have p2 := mul_le_mul_of_nonneg_left p1 P'.d2.le
  have a0 : 0 < 1 - L.r := by linarith
  have β0 : 0 < L.r - θ * ε := by linarith [T'.h0]
  have a1 : 1 - L.r ≤ 1 := by linarith [T'.h0]
  have c1 : L.d2 * (1 - (1 - L.r) - (L.r - θ * ε)) < 1 := by
    have e : 1 - (1 - L.r) - (L.r - θ * ε) = θ * ε := by ring
    rw [e]; linarith
  have c2 : L.b12 * (1 - L.r) < L.d1 := lt_of_le_of_lt (mul_le_of_le_one_right S.b120.le a1) S.h12
  have c3 : L.d3 < L.b32 * (L.r - θ * ε) := by
    have := (div_lt_iff₀ P'.b32).1 (show L.η < L.r - θ * ε by linarith)
    linarith
  have c4 : L.d2 * (1 - L.r) < L.b21 := lt_of_le_of_lt (mul_le_of_le_one_right P'.d2.le a1) S.h21
  have c5 : L.d2 * (L.r - θ * ε) < L.b23 := by
    have := (lt_div_iff₀ P'.d2).1 (show L.r - θ * ε < L.r by linarith)
    linarith
  have k := (R.p123.quad _ _ a0 β0 (by linarith) c1 c2 c3 c4 c5).2.1
  rw [h_five P'] at k
  have := mul_nonneg k P'.lam.le
  rw [div_mul_cancel₀ _ P'.lam.ne'] at this
  refine this.trans_eq ?_
  simp only [Letters.dot]; ring

/-- The cap `5` is not lower than the corner `3` in the view `l + q m - q w`. -/
theorem chordRowApex (S : Shape L) (R : Rows30 L) : L.lam * L.dot vw (1, L.q, -L.q) ≤ L.dot L.uL (1, L.q, -L.q) := by
  have P' := S.pos
  have T' := S.ratios
  have q0 : 0 < L.q := T'.t0.trans T'.tq
  have r0 : 0 < L.r := T'.h0.trans T'.hr
  have r1 : L.r < 1 := T'.r1
  have h1 : L.η < 1 := T'.hr.trans T'.r1
  have iq : 1 < 1 / L.q := (one_lt_div q0).2 T'.q1
  have ir : 1 < 1 / L.r := (one_lt_div r0).2 r1
  have ih : 1 < 1 / L.η := (one_lt_div T'.h0).2 h1
  obtain ⟨ε, e0, e1⟩ := exists_between (show (0 : ℝ) < min ((1 / L.q - 1) / 2) (min ((1 / L.r - 1) / 2) ((1 / L.η - 1) / 2)) from
    lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  obtain ⟨e1, e2⟩ := lt_min_iff.1 e1
  obtain ⟨e2, e3⟩ := lt_min_iff.1 e2
  have key : 0 ≤ L.dot L.uL (1 / L.q, 1, -1) / L.lam - L.dot vw (1 / L.q, 1, -1) := by
    refine lim0 (b := (L.dot L.uL (-ε, ε, 0) / L.lam - L.dot vw (-ε, ε, 0))) fun θ θ0 θ1 => ?_
    have p0 : 0 < θ * ε := mul_pos θ0 e0
    have p1 : θ * ε ≤ ε := mul_le_of_le_one_left e0.le θ1
    obtain ⟨a, ha⟩ : ∃ a, a = 1 / L.q - θ * ε := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = 1 + θ * ε := ⟨_, rfl⟩
    have a1 : 1 < a := by linarith
    have c1 : 1 < c := by linarith
    have a0 : 0 < a := by linarith
    have aq : a * L.q < 1 := (lt_div_iff₀ q0).1 (by linarith)
    have cr : c * L.r < 1 := (lt_div_iff₀ r0).1 (by linarith)
    have ch : c * L.η < 1 := (lt_div_iff₀ T'.h0).1 (by linarith)
    have at' : a * L.t < 1 := lt_trans (mul_lt_mul_of_pos_left T'.tq a0) aq
    have eq' : L.d1 * L.q = L.b13 := mul_div_cancel₀ _ P'.d1.ne'
    have er : L.d2 * L.r = L.b23 := mul_div_cancel₀ _ P'.d2.ne'
    have et : L.b31 * L.t = L.d3 := mul_div_cancel₀ _ P'.b31.ne'
    have eh : L.b32 * L.η = L.d3 := mul_div_cancel₀ _ P'.b32.ne'
    have k := (R.p123.hubQuad a c a0 (by linarith) (lt_of_lt_of_le (show a < 1 * (a + c - 1) by linarith) (mul_le_mul_of_nonneg_right S.d1 (by linarith)))
      (lt_of_lt_of_le (show c < 1 * (a + c - 1) by linarith) (mul_le_mul_of_nonneg_right S.d2 (by linarith)))
      (by rw [← eq']; have := mul_lt_mul_of_pos_left aq P'.d1; linarith)
      (by rw [← er]; have := mul_lt_mul_of_pos_left cr P'.d2; linarith)
      (by rw [← et]; have := mul_lt_mul_of_pos_left at' P'.b31; linarith)
      (by rw [← eh]; have := mul_lt_mul_of_pos_left ch P'.b32; linarith)).2.2.1
    rw [h_three, h_five P'] at k
    refine (sub_nonneg.2 k).trans_eq ?_
    have e : (a, c, (-1 : ℝ)) = (1 / L.q - θ * ε, 1 + θ * ε, -1) := by rw [ha, hc]
    rw [e]
    simp only [Letters.dot]; ring
  have k := mul_nonneg (mul_nonneg key P'.lam.le) q0.le
  have e : (L.dot L.uL (1 / L.q, 1, -1) / L.lam - L.dot vw (1 / L.q, 1, -1)) * L.lam * L.q =
      L.dot L.uL (1, L.q, -L.q) - L.lam * L.dot vw (1, L.q, -L.q) := by
    have h1 : ∀ f : ℝ × ℝ × ℝ, L.dot f (1, L.q, -L.q) = L.q * L.dot f (1 / L.q, 1, -1) := fun f => by
      simp only [Letters.dot]; field_simp
    rw [h1, h1]
    have := P'.lam.ne'
    field_simp
  rw [e] at k
  exact sub_nonneg.1 k

/-! ### The chords -/

theorem chordU_inner (M : Model x L) (u v : ℝ × ℝ × ℝ) : ⟪U x u.1 u.2.1 u.2.2, U x v.1 v.2.1 v.2.2⟫ = L.dot u v := by
  have e : U x v.1 v.2.1 v.2.2 = v.1 • (x 1 - x 0) + v.2.1 • (x 2 - x 0) + v.2.2 • (x 3 - x 0) := rfl
  rw [e]
  simp only [inner_add_right, real_inner_smul_right, M.height, h_one, h_two, h_three]
  simp only [Letters.dot, vw]; ring

/-- A solid whose six inner products are those of independent vectors is not flat. -/
theorem chordInterior (M : Model x L) : (interior (convexHull ℝ ((univ.image x : Finset ℝ³) : Set ℝ³))).Nonempty := by
  have li : LinearIndependent ℝ ![x 1 - x 0, x 2 - x 0, x 3 - x 0] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have z : U x (c 0) (c 1) (c 2) = 0 := by
      rw [Fin.sum_univ_three] at hc; exact hc
    by_contra h
    have h' : ¬ (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0) := fun k => h fun i => by
      fin_cases i; exacts [k.1, k.2.1, k.2.2]
    have p := M.gram _ _ _ h'
    have q := chordU_inner M (c 0, c 1, c 2) (c 0, c 1, c 2)
    simp only [z, inner_zero_left, Letters.dot] at q
    linarith
  have top := li.span_eq_top_of_card_eq_finrank (by simp)
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ ℝ³ ℝ³ ⟨x 0, by simp⟩, eq_top_iff, ← top, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have m : ∀ j, x j ∈ ((univ.image x : Finset ℝ³) : Set ℝ³) := fun j => by simp
  fin_cases i
  exacts [vsub_mem_vectorSpan ℝ (m 1) (m 0), vsub_mem_vectorSpan ℝ (m 2) (m 0), vsub_mem_vectorSpan ℝ (m 3) (m 0)]

/-- The vectors `a`, `n` are independent. -/
theorem chordDet (G : Gram L) (F : Flat L Q A P T b β) : 0 < T ∧ 0 < A * T - P ^ 2 := by
  have key : ∀ t u : ℝ, ¬ (t = 0 ∧ u * β - t * b = 0 ∧ u * (1 - β) - t * (1 - b) = 0) → 0 < A * t ^ 2 + 2 * P * t * u + T * u ^ 2 := by
    intro t u h
    have g := G t (u * β - t * b) (u * (1 - β) - t * (1 - b)) h
    refine pos_of_mul_pos_right (a := Q) (g.trans_eq ?_) F.Q0.le
    rw [F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have T0 : 0 < T := by
    have := key 0 1 (by rintro ⟨-, h1, h2⟩; linarith)
    linarith
  refine ⟨T0, pos_of_mul_pos_right (a := T) ?_ T0.le⟩
  have := key T (-P) (by rintro ⟨h, -⟩; exact T0.ne' h)
  linear_combination this

/-- **The two chords.** A solid that is not Rupert: for `0 ≤ α ≤ min (c, 1 / d₁)` the six numbers below cannot be in a short interval `[lo, hi]`.
Here `D = lam`. They are the sides, in the direction `a + α n`, of the seven vertices as seen along the edge `23`. -/
theorem chordRow (M : Model x L) (S : Shape L) (F : Flat L Q A P T b β) (β0 : 0 < β) (β1 : β < 1) (hR : ¬ IsRupert (univ.image x))
    {α lo hi : ℝ} (α0 : 0 ≤ α) (αc : α ≤ L.c) (α1 : L.d1 * α ≤ 1) :
    let X := A + α * P
    let Y := P + α * T
    (∀ h ∈ [0, Y, X + Y, (L.E * Y - X) / L.lam, (X + L.c * Y) / L.mu, (X + L.K * Y) / L.om], lo ≤ h ∧ h ≤ hi) →
    √T * √(X + α * Y) ≤ (hi - lo) * √T + √(A * T - P ^ 2) := by
  intro X Y hb
  have P' := S.pos
  have T' := S.ratios
  obtain ⟨T0, Δ0⟩ := chordDet M.gram F
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = A * T - P ^ 2 := ⟨_, rfl⟩
  rw [← hΔ] at Δ0 ⊢
  have Q0 := F.Q0
  obtain ⟨Qa, hQa⟩ : ∃ Qa, Qa = X + α * Y := ⟨_, rfl⟩
  rw [← hQa]
  have Qa0 : 0 < Qa := by
    have e : T * Qa = Δ + Y ^ 2 := by rw [hQa, hΔ]; simp only [X, Y]; ring
    exact pos_of_mul_pos_right (by rw [e]; exact add_pos_of_pos_of_nonneg Δ0 (sq_nonneg _)) T0.le
  -- the two screen directions and the second chord
  obtain ⟨fc, hfc⟩ : ∃ fc : ℝ × ℝ × ℝ, fc = (1, α * β - b, α * (1 - β) - (1 - b)) := ⟨_, rfl⟩
  obtain ⟨gc, hgc⟩ : ∃ gc : ℝ × ℝ × ℝ, gc = (-Y, X * β + Y * b, X * (1 - β) + Y * (1 - b)) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = U x fc.1 fc.2.1 fc.2.2 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = U x gc.1 gc.2.1 gc.2.2 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = U x 0 β (1 - β) := ⟨_, rfl⟩
  have e23 : x 2 - x 3 = U x 0 1 (-1) := by simp only [U]; module
  have dots : ∀ u v : ℝ × ℝ × ℝ, ⟪U x u.1 u.2.1 u.2.2, U x v.1 v.2.1 v.2.2⟫ = L.dot u v := chordU_inner M
  have ff : ⟪f, f⟫ = Q * Qa := by
    rw [hf, dots, hfc, hQa]; simp only [X, Y, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have gg : ⟪g, g⟫ = Q * Δ * Qa := by
    rw [hg, dots, hgc, hQa, hΔ]; simp only [X, Y, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have fg : ⟪f, g⟫ = 0 := by
    rw [hf, hg, dots, hfc, hgc]; simp only [X, Y, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have nn : ⟪n, n⟫ = Q * T := by
    rw [hn, dots (0, β, 1 - β) (0, β, 1 - β)]
    simp only [Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have qq : ⟪x 2 - x 3, x 2 - x 3⟫ = Q := by
    rw [e23, dots (0, 1, -1) (0, 1, -1)]; simp only [Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have qn : ⟪x 2 - x 3, n⟫ = 0 := by
    rw [e23, hn, dots (0, 1, -1) (0, β, 1 - β)]; simp only [Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  have norm_of : ∀ (v : ℝ³) (s : ℝ), 0 ≤ s → ⟪v, v⟫ = s ^ 2 → ‖v‖ = s := fun v s s0 h => by
    rw [real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) s0).1 h
  obtain ⟨sQ, hsQ⟩ : ∃ s, s = √Q := ⟨_, rfl⟩
  obtain ⟨sT, hsT⟩ : ∃ s, s = √T := ⟨_, rfl⟩
  obtain ⟨sF, hsF⟩ : ∃ s, s = √Qa := ⟨_, rfl⟩
  obtain ⟨sD, hsD⟩ : ∃ s, s = √Δ := ⟨_, rfl⟩
  rw [← hsT, ← hsF, ← hsD]
  have sQ0 : 0 < sQ := hsQ ▸ Real.sqrt_pos.2 Q0
  have sT0 : 0 < sT := hsT ▸ Real.sqrt_pos.2 T0
  have sF0 : 0 < sF := hsF ▸ Real.sqrt_pos.2 Qa0
  have sD0 : 0 < sD := hsD ▸ Real.sqrt_pos.2 Δ0
  have eQ : Q = sQ ^ 2 := by rw [hsQ, Real.sq_sqrt Q0.le]
  have eT : T = sT ^ 2 := by rw [hsT, Real.sq_sqrt T0.le]
  have eF : Qa = sF ^ 2 := by rw [hsF, Real.sq_sqrt Qa0.le]
  have eD : Δ = sD ^ 2 := by rw [hsD, Real.sq_sqrt Δ0.le]
  have nf : ‖f‖ = sQ * sF := norm_of _ _ (by positivity) (by rw [ff, eQ, eF]; ring)
  have ng : ‖g‖ = sQ * sD * sF := norm_of _ _ (by positivity) (by rw [gg, eQ, eF, eD]; ring)
  have nn' : ‖n‖ = sQ * sT := norm_of _ _ (by positivity) (by rw [nn, eQ, eT]; ring)
  have nq : ‖x 2 - x 3‖ = sQ := norm_of _ _ sQ0.le (by rw [qq, eQ])
  -- the vertices in the two directions
  have D0 : 0 < L.lam := P'.lam
  have mu0 : 0 < L.mu := P'.mu
  have om0 : 0 < L.om := P'.om
  have verts : ∀ i, ∃ h ∈ [0, Y, X + Y, (L.E * Y - X) / L.lam, (X + L.c * Y) / L.mu, (X + L.K * Y) / L.om], ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1 ∧
      ⟪f, x i - x 0⟫ = Q * h ∧ ⟪g, x i - x 0⟫ = Q * Δ * k := by
    intro i
    have c0 : 0 < L.c := T'.c_bounds.1
    have c1 : L.c ≤ 1 := T'.c_bounds.2
    have a1 : α ≤ 1 := αc.trans c1
    have K1 : 1 < L.K := by unfold Letters.K; linarith [T'.tk]
    have eD' : L.lam = L.E + 1 / L.d1 := by
      unfold Letters.lam Letters.D1 Letters.E Letters.p Letters.q
      have := P'.d1.ne'
      field_simp
      ring
    have αd : α ≤ 1 / L.d1 := (le_div_iff₀' P'.d1).2 α1
    have E0 : 0 < L.E := T'.EU.1.trans T'.EU.2.1
    have hfi : ⟪f, x i - x 0⟫ = L.h fc.1 fc.2.1 fc.2.2 i := by rw [hf, M.height]
    have hgi : ⟪g, x i - x 0⟫ = L.h gc.1 gc.2.1 gc.2.2 i := by rw [hg, M.height]
    rw [hfi, hgi]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · refine ⟨0, by simp, 0, le_rfl, zero_le_one, ?_, ?_⟩ <;> simp [Letters.h]
    · refine ⟨X + Y, by simp, 1 - α, by linarith, by linarith, ?_, ?_⟩ <;>
        · simp only [h_one, hfc, hgc, hΔ, X, Y, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
    · refine ⟨Y, by simp, 1, zero_le_one, le_rfl, ?_, ?_⟩ <;>
        · simp only [h_two, hfc, hgc, hΔ, X, Y, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
    · refine ⟨Y, by simp, 1, zero_le_one, le_rfl, ?_, ?_⟩ <;>
        · simp only [h_three, hfc, hgc, hΔ, X, Y, vw, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
    · refine ⟨(X + L.K * Y) / L.om, by simp, (L.K - α) / L.om, div_nonneg (by linarith) om0.le,
        (div_le_one om0).2 (by rw [om_eq' P']; have := one_div_pos.2 P'.b31; linarith), ?_, ?_⟩
      all_goals
        rw [h_four P', mul_div_assoc', div_left_inj₀ om0.ne']
        simp only [hfc, hgc, hΔ, X, Y, Letters.uW, Letters.K, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
    · refine ⟨(L.E * Y - X) / L.lam, by simp, (α + L.E) / L.lam, div_nonneg (by linarith) D0.le,
        (div_le_one D0).2 (by rw [eD']; linarith), ?_, ?_⟩
      all_goals
        rw [h_five P', mul_div_assoc', div_left_inj₀ D0.ne']
        simp only [hfc, hgc, hΔ, X, Y, Letters.uL, Letters.E, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
    · refine ⟨(X + L.c * Y) / L.mu, by simp, (L.c - α) / L.mu, div_nonneg (by linarith) mu0.le,
        (div_le_one mu0).2 (by rw [mu_eq' P']; have := one_div_pos.2 P'.b21; linarith), ?_, ?_⟩
      all_goals
        rw [h_six P', mul_div_assoc', div_left_inj₀ mu0.ne']
        simp only [hfc, hgc, hΔ, X, Y, Letters.uM, Letters.c, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
  -- the two chords give a passage
  by_contra bad
  replace bad := not_le.1 bad
  refine hR (isRupert_of_perpendicular_chords (univ.image x) (chordInterior M) (x 3) (x 2) (x 0) (x 0 + n)
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) ?_ (by rw [add_sub_cancel_left]; exact qn)
    (‖f‖⁻¹ • f) (‖g‖⁻¹ • g) ?_ ?_ ?_
    (⟪‖f‖⁻¹ • f, x 0⟫ + ‖f‖⁻¹ * (Q * lo)) (⟪‖g‖⁻¹ • g, x 0⟫) (‖f‖⁻¹ * (Q * (hi - lo))) (‖g‖⁻¹ * (Q * Δ)) ?_ ?_)
  · have e : x 0 + n = β • x 2 + (1 - β) • x 3 := by rw [hn]; simp only [U]; module
    rw [e]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)) β0.le (by linarith) (by ring)
  · have : ‖f‖ ≠ 0 := by rw [nf]; positivity
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  · have : ‖g‖ ≠ 0 := by rw [ng]; positivity
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  · rw [real_inner_smul_left, real_inner_smul_right, fg, mul_zero, mul_zero]
  · intro v hv
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    obtain ⟨h, hm, k, k0, k1, ef, eg⟩ := verts i
    obtain ⟨l1, l2⟩ := hb h hm
    have split : ∀ u : ℝ³, ⟪u, x i⟫ = ⟪u, x 0⟫ + ⟪u, x i - x 0⟫ := fun u => by rw [inner_sub_right]; ring
    have i1 : 0 ≤ ‖f‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
    have i2 : 0 ≤ ‖g‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
    rw [split (‖f‖⁻¹ • f), split (‖g‖⁻¹ • g), real_inner_smul_left (x := f) (y := x i - x 0), real_inner_smul_left (x := g) (y := x i - x 0), ef, eg]
    have a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l1 Q0.le) i1
    have c := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l2 Q0.le) i1
    have d := mul_nonneg i2 (mul_nonneg (mul_nonneg Q0.le Δ0.le) k0)
    have e := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mul_nonneg Q0.le Δ0.le) k1) i2
    refine ⟨by linarith, by linear_combination c, by linarith, by linarith⟩
  · rw [add_sub_cancel_left, nn', nq, nf, ng, eQ, eD]
    have e : (sQ * sF)⁻¹ * (sQ ^ 2 * (hi - lo)) * (sQ * sT) + (sQ * sD * sF)⁻¹ * (sQ ^ 2 * sD ^ 2) * sQ = sQ ^ 2 * ((hi - lo) * sT + sD) / sF := by
      have := sQ0.ne'
      have := sD0.ne'
      have := sF0.ne'
      field_simp
    rw [e, div_lt_iff₀ sF0]
    have := mul_lt_mul_of_pos_left bad (pow_pos sQ0 2)
    linear_combination this

/-! ### The algebra -/

/-- From the chord inequality with a width `C Y` to a polynomial one. -/
theorem chordSquare {Δ T Qa Y C D : ℝ} (Δ0 : 0 ≤ Δ) (T0 : 0 < T) (Y0 : 0 < Y) (C0 : 0 ≤ C) (e : T * Qa = Δ + Y ^ 2) (le : Qa ≤ D * Y)
    (h : √T * √Qa ≤ C * Y * √T + √Δ) : Y ≤ 4 * D * C ^ 2 * T ^ 2 := by
  have Qa0 : 0 < Qa := pos_of_mul_pos_right (by rw [e]; exact add_pos_of_nonneg_of_pos Δ0 (pow_pos Y0 2)) T0.le
  obtain ⟨R, hR⟩ : ∃ R, R = √T * √Qa := ⟨_, rfl⟩
  have R2 : R ^ 2 = Δ + Y ^ 2 := by rw [hR, mul_pow, Real.sq_sqrt T0.le, Real.sq_sqrt Qa0.le, e]
  have R0 : 0 ≤ R := by rw [hR]; positivity
  have sΔ := Real.sq_sqrt Δ0
  have s0 := Real.sqrt_nonneg Δ
  have sR : √Δ ≤ R := by
    refine (sq_le_sq₀ s0 R0).1 ?_
    rw [sΔ, R2]; linarith [sq_nonneg Y]
  rw [← hR] at h
  have k1 : Y ^ 2 ≤ 2 * R * (C * Y * √T) := by
    have k := mul_le_mul (show R - √Δ ≤ C * Y * √T by linarith) (show R + √Δ ≤ 2 * R by linarith) (by linarith) (by positivity)
    have e' : (R - √Δ) * (R + √Δ) = Y ^ 2 := by linear_combination R2 - sΔ
    linarith
  have k2 : Y ≤ 2 * C * R * √T := by
    refine le_of_mul_le_mul_right ?_ Y0
    linear_combination k1
  have k3 := mul_self_le_mul_self Y0.le k2
  have k4 : Y * Y ≤ 4 * C ^ 2 * T ^ 2 * Qa := by
    refine k3.trans_eq ?_
    have eT := Real.sq_sqrt T0.le
    linear_combination (4 * C ^ 2 * R ^ 2) * eT + (4 * C ^ 2 * T) * R2 - (4 * C ^ 2 * T) * e
  refine le_of_mul_le_mul_right ?_ Y0
  have := mul_le_mul_of_nonneg_left le (show 0 ≤ 4 * C ^ 2 * T ^ 2 by positivity)
  linarith

example : (1 : ℝ) ≤ 4 * 1 * 1 ^ 2 * 1 ^ 2 :=
  chordSquare (Δ := 0) (Qa := 1) (le_refl 0) one_pos one_pos zero_le_one (by norm_num) (by norm_num) (by norm_num)

/-- `β ≤ J T`: `A`, `B`, `T` are the inner products of `v`, `w`, and `S = -v·e`, `β = -w·e`. -/
theorem chordBeta {A B T S β E δ d c z : ℝ} (E0 : 0 ≤ E) (E1 : E ≤ 1) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (d0 : 0 ≤ d) (c0 : 0 < c) (z0 : 0 < z)
    (T0 : 0 < T) (β0 : 0 ≤ β) (S0 : 0 ≤ S) (B0 : 0 ≤ B) (cs : B ^ 2 ≤ A * T) (hub : A + d * S ≤ δ * E * T + (E - δ) * B - d * δ * β)
    (low : z * (S + c * β) ≤ A + c * B) : β ≤ (1 + c) / (c * z) * T := by
  have h1 : A ≤ δ * E * T + (E - δ) * B := by
    linarith [mul_nonneg d0 S0, mul_nonneg (mul_nonneg d0 δ0) β0]
  have BET : B ≤ E * T := by
    by_contra h
    have : 0 < (B - E * T) * (B + δ * T) :=
      mul_pos (by linarith [not_le.1 h]) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (mul_nonneg E0 T0.le) (not_le.1 h)) (mul_nonneg δ0 T0.le))
    linarith [mul_le_mul_of_nonneg_right h1 T0.le]
  have BT : B ≤ T := BET.trans (mul_le_of_le_one_left T0.le E1)
  have AT : A ≤ T := by
    rcases le_total δ E with k | k
    · have := mul_le_mul_of_nonneg_left BET (sub_nonneg.2 k)
      have := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left E0 E1).trans E1) T0.le
      linarith
    · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 k) B0
      have := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left E0 δ1).trans E1) T0.le
      linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos c0 z0)]
  have := mul_nonneg z0.le S0
  have := mul_le_mul_of_nonneg_left BT c0.le
  linarith

example : (0 : ℝ) ≤ (1 + 1) / (1 * 1) * 1 :=
  chordBeta (A := 0) (B := 0) (S := 0) (E := 0) (δ := 0) (d := 0) (le_refl 0) zero_le_one (le_refl 0) zero_le_one (le_refl 0) one_pos one_pos one_pos
    (le_refl 0) (le_refl 0) (le_refl 0) (by norm_num) (by norm_num) (by norm_num)

/-- **The linear row.** -/
theorem chordLinear {T S β E δ J D C B : ℝ} (B0 : 0 ≤ B) (T0 : 0 < T) (β0 : 0 ≤ β) (D0 : 0 ≤ D) (C0 : D = E + δ) (SE : S ≤ E * β)
    (bJ : β ≤ J * T) (sq : B + δ * T - (S + δ * β) * β ≤ 4 * D * C ^ 2 * (T - β ^ 2) ^ 2) (Tβ : β ^ 2 ≤ T) :
    δ - D * J * β ≤ 4 * D * C ^ 2 * T := by
  have h1 : (T - β ^ 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (sub_nonneg.2 Tβ) (by linarith [sq_nonneg β]) 2
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * D * C ^ 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_right SE β0
  have h4 := mul_le_mul_of_nonneg_left bJ (mul_nonneg D0 β0)
  have e : D * β ^ 2 = (E + δ) * β ^ 2 := by rw [C0]
  refine le_of_mul_le_mul_right ?_ T0
  linarith

example : (1 : ℝ) - 1 * 0 * 0 ≤ 4 * 1 * 1 ^ 2 * 1 :=
  chordLinear (T := 1) (S := 0) (E := 0) (B := 0) (le_refl 0) one_pos (le_refl 0) zero_le_one (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- **The row without `β`**, if `β < T + B`. -/
theorem chordGroupOne {T S β E δ D C B : ℝ} (B0 : 0 ≤ B) (BT : B ≤ T) (T0 : 0 < T) (β0 : 0 ≤ β) (δ1 : δ ≤ 1) (D0 : 0 < D) (C1 : 1 ≤ C)
    (eD : D = E + δ) (SE : S ≤ E * β) (βT : β < T + B) (sq : B + δ * T - (S + δ * β) * β ≤ 4 * D * C ^ 2 * (T - β ^ 2) ^ 2) (Tβ : β ^ 2 ≤ T) :
    δ ≤ D * (1 + 4 * C ^ 2) * T := by
  have C2 : 1 ≤ C ^ 2 := one_le_pow₀ C1
  rcases le_or_gt (3 * D * T) 1 with k | k
  · have h1 : (T - β ^ 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (sub_nonneg.2 Tβ) (by linarith [sq_nonneg β]) 2
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * D * C ^ 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_right SE β0
    have h4 : β ^ 2 ≤ T ^ 2 + 3 * T * B := by
      have := mul_self_le_mul_self β0 βT.le
      linarith [mul_le_mul_of_nonneg_right BT B0]
    have h5 := mul_le_mul_of_nonneg_left h4 D0.le
    have h6 := mul_nonneg B0 (sub_nonneg.2 k)
    have e : D * β ^ 2 = (E + δ) * β ^ 2 := by rw [eD]
    refine le_of_mul_le_mul_right ?_ T0
    linarith
  · have h1 := mul_le_mul_of_nonneg_left C2 (mul_nonneg D0.le T0.le)
    linarith

example : (1 : ℝ) ≤ 2 * (1 + 4 * 1 ^ 2) * 1 :=
  chordGroupOne (S := 0) (β := 0) (E := 1) (B := 0) (le_refl 0) zero_le_one one_pos (le_refl 0) le_rfl two_pos le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### The rows of a solid -/

/-- The width factor. -/
noncomputable def Letters.chordC (L : Letters) : ℝ := max (1 + L.E) ((L.E + L.c) / L.mu)
/-- The factor of `β ≤ J T`. -/
noncomputable def Letters.chordJ (L : Letters) : ℝ := (1 + L.c) / (L.c * (L.s + L.q - 1))

/-- **The chord rows.** Suppose that the solid is not Rupert and that `1 / d₁ ≤ c`. In the letters `v·v = A + S²`, `v·w = P + S β`, `w·w = T + β²` (for `e·e =
    1`,
`S = s - b`):
the quadratic row, the linear row, and the row without `β`. -/
theorem chordRows (M : Model x L) (S : Shape L) (R : Rows30 L) (F : Flat L Q A P T b β) (H : FlatRows L A P T b β) (hR : ¬ IsRupert (univ.image x))
    (dc : 1 ≤ L.d1 * L.c) :
    P + T / L.d1 ≤ 4 * L.lam * L.chordC ^ 2 * T ^ 2 ∧
    1 / L.d1 - L.lam * L.chordJ * β ≤ 4 * L.lam * L.chordC ^ 2 * (T + β ^ 2) ∧
    ((L.s + L.k) * β < L.K * (T + β ^ 2) + (P + (L.s - b) * β) → 1 / L.d1 ≤ L.lam * (1 + 4 * L.chordC ^ 2) * (T + β ^ 2)) := by
  have P' := S.pos
  have T' := S.ratios
  have hN : ¬ IsLocallyRupert (univ.image x) := fun h => hR h.isRupert
  obtain ⟨T0, Δ0⟩ := chordDet M.gram F
  have Q0 := F.Q0
  have s1 : L.s < 1 := T'.sp.trans T'.p1
  have β1 : β < 1 := by linarith [H.βb, H.bs]
  have c0 : 0 < L.c := T'.c_bounds.1
  have c1 : L.c ≤ 1 := T'.c_bounds.2
  have K1 : 1 < L.K := by unfold Letters.K; linarith [T'.tk]
  have E0 : 0 < L.E := T'.EU.1.trans T'.EU.2.1
  have E1 : L.E ≤ 1 := by unfold Letters.E; linarith [T'.p1, T'.q1]
  have z0 : 0 < L.s + L.q - 1 := T'.EU.1
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / L.d1 := ⟨_, rfl⟩
  have δ0 : 0 < δ := hδ ▸ one_div_pos.2 P'.d1
  have δ1 : δ ≤ 1 := hδ ▸ (div_le_one P'.d1).2 S.d1
  have dδ : L.d1 * δ = 1 := by rw [hδ, mul_one_div_cancel P'.d1.ne']
  have δc : δ ≤ L.c := by rw [hδ, div_le_iff₀' P'.d1]; exact dc
  have eD : L.lam = L.E + δ := by
    rw [hδ]
    unfold Letters.lam Letters.D1 Letters.E Letters.p Letters.q
    have := P'.d1.ne'
    field_simp
    ring
  have D0 := P'.lam
  have eTd : T / L.d1 = δ * T := by rw [hδ]; ring
  rw [← hδ, eTd]
  obtain ⟨X, hX⟩ : ∃ X, X = A + δ * P := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = P + δ * T := ⟨_, rfl⟩
  rw [← hY]
  -- the row through the hub
  have XY : X ≤ L.E * Y := by
    have Z0 : 0 ≤ L.d1 * b + L.d2 - β := by linarith [mul_pos P'.d1 (H.β0.trans H.βb), S.d2]
    have := mul_le_mul_of_nonneg_left (show L.d1 * A + P ≤ L.E * (L.d1 * P + T) by linarith [H.hub, mul_nonneg H.j0 Z0]) δ0.le
    have e1 : δ * (L.d1 * A + P) = X := by rw [hX]; linear_combination A * dδ
    have e2 : δ * (L.E * (L.d1 * P + T)) = L.E * Y := by rw [hY]; linear_combination L.E * P * dδ
    linarith
  have X0 : 0 < X := by
    have β1' : β < 1 := β1
    have U0 : 0 < b + L.k - L.K * β := by
      have h1 := mul_pos (sub_pos.2 T'.tk) (sub_pos.2 β1')
      unfold Letters.K; linarith [H.βb, T'.t0]
    have F0 : 0 < A + L.K * P := (mul_pos (show 0 < L.p - b by linarith [H.bs, T'.sp]) U0).trans_le H.W
    rw [hX]
    rcases le_or_gt 0 P with p | p
    · linarith [mul_nonneg δ0.le p, F.A0]
    · linarith [mul_nonneg_of_nonpos_of_nonpos (show δ - L.K ≤ 0 by linarith) p.le]
  have Y0 : 0 < Y := pos_of_mul_pos_right (X0.trans_le XY) E0.le
  have C1 : 1 + L.E ≤ L.chordC := le_max_left _ _
  have C2 : (L.E + L.c) / L.mu ≤ L.chordC := le_max_right _ _
  have C0 : 1 ≤ L.chordC := by linarith
  -- the chords at α = 1 / d₁
  have sq : Y ≤ 4 * L.lam * L.chordC ^ 2 * T ^ 2 := by
    have key := chordRow M S F H.β0 β1 hR (α := δ) (lo := 0) (hi := L.chordC * Y) δ0.le δc dδ.le
    simp only [← hX, ← hY, sub_zero] at key
    refine chordSquare (Δ := A * T - P ^ 2) (Qa := X + δ * Y) Δ0.le T0 Y0 (by linarith) (by rw [hX, hY]; ring) (by rw [eD]; linarith) (key ?_)
    have CY : Y ≤ L.chordC * Y := le_mul_of_one_le_left Y0.le C0
    have CE := mul_le_mul_of_nonneg_right C1 Y0.le
    have big : 0 ≤ L.chordC * Y := Y0.le.trans CY
    intro h hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, big⟩
    · exact ⟨Y0.le, CY⟩
    · exact ⟨by linarith, by linarith⟩
    · refine ⟨div_nonneg (by linarith) D0.le, (div_le_iff₀ D0).2 ?_⟩
      have := mul_le_mul CY (show L.E ≤ L.lam by rw [eD]; linarith) E0.le big
      linarith
    · have n0 : 0 ≤ X + L.c * Y := add_nonneg X0.le (mul_nonneg c0.le Y0.le)
      refine ⟨div_nonneg n0 P'.mu.le, ?_⟩
      have := mul_le_mul_of_nonneg_right C2 Y0.le
      refine le_trans ?_ this
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) P'.mu.le
    · have n0 : 0 ≤ X + L.K * Y := add_nonneg X0.le (mul_nonneg (by linarith) Y0.le)
      refine ⟨div_nonneg n0 P'.om.le, (div_le_iff₀ P'.om).2 ?_⟩
      have om : L.K ≤ L.om := by rw [om_eq' P']; linarith [one_div_pos.2 P'.b31]
      have h1 := mul_le_mul CE om (by linarith) big
      have h2 := mul_le_mul_of_nonneg_left K1.le (mul_nonneg E0.le Y0.le)
      linarith
  refine ⟨sq, ?_⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = L.s - b := ⟨_, rfl⟩
  rw [← hσ]
  have σ0 : 0 ≤ σ := by linarith [H.bs]
  have B0 : 0 ≤ P + σ * β := by
    have k := (metric S M.gram R).x0
    have e : L.x = Q * (P + σ * β) := by
      simp only [hσ, Letters.x, Letters.dot, Letters.vn, vw, F.g13, F.g23, F.g33]; ring
    rw [e] at k
    exact nonneg_of_mul_nonneg_right k Q0
  have low : (L.s + L.q - 1) * (σ + L.c * β) ≤ (A + σ ^ 2) + L.c * (P + σ * β) := by
    have k := chordRowLow S R
    have e : L.dot L.uM (1, -(1 - L.q), -L.q) = Q * ((A + σ ^ 2) + L.c * (P + σ * β) - (L.s + L.q - 1) * (σ + L.c * β)) := by
      simp only [hσ, Letters.uM, Letters.c, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
    rw [e] at k
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right k Q0)
  have SE : σ ≤ L.E * β := by
    have e : L.E * β - (L.p - b) = L.E * β - σ - (L.p - L.s) := by rw [hσ]; ring
    linarith [H.j0, T'.sp]
  have To : 0 < T + β ^ 2 := add_pos_of_pos_of_nonneg T0 (sq_nonneg _)
  have cs : (P + σ * β) ^ 2 ≤ (A + σ ^ 2) * (T + β ^ 2) := by
    have h1 : 0 ≤ T * (A * β ^ 2 + σ ^ 2 * T - 2 * P * σ * β) := by
      linarith [sq_nonneg (σ * T - P * β), mul_nonneg (sq_nonneg β) Δ0.le]
    linarith [nonneg_of_mul_nonneg_right h1 T0]
  have hub : (A + σ ^ 2) + (L.p - L.s) * σ ≤ δ * L.E * (T + β ^ 2) + (L.E - δ) * (P + σ * β) - (L.p - L.s) * δ * β := by
    have j0 : 0 ≤ L.E * β - σ - (L.p - L.s) := by
      have e : L.E * β - (L.p - b) = L.E * β - σ - (L.p - L.s) := by rw [hσ]; ring
      linarith [H.j0]
    have h1 := mul_nonneg j0 (add_nonneg σ0 (mul_nonneg δ0.le H.β0.le))
    have h2 : X + (L.E * β - (L.p - b)) * (b + δ * L.d2 - δ * β) ≤ L.E * Y := by
      have := mul_le_mul_of_nonneg_left H.hub δ0.le
      have e1 : δ * (L.d1 * A + P + (L.E * β - (L.p - b)) * (L.d1 * b + L.d2 - β)) = X + (L.E * β - (L.p - b)) * (b + δ * L.d2 - δ * β) := by
        rw [hX]; linear_combination (A + (L.E * β - (L.p - b)) * b) * dδ
      have e2 : δ * (L.E * (L.d1 * P + T)) = L.E * Y := by rw [hY]; linear_combination L.E * P * dδ
      linarith
    have h3 : 0 ≤ (L.E * β - (L.p - b)) * (δ * (L.d2 - 1) + δ * (1 - β) + δ * β) := by
      refine mul_nonneg H.j0 (add_nonneg (add_nonneg (mul_nonneg δ0.le (by linarith [S.d2])) (mul_nonneg δ0.le (by linarith))) (mul_nonneg δ0.le H.β0.le))
    have h5 := mul_nonneg H.j0 T'.s0.le
    have h4 : 0 ≤ (L.E * β - (L.p - b)) * (δ * L.d2 - δ * β) := by
      refine mul_nonneg H.j0 ?_
      rw [← mul_sub]; exact mul_nonneg δ0.le (by linarith [S.d2])
    have eb : b = L.s - σ := by rw [hσ]; ring
    rw [hX, hY, eb] at h2
    rw [eb] at h3 h4 h5
    linarith
  have bJ : β ≤ L.chordJ * (T + β ^ 2) :=
    chordBeta (A := A + σ ^ 2) (B := P + σ * β) (S := σ) E0.le E1 δ0.le δ1 (show 0 ≤ L.p - L.s by linarith [T'.sp]) c0 z0 To H.β0.le σ0 B0 cs hub low
  have sq' : (P + σ * β) + δ * (T + β ^ 2) - (σ + δ * β) * β ≤ 4 * L.lam * L.chordC ^ 2 * ((T + β ^ 2) - β ^ 2) ^ 2 := by
    have e : (P + σ * β) + δ * (T + β ^ 2) - (σ + δ * β) * β = Y := by rw [hY]; ring
    rw [e, add_sub_cancel_right]; exact sq
  have Tβ : β ^ 2 ≤ T + β ^ 2 := by linarith
  refine ⟨chordLinear (C := L.chordC) B0 To H.β0.le D0.le eD SE bJ sq' Tβ, fun g => ?_⟩
  have BT : P + σ * β ≤ T + β ^ 2 := by
    have hubB : (A + σ ^ 2) ≤ δ * L.E * (T + β ^ 2) + (L.E - δ) * (P + σ * β) := by
      have h1 := mul_nonneg (show 0 ≤ L.p - L.s by linarith [T'.sp]) σ0
      have h2 := mul_nonneg (mul_nonneg (show 0 ≤ L.p - L.s by linarith [T'.sp]) δ0.le) H.β0.le
      linarith
    have : P + σ * β ≤ L.E * (T + β ^ 2) := by
      by_contra h
      have : 0 < (P + σ * β - L.E * (T + β ^ 2)) * (P + σ * β + δ * (T + β ^ 2)) :=
        mul_pos (by linarith [not_le.1 h]) (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (mul_nonneg E0.le To.le) (not_le.1 h)) (mul_nonneg δ0.le To.le))
      linarith [mul_le_mul_of_nonneg_right hubB To.le]
    exact this.trans (mul_le_of_le_one_left To.le E1)
  have βT : β < (T + β ^ 2) + (P + σ * β) := by
    have sk : L.K ≤ L.s + L.k := by unfold Letters.K; linarith [S.fold1, show L.s + L.t = L.d2 / L.b21 + L.d3 / L.b31 from rfl]
    have h1 := mul_le_mul_of_nonneg_right sk (add_nonneg To.le B0)
    refine lt_of_mul_lt_mul_left (a := L.s + L.k) ?_ (by linarith)
    have h2 := mul_le_mul_of_nonneg_right sk B0
    have h3 := mul_le_mul_of_nonneg_right K1.le B0
    have h4 := mul_le_mul_of_nonneg_right sk To.le
    linarith
  exact chordGroupOne B0 BT To H.β0.le δ1 D0 C0 eD SE βT sq' Tβ

/-- **The upper bounds.** With `R = 1 / (1 - r) - s`: `β ≤ Bmax` if `s c < R E`, and `w·w ≤ (s + t - 1 + 2 (p - s)) d₁ + β` if `1 / d₁ ≤ c`. -/
theorem chordUpper (M : Model x L) (S : Shape L) (R : Rows30 L) (F : Flat L Q A P T b β) (H : FlatRows L A P T b β) (hR : ¬ IsRupert (univ.image x))
    (RE : L.s * L.c < (1 / (1 - L.r) - L.s) * L.E) :
    β ≤ ((1 / (1 - L.r) - L.s + L.p) * (L.s + L.t - 1) + (1 / (1 - L.r) - L.s) * (L.p - L.s)) / ((1 / (1 - L.r) - L.s) * L.E - L.s * L.c) ∧
    (1 ≤ L.d1 * L.c → T + β ^ 2 ≤ (L.s + L.t - 1 + 2 * (L.p - L.s)) * L.d1 + β) := by
  have P' := S.pos
  have T' := S.ratios
  have hN : ¬ IsLocallyRupert (univ.image x) := fun h => hR h.isRupert
  have Q0 := F.Q0
  have r1 : 0 < 1 - L.r := sub_pos.2 T'.r1
  have s1 : L.s < 1 := T'.sp.trans T'.p1
  have c0 : 0 < L.c := T'.c_bounds.1
  have z0 : 0 < L.s + L.q - 1 := T'.EU.1
  have E0 : 0 < L.E := T'.EU.1.trans T'.EU.2.1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = L.s - b := ⟨_, rfl⟩
  have eb : b = L.s - σ := by rw [hσ]; ring
  have σ0 : 0 ≤ σ := by linarith [H.bs]
  have σ1 : σ ≤ L.s + L.t - 1 := by linarith [H.tb]
  have B0 : 0 ≤ P + σ * β := by
    have k := (metric S M.gram R).x0
    have e : L.x = Q * (P + σ * β) := by
      simp only [hσ, Letters.x, Letters.dot, Letters.vn, vw, F.g13, F.g23, F.g33]; ring
    rw [e] at k
    exact nonneg_of_mul_nonneg_right k Q0
  have d0 : 0 ≤ L.p - L.s := by linarith [T'.sp]
  refine ⟨?_, fun dc => ?_⟩
  · have high : (A + σ ^ 2) + L.c * (P + σ * β) ≤ L.s * (σ + L.c * β) := by
      have k := chordRowHigh S M hN
      have e : L.dot L.uM (1, 0, -1) = Q * ((A + σ ^ 2) + L.c * (P + σ * β) - L.s * (σ + L.c * β)) := by
        simp only [hσ, Letters.uM, Letters.c, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
      rw [e] at k
      exact sub_nonpos.1 (nonpos_of_mul_nonpos_right k Q0)
    obtain ⟨Rr, hRr⟩ : ∃ Rr, Rr = 1 / (1 - L.r) - L.s := ⟨_, rfl⟩
    rw [← hRr] at RE ⊢
    have R0 : 0 ≤ Rr := by
      have : 1 ≤ 1 / (1 - L.r) := (one_le_div r1).2 (by linarith [T'.h0, T'.hr])
      linarith
    have cap : Rr * (L.E * β - σ - (L.p - L.s)) ≤ (A + σ ^ 2) + (L.p - L.s) * σ - L.E * (P + σ * β) := by
      have k := chordRowCap S R
      have e : L.dot L.uL (-(1 - L.r), 1, -L.r) =
          Q * ((1 - L.r) * ((A + σ ^ 2) + (L.p - L.s) * σ - L.E * (P + σ * β)) - L.c * (L.E * β - σ - (L.p - L.s))) := by
        simp only [hσ, Letters.uL, Letters.c, Letters.E, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
      rw [e] at k
      have k' := sub_nonneg.1 (nonneg_of_mul_nonneg_right k Q0)
      have eR : (1 - L.r) * Rr = L.c := by
        rw [hRr, Letters.c]; field_simp; ring
      refine le_of_mul_le_mul_left ?_ r1
      rw [← mul_assoc, eR]; exact k'
    rw [le_div_iff₀ (sub_pos.2 RE)]
    have h1 := mul_nonneg (show 0 ≤ L.E + L.c by linarith) B0
    have h2 := mul_le_mul_of_nonneg_left σ1 (show 0 ≤ Rr + L.p by linarith [T'.s0, T'.sp])
    linarith
  · obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / L.d1 := ⟨_, rfl⟩
    have δ0 : 0 < δ := hδ ▸ one_div_pos.2 P'.d1
    have dδ : L.d1 * δ = 1 := by rw [hδ, mul_one_div_cancel P'.d1.ne']
    have δc : δ ≤ L.c := by rw [hδ, div_le_iff₀' P'.d1]; exact dc
    have low : (L.s + L.q - 1) * (σ + L.c * β) ≤ (A + σ ^ 2) + L.c * (P + σ * β) := by
      have k := chordRowLow S R
      have e : L.dot L.uM (1, -(1 - L.q), -L.q) = Q * ((A + σ ^ 2) + L.c * (P + σ * β) - (L.s + L.q - 1) * (σ + L.c * β)) := by
        simp only [hσ, Letters.uM, Letters.c, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
      rw [e] at k
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_right k Q0)
    have apex : (A + σ ^ 2) + (L.p - L.s) * σ + δ * (P + σ * β) + (P + σ * β) + (L.p - L.s) * β + δ * (T + β ^ 2)
        ≤ (L.s + L.q) * (σ + (L.p - L.s) + δ * β) := by
      have k := chordRowApex S R
      have eD : L.lam = L.E + δ := by
        rw [hδ]
        unfold Letters.lam Letters.D1 Letters.E Letters.p Letters.q
        have := P'.d1.ne'
        field_simp
        ring
      have e : L.dot L.uL (1, L.q, -L.q) - L.lam * L.dot vw (1, L.q, -L.q) =
          Q * ((L.s + L.q) * (σ + (L.p - L.s) + δ * β) - ((A + σ ^ 2) + (L.p - L.s) * σ + δ * (P + σ * β) + (P + σ * β) + (L.p - L.s) * β
            + δ * (T + β ^ 2))) := by
        rw [eD]
        simp only [hσ, vw, Letters.uL, Letters.E, Letters.dot, F.g11, F.g22, F.g33, F.g12, F.g13, F.g23]; ring
      have k' := sub_nonneg.2 k
      rw [e] at k'
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_right k' Q0)
    have key : δ * (T + β ^ 2) ≤ L.s + L.t - 1 + 2 * (L.p - L.s) + δ * β := by
      have h1 := mul_nonneg (show 0 ≤ δ + 1 - L.c by linarith [show L.c ≤ 1 from T'.c_bounds.2]) B0
      have h2 := mul_nonneg (mul_nonneg z0.le (sub_nonneg.2 δc)) H.β0.le
      have h3 : (L.s + L.q - 1) * (L.p - L.s) ≤ L.p - L.s := mul_le_of_le_one_left d0 (by linarith [T'.q1])
      have h4 := mul_nonneg d0 σ0
      have h5 : 0 ≤ (L.p - L.s) * β := mul_nonneg d0 H.β0.le
      have h6 : 0 ≤ (L.s + L.q - 1) * L.c * β := mul_nonneg (mul_nonneg z0.le c0.le) H.β0.le
      have h7 : 0 ≤ (1 - L.s - L.q + L.s + L.q - 1) * β := by
        have e : 1 - L.s - L.q + L.s + L.q - 1 = 0 := by ring
        rw [e, zero_mul]
      linarith
    have k := mul_le_mul_of_nonneg_left key P'.d1.le
    have e1 : L.d1 * (δ * (T + β ^ 2)) = T + β ^ 2 := by rw [← mul_assoc, dδ, one_mul]
    have e2 : L.d1 * (L.s + L.t - 1 + 2 * (L.p - L.s) + δ * β) = (L.s + L.t - 1 + 2 * (L.p - L.s)) * L.d1 + β := by
      linear_combination β * dδ
    linarith

end Minimality.TricappedRows

/-! ### The theorem -/

open Minimality.TricappedRows

namespace MinimalityExtra

/-- The statement `TricappedWithShortChordBoundsIsRupert`. -/
theorem tricappedWithShortChordBoundsIsRupert : TricappedWithShortChordBoundsIsRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ p q r s t h hS n1 n2 n3 c1 c2 c3 h12 h13 h23 ep eq er es et eh E c D J C R Bmax dc RE bad
  replace hS : Solid x := hS
  let L : Letters := lettersOf x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂
  have M : Model x L := ⟨hS.injective, hS, n1, n2, n3, rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_contra hR
  have hN : ¬ IsLocallyRupert (univ.image x) := fun h => hR h.isRupert
  refine hN (isLocallyRupert_of_shape (L := L) (fun S G Rw => ?_) M c1 c2 c3 h12 h13 h23)
  have P := S.pos
  have T' := S.ratios
  have fp : L.p = p := (div_eq_iff P.d1.ne').2 (by rw [mul_comm]; exact ep.symm)
  have fq : L.q = q := (div_eq_iff P.d1.ne').2 (by rw [mul_comm]; exact eq.symm)
  have fr : L.r = r := (div_eq_iff P.d2.ne').2 (by rw [mul_comm]; exact er.symm)
  have fs : L.s = s := (div_eq_iff P.b21.ne').2 (by rw [mul_comm]; exact es.symm)
  have ft : L.t = t := (div_eq_iff P.b31.ne').2 (by rw [mul_comm]; exact et.symm)
  have fd : L.d1 = d₁ := rfl
  have fE : L.E = E := by rw [Letters.E, fp, fq]
  have fc : L.c = c := by rw [Letters.c, fs, fr]
  have fD : L.lam = D := by
    change L.lam = E + 1 / d₁
    rw [← fE, ← fd]
    unfold Letters.lam Letters.D1 Letters.E Letters.p Letters.q
    have := P.d1.ne'
    field_simp
    ring
  have fJ : L.chordJ = J := by rw [Letters.chordJ, fc, fs, fq]
  have fC : L.chordC = C := by
    have fmu : L.mu = c + s / d₂ := by
      rw [mu_eq P, fc, fs]
      rfl
    rw [Letters.chordC, fE, fc, fmu]
  obtain ⟨Q, A, P', T, b, β, F, H⟩ := exists_flatRows S G Rw
  have low := (chordRows M S Rw F H hR (by rw [fd, fc]; exact dc)).2.1
  have up := chordUpper M S Rw F H hR (by rw [fs, fc, fr, fE]; exact RE)
  have u1 : β ≤ Bmax := by
    have := up.1
    rwa [fr, fs, ft, fp, fE, fc] at this
  have u2 := up.2 (by rw [fd, fc]; exact dc)
  rw [fs, ft, fp, fd] at u2
  rw [fd, fD, fJ, fC] at low
  have D0 : 0 < D := fD ▸ P.lam
  have J0 : 0 ≤ J := by
    have c0 : 0 < c := fc ▸ T'.c_bounds.1
    have z0 : 0 < s + q - 1 := by rw [← fs, ← fq]; exact T'.EU.1
    exact div_nonneg (by linarith) (mul_pos c0 z0).le
  have C0 : 0 < C := by
    have E0 : 0 < E := fE ▸ T'.EU.1.trans T'.EU.2.1
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have K0 : 0 < 4 * D * C ^ 2 := by positivity
  rw [lt_div_iff₀ K0] at bad
  have h1 := mul_le_mul_of_nonneg_left u1 (mul_nonneg D0.le J0)
  have h2 := mul_le_mul_of_nonneg_left (show T + β ^ 2 ≤ (s + t - 1 + 2 * (p - s)) * d₁ + Bmax by linarith) K0.le
  linarith

end MinimalityExtra

namespace Minimality.TricappedRows

/-! ### An example -/

noncomputable def chordExample : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[20 / 23, 16 / 115, -2 / 115], !₂[-175 / 293, 6867 / 11720, 6853 / 11720], !₂[2000 / 3421, -1960 / 3421, 1421 /
      3421]]

theorem chordExample_solid : Solid chordExample := by
  have key : ∀ (f : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ f, ∀ j, (j ∈ f → ⟪!₂[a, c, e], chordExample j⟫ = ⟪!₂[a, c, e], chordExample i⟫) ∧
      (j ∉ f → ⟪!₂[a, c, e], chordExample j⟫ < ⟪!₂[a, c, e], chordExample i⟫)) → ∃ m, IsOuterNormal chordExample f m := fun f a c e h => ⟨_, h⟩
  intro f hf
  simp only [faces, mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-1) (-8) ?_
  on_goal 2 => refine key _ 0 (-29) (-40) ?_
  on_goal 3 => refine key _ (-1) 0 (-50) ?_
  on_goal 4 => refine key _ (-979) 0 (-1000) ?_
  on_goal 5 => refine key _ (-981) (-1000) 0 ?_
  on_goal 6 => refine key _ (-49) (-50) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 2 2 1 ?_
  on_goal 9 => refine key _ 1 0 1 ?_
  on_goal 10 => refine key _ 2 7 7 ?_
  all_goals
    intro i hi j
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [chordExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem chordExample_numbers : IsCapWithNumbers chordExample 1 2 3 5 (7 / 5) (6867 / 5000) (6853 / 5000) ∧
    IsCapWithNumbers chordExample 2 1 3 6 (1) (50 / 49) (29 / 40) ∧
    IsCapWithNumbers chordExample 3 1 2 4 (2) (100) (16) := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [chordExample]

/-- The hypotheses of the theorem can be satisfied: every linear image of this solid is Rupert. -/
example (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsRupert (univ.image fun i => A (chordExample i)) := by
  obtain ⟨n1, n2, n3⟩ := chordExample_numbers
  refine MinimalityExtra.tricappedWithShortChordBoundsIsRupert _ _ _ _ _ _ _ _ _ _ (981 / 1000) (979 / 1000) (29 / 40) (49 / 50) (1 / 50) (1 / 8) (image_solid
      chordExample_solid A)
    (image_numbers n1 A) (image_numbers n2 A) (image_numbers n3 A) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  have m : max (1 + ((981 / 1000) + (979 / 1000) - 1)) (((981 / 1000) + (979 / 1000) - 1 + (1 - (49 / 50) + (49 / 50) * (29 / 40))) / (1 - (49 / 50) + (49 /
      50) * (29 / 40) + (49 / 50) / (1))) = (49 / 25 : ℝ) := by
    rw [max_eq_left] <;> norm_num
  simp only [m]
  norm_num

end Minimality.TricappedRows
