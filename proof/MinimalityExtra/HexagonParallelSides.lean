module

public import MinimalityExtra.AnEdgeAndOneMoreView
public import MinimalityExtra.HexagonContactLine

@[expose] public section

/-!
# Hexagonal outlines whose corners are separated by height

The outline is `l M w L m W`; the path `r` lists it as `m L w M l W`. The solid turns so that both ends of the side `wL` move along it. Then the
motion has one free line `α + β Z` in the height `Z = ⟪u, v - L⟫`.

* `isLocallyRupert_of_parallel_sides`: views near a view `u` in which the side `Wl` is parallel to `wL`, with `L, m, W` lower than `l, M, w`. The
  outline is needed only at the nearby views.
* `isLocallyRupert_of_farthest_vertex`: one side is fixed, any other corner is the farthest one from it, and its height separates the corners
  on the two ways to it.
* `isLocallyRupert_of_parallel_sides_cell`, `isLocallyRupert_of_farthest_corner_cell`: the same for the tetrahedron with three caps, in views with
  the hub on the side `wM` of the shadow.

The first two theorems prove the statements
`HexagonalOutlinesWithTwoParallelSidesAndArcsAtDifferentHeightsAreLocallyRupert` and
`HexagonalOutlinesWithAFarthestCornerAtASeparatingHeightAreLocallyRupert` of `MinimalityExtra.lean`.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.SeparatedHeights

/-! ### The rows of the side `wL` -/

/-- The row of the corner `v` and the side `S`, for the motion with the numbers `α`, `β`, `s` that keeps the side `C` at the corner `L`. -/
noncomputable def row (u C L : ℝ³) (α β s : ℝ) (S v : ℝ³) : ℝ :=
  det3 u C S * (α + β * ⟪u, v - L⟫) + s * (⟪u, C⟫ * ⟪S, v - L⟫ - ⟪u, v - L⟫ * ⟪S, C⟫)

theorem outline_shift {n : ℕ} {x : Fin n → ℝ³} {u : ℝ³} {r : Fin 6 → Fin n} (h : HasOutline x u r) : HasOutline x u fun i => r (i + 1) :=
  ⟨h.1, fun i => h.2 (i + 1)⟩

/-- `HexagonalOutlinesWithTwoContactsOnOneSideAreLocallyRupert` for the side `wL`. -/
theorem of_rows {n : ℕ} {x : Fin n → ℝ³} {r : Fin 6 → Fin n} {u l M w L m W : ℝ³} {α β s : ℝ} (hr : Function.Injective r)
    (hO : HasOutline x u r) (hx : (fun i => x (r i)) = ![m, L, w, M, l, W])
    (h1 : 0 < row u (w - L) L α β s (w - M) w) (h2 : 0 < row u (w - L) L α β s (w - M) M)
    (h3 : 0 < row u (w - L) L α β s (M - l) M) (h4 : 0 < row u (w - L) L α β s (M - l) l)
    (h5 : 0 < row u (w - L) L α β s (l - W) l) (h6 : 0 < row u (w - L) L α β s (l - W) W)
    (h7 : 0 < row u (w - L) L α β s (W - m) W) (h8 : 0 < row u (w - L) L α β s (W - m) m)
    (h9 : 0 < row u (w - L) L α β s (m - L) m) (h10 : 0 < row u (w - L) L α β s (m - L) L) : IsLocallyRupert (univ.image x) := by
  refine hexagonalOutlinesWithTwoContactsOnOneSideAreLocallyRupert n x (fun i => r (i + 1)) u W l M w L m α β s
    (fun i j h => add_right_cancel (hr h)) (outline_shift hO) ?_ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have p : ∀ i, x (r i) = ![m, L, w, M, l, W] i := fun i => congrFun hx i
  funext i
  fin_cases i <;> exact p _

/-! ### Parallel sides -/

/-- A level in the gap at which an affine function is not zero. -/
theorem exists_level {T a b A B p q : ℝ} (hb : b < T) (ha : T < a) (hp : T < p) (hq : T < q) (h : ¬ (A = 0 ∧ B = 0)) :
    ∃ Z, T ≤ Z ∧ Z < a ∧ Z < p ∧ Z < q ∧ (a - Z) * A + (Z - b) * B ≠ 0 := by
  by_cases h0 : (a - T) * A + (T - b) * B = 0
  · let N := min a (min p q)
    have hN : T < N := lt_min ha (lt_min hp hq)
    have n1 : N ≤ a := min_le_left _ _
    have n2 : N ≤ p := (min_le_right _ _).trans (min_le_left _ _)
    have n3 : N ≤ q := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨(T + N) / 2, by linarith, by linarith, by linarith, by linarith, fun h1 => h ?_⟩
    have e : (N - T) * (B - A) = 0 := by linear_combination 2 * h1 - 2 * h0
    have e1 : B = A := by
      rcases mul_eq_zero.1 e with e | e <;> linarith
    have e2 : (a - b) * A = 0 := by rw [e1] at h0; linear_combination h0
    have e3 : A = 0 := by
      rcases mul_eq_zero.1 e2 with e | e <;> linarith
    exact ⟨e3, e1.trans e3⟩
  · exact ⟨T, le_rfl, ha, hp, hq, h0⟩

/-- A number `κ ≠ 0` with `κ a + A > 0` and `A' - κ b > 0`. -/
theorem exists_factor {a b A B : ℝ} (ha : 0 < a) (hb : 0 < b) (h : 0 < a * A + b * B) : ∃ κ, κ ≠ 0 ∧ 0 < κ * a + B ∧ 0 < κ * -b + A := by
  have h1 : -B / a < A / b := by rw [div_lt_div_iff₀ ha hb]; linarith
  have fin : ∀ κ, -B / a < κ → κ < A / b → 0 < κ * a + B ∧ 0 < κ * -b + A := fun κ k1 k2 => by
    rw [div_lt_iff₀ ha] at k1
    rw [lt_div_iff₀ hb] at k2
    constructor <;> linarith
  obtain ⟨κ, k1, k2⟩ := exists_between h1
  by_cases h0 : κ = 0
  · obtain ⟨κ', k3, k4⟩ := exists_between k2
    exact ⟨κ', by rw [← h0]; exact k3.ne', fin κ' (k1.trans k3) k4⟩
  · exact ⟨κ, h0, fin κ k1 k2⟩

theorem cross_identity (u C g : ℝ³) : ⟪cross u g, cross u g⟫ * ⟪cross C g, cross C g⟫ =
    (⟪u, C⟫ * ⟪g, g⟫ - ⟪u, g⟫ * ⟪g, C⟫) ^ 2 + det3 u C g ^ 2 * ⟪g, g⟫ := by
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem det3_eq_inner (u C g : ℝ³) : det3 u C g = ⟪u, cross C g⟫ := by
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem continuous_det (C S : ℝ³) : Continuous fun v : ℝ³ => det3 v C S := by unfold det3; fun_prop

/-- A row of a side `S` that is not parallel to `C`, at a view near `u`: The coefficient `κ / ν` is large, where `ν = det3 v C g` is small. -/
theorem near_row {u C L S y g : ℝ³} {n κ Z s : ℝ} (hg : det3 u C g = 0) (hS : 0 < n * det3 u C S * (⟪u, y - L⟫ - Z)) :
    ∀ᶠ v in 𝓝 u, 0 < n * κ * det3 v C g → 0 < row v C L (-(κ / det3 v C g * Z)) (κ / det3 v C g) s S y := by
  have cont : Continuous fun v : ℝ³ => n * det3 v C S * (⟪v, y - L⟫ - Z) +
      n * det3 v C g / κ * (s * (⟪v, C⟫ * ⟪S, y - L⟫ - ⟪v, y - L⟫ * ⟪S, C⟫)) := by
    have c1 := continuous_det C S
    have c2 := continuous_det C g
    fun_prop
  have h0 := (cont.tendsto u).eventually (lt_mem_nhds (a := 0) (by simpa [hg] using hS))
  filter_upwards [h0] with v hv hk
  have g0 : det3 v C g ≠ 0 := right_ne_zero_of_mul hk.ne'
  have k0 : κ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hk.ne')
  have n0 : n ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hk.ne')
  have q : 0 < κ / (n * det3 v C g) := by
    have e : κ / (n * det3 v C g) = n * κ * det3 v C g / (n * det3 v C g) ^ 2 := by field_simp
    rw [e]; exact div_pos hk (by positivity)
  have := mul_pos q hv
  convert this using 1
  unfold row
  field_simp
  ring

/-- A row of the side `g` itself, at a view near `u`. -/
theorem near_row_parallel {u C L y g : ℝ³} {κ Z s : ℝ} (h : 0 < κ * (⟪u, y - L⟫ - Z) + s * (⟪u, C⟫ * ⟪g, y - L⟫ - ⟪u, y - L⟫ * ⟪g, C⟫)) :
    ∀ᶠ v in 𝓝 u, det3 v C g ≠ 0 → 0 < row v C L (-(κ / det3 v C g * Z)) (κ / det3 v C g) s g y := by
  have cont : Continuous fun v : ℝ³ => κ * (⟪v, y - L⟫ - Z) + s * (⟪v, C⟫ * ⟪g, y - L⟫ - ⟪v, y - L⟫ * ⟪g, C⟫) := by fun_prop
  filter_upwards [(cont.tendsto u).eventually (lt_mem_nhds h)] with v hv g0
  convert hv using 1
  unfold row
  field_simp
  ring

/-- **Two parallel sides, and a gap in height between the two arcs.** Let `u` be a limit of views with the outline `l M w L m W`, on both sides of the
plane of views in which `Wl` is parallel to `wL`. Suppose that at `u` the four other sides are not parallel to `wL` and turn as in a convex hexagon,
that
`l` and `W` have different shadows, and that a level `τ` separates `L, m, W` from `l, M, w`. Then the solid is locally Rupert. (`u` itself need not
have this outline.) -/
theorem isLocallyRupert_of_parallel_sides {n : ℕ} {x : Fin n → ℝ³} {r : Fin 6 → Fin n} {u l M w L m W : ℝ³} {τ : ℝ} (hr : Function.Injective r)
    (hx : (fun i => x (r i)) = ![m, L, w, M, l, W])
    (pos : ∃ᶠ v in 𝓝 u, HasOutline x v r ∧ 0 < det3 v (w - L) (l - W)) (neg : ∃ᶠ v in 𝓝 u, HasOutline x v r ∧ det3 v (w - L) (l - W) < 0)
    (n2 : 0 < det3 u (w - L) (w - M) * det3 u (w - L) (M - l)) (n4 : det3 u (w - L) (w - M) * det3 u (w - L) (W - m) < 0)
    (n5 : det3 u (w - L) (w - M) * det3 u (w - L) (m - L) < 0) (lW : cross u (l - W) ≠ 0)
    (zL : ⟪u, L⟫ < τ) (zm : ⟪u, m⟫ < τ) (zW : ⟪u, W⟫ < τ) (zl : τ < ⟪u, l⟫) (zM : τ < ⟪u, M⟫) (zw : τ < ⟪u, w⟫) :
    IsLocallyRupert (univ.image x) := by
  have cD := continuous_det (w - L) (l - W)
  have hg : det3 u (w - L) (l - W) = 0 := by
    rcases lt_trichotomy (det3 u (w - L) (l - W)) 0 with h | h | h
    · obtain ⟨v, hv, h'⟩ := (pos.and_eventually ((cD.tendsto u).eventually (gt_mem_nhds h))).exists
      exact absurd hv.2 h'.not_gt
    · exact h
    · obtain ⟨v, hv, h'⟩ := (neg.and_eventually ((cD.tendsto u).eventually (lt_mem_nhds h))).exists
      exact absurd hv.2 h'.not_gt
  have hC : cross (w - L) (l - W) ≠ 0 := fun h => by
    obtain ⟨v, hv⟩ := pos.exists
    rw [det3_eq_inner, h, inner_zero_right] at hv
    exact lt_irrefl _ hv.2
  let B : ℝ³ → ℝ := fun v => ⟪u, w - L⟫ * ⟪l - W, v - L⟫ - ⟪u, v - L⟫ * ⟪l - W, w - L⟫
  have hB : ¬ (B W = 0 ∧ B l = 0) := fun ⟨b1, b2⟩ => by
    have e : ⟪u, w - L⟫ * ⟪l - W, l - W⟫ - ⟪u, l - W⟫ * ⟪l - W, w - L⟫ = 0 := by
      have e1 : ⟪l - W, l - W⟫ = ⟪l - W, l - L⟫ - ⟪l - W, W - L⟫ := by rw [← inner_sub_right]; congr 1; abel
      have e2 : ⟪u, l - W⟫ = ⟪u, l - L⟫ - ⟪u, W - L⟫ := by rw [← inner_sub_right]; congr 1; abel
      rw [e1, e2]; linear_combination b2 - b1
    have h := cross_identity u (w - L) (l - W)
    rw [e, hg] at h
    have h1 := mul_pos (real_inner_self_pos.2 lW) (real_inner_self_pos.2 hC)
    rw [h] at h1
    norm_num at h1
  have sub : ∀ v, ⟪u, v - L⟫ = ⟪u, v⟫ - ⟪u, L⟫ := fun v => inner_sub_right _ _ _
  obtain ⟨Z, Z1, Z2, Z3, Z4, hQ⟩ := exists_level (T := τ - ⟪u, L⟫) (a := ⟪u, l - L⟫) (b := ⟪u, W - L⟫) (p := ⟪u, M - L⟫) (q := ⟪u, w - L⟫)
    (by rw [sub]; linarith) (by rw [sub]; linarith) (by rw [sub]; linarith) (by rw [sub]; linarith) hB
  obtain ⟨s, hs⟩ : ∃ s, s = (⟪u, l - L⟫ - Z) * B W + (Z - ⟪u, W - L⟫) * B l := ⟨_, rfl⟩
  have wZ : ⟪u, W - L⟫ < Z := by rw [sub]; linarith
  have mZ : ⟪u, m - L⟫ < Z := by rw [sub]; linarith
  have LZ : ⟪u, L - L⟫ < Z := by rw [sub]; linarith
  obtain ⟨κ, κ0, k1, k2⟩ := exists_factor (a := ⟪u, l - L⟫ - Z) (b := Z - ⟪u, W - L⟫) (A := s * B W) (B := s * B l) (by linarith) (by linarith) (by
    have := mul_self_pos.2 hQ
    rw [← hs] at this
    linear_combination this + s * hs)
  obtain ⟨n₁, hn⟩ : ∃ n₁, n₁ = det3 u (w - L) (w - M) := ⟨_, rfl⟩
  rw [← hn] at n2 n4 n5
  have n1 : 0 < n₁ * det3 u (w - L) (w - M) := by rw [← hn]; exact mul_self_pos.2 (left_ne_zero_of_mul n2.ne')
  have fr : ∃ᶠ v in 𝓝 u, HasOutline x v r ∧ 0 < n₁ * κ * det3 v (w - L) (l - W) := by
    rcases (mul_ne_zero (left_ne_zero_of_mul n2.ne') κ0).lt_or_gt with h | h
    · exact neg.mono fun v hv => ⟨hv.1, mul_pos_of_neg_of_neg h hv.2⟩
    · exact pos.mono fun v hv => ⟨hv.1, mul_pos h hv.2⟩
  have up : ∀ {S y : ℝ³}, 0 < n₁ * det3 u (w - L) S → Z < ⟪u, y - L⟫ → 0 < n₁ * det3 u (w - L) S * (⟪u, y - L⟫ - Z) :=
    fun a b => mul_pos a (sub_pos.2 b)
  have dn : ∀ {S y : ℝ³}, n₁ * det3 u (w - L) S < 0 → ⟪u, y - L⟫ < Z → 0 < n₁ * det3 u (w - L) S * (⟪u, y - L⟫ - Z) :=
    fun a b => mul_pos_of_neg_of_neg a (sub_neg.2 b)
  obtain ⟨v, ⟨hO, hv⟩, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := (fr.and_eventually ((near_row (κ := κ) (s := s) hg (up n1 Z4)).and
    ((near_row (κ := κ) (s := s) hg (up n1 Z3)).and ((near_row (κ := κ) (s := s) hg (up n2 Z3)).and ((near_row (κ := κ) (s := s) hg (up n2 Z2)).and
    ((near_row_parallel (κ := κ) (s := s) (g := l - W) (C := w - L) (y := l) k1).and
    ((near_row_parallel (κ := κ) (s := s) (g := l - W) (C := w - L) (y := W) (Z := Z) (by linear_combination k2)).and
    ((near_row (κ := κ) (s := s) hg (dn n4 wZ)).and ((near_row (κ := κ) (s := s) hg (dn n4 mZ)).and
    ((near_row (κ := κ) (s := s) hg (dn n5 mZ)).and (near_row (κ := κ) (s := s) hg (dn n5 LZ)))))))))))).exists
  have g0 := right_ne_zero_of_mul hv.ne'
  exact of_rows hr hO hx (r1 hv) (r2 hv) (r3 hv) (r4 hv) (r5 g0) (r6 g0) (r7 hv) (r8 hv) (r9 hv) (r10 hv)

/-! ### A farthest corner -/

/-- The two rows at `W` can be met by one number. -/
theorem exists_offset {a b A B : ℝ} (ha : 0 < a) (hb : b < 0) (h : 0 < a * B - b * A) : ∃ κ, 0 < a * κ + A ∧ 0 < b * κ + B := by
  have h1 : -A / a < B / -b := by rw [div_lt_div_iff₀ ha (neg_pos.2 hb)]; linarith
  obtain ⟨κ, k1, k2⟩ := exists_between h1
  rw [div_lt_iff₀ ha] at k1
  rw [lt_div_iff₀ (neg_pos.2 hb)] at k2
  exact ⟨κ, by linarith, by linarith⟩

theorem spin_identity (u C g g' y : ℝ³) : det3 u C g * (⟪u, C⟫ * ⟪g', y⟫ - ⟪u, y⟫ * ⟪g', C⟫) - det3 u C g' * (⟪u, C⟫ * ⟪g, y⟫ - ⟪u, y⟫ * ⟪g, C⟫) =
    -(det3 g g' u * (⟪u, C⟫ * ⟪C, y⟫ - ⟪u, y⟫ * ⟪C, C⟫)) := by
  simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

section corner

variable {n : ℕ} {x : Fin n → ℝ³} {r : Fin 6 → Fin n} {u : ℝ³}

/-- The outline does not change in the views near `u`. -/
theorem eventually_outline {k : ℕ} {r : Fin (k + 1) → Fin n} (hk : 2 ≤ k) (hr : Function.Injective r) (h : HasOutline x u r) :
    ∀ᶠ v in 𝓝 u, HasOutline x v r := by
  obtain ⟨σ, hσ⟩ := EdgeRow.exists_sign hk hr h
  have e : ∀ᶠ v in 𝓝 u, ∀ i j, j ≠ r i → j ≠ r (i + 1) → 0 < σ * LeverPentagon.S x v (r i) (r (i + 1)) j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h1 : j = r i
    · exact .of_forall fun _ h => absurd h1 h
    by_cases h2 : j = r (i + 1)
    · exact .of_forall fun _ _ h => absurd h2 h
    have c : Continuous fun v => σ * LeverPentagon.S x v (r i) (r (i + 1)) j := by unfold LeverPentagon.S det3; fun_prop
    exact (c.continuousAt.eventually_const_lt (hσ i j h1 h2)).mono fun _ h _ _ => h
  filter_upwards [e, isOpen_ne.mem_nhds h.1] with v hv v0
  exact EdgeRow.outline_of_sign v0 hv

/-- The statement below, if the horizontal chord from the corner `r k` to the line of the side is not perpendicular to the side. -/
theorem isLocallyRupert_of_farthest_vertex_of_chord (hr : Function.Injective r) (hO : HasOutline x u r) {k : Fin 6} (k0 : k ≠ 0) (k5 : k ≠ 5)
    {σ : ℝ} (up : ∀ i, i < k → 0 < σ * det3 u (x (r 0) - x (r 5)) (x (r i) - x (r (i + 1))))
    (down : ∀ i, k ≤ i → i ≠ 5 → σ * det3 u (x (r 0) - x (r 5)) (x (r i) - x (r (i + 1))) < 0)
    (high : ∀ i, i < k → ⟪u, x (r k)⟫ < ⟪u, x (r i)⟫) (low : ∀ i, k < i → ⟪u, x (r i)⟫ < ⟪u, x (r k)⟫)
    (alt : ⟪u, x (r 0) - x (r 5)⟫ * ⟪x (r 0) - x (r 5), x (r k) - x (r 5)⟫ -
      ⟪u, x (r k) - x (r 5)⟫ * ⟪x (r 0) - x (r 5), x (r 0) - x (r 5)⟫ ≠ 0) : IsLocallyRupert (univ.image x) := by
  obtain ⟨C, hC⟩ : ∃ C, C = x (r 0) - x (r 5) := ⟨_, rfl⟩
  rw [← hC] at alt
  simp only [← hC] at up down
  let B : ℝ³ → ℝ³ → ℝ := fun S v => ⟪u, C⟫ * ⟪S, v - x (r 5)⟫ - ⟪u, v - x (r 5)⟫ * ⟪S, C⟫
  have kk : k - 1 + 1 = k := sub_add_cancel _ _
  have n1 := up (k - 1) ((by decide : ∀ k : Fin 6, k ≠ 0 → k - 1 < k) k k0)
  have n2 := down k le_rfl k5
  rw [kk] at n1
  have tn : det3 (x (r (k - 1)) - x (r k)) (x (r k) - x (r (k + 1))) u ≠ 0 := by
    have h := ThreeCapMotion.sides_independent (k := 5) (by norm_num) hr hO k (k - 1) ((by decide : ∀ k : Fin 6, k - 1 ≠ k) k)
      ((by decide : ∀ k : Fin 6, k - 1 ≠ k + 1) k)
    intro h'
    apply h
    rw [← h']
    simp only [det3, PiLp.sub_apply]; ring
  obtain ⟨T, hT⟩ : ∃ T, T = det3 u C (x (r (k - 1)) - x (r k)) * B (x (r k) - x (r (k + 1))) (x (r k)) -
    det3 u C (x (r k) - x (r (k + 1))) * B (x (r (k - 1)) - x (r k)) (x (r k)) := ⟨_, rfl⟩
  have T0 : T ≠ 0 := by
    rw [hT]
    simp only [B]
    rw [spin_identity]
    exact neg_ne_zero.2 (mul_ne_zero tn alt)
  have σ0 : σ ≠ 0 := left_ne_zero_of_mul n1.ne'
  obtain ⟨κ, k1, k2⟩ := exists_offset (A := σ * T * B (x (r (k - 1)) - x (r k)) (x (r k)))
    (B := σ * T * B (x (r k) - x (r (k + 1))) (x (r k))) n1 n2 (by
      have h := mul_self_pos.2 (mul_ne_zero σ0 T0)
      linear_combination h + σ * σ * T * hT)
  have e : ∀ (t : ℝ) (S y : ℝ³), row u C (x (r 5)) (σ * κ - σ * t * ⟪u, x (r k) - x (r 5)⟫) (σ * t) (σ * T) S y =
      σ * det3 u C S * (⟪u, y⟫ - ⟪u, x (r k)⟫) * t + (σ * det3 u C S * κ + σ * T * B S y) := fun t S y => by
    have h : ⟪u, y⟫ - ⟪u, x (r k)⟫ = ⟪u, y - x (r 5)⟫ - ⟪u, x (r k) - x (r 5)⟫ := by rw [inner_sub_right, inner_sub_right]; ring
    rw [h]; simp only [row, B]; ring
  have all : ∀ᶠ t in atTop, ∀ i j : Fin 6, i ≠ 5 → j = i ∨ j = i + 1 →
      0 < row u C (x (r 5)) (σ * κ - σ * t * ⟪u, x (r k) - x (r 5)⟫) (σ * t) (σ * T) (x (r i) - x (r (i + 1))) (x (r j)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases c : i ≠ 5 ∧ (j = i ∨ j = i + 1)
    swap
    · exact .of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ c
    obtain ⟨i5, ij⟩ := c
    have large : 0 < σ * det3 u C (x (r i) - x (r (i + 1))) * (⟪u, x (r j)⟫ - ⟪u, x (r k)⟫) → ∀ᶠ t in atTop, i ≠ 5 → j = i ∨ j = i + 1 →
        0 < row u C (x (r 5)) (σ * κ - σ * t * ⟪u, x (r k) - x (r 5)⟫) (σ * t) (σ * T) (x (r i) - x (r (i + 1))) (x (r j)) := fun h => by
      filter_upwards [(tendsto_id.const_mul_atTop h).eventually (eventually_gt_atTop
        (-(σ * det3 u C (x (r i) - x (r (i + 1))) * κ + σ * T * B (x (r i) - x (r (i + 1))) (x (r j)))))] with t ht _ _
      simp only [id] at ht
      rw [e]; linarith
    have cases : (i = k ∧ j = k) ∨ (i = k - 1 ∧ j = k) ∨ (i < k ∧ j < k) ∨ (k ≤ i ∧ k < j) := by
      clear * - i5 ij k0
      revert i j k; decide
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
    · refine .of_forall fun t _ _ => ?_
      rw [e, sub_self, mul_zero, zero_mul, zero_add]; exact k2
    · refine .of_forall fun t _ _ => ?_
      rw [e, sub_self, mul_zero, zero_mul, zero_add, kk]; exact k1
    · exact large (mul_pos (up i c1) (sub_pos.2 (high j c2)))
    · exact large (mul_pos_of_neg_of_neg (down i c1 i5) (sub_neg.2 (low j c2)))
  obtain ⟨t, ht⟩ := all.exists
  rw [hC] at ht
  refine of_rows (r := fun i => r (i + 4)) (fun i j h => add_right_cancel (hr h))
    ⟨hO.1, fun i => by simp only [add_right_comm i 1 4]; exact hO.2 (i + 4)⟩ ?_
    (ht 0 0 (by decide) (.inl rfl)) (ht 0 1 (by decide) (.inr rfl)) (ht 1 1 (by decide) (.inl rfl)) (ht 1 2 (by decide) (.inr rfl))
    (ht 2 2 (by decide) (.inl rfl)) (ht 2 3 (by decide) (.inr rfl)) (ht 3 3 (by decide) (.inl rfl)) (ht 3 4 (by decide) (.inr rfl))
    (ht 4 4 (by decide) (.inl rfl)) (ht 4 5 (by decide) (.inr rfl))
  funext i
  fin_cases i <;> rfl

/-- **The corner farthest from a side separates the heights.** The outline is a hexagon with the corners `r 0, …, r 5`. Let `r k` be the corner
farthest from the line of the side with the ends `r 5` and `r 0`: on the screen, the distance from this line increases along the path from `r 0` to
`r k` and decreases from `r k` to `r 5` (this is what the signs of the determinants say). If all corners on the path before `r k` are higher than
`r k`, and all corners after it are lower, then the solid is locally Rupert. -/
theorem isLocallyRupert_of_farthest_vertex (hr : Function.Injective r) (hO : HasOutline x u r) {k : Fin 6} (k0 : k ≠ 0) (k5 : k ≠ 5)
    {σ : ℝ} (up : ∀ i, i < k → 0 < σ * det3 u (x (r 0) - x (r 5)) (x (r i) - x (r (i + 1))))
    (down : ∀ i, k ≤ i → i ≠ 5 → σ * det3 u (x (r 0) - x (r 5)) (x (r i) - x (r (i + 1))) < 0)
    (high : ∀ i, i < k → ⟪u, x (r k)⟫ < ⟪u, x (r i)⟫) (low : ∀ i, k < i → ⟪u, x (r i)⟫ < ⟪u, x (r k)⟫) : IsLocallyRupert (univ.image x) := by
  obtain ⟨C, hC⟩ : ∃ C, C = x (r 0) - x (r 5) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = x (r k) - x (r 5) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ³, q = ⟪C, A⟫ • C - ⟪C, C⟫ • A := ⟨_, rfl⟩
  have alt : ∀ y : ℝ³, ⟪y, C⟫ * ⟪C, A⟫ - ⟪y, A⟫ * ⟪C, C⟫ = ⟪y, q⟫ := fun y => by
    rw [hq, inner_sub_right y (_ • _), real_inner_smul_right, real_inner_smul_right]; ring
  have q0 : 0 < ⟪q, q⟫ := by
    refine real_inner_self_pos.2 fun z => ?_
    have h : det3 C A u ≠ 0 := by
      rw [hC, hA]; exact ThreeCapMotion.sides_independent (k := 5) (by norm_num) hr hO 5 k k5 k0
    have C0 : ⟪C, C⟫ ≠ 0 := fun h0 => h (by rw [inner_self_eq_zero.1 h0]; simp [det3])
    have e : det3 C q u = -(⟪C, C⟫ * det3 C A u) := by
      rw [hq]
      generalize ⟪C, C⟫ = a
      generalize ⟪C, A⟫ = b
      simp only [det3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have z0 : det3 C 0 u = 0 := by simp [det3]
    rw [z, z0, eq_comm, neg_eq_zero] at e
    exact (mul_ne_zero C0 h) e
  have cd : ∀ i, Continuous fun v : ℝ³ => σ * det3 v (x (r 0) - x (r 5)) (x (r i) - x (r (i + 1))) :=
    fun i => continuous_const.mul (continuous_det _ _)
  have E : ∀ᶠ v in 𝓝 u, ⟪v, q⟫ ≠ 0 → IsLocallyRupert (univ.image x) := by
    have E1 : ∀ᶠ v in 𝓝 u, ∀ i, i < k → 0 < σ * det3 v (x (r 0) - x (r 5)) (x (r i) - x (r (i + 1))) :=
      eventually_all.2 fun i => eventually_imp_distrib_left.2 fun h => (cd i).continuousAt.eventually_const_lt (up i h)
    have E2 : ∀ᶠ v in 𝓝 u, ∀ i, k ≤ i → i ≠ 5 → σ * det3 v (x (r 0) - x (r 5)) (x (r i) - x (r (i + 1))) < 0 :=
      eventually_all.2 fun i => eventually_imp_distrib_left.2 fun h => eventually_imp_distrib_left.2 fun h' =>
        (cd i).continuousAt.eventually_lt_const (down i h h')
    have E3 : ∀ᶠ v in 𝓝 u, ∀ i, i < k → ⟪v, x (r k)⟫ < ⟪v, x (r i)⟫ :=
      eventually_all.2 fun i => eventually_imp_distrib_left.2 fun h =>
        ContinuousAt.eventually_lt (f := fun v : ℝ³ => ⟪v, x (r k)⟫) (g := fun v : ℝ³ => ⟪v, x (r i)⟫) (by fun_prop) (by fun_prop) (high i h)
    have E4 : ∀ᶠ v in 𝓝 u, ∀ i, k < i → ⟪v, x (r i)⟫ < ⟪v, x (r k)⟫ :=
      eventually_all.2 fun i => eventually_imp_distrib_left.2 fun h =>
        ContinuousAt.eventually_lt (f := fun v : ℝ³ => ⟪v, x (r i)⟫) (g := fun v : ℝ³ => ⟪v, x (r k)⟫) (by fun_prop) (by fun_prop) (low i h)
    filter_upwards [eventually_outline (by norm_num) hr hO, E1, E2, E3, E4] with v v1 v2 v3 v4 v5 v6
    exact isLocallyRupert_of_farthest_vertex_of_chord hr v1 k0 k5 v2 v3 v4 v5 (by rw [← hC, ← hA, alt]; exact v6)
  by_cases h0 : ⟪u, q⟫ = 0
  · have lim : Tendsto (fun t : ℝ => u + t • q) (𝓝[>] 0) (𝓝 u) := by
      have h : Continuous fun t : ℝ => u + t • q := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, t1, t0⟩ := ((lim.eventually E).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    refine t1 ?_
    rw [inner_add_left, h0, real_inner_smul_left, zero_add]
    exact (mul_pos t0 q0).ne'
  · exact E.self_of_nhds h0

/-- The hypotheses can be satisfied, with `k = 4`: the corner next to the side is the farthest one. The direction of view is the third axis. -/
example : IsLocallyRupert (univ.image ![!₂[(0 : ℝ), 0, 1], !₂[-1, 1, 1], !₂[-1, 2, 1], !₂[0, 4, 1], !₂[2, 5, 0], !₂[3, 0, -1]]) := by
  refine isLocallyRupert_of_farthest_vertex (r := id) (u := !₂[0, 0, 1]) (k := 4) (σ := 1) Function.injective_id
    (EdgeRow.outline_of_sign (σ := -1) (fun h => by simpa using congrArg (fun v : ℝ³ => v 2) h) fun i j => ?_) (by decide) (by decide)
    (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j <;> intro h1 h2 <;> first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | (norm_num [LeverPentagon.S, det3, Matrix.cons_val_succ, Matrix.cons_val])
  · fin_cases i <;> intro h <;> first
      | exact absurd h (by decide)
      | (norm_num [det3, Matrix.cons_val])
  · fin_cases i <;> intro h h' <;> first
      | exact absurd h (by decide)
      | exact absurd rfl h'
      | (norm_num [det3, Matrix.cons_val])
  · fin_cases i <;> intro h <;> first
      | exact absurd h (by decide)
      | (norm_num [PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val])
  · fin_cases i <;> intro h <;> first
      | exact absurd h (by decide)
      | (norm_num [PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val])

end corner

end MinimalityExtra.SeparatedHeights

namespace MinimalityExtra

theorem hexagonalOutlinesWithTwoParallelSidesAndArcsAtDifferentHeightsAreLocallyRupert :
    HexagonalOutlinesWithTwoParallelSidesAndArcsAtDifferentHeightsAreLocallyRupert := by
  intro n x r u l M w L m W τ hr hx pos neg n2 n4 n5 lW zL zm zW zl zM zw
  refine SeparatedHeights.isLocallyRupert_of_parallel_sides hr hx (Metric.nhds_basis_ball.frequently_iff.2 fun ε hε => ?_)
    (Metric.nhds_basis_ball.frequently_iff.2 fun ε hε => ?_) n2 n4 n5 lW zL zm zW zl zM zw
  · obtain ⟨v, hv, h⟩ := pos ε hε
    exact ⟨v, mem_ball_iff_norm.2 hv, h⟩
  · obtain ⟨v, hv, h⟩ := neg ε hε
    exact ⟨v, mem_ball_iff_norm.2 hv, h⟩

theorem hexagonalOutlinesWithAFarthestCornerAtASeparatingHeightAreLocallyRupert :
    HexagonalOutlinesWithAFarthestCornerAtASeparatingHeightAreLocallyRupert :=
  fun _ _ _ _ _ hr hO k0 k5 _ up down high low => SeparatedHeights.isLocallyRupert_of_farthest_vertex hr hO k0 k5 up down high low

end MinimalityExtra

namespace MinimalityExtra.SeparatedHeights

/-! ### The tetrahedron with three caps -/

open Minimality.TricappedRows Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.TricappedViews

variable {x : Fin 7 → ℝ³} {L : Letters}

/-! The distances of the corners from the line `wL` on the screen, up to one common factor, in the view `a l + b m + c w`. -/


/-- The corner `l`. -/
def _root_.Minimality.TricappedRows.Letters.fl (L : Letters) (a b c : ℝ) : ℝ := L.b12 * (a + b + c) + b
/-- The corner `m`. -/
def _root_.Minimality.TricappedRows.Letters.fm (L : Letters) (a b c : ℝ) : ℝ := L.d1 * (a + b + c) - a
/-- The hub. -/
def _root_.Minimality.TricappedRows.Letters.fH (L : Letters) (a b _c : ℝ) : ℝ := L.d1 * b + L.b12 * a
/-- The cap `M`. -/
noncomputable def _root_.Minimality.TricappedRows.Letters.fM (L : Letters) (a b c : ℝ) : ℝ :=
  (L.b21 * L.fl a b c - L.d2 * L.fm a b c + L.fH a b c) / L.D2
/-- The cap `W`. -/
noncomputable def _root_.Minimality.TricappedRows.Letters.fW (L : Letters) (a b c : ℝ) : ℝ :=
  (L.b31 * L.fl a b c + L.b32 * L.fm a b c + L.fH a b c) / L.D3

/-- The signs of the numbers of the caps. -/
structure Positive (L : Letters) : Prop where
  d1 : 0 < L.d1
  b12 : 0 < L.b12
  b13 : 0 < L.b13
  d2 : 0 < L.d2
  b21 : 0 < L.b21
  b23 : 0 < L.b23
  d3 : 0 < L.d3
  b31 : 0 < L.b31
  b32 : 0 < L.b32
  D1 : 0 < L.D1
  D2 : 0 < L.D2
  D3 : 0 < L.D3
  f12 : L.d1 * L.d2 < L.b12 * L.b21
  f23 : L.d2 * L.d3 < L.b23 * L.b32

theorem positive (M : Model x L) : Positive L := by
  obtain ⟨d, b, H, ⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8, a9⟩ := M.tent
  have p5 := H.ci.D0
  have p6 := H.cj.D0
  have p4 := H.ck.D0
  simp only [D, ← a1, ← a2, ← a3, ← a4, ← a5, ← a6, ← a7, ← a8, ← a9] at p4 p5 p6
  exact ⟨a1 ▸ H.ci.d0, a2 ▸ H.ci.b0, a3 ▸ H.ci.b1, a4 ▸ H.cj.d0, a5 ▸ H.cj.b0, a6 ▸ H.cj.b1, a7 ▸ H.ck.d0, a8 ▸ H.ck.b0, a9 ▸ H.ck.b1,
    p5, p6, p4, by rw [a1, a4, a2, a5]; exact H.ij, by rw [a4, a7, a6, a9]; exact H.jk⟩

/-- The view `a l + b m + c w` is in the cell of the outline `l M w L m W`: the hypotheses of `outline_cell`. -/
structure InCell (L : Letters) (a b c : ℝ) : Prop where
  h1 : 0 < L.d1 * b + L.b12 * a
  h2 : 0 < L.d1 * c + L.b13 * a
  h3 : 0 < L.d2 * a + L.b21 * b
  h4 : 0 < L.d2 * c + L.b23 * b
  h5 : 0 < L.d3 * a + L.b31 * c
  h6 : 0 < L.d3 * b + L.b32 * c
  o1 : a < L.d1 * (a + b + c)
  o2 : b < L.d2 * (a + b + c)
  o3 : c < L.d3 * (a + b + c)

theorem InCell.outline {a b c : ℝ} (h : InCell L a b c) (M : Model x L) : HasOutline x (U x a b c) ![2, 5, 3, 6, 1, 4] :=
  outline_cell M h.h1 h.h2 h.h3 h.h4 h.h5 h.h6 h.o1 h.o2 h.o3

/-- The sum of the coefficients is positive. -/
theorem sum_pos (P : Positive L) {a b c : ℝ} (h1 : 0 < L.d1 * b + L.b12 * a) (o1 : a ≤ L.d1 * (a + b + c)) (o2 : b < L.d2 * (a + b + c)) :
    0 < a + b + c := by
  by_contra h
  have h := not_lt.1 h
  have a0 := o1.trans (mul_nonpos_of_nonneg_of_nonpos P.d1.le h)
  have b0 := o2.le.trans (mul_nonpos_of_nonneg_of_nonpos P.d2.le h)
  linarith [mul_nonpos_of_nonneg_of_nonpos P.d1.le b0, mul_nonpos_of_nonneg_of_nonpos P.b12.le a0]

theorem fl_pos (P : Positive L) {a b c : ℝ} (h1 : 0 < L.d1 * b + L.b12 * a) (o1 : a ≤ L.d1 * (a + b + c)) : 0 < L.fl a b c := by
  have h : 0 < L.d1 * L.fl a b c := by unfold Letters.fl; linarith [mul_le_mul_of_nonneg_left o1 P.b12.le]
  exact pos_of_mul_pos_right h P.d1.le

theorem fM_pos (P : Positive L) {a b c : ℝ} (h1 : 0 < L.d1 * b + L.b12 * a) (h3 : 0 ≤ L.d2 * a + L.b21 * b)
    (S0 : 0 < a + b + c) : 0 < L.fM a b c := by
  refine div_pos ?_ P.D2
  have := mul_pos (sub_pos.2 P.f12) S0
  unfold Letters.fl Letters.fm Letters.fH
  linarith

theorem lever_pos (P : Positive L) {a b c : ℝ} (h6 : 0 < L.d3 * b + L.b32 * c) (o3 : c < L.d3 * (a + b + c)) :
    0 < L.b32 * (a + b + c) + b := by
  have h : 0 < L.d3 * (L.b32 * (a + b + c) + b) := by linarith [mul_lt_mul_of_pos_left o3 P.b32]
  exact pos_of_mul_pos_right h P.d3.le

/-- If `W` is not closer to the line `wL` than `l`, then `l` is farther than `M`. -/
theorem fM_lt_fl (P : Positive L) {a b c : ℝ} (h6 : 0 < L.d3 * b + L.b32 * c) (o2 : b < L.d2 * (a + b + c)) (o3 : c < L.d3 * (a + b + c))
    (l0 : 0 < L.fl a b c) (h : L.fl a b c ≤ L.fW a b c) : L.fM a b c < L.fl a b c := by
  have K := lever_pos P h6 o3
  have X : 0 ≤ L.b32 * L.fm a b c + L.fH a b c - (1 - L.d3 + L.b32) * L.fl a b c := by
    have := (le_div_iff₀ P.D3).1 h
    unfold Letters.D3 at this
    linarith
  have al : 0 < (L.d3 * b + L.b32 * c) * L.b23 + (L.d3 * b + L.b32 * c) * L.d3 +
      (L.d3 * (a + b + c) - c) * (L.b23 * L.b32 - L.d2 * L.d3) := by
    have := mul_pos (sub_pos.2 o3) (sub_pos.2 P.f23)
    have := mul_pos h6 P.b23
    have := mul_pos h6 P.d3
    linarith
  have G : 0 < L.d3 * ((L.b32 * (a + b + c) + b) * ((1 - L.d2 + L.b23) * L.fl a b c + L.d2 * L.fm a b c - L.fH a b c)) := by
    have e1 := mul_pos al l0
    have e2 := mul_nonneg P.d3.le (mul_nonneg (sub_pos.2 o2).le X)
    have e : L.d3 * ((L.b32 * (a + b + c) + b) * ((1 - L.d2 + L.b23) * L.fl a b c + L.d2 * L.fm a b c - L.fH a b c)) =
      ((L.d3 * b + L.b32 * c) * L.b23 + (L.d3 * b + L.b32 * c) * L.d3 +
        (L.d3 * (a + b + c) - c) * (L.b23 * L.b32 - L.d2 * L.d3)) * L.fl a b c +
      L.d3 * ((L.d2 * (a + b + c) - b) * (L.b32 * L.fm a b c + L.fH a b c - (1 - L.d3 + L.b32) * L.fl a b c)) := by
      unfold Letters.fl Letters.fm Letters.fH; ring
    rw [e]; linarith
  have g := pos_of_mul_pos_right (pos_of_mul_pos_right G P.d3.le) K.le
  unfold Letters.fM
  rw [div_lt_iff₀ P.D2]
  unfold Letters.D2
  linarith

/-- If `l` and `W` are equally far from the line `wL`, then `m` is closer. -/
theorem fm_lt_fl (P : Positive L) {a b c : ℝ} (h6 : 0 < L.d3 * b + L.b32 * c) (o3 : c < L.d3 * (a + b + c))
    (l0 : 0 < L.fl a b c) (h : L.fl a b c = L.fW a b c) : L.fm a b c < L.fl a b c := by
  have K := lever_pos P h6 o3
  have X : L.b32 * L.fm a b c + L.fH a b c - (1 - L.d3 + L.b32) * L.fl a b c = 0 := by
    have := (eq_div_iff P.D3.ne').1 h
    unfold Letters.D3 at this
    linarith
  have G : 0 < (L.b32 * (a + b + c) + b) * (L.fl a b c - L.fm a b c) := by
    have e : (L.b32 * (a + b + c) + b) * (L.fl a b c - L.fm a b c) = L.fl a b c * (L.d3 * (a + b + c) - c) := by
      unfold Letters.fl Letters.fm Letters.fH at *; linear_combination -(a + b + c) * X
    rw [e]; exact mul_pos l0 (sub_pos.2 o3)
  linarith [pos_of_mul_pos_right G K.le]

/-! ### The distances -/

theorem gram_identity (e f g l m w : ℝ³) : det3 e f g * det3 l m w =
    ⟪e, l⟫ * (⟪f, m⟫ * ⟪g, w⟫ - ⟪f, w⟫ * ⟪g, m⟫) - ⟪e, m⟫ * (⟪f, l⟫ * ⟪g, w⟫ - ⟪f, w⟫ * ⟪g, l⟫) +
      ⟪e, w⟫ * (⟪f, l⟫ * ⟪g, m⟫ - ⟪f, m⟫ * ⟪g, l⟫) := by
  simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

theorem edges_independent (M : Model x L) : det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) ≠ 0 := by
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame M.solid
  have h := gram_identity e f g (x 1 - x 0) (x 2 - x 0) (x 3 - x 0)
  rw [F.e1, F.e2, F.e3, F.f1, F.f2, F.f3, F.g1, F.g2, F.g3] at h
  intro h0
  rw [h0] at h
  norm_num at h

/-- On the screen, the distances of the corners from the line `wL` are a common multiple `v` of the numbers `fl`, `fm`, `fM`, `fW`. -/
theorem distances (M : Model x L) : ∃ v : ℝ, v ≠ 0 ∧ ∀ a b c : ℝ,
    det3 (U x a b c) (x 3 - x 5) (x 1 - x 5) = v * L.fl a b c ∧ det3 (U x a b c) (x 3 - x 5) (x 2 - x 5) = v * L.fm a b c ∧
    det3 (U x a b c) (x 3 - x 5) (x 6 - x 5) = v * L.fM a b c ∧ det3 (U x a b c) (x 3 - x 5) (x 4 - x 5) = v * L.fW a b c ∧
    det3 (U x a b c) (x 3 - x 5) (x 3 - x 5) = 0 := by
  have P := positive M
  have k1 := M.k1
  have k2 := M.k2
  have k3 := M.k3
  unfold IsCapWithNumbers at k1 k2 k3
  refine ⟨det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) / L.D1, div_ne_zero (edges_independent M) P.D1.ne', fun a b c => ?_⟩
  have base : ∀ S : ℝ³, L.D1 * det3 (U x a b c) (x 3 - x 5) S =
      det3 (U x a b c) (L.d1 • (x 1 - x 0) - L.b12 • (x 2 - x 0) + (1 - L.d1 + L.b12) • (x 3 - x 0)) S := fun S => by
    have e : L.d1 • (x 1 - x 0) - L.b12 • (x 2 - x 0) + (1 - L.d1 + L.b12) • (x 3 - x 0) = L.D1 • (x 3 - x 5) := by
      unfold Letters.D1
      linear_combination (norm := module) -k1
    rw [e]
    simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
  have shift : ∀ y : ℝ³, det3 (U x a b c) (x 3 - x 5) (y - x 5) = det3 (U x a b c) (x 3 - x 5) (y - x 3) := fun y => by
    simp only [det3, PiLp.sub_apply]; ring
  have p1 : det3 (U x a b c) (x 3 - x 5) (x 1 - x 5) = det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) / L.D1 * L.fl a b c := by
    rw [shift, div_mul_eq_mul_div, eq_div_iff P.D1.ne', mul_comm, base]
    simp only [det3, U, Letters.fl, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have p2 : det3 (U x a b c) (x 3 - x 5) (x 2 - x 5) = det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) / L.D1 * L.fm a b c := by
    rw [shift, div_mul_eq_mul_div, eq_div_iff P.D1.ne', mul_comm, base]
    simp only [det3, U, Letters.fm, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have p0 : det3 (U x a b c) (x 3 - x 5) (x 0 - x 5) = det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) / L.D1 * L.fH a b c := by
    rw [shift, div_mul_eq_mul_div, eq_div_iff P.D1.ne', mul_comm, base]
    simp only [det3, U, Letters.fH, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have p3 : det3 (U x a b c) (x 3 - x 5) (x 3 - x 5) = 0 := by simp only [det3]; ring
  have lin : ∀ (p q r s t : ℝ) (y₁ y₂ y₃ y₄ : ℝ³), det3 (U x a b c) (x 3 - x 5) (p • y₁ + q • y₂ + r • y₃ + s • y₄) =
      p * det3 (U x a b c) (x 3 - x 5) y₁ + q * det3 (U x a b c) (x 3 - x 5) y₂ + r * det3 (U x a b c) (x 3 - x 5) y₃ +
        s * det3 (U x a b c) (x 3 - x 5) y₄ := fun p q r s t y₁ y₂ y₃ y₄ => by
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have smul : ∀ (t : ℝ) (y : ℝ³), det3 (U x a b c) (x 3 - x 5) (t • y) = t * det3 (U x a b c) (x 3 - x 5) y := fun t y => by
    simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨p1, p2, ?_, ?_, p3⟩
  · have e : L.D2 • (x 6 - x 5) = L.b21 • (x 1 - x 5) + (-L.d2) • (x 2 - x 5) + L.b23 • (x 3 - x 5) + (1 : ℝ) • (x 0 - x 5) := by
      unfold Letters.D2
      linear_combination (norm := module) -k2
    have h := smul L.D2 (x 6 - x 5)
    rw [e, lin _ _ _ _ 0, p1, p2, p3, p0] at h
    unfold Letters.fM
    rw [mul_div_assoc', eq_div_iff P.D2.ne']
    linear_combination -h
  · have e : L.D3 • (x 4 - x 5) = L.b31 • (x 1 - x 5) + L.b32 • (x 2 - x 5) + (-L.d3) • (x 3 - x 5) + (1 : ℝ) • (x 0 - x 5) := by
      unfold Letters.D3
      linear_combination (norm := module) -k3
    have h := smul L.D3 (x 4 - x 5)
    rw [e, lin _ _ _ _ 0, p1, p2, p3, p0] at h
    unfold Letters.fW
    rw [mul_div_assoc', eq_div_iff P.D3.ne']
    linear_combination -h

/-- The four products of determinants in the two theorems above, from the order of the distances. -/
theorem side_products {u C l M w Lc m W : ℝ³} {v fl fm fM fW : ℝ} (v0 : v ≠ 0) (e1 : det3 u C (l - Lc) = v * fl) (e2 : det3 u C (m - Lc) = v * fm)
    (e6 : det3 u C (M - Lc) = v * fM) (e4 : det3 u C (W - Lc) = v * fW) (e3 : det3 u C (w - Lc) = 0) (M0 : 0 < fM) (Ml : fM < fl)
    (mW : fm < fW) (m0 : 0 < fm) :
    0 < det3 u C (w - M) * det3 u C (M - l) ∧ det3 u C (w - M) * det3 u C (W - m) < 0 ∧ det3 u C (w - M) * det3 u C (m - Lc) < 0 ∧
      (fl < fW → 0 < det3 u C (w - M) * det3 u C (l - W)) := by
  have sub : ∀ p q : ℝ³, det3 u C (p - q) = det3 u C (p - Lc) - det3 u C (q - Lc) := fun p q => by
    simp only [det3, PiLp.sub_apply]; ring
  have v2 := mul_self_pos.2 v0
  rw [sub w M, sub M l, sub W m, sub l W, e1, e2, e3, e4, e6]
  refine ⟨?_, ?_, ?_, fun h => ?_⟩
  · linarith [mul_pos v2 (mul_pos M0 (sub_pos.2 Ml))]
  · linarith [mul_pos v2 (mul_pos M0 (sub_pos.2 mW))]
  · linarith [mul_pos v2 (mul_pos M0 m0)]
  · linarith [mul_pos v2 (mul_pos M0 (sub_pos.2 h))]

theorem corners (x : Fin 7 → ℝ³) : (fun i => x ((![2, 5, 3, 6, 1, 4] : Fin 6 → Fin 7) i)) = ![x 2, x 5, x 3, x 6, x 1, x 4] := by
  ext i : 1; fin_cases i <;> rfl

theorem continuous_view (x : Fin 7 → ℝ³) {a b c : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun t => U x (a t) (b t) (c t) := by unfold U; fun_prop

theorem ev {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : f 0 < g 0) : ∀ᶠ t in 𝓝 0, f t < g t :=
  hf.continuousAt.eventually_lt hg.continuousAt h

/-- **Two parallel sides of the shadow of a tetrahedron with three caps.** The vertices are `l = x 1`, `m = x 2`, `w = x 3`, `W = x 4`, `L = x 5`,
`M = x 6`. The view `u = b₂₁ l - d₂ m + c w` is in the plane of the face `036`, so that the hub is on the side `wM` of the shadow. Suppose that
the sides `wL`, `Wl` are parallel in this view, and that a level separates the heights of `L, m, W` from those of `l, M, w`. Then the solid is
locally Rupert. (In the numbers `s = d₂ / b₂₁`, `r = b₂₃ / d₂`, `z = c / b₂₁` the two conditions on `c` say `z > r s` and `z > s - (1 - 1 / d₁)`.) -/
theorem isLocallyRupert_of_parallel_sides_cell (M : Model x L) (p1 : L.b12 < L.d1) (c3 : 1 ≤ L.d3) {c τ : ℝ} (hc : L.b23 < c)
    (o1 : L.b21 < L.d1 * (L.b21 - L.d2 + c)) {u : ℝ³} (hu : u = U x L.b21 (-L.d2) c) (par : det3 u (x 3 - x 5) (x 1 - x 4) = 0)
    (zL : ⟪u, x 5⟫ < τ) (zm : ⟪u, x 2⟫ < τ) (zW : ⟪u, x 4⟫ < τ) (zl : τ < ⟪u, x 1⟫) (zM : τ < ⟪u, x 6⟫) (zw : τ < ⟪u, x 3⟫) :
    IsLocallyRupert (univ.image x) := by
  have P := positive M
  have c0 : 0 < c := P.b23.trans hc
  have b2 : L.d2 < L.b21 := by
    have h1 := mul_lt_mul_of_pos_right p1 P.b21
    exact lt_of_mul_lt_mul_left (P.f12.trans h1) P.d1.le
  have o1' : L.b21 < L.d1 * (L.b21 + -L.d2 + c) := by linarith
  have h1 : 0 < L.d1 * -L.d2 + L.b12 * L.b21 := by linarith [P.f12]
  have h6 : 0 < L.d3 * -L.d2 + L.b32 * c := by linarith [P.f23, mul_lt_mul_of_pos_left hc P.b32]
  have o2 : -L.d2 < L.d2 * (L.b21 + -L.d2 + c) := by linarith [mul_pos P.d2 (show 0 < L.b21 - L.d2 + c by linarith), P.d2]
  have o3 : c < L.d3 * (L.b21 + -L.d2 + c) := by linarith [mul_nonneg (sub_nonneg.2 c3) (show 0 ≤ L.b21 - L.d2 + c by linarith)]
  have S0 := sum_pos P h1 o1'.le o2
  have l0 := fl_pos P h1 o1'.le
  have m0 : 0 < L.fm L.b21 (-L.d2) c := sub_pos.2 o1'
  have M0 := fM_pos P h1 (by linarith) S0
  obtain ⟨v, v0, dist⟩ := distances M
  obtain ⟨e1, e2, e6, e4, e3⟩ := dist L.b21 (-L.d2) c
  have sub : ∀ p q r C : ℝ³, det3 p C (q - r) = det3 p C (q - x 5) - det3 p C (r - x 5) := fun p q r C => by
    simp only [det3, PiLp.sub_apply]; ring
  have lW : L.fl L.b21 (-L.d2) c = L.fW L.b21 (-L.d2) c := by
    rw [hu, sub, e1, e4, ← mul_sub] at par
    exact sub_eq_zero.1 ((mul_eq_zero.1 par).resolve_left v0)
  have Ml := fM_lt_fl P h6 o2 o3 l0 lW.le
  have mW := fm_lt_fl P h6 o3 l0 lW
  obtain ⟨n2, n4, n5, -⟩ := side_products v0 e1 e2 e6 e4 e3 M0 Ml (lW ▸ mW) m0
  -- `X` is a positive multiple of the difference of the distances of `W` and `l`
  let X : ℝ → ℝ → ℝ → ℝ := fun a b c => L.b32 * L.fm a b c + L.fH a b c - (1 - L.d3 + L.b32) * L.fl a b c
  have hX : ∀ a b c, det3 (U x a b c) (x 3 - x 5) (x 1 - x 4) = -v * X a b c / L.D3 := fun a b c => by
    obtain ⟨e1, -, -, e4, -⟩ := dist a b c
    rw [sub, e1, e4, eq_div_iff P.D3.ne']
    unfold Letters.fW
    rw [sub_mul, mul_assoc v (_ / _), div_mul_cancel₀ _ P.D3.ne']
    simp only [X, Letters.D3]; ring
  have X0 : X L.b21 (-L.d2) c = 0 := by
    have h := hX L.b21 (-L.d2) c
    rw [← hu, par, eq_comm, div_eq_iff P.D3.ne', zero_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (neg_ne_zero.2 v0)
  have Xc : 0 < L.b32 * (L.d1 - L.b12) + (L.d3 - 1) * L.b12 :=
    add_pos_of_pos_of_nonneg (mul_pos P.b32 (sub_pos.2 p1)) (mul_nonneg (sub_nonneg.2 c3) P.b12.le)
  have path : ∀ σ : ℝ, σ ≠ 0 → ∃ᶠ y in 𝓝 u, HasOutline x y ![2, 5, 3, 6, 1, 4] ∧ 0 < -(v * σ) * det3 y (x 3 - x 5) (x 1 - x 4) := fun σ s0 => by
    have lim : Tendsto (fun ε : ℝ => U x L.b21 (-L.d2 + ε ^ 2) (c + σ * ε)) (𝓝[>] 0) (𝓝 u) := by
      have h := (continuous_view x (a := fun _ => L.b21) (b := fun ε : ℝ => -L.d2 + ε ^ 2) (c := fun ε : ℝ => c + σ * ε) (by fun_prop) (by fun_prop)
        (by fun_prop)).tendsto 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, ← hu] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine lim.frequently (Eventually.frequently ?_)
    have E : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → f 0 < g 0 → ∀ᶠ t in 𝓝[>] 0, f t < g t :=
      fun hf hg h => nhdsWithin_le_nhds (ev hf hg h)
    filter_upwards [self_mem_nhdsWithin,
      E (f := fun _ => 0) (g := fun ε => L.d1 * (-L.d2 + ε ^ 2) + L.b12 * L.b21) (by fun_prop) (by fun_prop) (by simpa using h1),
      E (f := fun _ => 0) (g := fun ε => L.d1 * (c + σ * ε) + L.b13 * L.b21) (by fun_prop) (by fun_prop)
        (by simpa using add_pos (mul_pos P.d1 c0) (mul_pos P.b13 P.b21)),
      E (f := fun _ => 0) (g := fun ε => L.d2 * (c + σ * ε) + L.b23 * (-L.d2 + ε ^ 2)) (by fun_prop) (by fun_prop)
        (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]; linarith [mul_lt_mul_of_pos_left hc P.d2]),
      E (f := fun _ => 0) (g := fun ε => L.d3 * L.b21 + L.b31 * (c + σ * ε)) (by fun_prop) (by fun_prop)
        (by simpa using add_pos (mul_pos P.d3 P.b21) (mul_pos P.b31 c0)),
      E (f := fun _ => 0) (g := fun ε => L.d3 * (-L.d2 + ε ^ 2) + L.b32 * (c + σ * ε)) (by fun_prop) (by fun_prop) (by simpa using h6),
      E (f := fun _ => L.b21) (g := fun ε => L.d1 * (L.b21 + (-L.d2 + ε ^ 2) + (c + σ * ε))) (by fun_prop) (by fun_prop) (by simpa using o1'),
      E (f := fun ε => -L.d2 + ε ^ 2) (g := fun ε => L.d2 * (L.b21 + (-L.d2 + ε ^ 2) + (c + σ * ε))) (by fun_prop) (by fun_prop) (by simpa using o2),
      E (f := fun ε => c + σ * ε) (g := fun ε => L.d3 * (L.b21 + (-L.d2 + ε ^ 2) + (c + σ * ε))) (by fun_prop) (by fun_prop) (by simpa using o3),
      E (f := fun _ => 0) (g := fun ε => σ * ε * (L.b32 * L.d1 + L.d1 - (1 - L.d3 + L.b32) * (L.b12 + 1)) +
        σ ^ 2 * (L.b32 * (L.d1 - L.b12) + (L.d3 - 1) * L.b12)) (by fun_prop) (by fun_prop)
        (by simpa using mul_pos (pow_pos (abs_pos.2 s0) 2 |>.trans_eq (sq_abs σ)) Xc)] with ε ε0 q1 q2 q4 q5 q6 q7 q8 q9 q10
    replace ε0 : 0 < ε := ε0
    refine ⟨InCell.outline ⟨q1, q2, by linarith [mul_pos P.b21 (pow_pos ε0 2)], q4, q5, q6, q7, q8, q9⟩ M, ?_⟩
    rw [hX]
    have e : -(v * σ) * (-v * X L.b21 (-L.d2 + ε ^ 2) (c + σ * ε) / L.D3) = v ^ 2 * (ε * (σ * ε * (L.b32 * L.d1 + L.d1 - (1 - L.d3 + L.b32) *
        (L.b12 + 1)) + σ ^ 2 * (L.b32 * (L.d1 - L.b12) + (L.d3 - 1) * L.b12))) / L.D3 := by
      rw [← mul_div_assoc]
      congr 1
      rw [← sub_eq_zero]
      simp only [X, Letters.fl, Letters.fm, Letters.fH] at X0 ⊢
      linear_combination v ^ 2 * σ * X0
    rw [e]
    have := mul_pos (pow_pos (abs_pos.2 v0) 2 |>.trans_eq (sq_abs v)) (mul_pos ε0 q10)
    exact div_pos this P.D3
  have pos : ∃ᶠ y in 𝓝 u, HasOutline x y ![2, 5, 3, 6, 1, 4] ∧ 0 < det3 y (x 3 - x 5) (x 1 - x 4) :=
    (path (-v) (neg_ne_zero.2 v0)).mono fun y h => ⟨h.1, pos_of_mul_pos_right (by linarith [h.2]) (mul_self_nonneg v)⟩
  have neg : ∃ᶠ y in 𝓝 u, HasOutline x y ![2, 5, 3, 6, 1, 4] ∧ det3 y (x 3 - x 5) (x 1 - x 4) < 0 :=
    (path v v0).mono fun y h => ⟨h.1, neg_pos.1 (pos_of_mul_pos_right (a := v * v) (by linarith [h.2]) (mul_self_nonneg v))⟩
  refine isLocallyRupert_of_parallel_sides (by decide) (corners x) pos neg (hu ▸ n2) (hu ▸ n4) (hu ▸ n5) (fun h0 => ?_) zL zm zW zl zM zw
  -- the shadows of `l` and `W` are different
  have y : det3 (x 1 - x 0) u (x 1 - x 4) = 0 := by rw [det3_eq_inner, h0, inner_zero_right]
  have k3 := M.k3
  unfold IsCapWithNumbers at k3
  have e : L.D3 • (x 1 - x 4) = (1 - L.d3 + L.b32) • (x 1 - x 0) + (-L.b32) • (x 2 - x 0) + L.d3 • (x 3 - x 0) := by
    unfold Letters.D3
    linear_combination (norm := module) k3
  have z : L.D3 * det3 (x 1 - x 0) u (x 1 - x 4) = (L.d3 * -L.d2 + L.b32 * c) * det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) := by
    have q : L.D3 * det3 (x 1 - x 0) u (x 1 - x 4) = det3 (x 1 - x 0) u (L.D3 • (x 1 - x 4)) := by
      simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
    rw [q, e, hu]
    simp only [det3, U, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [y, mul_zero, eq_comm] at z
  exact edges_independent M ((mul_eq_zero.1 z).resolve_left h6.ne')

/-! ### A farthest corner, for the tetrahedron with three caps -/

/-- The strict inequalities that hold at a view in the closed cell and at the views near it. -/
structure Stable (x : Fin 7 → ℝ³) (L : Letters) (a b c : ℝ) : Prop where
  h1 : 0 < L.d1 * b + L.b12 * a
  h2 : 0 < L.d1 * c + L.b13 * a
  h5 : 0 < L.d3 * a + L.b31 * c
  h6 : 0 < L.d3 * b + L.b32 * c
  o2 : b < L.d2 * (a + b + c)
  o3 : c < L.d3 * (a + b + c)
  lW : L.fl a b c < L.fW a b c
  mW : L.fm a b c < L.fW a b c
  zL : ⟪U x a b c, x 5⟫ < ⟪U x a b c, x 4⟫
  zm : ⟪U x a b c, x 2⟫ < ⟪U x a b c, x 4⟫
  zl : ⟪U x a b c, x 4⟫ < ⟪U x a b c, x 1⟫
  zM : ⟪U x a b c, x 4⟫ < ⟪U x a b c, x 6⟫
  zw : ⟪U x a b c, x 4⟫ < ⟪U x a b c, x 3⟫

theorem Stable.eventually {a b c : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (h : Stable x L (a 0) (b 0) (c 0)) :
    ∀ᶠ t in 𝓝 0, Stable x L (a t) (b t) (c t) := by
  have cU := continuous_view x ha hb hc
  have cl : Continuous fun t => L.fl (a t) (b t) (c t) := by unfold Letters.fl; fun_prop
  have cm : Continuous fun t => L.fm (a t) (b t) (c t) := by unfold Letters.fm; fun_prop
  have cH : Continuous fun t => L.fH (a t) (b t) (c t) := by unfold Letters.fH; fun_prop
  have cW : Continuous fun t => L.fW (a t) (b t) (c t) := by unfold Letters.fW; fun_prop
  filter_upwards [ev (f := fun _ => 0) (g := fun t => L.d1 * b t + L.b12 * a t) (by fun_prop) (by fun_prop) h.h1,
    ev (f := fun _ => 0) (g := fun t => L.d1 * c t + L.b13 * a t) (by fun_prop) (by fun_prop) h.h2,
    ev (f := fun _ => 0) (g := fun t => L.d3 * a t + L.b31 * c t) (by fun_prop) (by fun_prop) h.h5,
    ev (f := fun _ => 0) (g := fun t => L.d3 * b t + L.b32 * c t) (by fun_prop) (by fun_prop) h.h6,
    ev (f := fun t => b t) (g := fun t => L.d2 * (a t + b t + c t)) (by fun_prop) (by fun_prop) h.o2,
    ev (f := fun t => c t) (g := fun t => L.d3 * (a t + b t + c t)) (by fun_prop) (by fun_prop) h.o3,
    ev cl cW h.lW,
    ev cm cW h.mW,
    ev (f := fun t => ⟪U x (a t) (b t) (c t), x 5⟫) (g := fun t => ⟪U x (a t) (b t) (c t), x 4⟫) (by fun_prop) (by fun_prop) h.zL,
    ev (f := fun t => ⟪U x (a t) (b t) (c t), x 2⟫) (g := fun t => ⟪U x (a t) (b t) (c t), x 4⟫) (by fun_prop) (by fun_prop) h.zm,
    ev (f := fun t => ⟪U x (a t) (b t) (c t), x 4⟫) (g := fun t => ⟪U x (a t) (b t) (c t), x 1⟫) (by fun_prop) (by fun_prop) h.zl,
    ev (f := fun t => ⟪U x (a t) (b t) (c t), x 4⟫) (g := fun t => ⟪U x (a t) (b t) (c t), x 6⟫) (by fun_prop) (by fun_prop) h.zM,
    ev (f := fun t => ⟪U x (a t) (b t) (c t), x 4⟫) (g := fun t => ⟪U x (a t) (b t) (c t), x 3⟫) (by fun_prop) (by fun_prop) h.zw]
    with t t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  exact ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13⟩

/-- The statement for a view in the open cell. -/
theorem Stable.isLocallyRupert (M : Model x L) {a b c : ℝ} (h : Stable x L a b c) (h3 : 0 < L.d2 * a + L.b21 * b)
    (h4 : 0 < L.d2 * c + L.b23 * b) (o1 : a < L.d1 * (a + b + c)) : IsLocallyRupert (univ.image x) := by
  have P := positive M
  obtain ⟨v, v0, dist⟩ := distances M
  obtain ⟨e1, e2, e6, e4, e3⟩ := dist a b c
  have l0 := fl_pos P h.h1 o1.le
  obtain ⟨n2, n4, n5, n3⟩ := side_products v0 e1 e2 e6 e4 e3 (fM_pos P h.h1 h3.le (sum_pos P h.h1 o1.le h.o2))
    (fM_lt_fl P h.h6 h.o2 h.o3 l0 h.lW.le) h.mW (sub_pos.2 o1)
  have n3 := n3 h.lW
  have O : HasOutline x (U x a b c) ![3, 6, 1, 4, 2, 5] := by
    have k := outline_shift (outline_shift (InCell.outline ⟨h.h1, h.h2, h3, h4, h.h5, h.h6, o1, h.o2, h.o3⟩ M))
    convert k using 1
    decide
  refine isLocallyRupert_of_farthest_vertex (k := 3) (σ := det3 (U x a b c) (x 3 - x 5) (x 3 - x 6)) (by decide) O (by decide) (by decide)
    ?_ ?_ ?_ ?_ <;> intro i <;> fin_cases i
  exacts [fun _ => mul_self_pos.2 (left_ne_zero_of_mul n2.ne'), fun _ => n2, fun _ => n3, fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun _ _ => n4, fun _ _ => n5, fun _ h => absurd rfl h, fun _ => h.zw, fun _ => h.zM,
    fun _ => h.zl, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => h.zm, fun _ => h.zL]

/-- **The corner `W` farthest from the side `wL`, for the tetrahedron with three caps.** Let `u = b₂₁ l - d₂ m + c w` be as in
`isLocallyRupert_of_parallel_sides_cell`; here `c` can also be at the end of the interval, that is, equal to the larger one of its two bounds. Suppose
that on the screen `W` is farther from the line `wL` than `l` and `m`, that `L`, `m` are lower than `W`, and that `l`, `M`, `w` are higher. Then the
solid is locally Rupert. -/
theorem isLocallyRupert_of_farthest_corner_cell (M : Model x L) (p1 : L.b12 < L.d1) (c3 : 1 ≤ L.d3) {c : ℝ} (hc : L.b23 ≤ c)
    (o1 : L.b21 ≤ L.d1 * (L.b21 - L.d2 + c)) {u : ℝ³} (hu : u = U x L.b21 (-L.d2) c)
    (fl : |det3 u (x 3 - x 5) (x 1 - x 5)| < |det3 u (x 3 - x 5) (x 4 - x 5)|)
    (fm : |det3 u (x 3 - x 5) (x 2 - x 5)| < |det3 u (x 3 - x 5) (x 4 - x 5)|)
    (zL : ⟪u, x 5⟫ < ⟪u, x 4⟫) (zm : ⟪u, x 2⟫ < ⟪u, x 4⟫) (zl : ⟪u, x 4⟫ < ⟪u, x 1⟫) (zM : ⟪u, x 4⟫ < ⟪u, x 6⟫) (zw : ⟪u, x 4⟫ < ⟪u, x 3⟫) :
    IsLocallyRupert (univ.image x) := by
  have P := positive M
  have c0 : 0 < c := P.b23.trans_le hc
  have b2 : L.d2 < L.b21 := by
    have h1 := mul_lt_mul_of_pos_right p1 P.b21
    exact lt_of_mul_lt_mul_left (P.f12.trans h1) P.d1.le
  have o1' : L.b21 ≤ L.d1 * (L.b21 + -L.d2 + c) := by linarith
  have h1 : 0 < L.d1 * -L.d2 + L.b12 * L.b21 := by linarith [P.f12]
  have h6 : 0 < L.d3 * -L.d2 + L.b32 * c := by linarith [P.f23, mul_le_mul_of_nonneg_left hc P.b32.le]
  have o2 : -L.d2 < L.d2 * (L.b21 + -L.d2 + c) := by linarith [mul_pos P.d2 (show 0 < L.b21 - L.d2 + c by linarith), P.d2]
  have o3 : c < L.d3 * (L.b21 + -L.d2 + c) := by linarith [mul_nonneg (sub_nonneg.2 c3) (show 0 ≤ L.b21 - L.d2 + c by linarith)]
  have l0 := fl_pos P h1 o1'
  have m0 : 0 ≤ L.fm L.b21 (-L.d2) c := sub_nonneg.2 o1'
  have W0 : 0 < L.fW L.b21 (-L.d2) c := by
    refine div_pos ?_ P.D3
    have := mul_pos P.b31 l0
    have := mul_nonneg P.b32.le m0
    have : 0 < L.fH L.b21 (-L.d2) c := h1
    linarith
  obtain ⟨v, v0, dist⟩ := distances M
  obtain ⟨e1, e2, -, e4, -⟩ := dist L.b21 (-L.d2) c
  rw [hu, e1, e4, abs_mul, abs_mul, abs_of_pos l0, abs_of_pos W0] at fl
  rw [hu, e2, e4, abs_mul, abs_mul, abs_of_nonneg m0, abs_of_pos W0] at fm
  have S : Stable x L L.b21 (-L.d2) c := by
    subst hu
    exact ⟨h1, add_pos (mul_pos P.d1 c0) (mul_pos P.b13 P.b21), add_pos (mul_pos P.d3 P.b21) (mul_pos P.b31 c0), h6, o2, o3,
      lt_of_mul_lt_mul_left fl (abs_nonneg v), lt_of_mul_lt_mul_left fm (abs_nonneg v), zL, zm, zl, zM, zw⟩
  have E := Stable.eventually (x := x) (L := L) (a := fun _ => L.b21) (b := fun t => -L.d2 + t) (c := fun t => c + t) (by fun_prop) (by fun_prop)
    (by fun_prop) (by simpa using S)
  obtain ⟨t, t1, t0⟩ := ((E.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  replace t0 : 0 < t := t0
  refine t1.isLocallyRupert M ?_ ?_ ?_
  · linarith [mul_pos P.b21 t0]
  · linarith [mul_pos P.b23 t0, mul_pos P.d2 t0, mul_le_mul_of_nonneg_left hc P.d2.le]
  · linarith [mul_pos P.d1 t0]

/-! ### Examples: the hypotheses can be satisfied -/

section examples
open Minimality.LevelCornerViews (exSolid)

/-- The solid of both examples. -/
theorem example_model : Model (exSolid !₂[2 / 3, 0, 1] !₂[1 / 6, 2, 5 / 4] !₂[2 / 3, 1, 0])
    ⟨1, 9 / 10, 3 / 5, 1, 5 / 4, 1 / 2, 1, 10 / 3, 5, 13 / 9, 805 / 144, 13 / 9, 49 / 36, 4 / 9, 19 / 9⟩ :=
  exSolid_model (E := !₂[5 / 8, -5 / 12, 7 / 12]) (F := !₂[-1 / 2, 1 / 3, 1 / 3]) (G := !₂[1, 1 / 3, -2 / 3])
    (by simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; norm_num)
    (by simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; norm_num)

/-- Parallel sides at `c = 2`: the heights of `L, m, W` are `-7 / 45`, `1 / 3`, `43 / 75`, those of `l, M, w` are `4 / 3`, `8 / 7`, `4 / 3`. -/
example : IsLocallyRupert (univ.image (exSolid !₂[2 / 3, 0, 1] !₂[1 / 6, 2, 5 / 4] !₂[2 / 3, 1, 0])) := by
  refine isLocallyRupert_of_parallel_sides_cell example_model (c := 2) (τ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [U, exSolid, det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; norm_num)

/-- `W` is the farthest corner at `c = 43 / 20`. -/
example : IsLocallyRupert (univ.image (exSolid !₂[2 / 3, 0, 1] !₂[1 / 6, 2, 5 / 4] !₂[2 / 3, 1, 0])) := by
  refine isLocallyRupert_of_farthest_corner_cell example_model (c := 43 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [U, exSolid, det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; norm_num [abs_lt, lt_abs])

end examples

end MinimalityExtra.SeparatedHeights
