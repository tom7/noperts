module

public import MinimalityExtra.AnEdgeAndOneMoreView
public import MinimalityExtra.TricappedInequalities.Statements1
public import MinimalityExtra.TricappedInwardMotion

@[expose] public section

/-!
# Outlines with any number of corners, separated by height

The outline has the corners `r 0, …, r K`; the side `i` has the ends `r i` and `r (i + 1)`. The solid turns so that both ends of one side `e` move
along it. Then the motion has one free line `α + β Z` in the height `Z`.

* `locally_of_side_rows`: the common tool. Positive rows at the other sides suffice.
* `locally_of_farthest_corner`: one side is fixed, a corner is the farthest one from it, and its height separates the corners on the two ways to it.
* `locally_of_parallel_sides_and_split_arcs`: views near a view in which two sides are parallel, and the two arcs between them are separated in
  height.
* `locally_of_sides_parallel_in_space`: the two sides are parallel in space.
* `locally_at_a_view_with_parallel_sides`: the view with the parallel sides has the outline itself; either order of the heights.

The statements `FarthestCornerAtSeparatingHeightLocally` and `ParallelSidesAndArcsApartLocally` of `MinimalityExtra.lean` are proved at the end.
The statements about hexagons are special cases (`MinimalityExtra/HexagonParallelSides.lean`).
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.SeparatedHeights

/-! ### The rows of one side -/

/-- The row of the corner `v` and the side `S`, for the motion with the numbers `α`, `β`, `s` that keeps the side `C` at the corner `L`. -/
noncomputable def row (u C L : ℝ³) (α β s : ℝ) (S v : ℝ³) : ℝ :=
  det3 u C S * (α + β * ⟪u, v - L⟫) + s * (⟪u, C⟫ * ⟪S, v - L⟫ - ⟪u, v - L⟫ * ⟪S, C⟫)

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

variable {n : ℕ} {x : Fin n → ℝ³} {u : ℝ³}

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

end corner

end MinimalityExtra.SeparatedHeights

namespace MinimalityExtra.OutlineSeparation

open MinimalityExtra.SeparatedHeights

variable {n K : ℕ} {x : Fin n → ℝ³} {r : Fin (K + 1) → Fin n} {u : ℝ³}

/-! ### The common tool -/

theorem outline_rotate (h : HasOutline x u r) (e : Fin (K + 1)) : HasOutline x u fun i => r (i + e) :=
  ⟨h.1, fun i => by simp only [add_right_comm i 1 e]; exact h.2 (i + e)⟩

/-- The tool for the side `0`. -/
theorem locally_of_side_rows_zero (hK : 2 ≤ K) (hr : Function.Injective r) (hO : HasOutline x u r) (α β s : ℝ)
    (rows : ∀ i, i ≠ 0 → ∀ j, j = i ∨ j = i + 1 →
      0 < row u (x (r 1) - x (r 0)) (x (r 0)) α β s (x (r i) - x (r (i + 1))) (x (r j))) : IsLocallyRupert (univ.image x) := by
  obtain ⟨C, hC⟩ : ∃ C, C = x (r 1) - x (r 0) := ⟨_, rfl⟩
  rw [← hC] at rows
  have D : det3 C (x (r ⟨2, by omega⟩) - x (r 0)) u ≠ 0 := by
    have h := ThreeCapMotion.sides_independent hK hr hO 0 ⟨2, by omega⟩ (by simp [Fin.ext_iff])
      (by rw [zero_add, Ne, Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt (by omega)]; simp)
    rwa [zero_add, ← hC] at h
  obtain ⟨h, hg, -, hu⟩ := ThreeCapMotion.exists_screen D (-1) 0
  have nk : ∀ S : ℝ³, ⟪Minimality.cross u C, S⟫ = det3 u C S := fun S => by
    simp only [det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have ku : ⟪Minimality.cross u C, u⟫ = 0 := by rw [nk]; simp only [det3]; ring
  let c : ℝ³ := s • C - β • Minimality.cross u C
  let f : ℝ → ℝ³ := fun ε => α • Minimality.cross u C + ε • h
  have cS : ∀ S : ℝ³, ⟪c, S⟫ = s * ⟪S, C⟫ - β * det3 u C S := fun S => by
    rw [show c = s • C - β • Minimality.cross u C from rfl, inner_sub_left, real_inner_smul_left, real_inner_smul_left, nk,
      real_inner_comm S C]
  have cu : ⟪c, u⟫ = s * ⟪u, C⟫ := by
    rw [show c = s • C - β • Minimality.cross u C from rfl, inner_sub_left, real_inner_smul_left, real_inner_smul_left, ku,
      mul_zero, sub_zero, real_inner_comm u C]
  have fu : ∀ ε, ⟪f ε, u⟫ = 0 := fun ε => by
    simp only [f, inner_add_left, real_inner_smul_left, ku, hu, mul_zero, add_zero]
  have comp : ∀ ε (S v : ℝ³), ThreeCapMotion.comparison u c (f ε) (x (r 0)) S v (s * ⟪u, C⟫) =
      row u C (x (r 0)) α β s S v + ε * ⟪h, S⟫ :=
    fun ε S v => by simp only [ThreeCapMotion.comparison, cS, f, inner_add_left, real_inner_smul_left, nk, row]; ring
  have keep : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ 0 → j = i ∨ j = i + 1 →
      0 < row u C (x (r 0)) α β s (x (r i) - x (r (i + 1))) (x (r j)) + ε * ⟪h, x (r i) - x (r (i + 1))⟫ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun i0 => eventually_imp_distrib_left.2 fun ij => ?_
    have t : Tendsto (fun ε : ℝ => row u C (x (r 0)) α β s (x (r i) - x (r (i + 1))) (x (r j)) + ε * ⟪h, x (r i) - x (r (i + 1))⟫) (𝓝 0)
        (𝓝 (row u C (x (r 0)) α β s (x (r i) - x (r (i + 1))) (x (r j)) + 0 * ⟪h, x (r i) - x (r (i + 1))⟫)) :=
      tendsto_const_nhds.add (tendsto_id.mul_const _)
    rw [zero_mul, add_zero] at t
    exact nhdsWithin_le_nhds (t.eventually (lt_mem_nhds (rows i i0 j ij)))
  obtain ⟨ε, k, ε0⟩ := (keep.and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  refine (ThreeCapMotion.inwardMotion_of_covectors hK hr (p := x (r 0)) (c := c) (f := f ε) (lam := s * ⟪u, C⟫) hO cu
    (fu ε) fun i v hv => ?_).isLocallyRupert
  obtain ⟨j, ij, rfl⟩ : ∃ j, (j = i ∨ j = i + 1) ∧ v = r j := by
    rcases hv with h | h
    · exact ⟨i, .inl rfl, h⟩
    · exact ⟨i + 1, .inr rfl, h⟩
  rw [comp]
  by_cases i0 : i = 0
  swap
  · exact k i j i0 ij
  subst i0
  rw [zero_add] at ij ⊢
  have side : x (r 0) - x (r 1) = -C := by rw [hC, neg_sub]
  have contact : row u C (x (r 0)) α β s (-C) (x (r j)) = 0 := by
    have e : det3 u C (-C) = 0 := by simp only [det3, PiLp.neg_apply]; ring
    rcases ij with rfl | rfl
    · simp only [row, e, sub_self, inner_zero_right, zero_mul, mul_zero, add_zero]
    · simp only [row, e, ← hC, inner_neg_left]; ring
  rw [side, contact, inner_neg_right, hg, neg_neg, zero_add, mul_one]
  exact ε0

/-- **Both ends of the side `e` move along it.** If the rows at all other sides are positive at both ends, the solid is locally Rupert. -/
theorem locally_of_side_rows (hK : 2 ≤ K) (hr : Function.Injective r) (hO : HasOutline x u r) (e : Fin (K + 1)) (α β s : ℝ)
    (rows : ∀ i, i ≠ e → ∀ j, j = i ∨ j = i + 1 →
      0 < row u (x (r (e + 1)) - x (r e)) (x (r e)) α β s (x (r i) - x (r (i + 1))) (x (r j))) : IsLocallyRupert (univ.image x) := by
  refine locally_of_side_rows_zero (r := fun i => r (i + e)) hK (fun i j h => add_right_cancel (hr h)) (outline_rotate hO e) α β s
    fun i i0 j ij => ?_
  simp only [zero_add, add_comm 1 e, add_right_comm i 1 e]
  refine rows (i + e) (fun h => i0 (add_right_cancel (h.trans (zero_add e).symm))) (j + e) ?_
  rcases ij with rfl | rfl
  · exact .inl rfl
  · exact .inr (add_right_comm i 1 e)

/-! ### A farthest corner -/

theorem val_add_one_of_ne {i : Fin (K + 1)} (h : i ≠ Fin.last K) : (i + 1).val = i.val + 1 :=
  Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 h)

/-- The statement below, if the horizontal chord from the corner `r t` to the line of the side is not perpendicular to the side. -/
theorem locally_of_farthest_corner_of_chord (hr : Function.Injective r) (hO : HasOutline x u r) {t : Fin (K + 1)} (t0 : t ≠ 0)
    (tK : t ≠ Fin.last K) {σ : ℝ} (up : ∀ i, i < t → 0 < σ * det3 u (x (r 0) - x (r (Fin.last K))) (x (r i) - x (r (i + 1))))
    (down : ∀ i, t ≤ i → i ≠ Fin.last K → σ * det3 u (x (r 0) - x (r (Fin.last K))) (x (r i) - x (r (i + 1))) < 0)
    (high : ∀ i, i < t → ⟪u, x (r t)⟫ < ⟪u, x (r i)⟫) (low : ∀ i, t < i → ⟪u, x (r i)⟫ < ⟪u, x (r t)⟫)
    (alt : ⟪u, x (r 0) - x (r (Fin.last K))⟫ * ⟪x (r 0) - x (r (Fin.last K)), x (r t) - x (r (Fin.last K))⟫ -
      ⟪u, x (r t) - x (r (Fin.last K))⟫ * ⟪x (r 0) - x (r (Fin.last K)), x (r 0) - x (r (Fin.last K))⟫ ≠ 0) :
    IsLocallyRupert (univ.image x) := by
  have tv : 0 < t.val := Nat.pos_of_ne_zero fun h => t0 (Fin.ext h)
  have tl : t.val < K := Fin.val_lt_last tK
  have hK : 2 ≤ K := by omega
  obtain ⟨C, hC⟩ : ∃ C, C = x (r 0) - x (r (Fin.last K)) := ⟨_, rfl⟩
  rw [← hC] at alt
  simp only [← hC] at up down
  let B : ℝ³ → ℝ³ → ℝ := fun S v => ⟪u, C⟫ * ⟪S, v - x (r (Fin.last K))⟫ - ⟪u, v - x (r (Fin.last K))⟫ * ⟪S, C⟫
  have kk : t - 1 + 1 = t := sub_add_cancel _ _
  have tm : (t - 1).val = t.val - 1 := Fin.val_sub_one_of_ne_zero t0
  have n1 := up (t - 1) (Fin.lt_def.2 (by omega))
  have n2 := down t le_rfl tK
  rw [kk] at n1
  have tn : det3 (x (r (t - 1)) - x (r t)) (x (r t) - x (r (t + 1))) u ≠ 0 := by
    have h := ThreeCapMotion.sides_independent hK hr hO t (t - 1) (by rw [Ne, Fin.ext_iff]; omega)
      (by rw [Ne, Fin.ext_iff, val_add_one_of_ne tK]; omega)
    intro h'
    apply h
    rw [← h']
    simp only [det3, PiLp.sub_apply]; ring
  obtain ⟨T, hT⟩ : ∃ T, T = det3 u C (x (r (t - 1)) - x (r t)) * B (x (r t) - x (r (t + 1))) (x (r t)) -
    det3 u C (x (r t) - x (r (t + 1))) * B (x (r (t - 1)) - x (r t)) (x (r t)) := ⟨_, rfl⟩
  have T0 : T ≠ 0 := by
    rw [hT]
    simp only [B]
    rw [spin_identity]
    exact neg_ne_zero.2 (mul_ne_zero tn alt)
  have σ0 : σ ≠ 0 := left_ne_zero_of_mul n1.ne'
  obtain ⟨κ, k1, k2⟩ := exists_offset (A := σ * T * B (x (r (t - 1)) - x (r t)) (x (r t)))
    (B := σ * T * B (x (r t) - x (r (t + 1))) (x (r t))) n1 n2 (by
      have h := mul_self_pos.2 (mul_ne_zero σ0 T0)
      linear_combination h + σ * σ * T * hT)
  have e : ∀ (m : ℝ) (S y : ℝ³), row u C (x (r (Fin.last K))) (σ * κ - σ * m * ⟪u, x (r t) - x (r (Fin.last K))⟫) (σ * m)
      (σ * T) S y =
      σ * det3 u C S * (⟪u, y⟫ - ⟪u, x (r t)⟫) * m + (σ * det3 u C S * κ + σ * T * B S y) := fun m S y => by
    have h : ⟪u, y⟫ - ⟪u, x (r t)⟫ = ⟪u, y - x (r (Fin.last K))⟫ - ⟪u, x (r t) - x (r (Fin.last K))⟫ := by
      rw [inner_sub_right, inner_sub_right]; ring
    rw [h]; simp only [row, B]; ring
  have all : ∀ᶠ m in atTop, ∀ i j : Fin (K + 1), i ≠ Fin.last K → j = i ∨ j = i + 1 →
      0 < row u C (x (r (Fin.last K))) (σ * κ - σ * m * ⟪u, x (r t) - x (r (Fin.last K))⟫) (σ * m) (σ * T) (x (r i) - x (r (i + 1)))
        (x (r j)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun iK =>
      eventually_imp_distrib_left.2 fun ij => ?_
    have large : 0 < σ * det3 u C (x (r i) - x (r (i + 1))) * (⟪u, x (r j)⟫ - ⟪u, x (r t)⟫) → ∀ᶠ m in atTop,
        0 < row u C (x (r (Fin.last K))) (σ * κ - σ * m * ⟪u, x (r t) - x (r (Fin.last K))⟫) (σ * m) (σ * T) (x (r i) - x (r (i + 1)))
          (x (r j)) := fun h => by
      filter_upwards [(tendsto_id.const_mul_atTop h).eventually (eventually_gt_atTop
        (-(σ * det3 u C (x (r i) - x (r (i + 1))) * κ + σ * T * B (x (r i) - x (r (i + 1))) (x (r j)))))] with m hm
      simp only [id] at hm
      rw [e]; linarith
    have cases : (i = t ∧ j = t) ∨ (i = t - 1 ∧ j = t) ∨ (i < t ∧ j < t) ∨ (t ≤ i ∧ t < j) := by
      have v := val_add_one_of_ne iK
      simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def, tm]
      rcases ij with rfl | rfl <;> omega
    rcases cases with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
    · refine .of_forall fun m => ?_
      rw [e, c1, c2, sub_self, mul_zero, zero_mul, zero_add]; exact k2
    · refine .of_forall fun m => ?_
      rw [e, c1, c2, sub_self, mul_zero, zero_mul, zero_add, kk]; exact k1
    · exact large (mul_pos (up i c1) (sub_pos.2 (high j c2)))
    · exact large (mul_pos_of_neg_of_neg (down i c1 iK) (sub_neg.2 (low j c2)))
  obtain ⟨m, hm⟩ := all.exists
  rw [hC] at hm
  refine locally_of_side_rows hK hr hO (Fin.last K) (σ * κ - σ * m * ⟪u, x (r t) - x (r (Fin.last K))⟫) (σ * m) (σ * T)
    fun i iK j ij => ?_
  rw [Fin.last_add_one]
  exact hm i j iK ij

/-- **The corner farthest from a side separates the heights.** The outline has the corners `r 0, …, r K`. Let `r t` be the corner farthest from
the line of the side with the ends `r K` and `r 0`: on the screen, the distance from this line increases along the path from `r 0` to `r t` and
decreases from `r t` to `r K` (this is what the signs of the determinants say; `σ` is the orientation). If all corners on the path before `r t`
are higher than `r t`, and all corners after it are lower, then the solid is locally Rupert. -/
theorem locally_of_farthest_corner (hr : Function.Injective r) (hO : HasOutline x u r) {t : Fin (K + 1)} (t0 : t ≠ 0)
    (tK : t ≠ Fin.last K) {σ : ℝ} (up : ∀ i, i < t → 0 < σ * det3 u (x (r 0) - x (r (Fin.last K))) (x (r i) - x (r (i + 1))))
    (down : ∀ i, t ≤ i → i ≠ Fin.last K → σ * det3 u (x (r 0) - x (r (Fin.last K))) (x (r i) - x (r (i + 1))) < 0)
    (high : ∀ i, i < t → ⟪u, x (r t)⟫ < ⟪u, x (r i)⟫) (low : ∀ i, t < i → ⟪u, x (r i)⟫ < ⟪u, x (r t)⟫) :
    IsLocallyRupert (univ.image x) := by
  have tv : 0 < t.val := Nat.pos_of_ne_zero fun h => t0 (Fin.ext h)
  have tl : t.val < K := Fin.val_lt_last tK
  have hK : 2 ≤ K := by omega
  have l0 : Fin.last K + 1 = (0 : Fin (K + 1)) := Fin.last_add_one K
  obtain ⟨C, hC⟩ : ∃ C, C = x (r 0) - x (r (Fin.last K)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = x (r t) - x (r (Fin.last K)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ³, q = ⟪C, A⟫ • C - ⟪C, C⟫ • A := ⟨_, rfl⟩
  have alt : ∀ y : ℝ³, ⟪y, C⟫ * ⟪C, A⟫ - ⟪y, A⟫ * ⟪C, C⟫ = ⟪y, q⟫ := fun y => by
    rw [hq, inner_sub_right y (_ • _), real_inner_smul_right, real_inner_smul_right]; ring
  have q0 : 0 < ⟪q, q⟫ := by
    refine real_inner_self_pos.2 fun z => ?_
    have h : det3 C A u ≠ 0 := by
      have h := ThreeCapMotion.sides_independent hK hr hO (Fin.last K) t tK (by rw [l0]; exact t0)
      rwa [l0, ← hC, ← hA] at h
    have C0 : ⟪C, C⟫ ≠ 0 := fun h0 => h (by rw [inner_self_eq_zero.1 h0]; simp [det3])
    have e : det3 C q u = -(⟪C, C⟫ * det3 C A u) := by
      rw [hq]
      generalize ⟪C, C⟫ = a
      generalize ⟪C, A⟫ = b
      simp only [det3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have z0 : det3 C 0 u = 0 := by simp [det3]
    rw [z, z0, eq_comm, neg_eq_zero] at e
    exact (mul_ne_zero C0 h) e
  have cd : ∀ i, Continuous fun v : ℝ³ => σ * det3 v (x (r 0) - x (r (Fin.last K))) (x (r i) - x (r (i + 1))) :=
    fun i => continuous_const.mul (continuous_det _ _)
  have E : ∀ᶠ v in 𝓝 u, ⟪v, q⟫ ≠ 0 → IsLocallyRupert (univ.image x) := by
    have E1 : ∀ᶠ v in 𝓝 u, ∀ i, i < t → 0 < σ * det3 v (x (r 0) - x (r (Fin.last K))) (x (r i) - x (r (i + 1))) :=
      eventually_all.2 fun i => eventually_imp_distrib_left.2 fun h => (cd i).continuousAt.eventually_const_lt (up i h)
    have E2 : ∀ᶠ v in 𝓝 u, ∀ i, t ≤ i → i ≠ Fin.last K → σ * det3 v (x (r 0) - x (r (Fin.last K))) (x (r i) - x (r (i + 1))) < 0 :=
      eventually_all.2 fun i => eventually_imp_distrib_left.2 fun h => eventually_imp_distrib_left.2 fun h' =>
        (cd i).continuousAt.eventually_lt_const (down i h h')
    have E3 : ∀ᶠ v in 𝓝 u, ∀ i, i < t → ⟪v, x (r t)⟫ < ⟪v, x (r i)⟫ :=
      eventually_all.2 fun i => eventually_imp_distrib_left.2 fun h =>
        ContinuousAt.eventually_lt (f := fun v : ℝ³ => ⟪v, x (r t)⟫) (g := fun v : ℝ³ => ⟪v, x (r i)⟫) (by fun_prop)
          (by fun_prop) (high i h)
    have E4 : ∀ᶠ v in 𝓝 u, ∀ i, t < i → ⟪v, x (r i)⟫ < ⟪v, x (r t)⟫ :=
      eventually_all.2 fun i => eventually_imp_distrib_left.2 fun h =>
        ContinuousAt.eventually_lt (f := fun v : ℝ³ => ⟪v, x (r i)⟫) (g := fun v : ℝ³ => ⟪v, x (r t)⟫) (by fun_prop)
          (by fun_prop) (low i h)
    filter_upwards [eventually_outline hK hr hO, E1, E2, E3, E4] with v v1 v2 v3 v4 v5 v6
    exact locally_of_farthest_corner_of_chord hr v1 t0 tK v2 v3 v4 v5 (by rw [← hC, ← hA, alt]; exact v6)
  by_cases h0 : ⟪u, q⟫ = 0
  · have lim : Tendsto (fun m : ℝ => u + m • q) (𝓝[>] 0) (𝓝 u) := by
      have h : Continuous fun m : ℝ => u + m • q := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨m, m1, m0⟩ := ((lim.eventually E).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    refine m1 ?_
    rw [inner_add_left, h0, real_inner_smul_left, zero_add]
    exact (mul_pos m0 q0).ne'
  · exact E.self_of_nhds h0

/-! ### Two parallel sides -/

theorem first_arc {b i j : Fin (K + 1)} (bK : b ≠ Fin.last K) (i0 : i ≠ 0) (ib : i < b) (ij : j = i ∨ j = i + 1) : j ≠ 0 ∧ j ≤ b := by
  have bl := Fin.val_lt_last bK
  have iv : i.val ≠ 0 := fun h => i0 (Fin.ext h)
  have v := val_add_one_of_ne (i := i) fun h => by rw [h, Fin.lt_def, Fin.val_last] at ib; omega
  rw [Fin.lt_def] at ib
  rw [Ne, Fin.ext_iff, Fin.le_def, Fin.val_zero]
  rcases ij with rfl | rfl <;> omega

theorem second_arc {b i j : Fin (K + 1)} (ib : b < i) (ij : j = i ∨ j = i + 1) : j = 0 ∨ b < j := by
  rcases ij with rfl | rfl
  · exact .inr ib
  by_cases iK : i = Fin.last K
  · exact .inl (by rw [iK, Fin.last_add_one])
  · rw [Fin.lt_def] at ib
    exact .inr (by rw [Fin.lt_def, val_add_one_of_ne iK]; omega)

/-- **Two parallel sides, and a gap in height between the two arcs.** The outline has the corners `r 0, …, r K`; the two sides are the side `0`
and the side `b`. Let `u` be a limit of views with this outline, on both sides of the plane of views in which these two sides are parallel.
Suppose that at
`u` the sides of the two arcs between them are not parallel to the side `0` and turn as in a convex polygon (`σ` is the orientation), that the
side `b` is not a point on the screen, and that a level `τ` separates the
corners `r 1, …, r b` (above) from the corners `r (b + 1), …, r K, r 0`.
Then the solid is locally Rupert. (`u` itself need not have this outline.) -/
theorem locally_of_parallel_sides_and_split_arcs (hr : Function.Injective r) {b : Fin (K + 1)} (b0 : b ≠ 0) (bK : b ≠ Fin.last K) {σ τ : ℝ}
    (pos : ∃ᶠ v in 𝓝 u, HasOutline x v r ∧ 0 < det3 v (x (r 1) - x (r 0)) (x (r b) - x (r (b + 1))))
    (neg : ∃ᶠ v in 𝓝 u, HasOutline x v r ∧ det3 v (x (r 1) - x (r 0)) (x (r b) - x (r (b + 1))) < 0)
    (n1 : ∀ i, i ≠ 0 → i < b → 0 < σ * det3 u (x (r 1) - x (r 0)) (x (r i) - x (r (i + 1))))
    (n2 : ∀ i, b < i → σ * det3 u (x (r 1) - x (r 0)) (x (r i) - x (r (i + 1))) < 0)
    (side : cross u (x (r b) - x (r (b + 1))) ≠ 0)
    (high : ∀ i, i ≠ 0 → i ≤ b → τ < ⟪u, x (r i)⟫) (low : ∀ i, i = 0 ∨ b < i → ⟪u, x (r i)⟫ < τ) :
    IsLocallyRupert (univ.image x) := by
  have bv : 0 < b.val := Nat.pos_of_ne_zero fun h => b0 (Fin.ext h)
  have bl : b.val < K := Fin.val_lt_last bK
  have hK : 2 ≤ K := by omega
  have σ0 : σ ≠ 0 := left_ne_zero_of_mul (n2 (Fin.last K) (Fin.lt_def.2 bl)).ne
  obtain ⟨C, hC⟩ : ∃ C, C = x (r 1) - x (r 0) := ⟨_, rfl⟩
  obtain ⟨g, hg'⟩ : ∃ g, g = x (r b) - x (r (b + 1)) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = x (r 0) := ⟨_, rfl⟩
  rw [← hC, ← hg'] at pos neg
  rw [← hC] at n1 n2
  rw [← hg'] at side
  have cD := continuous_det C g
  have hg : det3 u C g = 0 := by
    rcases lt_trichotomy (det3 u C g) 0 with h | h | h
    · obtain ⟨v, hv, h'⟩ := (pos.and_eventually ((cD.tendsto u).eventually (gt_mem_nhds h))).exists
      exact absurd hv.2 h'.not_gt
    · exact h
    · obtain ⟨v, hv, h'⟩ := (neg.and_eventually ((cD.tendsto u).eventually (lt_mem_nhds h))).exists
      exact absurd hv.2 h'.not_gt
  have hC' : cross C g ≠ 0 := fun h => by
    obtain ⟨v, hv⟩ := pos.exists
    rw [det3_eq_inner, h, inner_zero_right] at hv
    exact lt_irrefl _ hv.2
  let B : ℝ³ → ℝ := fun v => ⟪u, C⟫ * ⟪g, v - L⟫ - ⟪u, v - L⟫ * ⟪g, C⟫
  have hB : ¬ (B (x (r (b + 1))) = 0 ∧ B (x (r b)) = 0) := fun ⟨b1, b2⟩ => by
    have e : ⟪u, C⟫ * ⟪g, g⟫ - ⟪u, g⟫ * ⟪g, C⟫ = 0 := by
      have e1 : ⟪g, g⟫ = ⟪g, x (r b) - L⟫ - ⟪g, x (r (b + 1)) - L⟫ := by rw [← inner_sub_right, sub_sub_sub_cancel_right, ← hg']
      have e2 : ⟪u, g⟫ = ⟪u, x (r b) - L⟫ - ⟪u, x (r (b + 1)) - L⟫ := by rw [← inner_sub_right, sub_sub_sub_cancel_right, ← hg']
      rw [e1, e2]; linear_combination b2 - b1
    have h := cross_identity u C g
    rw [e, hg] at h
    have h1 := mul_pos (real_inner_self_pos.2 side) (real_inner_self_pos.2 hC')
    rw [h] at h1
    norm_num at h1
  have sub : ∀ v, ⟪u, v - L⟫ = ⟪u, v⟫ - ⟪u, L⟫ := fun v => inner_sub_right _ _ _
  have ne : (univ.filter fun i : Fin (K + 1) => i ≠ 0 ∧ i ≤ b).Nonempty := ⟨b, mem_filter.2 ⟨mem_univ _, b0, le_rfl⟩⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (univ.filter fun i : Fin (K + 1) => i ≠ 0 ∧ i ≤ b).inf' ne fun i => ⟪u, x (r i) - L⟫ := ⟨_, rfl⟩
  have TN : τ - ⟪u, L⟫ < N := by
    rw [hN, lt_inf'_iff]
    intro i hi
    have := high i (mem_filter.1 hi).2.1 (mem_filter.1 hi).2.2
    rw [sub]; linarith
  have Na : ∀ i, i ≠ 0 → i ≤ b → N ≤ ⟪u, x (r i) - L⟫ := fun i i0 ib => by
    rw [hN]; exact inf'_le (fun i => ⟪u, x (r i) - L⟫) (mem_filter.2 ⟨mem_univ _, i0, ib⟩)
  have lowT : ∀ i, i = 0 ∨ b < i → ⟪u, x (r i) - L⟫ < τ - ⟪u, L⟫ := fun i h => by rw [sub]; linarith [low i h]
  have b1 : b < b + 1 := by rw [Fin.lt_def, val_add_one_of_ne bK]; omega
  obtain ⟨Z, Z1, Z2, Z3, -, hQ⟩ := exists_level (T := τ - ⟪u, L⟫) (a := ⟪u, x (r b) - L⟫) (b := ⟪u, x (r (b + 1)) - L⟫)
    (p := N) (q := N)
    (lowT _ (.inr b1)) (TN.trans_le (Na b b0 le_rfl)) TN TN hB
  obtain ⟨s, hs⟩ : ∃ s, s = (⟪u, x (r b) - L⟫ - Z) * B (x (r (b + 1))) + (Z - ⟪u, x (r (b + 1)) - L⟫) * B (x (r b)) := ⟨_, rfl⟩
  have lowZ : ∀ i, i = 0 ∨ b < i → ⟪u, x (r i) - L⟫ < Z := fun i h => (lowT i h).trans_le Z1
  have highZ : ∀ i, i ≠ 0 → i ≤ b → Z < ⟪u, x (r i) - L⟫ := fun i i0 ib => Z3.trans_le (Na i i0 ib)
  have wZ := lowZ _ (.inr b1)
  obtain ⟨κ, κ0, k1, k2⟩ := exists_factor (a := ⟪u, x (r b) - L⟫ - Z) (b := Z - ⟪u, x (r (b + 1)) - L⟫) (A := s * B (x (r (b + 1))))
    (B := s * B (x (r b))) (by linarith) (by linarith) (by
      have := mul_self_pos.2 hQ
      rw [← hs] at this
      linear_combination this + s * hs)
  have fr : ∃ᶠ v in 𝓝 u, HasOutline x v r ∧ 0 < σ * κ * det3 v C g := by
    rcases (mul_ne_zero σ0 κ0).lt_or_gt with h | h
    · exact neg.mono fun v hv => ⟨hv.1, mul_pos_of_neg_of_neg h hv.2⟩
    · exact pos.mono fun v hv => ⟨hv.1, mul_pos h hv.2⟩
  have all : ∀ᶠ v in 𝓝 u, ∀ i j : Fin (K + 1), i ≠ 0 → j = i ∨ j = i + 1 → 0 < σ * κ * det3 v C g →
      0 < row v C L (-(κ / det3 v C g * Z)) (κ / det3 v C g) s (x (r i) - x (r (i + 1))) (x (r j)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun i0 =>
      eventually_imp_distrib_left.2 fun ij => ?_
    rcases lt_trichotomy i b with ib | ib | ib
    · obtain ⟨j0, jb⟩ := first_arc bK i0 ib ij
      exact near_row hg (mul_pos (n1 i i0 ib) (sub_pos.2 (highZ j j0 jb)))
    · rw [ib, ← hg']
      have key : 0 < κ * (⟪u, x (r j) - L⟫ - Z) + s * (⟪u, C⟫ * ⟪g, x (r j) - L⟫ - ⟪u, x (r j) - L⟫ * ⟪g, C⟫) := by
        rw [ib] at ij
        rcases ij with h | h <;> rw [h]
        · exact k1
        · linear_combination k2
      filter_upwards [near_row_parallel key] with v hv h
      exact hv (right_ne_zero_of_mul h.ne')
    · exact near_row hg (mul_pos_of_neg_of_neg (n2 i ib) (sub_neg.2 (lowZ j (second_arc ib ij))))
  obtain ⟨v, ⟨hO, hv⟩, h⟩ := (fr.and_eventually all).exists
  refine locally_of_side_rows hK hr hO 0 (-(κ / det3 v C g * Z)) (κ / det3 v C g) s fun i i0 j ij => ?_
  rw [zero_add, ← hC, ← hL]
  exact h i j i0 ij hv

/-- **Two sides that are parallel in space.** The outline of the view `u` has the corners `r 0, …, r K`, and the sides `0` and `b` are parallel in
space. The other sides turn as in a convex polygon, and a level `τ` separates the two arcs. The last condition says that the four ends of the two
sides do not lie in one plane in which the direction across these sides on the screen lies. Then the solid is locally Rupert. -/
theorem locally_of_sides_parallel_in_space (hr : Function.Injective r) (hO : HasOutline x u r) {b : Fin (K + 1)} (b0 : b ≠ 0)
    (bK : b ≠ Fin.last K) {σ τ : ℝ} (par : cross (x (r 1) - x (r 0)) (x (r b) - x (r (b + 1))) = 0)
    (n1 : ∀ i, i ≠ 0 → i < b → 0 < σ * det3 u (x (r 1) - x (r 0)) (x (r i) - x (r (i + 1))))
    (n2 : ∀ i, b < i → σ * det3 u (x (r 1) - x (r 0)) (x (r i) - x (r (i + 1))) < 0)
    (off : ⟪u, x (r 1) - x (r 0)⟫ * ⟪x (r b) - x (r (b + 1)), x (r b) - x (r 0)⟫ -
      ⟪u, x (r b) - x (r 0)⟫ * ⟪x (r b) - x (r (b + 1)), x (r 1) - x (r 0)⟫ ≠ 0)
    (high : ∀ i, i ≠ 0 → i ≤ b → τ < ⟪u, x (r i)⟫) (low : ∀ i, i = 0 ∨ b < i → ⟪u, x (r i)⟫ < τ) :
    IsLocallyRupert (univ.image x) := by
  have bv : 0 < b.val := Nat.pos_of_ne_zero fun h => b0 (Fin.ext h)
  have bl : b.val < K := Fin.val_lt_last bK
  have hK : 2 ≤ K := by omega
  obtain ⟨C, hC⟩ : ∃ C, C = x (r 1) - x (r 0) := ⟨_, rfl⟩
  obtain ⟨g, hg'⟩ : ∃ g, g = x (r b) - x (r (b + 1)) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = x (r 0) := ⟨_, rfl⟩
  rw [← hC, ← hg'] at par
  rw [← hC] at n1 n2
  rw [← hC, ← hg', ← hL] at off
  have hg : det3 u C g = 0 := by rw [det3_eq_inner, par, inner_zero_right]
  obtain ⟨B, hB⟩ : ∃ B : ℝ³ → ℝ, B = fun v => ⟪u, C⟫ * ⟪g, v - L⟫ - ⟪u, v - L⟫ * ⟪g, C⟫ := ⟨_, rfl⟩
  have off' : B (x (r b)) ≠ 0 := by rw [hB]; exact off
  have same : B (x (r (b + 1))) = B (x (r b)) := by
    have lag : ⟪u, C⟫ * ⟪g, g⟫ - ⟪u, g⟫ * ⟪g, C⟫ = ⟪cross u g, cross C g⟫ := by
      simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    rw [par, inner_zero_right] at lag
    have e1 : ⟪g, g⟫ = ⟪g, x (r b) - L⟫ - ⟪g, x (r (b + 1)) - L⟫ := by rw [← inner_sub_right, sub_sub_sub_cancel_right, ← hg']
    have e2 : ⟪u, g⟫ = ⟪u, x (r b) - L⟫ - ⟪u, x (r (b + 1)) - L⟫ := by rw [← inner_sub_right, sub_sub_sub_cancel_right, ← hg']
    rw [e1, e2] at lag
    rw [hB]; linear_combination -lag
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = τ - ⟪u, L⟫ := ⟨_, rfl⟩
  have sub : ∀ v, ⟪u, v - L⟫ = ⟪u, v⟫ - ⟪u, L⟫ := fun v => inner_sub_right _ _ _
  have e : ∀ (m : ℝ) (S y : ℝ³), row u C L (-(σ * m * Z)) (σ * m) (B (x (r b))) S y =
      σ * det3 u C S * (⟪u, y - L⟫ - Z) * m + B (x (r b)) * (⟪u, C⟫ * ⟪S, y - L⟫ - ⟪u, y - L⟫ * ⟪S, C⟫) := fun m S y => by
    simp only [row]; ring
  have all : ∀ᶠ m in atTop, ∀ i j : Fin (K + 1), i ≠ 0 → j = i ∨ j = i + 1 →
      0 < row u C L (-(σ * m * Z)) (σ * m) (B (x (r b))) (x (r i) - x (r (i + 1))) (x (r j)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun i0 =>
      eventually_imp_distrib_left.2 fun ij => ?_
    have large : 0 < σ * det3 u C (x (r i) - x (r (i + 1))) * (⟪u, x (r j) - L⟫ - Z) → ∀ᶠ m in atTop,
        0 < row u C L (-(σ * m * Z)) (σ * m) (B (x (r b))) (x (r i) - x (r (i + 1))) (x (r j)) := fun h => by
      filter_upwards [(tendsto_id.const_mul_atTop h).eventually (eventually_gt_atTop (-(B (x (r b)) *
        (⟪u, C⟫ * ⟪x (r i) - x (r (i + 1)), x (r j) - L⟫ - ⟪u, x (r j) - L⟫ * ⟪x (r i) - x (r (i + 1)), C⟫))))] with m hm
      simp only [id] at hm
      rw [e]; linarith
    rcases lt_trichotomy i b with ib | ib | ib
    · obtain ⟨j0, jb⟩ := first_arc bK i0 ib ij
      refine large (mul_pos (n1 i i0 ib) ?_)
      rw [sub, hZ]; linarith [high j j0 jb]
    · refine .of_forall fun m => ?_
      have v : B (x (r j)) = B (x (r b)) := by
        rw [ib] at ij
        rcases ij with h | h <;> rw [h]
        exact same
      have v' : ⟪u, C⟫ * ⟪g, x (r j) - L⟫ - ⟪u, x (r j) - L⟫ * ⟪g, C⟫ = B (x (r b)) := by rw [← v, hB]
      rw [e, ib, ← hg', hg, mul_zero, zero_mul, zero_mul, zero_add, v']
      exact mul_self_pos.2 off'
    · refine large (mul_pos_of_neg_of_neg (n2 i ib) ?_)
      rw [sub, hZ]; linarith [low j (second_arc ib ij)]
  obtain ⟨m, h⟩ := all.exists
  refine locally_of_side_rows hK hr hO 0 (-(σ * m * Z)) (σ * m) (B (x (r b))) fun i i0 j ij => ?_
  rw [zero_add, ← hC, ← hL]
  exact h i j i0 ij

/-- The statement below, with the first arc above. -/
theorem parallel_sides_view_of_high (hr : Function.Injective r) (hO : HasOutline x u r) {b : Fin (K + 1)} (b0 : b ≠ 0)
    (bK : b ≠ Fin.last K) {σ τ : ℝ} (par : det3 u (x (r 1) - x (r 0)) (x (r b) - x (r (b + 1))) = 0)
    (off : cross (x (r 1) - x (r 0)) (x (r b) - x (r (b + 1))) ≠ 0 ∨
      ⟪u, x (r 1) - x (r 0)⟫ * ⟪x (r b) - x (r (b + 1)), x (r b) - x (r 0)⟫ -
        ⟪u, x (r b) - x (r 0)⟫ * ⟪x (r b) - x (r (b + 1)), x (r 1) - x (r 0)⟫ ≠ 0)
    (n1 : ∀ i, i ≠ 0 → i < b → 0 < σ * det3 u (x (r 1) - x (r 0)) (x (r i) - x (r (i + 1))))
    (n2 : ∀ i, b < i → σ * det3 u (x (r 1) - x (r 0)) (x (r i) - x (r (i + 1))) < 0)
    (high : ∀ i, i ≠ 0 → i ≤ b → τ < ⟪u, x (r i)⟫) (low : ∀ i, i = 0 ∨ b < i → ⟪u, x (r i)⟫ < τ) :
    IsLocallyRupert (univ.image x) := by
  by_cases q0 : cross (x (r 1) - x (r 0)) (x (r b) - x (r (b + 1))) = 0
  · exact locally_of_sides_parallel_in_space hr hO b0 bK q0 n1 n2 (off.resolve_left (not_not_intro q0)) high low
  have bv : 0 < b.val := Nat.pos_of_ne_zero fun h => b0 (Fin.ext h)
  have bl : b.val < K := Fin.val_lt_last bK
  have hK : 2 ≤ K := by omega
  have side : cross u (x (r b) - x (r (b + 1))) ≠ 0 := fun h => by
    have v := val_add_one_of_ne bK
    refine ThreeCapMotion.sides_independent hK hr hO b 0 b0.symm (by rw [Ne, Fin.ext_iff, v, Fin.val_zero]; omega) ?_
    have e : det3 (x (r (b + 1)) - x (r b)) (x (r 0) - x (r b)) u =
        -⟪cross u (x (r b) - x (r (b + 1))), x (r 0) - x (r b)⟫ := by
      simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]
      ring
    rw [e, h, inner_zero_left, neg_zero]
  obtain ⟨q, hq⟩ : ∃ q, q = cross (x (r 1) - x (r 0)) (x (r b) - x (r (b + 1))) := ⟨_, rfl⟩
  have val : ∀ m : ℝ, det3 (u + m • q) (x (r 1) - x (r 0)) (x (r b) - x (r (b + 1))) = m * ⟪q, q⟫ := fun m => by
    have h : ⟪u, q⟫ = 0 := by rw [hq, ← det3_eq_inner]; exact par
    rw [det3_eq_inner, ← hq, inner_add_left, h, real_inner_smul_left, zero_add]
  have qq : 0 < ⟪q, q⟫ := by rw [hq]; exact real_inner_self_pos.2 q0
  have near : ∀ c : ℝ, Tendsto (fun m : ℝ => u + (c * m) • q) (𝓝[>] 0) (𝓝 u) := fun c => by
    have h : Continuous fun m : ℝ => u + (c * m) • q := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have O := eventually_outline hK hr hO
  have p : ∀ᶠ m : ℝ in 𝓝[>] 0, 0 < m := self_mem_nhdsWithin
  refine locally_of_parallel_sides_and_split_arcs hr b0 bK ((near 1).frequently (Eventually.frequently ?_))
    ((near (-1)).frequently (Eventually.frequently ?_)) n1 n2 side high low
  · filter_upwards [(near 1).eventually O, p] with m h m0
    refine ⟨h, ?_⟩
    rw [val, one_mul]; exact mul_pos m0 qq
  · filter_upwards [(near (-1)).eventually O, p] with m h m0
    refine ⟨h, ?_⟩
    rw [val, neg_one_mul]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos m0) qq

/-- **A view with two parallel sides, and a gap in height between the two arcs.** The outline of the view `u` has the corners `r 0, …, r K`, and the
sides `0` and `b` are parallel on the screen (`par`). The other sides turn as in a convex polygon, and the corners `r 1, …, r b` are all higher,
or all lower, than the corners `r (b + 1), …, r K, r 0`. The only excluded case is that the two sides are parallel in space and lie in one plane
in which the direction across them on the screen lies (`off`). Then the solid is locally Rupert. -/
theorem locally_at_a_view_with_parallel_sides (hr : Function.Injective r) (hO : HasOutline x u r) {b : Fin (K + 1)} (b0 : b ≠ 0)
    (bK : b ≠ Fin.last K) {σ τ : ℝ} (par : det3 u (x (r 1) - x (r 0)) (x (r b) - x (r (b + 1))) = 0)
    (off : cross (x (r 1) - x (r 0)) (x (r b) - x (r (b + 1))) ≠ 0 ∨
      ⟪u, x (r 1) - x (r 0)⟫ * ⟪x (r b) - x (r (b + 1)), x (r b) - x (r 0)⟫ -
        ⟪u, x (r b) - x (r 0)⟫ * ⟪x (r b) - x (r (b + 1)), x (r 1) - x (r 0)⟫ ≠ 0)
    (n1 : ∀ i, i ≠ 0 → i < b → 0 < σ * det3 u (x (r 1) - x (r 0)) (x (r i) - x (r (i + 1))))
    (n2 : ∀ i, b < i → σ * det3 u (x (r 1) - x (r 0)) (x (r i) - x (r (i + 1))) < 0)
    (heights : ((∀ i, i ≠ 0 → i ≤ b → τ < ⟪u, x (r i)⟫) ∧ ∀ i, i = 0 ∨ b < i → ⟪u, x (r i)⟫ < τ) ∨
      ((∀ i, i ≠ 0 → i ≤ b → ⟪u, x (r i)⟫ < τ) ∧ ∀ i, i = 0 ∨ b < i → τ < ⟪u, x (r i)⟫)) :
    IsLocallyRupert (univ.image x) := by
  rcases heights with ⟨high, low⟩ | ⟨low, high⟩
  · exact parallel_sides_view_of_high hr hO b0 bK par off n1 n2 high low
  have nu : ∀ y : ℝ³, ⟪-u, y⟫ = -⟪u, y⟫ := fun y => inner_neg_left _ _
  have nd : ∀ a c : ℝ³, det3 (-u) a c = -det3 u a c := fun a c => by simp only [det3, PiLp.neg_apply]; ring
  have flip : ∀ a c : ℝ³, -σ * det3 (-u) a c = σ * det3 u a c := fun a c => by rw [nd]; ring
  refine parallel_sides_view_of_high (u := -u) (σ := -σ) (τ := -τ) hr
    ⟨neg_ne_zero.2 hO.1, fun i => ?_⟩ b0 bK (by rw [nd, par, neg_zero]) (off.imp_right fun h e => h ?_)
    (fun i i0 ib => by rw [flip]; exact n1 i i0 ib)
    (fun i ib => by rw [flip]; exact n2 i ib) (fun i i0 ib => by rw [nu]; exact neg_lt_neg (low i i0 ib))
    (fun i h => by rw [nu]; exact neg_lt_neg (high i h))
  · obtain ⟨m, m1, m2, m3⟩ := hO.2 i
    exact ⟨m, by rw [inner_neg_right, m1, neg_zero], m2, m3⟩
  · rw [nu, nu] at e
    linear_combination -e

/-! ### Examples with numbers -/

/-- A pentagon: the corner `r 3` is the farthest from the side with the ends `r 4` and `r 0`. The direction of view is the third axis. -/
example : IsLocallyRupert (univ.image ![!₂[(0 : ℝ), 0, 2], !₂[-1, 1, 2], !₂[-1, 2, 2], !₂[0, 4, 1], !₂[3, 0, 0]]) := by
  refine locally_of_farthest_corner (r := id) (u := !₂[0, 0, 1]) (t := 3) (σ := 1) Function.injective_id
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

/-- A pentagon with the parallel sides `0` and `2`: the corners `r 1, r 2` are higher than `r 3, r 4, r 0`. -/
example : IsLocallyRupert (univ.image ![!₂[(0 : ℝ), 0, 0], !₂[2, 0, 2], !₂[2, 2, 3], !₂[0, 2, 1], !₂[-1, 1, 0]]) := by
  refine locally_at_a_view_with_parallel_sides (r := id) (u := !₂[0, 0, 1]) (b := 2) (σ := -1) (τ := 3 / 2) Function.injective_id
    (EdgeRow.outline_of_sign (σ := 1) (fun h => by simpa using congrArg (fun v : ℝ³ => v 2) h) fun i j => ?_) (by decide) (by decide)
    (by norm_num [det3, Matrix.cons_val]) (.inr ?_) (fun i => ?_) (fun i => ?_) (.inl ⟨fun i => ?_, fun i => ?_⟩)
  · fin_cases i <;> fin_cases j <;> intro h1 h2 <;> first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | (norm_num [LeverPentagon.S, det3, Matrix.cons_val_succ, Matrix.cons_val])
  · norm_num [PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val]
  · fin_cases i <;> intro h1 h2 <;> first
      | exact absurd h1 (by decide)
      | exact absurd h2 (by decide)
      | (norm_num [det3, Matrix.cons_val])
  · fin_cases i <;> intro h <;> first
      | exact absurd h (by decide)
      | (norm_num [det3, Matrix.cons_val])
  · fin_cases i <;> intro h1 h2 <;> first
      | exact absurd rfl h1
      | exact absurd h2 (by decide)
      | (norm_num [PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val])
  · fin_cases i <;> intro h <;> first
      | exact absurd h (by decide)
      | (norm_num [PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val])

end MinimalityExtra.OutlineSeparation

namespace MinimalityExtra

theorem farthestCornerAtSeparatingHeightLocally : FarthestCornerAtSeparatingHeightLocally :=
  fun _ _ _ _ _ hr hO _ t0 tK _ up down high low => OutlineSeparation.locally_of_farthest_corner hr hO t0 tK up down high low

theorem parallelSidesAndArcsApartLocally : ParallelSidesAndArcsApartLocally :=
  fun _ _ _ _ _ hr hO _ b0 bK _ _ par off n1 n2 heights =>
    OutlineSeparation.locally_at_a_view_with_parallel_sides hr hO b0 bK par off n1 n2 heights

end MinimalityExtra
