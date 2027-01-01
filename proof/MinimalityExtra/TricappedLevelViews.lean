module

public import MinimalityExtra.TricappedSweepViews
public import MinimalityExtra.TricappedInequalities.Statements1

/-!
# Two views with two corners of the base at the same level

The solid is that of `TricappedWithCapsInOtherOrderLocally`: a tetrahedron `0123` with the caps `4`, `5`, `6`
on the faces `012`, `023`, `013`. The hub is `0`, and `l`, `m`, `w` are the edges from the hub to `1`, `2`, `3`.
The numbers of the caps are written as
`(d₁, b₁₂, b₁₃) = (d, a d, b d)`, `(d₂, b₂₁, b₂₃) = (e, e / u, c e)`, `d₃ = f`. The numbers `b₃₁`, `b₃₂` are not used.

The view `viewAt x t z = -l + t m + z w` is *level* if `1` and `2` have the same height in it.

* `isLocallyRupert_of_first_level_view`: a level view with `t = u`, the hub below `6` below `1` and `2`.
* `isLocallyRupert_of_second_level_view`: a level view with `t = a`, with `5` higher than `1` and `2`.
* `..._of_products`: the same two statements with the level view written in terms of scalar products.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront
open Minimality.TricappedSweep

namespace Minimality.LevelCornerViews

variable {x : Fin 7 → ℝ³} {a b c d e f b31 b32 u z t : ℝ}

/-- The view `-l + t m + z w`. -/
noncomputable def viewAt (x : Fin 7 → ℝ³) (t z : ℝ) : ℝ³ := -(x 1 - x 0) + t • (x 2 - x 0) + z • (x 3 - x 0)

theorem inner_viewAt (y : ℝ³) (x : Fin 7 → ℝ³) (t z : ℝ) :
    ⟪y, viewAt x t z⟫ = -⟪y, x 1 - x 0⟫ + t * ⟪y, x 2 - x 0⟫ + z * ⟪y, x 3 - x 0⟫ := by
  simp only [viewAt, inner_add_right, inner_neg_right, real_inner_smul_right]

/-- A strict inequality that holds at `0` holds for small positive `s`. -/
theorem near {g : ℝ → ℝ} (hg : Continuous g) (h : 0 < g 0) : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < g s :=
  nhdsWithin_le_nhds (hg.continuousAt.eventually_const_lt h)

theorem near_lt {g k : ℝ → ℝ} (hg : Continuous g) (hk : Continuous k) (h : g 0 < k 0) : ∀ᶠ s in 𝓝[>] (0 : ℝ), g s < k s := by
  filter_upwards [near (g := fun s => k s - g s) (hk.sub hg) (sub_pos.2 h)] with s hs using sub_pos.1 hs

theorem continuous_height (y : ℝ³) {k n : ℝ → ℝ} (hk : Continuous k) (hn : Continuous n) :
    Continuous fun s => ⟪y, viewAt x (k s) (n s)⟫ := by
  simp only [inner_viewAt]; fun_prop

/-- The corners `1` and `2`: after a small move of the level view, `1` is lower than `2`. -/
theorem lower {t z δ : ℝ} (level : ⟪x 1 - x 2, viewAt x t z⟫ = 0) (halpha : 0 < ⟪x 3 - x 0, x 1 - x 2⟫) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ⟪x 1, viewAt x (t + δ * s ^ 2) (z - s)⟫ < ⟪x 2, viewAt x (t + δ * s ^ 2) (z - s)⟫ := by
  have key : ∀ s, ⟪x 1 - x 2, viewAt x (t + δ * s ^ 2) (z - s)⟫
      = -(s * (⟪x 3 - x 0, x 1 - x 2⟫ - δ * s * ⟪x 1 - x 2, x 2 - x 0⟫)) := fun s => by
    rw [inner_viewAt] at level ⊢
    rw [real_inner_comm (x 1 - x 2) (x 3 - x 0)]
    linear_combination level
  have h := near (g := fun s => ⟪x 3 - x 0, x 1 - x 2⟫ - δ * s * ⟪x 1 - x 2, x 2 - x 0⟫) (by fun_prop) (by simpa using halpha)
  filter_upwards [h, self_mem_nhdsWithin] with s hs (s0 : 0 < s)
  have := mul_pos s0 hs
  have k := key s
  rw [inner_sub_left] at k
  linarith

/-- The face `036` is visible if this number is positive. -/
theorem front036 {d' : Fin 7 → ℝ} {b' : Fin 7 → Fin 7 → ℝ} {E F G v : ℝ³} (hS : Solid x) (Fr : Frame x d' b' E F G) {y1 y2 : ℝ}
    (cE : ⟪E, v⟫ = -y1) (cF : ⟪F, v⟫ = -y2) (h : 0 < d' 2 * y1 + b' 2 1 * y2) : Front x {0, 3, 6} v := by
  refine front_of (hS _ (by decide)) (fun m hm => ?_) h
  obtain ⟨K, K0, k⟩ := Fr.signs.2.2.2.1 m hm
  exact ⟨K, K0, by rw [k v, cE, cF, neg_neg, neg_neg]⟩

theorem view_ne {d' : Fin 7 → ℝ} {b' : Fin 7 → Fin 7 → ℝ} {E F G v : ℝ³} (_Fr : Frame x d' b' E F G) (cE : ⟪E, v⟫ = -1) : v ≠ 0 := by
  rintro rfl
  simp at cE

theorem coords_viewAt {d' : Fin 7 → ℝ} {b' : Fin 7 → Fin 7 → ℝ} {E F G : ℝ³} (Fr : Frame x d' b' E F G) (t z : ℝ) :
    ⟪E, viewAt x t z⟫ = -1 ∧ ⟪F, viewAt x t z⟫ = - -t ∧ ⟪G, viewAt x t z⟫ = - -z := by
  simp only [inner_viewAt, Fr.e1, Fr.e2, Fr.e3, Fr.f1, Fr.f2, Fr.f3, Fr.g1, Fr.g2, Fr.g3]
  refine ⟨by ring, by ring, by ring⟩

/-! ### The first level view -/

/-- **The first level view.** Look along `-l + u m + z w`, where `z > b` and `z > 1 - u + u / e`, and suppose that
`1` and `2` have the same height, `6` is lower than them, and the hub is lower than `6`. Suppose also that the
edge `l - m` goes up in the direction of `w`. Then the solid is locally Rupert.

Why: If we lower `z` a little and then lower the coefficient of `m` by much less, then `0`, `1`, `3`, `4`
are hidden or visible as needed, the outline is the pentagon `0, 5, 2, 1, 6`, and its heights have only one
maximum, at `2` or `5`. -/
theorem isLocallyRupert_of_first_level_view (hS : Solid x)
    (c1 : IsCapWithNumbers x 1 2 3 5 d (a * d) (b * d)) (c2 : IsCapWithNumbers x 2 1 3 6 e (e / u) (c * e))
    (c3 : IsCapWithNumbers x 3 1 2 4 f b31 b32)
    (hu1 : u < 1) (hua : u < a) (hf : f ≤ 1)
    (level : ⟪x 1 - x 2, viewAt x u z⟫ = 0) (halpha : 0 < ⟪x 3 - x 0, x 1 - x 2⟫)
    (hzb : b < z) (hze : 1 - u + u / e < z)
    (h06 : ⟪x 0, viewAt x u z⟫ < ⟪x 6, viewAt x u z⟫) (h62 : ⟪x 6, viewAt x u z⟫ < ⟪x 2, viewAt x u z⟫) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨d', b', E, F, G, Fr⟩ := exists_frame hS
  obtain ⟨d1, b1, b2⟩ := Minimality.NextToAHubEdge.numbers Fr.T c1
  obtain ⟨d2, b3, b4⟩ := Minimality.NextToAHubEdge.numbers Fr.T.rot.swap c2
  obtain ⟨d3, -, -⟩ := Minimality.NextToAHubEdge.numbers Fr.T.rot c3
  have d0 : 0 < d := d1 ▸ Fr.T.ci.d0
  have e0 : 0 < e := d2 ▸ Fr.T.cj.d0
  have f0 : 0 < f := d3 ▸ Fr.T.ck.d0
  have u0 : 0 < u := by
    have : 0 < e / u := b3 ▸ Fr.T.cj.b0
    exact (div_pos_iff_of_pos_left e0).1 this
  have c0 : 0 < c := pos_of_mul_pos_left (b4 ▸ Fr.T.cj.b1 : 0 < c * e) e0.le
  have z0 : 0 < z := by have := div_pos u0 e0; linarith
  have ev2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < z - s - b := near (g := fun s => z - s - b) (by fun_prop) (by simpa using hzb)
  have ev3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < z - s - (1 - u + u / e) :=
    near (g := fun s => z - s - (1 - u + u / e)) (by fun_prop) (by simpa using hze)
  have ev4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < u - s ^ 2 := near (g := fun s => u - s ^ 2) (by fun_prop) (by simpa using u0)
  have ev5 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < a - u + s ^ 2 := near (g := fun s => a - u + s ^ 2) (by fun_prop) (by simpa using hua)
  have ev6 := lower (δ := -1) level halpha
  have ev7 := near_lt (continuous_height (x := x) (x 0) (k := fun s => u + -1 * s ^ 2) (n := fun s => z - s) (by fun_prop) (by fun_prop))
    (continuous_height (x := x) (x 6) (k := fun s => u + -1 * s ^ 2) (n := fun s => z - s) (by fun_prop) (by fun_prop)) (by simpa using h06)
  have ev8 := near_lt (continuous_height (x := x) (x 6) (k := fun s => u + -1 * s ^ 2) (n := fun s => z - s) (by fun_prop) (by fun_prop))
    (continuous_height (x := x) (x 1) (k := fun s => u + -1 * s ^ 2) (n := fun s => z - s) (by fun_prop) (by fun_prop)) (by
      have e1 : ⟪x 1, viewAt x u z⟫ = ⟪x 2, viewAt x u z⟫ := by
        rw [inner_sub_left] at level; linarith
      simpa [e1] using h62)
  have ev9 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < e * (z - s - (1 - u)) - u + s ^ 2 * (1 - e) :=
    near (g := fun s => e * (z - s - (1 - u)) - u + s ^ 2 * (1 - e)) (by fun_prop) (by
      have h1 : u / e < z - (1 - u) := by linarith
      rw [div_lt_iff₀ e0] at h1
      norm_num; linarith)
  have ev10 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < z - s + (u - s ^ 2) - 1 :=
    near (g := fun s => z - s + (u - s ^ 2) - 1) (by fun_prop) (by
      have := div_pos u0 e0
      norm_num; linarith)
  obtain ⟨s, s2, s3, s4, s5, s6, s7, s8, s9, s10, s0⟩ := (ev2.and (ev3.and (ev4.and (ev5.and (ev6.and (ev7.and
    (ev8.and (ev9.and (ev10.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))))))))))).exists
  replace s0 : 0 < s := s0
  have s20 : 0 < s ^ 2 := pow_pos s0 2
  obtain ⟨t, ht⟩ : ∃ t, t = u + -1 * s ^ 2 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = z - s := ⟨_, rfl⟩
  rw [← ht, ← hn] at s6 s7 s8
  have t0 : 0 < t := by linarith
  have n0 : 0 < n := by linarith
  obtain ⟨cE, cF, cG⟩ := coords_viewAt Fr t n
  have H := faces_at (u := viewAt x t n) (y1 := 1) (y2 := -t) (y3 := -n) hS Fr cE cF cG
  have hf1 : 0 ≤ 1 - f := by linarith
  have m0 : 0 < n + t - 1 := by rw [ht, hn]; linarith
  have f123 : Front x {1, 2, 3} (viewAt x t n) := H.f123 (by linarith)
  have b016 : Back x {0, 1, 6} (viewAt x t n) := H.n016 (by
    rw [← d2, ← b4]
    have := mul_pos e0 n0
    have := mul_pos (mul_pos c0 e0) t0
    linarith)
  have b025 : Back x {0, 2, 5} (viewAt x t n) := H.n025 (by
    rw [← d1, ← b2]
    have := mul_pos d0 (show 0 < n - b by linarith)
    linarith)
  have f035 : Front x {0, 3, 5} (viewAt x t n) := H.p035 (by
    rw [← d1, ← b1]
    have := mul_pos d0 (show 0 < a - t by linarith)
    linarith)
  have f036 : Front x {0, 3, 6} (viewAt x t n) := front036 hS Fr cE cF (by
    rw [← d2, ← b3]
    have e1 : e * 1 + e / u * -t = e / u * s ^ 2 := by rw [ht]; field_simp; ring
    rw [e1]; exact mul_pos (div_pos e0 u0) s20)
  have b124 : Back x {1, 2, 4} (viewAt x t n) := H.n124 (by
    rw [← d3]
    have := mul_nonneg hf1 n0.le
    have := mul_pos f0 (show 0 < 1 - t by linarith)
    linarith)
  have f136 : Front x {1, 3, 6} (viewAt x t n) := H.p136 (by
    rw [← d2]
    have e3 : -t - e * (1 + -t + -n) = e * (n - (1 - u)) - u + s ^ 2 * (1 - e) := by rw [ht]; ring
    rw [e3, hn]; exact s9)
  have f235 : Front x {2, 3, 5} (viewAt x t n) := H.p235 (by
    rw [← d1]
    have := mul_pos d0 m0
    linarith)
  refine unimodal (x := x) (k := 4) (by norm_num) (l := ![0, 5, 2, 1, 6]) (by decide) (view_ne Fr cE) (fun i => ?_) 1 (fun i h1 h2 => ?_)
  · fin_cases i
    · exact edge f035 b025 0 5
    · exact edge f235 b025 5 2
    · exact edge f123 b124 2 1
    · exact edge f136 b016 1 6
    · exact edge f036 b016 6 0
  · fin_cases i
    · exact Or.inl s7
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact Or.inl s6
    · exact Or.inl s8

/-! ### The second level view -/

/-- **The second level view.** Look along `-l + a m + z w`, where `z > b` and `z > 1 - a`, and suppose that `1`
and `2` have the same height and that `5` is higher. Suppose also that the edge `l - m` goes up in the direction
of `w`, and that not both `a = 1` and `f = 1`. Then the solid is locally Rupert.

Why: If we lower `z` a little and then raise the coefficient of `m` by much less, then the outline is the
pentagon `1, 2, 5, 3, 6` if `e (z - 1 + a) > a`, and the quadrilateral `1, 2, 5, 3` otherwise. In both cases
the heights have only one maximum. In the pentagon, `6` is lower than `3`, since `u ≤ a`. -/
theorem isLocallyRupert_of_second_level_view (hS : Solid x)
    (c1 : IsCapWithNumbers x 1 2 3 5 d (a * d) (b * d)) (c2 : IsCapWithNumbers x 2 1 3 6 e (e / u) (c * e))
    (c3 : IsCapWithNumbers x 3 1 2 4 f b31 b32)
    (hua : u < a) (ha : a ≤ 1) (hf : f ≤ 1) (haf : a < 1 ∨ f < 1)
    (level : ⟪x 1 - x 2, viewAt x a z⟫ = 0) (halpha : 0 < ⟪x 3 - x 0, x 1 - x 2⟫)
    (hzb : b < z) (hza : 1 - a < z) (h25 : ⟪x 2, viewAt x a z⟫ < ⟪x 5, viewAt x a z⟫) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨d', b', E, F, G, Fr⟩ := exists_frame hS
  obtain ⟨d1, b1, b2⟩ := Minimality.NextToAHubEdge.numbers Fr.T c1
  obtain ⟨d2, b3, b4⟩ := Minimality.NextToAHubEdge.numbers Fr.T.rot.swap c2
  obtain ⟨d3, -, -⟩ := Minimality.NextToAHubEdge.numbers Fr.T.rot c3
  have d0 : 0 < d := d1 ▸ Fr.T.ci.d0
  have e0 : 0 < e := d2 ▸ Fr.T.cj.d0
  have f0 : 0 < f := d3 ▸ Fr.T.ck.d0
  have u0 : 0 < u := by
    have : 0 < e / u := b3 ▸ Fr.T.cj.b0
    exact (div_pos_iff_of_pos_left e0).1 this
  have c0 : 0 < c := pos_of_mul_pos_left (b4 ▸ Fr.T.cj.b1 : 0 < c * e) e0.le
  have b0 : 0 < b := pos_of_mul_pos_left (b2 ▸ Fr.T.ci.b1 : 0 < b * d) d0.le
  have z0 : 0 < z := b0.trans hzb
  have a0 : 0 < a := u0.trans hua
  have F0 : 0 < 1 + a * d + b * d - d := by
    have h := Fr.T.ci.D0
    simp only [D] at h
    rw [← d1, ← b1, ← b2] at h; linarith
  have E0 : 0 < 1 + e / u + c * e - e := by
    have h := Fr.T.cj.D0
    simp only [D] at h
    rw [← d2, ← b3, ← b4] at h; linarith
  have afront : 0 < z * (1 - f) + f * (1 - a) := by
    rcases haf with h | h
    · have := mul_nonneg z0.le (sub_nonneg.2 hf)
      have := mul_pos f0 (sub_pos.2 h)
      linarith
    · have := mul_pos z0 (sub_pos.2 h)
      have := mul_nonneg f0.le (sub_nonneg.2 ha)
      linarith
  have ev2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < z - s - b := near (g := fun s => z - s - b) (by fun_prop) (by simpa using hzb)
  have ev3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < z - s + (a + s ^ 2) - 1 := near (g := fun s => z - s + (a + s ^ 2) - 1) (by fun_prop) (by norm_num; linarith)
  have ev4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < (z - s) * (1 - f) + f * (1 - (a + s ^ 2)) :=
    near (g := fun s => (z - s) * (1 - f) + f * (1 - (a + s ^ 2))) (by fun_prop) (by simpa using afront)
  have ev6 := lower (δ := 1) level halpha
  have ev7 := near_lt (continuous_height (x := x) (x 2) (k := fun s => a + 1 * s ^ 2) (n := fun s => z - s) (by fun_prop) (by fun_prop))
    (continuous_height (x := x) (x 5) (k := fun s => a + 1 * s ^ 2) (n := fun s => z - s) (by fun_prop) (by fun_prop)) (by simpa using h25)
  have faces : ∀ᶠ s in 𝓝[>] (0 : ℝ), Front x {1, 2, 3} (viewAt x (a + 1 * s ^ 2) (z - s)) ∧
      Back x {1, 2, 4} (viewAt x (a + 1 * s ^ 2) (z - s)) ∧ Back x {0, 1, 6} (viewAt x (a + 1 * s ^ 2) (z - s)) ∧
      Back x {0, 2, 5} (viewAt x (a + 1 * s ^ 2) (z - s)) ∧ Front x {2, 3, 5} (viewAt x (a + 1 * s ^ 2) (z - s)) ∧
      Back x {0, 3, 5} (viewAt x (a + 1 * s ^ 2) (z - s)) ∧ Back x {0, 3, 6} (viewAt x (a + 1 * s ^ 2) (z - s)) ∧
      (e * (z - s + (a + 1 * s ^ 2) - 1) - (a + 1 * s ^ 2) < 0 → Back x {1, 3, 6} (viewAt x (a + 1 * s ^ 2) (z - s))) ∧
      (0 < e * (z - s + (a + 1 * s ^ 2) - 1) - (a + 1 * s ^ 2) → Front x {1, 3, 6} (viewAt x (a + 1 * s ^ 2) (z - s))) := by
    filter_upwards [ev2, ev3, ev4, self_mem_nhdsWithin] with s s2 s3 s4 (s0 : 0 < s)
    have s20 : 0 < s ^ 2 := pow_pos s0 2
    obtain ⟨t, ht⟩ : ∃ t, t = a + 1 * s ^ 2 := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n, n = z - s := ⟨_, rfl⟩
    rw [← ht, ← hn]
    have t0 : 0 < t := by linarith
    have n0 : 0 < n := by linarith
    have m0 : 0 < n + t - 1 := by linarith
    have s4' : 0 < n * (1 - f) + f * (1 - t) := by
      have e1 : t = a + s ^ 2 := by rw [ht]; ring
      rw [e1, hn]; exact s4
    obtain ⟨cE, cF, cG⟩ := coords_viewAt Fr t n
    have H := faces_at (u := viewAt x t n) (y1 := 1) (y2 := -t) (y3 := -n) hS Fr cE cF cG
    refine ⟨H.f123 (by linarith), H.n124 ?_, H.n016 ?_, H.n025 ?_, H.p235 ?_, H.n035 ?_, ?_, fun h => H.n136 ?_, fun h => H.p136 ?_⟩
    · rw [← d3]; linarith
    · rw [← d2, ← b4]
      have := mul_pos e0 n0
      have := mul_pos (mul_pos c0 e0) t0
      linarith
    · rw [← d1, ← b2]
      have := mul_pos d0 (show 0 < n - b by linarith)
      linarith
    · rw [← d1]
      have := mul_pos d0 m0
      linarith
    · rw [← d1, ← b1]
      have := mul_pos d0 (show 0 < t - a by linarith)
      linarith
    · have Hs := Fr.signs.2.2.2.1
      refine back_of (hS _ (by decide)) (fun m hm => ?_) (show d' 2 * 1 + b' 2 1 * -t < 0 from ?_)
      · obtain ⟨K, K0, k⟩ := Hs m hm
        exact ⟨K, K0, by rw [k, cE, cF, neg_neg, neg_neg]⟩
      · rw [← d2, ← b3]
        have e1 : e * 1 + e / u * -t = -(e / u * (t - u)) := by field_simp; ring
        have := mul_pos (div_pos e0 u0) (show 0 < t - u by linarith)
        linarith
    · rw [← d2]; linarith
    · rw [← d2]; linarith
  by_cases hmu : a < e * (z + a - 1)
  · -- the pentagon
    have z1 : 0 < z + a - 1 := by linarith
    have key : ⟪x 6, viewAt x a z⟫ < ⟪x 3, viewAt x a z⟫ := by
      have E6 : x 0 + (e / u) • x 1 + (c * e) • x 3 = e • x 2 + (1 + e / u + c * e - e) • x 6 := c2
      have E5 : x 0 + (a * d) • x 2 + (b * d) • x 3 = d • x 1 + (1 + a * d + b * d - d) • x 5 := c1
      obtain ⟨V, hV⟩ : ∃ V, V = viewAt x a z := ⟨_, rfl⟩
      rw [← hV] at level h25 ⊢
      have l12 : ⟪x 1, V⟫ = ⟪x 2, V⟫ := by rw [inner_sub_left] at level; linarith
      have k6 := congrArg (fun y => ⟪y, V⟫) E6
      have k5 := congrArg (fun y => ⟪y, V⟫) E5
      simp only [inner_add_left, real_inner_smul_left] at k6 k5
      have VV : 0 < ⟪V, V⟫ := by
        refine real_inner_self_pos.2 ?_
        rw [hV]; exact view_ne Fr (coords_viewAt Fr a z).1
      have eVV : ⟪V, V⟫ = -(⟪x 1, V⟫ - ⟪x 0, V⟫) + a * (⟪x 2, V⟫ - ⟪x 0, V⟫) + z * (⟪x 3, V⟫ - ⟪x 0, V⟫) := by
        have h := inner_viewAt V x a z
        rw [← hV] at h
        rw [h]; simp only [inner_sub_right, real_inner_comm V]
      obtain ⟨y0, hy⟩ : ∃ y0, y0 = ⟪x 3, V⟫ - ⟪x 2, V⟫ := ⟨_, rfl⟩
      obtain ⟨w0, hw⟩ : ∃ w0, w0 = ⟪x 3, V⟫ - ⟪x 0, V⟫ := ⟨_, rfl⟩
      have Dy : w0 < (1 + b * d) * y0 := by
        have h := mul_pos F0 (sub_pos.2 h25)
        have e1 : (1 + a * d + b * d - d) * (⟪x 5, V⟫ - ⟪x 2, V⟫) = (1 + b * d) * y0 - w0 := by
          rw [hy, hw]; rw [l12] at k5; linear_combination (-1 : ℝ) * k5
        linarith
      have eVV' : ⟪V, V⟫ = (z + a - 1) * w0 + (1 - a) * y0 := by
        rw [eVV, hy, hw, l12]; ring
      have ypos : 0 < y0 := by
        by_contra hy0
        have h1 : y0 ≤ 0 := not_lt.1 hy0
        have h2 : w0 < 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 + b * d by have := mul_pos b0 d0; linarith) h1
          linarith
        have := mul_neg_of_pos_of_neg z1 h2
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ha) h1
        linarith
      have gh : 1 - a ≤ (e / u - e) * (z + a - 1) := by
        have h1 : a * (1 - u) ≤ e * (z + a - 1) * (1 - u) := mul_le_mul_of_nonneg_right hmu.le (by linarith)
        have h2 : u * (1 - a) ≤ e * (z + a - 1) * (1 - u) := by linarith
        have e1 : (e / u - e) * (z + a - 1) = e * (z + a - 1) * (1 - u) / u := by field_simp
        rw [e1, le_div_iff₀ u0]; linarith
      have goal : 0 < w0 + (e / u - e) * y0 := by
        have h1 : 0 < (z + a - 1) * (w0 + (e / u - e) * y0) := by
          have := mul_le_mul_of_nonneg_right gh ypos.le
          linarith
        exact pos_of_mul_pos_right h1 z1.le
      have e2 : (1 + e / u + c * e - e) * (⟪x 3, V⟫ - ⟪x 6, V⟫) = w0 + (e / u - e) * y0 := by
        rw [hy, hw]; rw [l12] at k6; linear_combination k6
      have := pos_of_mul_pos_right (e2 ▸ goal) E0.le
      linarith
    have ev8 := near_lt (continuous_height (x := x) (x 6) (k := fun s => a + 1 * s ^ 2) (n := fun s => z - s) (by fun_prop) (by fun_prop))
      (continuous_height (x := x) (x 3) (k := fun s => a + 1 * s ^ 2) (n := fun s => z - s) (by fun_prop) (by fun_prop)) (by simpa using key)
    have ev9 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < e * (z - s + (a + 1 * s ^ 2) - 1) - (a + 1 * s ^ 2) :=
      near (g := fun s => e * (z - s + (a + 1 * s ^ 2) - 1) - (a + 1 * s ^ 2)) (by fun_prop) (by norm_num; linarith)
    obtain ⟨s, ⟨g1, g2, g3, g4, g5, g6, g7, -, g9⟩, s6, s7, s8, s9⟩ :=
      (faces.and (ev6.and (ev7.and (ev8.and ev9)))).exists
    have g10 := g9 s9
    obtain ⟨cE, -, -⟩ := coords_viewAt Fr (a + 1 * s ^ 2) (z - s)
    refine unimodal (x := x) (k := 4) (by norm_num) (l := ![1, 2, 5, 3, 6]) (by decide) (view_ne Fr cE) (fun i => ?_) 2 (fun i h1 h2 => ?_)
    · fin_cases i
      · exact edge g1 g2 1 2
      · exact edge g5 g4 2 5
      · exact edge g5 g6 5 3
      · exact edge g10 g7 3 6
      · exact edge g10 g3 6 1
    · fin_cases i
      · exact Or.inr s6
      · exact Or.inr s7
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact Or.inl s8
  · -- the quadrilateral
    have hmu' : e * (z + a - 1) ≤ a := not_lt.1 hmu
    have ev9 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < e - (e - 1) * s :=
      near (g := fun s => e - (e - 1) * s) (by fun_prop) (by simpa using e0)
    obtain ⟨s, ⟨g1, g2, g3, g4, g5, g6, -, g8, -⟩, s6, s7, s9, s0⟩ :=
      (faces.and (ev6.and (ev7.and (ev9.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)))))).exists
    replace s0 : 0 < s := s0
    have g10 := g8 (by
      have := mul_pos s0 s9
      have e1 : e * (z - s + (a + 1 * s ^ 2) - 1) - (a + 1 * s ^ 2) = (e * (z + a - 1) - a) - s * (e - (e - 1) * s) := by ring
      linarith)
    obtain ⟨cE, -, -⟩ := coords_viewAt Fr (a + 1 * s ^ 2) (z - s)
    refine unimodal (x := x) (k := 3) (by norm_num) (l := ![1, 2, 5, 3]) (by decide) (view_ne Fr cE) (fun i => ?_) 2 (fun i h1 h2 => ?_)
    · fin_cases i
      · exact edge g1 g2 1 2
      · exact edge g5 g4 2 5
      · exact edge g5 g6 5 3
      · exact edge g1 g10 3 1
    · fin_cases i
      · exact Or.inr s6
      · exact Or.inr s7
      · exact absurd rfl h1
      · exact absurd rfl h2

/-! ### The level views in terms of scalar products -/

/-- **The first level view, in scalar products.** Let `y = w - m`, `n = l - u m - (1 - u) w`, `k = ⟪w, y⟫ > 0`,
and let `Z`, `X`, `P`, `C` be the products `⟪w, w⟫`, `⟪w, n⟫`, `⟪y, n⟫`, `⟪n, n⟫` divided by `k`. Put
`alpha = X + 1 - u`, `R = C + (1 - u) P` and `lambda = R / alpha`. If `alpha > 0`, `lambda > u / e`,
`lambda > b - (1 - u)`, `lambda Z > X`, `lambda (Z - 1) > X - P` and `lambda (Z - 1 - c e) > X - (1 + c e) P`,
then the solid is locally Rupert.

Why: In the view `lambda w - n` the corners `1` and `2` have the same height. -/
theorem isLocallyRupert_of_first_level_view_of_products (hS : Solid x)
    (c1 : IsCapWithNumbers x 1 2 3 5 d (a * d) (b * d)) (c2 : IsCapWithNumbers x 2 1 3 6 e (e / u) (c * e))
    (c3 : IsCapWithNumbers x 3 1 2 4 f b31 b32)
    (hu1 : u < 1) (hua : u < a) (hf : f ≤ 1)
    {l m w y n : ℝ³} {k Z X P C : ℝ} (hl : l = x 1 - x 0) (hm : m = x 2 - x 0) (hw : w = x 3 - x 0)
    (hy : y = w - m) (hn : n = l - u • m - (1 - u) • w) (k0 : 0 < k) (hk : ⟪w, y⟫ = k)
    (hZ : ⟪w, w⟫ = Z * k) (hX : ⟪w, n⟫ = X * k) (hP : ⟪y, n⟫ = P * k) (hC : ⟪n, n⟫ = C * k)
    (alpha0 : 0 < X + (1 - u))
    (R1 : u * (X + (1 - u)) < e * (C + (1 - u) * P))
    (R2 : (X + (1 - u)) * (b - (1 - u)) < C + (1 - u) * P)
    (R3 : (X + (1 - u)) * X < (C + (1 - u) * P) * Z)
    (R4 : (X + (1 - u)) * (X - P) < (C + (1 - u) * P) * (Z - 1))
    (R5 : (X + (1 - u)) * (X - (1 + c * e) * P) < (C + (1 - u) * P) * (Z - 1 - c * e)) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨d', b', E, F, G, Fr⟩ := exists_frame hS
  obtain ⟨-, b3, b4⟩ := Minimality.NextToAHubEdge.numbers Fr.T.rot.swap c2
  obtain ⟨d2, -, -⟩ := Minimality.NextToAHubEdge.numbers Fr.T.rot.swap c2
  have e0 : 0 < e := d2 ▸ Fr.T.cj.d0
  have u0 : 0 < u := by
    have : 0 < e / u := b3 ▸ Fr.T.cj.b0
    exact (div_pos_iff_of_pos_left e0).1 this
  have c0 : 0 < c := pos_of_mul_pos_left (b4 ▸ Fr.T.cj.b1 : 0 < c * e) e0.le
  have E0 : 0 < 1 + e / u + c * e - e := by
    have h := Fr.T.cj.D0
    simp only [D] at h
    rw [← d2, ← b3, ← b4] at h; linarith
  obtain ⟨L, hL⟩ : ∃ L, L = (C + (1 - u) * P) / (X + (1 - u)) := ⟨_, rfl⟩
  have hLa : L * (X + (1 - u)) = C + (1 - u) * P := by rw [hL]; field_simp
  have pos : ∀ {q : ℝ}, 0 < L * q * (X + (1 - u)) → 0 < L * q := fun h => pos_of_mul_pos_left h alpha0.le
  have L1 : u / e < L := by
    rw [hL, div_lt_div_iff₀ e0 alpha0]; linarith
  have L2 : b - (1 - u) < L := by
    rw [hL, lt_div_iff₀ alpha0]; linarith
  have gt : ∀ {g q : ℝ}, (X + (1 - u)) * g < (C + (1 - u) * P) * q → g < L * q := fun {g q} h => by
    refine lt_of_mul_lt_mul_left (a := X + (1 - u)) (h.trans_eq ?_) alpha0.le
    rw [← hLa]; ring
  have W := gt R3
  have M := gt R4
  have I := gt R5
  obtain ⟨V, hV⟩ : ∃ V, V = L • w - n := ⟨_, rfl⟩
  have Vview : viewAt x u (L + (1 - u)) = V := by
    rw [hV, hn, hl, hm, hw, viewAt]; module
  have Vw : ⟪w, V⟫ = (L * Z - X) * k := by
    rw [hV, inner_sub_right, real_inner_smul_right, hZ, hX]; ring
  have Vy : ⟪y, V⟫ = (L - P) * k := by
    rw [hV, inner_sub_right, real_inner_smul_right, real_inner_comm w y, hk, hP]; ring
  have lm : l - m = n + (1 - u) • y := by rw [hn, hy]; module
  have wlm : ⟪w, l - m⟫ = (X + (1 - u)) * k := by
    rw [lm, inner_add_right, real_inner_smul_right, hX, hk]; ring
  have level : ⟪l - m, V⟫ = 0 := by
    have nlm : ⟪n, l - m⟫ = (C + (1 - u) * P) * k := by
      rw [lm, inner_add_right, real_inner_smul_right, real_inner_comm y n, hC, hP]; ring
    rw [hV, inner_sub_right, real_inner_smul_right, real_inner_comm w (l - m), real_inner_comm n (l - m), wlm, nlm, ← hLa]
    ring
  have l12 : x 1 - x 2 = l - m := by rw [hl, hm]; module
  have d0x : ∀ i, ⟪x i, V⟫ = ⟪x i - x 0, V⟫ + ⟪x 0, V⟫ := fun i => by rw [inner_sub_left]; ring
  have m2 : ⟪x 2 - x 0, V⟫ = (L * Z - X) * k - (L - P) * k := by
    rw [← hm, show m = w - y by rw [hy]; module, inner_sub_left, Vw, Vy]
  have l1 : ⟪x 1 - x 0, V⟫ = ⟪x 2 - x 0, V⟫ := by
    rw [← hl, ← hm]; rw [inner_sub_left] at level; linarith
  have E6 : x 0 + (e / u) • x 1 + (c * e) • x 3 = e • x 2 + (1 + e / u + c * e - e) • x 6 := c2
  have k6 : (1 + e / u + c * e - e) * ⟪x 6 - x 0, V⟫
      = (e / u) * ⟪x 1 - x 0, V⟫ + (c * e) * ⟪x 3 - x 0, V⟫ - e * ⟪x 2 - x 0, V⟫ := by
    have h := congrArg (fun z => ⟪z, V⟫) E6
    simp only [inner_add_left, real_inner_smul_left] at h
    simp only [inner_sub_left]; linear_combination -h
  have w3 : ⟪x 3 - x 0, V⟫ = (L * Z - X) * k := by rw [← hw, Vw]
  have Wpos : 0 < (L * Z - X) * k := mul_pos (by linarith) k0
  have Mpos : 0 < (L * Z - X) * k - (L - P) * k := by
    rw [← sub_mul]; exact mul_pos (by linarith) k0
  have h06 : 0 < ⟪x 6 - x 0, V⟫ := by
    have ge : 0 < e / u - e := by
      have : e < e / u := by rw [lt_div_iff₀ u0]; exact mul_lt_of_lt_one_right e0 hu1
      linarith
    refine pos_of_mul_pos_right (a := 1 + e / u + c * e - e) ?_ E0.le
    rw [k6, l1, m2, w3]
    have := mul_pos ge Mpos
    have := mul_pos (mul_pos c0 e0) Wpos
    linarith
  have h62 : ⟪x 6 - x 0, V⟫ < ⟪x 2 - x 0, V⟫ := by
    refine lt_of_mul_lt_mul_left (a := 1 + e / u + c * e - e) ?_ E0.le
    rw [k6, l1, m2, w3]
    have : 0 < (L * (Z - 1 - c * e) - (X - (1 + c * e) * P)) * k := mul_pos (by linarith) k0
    linarith
  refine isLocallyRupert_of_first_level_view (z := L + (1 - u)) hS c1 c2 c3 hu1 hua hf ?_ ?_ (by linarith) (by linarith) ?_ ?_
  · rw [Vview, l12]; exact level
  · rw [← hw, l12, wlm]; exact mul_pos alpha0 k0
  · rw [Vview, d0x 6]; linarith
  · rw [Vview, d0x 6, d0x 2]; linarith

/-- The same, from the four inequalities in the form of `first_view_of_le` (where `P ≥ 0`, and the last two are
replaced by the stronger `alpha X < R (Z - 1 - e c)`). -/
theorem isLocallyRupert_of_first_level_view_of_stronger (hS : Solid x)
    (c1 : IsCapWithNumbers x 1 2 3 5 d (a * d) (b * d)) (c2 : IsCapWithNumbers x 2 1 3 6 e (e / u) (c * e))
    (c3 : IsCapWithNumbers x 3 1 2 4 f b31 b32)
    (hu1 : u < 1) (hua : u < a) (hf : f ≤ 1)
    {l m w y n : ℝ³} {k Z X P C : ℝ} (hl : l = x 1 - x 0) (hm : m = x 2 - x 0) (hw : w = x 3 - x 0)
    (hy : y = w - m) (hn : n = l - u • m - (1 - u) • w) (k0 : 0 < k) (hk : ⟪w, y⟫ = k)
    (hZ : ⟪w, w⟫ = Z * k) (hX : ⟪w, n⟫ = X * k) (hP : ⟪y, n⟫ = P * k) (hC : ⟪n, n⟫ = C * k)
    (alpha0 : 0 < X + (1 - u)) (P0 : 0 ≤ P)
    (H : u * (X + (1 - u)) < e * (C + (1 - u) * P) ∧
      (X + (1 - u)) * (b - (1 - u)) < C + (1 - u) * P ∧
      (X + (1 - u)) * X < (C + (1 - u) * P) * (Z - 1 - e * c) ∧
      (X + (1 - u)) * X < (C + (1 - u) * P) * Z ∧
      (X + (1 - u)) * (X - P) < (C + (1 - u) * P) * (Z - 1)) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨R1, R2, R3, R4, R5⟩ := H
  have ce : 0 ≤ c * e := by
    obtain ⟨d', b', E, F, G, Fr⟩ := exists_frame hS
    obtain ⟨-, -, b4⟩ := Minimality.NextToAHubEdge.numbers Fr.T.rot.swap c2
    exact (b4 ▸ Fr.T.cj.b1 : 0 < c * e).le
  refine isLocallyRupert_of_first_level_view_of_products hS c1 c2 c3 hu1 hua hf hl hm hw hy hn k0 hk hZ hX hP hC alpha0 R1 R2 R4 R5 ?_
  have h : (X + (1 - u)) * (X - (1 + c * e) * P) ≤ (X + (1 - u)) * X :=
    mul_le_mul_of_nonneg_left (by have := mul_nonneg (show 0 ≤ 1 + c * e by linarith) P0; linarith) alpha0.le
  rw [show e * c = c * e by ring] at R3
  exact h.trans_lt R3

/-- **The second level view, in scalar products.** With the letters of the first level view and also
`Y = ⟪y, y⟫ / k`, put `U = P + (a - u) Y`, `N = C + (1 - u) P + (a - u) (P + (1 - u) Y)` and `mu = N / alpha`.
If `alpha > 0`, `mu > a + b - 1 ≥ 0`, `(1 + b d - Z) N > alpha ((1 + b d) U - (alpha - (1 - a)))`, and not both
`a = 1` and `f = 1`, then the solid is locally Rupert.

Why: In the view `mu w - n - (a - u) y` the corners `1` and `2` have the same height. -/
theorem isLocallyRupert_of_second_level_view_of_products (hS : Solid x)
    (c1 : IsCapWithNumbers x 1 2 3 5 d (a * d) (b * d)) (c2 : IsCapWithNumbers x 2 1 3 6 e (e / u) (c * e))
    (c3 : IsCapWithNumbers x 3 1 2 4 f b31 b32)
    (hua : u < a) (ha : a ≤ 1) (hab : 1 ≤ a + b) (hf : f ≤ 1) (haf : a < 1 ∨ f < 1)
    {l m w y n : ℝ³} {k Z X P C Y : ℝ} (hl : l = x 1 - x 0) (hm : m = x 2 - x 0) (hw : w = x 3 - x 0)
    (hy : y = w - m) (hn : n = l - u • m - (1 - u) • w) (k0 : 0 < k) (hk : ⟪w, y⟫ = k)
    (hZ : ⟪w, w⟫ = Z * k) (hX : ⟪w, n⟫ = X * k) (hP : ⟪y, n⟫ = P * k) (hC : ⟪n, n⟫ = C * k) (hY : ⟪y, y⟫ = Y * k)
    (alpha0 : 0 < X + (1 - u))
    (mu : (a + b - 1) * (X + (1 - u)) < C + (1 - u) * P + (a - u) * (P + (1 - u) * Y))
    (row : (X + (1 - u)) * ((1 + b * d) * (P + (a - u) * Y) - (X + (1 - u) - (1 - a)))
      < (1 + b * d - Z) * (C + (1 - u) * P + (a - u) * (P + (1 - u) * Y))) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨d', b', E, F, G, Fr⟩ := exists_frame hS
  obtain ⟨d1, b1, b2⟩ := Minimality.NextToAHubEdge.numbers Fr.T c1
  have F0 : 0 < 1 + a * d + b * d - d := by
    have h := Fr.T.ci.D0
    simp only [D] at h
    rw [← d1, ← b1, ← b2] at h; linarith
  obtain ⟨N, hN⟩ : ∃ N, N = C + (1 - u) * P + (a - u) * (P + (1 - u) * Y) := ⟨_, rfl⟩
  rw [← hN] at mu row
  obtain ⟨M, hM⟩ : ∃ M, M = N / (X + (1 - u)) := ⟨_, rfl⟩
  have hMa : M * (X + (1 - u)) = N := by rw [hM]; field_simp
  have M1 : a + b - 1 < M := by rw [hM, lt_div_iff₀ alpha0]; exact mu
  have row' : (1 + b * d) * (P + (a - u) * Y) - (X + (1 - u) - (1 - a)) < (1 + b * d - Z) * M := by
    refine lt_of_mul_lt_mul_left (a := X + (1 - u)) (row.trans_eq ?_) alpha0.le
    rw [← hMa]; ring
  obtain ⟨V, hV⟩ : ∃ V, V = M • w - n - (a - u) • y := ⟨_, rfl⟩
  have Vview : viewAt x a (M + 1 - a) = V := by
    rw [hV, hn, hy, hl, hm, hw, viewAt]; module
  have Vw : ⟪w, V⟫ = (M * Z - X - (a - u)) * k := by
    rw [hV, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hZ, hX, hk]; ring
  have Vy : ⟪y, V⟫ = (M - P - (a - u) * Y) * k := by
    rw [hV, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm w y, hk, hP, hY]; ring
  have lm : l - m = n + (1 - u) • y := by rw [hn, hy]; module
  have wlm : ⟪w, l - m⟫ = (X + (1 - u)) * k := by
    rw [lm, inner_add_right, real_inner_smul_right, hX, hk]; ring
  have level : ⟪l - m, V⟫ = 0 := by
    have ylm : ⟪y, l - m⟫ = (P + (1 - u) * Y) * k := by
      rw [lm, inner_add_right, real_inner_smul_right, hP, hY]; ring
    have nlm : ⟪n, l - m⟫ = (C + (1 - u) * P) * k := by
      rw [lm, inner_add_right, real_inner_smul_right, real_inner_comm y n, hC, hP]; ring
    rw [hV, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm w (l - m),
      real_inner_comm n (l - m), real_inner_comm y (l - m), wlm, nlm, ylm]
    linear_combination k * hMa + k * hN
  have l12 : x 1 - x 2 = l - m := by rw [hl, hm]; module
  have E5 : x 0 + (a * d) • x 2 + (b * d) • x 3 = d • x 1 + (1 + a * d + b * d - d) • x 5 := c1
  have l1 : ⟪x 1, V⟫ = ⟪x 2, V⟫ := by rw [← l12, inner_sub_left] at level; linarith
  have k5 : (1 + a * d + b * d - d) * (⟪x 5, V⟫ - ⟪x 2, V⟫) = (1 + b * d) * ⟪y, V⟫ - ⟪w, V⟫ := by
    have h := congrArg (fun z => ⟪z, V⟫) E5
    simp only [inner_add_left, real_inner_smul_left] at h
    rw [hy, hw, hm]; simp only [inner_sub_left]; rw [l1] at h; linear_combination -h
  have h25 : ⟪x 2, V⟫ < ⟪x 5, V⟫ := by
    have h : 0 < (1 + a * d + b * d - d) * (⟪x 5, V⟫ - ⟪x 2, V⟫) := by
      rw [k5, Vy, Vw]
      have : 0 < ((1 + b * d - Z) * M - ((1 + b * d) * (P + (a - u) * Y) - (X + (1 - u) - (1 - a)))) * k :=
        mul_pos (by linarith) k0
      linarith
    exact sub_pos.1 (pos_of_mul_pos_right h F0.le)
  refine isLocallyRupert_of_second_level_view (z := M + 1 - a) hS c1 c2 c3 hua ha hf haf ?_ ?_ (by linarith) (by linarith) ?_
  · rw [Vview, l12]; exact level
  · rw [← hw, l12, wlm]; exact mul_pos alpha0 k0
  · rw [Vview]; exact h25

/-! ### Examples

The corners are `0`, `l`, `m`, `w`, and `(a, b, c, d, e, p, q, u, f) = (9/10, 3/5, 1/2, 1, 1, 3/10, 1/5, 4/5, 1)`. -/

/-- The solid with the edges `l`, `m`, `w` at the hub. -/
noncomputable def exSolid (l m w : ℝ³) : Fin 7 → ℝ³ :=
  ![0, l, m, w, (2 / 5 : ℝ) • l + (3 / 5 : ℝ) • m + (-3 / 25 : ℝ) • w, (-2 / 3 : ℝ) • l + (3 / 5 : ℝ) • m + (2 / 5 : ℝ) • w,
    (5 / 7 : ℝ) • l + (-4 / 7 : ℝ) • m + (2 / 7 : ℝ) • w]

theorem exSolid_solid {l m w E F G : ℝ³} (El : ⟪E, l⟫ = 1) (Em : ⟪E, m⟫ = 0) (Ew : ⟪E, w⟫ = 0) (Fl : ⟪F, l⟫ = 0)
    (Fm : ⟪F, m⟫ = 1) (Fw : ⟪F, w⟫ = 0) (Gl : ⟪G, l⟫ = 0) (Gm : ⟪G, m⟫ = 0) (Gw : ⟪G, w⟫ = 1) : Solid (exSolid l m w) := by
  have key : ∀ (t : Finset (Fin 7)) (α β γ : ℝ),
      (∀ i ∈ t, ∀ j, (j ∈ t → (![0, α, β, γ, 2 / 5 * α + 3 / 5 * β + -3 / 25 * γ, -2 / 3 * α + 3 / 5 * β + 2 / 5 * γ,
          5 / 7 * α + -4 / 7 * β + 2 / 7 * γ] : Fin 7 → ℝ) j
          = ![0, α, β, γ, 2 / 5 * α + 3 / 5 * β + -3 / 25 * γ, -2 / 3 * α + 3 / 5 * β + 2 / 5 * γ,
            5 / 7 * α + -4 / 7 * β + 2 / 7 * γ] i) ∧
        (j ∉ t → (![0, α, β, γ, 2 / 5 * α + 3 / 5 * β + -3 / 25 * γ, -2 / 3 * α + 3 / 5 * β + 2 / 5 * γ,
          5 / 7 * α + -4 / 7 * β + 2 / 7 * γ] : Fin 7 → ℝ) j
          < ![0, α, β, γ, 2 / 5 * α + 3 / 5 * β + -3 / 25 * γ, -2 / 3 * α + 3 / 5 * β + 2 / 5 * γ,
            5 / 7 * α + -4 / 7 * β + 2 / 7 * γ] i)) → ∃ n, IsOuterNormal (exSolid l m w) t n := by
    intro t α β γ h
    refine ⟨α • E + β • F + γ • G, fun i hi j => ?_⟩
    have v : ∀ i, ⟪α • E + β • F + γ • G, exSolid l m w i⟫ = ![0, α, β, γ, 2 / 5 * α + 3 / 5 * β + -3 / 25 * γ,
        -2 / 3 * α + 3 / 5 * β + 2 / 5 * γ, 5 / 7 * α + -4 / 7 * β + 2 / 7 * γ] i := fun i => by
      fin_cases i <;> simp [exSolid, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        El, Em, Ew, Fl, Fm, Fw, Gl, Gm, Gw]
    rw [v i, v j]; exact h i hi j
  intro t ht
  simp only [Minimality.TricappedViews.faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine key _ 0 (-1 / 5) (-1) fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num
  · refine key _ 0 (-1 / 2) (-1) fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num
  · refine key _ (-3 / 10) 0 (-1) fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num
  · refine key _ (-3 / 5) 0 (-1) fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num
  · refine key _ (-9 / 10) (-1) 0 fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num
  · refine key _ (-4 / 5) (-1) 0 fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num
  · refine key _ 1 1 1 fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num
  · refine key _ 1 1 0 fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num
  · refine key _ 1 0 1 fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num
  · refine key _ 0 1 1 fun i hi j => ?_
    fin_cases hi <;> fin_cases j <;> simp <;> norm_num

theorem exSolid_caps (l m w : ℝ³) :
    IsCapWithNumbers (exSolid l m w) 1 2 3 5 1 (9 / 10 * 1) (3 / 5 * 1) ∧
    IsCapWithNumbers (exSolid l m w) 2 1 3 6 1 (1 / (4 / 5)) (1 / 2 * 1) ∧
    IsCapWithNumbers (exSolid l m w) 3 1 2 4 1 (1 / (3 / 10)) (1 / (1 / 5)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [IsCapWithNumbers, exSolid] <;> module

/-- The first level view: here `Z = 20361 / 10000`, `X = -19 / 100`, `P = 0`, `C = 1`. -/
example : IsLocallyRupert (univ.image (exSolid !₂[1 / 5, 81 / 100, 1] !₂[0, -19 / 100, 1] !₂[1, -19 / 100, 1])) := by
  obtain ⟨c1, c2, c3⟩ := exSolid_caps !₂[1 / 5, 81 / 100, 1] !₂[0, -19 / 100, 1] !₂[1, -19 / 100, 1]
  refine isLocallyRupert_of_first_level_view_of_products (l := !₂[1 / 5, 81 / 100, 1]) (m := !₂[0, -19 / 100, 1]) (w := !₂[1, -19 / 100, 1]) (y := !₂[1, 0, 0]) (n := !₂[0, 1, 0]) (k := 1) (Z := 20361 / 10000)
    (X := -19 / 100) (P := 0) (C := 1)
    (exSolid_solid (E := !₂[0, 1, 19 / 100]) (F := !₂[-1, -4 / 5, 106 / 125]) (G := !₂[1, -1 / 5, -19 / 500])
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) c1 c2 c3 (by norm_num) (by norm_num) le_rfl
    (by simp [exSolid]) (by simp [exSolid]) (by simp [exSolid]) ?_ ?_ one_pos ?_ ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  all_goals first
    | (ext i; fin_cases i <;> simp <;> norm_num)
    | norm_num [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three]

/-- The second level view, with a pentagon as outline: `Z = 5 / 4`, `X = P = 0`, `C = Y = 1`, and `mu = 51 / 10 > a / e`. -/
example : IsLocallyRupert (univ.image (exSolid !₂[1 / 5, 1, 1 / 2] !₂[0, 0, 1 / 2] !₂[1, 0, 1 / 2])) := by
  obtain ⟨c1, c2, c3⟩ := exSolid_caps !₂[1 / 5, 1, 1 / 2] !₂[0, 0, 1 / 2] !₂[1, 0, 1 / 2]
  refine isLocallyRupert_of_second_level_view_of_products (l := !₂[1 / 5, 1, 1 / 2]) (m := !₂[0, 0, 1 / 2]) (w := !₂[1, 0, 1 / 2]) (y := !₂[1, 0, 0]) (n := !₂[0, 1, 0]) (k := 1) (Z := 5 / 4)
    (X := 0) (P := 0) (C := 1) (Y := 1)
    (exSolid_solid (E := !₂[0, 1, 0]) (F := !₂[-1, -4 / 5, 2]) (G := !₂[1, -1 / 5, 0]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    c1 c2 c3 (by norm_num) (by norm_num) (by norm_num) le_rfl (Or.inl (by norm_num))
    (by simp [exSolid]) (by simp [exSolid]) (by simp [exSolid]) ?_ ?_ one_pos ?_ ?_ ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num)
  all_goals first
    | (ext i; fin_cases i <;> simp <;> norm_num)
    | norm_num [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three]

/-- The second level view, with a quadrilateral as outline: `C = 4 / 25`, so that `mu = 9 / 10 = a / e`. -/
example : IsLocallyRupert (univ.image (exSolid !₂[1 / 5, 2 / 5, 1 / 2] !₂[0, 0, 1 / 2] !₂[1, 0, 1 / 2])) := by
  obtain ⟨c1, c2, c3⟩ := exSolid_caps !₂[1 / 5, 2 / 5, 1 / 2] !₂[0, 0, 1 / 2] !₂[1, 0, 1 / 2]
  refine isLocallyRupert_of_second_level_view_of_products (l := !₂[1 / 5, 2 / 5, 1 / 2]) (m := !₂[0, 0, 1 / 2]) (w := !₂[1, 0, 1 / 2]) (y := !₂[1, 0, 0]) (n := !₂[0, 2 / 5, 0]) (k := 1) (Z := 5 / 4)
    (X := 0) (P := 0) (C := 4 / 25) (Y := 1)
    (exSolid_solid (E := !₂[0, 5 / 2, 0]) (F := !₂[-1, -2, 2]) (G := !₂[1, -1 / 2, 0]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    c1 c2 c3 (by norm_num) (by norm_num) (by norm_num) le_rfl (Or.inl (by norm_num))
    (by simp [exSolid]) (by simp [exSolid]) (by simp [exSolid]) ?_ ?_ one_pos ?_ ?_ ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num)
  all_goals first
    | (ext i; fin_cases i <;> simp <;> norm_num)
    | norm_num [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three]

/-- Without the inequality the second view does not work, even if `mu < a / e`. For the same shape with
`X = P = 0`, `C = 1 / 10`, `Y = 1`, `Z = 5` (so `mu = 3 / 5`, and the height of `w - m` is `mu - 1 / 10`): `5` is lower than `1` and `2`, and `3` is higher, so there are two maxima. -/
example : let N : ℝ := 1 / 10 + 1 / 50
    let mu := N / (1 / 5)
    mu < (9 / 10) / 1 ∧ 9 / 10 + 3 / 5 - 1 < mu ∧ 0 < mu - 1 / 10 ∧
      (1 + 3 / 5 * 1) * (mu - 1 / 10) - (mu * 5 - 0 - 1 / 10) < 0 := by
  norm_num

#print axioms isLocallyRupert_of_first_level_view
#print axioms isLocallyRupert_of_second_level_view
#print axioms isLocallyRupert_of_first_level_view_of_products
#print axioms isLocallyRupert_of_first_level_view_of_stronger
#print axioms isLocallyRupert_of_second_level_view_of_products
end Minimality.LevelCornerViews
