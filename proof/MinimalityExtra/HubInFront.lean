module

public import MinimalityExtra
public import MinimalityExtra.OuterFaceOrder
public import MinimalityExtra.PentagonOutline
public import MinimalityExtra.LevelLine
public import MinimalityExtra.TricappedInequalities.Statements1

/-!
# Views of a tetrahedron with three caps in which the hub is in front

Proofs of `HeightsNextToALowCap`, `ThreeHeightsOfAHexagon`, `TwoCornersKeepTheirOrder` and `ViewAlongAHubFaceLocally`.

The direction `u` has the coordinates `-y₁`, `-y₂`, `-y₃` with respect to the edges from the hub to the base. `Frame.signs`: The ten faces are visible or hidden according to the signs of ten linear functions of `y` (`Hub`).
* `lift`: The equation for the heights of a cap and the base. `low_cap`, `two_low_caps`, `between`: the first theorem.
* `level`: `LevelLineOfRimLocally` for an outline without orientation.
* `hexagon_peak`, `pentagon_peak`: The cap `4` is a peak.
* `pentagon_level`: The pentagon is good if `1` is lower than `3`, and `3` is farther than `1`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.HubInFront

open Minimality.TricappedInterval

/-! ### Equations for the heights -/

section
variable {D d b c y1 y2 y3 h1 h2 h3 hp U t : ℝ}

/-- The height of the hub is eliminated from the equation of a cap. -/
theorem lift (hD : D = 1 - d + b + c) (e : D * hp = -d * h1 + b * h2 + c * h3) (hU : U = -(y1 * h1 + y2 * h2 + y3 * h3)) (t : ℝ) :
    (y1 + y2 + y3) * D * (hp - t) = -(d * (y1 + y2 + y3) - y1) * (h1 - t) + (b * (y1 + y2 + y3) + y2) * (h2 - t) + (c * (y1 + y2 + y3) + y3) * (h3 - t) + U := by
  subst hD hU; linear_combination (y1 + y2 + y3) * e

/-- A coefficient of `lift` is positive. -/
theorem coeff_pos {s : ℝ} (d0 : 0 < d) (b0 : 0 < b) (E : 0 < d * s - y1) (r : 0 < d * y2 + b * y1) : 0 < b * s + y2 := by
  have := mul_pos b0 E
  exact pos_of_mul_pos_right (a := d) (by linarith) d0.le

theorem low_cap (hD : D = 1 - d + b + c) (e : D * hp = -d * h1 + b * h2 + c * h3) (hU : U = -(y1 * h1 + y2 * h2 + y3 * h3)) (U0 : 0 < U)
    (E : 0 < d * (y1 + y2 + y3) - y1) (L : 0 < b * (y1 + y2 + y3) + y2) (L' : 0 < c * (y1 + y2 + y3) + y3) (a2 : hp ≤ h2) (a3 : hp ≤ h3) : hp < h1 := by
  have k := lift hD e hU hp
  rw [sub_self, mul_zero] at k
  have := mul_nonneg L.le (sub_nonneg.2 a2)
  have := mul_nonneg L'.le (sub_nonneg.2 a3)
  exact sub_pos.1 (pos_of_mul_pos_right (a := d * (y1 + y2 + y3) - y1) (by linarith) E.le)

/-- The coefficients at the edge between two caps. -/
theorem fold_coeff {d2 d3 b23 b32 E2 E3 L23 L32 : ℝ} (d20 : 0 < d2) (d30 : 0 < d3) (b20 : 0 < b23) (b30 : 0 < b32) (hf : d2 * d3 < b23 * b32) (e2 : 0 < E2) (e3 : 0 < E3)
    (l2 : b23 * E2 < d2 * L23) (l3 : b32 * E3 < d3 * L32) : E2 * E3 < L23 * L32 := by
  have h1 := mul_lt_mul'' l2 l3 (by positivity) (by positivity)
  have h2 := mul_lt_mul_of_pos_right hf (mul_pos e2 e3)
  exact lt_of_mul_lt_mul_left (a := d2 * d3) (by linarith) (by positivity)

/-- Two caps are not both below the base. -/
theorem two_low {E2 E3 L23 L32 Y Z P Q : ℝ} (e3 : 0 < E3) (l3 : 0 < L23) (hf : E2 * E3 < L23 * L32) (hY : 0 ≤ Y)
    (h2 : L23 * Z + P ≤ E2 * Y) (h3 : L32 * Y + Q ≤ E3 * Z) (hP : 0 < P) (hQ : 0 < Q) : False := by
  have k1 := mul_lt_mul_of_pos_right (show L23 * Z < E2 * Y by linarith) e3
  have k2 := mul_le_mul_of_nonneg_left (show L32 * Y ≤ E3 * Z by linarith) l3.le
  have k3 := mul_le_mul_of_nonneg_right hf.le hY
  linarith

end

/-! ### Coordinates -/

/-- The solid with its coordinates, and the dual basis of the edges from the hub to the base. -/
structure Frame (x : Fin 7 → ℝ³) (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (e f g : ℝ³) : Prop where
  T : Tent x d b 1 2 3 5 6 4
  e1 : ⟪e, x 1 - x 0⟫ = 1
  e2 : ⟪e, x 2 - x 0⟫ = 0
  e3 : ⟪e, x 3 - x 0⟫ = 0
  f1 : ⟪f, x 1 - x 0⟫ = 0
  f2 : ⟪f, x 2 - x 0⟫ = 1
  f3 : ⟪f, x 3 - x 0⟫ = 0
  g1 : ⟪g, x 1 - x 0⟫ = 0
  g2 : ⟪g, x 2 - x 0⟫ = 0
  g3 : ⟪g, x 3 - x 0⟫ = 1

theorem exists_frame {x : Fin 7 → ℝ³} (h : Solid x) : ∃ d b e f g, Frame x d b e f g := by
  obtain ⟨d, b, T⟩ := tent_of_solid h
  obtain ⟨e, f, g, ⟨e1, e2, e3⟩, ⟨f1, f2, f3⟩, g1, g2, g3⟩ := T.dual
  exact ⟨d, b, e, f, g, T, e1, e2, e3, f1, f2, f3, g1, g2, g3⟩

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g u v : ℝ³}

theorem Frame.inner_eq (F : Frame x d b e f g) (m u : ℝ³) :
    ⟪m, u⟫ = -((-⟪e, u⟫) * ⟪m, x 1 - x 0⟫ + (-⟪f, u⟫) * ⟪m, x 2 - x 0⟫ + (-⟪g, u⟫) * ⟪m, x 3 - x 0⟫) := by
  obtain ⟨s, t, r, h⟩ := F.T.span u
  have k : ∀ m : ℝ³, ⟪m, u⟫ = s * ⟪m, x 1 - x 0⟫ + t * ⟪m, x 2 - x 0⟫ + r * ⟪m, x 3 - x 0⟫ := fun m => by
    rw [h]; simp only [inner_add_right, real_inner_smul_right]
  rw [k e, k f, k g, F.e1, F.e2, F.e3, F.f1, F.f2, F.f3, F.g1, F.g2, F.g3, k m]; ring

/-- All faces at the hub except perhaps `025` are visible, and the base and the outer faces `235` and `124` are hidden. -/
structure Most (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (y1 y2 y3 : ℝ) : Prop where
  s : 0 < y1 + y2 + y3
  r12 : 0 < d 1 * y2 + b 1 2 * y1
  r21 : 0 < d 2 * y1 + b 2 1 * y2
  r23 : 0 < d 2 * y3 + b 2 3 * y2
  r31 : 0 < d 3 * y1 + b 3 1 * y3
  r32 : 0 < d 3 * y2 + b 3 2 * y3
  E1 : 0 < d 1 * (y1 + y2 + y3) - y1
  E3 : 0 < d 3 * (y1 + y2 + y3) - y3

/-- The face `025` is visible, too. -/
structure Hub (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (y1 y2 y3 : ℝ) : Prop extends Most d b y1 y2 y3 where
  r13 : 0 < d 1 * y3 + b 1 3 * y1

/-- The view along `u`, in coordinates. -/
abbrev HubAt (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (e f g u : ℝ³) : Prop := Hub d b (-⟪e, u⟫) (-⟪f, u⟫) (-⟪g, u⟫)

/-- The outer face `136` is hidden if this number is positive. -/
noncomputable abbrev E2 (d : Fin 7 → ℝ) (e f g u : ℝ³) : ℝ := d 2 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) - -⟪f, u⟫

theorem hub_sign {i j k p : Fin 7} {m : ℝ³} (C : Cap x d b i j k p) (hk : ⟪m, x k - x 0⟫ = 0) (hp : ⟪m, x p - x 0⟫ = 0) (hj : ⟪m, x j - x 0⟫ < 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ a a' a'' : ℝ, -(a * ⟪m, x i - x 0⟫ + a' * ⟪m, x j - x 0⟫ + a'' * ⟪m, x k - x 0⟫) = K * (d i * a' + b i j * a) := by
  have h := C.inner m
  have d0 := C.d0
  rw [hp, hk] at h
  refine ⟨-⟪m, x j - x 0⟫ / d i, div_pos (neg_pos.2 hj) d0, fun a a' a'' => ?_⟩
  rw [hk]; field_simp; linear_combination (-a) * h

theorem outer_sign {i j k p : Fin 7} {m : ℝ³} (C : Cap x d b i j k p) (hj : ⟪m, x j - x k⟫ = 0) (hp : ⟪m, x p - x k⟫ = 0) (h0 : 0 < ⟪m, x k - x 0⟫) :
    ∃ K : ℝ, 0 < K ∧ ∀ a a' a'' : ℝ, (a * ⟪m, x i - x 0⟫ + a' * ⟪m, x j - x 0⟫ + a'' * ⟪m, x k - x 0⟫) = K * (d i * (a + a' + a'') - a) := by
  have h := C.inner m
  have d0 := C.d0
  have w : ∀ a : Fin 7, ⟪m, x a - x 0⟫ = ⟪m, x a - x k⟫ + ⟪m, x k - x 0⟫ := fun a => by rw [← inner_add_right]; congr 1; abel
  rw [w p, w j, hj, hp, zero_add] at h
  simp only [D] at h
  refine ⟨⟪m, x k - x 0⟫ / d i, div_pos h0 d0, fun a a' a'' => ?_⟩
  rw [w j, hj]; field_simp; linear_combination a * h

/-- The signs of the ten faces. -/
theorem Frame.signs (F : Frame x d b e f g) :
    (∀ m, IsOuterNormal x {1, 2, 3} m → ∃ K : ℝ, 0 < K ∧ ∀ u, ⟪m, u⟫ = -(K * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫))) ∧
    (∀ m, IsOuterNormal x {0, 3, 5} m → ∃ K : ℝ, 0 < K ∧ ∀ u, ⟪m, u⟫ = K * (d 1 * -⟪f, u⟫ + b 1 2 * -⟪e, u⟫)) ∧
    (∀ m, IsOuterNormal x {0, 2, 5} m → ∃ K : ℝ, 0 < K ∧ ∀ u, ⟪m, u⟫ = K * (d 1 * -⟪g, u⟫ + b 1 3 * -⟪e, u⟫)) ∧
    (∀ m, IsOuterNormal x {0, 3, 6} m → ∃ K : ℝ, 0 < K ∧ ∀ u, ⟪m, u⟫ = K * (d 2 * -⟪e, u⟫ + b 2 1 * -⟪f, u⟫)) ∧
    (∀ m, IsOuterNormal x {0, 1, 6} m → ∃ K : ℝ, 0 < K ∧ ∀ u, ⟪m, u⟫ = K * (d 2 * -⟪g, u⟫ + b 2 3 * -⟪f, u⟫)) ∧
    (∀ m, IsOuterNormal x {0, 2, 4} m → ∃ K : ℝ, 0 < K ∧ ∀ u, ⟪m, u⟫ = K * (d 3 * -⟪e, u⟫ + b 3 1 * -⟪g, u⟫)) ∧
    (∀ m, IsOuterNormal x {0, 1, 4} m → ∃ K : ℝ, 0 < K ∧ ∀ u, ⟪m, u⟫ = K * (d 3 * -⟪f, u⟫ + b 3 2 * -⟪g, u⟫)) ∧
    (∀ m, IsOuterNormal x {2, 3, 5} m → ∃ K : ℝ, 0 < K ∧ ∀ u, ⟪m, u⟫ = -(K * (d 1 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) - -⟪e, u⟫))) ∧
    (∀ m, IsOuterNormal x {1, 3, 6} m → ∃ K : ℝ, 0 < K ∧ ∀ u, ⟪m, u⟫ = -(K * E2 d e f g u)) ∧
    (∀ m, IsOuterNormal x {1, 2, 4} m → ∃ K : ℝ, 0 < K ∧ ∀ u, ⟪m, u⟫ = -(K * (d 3 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) - -⟪g, u⟫))) := by
  have ci := F.T.ci
  have cj := F.T.cj
  have ck := F.T.ck
  refine ⟨fun m h => ?_, fun m h => ?_, fun m h => ?_, fun m h => ?_, fun m h => ?_, fun m h => ?_, fun m h => ?_, fun m h => ?_, fun m h => ?_, fun m h => ?_⟩
  · refine ⟨⟪m, x 1 - x 0⟫, off' h 1 0, fun u => ?_⟩
    have a2 := on h 2 1
    have a3 := on h 3 1
    rw [inner_sub_right] at a2 a3
    rw [F.inner_eq m u]
    simp only [inner_sub_right m]
    linear_combination ⟪f, u⟫ * a2 + ⟪g, u⟫ * a3
  · obtain ⟨K, K0, k⟩ := hub_sign ci (on h 3 0) (on h 5 0) (off h 2 0)
    exact ⟨K, K0, fun u => by rw [F.inner_eq m u, ← k _ _ (-⟪g, u⟫)]⟩
  · obtain ⟨K, K0, k⟩ := hub_sign ci.symm (on h 2 0) (on h 5 0) (off h 3 0)
    exact ⟨K, K0, fun u => by rw [F.inner_eq m u, ← k _ _ (-⟪f, u⟫)]; ring⟩
  · obtain ⟨K, K0, k⟩ := hub_sign cj (on h 3 0) (on h 6 0) (off h 1 0)
    exact ⟨K, K0, fun u => by rw [F.inner_eq m u, ← k _ _ (-⟪g, u⟫)]; ring⟩
  · obtain ⟨K, K0, k⟩ := hub_sign cj.symm (on h 1 0) (on h 6 0) (off h 3 0)
    exact ⟨K, K0, fun u => by rw [F.inner_eq m u, ← k _ _ (-⟪e, u⟫)]; ring⟩
  · obtain ⟨K, K0, k⟩ := hub_sign ck (on h 2 0) (on h 4 0) (off h 1 0)
    exact ⟨K, K0, fun u => by rw [F.inner_eq m u, ← k _ _ (-⟪f, u⟫)]; ring⟩
  · obtain ⟨K, K0, k⟩ := hub_sign ck.symm (on h 1 0) (on h 4 0) (off h 2 0)
    exact ⟨K, K0, fun u => by rw [F.inner_eq m u, ← k _ _ (-⟪e, u⟫)]; ring⟩
  · obtain ⟨K, K0, k⟩ := outer_sign ci (on h 2 3) (on h 5 3) (off' h 3 0)
    exact ⟨K, K0, fun u => by rw [F.inner_eq m u, ← k]⟩
  · obtain ⟨K, K0, k⟩ := outer_sign cj (on h 1 3) (on h 6 3) (off' h 3 0)
    exact ⟨K, K0, fun u => by rw [F.inner_eq m u, E2, show -⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫ = -⟪f, u⟫ + -⟪e, u⟫ + -⟪g, u⟫ by ring, ← k]; ring⟩
  · obtain ⟨K, K0, k⟩ := outer_sign ck (on h 1 2) (on h 4 2) (off' h 2 0)
    exact ⟨K, K0, fun u => by rw [F.inner_eq m u, show -⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫ = -⟪g, u⟫ + -⟪e, u⟫ + -⟪f, u⟫ by ring, ← k]; ring⟩

theorem pos_of {K r z : ℝ} (hK : 0 < K) (e : z = K * r) (h : 0 < z) : 0 < r := pos_of_mul_pos_right (e ▸ h) hK.le

theorem pos_of' {K r z : ℝ} (hK : 0 < K) (e : z = -(K * r)) (h : z < 0) : 0 < r := pos_of_mul_pos_right (by linarith : 0 < K * r) hK.le

/-- From the faces to the coordinates. -/
theorem Frame.most (F : Frame x d b e f g) {A B : Finset (Finset (Fin 7))} (h : ShowsFaces x u A B)
    (hA : ∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 3, 5}, {0, 3, 6}} : Finset (Finset (Fin 7))), t ∈ A)
    (hB : ∀ t ∈ ({{1, 2, 3}, {1, 2, 4}, {2, 3, 5}} : Finset (Finset (Fin 7))), t ∈ B) : Most d b (-⟪e, u⟫) (-⟪f, u⟫) (-⟪g, u⟫) := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := F.signs
  constructor
  · obtain ⟨m, hm, h0⟩ := h.2 _ (hB {1, 2, 3} (by decide)); obtain ⟨K, K0, k⟩ := s1 m hm; exact pos_of' K0 (k u) h0
  · obtain ⟨m, hm, h0⟩ := h.1 _ (hA {0, 3, 5} (by decide)); obtain ⟨K, K0, k⟩ := s2 m hm; exact pos_of K0 (k u) h0
  · obtain ⟨m, hm, h0⟩ := h.1 _ (hA {0, 3, 6} (by decide)); obtain ⟨K, K0, k⟩ := s4 m hm; exact pos_of K0 (k u) h0
  · obtain ⟨m, hm, h0⟩ := h.1 _ (hA {0, 1, 6} (by decide)); obtain ⟨K, K0, k⟩ := s5 m hm; exact pos_of K0 (k u) h0
  · obtain ⟨m, hm, h0⟩ := h.1 _ (hA {0, 2, 4} (by decide)); obtain ⟨K, K0, k⟩ := s6 m hm; exact pos_of K0 (k u) h0
  · obtain ⟨m, hm, h0⟩ := h.1 _ (hA {0, 1, 4} (by decide)); obtain ⟨K, K0, k⟩ := s7 m hm; exact pos_of K0 (k u) h0
  · obtain ⟨m, hm, h0⟩ := h.2 _ (hB {2, 3, 5} (by decide)); obtain ⟨K, K0, k⟩ := s8 m hm; exact pos_of' K0 (k u) h0
  · obtain ⟨m, hm, h0⟩ := h.2 _ (hB {1, 2, 4} (by decide)); obtain ⟨K, K0, k⟩ := s10 m hm; exact pos_of' K0 (k u) h0

theorem Frame.row13 (F : Frame x d b e f g) {A B : Finset (Finset (Fin 7))} (h : ShowsFaces x u A B) (hA : {0, 2, 5} ∈ A) : 0 < d 1 * -⟪g, u⟫ + b 1 3 * -⟪e, u⟫ := by
  obtain ⟨m, hm, h0⟩ := h.1 _ hA; obtain ⟨K, K0, k⟩ := F.signs.2.2.1 m hm; exact pos_of K0 (k u) h0

theorem Frame.E2_pos (F : Frame x d b e f g) {A B : Finset (Finset (Fin 7))} (h : ShowsFaces x u A B) (hB : {1, 3, 6} ∈ B) : 0 < E2 d e f g u := by
  obtain ⟨m, hm, h0⟩ := h.2 _ hB; obtain ⟨K, K0, k⟩ := F.signs.2.2.2.2.2.2.2.2.1 m hm; exact pos_of' K0 (k u) h0

theorem Frame.E2_neg (F : Frame x d b e f g) {A B : Finset (Finset (Fin 7))} (h : ShowsFaces x u A B) (hA : {1, 3, 6} ∈ A) : E2 d e f g u < 0 := by
  obtain ⟨m, hm, h0⟩ := h.1 _ hA; obtain ⟨K, K0, k⟩ := F.signs.2.2.2.2.2.2.2.2.1 m hm
  exact neg_pos.1 (pos_of K0 (by rw [k u]; ring) h0)

/-! ### Outlines -/

theorem Hub.ne (h : HubAt d b e f g u) : u ≠ 0 := by
  rintro rfl
  have := h.s
  simp at this

/-- The four sides that both outlines have in common. -/
theorem sides (hS : Solid x) (F : Frame x d b e f g) (h : HubAt d b e f g u) : Side x u 2 4 ∧ Side x u 4 1 ∧ Side x u 3 5 ∧ Side x u 5 2 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := F.signs
  obtain ⟨m2, h2⟩ := hS {0, 3, 5} (by decide)
  obtain ⟨m3, h3⟩ := hS {0, 2, 5} (by decide)
  obtain ⟨m6, h6⟩ := hS {0, 2, 4} (by decide)
  obtain ⟨m7, h7⟩ := hS {0, 1, 4} (by decide)
  obtain ⟨m8, h8⟩ := hS {2, 3, 5} (by decide)
  obtain ⟨m10, h10⟩ := hS {1, 2, 4} (by decide)
  obtain ⟨K2, K20, k2⟩ := s2 _ h2
  obtain ⟨K3, K30, k3⟩ := s3 _ h3
  obtain ⟨K6, K60, k6⟩ := s6 _ h6
  obtain ⟨K7, K70, k7⟩ := s7 _ h7
  obtain ⟨K8, K80, k8⟩ := s8 _ h8
  obtain ⟨K10, K100, k10⟩ := s10 _ h10
  have p2 : 0 < ⟪m2, u⟫ := by rw [k2]; exact mul_pos K20 h.r12
  have p3 : 0 < ⟪m3, u⟫ := by rw [k3]; exact mul_pos K30 h.r13
  have p6 : 0 < ⟪m6, u⟫ := by rw [k6]; exact mul_pos K60 h.r31
  have p7 : 0 < ⟪m7, u⟫ := by rw [k7]; exact mul_pos K70 h.r32
  have p8 : ⟪m8, u⟫ < 0 := by rw [k8]; exact neg_neg_of_pos (mul_pos K80 h.E1)
  have p10 : ⟪m10, u⟫ < 0 := by rw [k10]; exact neg_neg_of_pos (mul_pos K100 h.E3)
  exact ⟨side h6 h10 p6 p10 2 4, side h7 h10 p7 p10 4 1, side h2 h8 p2 p8 3 5, side h3 h8 p3 p8 5 2⟩

theorem hexagon_outline (hS : Solid x) (F : Frame x d b e f g) (h : HubAt d b e f g u) (h2 : 0 < E2 d e f g u) :
    Side x u 1 6 ∧ Side x u 6 3 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := F.signs
  obtain ⟨m4, h4⟩ := hS {0, 3, 6} (by decide)
  obtain ⟨m5, h5⟩ := hS {0, 1, 6} (by decide)
  obtain ⟨m9, h9⟩ := hS {1, 3, 6} (by decide)
  obtain ⟨K4, K40, k4⟩ := s4 _ h4
  obtain ⟨K5, K50, k5⟩ := s5 _ h5
  obtain ⟨K9, K90, k9⟩ := s9 _ h9
  have p4 : 0 < ⟪m4, u⟫ := by rw [k4]; exact mul_pos K40 h.r21
  have p5 : 0 < ⟪m5, u⟫ := by rw [k5]; exact mul_pos K50 h.r23
  have p9 : ⟪m9, u⟫ < 0 := by rw [k9]; exact neg_neg_of_pos (mul_pos K90 h2)
  exact ⟨side h5 h9 p5 p9 1 6, side h4 h9 p4 p9 6 3⟩

theorem pentagon_outline (hS : Solid x) (F : Frame x d b e f g) (h : HubAt d b e f g u) (h2 : E2 d e f g u < 0) : Side x u 1 3 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := F.signs
  obtain ⟨m1, h1⟩ := hS {1, 2, 3} (by decide)
  obtain ⟨m9, h9⟩ := hS {1, 3, 6} (by decide)
  obtain ⟨K1, K10, k1⟩ := s1 _ h1
  obtain ⟨K9, K90, k9⟩ := s9 _ h9
  have p1 : ⟪m1, u⟫ < 0 := by rw [k1]; exact neg_neg_of_pos (mul_pos K10 h.s)
  have p9 : 0 < ⟪m9, u⟫ := by rw [k9]; exact neg_pos.2 (mul_neg_of_pos_of_neg K90 h2)
  exact side h9 h1 p9 p1 1 3

/-! ### The level line, without orientation -/

open Fin.NatCast in
/-- `LevelLineOfRimLocally` for an outline `r 0, …, r k`. The corners `r 1, …, r a` are above `r 0`, and `r (a + 1), …, r k` are below. The function `g` on the screen is constant on the side from `r a` to `r (a + 1)`. -/
theorem level {n k a : ℕ} {x : Fin n → ℝ³} {u g : ℝ³} {r : Fin (k + 1) → Fin n} (hr : Function.Injective r) (h : HasOutline x u r) (a1 : 1 ≤ a) (ak : a < k)
    (up : ∀ i : ℕ, 1 ≤ i → i ≤ a → ⟪u, x (r 0)⟫ < ⟪u, x (r i)⟫) (dn : ∀ i : ℕ, a < i → i ≤ k → ⟪u, x (r i)⟫ < ⟪u, x (r 0)⟫)
    (g0 : ⟪g, u⟫ = 0) (gd : ⟪g, x (r (a + 1 : ℕ)) - x (r a)⟫ = 0) (gT : 0 < ⟪g, x (r 0) - x (r a)⟫)
    (g1 : ⟪g, x (r 1) - x (r 0)⟫ ≤ 0) (g2 : ⟪g, x (r k) - x (r 0)⟫ ≤ 0) : IsLocallyRupert (univ.image x) := by
  have cast_inj : ∀ i < k + 1, ∀ j < k + 1, (i : Fin (k + 1)) = (j : Fin (k + 1)) → i = j := fun i hi j hj e => by
    have := congrArg Fin.val e
    rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  have main : ∀ (w : ℝ³) (σ : ℝ), LeverPentagon.Ccw x w r → ⟪g, w⟫ = 0 → (∀ i : ℕ, 1 ≤ i → i ≤ a → σ * ⟪w, x (r i) - x (r 0)⟫ < 0) →
      (∀ i : ℕ, a < i → i < k + 1 → 0 < σ * ⟪w, x (r i) - x (r 0)⟫) → IsLocallyRupert (univ.image x) := by
    intro w σ hw gw u1 u2
    have hT : 0 < MinimalityExtra.det3 (x (r (a + 1 : ℕ)) - x (r a)) (x (r 0) - x (r a)) w := by
      have := hw a (r 0) (hr.ne fun e => ?_) (hr.ne fun e => ?_)
      · simpa only [LeverPentagon.S, Nat.cast_add, Nat.cast_one] using this
      · have := cast_inj 0 (by omega) a (by omega) (by simpa using e); omega
      · have := cast_inj 0 (by omega) (a + 1) (by omega) (by simpa using e); omega
    obtain ⟨c, hc⟩ := LevelLine.eq_smul_cross (LevelLine.cross_ne_zero hT.ne') gw gd
    have ge : ∀ z, ⟪g, z⟫ = c * MinimalityExtra.det3 (x (r (a + 1 : ℕ)) - x (r a)) z w := fun z => by rw [LevelLine.det_eq_inner, ← real_inner_smul_left, ← hc]
    have c0 : 0 < c := by rw [ge] at gT; exact pos_of_mul_pos_left gT hT.le
    rw [ge] at g1 g2
    have inj : Function.Injective fun i => x (r i) := by
      intro i j hij
      by_contra hne
      have hij : x (r i) = x (r j) := hij
      have h2 : 2 ≤ k := by omega
      by_cases h1 : j = i + 1
      · subst h1
        have a2 := (LeverPentagon.index_ne h2 i).2
        have := hw i (r (i + 1 + 1)) (hr.ne a2.symm) (hr.ne fun e => hne (by simpa using e))
        simp [LeverPentagon.S, hij, MinimalityExtra.det3] at this
      · have := hw i (r j) (hr.ne (Ne.symm hne)) (hr.ne h1)
        simp [LeverPentagon.S, hij, MinimalityExtra.det3] at this
    refine levelLineOfRimLocally _ w σ (k + 1) a (fun i => x (r (i : Fin (k + 1)))) a1 (by omega) (by simp) (fun i _ => mem_image_of_mem _ (mem_univ _))
      (fun i hi j hj hij => cast_inj i hi j hj (inj hij)) (fun i _ v hv v1 v2 => ?_) (fun i i1 i2 => by simpa using u1 i i1 i2) (fun i i1 i2 => by simpa using u2 i i1 i2) ?_ ?_
    · obtain ⟨j, -, rfl⟩ := mem_image.1 hv
      have := hw i j (fun e => v1 (by rw [e])) (fun e => v2 (by rw [e]; push_cast; rfl))
      simpa only [LeverPentagon.S, Nat.cast_add, Nat.cast_one] using this
    · have := nonpos_of_mul_nonpos_right g1 c0
      simpa using this
    · have := nonpos_of_mul_nonpos_right g2 c0
      simpa using this
  rcases LeverPentagon.ccw_or (by omega) hr h with hw | hw
  · refine main u (-1) hw g0 (fun i i1 i2 => ?_) (fun i i1 i2 => ?_) <;> rw [inner_sub_right]
    · linarith [up i i1 i2]
    · linarith [dn i i1 (by omega)]
  · refine main (-u) 1 hw (by rw [inner_neg_right, g0, neg_zero]) (fun i i1 i2 => ?_) (fun i i1 i2 => ?_) <;> rw [inner_neg_left, inner_sub_right]
    · linarith [up i i1 i2]
    · linarith [dn i i1 (by omega)]

/-! ### The heights -/

section
variable (F : Frame x d b e f g)
include F

theorem Frame.sq (u : ℝ³) : ⟪u, u⟫ = -((-⟪e, u⟫) * ⟪u, x 1 - x 0⟫ + (-⟪f, u⟫) * ⟪u, x 2 - x 0⟫ + (-⟪g, u⟫) * ⟪u, x 3 - x 0⟫) := F.inner_eq u u

/-- The cap `6` is not higher than `1` and `3`. -/
theorem low6 (s : 0 < -⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) (h2 : 0 < E2 d e f g u) (r21 : 0 < d 2 * -⟪e, u⟫ + b 2 1 * -⟪f, u⟫) (r23 : 0 < d 2 * -⟪g, u⟫ + b 2 3 * -⟪f, u⟫)
    (a1 : ⟪u, x 6⟫ ≤ ⟪u, x 1⟫) (a3 : ⟪u, x 6⟫ ≤ ⟪u, x 3⟫) : ⟪u, x 6⟫ < ⟪u, x 2⟫ := by
  have C := F.T.cj
  have u0 : u ≠ 0 := by rintro rfl; simp at s
  have L := coeff_pos C.d0 C.b0 h2 r21
  have L' := coeff_pos C.d0 C.b1 h2 r23
  have k := low_cap (y1 := -⟪f, u⟫) (y2 := -⟪e, u⟫) (y3 := -⟪g, u⟫) (D := D d b 2 1 3) (d := d 2) (b := b 2 1) (c := b 2 3) rfl (C.inner u) (U := ⟪u, u⟫) (by rw [F.sq u]; ring)
    (real_inner_self_pos.2 u0) (by simp only [E2] at h2; linarith) (by linarith) (by linarith) (by simp only [inner_sub_right]; linarith) (by simp only [inner_sub_right]; linarith)
  simp only [inner_sub_right] at k; linarith

/-- The cap `5` is not higher than `2` and `3`. -/
theorem low5 (h : HubAt d b e f g u) (a2 : ⟪u, x 5⟫ ≤ ⟪u, x 2⟫) (a3 : ⟪u, x 5⟫ ≤ ⟪u, x 3⟫) : ⟪u, x 5⟫ < ⟪u, x 1⟫ := by
  have C := F.T.ci
  have L := coeff_pos C.d0 C.b0 h.E1 h.r12
  have L' := coeff_pos C.d0 C.b1 h.E1 h.r13
  have k := low_cap (D := D d b 1 2 3) rfl (C.inner u) (F.sq u) (real_inner_self_pos.2 (Hub.ne h)) h.E1 L L' (by simp only [inner_sub_right]; linarith) (by simp only [inner_sub_right]; linarith)
  simp only [inner_sub_right] at k; linarith

/-- The caps `4` and `6` are not both below the base. -/
theorem not_low46 (s : 0 < -⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) (h2 : 0 < E2 d e f g u) (h3 : 0 < d 3 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) - -⟪g, u⟫)
    (r21 : 0 < d 2 * -⟪e, u⟫ + b 2 1 * -⟪f, u⟫) (r23 : 0 < d 2 * -⟪g, u⟫ + b 2 3 * -⟪f, u⟫) (r31 : 0 < d 3 * -⟪e, u⟫ + b 3 1 * -⟪g, u⟫) (r32 : 0 < d 3 * -⟪f, u⟫ + b 3 2 * -⟪g, u⟫)
    {t : ℝ} (a4 : ⟪u, x 4⟫ ≤ t) (a6 : ⟪u, x 6⟫ ≤ t) (a1 : t ≤ ⟪u, x 1⟫) (a2 : t ≤ ⟪u, x 2⟫) : False := by
  have C := F.T.cj
  have C' := F.T.ck
  have u0 : u ≠ 0 := by rintro rfl; simp at s
  have U0 := real_inner_self_pos.2 u0
  have L21 := coeff_pos C.d0 C.b0 h2 r21
  have L23 := coeff_pos C.d0 C.b1 h2 r23
  have L31 := coeff_pos C'.d0 C'.b0 h3 r31
  have k := lift (y1 := -⟪f, u⟫) (y2 := -⟪e, u⟫) (y3 := -⟪g, u⟫) (D := D d b 2 1 3) (d := d 2) (b := b 2 1) (c := b 2 3) rfl (C.inner u) (U := ⟪u, u⟫) (by rw [F.sq u]; ring) (t - ⟪u, x 0⟫)
  have k' := lift (y1 := -⟪g, u⟫) (y2 := -⟪e, u⟫) (y3 := -⟪f, u⟫) (D := D d b 3 1 2) (d := d 3) (b := b 3 1) (c := b 3 2) rfl (C'.inner u) (U := ⟪u, u⟫) (by rw [F.sq u]; ring) (t - ⟪u, x 0⟫)
  have f0 := fold_coeff C.d0 C'.d0 C.b1 C'.b1 F.T.jk h2 h3 (L23 := b 2 3 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) + -⟪g, u⟫) (L32 := b 3 2 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) + -⟪f, u⟫)
    (by simp only [E2]; linarith only [r23]) (by linarith only [r32])
  have X : 0 ≤ ⟪u, x 1 - x 0⟫ - (t - ⟪u, x 0⟫) := by simp only [inner_sub_right]; linarith only [a1]
  have Y : 0 ≤ ⟪u, x 2 - x 0⟫ - (t - ⟪u, x 0⟫) := by simp only [inner_sub_right]; linarith only [a2]
  have R : ⟪u, x 4 - x 0⟫ - (t - ⟪u, x 0⟫) ≤ 0 := by simp only [inner_sub_right]; linarith only [a4]
  have R' := mul_nonneg (mul_nonneg s.le C'.D0.le) (neg_nonneg.2 R)
  have Q : ⟪u, x 6 - x 0⟫ - (t - ⟪u, x 0⟫) ≤ 0 := by simp only [inner_sub_right]; linarith only [a6]
  have Q' := mul_nonneg (mul_nonneg s.le C.D0.le) (neg_nonneg.2 Q)
  refine two_low h3 L23 f0 Y (Z := ⟪u, x 3 - x 0⟫ - (t - ⟪u, x 0⟫)) (P := (b 2 1 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) + -⟪e, u⟫) * (⟪u, x 1 - x 0⟫ - (t - ⟪u, x 0⟫)) + ⟪u, u⟫)
    (Q := (b 3 1 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) + -⟪e, u⟫) * (⟪u, x 1 - x 0⟫ - (t - ⟪u, x 0⟫)) + ⟪u, u⟫) ?_ ?_ ?_ ?_
  · simp only [E2]; linarith
  · linarith
  · linarith only [U0, mul_nonneg L21.le X]
  · linarith only [U0, mul_nonneg L31.le X]

/-- The corner `1` is lower than the cap `6`. -/
theorem between (s : 0 < -⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) (h2 : 0 < E2 d e f g u) (h3 : 0 < d 3 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) - -⟪g, u⟫)
    (r21 : 0 < d 2 * -⟪e, u⟫ + b 2 1 * -⟪f, u⟫) (r23 : 0 < d 2 * -⟪g, u⟫ + b 2 3 * -⟪f, u⟫) (r31 : 0 < d 3 * -⟪e, u⟫ + b 3 1 * -⟪g, u⟫) (r32 : 0 < d 3 * -⟪f, u⟫ + b 3 2 * -⟪g, u⟫)
    (a0 : ⟪u, x 4⟫ ≤ ⟪u, x 6⟫) (a3 : ⟪u, x 6⟫ ≤ ⟪u, x 3⟫) : ⟪u, x 1⟫ < ⟪u, x 6⟫ := by
  by_contra hn
  push Not at hn
  exact not_low46 F s h2 h3 r21 r23 r31 r32 a0 le_rfl hn (low6 F s h2 r21 r23 hn a3).le

/-- If `3` is higher than the cap `4` and not higher than `1`, then `2` is lower than `3`. The two combinations of the caps `4` and `5` then exclude `b 3 2 ≤ b 1 2`. -/
theorem lt_of_coeff (h : HubAt d b e f g u) (a4 : ⟪u, x 4⟫ < ⟪u, x 3⟫) (a5 : ⟪u, x 3⟫ < ⟪u, x 5⟫) (hb : b 3 2 ≤ b 1 2) : ⟪u, x 1⟫ < ⟪u, x 3⟫ := by
  by_contra hn
  push Not at hn
  have C := F.T.ci
  have C' := F.T.ck
  have U0 := real_inner_self_pos.2 (Hub.ne h)
  have L31 := coeff_pos C'.d0 C'.b0 h.E3 h.r31
  have L32 := coeff_pos C'.d0 C'.b1 h.E3 h.r32
  have k' := lift (y1 := -⟪g, u⟫) (y2 := -⟪e, u⟫) (y3 := -⟪f, u⟫) (D := D d b 3 1 2) (d := d 3) (b := b 3 1) (c := b 3 2) rfl (C'.inner u) (U := ⟪u, u⟫) (by rw [F.sq u]; ring) ⟪u, x 3 - x 0⟫
  have i1 := C.inner u
  have i3 := C'.inner u
  have D1 := C.D0
  have D3 := C'.D0
  have X : 0 ≤ ⟪u, x 1 - x 0⟫ - ⟪u, x 3 - x 0⟫ := by simp only [inner_sub_right]; linarith only [hn]
  have P : 0 < ⟪u, x 5 - x 0⟫ - ⟪u, x 3 - x 0⟫ := by simp only [inner_sub_right]; linarith only [a5]
  have R : 0 < ⟪u, x 3 - x 0⟫ - ⟪u, x 4 - x 0⟫ := by simp only [inner_sub_right]; linarith
  have t1 := mul_pos (mul_pos h.s D3) R
  have t2 := mul_nonneg L31.le X
  have Y : ⟪u, x 2 - x 0⟫ - ⟪u, x 3 - x 0⟫ < 0 := by
    refine neg_pos.1 (pos_of_mul_pos_right (a := b 3 2 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) + -⟪f, u⟫) ?_ L32.le)
    linarith
  have t3 := mul_pos D1 P
  have t4 := mul_pos D3 R
  have t5 := mul_nonneg (add_pos C.d0 C'.b0).le X
  have t6 := mul_nonneg (sub_nonneg.2 hb) (neg_pos.2 Y).le
  simp only [D] at i1 i3 t3 t4
  linarith only [i1, i3, t3, t4, t5, t6]

end

/-! ### Peaks -/

theorem inj5 : Function.Injective (![2, 4, 1, 3, 5] : Fin 5 → Fin 7) := by decide
theorem inj6 : Function.Injective (![2, 4, 1, 6, 3, 5] : Fin 6 → Fin 7) := by decide

section
variable (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x))
include hS F hN

theorem hexagon_peak (h : HubAt d b e f g u) (h2 : 0 < E2 d e f g u) (a4 : ⟪u, x 4⟫ < ⟪u, x 6⟫) (a3 : ⟪u, x 6⟫ < ⟪u, x 3⟫) (a5 : ⟪u, x 6⟫ < ⟪u, x 5⟫) :
    ⟪u, x 1⟫ ≤ ⟪u, x 4⟫ ∧ ⟪u, x 2⟫ ≤ ⟪u, x 4⟫ := by
  obtain ⟨s1, s2, s5, s6⟩ := sides hS F h
  obtain ⟨s3, s4⟩ := hexagon_outline hS F h h2
  have hO := outline6 (Hub.ne h) s1 s2 s3 s4 s5 s6
  have b1 := between F h.s h2 h.E3 h.r21 h.r23 h.r31 h.r32 a4.le a3.le
  have P : ∀ t : Fin 6, ¬ ∀ l, l ≠ t → l ≠ t + 1 → ⟪x (![2, 4, 1, 6, 3, 5] l), u⟫ < ⟪x (![2, 4, 1, 6, 3, 5] (l - 1)), u⟫ ∨ ⟪x (![2, 4, 1, 6, 3, 5] l), u⟫ < ⟪x (![2, 4, 1, 6, 3, 5] (l + 1)), u⟫ :=
    fun t ht => hN (LeverPentagon.locallyRupert_of_outline (by norm_num) inj6 hO t ht)
  simp only [real_inner_comm u] at P
  by_contra hn
  have n4 : ⟪u, x 4⟫ < ⟪u, x 2⟫ ∨ ⟪u, x 4⟫ < ⟪u, x 1⟫ := by
    by_contra h0; push Not at h0; exact hn ⟨h0.2, h0.1⟩
  -- `2` is a peak
  have k2 : ⟪u, x 5⟫ ≤ ⟪u, x 2⟫ := by
    by_contra h0
    push Not at h0
    refine P 4 fun l l1 l2 => ?_
    fin_cases l
    exacts [.inl h0, n4, .inr b1, .inr a3, absurd rfl l1, absurd rfl l2]
  have k3 : ⟪u, x 5⟫ ≤ ⟪u, x 3⟫ := by
    by_contra h0
    push Not at h0
    refine P 5 fun l l1 l2 => ?_
    fin_cases l
    exacts [absurd rfl l2, n4, .inr b1, .inr a3, .inr h0, absurd rfl l1]
  linarith [low5 F h k2 k3]

theorem pentagon_peak (h : HubAt d b e f g u) (h2 : E2 d e f g u < 0) (a5 : ⟪u, x 3⟫ < ⟪u, x 5⟫) (a1 : ⟪u, x 1⟫ < ⟪u, x 3⟫) :
    ⟪u, x 1⟫ ≤ ⟪u, x 4⟫ ∧ ⟪u, x 2⟫ ≤ ⟪u, x 4⟫ := by
  obtain ⟨s1, s2, s4, s5⟩ := sides hS F h
  have hO := outline5 (Hub.ne h) s1 s2 (pentagon_outline hS F h h2) s4 s5
  by_contra hn
  have n4 : ⟪u, x 4⟫ < ⟪u, x 2⟫ ∨ ⟪u, x 4⟫ < ⟪u, x 1⟫ := by
    by_contra h0; push Not at h0; exact hn ⟨h0.2, h0.1⟩
  refine hN (LeverPentagon.locallyRupert_of_outline (by norm_num) inj5 hO 4 fun l l1 l2 => ?_)
  simp only [real_inner_comm u]
  fin_cases l
  exacts [absurd rfl l2, n4, .inr a1, .inr a5, absurd rfl l1]

end

/-! ### The level lines -/

/-- The level of the cap `6`. -/
theorem hexagon_level (hS : Solid x) (F : Frame x d b e f g) (h : HubAt d b e f g u) (h2 : 0 < E2 d e f g u) (a4 : ⟪u, x 4⟫ < ⟪u, x 6⟫) (a3 : ⟪u, x 6⟫ < ⟪u, x 3⟫)
    (a5 : ⟪u, x 6⟫ < ⟪u, x 5⟫) (a1 : ⟪u, x 1⟫ < ⟪u, x 6⟫) (a2 : ⟪u, x 2⟫ < ⟪u, x 6⟫) {m : ℝ³} (m0 : ⟪m, u⟫ = 0) (md : ⟪m, x 5⟫ = ⟪m, x 2⟫) (mT : ⟪m, x 2⟫ < ⟪m, x 6⟫)
    (m1 : ⟪m, x 1⟫ ≤ ⟪m, x 6⟫) (m3 : ⟪m, x 3⟫ ≤ ⟪m, x 6⟫) : IsLocallyRupert (univ.image x) := by
  obtain ⟨s1, s2, s5, s6⟩ := sides hS F h
  obtain ⟨s3, s4⟩ := hexagon_outline hS F h h2
  have hO := outline6 (Hub.ne h) s4 s5 s6 s1 s2 s3
  refine level (k := 5) (a := 2) (g := m) (by decide) hO (by norm_num) (by norm_num) (fun i i1 i2 => ?_) (fun i i1 i2 => ?_) m0 ?_ ?_ ?_ ?_
  · interval_cases i
    exacts [a3, a5]
  · interval_cases i
    exacts [a2, a4, a1]
  · show ⟪m, x 2 - x 5⟫ = 0
    rw [inner_sub_right]; linarith
  · show 0 < ⟪m, x 6 - x 5⟫
    rw [inner_sub_right]; linarith
  · show ⟪m, x 3 - x 6⟫ ≤ 0
    rw [inner_sub_right]; linarith
  · show ⟪m, x 1 - x 6⟫ ≤ 0
    rw [inner_sub_right]; linarith

/-- The level of the corner `3`. The last condition says that `1` is not farther than `3` from the side with `2` and `5`. -/
theorem pentagon_level (hS : Solid x) (F : Frame x d b e f g) (h : HubAt d b e f g u) (h2 : E2 d e f g u < 0) (a4 : ⟪u, x 4⟫ < ⟪u, x 3⟫) (a5 : ⟪u, x 3⟫ < ⟪u, x 5⟫)
    (a1 : ⟪u, x 1⟫ < ⟪u, x 3⟫) (a2 : ⟪u, x 2⟫ < ⟪u, x 3⟫)
    (hd : b 1 3 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) + -⟪g, u⟫ ≤ d 1 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) - -⟪e, u⟫) : IsLocallyRupert (univ.image x) := by
  obtain ⟨s1, s2, s4, s5⟩ := sides hS F h
  have hO := outline5 (Hub.ne h) s4 s5 s1 s2 (pentagon_outline hS F h h2)
  have C := F.T.ci
  have E1 := h.E1
  set y1 := -⟪e, u⟫ with hy1
  set y2 := -⟪f, u⟫ with hy2
  set y3 := -⟪g, u⟫ with hy3
  set s := d 1 * y3 + b 1 3 * y1 with hs
  set m : ℝ³ := (b 1 3 * (y1 + y2 + y3) + y3 - s) • e + (-s) • f + (d 1 * (y1 + y2 + y3) - y1 - s) • g with hm
  have m1 : ⟪m, x 1 - x 0⟫ = b 1 3 * (y1 + y2 + y3) + y3 - s := by
    rw [hm]; simp only [inner_add_left, real_inner_smul_left, F.e1, F.f1, F.g1]; ring
  have m2 : ⟪m, x 2 - x 0⟫ = -s := by
    rw [hm]; simp only [inner_add_left, real_inner_smul_left, F.e2, F.f2, F.g2]; ring
  have m3 : ⟪m, x 3 - x 0⟫ = d 1 * (y1 + y2 + y3) - y1 - s := by
    rw [hm]; simp only [inner_add_left, real_inner_smul_left, F.e3, F.f3, F.g3]; ring
  have m0 : ⟪m, u⟫ = 0 := by
    rw [F.inner_eq m u, m1, m2, m3, ← hy1, ← hy2, ← hy3, hs]; ring
  have m5 : ⟪m, x 5 - x 0⟫ = -s := by
    have k := C.inner m
    rw [m1, m2, m3] at k
    refine mul_left_cancel₀ C.D0.ne' (k.trans ?_)
    simp only [D, hs]; ring
  have w : ∀ a c : Fin 7, ⟪m, x a - x c⟫ = ⟪m, x a - x 0⟫ - ⟪m, x c - x 0⟫ := fun a c => by rw [← inner_sub_right]; congr 1; abel
  refine level (k := 4) (a := 1) (g := m) (by decide) hO (by norm_num) (by norm_num) (fun i i1 i2 => ?_) (fun i i1 i2 => ?_) m0 ?_ ?_ ?_ ?_
  · interval_cases i
    exact a5
  · interval_cases i
    exacts [a2, a4, a1]
  · show ⟪m, x 2 - x 5⟫ = 0
    rw [w, m2, m5, sub_self]
  · show 0 < ⟪m, x 3 - x 5⟫
    rw [w, m3, m5]; linarith
  · show ⟪m, x 5 - x 3⟫ ≤ 0
    rw [w, m3, m5]; linarith
  · show ⟪m, x 1 - x 3⟫ ≤ 0
    rw [w, m3, m1]; linarith

/-! ### Small changes of the view -/

theorem near {G : ℝ³ → ℝ} (c : Continuous G) (h : 0 < G u) : ∀ᶠ w in 𝓝 u, 0 < G w := c.continuousAt.eventually (lt_mem_nhds h)

theorem near_lt {p q : ℝ³} (h : ⟪u, p⟫ < ⟪u, q⟫) : ∀ᶠ w in 𝓝 u, ⟪w, p⟫ < ⟪w, q⟫ := by
  filter_upwards [near (G := fun w => ⟪w, q⟫ - ⟪w, p⟫) (by fun_prop) (sub_pos.2 h)] with w hw
  exact sub_pos.1 hw

theorem near_most (h : Most d b (-⟪e, u⟫) (-⟪f, u⟫) (-⟪g, u⟫)) : ∀ᶠ w in 𝓝 u, Most d b (-⟪e, w⟫) (-⟪f, w⟫) (-⟪g, w⟫) := by
  filter_upwards [near (G := fun w => -⟪e, w⟫ + -⟪f, w⟫ + -⟪g, w⟫) (by fun_prop) h.s, near (G := fun w => d 1 * -⟪f, w⟫ + b 1 2 * -⟪e, w⟫) (by fun_prop) h.r12,
    near (G := fun w => d 2 * -⟪e, w⟫ + b 2 1 * -⟪f, w⟫) (by fun_prop) h.r21,
    near (G := fun w => d 2 * -⟪g, w⟫ + b 2 3 * -⟪f, w⟫) (by fun_prop) h.r23, near (G := fun w => d 3 * -⟪e, w⟫ + b 3 1 * -⟪g, w⟫) (by fun_prop) h.r31,
    near (G := fun w => d 3 * -⟪f, w⟫ + b 3 2 * -⟪g, w⟫) (by fun_prop) h.r32, near (G := fun w => d 1 * (-⟪e, w⟫ + -⟪f, w⟫ + -⟪g, w⟫) - -⟪e, w⟫) (by fun_prop) h.E1,
    near (G := fun w => d 3 * (-⟪e, w⟫ + -⟪f, w⟫ + -⟪g, w⟫) - -⟪g, w⟫) (by fun_prop) h.E3] with w h1 h2 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h4, h5, h6, h7, h8, h9⟩

theorem near_hub (h : HubAt d b e f g u) : ∀ᶠ w in 𝓝 u, HubAt d b e f g w := by
  filter_upwards [near_most h.toMost, near (G := fun w => d 1 * -⟪g, w⟫ + b 1 3 * -⟪e, w⟫) (by fun_prop) h.r13] with w h1 h2
  exact ⟨h1, h2⟩

theorem strict_lt {a c : Fin 7} (hx : Function.Injective x) (hac : a ≠ c) (h : ∀ᶠ w in 𝓝 u, ⟪w, x a⟫ ≤ ⟪w, x c⟫) : ⟪u, x a⟫ < ⟪u, x c⟫ := by
  have := PentagonOutline.strict (u := u) (sub_ne_zero.2 (hx.ne hac.symm)) (h.mono fun w hw => by rw [inner_sub_right]; exact sub_nonneg.2 hw)
  rw [inner_sub_right] at this; exact sub_pos.1 this

/-! ### Pentagons with a rising side -/

/-- `IsPentagonWithRisingSide` in coordinates. -/
structure Rising (x : Fin 7 → ℝ³) (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (e f g u : ℝ³) : Prop where
  hub : HubAt d b e f g u
  E2 : E2 d e f g u < 0
  lo : ⟪u, x 4⟫ < ⟪u, x 3⟫
  hi : ⟪u, x 3⟫ < ⟪u, x 5⟫

theorem Rising.near (h : Rising x d b e f g u) : ∀ᶠ w in 𝓝 u, Rising x d b e f g w := by
  filter_upwards [near_hub h.hub, HubInFront.near (G := fun w => -HubInFront.E2 d e f g w) (by unfold HubInFront.E2; fun_prop) (neg_pos.2 h.E2), near_lt h.lo, near_lt h.hi] with w h1 h2 h3 h4
  exact ⟨h1, neg_pos.1 h2, h3, h4⟩

/-- The views of this kind form a convex cone. -/
theorem Rising.comb (h : Rising x d b e f g u) (h' : Rising x d b e f g v) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : Rising x d b e f g (A • u + B • v) := by
  have c : ∀ {p q r : ℝ}, 0 < p → 0 < q → r = A * p + B * q → 0 < r := fun hp hq e => e ▸ add_pos (mul_pos hA hp) (mul_pos hB hq)
  obtain ⟨⟨⟨h1, h2, h4, h5, h6, h7, h8, h9⟩, h3⟩, k1, k2, k3⟩ := h
  obtain ⟨⟨⟨h1', h2', h4', h5', h6', h7', h8', h9'⟩, h3'⟩, k1', k2', k3'⟩ := h'
  refine ⟨⟨⟨c h1 h1' ?_, c h2 h2' ?_, c h4 h4' ?_, c h5 h5' ?_, c h6 h6' ?_, c h7 h7' ?_, c h8 h8' ?_, c h9 h9' ?_⟩, c h3 h3' ?_⟩, neg_pos.1 (c (neg_pos.2 k1) (neg_pos.2 k1') ?_),
    sub_pos.1 (c (sub_pos.2 k2) (sub_pos.2 k2') ?_), sub_pos.1 (c (sub_pos.2 k3) (sub_pos.2 k3') ?_)⟩ <;>
    simp only [HubInFront.E2, inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left] <;> ring

section
variable (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x))
include hS F hN

/-- The corner `1` is not between the cap `4` and the corner `3`. -/
theorem Rising.keep (h : Rising x d b e f g u) (h' : Rising x d b e f g v) (a : ⟪u, x 1⟫ < ⟪u, x 3⟫) : ⟪v, x 1⟫ < ⟪v, x 3⟫ := by
  by_contra hn
  push Not at hn
  have k := (pentagon_peak hS F hN h.hub h.E2 h.hi a).1
  have l := h.lo
  have l' := h'.lo
  have w := h.comb h' (A := (⟪v, x 3⟫ - ⟪v, x 4⟫) / 2 - (⟪v, x 3⟫ - ⟪v, x 1⟫)) (B := (⟪u, x 3⟫ - ⟪u, x 1⟫) - (⟪u, x 3⟫ - ⟪u, x 4⟫) / 2) (by linarith) (by linarith)
  set z := ((⟪v, x 3⟫ - ⟪v, x 4⟫) / 2 - (⟪v, x 3⟫ - ⟪v, x 1⟫)) • u + ((⟪u, x 3⟫ - ⟪u, x 1⟫) - (⟪u, x 3⟫ - ⟪u, x 4⟫) / 2) • v with hz
  have mid : ⟪z, x 3⟫ - ⟪z, x 1⟫ = (⟪z, x 3⟫ - ⟪z, x 4⟫) / 2 := by
    rw [hz]; simp only [inner_add_left, real_inner_smul_left]; ring
  have lz := w.lo
  linarith [(pentagon_peak hS F hN w.hub w.E2 w.hi (by linarith only [mid, lz])).1]

theorem Rising.low (h : Rising x d b e f g u) (a : ⟪u, x 1⟫ < ⟪u, x 3⟫) : ⟪u, x 1⟫ < ⟪u, x 4⟫ ∧ ⟪u, x 2⟫ < ⟪u, x 4⟫ := by
  have k : ∀ᶠ w in 𝓝 u, ⟪w, x 1⟫ ≤ ⟪w, x 4⟫ ∧ ⟪w, x 2⟫ ≤ ⟪w, x 4⟫ := by
    filter_upwards [h.near, near_lt a] with w h1 h2
    exact pentagon_peak hS F hN h1.hub h1.E2 h1.hi h2
  exact ⟨strict_lt hS.injective (by decide) (k.mono fun _ h => h.1), strict_lt hS.injective (by decide) (k.mono fun _ h => h.2)⟩

theorem Rising.ne (h : Rising x d b e f g u) : ⟪u, x 1⟫ ≠ ⟪u, x 3⟫ := by
  intro h0
  refine (strict_lt (u := u) hS.injective (a := 3) (c := 1) (by decide) ?_).ne' h0
  filter_upwards [h.near] with w hw
  by_contra hn
  push Not at hn
  exact (hw.keep hS F hN h hn).ne h0

end

/-! ### The coefficients of the caps -/

/-- The coordinates of a cap are determined by the solid. -/
theorem coeff_eq {D D' d d' b b' c c' p q r : ℝ} (hD : D = 1 - d + b + c) (hD' : D' = 1 - d' + b' + c') (e1 : D * p = -d) (e2 : D * q = b) (e3 : D * r = c)
    (e1' : D' * p = -d') (e2' : D' * q = b') (e3' : D' * r = c') : D = D' := by
  have k : D * (1 - p - q - r) = 1 := by linear_combination hD - e1 - e2 - e3
  have k' : D' * (1 - p - q - r) = 1 := by linear_combination hD' - e1' - e2' - e3'
  have h0 : 1 - p - q - r ≠ 0 := by intro h; rw [h, mul_zero] at k; exact zero_ne_one k
  exact mul_right_cancel₀ h0 (k.trans k'.symm)

theorem Frame.coeff5 (F : Frame x d b e f g) {b₂ b₃ d' D' : ℝ} (h : x 0 + b₂ • x 2 + b₃ • x 3 = d' • x 1 + D' • x 5) (hs : 1 + b₂ + b₃ = d' + D') : d' = d 1 ∧ b₂ = b 1 2 ∧ b₃ = b 1 3 := by
  have h' : D' • (x 5 - x 0) = -d' • (x 1 - x 0) + b₂ • (x 2 - x 0) + b₃ • (x 3 - x 0) := by
    have : D' • x 5 = x 0 + b₂ • x 2 + b₃ • x 3 - d' • x 1 := by rw [h]; abel
    rw [smul_sub, this, show D' = 1 + b₂ + b₃ - d' by linarith]; module
  have k : ∀ m : ℝ³, D' * ⟪m, x 5 - x 0⟫ = -d' * ⟪m, x 1 - x 0⟫ + b₂ * ⟪m, x 2 - x 0⟫ + b₃ * ⟪m, x 3 - x 0⟫ := fun m => by
    have := congrArg (fun z => ⟪m, z⟫) h'
    simpa only [inner_add_right, real_inner_smul_right] using this
  have a1 := k e; have a2 := k f; have a3 := k g
  have c1 := F.T.ci.inner e; have c2 := F.T.ci.inner f; have c3 := F.T.ci.inner g
  simp only [F.e1, F.e2, F.e3, F.f1, F.f2, F.f3, F.g1, F.g2, F.g3, mul_one, mul_zero, add_zero, zero_add] at a1 a2 a3 c1 c2 c3
  have e0 := coeff_eq (by linarith) (show D d b 1 2 3 = _ from rfl) a1 a2 a3 c1 c2 c3
  rw [e0] at a1 a2 a3
  exact ⟨by linarith, by linarith, by linarith⟩

theorem Frame.coeff4 (F : Frame x d b e f g) {c₁ c₂ d' D' : ℝ} (h : x 0 + c₁ • x 1 + c₂ • x 2 = d' • x 3 + D' • x 4) (hs : 1 + c₁ + c₂ = d' + D') : c₂ = b 3 2 := by
  have h' : D' • (x 4 - x 0) = -d' • (x 3 - x 0) + c₁ • (x 1 - x 0) + c₂ • (x 2 - x 0) := by
    have : D' • x 4 = x 0 + c₁ • x 1 + c₂ • x 2 - d' • x 3 := by rw [h]; abel
    rw [smul_sub, this, show D' = 1 + c₁ + c₂ - d' by linarith]; module
  have k : ∀ m : ℝ³, D' * ⟪m, x 4 - x 0⟫ = -d' * ⟪m, x 3 - x 0⟫ + c₁ * ⟪m, x 1 - x 0⟫ + c₂ * ⟪m, x 2 - x 0⟫ := fun m => by
    have := congrArg (fun z => ⟪m, z⟫) h'
    simpa only [inner_add_right, real_inner_smul_right] using this
  have a1 := k g; have a2 := k e; have a3 := k f
  have c1 := F.T.ck.inner g; have c2 := F.T.ck.inner e; have c3 := F.T.ck.inner f
  simp only [F.e1, F.e2, F.e3, F.f1, F.f2, F.f3, F.g1, F.g2, F.g3, mul_one, mul_zero, add_zero, zero_add] at a1 a2 a3 c1 c2 c3
  have e0 := coeff_eq (by linarith) (show D d b 3 1 2 = _ from rfl) a1 a2 a3 c1 c2 c3
  rw [e0] at a3
  linarith

/-! ### The theorems -/

theorem solid_of {A B : Finset (Finset (Fin 7))} (h : ShowsFaces x u A B) (hAB : ∀ t ∈ faces, t ∈ A ∨ t ∈ B) : Solid x := fun t ht => by
  rcases hAB t ht with h0 | h0
  · obtain ⟨m, hm, -⟩ := h.1 t h0; exact ⟨m, hm⟩
  · obtain ⟨m, hm, -⟩ := h.2 t h0; exact ⟨m, hm⟩

theorem _root_.MinimalityExtra.heightsNextToALowCap : HeightsNextToALowCap := by
  intro x u hS
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := F.signs
  have a1 : ∀ {A B}, ShowsFaces x u A B → {1, 2, 3} ∈ B → 0 < -⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫ := fun h hB => by
    obtain ⟨m, hm, h0⟩ := h.2 _ hB; obtain ⟨K, K0, k⟩ := s1 m hm; exact pos_of' K0 (k u) h0
  have a4 : ∀ {A B}, ShowsFaces x u A B → {0, 3, 6} ∈ A → 0 < d 2 * -⟪e, u⟫ + b 2 1 * -⟪f, u⟫ := fun h hB => by
    obtain ⟨m, hm, h0⟩ := h.1 _ hB; obtain ⟨K, K0, k⟩ := s4 m hm; exact pos_of K0 (k u) h0
  have a5 : ∀ {A B}, ShowsFaces x u A B → {0, 1, 6} ∈ A → 0 < d 2 * -⟪g, u⟫ + b 2 3 * -⟪f, u⟫ := fun h hB => by
    obtain ⟨m, hm, h0⟩ := h.1 _ hB; obtain ⟨K, K0, k⟩ := s5 m hm; exact pos_of K0 (k u) h0
  refine ⟨fun h => low6 F (a1 h (by decide)) (F.E2_pos h (by decide)) (a4 h (by decide)) (a5 h (by decide)), fun h => ?_⟩
  have a6 : 0 < d 3 * -⟪e, u⟫ + b 3 1 * -⟪g, u⟫ := by
    obtain ⟨m, hm, h0⟩ := h.1 {0, 2, 4} (by decide); obtain ⟨K, K0, k⟩ := s6 m hm; exact pos_of K0 (k u) h0
  have a7 : 0 < d 3 * -⟪f, u⟫ + b 3 2 * -⟪g, u⟫ := by
    obtain ⟨m, hm, h0⟩ := h.1 {0, 1, 4} (by decide); obtain ⟨K, K0, k⟩ := s7 m hm; exact pos_of K0 (k u) h0
  have a10 : 0 < d 3 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) - -⟪g, u⟫ := by
    obtain ⟨m, hm, h0⟩ := h.2 {1, 2, 4} (by decide); obtain ⟨K, K0, k⟩ := s10 m hm; exact pos_of' K0 (k u) h0
  refine ⟨fun hn => ?_, between F (a1 h (by decide)) (F.E2_pos h (by decide)) a10 (a4 h (by decide)) (a5 h (by decide)) a6 a7⟩
  exact not_low46 F (a1 h (by decide)) (F.E2_pos h (by decide)) a10 (a4 h (by decide)) (a5 h (by decide)) a6 a7 (le_max_left _ _) (le_max_right _ _)
    (max_le (hn 4 (by decide) 1 (by decide)) (hn 6 (by decide) 1 (by decide))) (max_le (hn 4 (by decide) 2 (by decide)) (hn 6 (by decide) 2 (by decide)))

theorem _root_.MinimalityExtra.threeHeightsOfAHexagon : ThreeHeightsOfAHexagon := by
  intro x u h a4 a3 a5 hN
  have hS := solid_of h (by decide +kernel)
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  have hH := (⟨F.most h (by decide +kernel) (by decide +kernel), F.row13 h (by decide)⟩ : HubAt d b e f g u)
  have h2 := F.E2_pos h (by decide)
  have k : ∀ᶠ w in 𝓝 u, ⟪w, x 1⟫ ≤ ⟪w, x 4⟫ ∧ ⟪w, x 2⟫ ≤ ⟪w, x 4⟫ := by
    filter_upwards [near_hub hH, near (G := fun w => E2 d e f g w) (by unfold E2; fun_prop) h2, near_lt a4, near_lt a3, near_lt a5] with w h1 h2 h3 h4 h5
    exact hexagon_peak hS F hN h1 h2 h3 h4 h5
  have l1 := strict_lt hS.injective (by decide) (k.mono fun _ h => h.1)
  have l2 := strict_lt hS.injective (by decide) (k.mono fun _ h => h.2)
  refine ⟨⟨l1, l2⟩, fun m m0 md mT => ?_⟩
  by_contra hn
  push Not at hn
  exact hN (hexagon_level hS F hH h2 a4 a3 a5 (l1.trans a4) (l2.trans a4) m0 md mT hn.1 hn.2)

theorem rising_of (F : Frame x d b e f g) (h : IsPentagonWithRisingSide x u) : Rising x d b e f g u :=
  ⟨⟨F.most h.1 (by decide +kernel) (by decide +kernel), F.row13 h.1 (by decide)⟩, F.E2_neg h.1 (by decide), h.2.1, h.2.2⟩

theorem _root_.MinimalityExtra.twoCornersKeepTheirOrder : TwoCornersKeepTheirOrder := by
  refine fun x => ⟨fun hN u hu => ?_, fun b₂ b₃ d' D' c₁ c₂ e' E' h5 s5 h4 s4 hb u hu => ?_⟩
  all_goals
    have hS := solid_of hu.1 (by decide +kernel)
    obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
    have h := rising_of F hu
  · exact ⟨h.ne hS F hN, fun a v hv => (rising_of F hv).low hS F hN (h.keep hS F hN (rising_of F hv) a)⟩
  · refine lt_of_coeff F h.hub h.lo h.hi ?_
    rwa [← F.coeff4 h4 s4, ← (F.coeff5 h5 s5).2.1]

theorem _root_.MinimalityExtra.viewAlongAHubFaceLocally : ViewAlongAHubFaceLocally := by
  intro x u b₂ b₃ d' D' c₁ c₂ e' E' h hm a4 a5 h5 s5 h4 s4 hT hb
  obtain ⟨m, hm, m0⟩ := hm
  have hS : Solid x := fun t ht => by
    by_cases h0 : t = {0, 2, 5}
    · exact ⟨m, h0 ▸ hm⟩
    · have : t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 3, 5}, {0, 3, 6}, {1, 3, 6}} : Finset (Finset (Fin 7))) ∨ t ∈ ({{1, 2, 3}, {1, 2, 4}, {2, 3, 5}} : Finset (Finset (Fin 7))) := by
        revert h0; revert t; decide +kernel
      rcases this with h1 | h1
      · obtain ⟨m, hm, -⟩ := h.1 t h1; exact ⟨m, hm⟩
      · obtain ⟨m, hm, -⟩ := h.2 t h1; exact ⟨m, hm⟩
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := F.coeff5 h5 s5
  obtain rfl := F.coeff4 h4 s4
  obtain ⟨K, K0, k⟩ := F.signs.2.2.1 m hm
  have z : d 1 * -⟪g, u⟫ + b 1 3 * -⟪e, u⟫ = 0 := by rw [k u] at m0; exact (mul_eq_zero.1 m0).resolve_left K0.ne'
  have M := F.most h (by decide +kernel) (by decide +kernel)
  have d0 := F.T.ci.d0
  have mm : 0 < ⟪m, m⟫ := real_inner_self_pos.2 fun h0 => by
    have := off hm 1 0
    rw [h0, inner_zero_left] at this; exact lt_irrefl _ this
  have dist : 0 < d 1 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) - -⟪e, u⟫ - (b 1 3 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) + -⟪g, u⟫) := by
    refine pos_of_mul_pos_right (a := d 1) ?_ d0.le
    have := mul_pos (sub_pos.2 hT) M.E1
    linarith
  by_contra hN
  have c : Tendsto (fun t : ℝ => u + t • m) (𝓝[>] 0) (𝓝 u) := by
    have : Continuous fun t : ℝ => u + t • m := by fun_prop
    have := this.tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ev := (((near_most M).and (near (G := fun w => -E2 d e f g w) (by unfold E2; fun_prop) (neg_pos.2 (F.E2_neg h (by decide))))).and ((near_lt a4).and (near_lt a5))).and
    (near (G := fun w => d 1 * (-⟪e, w⟫ + -⟪f, w⟫ + -⟪g, w⟫) - -⟪e, w⟫ - (b 1 3 * (-⟪e, w⟫ + -⟪f, w⟫ + -⟪g, w⟫) + -⟪g, w⟫)) (by fun_prop) dist)
  obtain ⟨t, ⟨⟨⟨w1, w2⟩, w3, w4⟩, w5⟩, t0⟩ := ((c.eventually ev).and self_mem_nhdsWithin).exists
  have t0 : 0 < t := t0
  have r13 := pos_of K0 (k (u + t • m)) (by rw [inner_add_right, m0, zero_add, real_inner_smul_right]; exact mul_pos t0 mm)
  have R : Rising x d b e f g (u + t • m) := ⟨⟨w1, r13⟩, neg_pos.1 w2, w3, w4⟩
  have o1 := lt_of_coeff F R.hub w3 w4 hb
  obtain ⟨o2, o3⟩ := R.low hS F hN o1
  exact hN (pentagon_level hS F R.hub R.E2 w3 w4 o1 (o3.trans w3) (by linarith))

end Minimality.HubInFront
