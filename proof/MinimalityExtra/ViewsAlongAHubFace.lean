module

public import MinimalityExtra.TwoCloseOuterFaces
public import MinimalityExtra.PathInTheBasePlane

/-!
# Views in the plane of a face at the hub of a tetrahedron with three caps

Proofs of `TricappedNopertsHaveOrderedProductsWithACorner` and `TricappedWithViewsAlongAHubFaceIsLocallyRupert`. The notation is that of `MinimalityExtra.HubInFront`: The numbers of the caps are `d` and `b`, and `e`, `f`, `g` are the coordinates of a view.
We look along `ray x y z = y m - l + z w`, where `l`, `m`, `w` are the vectors from the hub to `1`, `2`, `3`. For `z = b 1 3 / d 1` this is parallel to the face `025`.

* `Cell`, `outline_six`, `outline_five`: The outlines `3 1 4 2 0 5` and `3 1 4 2 5`, for `z` on the two sides of this value.
* `level`, `unimodal`, `unimodal'`: The level line, and the unimodal views. `near_line`: One of them is possible next to a view on the line.
* `tie`, `last_two`: The last tie on a segment of views. `isLocallyRupert_of_line`: The theorem for a segment of the line.
* `Close`: The condition for the outer face `124`. `guard`: Inequalities between the numbers of the caps. `products`: The products with `w`. `lower_end`: The comparison at the lower end of the line.
* `isLocallyRupert_of_end`: The second theorem for the numbers `d` and `b`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.ViewsAlongAHubFace

open Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g : ℝ³} {y z : ℝ}

/-! ### The views and their outlines -/

/-- The view `y m - l + z w`, where `l`, `m`, `w` are the vectors from the hub to `1`, `2`, `3`. -/
noncomputable def ray (x : Fin 7 → ℝ³) (y z : ℝ) : ℝ³ := y • (x 2 - x 0) - (x 1 - x 0) + z • (x 3 - x 0)

theorem inner_ray (m : ℝ³) (y z : ℝ) : ⟪m, ray x y z⟫ = y * ⟪m, x 2 - x 0⟫ - ⟪m, x 1 - x 0⟫ + z * ⟪m, x 3 - x 0⟫ := by
  rw [ray, inner_add_right, inner_sub_right m (y • _), real_inner_smul_right, real_inner_smul_right]

theorem coords (F : Frame x d b e f g) (y z : ℝ) : ⟪e, ray x y z⟫ = -1 ∧ ⟪f, ray x y z⟫ = y ∧ ⟪g, ray x y z⟫ = z := by
  simp only [inner_ray, F.e1, F.e2, F.e3, F.f1, F.f2, F.f3, F.g1, F.g2, F.g3]
  exact ⟨by ring, by ring, by ring⟩

/-- The faces `035`, `136`, `024` are hidden, and `124` is visible. The other faces follow, except `025`. -/
structure Cell (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (y z : ℝ) : Prop where
  h035 : b 1 2 < d 1 * y
  h124 : z < d 3 * (y + z - 1)
  h136 : d 2 * (y + z - 1) < y
  h024 : d 3 < b 3 1 * z

theorem Cell.pos (C : Cell d b y z) (F : Frame x d b e f g) : 0 < y ∧ 0 < z ∧ 0 < y + z - 1 := by
  have z0 : 0 < z := pos_of_mul_pos_right (F.T.ck.d0.trans C.h024) F.T.ck.b0.le
  exact ⟨pos_of_mul_pos_right (F.T.ci.b0.trans C.h035) F.T.ci.d0.le, z0, pos_of_mul_pos_right (z0.trans C.h124) F.T.ck.d0.le⟩

/-- The three sides of the outline next to `3`, `1`, `4`, `2`, and the side `53`. -/
theorem sides (hS : Solid x) (F : Frame x d b e f g) (C : Cell d b y z) :
    Side x (ray x y z) 3 1 ∧ Side x (ray x y z) 1 4 ∧ Side x (ray x y z) 4 2 ∧ Side x (ray x y z) 5 3 := by
  obtain ⟨y0, z0, s0⟩ := C.pos F
  obtain ⟨ce, cf, cg⟩ := coords F y z
  obtain ⟨s1, s2, -, -, -, s6, s7, s8, s9, s10⟩ := F.signs
  obtain ⟨m1, n1⟩ := hS {1, 2, 3} (by decide)
  obtain ⟨m2, n2⟩ := hS {0, 3, 5} (by decide)
  obtain ⟨m6, n6⟩ := hS {0, 2, 4} (by decide)
  obtain ⟨m7, n7⟩ := hS {0, 1, 4} (by decide)
  obtain ⟨m8, n8⟩ := hS {2, 3, 5} (by decide)
  obtain ⟨m9, n9⟩ := hS {1, 3, 6} (by decide)
  obtain ⟨m10, n10⟩ := hS {1, 2, 4} (by decide)
  obtain ⟨K1, K10, k1⟩ := s1 _ n1
  obtain ⟨K2, K20, k2⟩ := s2 _ n2
  obtain ⟨K6, K60, k6⟩ := s6 _ n6
  obtain ⟨K7, K70, k7⟩ := s7 _ n7
  obtain ⟨K8, K80, k8⟩ := s8 _ n8
  obtain ⟨K9, K90, k9⟩ := s9 _ n9
  obtain ⟨K10', K100, k10⟩ := s10 _ n10
  have p1 : 0 < ⟪m1, ray x y z⟫ := by rw [k1, ce, cf, cg]; linarith [mul_pos K10 s0]
  have p2 : ⟪m2, ray x y z⟫ < 0 := by rw [k2, ce, cf]; linarith [mul_pos K20 (sub_pos.2 C.h035)]
  have p6 : ⟪m6, ray x y z⟫ < 0 := by rw [k6, ce, cg]; linarith [mul_pos K60 (sub_pos.2 C.h024)]
  have p7 : ⟪m7, ray x y z⟫ < 0 := by rw [k7, cf, cg]; linarith [mul_pos K70 (add_pos (mul_pos F.T.ck.d0 y0) (mul_pos F.T.ck.b1 z0))]
  have p8 : 0 < ⟪m8, ray x y z⟫ := by rw [k8, ce, cf, cg]; linarith [mul_pos K80 (add_pos (mul_pos F.T.ci.d0 s0) one_pos)]
  have p9 : ⟪m9, ray x y z⟫ < 0 := by rw [k9, E2, ce, cf, cg]; linarith [mul_pos K90 (sub_pos.2 C.h136)]
  have p10 : 0 < ⟪m10, ray x y z⟫ := by rw [k10, ce, cf, cg]; linarith [mul_pos K100 (sub_pos.2 C.h124)]
  exact ⟨side n1 n9 p1 p9 3 1, side n10 n7 p10 p7 1 4, side n10 n6 p10 p6 4 2, side n8 n2 p8 p2 5 3⟩

theorem ray_ne (F : Frame x d b e f g) (y z : ℝ) : ray x y z ≠ 0 := fun h => by
  have := (coords F y z).1
  rw [h, inner_zero_right] at this; linarith

/-- The face `025` is visible: The outline is `3 1 4 2 0 5`. -/
theorem outline_six (hS : Solid x) (F : Frame x d b e f g) (C : Cell d b y z) (h : d 1 * z < b 1 3) : HasOutline x (ray x y z) ![3, 1, 4, 2, 0, 5] := by
  obtain ⟨o1, o2, o3, o4⟩ := sides hS F C
  obtain ⟨ce, cf, cg⟩ := coords F y z
  obtain ⟨-, s2, s3, -, -, s6, -⟩ := F.signs
  obtain ⟨m2, n2⟩ := hS {0, 3, 5} (by decide)
  obtain ⟨m3, n3⟩ := hS {0, 2, 5} (by decide)
  obtain ⟨m6, n6⟩ := hS {0, 2, 4} (by decide)
  obtain ⟨K2, K20, k2⟩ := s2 _ n2
  obtain ⟨K3, K30, k3⟩ := s3 _ n3
  obtain ⟨K6, K60, k6⟩ := s6 _ n6
  have p2 : ⟪m2, ray x y z⟫ < 0 := by rw [k2, ce, cf]; linarith [mul_pos K20 (sub_pos.2 C.h035)]
  have p3 : 0 < ⟪m3, ray x y z⟫ := by rw [k3, ce, cg]; linarith [mul_pos K30 (sub_pos.2 h)]
  have p6 : ⟪m6, ray x y z⟫ < 0 := by rw [k6, ce, cg]; linarith [mul_pos K60 (sub_pos.2 C.h024)]
  refine ⟨ray_ne F y z, fun l => ?_⟩
  fin_cases l
  exacts [o1, o2, o3, side n3 n6 p3 p6 2 0, side n3 n2 p3 p2 0 5, o4]

/-- The face `025` is hidden: The outline is `3 1 4 2 5`. -/
theorem outline_five (hS : Solid x) (F : Frame x d b e f g) (C : Cell d b y z) (h : b 1 3 < d 1 * z) : HasOutline x (ray x y z) ![3, 1, 4, 2, 5] := by
  obtain ⟨o1, o2, o3, o4⟩ := sides hS F C
  obtain ⟨-, -, s0⟩ := C.pos F
  obtain ⟨ce, cf, cg⟩ := coords F y z
  obtain ⟨-, -, s3, -, -, -, -, s8, -⟩ := F.signs
  obtain ⟨m3, n3⟩ := hS {0, 2, 5} (by decide)
  obtain ⟨m8, n8⟩ := hS {2, 3, 5} (by decide)
  obtain ⟨K3, K30, k3⟩ := s3 _ n3
  obtain ⟨K8, K80, k8⟩ := s8 _ n8
  have p3 : ⟪m3, ray x y z⟫ < 0 := by rw [k3, ce, cg]; linarith [mul_pos K30 (sub_pos.2 h)]
  have p8 : 0 < ⟪m8, ray x y z⟫ := by rw [k8, ce, cf, cg]; linarith [mul_pos K80 (add_pos (mul_pos F.T.ci.d0 s0) one_pos)]
  refine ⟨ray_ne F y z, fun l => ?_⟩
  fin_cases l
  exacts [o1, o2, o3, side n8 n3 p8 p3 2 5, o4]

/-! ### The patterns -/

/-- **The level line.** The level of `3` leaves the shadow through the side `20`. -/
theorem level (hS : Solid x) (F : Frame x d b e f g) (C : Cell d b y z) (h : d 1 * z < b 1 3) (z1 : z ≤ 1) (far : b 1 3 - d 1 * z ≤ D d b 1 2 3) (h1 : ⟪x 3 - x 0, ray x y z⟫ < ⟪x 1 - x 0, ray x y z⟫)
    (h2 : ⟪x 3 - x 0, ray x y z⟫ < ⟪x 2 - x 0, ray x y z⟫) (h4 : ⟪x 3 - x 0, ray x y z⟫ < ⟪x 4 - x 0, ray x y z⟫) (h0 : 0 < ⟪x 3 - x 0, ray x y z⟫)
    (h5 : ⟪x 5 - x 0, ray x y z⟫ < ⟪x 3 - x 0, ray x y z⟫) : IsLocallyRupert (univ.image x) := by
  obtain ⟨ce, cf, cg⟩ := coords F y z
  have L : ∀ a c : Fin 7, ⟪x a - x 0, ray x y z⟫ < ⟪x c - x 0, ray x y z⟫ → ⟪ray x y z, x a⟫ < ⟪ray x y z, x c⟫ := fun a c h => by
    rw [real_inner_comm, real_inner_comm (x c)]; exact inner_lt h
  have q : ∀ l : ℝ³, ⟪z • e + g, l⟫ = z * ⟪e, l⟫ + ⟪g, l⟫ := fun l => by rw [inner_add_left, real_inner_smul_left]
  have q5 : D d b 1 2 3 * ⟪z • e + g, x 5 - x 0⟫ = b 1 3 - d 1 * z := by
    rw [F.T.ci.inner, q, q, q, F.e1, F.e2, F.e3, F.g1, F.g2, F.g3]; ring
  have q5' : ⟪z • e + g, x 5 - x 0⟫ ≤ 1 := le_of_mul_le_mul_left (a := D d b 1 2 3) (by rw [q5, mul_one]; exact far) F.T.ci.D0
  refine HubInFront.level (k := 5) (a := 3) (g := z • e + g) (r := ![3, 1, 4, 2, 0, 5]) (by decide) (outline_six hS F C h) (by norm_num) (by norm_num)
    (fun l l1 l2 => ?_) (fun l l1 l2 => ?_) (by rw [q, ce, cg]; ring) ?_ ?_ ?_ ?_
  · interval_cases l
    exacts [L 3 1 h1, L 3 4 h4, L 3 2 h2]
  · interval_cases l
    exacts [L 0 3 (by simpa using h0), L 5 3 h5]
  · show ⟪z • e + g, x 0 - x 2⟫ = 0
    rw [diff, q, q, F.e2, F.g2]; simp
  · show 0 < ⟪z • e + g, x 3 - x 2⟫
    rw [diff, q, q, F.e2, F.g2, F.e3, F.g3]; norm_num
  · show ⟪z • e + g, x 1 - x 3⟫ ≤ 0
    rw [diff, q, q, F.e1, F.g1, F.e3, F.g3]; linarith
  · show ⟪z • e + g, x 5 - x 3⟫ ≤ 0
    rw [diff, q (x 3 - x 0), F.e3, F.g3]; linarith

/-- **Unimodal.** The vertices `3`, `5`, `2` have a higher neighbor. -/
theorem unimodal (hS : Solid x) (F : Frame x d b e f g) (C : Cell d b y z) (h : b 1 3 < d 1 * z) (h1 : ⟪x 3 - x 0, ray x y z⟫ < ⟪x 1 - x 0, ray x y z⟫)
    (h2 : ⟪x 2 - x 0, ray x y z⟫ < ⟪x 4 - x 0, ray x y z⟫) (h5 : ⟪x 5 - x 0, ray x y z⟫ < ⟪x 3 - x 0, ray x y z⟫) : IsLocallyRupert (univ.image x) := by
  refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) (outline_five hS F C h) 1 fun l l1 l2 => ?_
  fin_cases l
  exacts [Or.inr (inner_lt (a := 3) (c := 1) h1), absurd rfl l1, absurd rfl l2, Or.inl (inner_lt (a := 2) (c := 4) h2), Or.inr (inner_lt (a := 5) (c := 3) h5)]

/-- **Unimodal.** The heights rise from `3` to `1` and `4`, and from `5` to `2`. -/
theorem unimodal' (hS : Solid x) (F : Frame x d b e f g) (C : Cell d b y z) (h : b 1 3 < d 1 * z) (h1 : ⟪x 3 - x 0, ray x y z⟫ < ⟪x 1 - x 0, ray x y z⟫)
    (h4 : ⟪x 1 - x 0, ray x y z⟫ < ⟪x 4 - x 0, ray x y z⟫) (h5 : ⟪x 5 - x 0, ray x y z⟫ < ⟪x 2 - x 0, ray x y z⟫) : IsLocallyRupert (univ.image x) := by
  refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) (outline_five hS F C h) 2 fun l l1 l2 => ?_
  fin_cases l
  exacts [Or.inr (inner_lt (a := 3) (c := 1) h1), Or.inr (inner_lt (a := 1) (c := 4) h4), absurd rfl l1, absurd rfl l2, Or.inl (inner_lt (a := 5) (c := 2) h5)]

/-! ### Next to the line -/

/-- The caps `4` and `5` in the coordinates of the proof: `X = h 1 - h 3`, `Y = h 2 - h 3`, `Z = h 3` for a linear function `h`. -/
theorem caps (F : Frame x d b e f g) (m : ℝ³) :
    D d b 3 1 2 * (⟪x 4 - x 0, m⟫ - ⟪x 3 - x 0, m⟫) = b 3 1 * (⟪x 1 - x 0, m⟫ - ⟪x 3 - x 0, m⟫) + b 3 2 * (⟪x 2 - x 0, m⟫ - ⟪x 3 - x 0, m⟫) - ⟪x 3 - x 0, m⟫ ∧
    D d b 1 2 3 * (⟪x 3 - x 0, m⟫ - ⟪x 5 - x 0, m⟫) = ⟪x 3 - x 0, m⟫ + d 1 * (⟪x 1 - x 0, m⟫ - ⟪x 3 - x 0, m⟫) - b 1 2 * (⟪x 2 - x 0, m⟫ - ⟪x 3 - x 0, m⟫) := by
  have h4 := F.T.ck.inner m
  have h5 := F.T.ci.inner m
  simp only [real_inner_comm _ m] at h4 h5
  have e4 : D d b 3 1 2 = 1 - d 3 + b 3 1 + b 3 2 := rfl
  have e5 : D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 := rfl
  constructor
  · rw [mul_sub, h4, e4]; ring
  · rw [mul_sub, h5, e5]; ring

/-- The numbers of the cap `5`. -/
theorem cap (F : Frame x d b e f g) : IsCapWithNumbers x 1 2 3 5 (d 1) (b 1 2) (b 1 3) := by
  have h := F.T.ci.eq
  rw [show D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 from rfl] at h
  unfold IsCapWithNumbers
  linear_combination (norm := module) (-1 : ℝ) • h

/-- **A view on the line.** `1` and `4` are above `3`, and `3` is above the hub. If `5` is below `3` or `4` is above `1`, then one of the patterns is possible after a small tilt. -/
theorem near_line (hS : Solid x) (F : Frame x d b e f g) (hz : d 1 * z = b 1 3) (C : Cell d b y z) (h13 : b 1 3 ≤ d 1) (hj : d 1 ≤ 1 + b 1 3)
    (h1 : ⟪x 3 - x 0, ray x y z⟫ < ⟪x 1 - x 0, ray x y z⟫) (h4 : ⟪x 3 - x 0, ray x y z⟫ < ⟪x 4 - x 0, ray x y z⟫)
    (h0 : 0 < ⟪x 3 - x 0, ray x y z⟫) (h : ⟪x 5 - x 0, ray x y z⟫ < ⟪x 3 - x 0, ray x y z⟫ ∨ ⟪x 1 - x 0, ray x y z⟫ < ⟪x 4 - x 0, ray x y z⟫) : IsLocallyRupert (univ.image x) := by
  have d1 := F.T.ci.d0
  have z1 : z ≤ 1 := le_of_mul_le_mul_left (by linarith) d1
  have tilt : ∀ (p : Fin 7) (δ : ℝ), ⟪x p - x 0, ray x y (z + δ)⟫ = ⟪x p - x 0, ray x y z⟫ + δ * ⟪x p - x 0, x 3 - x 0⟫ := fun p δ => by rw [inner_ray, inner_ray]; ring
  have cell : ∀ s : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Cell d b y (z + s * ε) := fun s => by
    filter_upwards [ev0 (f := fun ε => d 3 * (y + (z + s * ε) - 1) - (z + s * ε)) (by fun_prop) (by simpa using C.h124),
      ev0 (f := fun ε => y - d 2 * (y + (z + s * ε) - 1)) (by fun_prop) (by simpa using C.h136),
      ev0 (f := fun ε => b 3 1 * (z + s * ε) - d 3) (by fun_prop) (by simpa using C.h024)] with ε e1 e2 e3
    exact ⟨C.h035, by linarith, by linarith, by linarith⟩
  have ev : ∀ (s : ℝ) (p q : Fin 7), ⟪x p - x 0, ray x y z⟫ < ⟪x q - x 0, ray x y z⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪x p - x 0, ray x y (z + s * ε)⟫ < ⟪x q - x 0, ray x y (z + s * ε)⟫ := fun s p q h => by
    filter_upwards [ev0 (f := fun ε => ⟪x q - x 0, ray x y z⟫ + s * ε * ⟪x q - x 0, x 3 - x 0⟫ - (⟪x p - x 0, ray x y z⟫ + s * ε * ⟪x p - x 0, x 3 - x 0⟫)) (by fun_prop) (by simpa using h)] with ε e1
    rw [tilt, tilt]; linarith
  have l0 : ∀ m : ℝ³, ⟪x 0 - x 0, m⟫ = 0 := fun m => by simp
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  by_cases h5 : ⟪x 5 - x 0, ray x y z⟫ < ⟪x 3 - x 0, ray x y z⟫
  · rcases lt_or_ge ⟪x 3 - x 0, ray x y z⟫ ⟪x 2 - x 0, ray x y z⟫ with h2 | h2
    · have far := ev0 (f := fun ε => D d b 1 2 3 - (b 1 3 - d 1 * (z + -1 * ε))) (by fun_prop) (by simp only [mul_zero, add_zero]; linarith [F.T.ci.D0])
      obtain ⟨ε, ⟨c, e1, e2⟩, ⟨e4, e5⟩, e3, e6, e0⟩ := (((cell (-1)).and ((ev (-1) 3 1 h1).and (ev (-1) 3 2 h2))).and (((ev (-1) 3 4 h4).and (ev (-1) 5 3 h5)).and
        ((ev (-1) 0 3 (by rw [l0]; exact h0)).and (far.and pos)))).exists
      rw [l0] at e3
      exact level hS F c (by linarith [mul_pos d1 e0]) (by linarith) (by linarith) e1 e2 e4 e3 e5
    · obtain ⟨ε, ⟨c, e1⟩, ⟨e2, e5⟩, e0⟩ := (((cell 1).and (ev 1 3 1 h1)).and (((ev 1 2 4 (h2.trans_lt h4)).and (ev 1 5 3 h5)).and pos)).exists
      exact unimodal hS F c (by linarith [mul_pos d1 e0]) e1 e2 e5
  · have k := (caps F (ray x y z)).2
    have k5 := mul_nonneg F.T.ci.D0.le (sub_nonneg.2 (not_lt.1 h5))
    have a2 := mul_pos d1 (sub_pos.2 h1)
    -- `2` is above `3`
    have h2 : 0 < ⟪x 2 - x 0, ray x y z⟫ - ⟪x 3 - x 0, ray x y z⟫ := pos_of_mul_pos_right (a := b 1 2) (by linarith) F.T.ci.b0.le
    have h52 : ⟪x 5 - x 0, ray x y z⟫ < ⟪x 2 - x 0, ray x y z⟫ := by
      refine lt_of_mul_lt_mul_left (a := D d b 1 2 3) ?_ F.T.ci.D0.le
      have e5 : D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 := rfl
      have a1 := mul_nonneg (sub_nonneg.2 hj) (h0.trans (sub_pos.1 h2)).le
      have a3 := mul_nonneg (sub_nonneg.2 h13) h0.le
      rw [e5] at k ⊢
      linarith
    obtain ⟨ε, ⟨c, e1⟩, ⟨e4, e5⟩, e0⟩ := (((cell 1).and (ev 1 3 1 h1)).and (((ev 1 1 4 (h.resolve_left h5)).and (ev 1 5 2 h52)).and pos)).exists
    exact unimodal' hS F c (by linarith [mul_pos d1 e0]) e1 e4 e5

/-- **A tie.** Here `X`, `Y` are the heights of `1`, `2` above `3`, and `Z` is the height of `3`. If `1` or `4` has the height of `3`, then `5` is below `3`, or `4` is above `1`. -/
theorem tie {d₁ b₁₂ b₃₁ b₃₂ X Y Z D₃ : ℝ} (d0 : 0 < d₁) (p0 : 0 < b₁₂) (b0 : 0 < b₃₁) (hb : b₁₂ < b₃₂) (X0 : 0 ≤ X) (Z0 : 0 < Z) (V0 : 0 ≤ b₃₁ * X + b₃₂ * Y - Z)
    (h : X = 0 ∨ b₃₁ * X + b₃₂ * Y - Z = 0) : 0 < Z + d₁ * X - b₁₂ * Y ∨ D₃ * X < b₃₁ * X + b₃₂ * Y - Z := by
  by_contra hn
  push Not at hn
  obtain ⟨n1, n2⟩ := hn
  have Y0 : 0 < Y := pos_of_mul_pos_right (a := b₁₂) (by linarith [mul_nonneg d0.le X0]) p0.le
  have big : b₃₁ * X + b₃₂ * Y - Z = 0 → False := fun h => by
    linarith [mul_nonneg (add_pos d0 b0).le X0, mul_pos (sub_pos.2 hb) Y0]
  rcases h with h | h
  · rw [h, mul_zero] at n2
    exact big (by rw [h] at V0 ⊢; linarith)
  · exact big h

/-! ### The last tie on a segment -/

/-- A linear function that is positive at the end `1` is positive after some `s`, and it is `0` at `s`, or `s = 0`. -/
theorem last {p q : ℝ} (hq : 0 < q) : ∃ s, 0 ≤ s ∧ s < 1 ∧ 0 ≤ (1 - s) * p + s * q ∧ (s = 0 ∨ (1 - s) * p + s * q = 0) := by
  rcases le_or_gt 0 p with h | h
  · exact ⟨0, le_rfl, one_pos, by simpa using h, Or.inl rfl⟩
  · have k : 0 < q - p := by linarith
    obtain ⟨s, hs⟩ : ∃ s, s * (q - p) = -p := ⟨_, div_mul_cancel₀ _ k.ne'⟩
    have e : (1 - s) * p + s * q = 0 := by linarith
    exact ⟨s, (pos_of_mul_pos_left (by rw [hs]; linarith) k.le).le, lt_of_mul_lt_mul_right (a := q - p) (by linarith) k.le, e.ge, Or.inr e⟩

theorem after {p q s t : ℝ} (hq : 0 < q) (h : 0 ≤ (1 - s) * p + s * q) (st : s < t) (t1 : t ≤ 1) : 0 < (1 - t) * p + t * q := by
  have e : (1 - s) * ((1 - t) * p + t * q) = (1 - t) * ((1 - s) * p + s * q) + (t - s) * q := by ring
  have k1 := mul_nonneg (sub_nonneg.2 t1) h
  have k2 := mul_pos (sub_pos.2 st) hq
  exact pos_of_mul_pos_right (a := 1 - s) (by rw [e]; linarith) (by linarith)

theorem last_two {p q p' q' : ℝ} (hq : 0 < q) (hq' : 0 < q') : ∃ s, 0 ≤ s ∧ s < 1 ∧ 0 ≤ (1 - s) * p + s * q ∧ 0 ≤ (1 - s) * p' + s * q' ∧
    (s = 0 ∨ (1 - s) * p + s * q = 0 ∨ (1 - s) * p' + s * q' = 0) := by
  obtain ⟨s, s0, s1, a, h⟩ := last (p := p) hq
  obtain ⟨t, t0, t1, a', h'⟩ := last (p := p') hq'
  rcases lt_trichotomy s t with l | rfl | l
  · exact ⟨t, t0, t1, (after hq a l t1.le).le, a', h'.imp id Or.inr⟩
  · exact ⟨s, s0, s1, a, a', h.imp id Or.inl⟩
  · exact ⟨s, s0, s1, a, (after hq' a' l s1.le).le, h.imp id Or.inl⟩

theorem inside {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p ≠ 0 ∨ q ≠ 0) (t0 : 0 < t) (t1 : t < 1) : 0 < (1 - t) * p + t * q := by
  have k1 := mul_nonneg (sub_pos.2 t1).le hp
  have k2 := mul_nonneg t0.le hq
  rcases h with h | h
  · linarith [mul_pos (sub_pos.2 t1) (lt_of_le_of_ne hp h.symm)]
  · linarith [mul_pos t0 (lt_of_le_of_ne hq h.symm)]

/-! ### The line -/

/-- The view `ray x y z` is in the closed cell, except for the face `024`. -/
structure Closed (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (y z : ℝ) : Prop where
  h035 : b 1 2 ≤ d 1 * y
  h124 : z * (1 - d 3) ≤ (y - 1) * d 3
  h136 : (d 2 - 1) * y ≤ (1 - z) * d 2

theorem mix (m : ℝ³) (y₀ y₁ z t : ℝ) : ⟪m, ray x ((1 - t) * y₀ + t * y₁) z⟫ = (1 - t) * ⟪m, ray x y₀ z⟫ + t * ⟪m, ray x y₁ z⟫ := by
  simp only [inner_ray]; ring

/-- **The line.** At `y₀` the vertex `1` is not above `3`, and at `y₁` the vertices `1` and `4` are above `3`. -/
theorem isLocallyRupert_of_line (hS : Solid x) (F : Frame x d b e f g) (hz : d 1 * z = b 1 3) (z1 : z < 1) {y₀ y₁ : ℝ} (ne : y₀ ≠ y₁) (C₀ : Closed d b y₀ z) (C₁ : Closed d b y₁ z)
    (hj : d 1 ≤ 1 + b 1 3) (hb : b 1 2 < b 3 2) (z₀ : 0 < ⟪x 3 - x 0, ray x y₀ z⟫) (z₁ : 0 < ⟪x 3 - x 0, ray x y₁ z⟫)
    (h0 : ⟪x 1 - x 0, ray x y₀ z⟫ ≤ ⟪x 3 - x 0, ray x y₀ z⟫) (h1 : ⟪x 3 - x 0, ray x y₁ z⟫ < ⟪x 1 - x 0, ray x y₁ z⟫) (h4 : ⟪x 3 - x 0, ray x y₁ z⟫ < ⟪x 4 - x 0, ray x y₁ z⟫) :
    IsLocallyRupert (univ.image x) := by
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have d3 := F.T.ck.d0
  have D1 := F.T.ci.D0
  have D3 := F.T.ck.D0
  have ne' : y₁ - y₀ ≠ 0 := sub_ne_zero.2 ne.symm
  -- the views between the ends
  have cell : ∀ t, 0 < t → t < 1 → Cell d b ((1 - t) * y₀ + t * y₁) z := fun t t0 t1 => by
    have k1 := inside (sub_nonneg.2 C₀.h035) (sub_nonneg.2 C₁.h035) (by
      by_contra hn; push Not at hn
      exact ne' ((mul_eq_zero.1 (by linarith [hn.1, hn.2] : d 1 * (y₁ - y₀) = 0)).resolve_left d1.ne')) t0 t1
    have k2 := inside (sub_nonneg.2 C₀.h124) (sub_nonneg.2 C₁.h124) (by
      by_contra hn; push Not at hn
      exact ne' ((mul_eq_zero.1 (by linarith [hn.1, hn.2] : d 3 * (y₁ - y₀) = 0)).resolve_left d3.ne')) t0 t1
    have k3 := inside (sub_nonneg.2 C₀.h136) (sub_nonneg.2 C₁.h136) (by
      by_contra hn; push Not at hn
      have h := (mul_eq_zero.1 (by linarith [hn.1, hn.2] : (d 2 - 1) * (y₁ - y₀) = 0)).resolve_right ne'
      rw [h] at hn
      linarith [mul_pos (sub_pos.2 z1) d2, hn.1]) t0 t1
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    refine lt_of_mul_lt_mul_left (a := d 1) ?_ d1.le
    have := F.T.ik
    have e : d 1 * (b 3 1 * z) = b 1 3 * b 3 1 := by linear_combination b 3 1 * hz
    rw [e]; exact this
  obtain ⟨s, s0, s1, a1, a4, tie'⟩ := last_two (p := ⟪x 1 - x 0, ray x y₀ z⟫ - ⟪x 3 - x 0, ray x y₀ z⟫) (p' := ⟪x 4 - x 0, ray x y₀ z⟫ - ⟪x 3 - x 0, ray x y₀ z⟫)
    (sub_pos.2 h1) (sub_pos.2 h4)
  have m := fun p => mix (x := x) (x p - x 0) y₀ y₁ z
  -- the view with the last tie
  have key : ⟪x 5 - x 0, ray x ((1 - s) * y₀ + s * y₁) z⟫ < ⟪x 3 - x 0, ray x ((1 - s) * y₀ + s * y₁) z⟫ ∨
      ⟪x 1 - x 0, ray x ((1 - s) * y₀ + s * y₁) z⟫ < ⟪x 4 - x 0, ray x ((1 - s) * y₀ + s * y₁) z⟫ := by
    have Z0 : 0 < ⟪x 3 - x 0, ray x ((1 - s) * y₀ + s * y₁) z⟫ := by
      rw [m]; exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) z₀) (mul_nonneg s0 z₁.le)
    have A1 : 0 ≤ ⟪x 1 - x 0, ray x ((1 - s) * y₀ + s * y₁) z⟫ - ⟪x 3 - x 0, ray x ((1 - s) * y₀ + s * y₁) z⟫ := by rw [m, m]; linarith
    have A4 : 0 ≤ ⟪x 4 - x 0, ray x ((1 - s) * y₀ + s * y₁) z⟫ - ⟪x 3 - x 0, ray x ((1 - s) * y₀ + s * y₁) z⟫ := by rw [m, m]; linarith
    have T : ⟪x 1 - x 0, ray x ((1 - s) * y₀ + s * y₁) z⟫ - ⟪x 3 - x 0, ray x ((1 - s) * y₀ + s * y₁) z⟫ = 0 ∨
        ⟪x 4 - x 0, ray x ((1 - s) * y₀ + s * y₁) z⟫ - ⟪x 3 - x 0, ray x ((1 - s) * y₀ + s * y₁) z⟫ = 0 := by
      rcases tie' with rfl | h | h
      · refine Or.inl (le_antisymm ?_ A1)
        rw [m, m]; linarith
      · refine Or.inl ?_
        rw [m, m]; linarith
      · refine Or.inr ?_
        rw [m, m]; linarith
    obtain ⟨c4, c5⟩ := caps F (ray x ((1 - s) * y₀ + s * y₁) z)
    have V0 := mul_nonneg D3.le A4
    rw [c4] at V0
    refine (tie (D₃ := D d b 3 1 2) d1 F.T.ci.b0 F.T.ck.b0 hb A1 Z0 V0 (T.imp id fun h => by rw [← c4, h, mul_zero])).imp (fun h => ?_) fun h => ?_
    · rw [← c5] at h; linarith [pos_of_mul_pos_right h D1.le]
    · rw [← c4] at h; linarith [lt_of_mul_lt_mul_left h D3.le]
  -- a little after it
  have E : ∀ p : Fin 7, Continuous fun ε : ℝ => ⟪x p - x 0, ray x ((1 - (s + ε)) * y₀ + (s + ε) * y₁) z⟫ := fun p => by simp only [m]; fun_prop
  have key' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪x 5 - x 0, ray x ((1 - (s + ε)) * y₀ + (s + ε) * y₁) z⟫ < ⟪x 3 - x 0, ray x ((1 - (s + ε)) * y₀ + (s + ε) * y₁) z⟫ ∨
      ⟪x 1 - x 0, ray x ((1 - (s + ε)) * y₀ + (s + ε) * y₁) z⟫ < ⟪x 4 - x 0, ray x ((1 - (s + ε)) * y₀ + (s + ε) * y₁) z⟫ := by
    rcases key with h | h
    · filter_upwards [ev0 ((E 3).sub (E 5)) (by simpa using h)] with ε h'
      exact Or.inl (sub_pos.1 h')
    · filter_upwards [ev0 ((E 4).sub (E 1)) (by simpa using h)] with ε h'
      exact Or.inr (sub_pos.1 h')
  obtain ⟨ε, h, e1, e0⟩ := (key'.and ((ev0 (f := fun ε => 1 - (s + ε)) (by fun_prop) (by simpa using s1)).and self_mem_nhdsWithin)).exists
  replace e0 : 0 < ε := e0
  have t0 : 0 < s + ε := by linarith
  have t1 : s + ε < 1 := by linarith
  have st : s < s + ε := by linarith
  refine near_line hS F hz (cell _ t0 t1) (by linarith [mul_lt_mul_of_pos_left z1 d1]) hj ?_ ?_ ?_ h
  · have := after (sub_pos.2 h1) a1 st t1.le
    rw [m, m]; linarith
  · have := after (sub_pos.2 h4) a4 st t1.le
    rw [m, m]; linarith
  · rw [m]; exact inside z₀.le z₁.le (Or.inl z₀.ne') t0 t1

/-! ### The products with the corner `3` -/

/-- The inequalities between the products. Here `N = ⟪m, w⟫`, `a = ⟪l, w⟫ - N`, `V = ⟪w, w⟫ - N`. -/
theorem order_of_products {d₁ b₁₃ d₂ b₂₃ N a V : ℝ} (a0 : 0 < a) (h13 : b₁₃ ≤ d₁) (hb : b₂₃ < b₁₃) (b0 : 0 < b₂₃) (h2 : 1 ≤ d₂) (ne : b₁₃ < d₁ ∨ 1 < d₂)
    (u1 : N ≤ b₁₃ * V - d₁ * a) (u2 : b₂₃ * (V - a) + (d₂ - 1) * a ≤ N) : a < V ∧ 0 < N := by
  have h : a < V := by
    by_contra hn
    have k1 := mul_nonneg (sub_pos.2 hb).le (sub_nonneg.2 (not_lt.1 hn))
    have k2 := mul_pos (by rcases ne with h | h <;> linarith : 0 < d₁ + d₂ - 1 - b₁₃) a0
    linarith
  exact ⟨h, by linarith [mul_pos b0 (sub_pos.2 h), mul_nonneg (sub_nonneg.2 h2) a0.le]⟩

/-- The outer face `124` is closer to the hub than to `3`, or it has the same distance from both. In the second case there are two more conditions. -/
def Close (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) : Prop := d 3 < 1 ∨ d 3 = 1 ∧ b 1 2 < d 1 ∧ 1 ≤ d 2

theorem Close.le (h : Close d b) : d 3 ≤ 1 := h.elim le_of_lt fun h => h.1.le
theorem Close.lt_or (h : Close d b) : d 3 < 1 ∨ b 1 2 < d 1 := h.imp_right fun h => h.2.1

/-- Only one outer face is close to the hub. -/
theorem Close.d2 (h : Close d b) (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) : 1 ≤ d 2 :=
  h.elim (fun h3 => not_lt.1 fun h => hN (TwoCloseOuterFaces.isLocallyRupert_of_two hS F h12 h23 (Or.inr (Or.inr ⟨h, h3⟩)))) fun h => h.2.2

/-- The inequalities `b 2 3 < b 1 3` and `d 2 * d 3 < b 3 1`, also if `d 3 = 1`. -/
theorem guard (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : d 3 ≤ 1) (h3' : d 3 < 1 ∨ b 1 2 < d 1) :
    b 2 3 < b 1 3 ∧ d 2 * d 3 < b 3 1 := by
  have d1 := F.T.ci.d0
  have h2 := lt_of_fold F h12
  have h13 := (LevelOfACorner.ranking hS F hN h12 h23).1
  have lt : b 2 3 < b 1 3 := by
    have := mul_pos (sub_pos.2 ((div_lt_one F.T.cj.b0).2 h2)) (add_pos d1 F.T.cj.b0)
    linarith [not_similar hS F hN h12 h3 h3']
  refine ⟨lt, ?_⟩
  have k := not_lt.1 fun h => hN (LevelOfACorner.isLocallyRupert_of_unimodal' hS F h12 h23 h3 h3' h)
  refine lt_of_mul_lt_mul_left (a := d 1) ?_ d1.le
  have k1 := mul_lt_mul_of_pos_left F.T.jk d1
  have k2 := mul_le_mul_of_nonneg_left k F.T.cj.b1.le
  have k3 := mul_nonneg (mul_pos F.T.cj.b1 F.T.ck.b0).le (sub_nonneg.2 h13)
  have k4 := mul_pos (sub_pos.2 lt) F.T.ck.b0
  have k5 := mul_nonneg (sub_nonneg.2 h13) F.T.ck.b0.le
  linarith

/-- The products of the edges at the hub with `w = x 3 - x 0`. The last inequality says that `3` is above the hub in the view `ray x (1 - z) z`, for `z = b 1 3 / d 1`. -/
theorem products (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x))
    (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : Close d b) (ne : b 1 3 < d 1 ∨ 1 < d 2) :
    0 < ⟪x 2 - x 0, x 3 - x 0⟫ ∧ ⟪x 2 - x 0, x 3 - x 0⟫ < ⟪x 1 - x 0, x 3 - x 0⟫ ∧ ⟪x 1 - x 0, x 3 - x 0⟫ < ⟪x 3 - x 0, x 3 - x 0⟫ ∧
      d 1 * (⟪x 1 - x 0, x 3 - x 0⟫ - ⟪x 2 - x 0, x 3 - x 0⟫) < b 1 3 * (⟪x 3 - x 0, x 3 - x 0⟫ - ⟪x 2 - x 0, x 3 - x 0⟫) := by
  have h2 := h3.d2 hS F hN h12 h23
  obtain ⟨h13, -⟩ := LevelOfACorner.ranking hS F hN h12 h23
  obtain ⟨-, ⟨-, a0⟩, -, -, l2⟩ := PathInTheBasePlane.order F.T hS.injective hN h12 h13 h23
  have r6 := (cap_not_above_of_le hS F hN h3.le h3.lt_or l2).1
  have k5 := mul_le_mul_of_nonneg_left (cap_not_below hS F hN h3.le l2) F.T.ci.D0.le
  have k6 := mul_le_mul_of_nonneg_left (sub_le_sub_right r6 ⟪x 3 - x 0, x 0⟫) F.T.cj.D0.le
  rw [← inner_sub_right, ← inner_sub_right] at k6
  rw [F.T.ci.inner, real_inner_comm (x 1 - x 0), real_inner_comm (x 2 - x 0)] at k5
  rw [F.T.cj.inner, real_inner_comm (x 1 - x 0), real_inner_comm (x 2 - x 0)] at k6
  have e5 : D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 := rfl
  have e6 : D d b 2 1 3 = 1 - d 2 + b 2 1 + b 2 3 := rfl
  rw [e5] at k5
  rw [e6] at k6
  have u1 : ⟪x 2 - x 0, x 3 - x 0⟫ ≤ b 1 3 * (⟪x 3 - x 0, x 3 - x 0⟫ - ⟪x 2 - x 0, x 3 - x 0⟫) - d 1 * (⟪x 1 - x 0, x 3 - x 0⟫ - ⟪x 2 - x 0, x 3 - x 0⟫) := by linarith
  obtain ⟨q1, q2⟩ := order_of_products (sub_pos.2 a0) h13 (guard hS F hN h12 h23 h3.le h3.lt_or).1 F.T.cj.b1 h2 ne u1 (by linarith)
  exact ⟨q2, a0, by linarith, by linarith⟩

/-! ### The lower end of the line -/

/-- In the direction of the line in which the planes of `025` and `124` meet, `1` is not above `3`.

Why: Next to this view the outline is `3 1 2 5`, and the segment `23` is in front. -/
theorem lower_end (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (hz : d 1 * z = b 1 3) (z0 : 0 < z) (h3 : d 3 < 1) (hy : (y - 1) * d 3 = z * (1 - d 3)) (y1 : 1 < y)
    (h12 : b 1 2 ≤ d 1) (h136 : (d 2 - 1) * y < (1 - z) * d 2) : ⟪x 1 - x 0, ray x y z⟫ ≤ ⟪x 3 - x 0, ray x y z⟫ := by
  have d1 := F.T.ci.d0
  have tilt : ∀ (p : Fin 7) (δ : ℝ), ⟪x p - x 0, ray x y (z + δ)⟫ = ⟪x p - x 0, ray x y z⟫ + δ * ⟪x p - x 0, x 3 - x 0⟫ := fun p δ => by rw [inner_ray, inner_ray]; ring
  have c : Continuous fun ε : ℝ => ⟪x 3 - x 0, ray x y (z + ε)⟫ - ⟪x 1 - x 0, ray x y (z + ε)⟫ := by simp only [tilt]; fun_prop
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have := lim0 c (by
    filter_upwards [pos, ev0 (f := fun ε => y - d 2 * (y + (z + ε) - 1)) (by fun_prop) (by simp only [add_zero]; linarith)] with ε e0 e1
    have S0 : 0 < y + (z + ε) - 1 := by linarith
    obtain ⟨S, hS'⟩ : ∃ S, S * (y + (z + ε) - 1) = 1 := ⟨_, inv_mul_cancel₀ S0.ne'⟩
    have S1 : 0 < S := pos_of_mul_pos_left (by rw [hS']; exact one_pos) S0.le
    have e : TwoCloseOuterFaces.viewAt x (S * (z + ε)) (S * y) = S • ray x y (z + ε) := by
      rw [TwoCloseOuterFaces.viewAt, show 1 - S * (z + ε) - S * y = -S by linarith, ray]; module
    have r := TwoCloseOuterFaces.row_23 hS F hN (p := S * (z + ε)) (q := S * y) (by linarith) (by
      have := mul_nonneg S1.le (by linarith [mul_pos e0 (sub_pos.2 h3)] : 0 ≤ z + ε - d 3 * (y + (z + ε) - 1))
      linear_combination this - d 3 * hS') (by
      have := mul_nonneg S1.le e1.le
      linear_combination this - d 2 * hS') (by
      have := mul_pos S1 (by linarith [mul_lt_mul_of_pos_left y1 d1] : 0 < d 1 * y - b 1 2)
      linear_combination this + b 1 2 * hS') (by
      have := mul_pos S1 (mul_pos d1 e0)
      linear_combination this + b 1 3 * hS' - S * hz)
    rw [e, real_inner_smul_right] at r
    have r' := nonneg_of_mul_nonneg_right r S1
    rw [show x 3 - x 1 = (x 3 - x 0) - (x 1 - x 0) by abel, inner_sub_left] at r'
    exact r')
  simp only [add_zero] at this
  linarith

/-! ### The theorems -/

theorem isLocallyRupert_of_end (hS : Solid x) (F : Frame x d b e f g) (c2 : IsCapWithNumbers x 2 1 3 6 (d 2) (b 2 1) (b 2 3)) (c3 : IsCapWithNumbers x 3 1 2 4 (d 3) (b 3 1) (b 3 2))
    (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (hb : b 1 2 < b 3 2) (h3 : d 3 < 1) (hq : b 1 3 * (d 2 + d 3 - 1) < d 1 * d 3) {u : ℝ³}
    (hu : u = ((d 1 - b 1 3) * d 2) • (x 2 - x 0) + (d 2 - 1) • (b 1 3 • (x 3 - x 0) - d 1 • (x 1 - x 0))) (h1 : ⟪x 3 - x 0, u⟫ < ⟪x 1 - x 0, u⟫) (h4 : ⟪x 3 - x 0, u⟫ < ⟪x 4 - x 0, u⟫) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  have h2 : 1 ≤ d 2 := not_lt.1 fun h => hN (tricappedWithTwoCloseOuterFacesIsLocallyRupert x _ _ _ _ _ _ _ _ _ hS (cap F) c2 c3 h12 h23 (Or.inr (Or.inr ⟨h, h3⟩)))
  have d1 := F.T.ci.d0
  have d3 := F.T.ck.d0
  have b13 := F.T.ci.b1
  obtain ⟨z, hz⟩ : ∃ z, d 1 * z = b 1 3 := ⟨_, mul_div_cancel₀ _ d1.ne'⟩
  obtain ⟨y, hy⟩ : ∃ y, y * d 3 = z * (1 - d 3) := ⟨_, div_mul_cancel₀ _ d3.ne'⟩
  have z0 : 0 < z := pos_of_mul_pos_right (hz ▸ b13) d1.le
  have y0 : 0 < y := pos_of_mul_pos_left (hy ▸ mul_pos z0 (sub_pos.2 h3)) d3.le
  have hq' : z * (d 2 + d 3 - 1) < d 3 := by
    refine lt_of_mul_lt_mul_left (a := d 1) ?_ d1.le
    rw [← mul_assoc, hz]; exact hq
  have z1 : z < 1 := by
    by_contra hn
    linarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hn)) (by linarith : 0 ≤ d 2 + d 3 - 1)]
  have h13 : b 1 3 < d 1 := by linarith [mul_lt_mul_of_pos_left z1 d1]
  have h136 : (d 2 - 1) * (1 + y) < (1 - z) * d 2 := by
    refine lt_of_mul_lt_mul_right (a := d 3) ?_ d3.le
    linear_combination hq' + (d 2 - 1) * hy
  have hj : d 1 ≤ 1 + b 1 3 := by
    by_contra hn
    have k1 := mul_pos d1 F.T.ck.b1
    have k2 := mul_nonneg (by linarith : 0 ≤ d 1 - 1 - b 1 3) F.T.ck.b0.le
    exact hN (tricappedWithUnimodalViewAtTheLevelOfACornerIsLocallyRupert x _ _ _ _ _ _ _ _ _ hS (cap F) c2 c3 h12 h23 (Or.inl h3) (by linarith))
  obtain ⟨N0, a0, U0, G0⟩ := products hS F hN h12 h23 (Or.inl h3) (Or.inl h13)
  have Z : ∀ t, 1 < t → 0 < ⟪x 3 - x 0, ray x t z⟫ := fun t t1 => by
    refine pos_of_mul_pos_right (a := d 1) ?_ d1.le
    rw [inner_ray, real_inner_comm (x 2 - x 0), real_inner_comm (x 1 - x 0)]
    have k := mul_pos (mul_pos d1 (by linarith : 0 < t - 1 + z)) N0
    linear_combination k + G0 - (⟪x 3 - x 0, x 3 - x 0⟫ - ⟪x 2 - x 0, x 3 - x 0⟫) * hz
  have C₀ : Closed d b (1 + y) z := ⟨by linarith [mul_pos d1 y0], by linarith, h136.le⟩
  have low := lower_end hS F hN hz z0 h3 (y := 1 + y) (by linarith) (by linarith) h12 h136
  have go : ∀ t, 1 + y < t → (d 2 - 1) * t ≤ (1 - z) * d 2 → ⟪x 3 - x 0, ray x t z⟫ < ⟪x 1 - x 0, ray x t z⟫ → ⟪x 3 - x 0, ray x t z⟫ < ⟪x 4 - x 0, ray x t z⟫ → False := fun t ht k1 k2 k3 =>
    hN (isLocallyRupert_of_line hS F hz z1 ht.ne C₀ ⟨by linarith [mul_pos d1 (y0.trans (by linarith : y < t)), mul_lt_mul_of_pos_left (by linarith : 1 < t) d1],
      by linarith [mul_lt_mul_of_pos_left ht d3], k1⟩ hj hb (Z _ (by linarith)) (Z _ (by linarith)) low k2 k3)
  rcases h2.eq_or_lt with e2 | h2
  · -- the end is at infinity
    have e : u = (d 1 - b 1 3) • (x 2 - x 0) := by rw [hu, ← e2]; module
    have p := sub_pos.2 h13
    rw [e, real_inner_smul_right, real_inner_smul_right] at h1 h4
    have q1 := sub_pos.2 (lt_of_mul_lt_mul_left h1 p.le)
    have q4 := sub_pos.2 (lt_of_mul_lt_mul_left h4 p.le)
    obtain ⟨T, T0, T1, T2⟩ := exists_big q1 q4 (⟪x 3 - x 0, ray x (1 + y) z⟫ - ⟪x 1 - x 0, ray x (1 + y) z⟫) (⟪x 3 - x 0, ray x (1 + y) z⟫ - ⟪x 4 - x 0, ray x (1 + y) z⟫)
    rw [inner_ray, inner_ray] at T1 T2
    refine go (1 + y + T) (by linarith) ?_ ?_ ?_
    · rw [← e2]; linarith
    · rw [inner_ray, inner_ray]; linarith
    · rw [inner_ray, inner_ray]; linarith
  · have p := sub_pos.2 h2
    obtain ⟨t, ht⟩ : ∃ t, (d 2 - 1) * t = (1 - z) * d 2 := ⟨_, mul_div_cancel₀ _ p.ne'⟩
    have e : u = (d 1 * (d 2 - 1)) • ray x t z := by
      have e1 : (d 1 - b 1 3) * d 2 = d 1 * (d 2 - 1) * t := by linear_combination -d 1 * ht + d 2 * hz
      rw [hu, e1, ← hz, ray]; module
    rw [e, real_inner_smul_right, real_inner_smul_right] at h1 h4
    have q := mul_pos d1 p
    exact go t (lt_of_mul_lt_mul_left (by rw [ht]; exact h136) p.le) ht.le (lt_of_mul_lt_mul_left h1 q.le) (lt_of_mul_lt_mul_left h4 q.le)

theorem _root_.MinimalityExtra.tricappedNopertsHaveOrderedProductsWithACorner : TricappedNopertsHaveOrderedProductsWithACorner := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h12 h23 h3 ne hN g
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  exact products hS F hN h12 h23 h3 ne

theorem _root_.MinimalityExtra.tricappedWithViewsAlongAHubFaceIsLocallyRupert : TricappedWithViewsAlongAHubFaceIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h12 h23 hb h3 hq u h h1 h4
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  have H : ∀ a c : Fin 7, h a < h c → ⟪x a - x 0, u⟫ < ⟪x c - x 0, u⟫ := fun a c k => by
    rw [inner_sub_left, inner_sub_left, real_inner_comm u (x a), real_inner_comm u (x c)]; exact sub_lt_sub_right k _
  exact isLocallyRupert_of_end hS F c2 c3 h12 h23 hb h3 hq rfl (H 3 1 h1) (H 3 4 h4)

/-! ### An example -/

/-- An example for the second theorem. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[2, 1, 0], !₂[0, 0, 2], !₂[41 / 38, 2 / 19, -1 / 19], !₂[3 / 4, 7 / 8, 5 / 4], !₂[-4 / 7, -5 / 7, 4 / 7]]

theorem ex_solid : Solid ex := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], ex j⟫ = ⟪!₂[a, c, e], ex i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], ex j⟫ < ⟪!₂[a, c, e], ex i⟫)) →
      ∃ m, IsOuterNormal ex t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-1) (-2) ?_
  on_goal 2 => refine key _ 0 (-4) (-5) ?_
  on_goal 3 => refine key _ (-2) 4 (-33) ?_
  on_goal 4 => refine key _ (-5) 10 (-4) ?_
  on_goal 5 => refine key _ (-7) 6 0 ?_
  on_goal 6 => refine key _ (-5) 4 0 ?_
  on_goal 7 => refine key _ 2 (-2) 1 ?_
  on_goal 8 => refine key _ 2 (-2) (-1) ?_
  on_goal 9 => refine key _ 10 (-18) 5 ?_
  on_goal 10 => refine key _ 1 0 1 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [ex, inner3] <;> norm_num)

/-- The example satisfies the hypotheses of the second theorem. -/
theorem ex_isLocallyRupert : IsLocallyRupert (univ.image ex) := by
  have v : ((2 - 5 / 4 : ℝ) * (5 / 4)) • (ex 2 - ex 0) + ((5 / 4 : ℝ) - 1) • ((5 / 4 : ℝ) • (ex 3 - ex 0) - (2 : ℝ) • (ex 1 - ex 0)) = !₂[11 / 8, 15 / 16, 5 / 8] := by
    ext l; fin_cases l <;> simp [ex] <;> norm_num
  refine tricappedWithViewsAlongAHubFaceIsLocallyRupert ex 2 (7 / 4) (5 / 4) (5 / 4) (3 / 2) (1 / 2) (1 / 2) (33 / 2) 2 ex_solid ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  on_goal 4 => simp only [v, inner3]; norm_num [ex]
  on_goal 4 => simp only [v, inner3]; norm_num [ex]
  all_goals unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [ex]

end Minimality.ViewsAlongAHubFace
