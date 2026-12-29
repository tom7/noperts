module

public import MinimalityExtra.NextToAHubEdge

/-!
# The view along the edge from the hub to a cap of a tetrahedron with three caps

Proof of `HeightsInTheViewAlongTheEdgeToACap`, and a row for the last case that this view does not reach. The notation is that of `MinimalityExtra.NextToAHubEdge`: `d i`, `b i j` are the numbers of the caps, and `e`, `f`, `g` is the dual basis of the edges from the hub to `1`, `2`, `3`.

* `front`: In an outline with four corners, the ends of the diagonal in front are not lower than the other two corners.
* `outline_corner`, `outline_3125`, `outline_6320`, `outline_06135`: Outlines, from the signs of the faces.
* `heights_3125`: The heights in all views with the outline `3 1 2 5`.
* `along`: The view along the edge `05`: the corners `2` and `3` are not lower than the cap `5` and the corner `1`.
* `cap_angle_parallel`: The angle at the cap `5` between the hub and the corner `2` is not acute if `b 1 3 = d 1` and `d 2 = 1`. Then the faces `025` and `136` are parallel, and `along` does not apply. This uses four outlines, two next to the view from `5` to `2` and two next to the view along `05`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.ViewAlongAHubEdge

open Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g u : ℝ³}

/-- **The diagonal in front.** The outline is the quadrilateral `i j k l`, and a point of the segment `ik` is in front of a point of the segment `jl`. Then `i` and `k` are not lower than `j` and `l`. (The numbers `A`, `B`, `C`, `E` are the weights of these two points.) -/
theorem front {i j k l : Fin 7} (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (hi : Function.Injective ![i, j, k, l]) (ho : HasOutline x u ![i, j, k, l]) {A B C E : ℝ}
    (A0 : 0 < A) (B0 : 0 < B) (C0 : 0 < C) (E0 : 0 < E) (hs : A + B = C + E)
    (h : C * ⟪u, x j - x 0⟫ + E * ⟪u, x l - x 0⟫ < A * ⟪u, x i - x 0⟫ + B * ⟪u, x k - x 0⟫) :
    (0 ≤ ⟪u, x k - x j⟫ ∧ 0 ≤ ⟪u, x i - x j⟫) ∧ 0 ≤ ⟪u, x k - x l⟫ ∧ 0 ≤ ⟪u, x i - x l⟫ := by
  have c : ∀ a b : Fin 7, ⟪u, x a - x b⟫ = ⟪x a, u⟫ - ⟪x b, u⟫ := fun a b => by rw [real_inner_comm, inner_sub_left]
  have q := quadrilateralOutlineAlternates x u _ hx hi ho hN
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, max_le_iff, le_min_iff] at q
  rw [c, c, c, c] at h
  rw [c, c, c, c]
  rcases q with ⟨⟨a1, a2⟩, a3, a4⟩ | ⟨⟨a1, a2⟩, a3, a4⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · exfalso
    obtain ⟨M, m1, m2, m3, m4⟩ : ∃ M, ⟪x i, u⟫ ≤ M ∧ ⟪x k, u⟫ ≤ M ∧ M ≤ ⟪x j, u⟫ ∧ M ≤ ⟪x l, u⟫ :=
      ⟨max ⟪x i, u⟫ ⟪x k, u⟫, le_max_left _ _, le_max_right _ _, max_le (by linarith) (by linarith), max_le (by linarith) (by linarith)⟩
    have k1 := mul_nonneg A0.le (sub_nonneg.2 m1)
    have k2 := mul_nonneg B0.le (sub_nonneg.2 m2)
    have k3 := mul_nonneg C0.le (sub_nonneg.2 m3)
    have k4 := mul_nonneg E0.le (sub_nonneg.2 m4)
    have k5 : (A + B - (C + E)) * M = 0 := by rw [hs]; ring
    have k6 : (A + B - (C + E)) * ⟪x 0, u⟫ = 0 := by rw [hs]; ring
    linarith

/-! ### Outlines -/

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

/-- The outline `3 1 2 5`. The faces `123`, `235` are visible, and `136`, `124`, `025`, `035` are hidden. -/
theorem outline_3125 (hS : Solid x) (F : Frame x d b e f g) (h0 : 0 < ⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) (h1 : ⟪e, u⟫ < d 1 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫)) (h2 : d 3 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) < ⟪g, u⟫)
    (h3 : d 2 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) < ⟪f, u⟫) (h4 : 0 < d 1 * ⟪f, u⟫ + b 1 2 * ⟪e, u⟫) (h5 : 0 < d 1 * ⟪g, u⟫ + b 1 3 * ⟪e, u⟫) : HasOutline x u ![3, 1, 2, 5] := by
  obtain ⟨s1, s2, s3, -, -, -, -, s8, s9, s10⟩ := F.signs
  obtain ⟨m1, n1⟩ := hS {1, 2, 3} (by decide)
  obtain ⟨m2, n2⟩ := hS {0, 3, 5} (by decide)
  obtain ⟨m3, n3⟩ := hS {0, 2, 5} (by decide)
  obtain ⟨m8, n8⟩ := hS {2, 3, 5} (by decide)
  obtain ⟨m9, n9⟩ := hS {1, 3, 6} (by decide)
  obtain ⟨m10, n10⟩ := hS {1, 2, 4} (by decide)
  obtain ⟨K1, K10, k1⟩ := s1 _ n1
  obtain ⟨K2, K20, k2⟩ := s2 _ n2
  obtain ⟨K3, K30, k3⟩ := s3 _ n3
  obtain ⟨K8, K80, k8⟩ := s8 _ n8
  obtain ⟨K9, K90, k9⟩ := s9 _ n9
  obtain ⟨K10', K100, k10⟩ := s10 _ n10
  have p1 : 0 < ⟪m1, u⟫ := by rw [k1]; linarith [mul_pos K10 h0]
  have p2 : ⟪m2, u⟫ < 0 := by rw [k2]; linarith [mul_pos K20 h4]
  have p3 : ⟪m3, u⟫ < 0 := by rw [k3]; linarith [mul_pos K30 h5]
  have p8 : 0 < ⟪m8, u⟫ := by rw [k8]; linarith [mul_pos K80 (sub_pos.2 h1)]
  have p9 : ⟪m9, u⟫ < 0 := by rw [k9]; linarith [mul_pos K90 (sub_pos.2 h3)]
  have p10 : ⟪m10, u⟫ < 0 := by rw [k10]; linarith [mul_pos K100 (sub_pos.2 h2)]
  refine ⟨by rintro rfl; simp at p1, fun l => ?_⟩
  fin_cases l
  exacts [side n1 n9 p1 p9 3 1, side n1 n10 p1 p10 1 2, side n8 n3 p8 p3 2 5, side n8 n2 p8 p2 5 3]

/-- The outline `6 3 2 0`. The faces `016`, `136`, `123`, `024` are visible, and `036`, `235`, `025` are hidden. -/
theorem outline_6320 (hS : Solid x) (F : Frame x d b e f g) (h0 : 0 < ⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) (h1 : d 2 * ⟪g, u⟫ + b 2 3 * ⟪f, u⟫ < 0) (h2 : ⟪f, u⟫ < d 2 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫))
    (h3 : d 3 * ⟪e, u⟫ + b 3 1 * ⟪g, u⟫ < 0) (h4 : 0 < d 2 * ⟪e, u⟫ + b 2 1 * ⟪f, u⟫) (h5 : d 1 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) < ⟪e, u⟫) (h6 : 0 < d 1 * ⟪g, u⟫ + b 1 3 * ⟪e, u⟫) :
    HasOutline x u ![6, 3, 2, 0] := by
  obtain ⟨s1, -, s3, s4, s5, s6, -, s8, s9, -⟩ := F.signs
  obtain ⟨m1, n1⟩ := hS {1, 2, 3} (by decide)
  obtain ⟨m3, n3⟩ := hS {0, 2, 5} (by decide)
  obtain ⟨m4, n4⟩ := hS {0, 3, 6} (by decide)
  obtain ⟨m5, n5⟩ := hS {0, 1, 6} (by decide)
  obtain ⟨m6, n6⟩ := hS {0, 2, 4} (by decide)
  obtain ⟨m8, n8⟩ := hS {2, 3, 5} (by decide)
  obtain ⟨m9, n9⟩ := hS {1, 3, 6} (by decide)
  obtain ⟨K1, K10, k1⟩ := s1 _ n1
  obtain ⟨K3, K30, k3⟩ := s3 _ n3
  obtain ⟨K4, K40, k4⟩ := s4 _ n4
  obtain ⟨K5, K50, k5⟩ := s5 _ n5
  obtain ⟨K6, K60, k6⟩ := s6 _ n6
  obtain ⟨K8, K80, k8⟩ := s8 _ n8
  obtain ⟨K9, K90, k9⟩ := s9 _ n9
  have p1 : 0 < ⟪m1, u⟫ := by rw [k1]; linarith [mul_pos K10 h0]
  have p3 : ⟪m3, u⟫ < 0 := by rw [k3]; linarith [mul_pos K30 h6]
  have p4 : ⟪m4, u⟫ < 0 := by rw [k4]; linarith [mul_pos K40 h4]
  have p5 : 0 < ⟪m5, u⟫ := by rw [k5]; linarith [mul_pos K50 (neg_pos.2 h1)]
  have p6 : 0 < ⟪m6, u⟫ := by rw [k6]; linarith [mul_pos K60 (neg_pos.2 h3)]
  have p8 : ⟪m8, u⟫ < 0 := by rw [k8]; linarith [mul_pos K80 (sub_pos.2 h5)]
  have p9 : 0 < ⟪m9, u⟫ := by rw [k9]; linarith [mul_pos K90 (sub_pos.2 h2)]
  refine ⟨by rintro rfl; simp at p1, fun l => ?_⟩
  fin_cases l
  exacts [side n9 n4 p9 p4 6 3, side n1 n8 p1 p8 3 2, side n6 n3 p6 p3 2 0, side n5 n4 p5 p4 0 6]

/-- The outline `0 6 1 3 5`. The faces `016`, `123`, `235`, `025` are visible, and `036`, `136`, `035` are hidden. -/
theorem outline_06135 (hS : Solid x) (F : Frame x d b e f g) (h0 : 0 < ⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) (h1 : d 2 * ⟪g, u⟫ + b 2 3 * ⟪f, u⟫ < 0) (h2 : ⟪e, u⟫ < d 1 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫))
    (h3 : d 1 * ⟪g, u⟫ + b 1 3 * ⟪e, u⟫ < 0) (h4 : 0 < d 2 * ⟪e, u⟫ + b 2 1 * ⟪f, u⟫) (h5 : d 2 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) < ⟪f, u⟫) (h6 : 0 < d 1 * ⟪f, u⟫ + b 1 2 * ⟪e, u⟫) :
    HasOutline x u ![0, 6, 1, 3, 5] := by
  obtain ⟨s1, s2, s3, s4, s5, -, -, s8, s9, -⟩ := F.signs
  obtain ⟨m1, n1⟩ := hS {1, 2, 3} (by decide)
  obtain ⟨m2, n2⟩ := hS {0, 3, 5} (by decide)
  obtain ⟨m3, n3⟩ := hS {0, 2, 5} (by decide)
  obtain ⟨m4, n4⟩ := hS {0, 3, 6} (by decide)
  obtain ⟨m5, n5⟩ := hS {0, 1, 6} (by decide)
  obtain ⟨m8, n8⟩ := hS {2, 3, 5} (by decide)
  obtain ⟨m9, n9⟩ := hS {1, 3, 6} (by decide)
  obtain ⟨K1, K10, k1⟩ := s1 _ n1
  obtain ⟨K2, K20, k2⟩ := s2 _ n2
  obtain ⟨K3, K30, k3⟩ := s3 _ n3
  obtain ⟨K4, K40, k4⟩ := s4 _ n4
  obtain ⟨K5, K50, k5⟩ := s5 _ n5
  obtain ⟨K8, K80, k8⟩ := s8 _ n8
  obtain ⟨K9, K90, k9⟩ := s9 _ n9
  have p1 : 0 < ⟪m1, u⟫ := by rw [k1]; linarith [mul_pos K10 h0]
  have p2 : ⟪m2, u⟫ < 0 := by rw [k2]; linarith [mul_pos K20 h6]
  have p3 : 0 < ⟪m3, u⟫ := by rw [k3]; linarith [mul_pos K30 (neg_pos.2 h3)]
  have p4 : ⟪m4, u⟫ < 0 := by rw [k4]; linarith [mul_pos K40 h4]
  have p5 : 0 < ⟪m5, u⟫ := by rw [k5]; linarith [mul_pos K50 (neg_pos.2 h1)]
  have p8 : 0 < ⟪m8, u⟫ := by rw [k8]; linarith [mul_pos K80 (sub_pos.2 h2)]
  have p9 : ⟪m9, u⟫ < 0 := by rw [k9]; linarith [mul_pos K90 (sub_pos.2 h5)]
  refine ⟨by rintro rfl; simp at p1, fun l => ?_⟩
  fin_cases l
  exacts [side n5 n4 p5 p4 0 6, side n5 n9 p5 p9 6 1, side n1 n9 p1 p9 1 3, side n8 n2 p8 p2 3 5, side n3 n2 p3 p2 5 0]

/-! ### The view along the edge `05` -/

/-- The heights in a view with the outline `3 1 2 5`: `2` and `3` are not lower than `1` and `5`.

Why: The segment `23` is in front of the segment `15`. -/
theorem heights_3125 (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h0 : 0 < ⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) (h1 : ⟪e, u⟫ < d 1 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫))
    (h2 : d 3 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) < ⟪g, u⟫) (h3 : d 2 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) < ⟪f, u⟫) (h4 : 0 < d 1 * ⟪f, u⟫ + b 1 2 * ⟪e, u⟫) (h5 : 0 < d 1 * ⟪g, u⟫ + b 1 3 * ⟪e, u⟫) :
    (0 ≤ ⟪u, x 2 - x 1⟫ ∧ 0 ≤ ⟪u, x 3 - x 1⟫) ∧ 0 ≤ ⟪u, x 2 - x 5⟫ ∧ 0 ≤ ⟪u, x 3 - x 5⟫ := by
  have O := outline_3125 hS F h0 h1 h2 h3 h4 h5
  have uu := F.inner_eq u u
  have pu := real_inner_self_pos.2 O.1
  have cap := F.T.ci.inner u
  generalize hs : ⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫ = s at *
  have k2 := mul_pos F.T.cj.d0 h0
  have k3 := mul_pos F.T.ck.d0 h0
  refine front hS.injective hN (by decide) O (A := b 1 3 * s + ⟪g, u⟫) (B := b 1 2 * s + ⟪f, u⟫) (C := d 1 * s - ⟪e, u⟫) (E := D d b 1 2 3 * s) (by linarith [mul_pos F.T.ci.b1 h0])
    (by linarith [mul_pos F.T.ci.b0 h0]) (by linarith) (mul_pos F.T.ci.D0 h0) (by simp only [D]; linear_combination hs) ?_
  have cap' : D d b 1 2 3 * s * ⟪u, x 5 - x 0⟫ = s * (-(d 1) * ⟪u, x 1 - x 0⟫ + b 1 2 * ⟪u, x 2 - x 0⟫ + b 1 3 * ⟪u, x 3 - x 0⟫) := by rw [← cap]; ring
  rw [cap']
  linarith

/-- The product with `x 5 - x 0`, plus a multiple of the edges to `2` and `3`. -/
theorem inner_along (F : Frame x d b e f g) (m : ℝ³) (t : ℝ) : ⟪m, D d b 1 2 3 • (x 5 - x 0) + t • ((x 2 - x 0) + (x 3 - x 0))⟫ =
    -(d 1) * ⟪m, x 1 - x 0⟫ + (b 1 2 + t) * ⟪m, x 2 - x 0⟫ + (b 1 3 + t) * ⟪m, x 3 - x 0⟫ := by
  rw [inner_add_right, real_inner_smul_right, F.T.ci.inner, real_inner_smul_right, inner_add_right]; ring

theorem along_coords (F : Frame x d b e f g) (t : ℝ) : ⟪e, D d b 1 2 3 • (x 5 - x 0) + t • ((x 2 - x 0) + (x 3 - x 0))⟫ = -(d 1) ∧
    ⟪f, D d b 1 2 3 • (x 5 - x 0) + t • ((x 2 - x 0) + (x 3 - x 0))⟫ = b 1 2 + t ∧ ⟪g, D d b 1 2 3 • (x 5 - x 0) + t • ((x 2 - x 0) + (x 3 - x 0))⟫ = b 1 3 + t := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_along F, F.e1, F.e2, F.e3]; ring
  · rw [inner_along F, F.f1, F.f2, F.f3]; ring
  · rw [inner_along F, F.g1, F.g2, F.g3]; ring

/-- A product that is not negative next to the view along `05` is not negative in this view. The number `s` is the sign of the tilt. -/
theorem along_limit (F : Frame x d b e f g) (s : ℝ) (m : ℝ³) (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ ⟪D d b 1 2 3 • (x 5 - x 0) + (s * ε) • ((x 2 - x 0) + (x 3 - x 0)), m⟫) : 0 ≤ ⟪x 5 - x 0, m⟫ := by
  have := lim0 (f := fun ε => ⟪D d b 1 2 3 • (x 5 - x 0) + (s * ε) • ((x 2 - x 0) + (x 3 - x 0)), m⟫) (by fun_prop) h
  simp only [mul_zero, zero_smul, add_zero, real_inner_smul_left] at this
  exact nonneg_of_mul_nonneg_right this F.T.ci.D0

/-- **The view along the edge from the hub to the cap `5`.** With `n = D - 1 = b 1 2 + b 1 3 - d 1`, the two conditions say that the faces `136` and `124` are hidden.

Why: In this view the faces `123` and `235` are visible, and all other faces are hidden or parallel to the view. Tilt it a little toward `2` and `3`. Then the hub is hidden, and the outline is `3 1 2 5`. -/
theorem along (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h2 : d 2 * (b 1 2 + b 1 3 - d 1) < b 1 2) (h3 : d 3 * (b 1 2 + b 1 3 - d 1) < b 1 3) :
    (0 ≤ ⟪x 5 - x 0, x 2 - x 1⟫ ∧ 0 ≤ ⟪x 5 - x 0, x 3 - x 1⟫) ∧ 0 ≤ ⟪x 5 - x 0, x 2 - x 5⟫ ∧ 0 ≤ ⟪x 5 - x 0, x 3 - x 5⟫ := by
  have n0 : 1 < D d b 1 2 3 := by rw [D_symm]; exact one_lt_D F.T.rot hS.injective hN
  simp only [D] at n0
  have d1 := F.T.ci.d0
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 ≤ ⟪D d b 1 2 3 • (x 5 - x 0) + (1 * ε) • ((x 2 - x 0) + (x 3 - x 0)), x 2 - x 1⟫ ∧ 0 ≤ ⟪D d b 1 2 3 • (x 5 - x 0) + (1 * ε) • ((x 2 - x 0) + (x 3 - x 0)), x 3 - x 1⟫) ∧
      0 ≤ ⟪D d b 1 2 3 • (x 5 - x 0) + (1 * ε) • ((x 2 - x 0) + (x 3 - x 0)), x 2 - x 5⟫ ∧ 0 ≤ ⟪D d b 1 2 3 • (x 5 - x 0) + (1 * ε) • ((x 2 - x 0) + (x 3 - x 0)), x 3 - x 5⟫ := by
    filter_upwards [pos, ev0 (f := fun ε => b 1 2 + 1 * ε - d 2 * (-(d 1) + (b 1 2 + 1 * ε) + (b 1 3 + 1 * ε))) (by fun_prop) (by simp only [mul_zero, add_zero]; linarith),
      ev0 (f := fun ε => b 1 3 + 1 * ε - d 3 * (-(d 1) + (b 1 2 + 1 * ε) + (b 1 3 + 1 * ε))) (by fun_prop) (by simp only [mul_zero, add_zero]; linarith)] with ε e0 a2 a3
    obtain ⟨k1, k2, k3⟩ := along_coords F (1 * ε)
    refine heights_3125 hS F hN ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [k1, k2, k3]
    · linarith
    · linarith [mul_pos d1 (show 0 < -(d 1) + (b 1 2 + 1 * ε) + (b 1 3 + 1 * ε) by linarith)]
    · linarith
    · linarith
    · linarith [mul_pos d1 e0]
    · linarith [mul_pos d1 e0]
  exact ⟨⟨along_limit F 1 _ (key.mono fun _ h => h.1.1), along_limit F 1 _ (key.mono fun _ h => h.1.2)⟩, along_limit F 1 _ (key.mono fun _ h => h.2.1), along_limit F 1 _ (key.mono fun _ h => h.2.2)⟩

/-! ### Two parallel faces

Now `b 1 3 = d 1` and `d 2 = 1`. -/

/-- The product with `x 2 - x 5`, plus a tilt. -/
theorem inner_across (F : Frame x d b e f g) (h13 : b 1 3 = d 1) (m : ℝ³) (t : ℝ) : ⟪m, D d b 1 2 3 • (x 2 - x 5) + t • ((d 1 + 1) • (x 1 - x 3) + (x 3 - x 0))⟫ =
    (d 1 + (d 1 + 1) * t) * ⟪m, x 1 - x 0⟫ + ⟪m, x 2 - x 0⟫ - (d 1 + d 1 * t) * ⟪m, x 3 - x 0⟫ := by
  rw [inner_add_right, real_inner_smul_right, diff m 2 5, mul_sub, F.T.ci.inner, real_inner_smul_right, inner_add_right, real_inner_smul_right, diff m 1 3]
  simp only [D]
  linear_combination (⟪m, x 2 - x 0⟫ - ⟪m, x 3 - x 0⟫) * h13

theorem across_coords (F : Frame x d b e f g) (h13 : b 1 3 = d 1) (t : ℝ) : ⟪e, D d b 1 2 3 • (x 2 - x 5) + t • ((d 1 + 1) • (x 1 - x 3) + (x 3 - x 0))⟫ = d 1 + (d 1 + 1) * t ∧
    ⟪f, D d b 1 2 3 • (x 2 - x 5) + t • ((d 1 + 1) • (x 1 - x 3) + (x 3 - x 0))⟫ = 1 ∧ ⟪g, D d b 1 2 3 • (x 2 - x 5) + t • ((d 1 + 1) • (x 1 - x 3) + (x 3 - x 0))⟫ = -(d 1 + d 1 * t) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_across F h13, F.e1, F.e2, F.e3]; ring
  · rw [inner_across F h13, F.f1, F.f2, F.f3]; ring
  · rw [inner_across F h13, F.g1, F.g2, F.g3]; ring

/-- In the view from the cap `5` to the corner `2`, the cap `6` is not lower than the hub.

Why: Tilt the view such that the outline is `6 3 2 0`. The segment `62` is in front. -/
theorem across_ge (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h13 : b 1 3 = d 1) (h2 : d 2 = 1) (h23 : b 2 3 < d 1) (h31 : d 3 < b 3 1) :
    0 ≤ ⟪x 2 - x 5, x 6 - x 0⟫ := by
  have d1 := F.T.ci.d0
  have b21 := F.T.cj.b0
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have := lim0 (f := fun ε => ⟪D d b 1 2 3 • (x 2 - x 5) + ε • ((d 1 + 1) • (x 1 - x 3) + (x 3 - x 0)), x 6 - x 0⟫) (by fun_prop) (by
    filter_upwards [pos, ev0 (f := fun ε => -(d 3 * (d 1 + (d 1 + 1) * ε) + b 3 1 * -(d 1 + d 1 * ε))) (by fun_prop) (by simp only [mul_zero, add_zero]; linarith [mul_pos d1 (sub_pos.2 h31)])] with ε e0 a3
    obtain ⟨k1, k2, k3⟩ := across_coords F h13 ε
    have uu := inner_across F h13 (D d b 1 2 3 • (x 2 - x 5) + ε • ((d 1 + 1) • (x 1 - x 3) + (x 3 - x 0))) ε
    have c6 := F.T.cj.inner (D d b 1 2 3 • (x 2 - x 5) + ε • ((d 1 + 1) • (x 1 - x 3) + (x 3 - x 0)))
    have t1 := mul_pos d1 e0
    have O : HasOutline x (D d b 1 2 3 • (x 2 - x 5) + ε • ((d 1 + 1) • (x 1 - x 3) + (x 3 - x 0))) ![6, 3, 2, 0] := by
      apply outline_6320 hS F <;> simp only [k1, k2, k3, h2, h13] <;> linarith [mul_pos d1 t1]
    have pu := real_inner_self_pos.2 O.1
    rw [h2] at c6
    have E0 : 0 < d 1 + (d 1 + 1) * ε := by linarith
    have B1 := mul_pos b21 t1
    have B2 := mul_pos b21 d1
    have B3 := mul_pos b21 e0
    refine (front hS.injective hN (by decide) O (A := D d b 2 1 3 * (d 1 + (d 1 + 1) * ε)) (B := (d 1 + (d 1 + 1) * ε) + b 2 1) (C := b 2 3 * (d 1 + (d 1 + 1) * ε) + b 2 1 * (d 1 + d 1 * ε))
      (E := (d 1 + (d 1 + 1) * ε) + b 2 1 * (1 + ε)) (mul_pos F.T.cj.D0 E0) (by linarith) (by linarith [mul_pos F.T.cj.b1 E0]) (by linarith) (by simp only [D, h2]; ring) ?_).2.2
    have c6' : ∀ s : ℝ, D d b 2 1 3 * s * ⟪D d b 1 2 3 • (x 2 - x 5) + ε • ((d 1 + 1) • (x 1 - x 3) + (x 3 - x 0)), x 6 - x 0⟫ = s * _ := fun s => by rw [mul_right_comm, c6, mul_comm]
    rw [c6', sub_self, inner_zero_right, mul_zero, add_zero]
    have := mul_pos b21 (uu ▸ pu)
    linarith)
  simp only [zero_smul, add_zero, real_inner_smul_left] at this
  exact nonneg_of_mul_nonneg_right this F.T.ci.D0

/-- If the cap `5` is lower than the hub and `3` is lower than `1`, then the cap `6` is not higher than the hub in the view from `5` to `2`.

Why: Tilt the view to the other side. The outline is `0 6 1 3 5`. If `6` were higher than the hub, the view would be unimodal. -/
theorem across_le (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h13 : b 1 3 = d 1) (h2 : d 2 = 1) (h23 : b 2 3 < d 1)
    (l5 : ⟪x 5 - x 0, x 2 - x 5⟫ < 0) (l3 : ⟪x 3 - x 0, x 2 - x 5⟫ < ⟪x 1 - x 0, x 2 - x 5⟫) : ⟪x 6 - x 0, x 2 - x 5⟫ ≤ 0 := by
  by_contra l6
  replace l6 := not_le.1 l6
  have d1 := F.T.ci.d0
  have D0 := F.T.ci.D0
  have b12 := F.T.ci.b0
  have b21 := F.T.cj.b0
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, e0, a1, a2, a3, a4, q5, q3, q6⟩ := (pos.and
    ((ev0 (f := fun ε => 1 - ε) (by fun_prop) (by simp)).and
    ((ev0 (f := fun ε => d 1 - d 1 * ε - b 2 3) (by fun_prop) (by simpa using h23)).and
    ((ev0 (f := fun ε => d 1 - (d 1 + 1) * ε + b 2 1) (by fun_prop) (by simp only [mul_zero, sub_zero]; linarith)).and
    ((ev0 (f := fun ε => d 1 + b 1 2 * (d 1 - (d 1 + 1) * ε)) (by fun_prop) (by simp only [mul_zero, sub_zero]; linarith [mul_pos b12 d1])).and
    ((ev0 (f := fun ε => -⟪x 5 - x 0, D d b 1 2 3 • (x 2 - x 5) + (-ε) • ((d 1 + 1) • (x 1 - x 3) + (x 3 - x 0))⟫) (by fun_prop) (by
      simp only [neg_zero, zero_smul, add_zero, real_inner_smul_right]; linarith [mul_pos D0 (neg_pos.2 l5)])).and
    ((ev0 (f := fun ε => ⟪x 1 - x 0, D d b 1 2 3 • (x 2 - x 5) + (-ε) • ((d 1 + 1) • (x 1 - x 3) + (x 3 - x 0))⟫ -
        ⟪x 3 - x 0, D d b 1 2 3 • (x 2 - x 5) + (-ε) • ((d 1 + 1) • (x 1 - x 3) + (x 3 - x 0))⟫) (by fun_prop) (by
      simp only [neg_zero, zero_smul, add_zero, real_inner_smul_right]; linarith [mul_pos D0 (sub_pos.2 l3)])).and
     (ev0 (f := fun ε => ⟪x 6 - x 0, D d b 1 2 3 • (x 2 - x 5) + (-ε) • ((d 1 + 1) • (x 1 - x 3) + (x 3 - x 0))⟫) (by fun_prop) (by
      simp only [neg_zero, zero_smul, add_zero, real_inner_smul_right]; exact mul_pos D0 l6))))))))).exists
  obtain ⟨k1, k2, k3⟩ := across_coords F h13 (-ε)
  set u := D d b 1 2 3 • (x 2 - x 5) + (-ε) • ((d 1 + 1) • (x 1 - x 3) + (x 3 - x 0)) with hu
  have t1 := mul_pos d1 e0
  have O : HasOutline x u ![0, 6, 1, 3, 5] := by
    apply outline_06135 hS F <;> simp only [k1, k2, k3, h2, h13] <;> linarith [mul_pos d1 t1]
  have l0 : ⟪x 0 - x 0, u⟫ = 0 := by simp
  refine hN (LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) O 1 fun l l1 l2 => ?_)
  fin_cases l
  · exact Or.inr (inner_lt (a := 0) (c := 6) (by rw [l0]; exact q6))
  · exact absurd rfl l1
  · exact absurd rfl l2
  · exact Or.inl (inner_lt (a := 3) (c := 1) (by linarith))
  · exact Or.inr (inner_lt (a := 5) (c := 0) (by rw [l0]; linarith))

/-- The heights in the view along `05`, if this view is parallel to the face `136`: `2` and `3` are not lower than `1`, and `2` is not lower than the hub.

Why: Tilt the view away from `2` and `3`. The outline is `0 3 1 2`, and the segment `23` is in front. -/
theorem along_hub (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h13 : b 1 3 = d 1) (h2 : d 2 = 1) (h3 : d 3 * b 1 2 < d 1) (h31 : d 3 < b 3 1) :
    (0 ≤ ⟪x 5 - x 0, x 2 - x 1⟫ ∧ 0 ≤ ⟪x 5 - x 0, x 3 - x 1⟫) ∧ 0 ≤ ⟪x 5 - x 0, x 2 - x 0⟫ := by
  have d1 := F.T.ci.d0
  have b12 := F.T.ci.b0
  have ij := F.T.ij
  rw [h2] at ij
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 ≤ ⟪D d b 1 2 3 • (x 5 - x 0) + (-1 * ε) • ((x 2 - x 0) + (x 3 - x 0)), x 2 - x 1⟫ ∧ 0 ≤ ⟪D d b 1 2 3 • (x 5 - x 0) + (-1 * ε) • ((x 2 - x 0) + (x 3 - x 0)), x 3 - x 1⟫) ∧
      0 ≤ ⟪D d b 1 2 3 • (x 5 - x 0) + (-1 * ε) • ((x 2 - x 0) + (x 3 - x 0)), x 2 - x 0⟫ ∧ 0 ≤ ⟪D d b 1 2 3 • (x 5 - x 0) + (-1 * ε) • ((x 2 - x 0) + (x 3 - x 0)), x 3 - x 0⟫ := by
    filter_upwards [pos, ev0 (f := fun ε => b 1 2 - 2 * ε) (by fun_prop) (by simpa using b12), ev0 (f := fun ε => -(d 1) + b 2 1 * (b 1 2 - ε)) (by fun_prop) (by simp only [sub_zero]; linarith),
      ev0 (f := fun ε => d 1 - ε - d 3 * (b 1 2 - 2 * ε)) (by fun_prop) (by simp only [mul_zero, sub_zero]; linarith),
      ev0 (f := fun ε => b 3 1 * (d 1 - ε) - d 3 * d 1) (by fun_prop) (by simp only [sub_zero]; linarith [mul_pos (sub_pos.2 h31) d1])] with ε e0 a0 a2 a4 a6
    obtain ⟨k1, k2, k3⟩ := along_coords F (-1 * ε)
    have uu := inner_along F (D d b 1 2 3 • (x 5 - x 0) + (-1 * ε) • ((x 2 - x 0) + (x 3 - x 0))) (-1 * ε)
    set u := D d b 1 2 3 • (x 5 - x 0) + (-1 * ε) • ((x 2 - x 0) + (x 3 - x 0)) with hu
    have t1 := mul_pos d1 e0
    have O : HasOutline x u ![0, 3, 1, 2] := by
      apply outline_corner hS F <;> simp only [k1, k2, k3, h2, h13] <;> linarith
    have O' : HasOutline x u ![3, 1, 2, 0] := ⟨O.1, fun l => by fin_cases l; exacts [O.2 1, O.2 2, O.2 3, O.2 0]⟩
    have pu := real_inner_self_pos.2 O.1
    have b20 : 0 < b 1 2 - ε := by linarith
    have g0 : 0 < b 1 3 + -1 * ε := by linarith [mul_pos F.T.ck.d0 a0]
    have := front hS.injective hN (by decide) O' (A := b 1 3 + -1 * ε) (B := b 1 2 + -1 * ε) (C := d 1) (E := b 1 2 - 2 * ε) g0 (by linarith) d1 a0 (by rw [h13]; ring) (by
      rw [sub_self, inner_zero_right, mul_zero, add_zero]; linarith)
    exact this
  exact ⟨⟨along_limit F (-1) _ (key.mono fun _ h => h.1.1), along_limit F (-1) _ (key.mono fun _ h => h.1.2)⟩, along_limit F (-1) _ (key.mono fun _ h => h.2.1)⟩

/-- **A unimodal view** next to the view along `05`: `1` is lower than `2`, `2` is lower than `5`, and `6` is lower than `3`.

Why: Tilt the view toward `2` and `3`. The outline is `3 6 1 2 5`. -/
theorem along_unimodal (hS : Solid x) (F : Frame x d b e f g) (h13 : b 1 3 = d 1) (h2 : d 2 = 1) (h3 : d 3 * b 1 2 < d 1)
    (l1 : 0 < ⟪x 5 - x 0, x 2 - x 1⟫) (l2 : 0 < ⟪x 5 - x 0, x 5 - x 2⟫) (l6 : 0 < ⟪x 5 - x 0, x 3 - x 6⟫) : IsLocallyRupert (univ.image x) := by
  have d1 := F.T.ci.d0
  have D0 := F.T.ci.D0
  have b12 := F.T.ci.b0
  have ij := F.T.ij
  rw [h2] at ij
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have near : ∀ m, 0 < ⟪x 5 - x 0, m⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪D d b 1 2 3 • (x 5 - x 0) + ε • ((x 2 - x 0) + (x 3 - x 0)), m⟫ := fun m h =>
    ev0 (f := fun ε => ⟪D d b 1 2 3 • (x 5 - x 0) + ε • ((x 2 - x 0) + (x 3 - x 0)), m⟫) (by fun_prop) (by simp only [zero_smul, add_zero, real_inner_smul_left]; exact mul_pos D0 h)
  obtain ⟨ε, e0, a2, a3, q1, q2, q6⟩ := (pos.and
    ((ev0 (f := fun ε => -(d 1) + b 2 1 * (b 1 2 + ε)) (by fun_prop) (by simp only [add_zero]; linarith)).and
    ((ev0 (f := fun ε => d 1 + ε - d 3 * (b 1 2 + 2 * ε)) (by fun_prop) (by simp only [mul_zero, add_zero]; linarith)).and
      ((near _ l1).and ((near _ l2).and (near _ l6)))))).exists
  obtain ⟨k1, k2, k3⟩ := along_coords F ε
  set u := D d b 1 2 3 • (x 5 - x 0) + ε • ((x 2 - x 0) + (x 3 - x 0)) with hu
  have t1 := mul_pos d1 e0
  have hc : CellAt d b e f g u := by
    constructor <;> simp only [k1, k2, k3, h2, h13]
    · linarith
    · linarith [mul_pos d1 b12]
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith [mul_pos F.T.cj.b1 b12, mul_pos F.T.cj.b1 e0]
  have O := outline hS F hc (by simp only [R21, k1, k2, h2]; linarith)
  have L : ∀ a c, 0 < ⟪u, x c - x a⟫ → ⟪x a, u⟫ < ⟪x c, u⟫ := fun a c h => by rw [real_inner_comm, inner_sub_left] at h; linarith
  refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) inj1 O 4 fun l l1 l2 => ?_
  fin_cases l
  exacts [absurd rfl l2, Or.inl (L 6 3 q6), Or.inr (L 1 2 q1), Or.inr (L 2 5 q2), absurd rfl l1]

/-- The outer face `124` is hidden in the view along `05`, if the faces `025` and `136` are parallel. -/
theorem hidden_base {d₁ b₁₂ d₃ : ℝ} (h12 : b₁₂ ≤ d₁) (b0 : 0 < b₁₂) (h3 : d₃ ≤ 1) (h3' : d₃ < 1 ∨ b₁₂ < d₁) : d₃ * b₁₂ < d₁ := by
  rcases h3' with h | h
  · linarith [mul_pos (sub_pos.2 h) b0]
  · linarith [mul_nonneg (sub_nonneg.2 h3) b0.le]

/-- The last step, for real numbers. In the application `Q`, `E`, `Z` are the products `⟪m, m⟫`, `⟪m, z⟫`, `⟪z, z⟫` with `m = x 2 - x 0` and `z = x 1 - x 3`. -/
theorem no_solution {B δ G T Q E Z : ℝ} (B0 : 0 < B) (δ0 : 0 < δ) (G0 : 0 < G) (T0 : 0 < T) (E0 : 0 < E) (Z0 : 0 < Z) (cs : E * E ≤ Q * Z) (h1 : B * Q + (B * δ - δ) * E - δ * δ * Z < 0)
    (h2 : B * G * Q = (δ * G + B * T) * E - δ * T * Z) (h3 : 0 ≤ B * Q - δ * E) : False := by
  have k : B * E < δ * Z := by
    by_contra hn
    have hn := not_lt.1 hn
    have j1 : δ * E ≤ B * Q := by
      refine le_of_mul_le_mul_right (a := Z) ?_ Z0
      linarith [mul_le_mul_of_nonneg_left cs B0.le, mul_le_mul_of_nonneg_right hn E0.le]
    linarith [mul_le_mul_of_nonneg_left hn δ0.le]
  linarith [mul_nonneg G0.le h3, mul_pos T0 (sub_pos.2 k)]

/-- **The angle at the cap `5`, if two faces are parallel.** Suppose that `b 1 3 = d 1` and `d 2 = 1`. Then the faces `025` and `136` are parallel. If the solid is not locally Rupert, then the angle at the cap `5` between the hub and the corner `2` is not acute.

Why: Suppose that it is acute. In the view from `5` to `2`, the cap `6` is at the level of the hub, and in the view along `05`, the corners `1` and `2` have the same height. The edge from the hub to `6` is also perpendicular to the side `13`. These three equations contradict the height of `2` in the view along `05`. -/
theorem cap_angle_parallel (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h13 : b 1 3 = d 1) (h2 : d 2 = 1) (h3 : d 3 ≤ 1) (h3' : d 3 < 1 ∨ b 1 2 < d 1) :
    0 ≤ ⟪x 5 - x 0, x 2 - x 5⟫ := by
  by_contra l5
  replace l5 := not_le.1 l5
  have hx := hS.injective
  have d1 := F.T.ci.d0
  have b12 := F.T.ci.b0
  have b23 := F.T.cj.b1
  have D0 := F.T.ci.D0
  have DM := F.T.cj.D0
  have h21 := lt_of_fold F h12
  have h31 : d 3 < b 3 1 := one_lt_of_fold F.T.ik h13.le F.T.ci.b1 F.T.ck.b0
  have h23 : b 2 3 < d 1 := by
    have h := not_similar hS F hN h12 h3 h3'
    have := mul_pos (sub_pos.2 ((div_lt_one F.T.cj.b0).2 h21)) (add_pos d1 F.T.cj.b0)
    linarith
  have hk := hidden_base h12 b12 h3 h3'
  -- the products with the cap `6`
  have z1 := inner_cap_nonneg F.T.rot.swap hx hN h13.ge
  have z2 := inner_cap_nonneg F.T.rot.rot hx hN h31.le
  have ez := inner_lt_inner F.T.rot.swap hx hN h31
  have c5 := F.T.ci.inner
  have c6 := F.T.cj.inner
  have hD : D d b 1 2 3 = 1 + b 1 2 := by simp only [D]; linarith
  have hM : D d b 2 1 3 = b 2 1 + b 2 3 := by simp only [D]; linarith
  rw [h2] at c6 h21
  have c21 := real_inner_comm (x 1 - x 0) (x 2 - x 0)
  have c31 := real_inner_comm (x 1 - x 0) (x 3 - x 0)
  have c32 := real_inner_comm (x 2 - x 0) (x 3 - x 0)
  rw [c21] at ez
  -- the vector from `5` to `2`
  have w : ∀ m : ℝ³, D d b 1 2 3 * ⟪m, x 2 - x 5⟫ = d 1 * ⟪m, x 1 - x 0⟫ + ⟪m, x 2 - x 0⟫ - d 1 * ⟪m, x 3 - x 0⟫ := fun m => by
    rw [diff, mul_sub, c5, hD]; linear_combination (-⟪m, x 3 - x 0⟫) * h13
  -- `3` is lower than `1` in this view
  have l3 : ⟪x 3 - x 0, x 2 - x 5⟫ < ⟪x 1 - x 0, x 2 - x 5⟫ := by
    have p : 0 < ⟪x 2 - x 5, x 2 - x 5⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
    have q := w (x 2 - x 5)
    have r : ⟪x 2 - x 5, x 2 - x 5⟫ = ⟪x 2 - x 0, x 2 - x 5⟫ - ⟪x 5 - x 0, x 2 - x 5⟫ := by rw [← inner_sub_left]; congr 1; abel
    rw [real_inner_comm (x 1 - x 0), real_inner_comm (x 2 - x 0), real_inner_comm (x 3 - x 0), hD] at q
    refine lt_of_mul_lt_mul_left (a := d 1) ?_ d1.le
    linarith [mul_pos b12 p]
  have m0 : ⟪x 6 - x 0, x 2 - x 5⟫ = 0 := le_antisymm (across_le hS F hN h13 h2 h23 l5 l3) (by rw [real_inner_comm]; exact across_ge hS F hN h13 h2 h23 h31)
  have m1 := w (x 6 - x 0)
  rw [m0, mul_zero] at m1
  have mz : ⟪x 6 - x 0, x 1 - x 0⟫ = ⟪x 6 - x 0, x 3 - x 0⟫ := by
    rw [diff] at z1 z2; linarith
  rw [mz] at m1
  have mm : ⟪x 6 - x 0, x 2 - x 0⟫ = 0 := by linarith
  -- the view along `05`
  obtain ⟨⟨a1, a2⟩, a3⟩ := along_hub hS F hN h13 h2 hk h31
  have wL := w (x 5 - x 0)
  have wL' := mul_pos D0 (neg_pos.2 l5)
  rw [diff] at a1 a2
  have zL : ⟪x 5 - x 0, x 1 - x 0⟫ < ⟪x 5 - x 0, x 3 - x 0⟫ := by
    refine lt_of_mul_lt_mul_left (a := d 1) ?_ d1.le
    linarith
  have lm : ⟪x 5 - x 0, x 2 - x 0⟫ ≤ ⟪x 5 - x 0, x 1 - x 0⟫ := by
    by_contra hn
    refine hN (along_unimodal hS F h13 h2 hk (by rw [diff]; linarith) (by rw [← neg_sub (x 2) (x 5), inner_neg_right]; linarith) ?_)
    refine pos_of_mul_pos_right (a := D d b 2 1 3) ?_ DM.le
    rw [diff, mul_sub, c6, hM]
    linarith [mul_pos F.T.cj.b0 (sub_pos.2 zL)]
  -- all products in the basis
  have c56 : ∀ i : Fin 7, D d b 1 2 3 * ⟪x 5 - x 0, x i - x 0⟫ = _ := fun i => by rw [real_inner_comm, c5]
  have c66 : ∀ i : Fin 7, D d b 2 1 3 * ⟪x 6 - x 0, x i - x 0⟫ = _ := fun i => by rw [real_inner_comm, c6]
  have r1 := c56 1
  have r2 := c56 2
  have r3 := c56 3
  have r4 := c66 1
  have r5 := c66 2
  have r6 := c66 3
  have eq := le_antisymm lm (by linarith)
  have r7 := mul_nonneg D0.le a3
  rw [mz] at r4
  rw [mm, mul_zero] at r5
  rw [eq] at r2
  rw [eq, r2] at r7
  have wL2 : D d b 1 2 3 * (d 1 * ⟪x 5 - x 0, x 1 - x 0⟫ + ⟪x 5 - x 0, x 2 - x 0⟫ - d 1 * ⟪x 5 - x 0, x 3 - x 0⟫) < 0 := by
    rw [← wL]; exact mul_neg_of_pos_of_neg D0 (by linarith)
  have wL3 : d 1 * (D d b 1 2 3 * ⟪x 5 - x 0, x 1 - x 0⟫) + D d b 1 2 3 * ⟪x 5 - x 0, x 1 - x 0⟫ - d 1 * (D d b 1 2 3 * ⟪x 5 - x 0, x 3 - x 0⟫) < 0 := by rw [eq] at wL2; linarith
  have Z0 : 0 < ⟪x 1 - x 3, x 1 - x 3⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have cs := real_inner_mul_inner_self_le (x 2 - x 0) (x 1 - x 3)
  have zz : ⟪x 1 - x 3, x 1 - x 3⟫ = ⟪x 1 - x 0, x 1 - x 0⟫ - 2 * ⟪x 1 - x 0, x 3 - x 0⟫ + ⟪x 3 - x 0, x 3 - x 0⟫ := by
    rw [show x 1 - x 3 = (x 1 - x 0) - (x 3 - x 0) by abel, real_inner_sub_sub_self]
  rw [diff, zz] at cs
  rw [zz] at Z0
  rw [r1, h13] at wL3 r2
  rw [r3, h13] at wL3
  rw [h13] at r7
  rw [c21, c31, c32] at *
  generalize ⟪x 1 - x 0, x 1 - x 0⟫ = A at *
  generalize ⟪x 1 - x 0, x 2 - x 0⟫ = X at *
  generalize ⟪x 1 - x 0, x 3 - x 0⟫ = Y at *
  generalize ⟪x 2 - x 0, x 2 - x 0⟫ = Q at *
  generalize ⟪x 2 - x 0, x 3 - x 0⟫ = P at *
  generalize ⟪x 3 - x 0, x 3 - x 0⟫ = R at *
  refine no_solution (B := b 1 2) (δ := d 1) (G := b 2 1 + b 2 3 - 1) (T := b 2 3) (Q := Q) (E := X - P) (Z := A - 2 * Y + R) b12 d1 (by linarith) b23 (by linarith) Z0 cs (by linarith) ?_ (by linarith)
  linear_combination (-(b 2 1 + b 2 3)) * r2 - b 1 2 * r5 + d 1 * (r4 - r6)

end Minimality.ViewAlongAHubEdge
