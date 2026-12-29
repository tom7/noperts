module

public import MinimalityExtra.TwoLargeCaps
public import MinimalityExtra.FaceParallelToABaseEdge

/-!
# Views next to an edge at the hub of a tetrahedron with three caps

Proofs of `HeightsInTheViewAlongAHubEdge`, `TwoComparisonsNextToAHubEdge`, `TricappedWithTwoSimilarCapsIsLocallyRupert` and `TricappedWithViewNextToAHubEdgeIsLocallyRupert`. The notation is that of `MinimalityExtra.TricappedInterval` and `MinimalityExtra.HubInFront`: `d i`, `b i j` are the
numbers of the caps, and `e`, `f`, `g` is the dual basis of the edges from the hub to `1`, `2`, `3`.

* `Cell`: The views with the outline `3 6 1 2 5`, in coordinates (`outline`). `unimodal`: It is unimodal. `level5`, `level2`: The level lines of `5` and `2`.
* `isLocallyRupert_of_heights`: The two comparisons of heights, for a view that may be in the plane of `036`.
* `turn`: The direction in which we turn the view. `coords`: All heights, in the basis `x 3 - x 0`, `turn`, `x 3 - x 2`.
* `cap_not_below`: In the view along the edge, `5` is not lower than `2`. This uses the outline `1 2 5 0 6`.
* `exists_tilt_edge`, `cap_not_above_of_le`, `not_similar`: The same if the outer face `124` is parallel to the edge `03`.
* `rows`, `rows'`: The products that are not negative. `lower_bound`: The combination in which the product of `x 3 - x 2` with itself cancels.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.NextToAHubEdge

open Minimality.TricappedInterval Minimality.HubInFront

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g u v : ℝ³} {t s : ℝ}

/-! ### The outline `3 6 1 2 5` -/

/-- The signs of all faces next to the outline, except `036`. The view is `y1 • (x 1 - x 0) + y2 • (x 2 - x 0) + y3 • (x 3 - x 0)`. -/
structure Cell (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (y1 y2 y3 : ℝ) : Prop where
  s : 0 < y1 + y2 + y3
  o1 : y1 < d 1 * (y1 + y2 + y3)
  o2 : y2 < d 2 * (y1 + y2 + y3)
  o3 : d 3 * (y1 + y2 + y3) < y3
  r12 : 0 < d 1 * y2 + b 1 2 * y1
  r13 : 0 < d 1 * y3 + b 1 3 * y1
  r23 : 0 < d 2 * y3 + b 2 3 * y2

abbrev CellAt (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (e f g u : ℝ³) : Prop := Cell d b ⟪e, u⟫ ⟪f, u⟫ ⟪g, u⟫

/-- The face `036` is hidden if this number is positive. -/
noncomputable abbrev R21 (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (e f u : ℝ³) : ℝ := d 2 * ⟪e, u⟫ + b 2 1 * ⟪f, u⟫

theorem isOpen_cell : IsOpen {u | CellAt d b e f g u} := by
  have h : {u | CellAt d b e f g u} = {u | 0 < ⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫} ∩ ({u | ⟪e, u⟫ < d 1 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫)} ∩ ({u | ⟪f, u⟫ < d 2 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫)} ∩
      ({u | d 3 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) < ⟪g, u⟫} ∩ ({u | 0 < d 1 * ⟪f, u⟫ + b 1 2 * ⟪e, u⟫} ∩ ({u | 0 < d 1 * ⟪g, u⟫ + b 1 3 * ⟪e, u⟫} ∩ {u | 0 < d 2 * ⟪g, u⟫ + b 2 3 * ⟪f, u⟫}))))) := by
    ext u
    exact ⟨fun h => ⟨h.s, h.o1, h.o2, h.o3, h.r12, h.r13, h.r23⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
  rw [h]
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

theorem outline (hS : Solid x) (F : Frame x d b e f g) (h : CellAt d b e f g u) (h' : 0 < R21 d b e f u) : HasOutline x u ![3, 6, 1, 2, 5] := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := F.signs
  obtain ⟨m1, h1⟩ := hS {1, 2, 3} (by decide)
  obtain ⟨m2, h2⟩ := hS {0, 3, 5} (by decide)
  obtain ⟨m3, h3⟩ := hS {0, 2, 5} (by decide)
  obtain ⟨m4, h4⟩ := hS {0, 3, 6} (by decide)
  obtain ⟨m5, h5⟩ := hS {0, 1, 6} (by decide)
  obtain ⟨m8, h8⟩ := hS {2, 3, 5} (by decide)
  obtain ⟨m9, h9⟩ := hS {1, 3, 6} (by decide)
  obtain ⟨m10, h10⟩ := hS {1, 2, 4} (by decide)
  obtain ⟨K1, K10, k1⟩ := s1 _ h1
  obtain ⟨K2, K20, k2⟩ := s2 _ h2
  obtain ⟨K3, K30, k3⟩ := s3 _ h3
  obtain ⟨K4, K40, k4⟩ := s4 _ h4
  obtain ⟨K5, K50, k5⟩ := s5 _ h5
  obtain ⟨K8, K80, k8⟩ := s8 _ h8
  obtain ⟨K9, K90, k9⟩ := s9 _ h9
  obtain ⟨K10', K100, k10⟩ := s10 _ h10
  have p1 : 0 < ⟪m1, u⟫ := by rw [k1]; linarith [mul_pos K10 h.s]
  have p2 : ⟪m2, u⟫ < 0 := by rw [k2]; linarith [mul_pos K20 h.r12]
  have p3 : ⟪m3, u⟫ < 0 := by rw [k3]; linarith [mul_pos K30 h.r13]
  have p4 : ⟪m4, u⟫ < 0 := by rw [k4]; linarith [mul_pos K40 h']
  have p5 : ⟪m5, u⟫ < 0 := by rw [k5]; linarith [mul_pos K50 h.r23]
  have p8 : 0 < ⟪m8, u⟫ := by rw [k8]; linarith [mul_pos K80 (sub_pos.2 h.o1)]
  have p9 : 0 < ⟪m9, u⟫ := by rw [k9]; linarith [mul_pos K90 (sub_pos.2 h.o2)]
  have p10 : ⟪m10, u⟫ < 0 := by rw [k10]; linarith [mul_pos K100 (sub_pos.2 h.o3)]
  have u0 : u ≠ 0 := by rintro rfl; simp at p1
  refine ⟨u0, fun l => ?_⟩
  fin_cases l
  exacts [side h9 h4 p9 p4 3 6, side h9 h5 p9 p5 6 1, side h1 h10 p1 p10 1 2, side h8 h3 p8 p3 2 5, side h8 h2 p8 p2 5 3]

theorem inj1 : Function.Injective (![3, 6, 1, 2, 5] : Fin (4 + 1) → Fin 7) := by decide

/-- Unimodal: `6` is higher than one of its neighbors. -/
theorem unimodal (hO : HasOutline x u ![3, 6, 1, 2, 5]) (h21 : ⟪u, x 2⟫ < ⟪u, x 1⟫) (h53 : ⟪u, x 5⟫ < ⟪u, x 3⟫) (h : ⟪u, x 1⟫ < ⟪u, x 6⟫ ∨ ⟪u, x 3⟫ < ⟪u, x 6⟫) :
    IsLocallyRupert (univ.image x) := by
  simp only [real_inner_comm _ u] at h21 h53 h
  rcases h with h | h
  · refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) inj1 hO 0 fun l l1 l2 => ?_
    fin_cases l
    exacts [absurd rfl l1, absurd rfl l2, Or.inl h, Or.inl h21, Or.inr h53]
  · refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) inj1 hO 1 fun l l1 l2 => ?_
    fin_cases l
    exacts [Or.inr h, absurd rfl l1, absurd rfl l2, Or.inl h21, Or.inr h53]

/-- A linear function on the screen, with given values at the corners of the base. -/
theorem screen (F : Frame x d b e f g) {P Q R : ℝ} (h : P * ⟪e, u⟫ + Q * ⟪f, u⟫ + R * ⟪g, u⟫ = 0) : ∃ m : ℝ³, ⟪m, u⟫ = 0 ∧ ⟪m, x 1 - x 0⟫ = P ∧ ⟪m, x 2 - x 0⟫ = Q ∧ ⟪m, x 3 - x 0⟫ = R ∧
    D d b 1 2 3 * ⟪m, x 5 - x 0⟫ = -(d 1) * P + b 1 2 * Q + b 1 3 * R := by
  have k1 : ⟪P • e + Q • f + R • g, x 1 - x 0⟫ = P := by simp only [inner_add_left, real_inner_smul_left, F.e1, F.f1, F.g1]; ring
  have k2 : ⟪P • e + Q • f + R • g, x 2 - x 0⟫ = Q := by simp only [inner_add_left, real_inner_smul_left, F.e2, F.f2, F.g2]; ring
  have k3 : ⟪P • e + Q • f + R • g, x 3 - x 0⟫ = R := by simp only [inner_add_left, real_inner_smul_left, F.e3, F.f3, F.g3]; ring
  refine ⟨P • e + Q • f + R • g, ?_, k1, k2, k3, ?_⟩
  · simp only [inner_add_left, real_inner_smul_left]; exact h
  · rw [F.T.ci.inner, k1, k2, k3]

theorem diff (m : ℝ³) (a c : Fin 7) : ⟪m, x a - x c⟫ = ⟪m, x a - x 0⟫ - ⟪m, x c - x 0⟫ := by rw [← inner_sub_right]; congr 1; abel

/-- The level of `5` leaves the shadow through the side `12`. -/
theorem level5 (F : Frame x d b e f g) (hO : HasOutline x u ![3, 6, 1, 2, 5]) (h : CellAt d b e f g u) (far : ⟪e, u⟫ + ⟪f, u⟫ ≤ (d 1 - b 1 2) * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫))
    (h1 : ⟪u, x 5⟫ < ⟪u, x 1⟫) (h3 : ⟪u, x 5⟫ < ⟪u, x 3⟫) (h6 : ⟪u, x 5⟫ < ⟪u, x 6⟫) (h2 : ⟪u, x 2⟫ < ⟪u, x 5⟫) : IsLocallyRupert (univ.image x) := by
  obtain ⟨u0, o⟩ := hO
  have hO' : HasOutline x u ![5, 3, 6, 1, 2] := ⟨u0, fun l => by fin_cases l; exacts [o 4, o 0, o 1, o 2, o 3]⟩
  obtain ⟨m, m0, a1, a2, a3, a5⟩ := screen F (u := u) (P := -⟪g, u⟫) (Q := -⟪g, u⟫) (R := ⟪e, u⟫ + ⟪f, u⟫) (by ring)
  have k : ⟪e, u⟫ + ⟪f, u⟫ ≤ ⟪m, x 5 - x 0⟫ := by
    refine le_of_mul_le_mul_left (a := D d b 1 2 3) ?_ F.T.ci.D0
    rw [a5]; simp only [D]; linarith
  have := h.s
  refine HubInFront.level (k := 4) (a := 3) (g := m) (r := ![5, 3, 6, 1, 2]) (by decide) hO' (by norm_num) (by norm_num) (fun l l1 l2 => ?_) (fun l l1 l2 => ?_) m0 ?_ ?_ ?_ ?_
  · interval_cases l
    exacts [h3, h6, h1]
  · interval_cases l
    exact h2
  · show ⟪m, x 2 - x 1⟫ = 0
    rw [diff, a1, a2, sub_self]
  · show 0 < ⟪m, x 5 - x 1⟫
    rw [diff, a1]; linarith
  · show ⟪m, x 3 - x 5⟫ ≤ 0
    rw [diff, a3]; linarith
  · show ⟪m, x 2 - x 5⟫ ≤ 0
    rw [diff, a2]; linarith

/-- The level of `2` leaves the shadow through the side `35`. -/
theorem level2 (F : Frame x d b e f g) (hO : HasOutline x u ![3, 6, 1, 2, 5]) (h : CellAt d b e f g u) (far : ⟪e, u⟫ + ⟪f, u⟫ ≤ (d 1 - b 1 2) * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫))
    (h1 : ⟪u, x 2⟫ < ⟪u, x 1⟫) (h3 : ⟪u, x 2⟫ < ⟪u, x 3⟫) (h6 : ⟪u, x 2⟫ < ⟪u, x 6⟫) (h5 : ⟪u, x 5⟫ < ⟪u, x 2⟫) : IsLocallyRupert (univ.image x) := by
  obtain ⟨u0, o⟩ := hO
  have hO' : HasOutline x u ![2, 1, 6, 3, 5] := ⟨u0, fun l => by
    fin_cases l
    exacts [Side.symm (o 2), Side.symm (o 1), Side.symm (o 0), Side.symm (o 4), Side.symm (o 3)]⟩
  obtain ⟨m, m0, a1, a2, a3, a5⟩ := screen F (u := u) (P := (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) * b 1 2 + ⟪f, u⟫ - (d 1 * ⟪f, u⟫ + b 1 2 * ⟪e, u⟫))
    (Q := (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) * d 1 - ⟪e, u⟫ - (d 1 * ⟪f, u⟫ + b 1 2 * ⟪e, u⟫)) (R := -(d 1 * ⟪f, u⟫ + b 1 2 * ⟪e, u⟫)) (by ring)
  have k : ⟪m, x 5 - x 0⟫ = -(d 1 * ⟪f, u⟫ + b 1 2 * ⟪e, u⟫) := by
    refine mul_left_cancel₀ F.T.ci.D0.ne' ?_
    rw [a5]; simp only [D]; ring
  have := h.o1
  refine HubInFront.level (k := 4) (a := 3) (g := m) (r := ![2, 1, 6, 3, 5]) (by decide) hO' (by norm_num) (by norm_num) (fun l l1 l2 => ?_) (fun l l1 l2 => ?_) m0 ?_ ?_ ?_ ?_
  · interval_cases l
    exacts [h1, h6, h3]
  · interval_cases l
    exact h5
  · show ⟪m, x 5 - x 3⟫ = 0
    rw [diff, a3, k, sub_self]
  · show 0 < ⟪m, x 2 - x 3⟫
    rw [diff, a2, a3]; linarith
  · show ⟪m, x 1 - x 2⟫ ≤ 0
    rw [diff, a1, a2]; linarith
  · show ⟪m, x 5 - x 2⟫ ≤ 0
    rw [diff, a2, k]; linarith

/-! ### Tilting the view -/

theorem path (y : ℝ³) {O : Set ℝ³} (hO : IsOpen O) (h : v ∈ O) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), v + ε • y ∈ O := by
  have c : Continuous fun ε : ℝ => v + ε • y := by fun_prop
  exact (c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (hO.mem_nhds (by simpa using h))

/-- A view in the plane of `036` can be tilted so that this face is hidden, and so that a given vector is not perpendicular to the view. -/
theorem exists_tilt (F : Frame x d b e f g) (hv : CellAt d b e f g v) (h0 : 0 ≤ R21 d b e f v) {O : Set ℝ³} (hO : IsOpen O) (hvO : v ∈ O) {y : ℝ³} (hy : y ≠ 0) :
    ∃ u ∈ O, CellAt d b e f g u ∧ 0 < R21 d b e f u ∧ ⟪y, u⟫ ≠ 0 := by
  obtain ⟨ε, h1, h2, h3⟩ := ((path (x 2 - x 0) hO hvO).and ((path (x 2 - x 0) isOpen_cell hv).and self_mem_nhdsWithin)).exists
  have ε0 : 0 < ε := h3
  have k : 0 < R21 d b e f (v + ε • (x 2 - x 0)) := by
    simp only [R21, inner_add_right, real_inner_smul_right, F.e2, F.f2] at h0 ⊢
    linarith [mul_pos F.T.cj.b0 ε0]
  by_cases h : ⟪y, v + ε • (x 2 - x 0)⟫ = 0
  · have o : IsOpen {u : ℝ³ | 0 < R21 d b e f u} := isOpen_lt (by fun_prop) (by fun_prop)
    obtain ⟨δ, g1, g2, g3, g4⟩ := ((path y hO h1).and ((path y isOpen_cell h2).and ((path y o k).and self_mem_nhdsWithin))).exists
    refine ⟨_, g1, g2, g3, ?_⟩
    rw [inner_add_right, h, zero_add, real_inner_smul_right]
    exact mul_ne_zero (ne_of_gt g4) (real_inner_self_pos.2 hy).ne'
  · exact ⟨_, h1, h2, k, h⟩

theorem isOpen_heights (a c : Fin 7) : IsOpen {u : ℝ³ | ⟪u, x a⟫ < ⟪u, x c⟫} := isOpen_lt (by fun_prop) (by fun_prop)

theorem isLocallyRupert_of_heights (hS : Solid x) (F : Frame x d b e f g) (hv : CellAt d b e f g v) (h0 : 0 ≤ R21 d b e f v)
    (far : ⟪e, v⟫ + ⟪f, v⟫ < (d 1 - b 1 2) * (⟪e, v⟫ + ⟪f, v⟫ + ⟪g, v⟫)) (h21 : ⟪v, x 2⟫ < ⟪v, x 1⟫) (h23 : ⟪v, x 2⟫ < ⟪v, x 3⟫) (h53 : ⟪v, x 5⟫ < ⟪v, x 3⟫)
    (h56 : ⟪v, x 5⟫ < ⟪v, x 6⟫) (h26 : ⟪v, x 2⟫ < ⟪v, x 6⟫) : IsLocallyRupert (univ.image x) := by
  have o : IsOpen {u : ℝ³ | ⟪e, u⟫ + ⟪f, u⟫ < (d 1 - b 1 2) * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫)} := isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨u, ⟨a1, a2, a3, a4, a5, a6⟩, hu, k, ne⟩ := exists_tilt F hv h0
    (o.inter ((isOpen_heights 2 1).inter ((isOpen_heights 2 3).inter ((isOpen_heights 5 3).inter ((isOpen_heights 5 6).inter (isOpen_heights 2 6))))))
    ⟨far, h21, h23, h53, h56, h26⟩ (y := x 5 - x 2) (sub_ne_zero.2 (hS.injective.ne (by decide)))
  replace a1 : ⟪e, u⟫ + ⟪f, u⟫ < (d 1 - b 1 2) * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) := a1
  replace a2 : ⟪u, x 2⟫ < ⟪u, x 1⟫ := a2
  replace a3 : ⟪u, x 2⟫ < ⟪u, x 3⟫ := a3
  replace a4 : ⟪u, x 5⟫ < ⟪u, x 3⟫ := a4
  replace a5 : ⟪u, x 5⟫ < ⟪u, x 6⟫ := a5
  replace a6 : ⟪u, x 2⟫ < ⟪u, x 6⟫ := a6
  have hO := outline hS F hu k
  by_cases h : ⟪u, x 1⟫ < ⟪u, x 6⟫ ∨ ⟪u, x 3⟫ < ⟪u, x 6⟫
  · exact unimodal hO a2 a4 h
  push Not at h
  rw [real_inner_comm, inner_sub_right] at ne
  rcases lt_or_gt_of_ne (sub_ne_zero.1 ne) with l | l
  · exact level2 F hO hu a1.le a2 a3 a6 l
  · exact level5 F hO hu a1.le (a5.trans_le h.1) a4 a5 l

/-! ### The direction in which we turn -/

/-- The direction in which we turn the view, for `s = d 2 / b 2 1`. -/
noncomputable abbrev turn (x : Fin 7 → ℝ³) (s : ℝ) : ℝ³ := view x 3 1 2 (1 - s) s

theorem inner_turn (m : ℝ³) (s : ℝ) : ⟪m, turn x s⟫ = ⟪m, x 1 - x 0⟫ - (1 - s) * ⟪m, x 3 - x 0⟫ - s * ⟪m, x 2 - x 0⟫ := inner_view' m _ _

/-- The numbers `s = d 2 / b 2 1` and `c = b 1 2 - d 1 * s`. -/
structure Turn (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (s c : ℝ) : Prop where
  s0 : 0 < s
  s1 : s < 1
  hs : b 2 1 * s = d 2
  hc : c = b 1 2 - d 1 * s
  c0 : 0 < c

theorem exists_turn (F : Frame x d b e f g) (h : d 2 < b 2 1) : Turn d b (d 2 / b 2 1) (b 1 2 - d 1 * (d 2 / b 2 1)) := by
  have b0 := F.T.cj.b0
  have hs : b 2 1 * (d 2 / b 2 1) = d 2 := by field_simp
  refine ⟨div_pos F.T.cj.d0 b0, (div_lt_one b0).2 h, hs, rfl, pos_of_mul_pos_right (a := b 2 1) ?_ b0.le⟩
  have e : b 2 1 * (b 1 2 - d 1 * (d 2 / b 2 1)) = b 1 2 * b 2 1 - d 1 * d 2 := by linear_combination (-d 1) * hs
  rw [e]; exact sub_pos.2 F.T.ij

theorem lt_of_fold (F : Frame x d b e f g) (h : b 1 2 ≤ d 1) : d 2 < b 2 1 := one_lt_of_fold F.T.ij h F.T.ci.b0 F.T.cj.b0

theorem cell_at (F : Frame x d b e f g) {c : ℝ} (S : Turn d b s c) (t0 : 0 < t) (t1 : t < d 1) (t2 : t * (1 - s) < 1 - d 3) (t3 : t * (b 2 1 + b 2 3 - d 2) < b 2 1) :
    CellAt d b e f g (x 3 - x 0 + t • turn x s) ∧ R21 d b e f (x 3 - x 0 + t • turn x s) = 0 ∧
      ⟪e, x 3 - x 0 + t • turn x s⟫ + ⟪f, x 3 - x 0 + t • turn x s⟫ = t * (1 - s) ∧
      ⟪e, x 3 - x 0 + t • turn x s⟫ + ⟪f, x 3 - x 0 + t • turn x s⟫ + ⟪g, x 3 - x 0 + t • turn x s⟫ = 1 := by
  have e0 : ⟪e, x 3 - x 0 + t • turn x s⟫ = t := by rw [inner_add_right, real_inner_smul_right, inner_turn, F.e1, F.e2, F.e3]; ring
  have f0 : ⟪f, x 3 - x 0 + t • turn x s⟫ = -(t * s) := by rw [inner_add_right, real_inner_smul_right, inner_turn, F.f1, F.f2, F.f3]; ring
  have g0 : ⟪g, x 3 - x 0 + t • turn x s⟫ = 1 - t * (1 - s) := by rw [inner_add_right, real_inner_smul_right, inner_turn, F.g1, F.g2, F.g3]; ring
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have d3 := F.T.ck.d0
  have ts := mul_pos t0 S.s0
  have g1 : 0 < 1 - t * (1 - s) := by linarith
  have hsum : t + -(t * s) + (1 - t * (1 - s)) = 1 := by ring
  simp only [CellAt, R21, e0, f0, g0]
  refine ⟨⟨by rw [hsum]; exact one_pos, by rw [hsum]; linarith, by rw [hsum]; linarith, by rw [hsum]; linarith, ?_, ?_, ?_⟩, ?_, by ring, hsum⟩
  · have := mul_pos t0 S.c0
    rw [S.hc] at this; linarith
  · exact add_pos (mul_pos d1 g1) (mul_pos F.T.ci.b1 t0)
  · have := mul_pos S.s0 (sub_pos.2 t3)
    have e1 : d 2 * (1 - t * (1 - s)) + b 2 3 * -(t * s) = s * (b 2 1 - t * (b 2 1 + b 2 3 - d 2)) := by linear_combination (t - 1) * S.hs
    rw [e1]; exact this
  · linear_combination (-t) * S.hs

/-- The heights of all vertices above the hub, in a basis. -/
theorem coords (F : Frame x d b e f g) {c : ℝ} (S : Turn d b s c) (m : ℝ³) :
    ⟪m, x 1 - x 0⟫ = ⟪m, x 3 - x 0⟫ + ⟪m, turn x s⟫ - s * ⟪m, x 3 - x 2⟫ ∧ ⟪m, x 2 - x 0⟫ = ⟪m, x 3 - x 0⟫ - ⟪m, x 3 - x 2⟫ ∧
    D d b 1 2 3 * ⟪m, x 5 - x 0⟫ = (D d b 1 2 3 - 1) * ⟪m, x 3 - x 0⟫ - d 1 * ⟪m, turn x s⟫ - c * ⟪m, x 3 - x 2⟫ ∧
    D d b 2 1 3 * ⟪m, x 6 - x 0⟫ = (D d b 2 1 3 - 1) * ⟪m, x 3 - x 0⟫ + b 2 1 * ⟪m, turn x s⟫ ∧
    D d b 3 1 2 * ⟪m, x 4 - x 0⟫ = (D d b 3 1 2 - 1) * ⟪m, x 3 - x 0⟫ + b 3 1 * ⟪m, turn x s⟫ - (b 3 1 * s + b 3 2) * ⟪m, x 3 - x 2⟫ := by
  rw [inner_turn, diff m 3 2, F.T.ci.inner, F.T.cj.inner, F.T.ck.inner, S.hc]
  simp only [D]
  refine ⟨by ring, by ring, by ring, ?_, by ring⟩
  linear_combination (⟪m, x 2 - x 0⟫ - ⟪m, x 3 - x 0⟫) * S.hs

/-! ### The view along the edge -/

/-- The caps are not both at the level of the hub or below. -/
theorem not_both {d1 d2 b12 b21 b13 b23 A X Z L M D1 D2 : ℝ} (d10 : 0 < d1) (b210 : 0 < b21) (b130 : 0 < b13) (b230 : 0 < b23) (hf : d1 * d2 < b12 * b21) (D10 : 0 < D1) (D20 : 0 < D2)
    (eL : D1 * L = -d1 * A + b12 * X + b13 * Z) (eM : D2 * M = b21 * A - d2 * X + b23 * Z) (X0 : 0 ≤ X) (Z0 : 0 < Z) (hL : L ≤ 0) (hM : M ≤ 0) : False := by
  have h3 := mul_nonneg b210.le (mul_nonneg D10.le (neg_nonneg.2 hL))
  have h4 := mul_nonneg d10.le (mul_nonneg D20.le (neg_nonneg.2 hM))
  have h5 := mul_pos (mul_pos b210 b130) Z0
  have h6 := mul_pos (mul_pos d10 b230) Z0
  have h7 := mul_nonneg (sub_pos.2 hf).le X0
  have e1 : b21 * (D1 * -L) = -(b21 * (-d1 * A + b12 * X + b13 * Z)) := by rw [← eL]; ring
  have e2 : d1 * (D2 * -M) = -(d1 * (b21 * A - d2 * X + b23 * Z)) := by rw [← eM]; ring
  rw [e1] at h3; rw [e2] at h4
  linarith

theorem inj2 : Function.Injective (![1, 2, 5, 0, 6] : Fin (4 + 1) → Fin 7) := by decide

/-- In the view along the edge `03`, the cap `5` is not lower than the corner `2`. -/
theorem cap_not_below (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h3 : d 3 ≤ 1) (h2 : d 2 < b 2 1) : ⟪x 3 - x 0, x 2 - x 0⟫ ≤ ⟪x 3 - x 0, x 5 - x 0⟫ := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  have T := F.T.rot.rot.swap
  have rk : ⟪x 3 - x 0, x 2 - x 0⟫ < ⟪x 3 - x 0, x 1 - x 0⟫ := inner_lt_inner F.T.rot hS.injective hN h2
  have c : Continuous fun ε : ℝ => view x 1 3 2 ε ε := by unfold view; fun_prop
  have v0 : view x 1 3 2 0 0 = x 3 - x 0 := by simp [view]
  have O : ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasOutline x (view x 1 3 2 ε ε) ![1, 2, 5, 0, 6] := by
    filter_upwards [self_mem_nhdsWithin, ev0 (f := fun ε => 1 - ε - ε) (by fun_prop) (by norm_num),
      ev0 (f := fun ε => d 1 - b 1 3 * ε) (by fun_prop) (by simpa using F.T.ci.d0), ev0 (f := fun ε => d 2 - b 2 3 * ε) (by fun_prop) (by simpa using F.T.cj.d0),
      ev0 (f := fun ε => b 3 1 - d 3 * ε) (by fun_prop) (by simpa using F.T.ck.b0), ev0 (f := fun ε => b 3 2 - d 3 * ε) (by fun_prop) (by simpa using F.T.ck.b1)] with ε e0 e1 e3 e4 e5 e6
    have e0' : 0 < ε := e0
    have e2 := mul_nonneg (sub_nonneg.2 h3) e1.le
    exact outline_pent T ⟨e0, e0, by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith) (by linarith)
  have up := O.mono fun ε h => caps_above_hub T hS.injective hN h
  have u5 : 0 ≤ ⟪x 5 - x 0, x 3 - x 0⟫ := by
    rw [← v0]; exact lim0 (f := fun ε => ⟪x 5 - x 0, view x 1 3 2 ε ε⟫) (by fun_prop) (up.mono fun _ h => h.1)
  have Z0 : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hS.injective.ne (by decide)))
  have one : 0 < ⟪x 5 - x 0, x 3 - x 0⟫ ∨ 0 < ⟪x 6 - x 0, x 3 - x 0⟫ := by
    by_contra h
    push Not at h
    rw [real_inner_comm, real_inner_comm (x 3 - x 0)] at h
    rw [real_inner_comm] at u5
    exact not_both F.T.ci.d0 F.T.cj.b0 F.T.ci.b1 F.T.cj.b1 F.T.ij F.T.ci.D0 F.T.cj.D0 (F.T.ci.inner (x 3 - x 0)) (by rw [F.T.cj.inner]; ring) (u5.trans hlt.le) Z0 h.1 h.2
  have q52 := ev0 (f := fun ε => ⟪x 2 - x 0, view x 1 3 2 ε ε⟫ - ⟪x 5 - x 0, view x 1 3 2 ε ε⟫) (by fun_prop) (by
    simp only [v0]; rw [real_inner_comm, real_inner_comm (x 3 - x 0) (x 5 - x 0)]; linarith)
  have q21 := ev0 (f := fun ε => ⟪x 1 - x 0, view x 1 3 2 ε ε⟫ - ⟪x 2 - x 0, view x 1 3 2 ε ε⟫) (by fun_prop) (by
    simp only [v0]; rw [real_inner_comm, real_inner_comm (x 3 - x 0) (x 2 - x 0)]; linarith)
  have q0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪x 5 - x 0, view x 1 3 2 ε ε⟫ ∨ 0 < ⟪x 6 - x 0, view x 1 3 2 ε ε⟫ := by
    rcases one with h | h
    · exact (ev0 (f := fun ε => ⟪x 5 - x 0, view x 1 3 2 ε ε⟫) (by fun_prop) (by simp only [v0]; exact h)).mono fun _ => Or.inl
    · exact (ev0 (f := fun ε => ⟪x 6 - x 0, view x 1 3 2 ε ε⟫) (by fun_prop) (by simp only [v0]; exact h)).mono fun _ => Or.inr
  obtain ⟨ε, hO, l1, l2, l3⟩ := (O.and (q52.and (q21.and q0))).exists
  have L0 : ⟪x 0 - x 0, view x 1 3 2 ε ε⟫ = 0 := by simp
  rw [← L0] at l3
  refine hN (LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) inj2 hO 4 fun l k1 k2 => ?_)
  fin_cases l
  exacts [absurd rfl k2, Or.inl (inner_lt (sub_pos.1 l2)), Or.inl (inner_lt (sub_pos.1 l1)), l3.imp inner_lt inner_lt, absurd rfl k1]

/-! ### Products that are not negative -/

/-- Here `Z`, `p`, `V` are the products of `w = x 3 - x 0` with itself, with `turn`, and with `y = x 3 - x 2`, and `U = ⟪turn, turn⟫`, `q = ⟪turn, y⟫`. -/
structure Rows (D1 d1 c Z p V U q : ℝ) : Prop where
  Z0 : 0 < Z
  p0 : 0 ≤ p
  V0 : 0 < V
  U0 : 0 < U
  q0 : 0 ≤ q
  r1 : Z + d1 * p ≤ (D1 - c) * V

theorem rows (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h3 : d 3 ≤ 1) (h2 : d 2 < b 2 1) {c : ℝ} (S : Turn d b s c) :
    Rows (D d b 1 2 3) (d 1) c ⟪x 3 - x 0, x 3 - x 0⟫ ⟪x 3 - x 0, turn x s⟫ ⟪x 3 - x 0, x 3 - x 2⟫ ⟪turn x s, turn x s⟫ ⟪turn x s, x 3 - x 2⟫ := by
  obtain ⟨o1, -, o3, -⟩ := interval F.T.rot hS.injective hN h2 (s := s) S.hs.ge S.s1.le (by linarith [S.c0, S.hc])
  have Z0 : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hS.injective.ne (by decide)))
  have cb := cap_not_below hS F hN h3 h2
  have rk : ⟪x 3 - x 0, x 2 - x 0⟫ < ⟪x 3 - x 0, x 1 - x 0⟫ := inner_lt_inner F.T.rot hS.injective hN h2
  have D0 := F.T.ci.D0
  obtain ⟨k1, k2, k5, -, -⟩ := coords F S (x 3 - x 0)
  have cb' := mul_nonneg D0.le (sub_nonneg.2 cb)
  have r1 : ⟪x 3 - x 0, x 3 - x 0⟫ + d 1 * ⟪x 3 - x 0, turn x s⟫ ≤ (D d b 1 2 3 - c) * ⟪x 3 - x 0, x 3 - x 2⟫ := by
    rw [mul_sub, k5, k2] at cb'; linarith
  refine ⟨Z0, o1, ?_, real_inner_self_pos.2 (F.T.rot.view_ne _ _), by rw [real_inner_comm]; exact o3, r1⟩
  by_contra hV
  have e5 := F.T.ci.inner (x 3 - x 0)
  rw [mul_sub, e5] at cb'
  have hV' := not_lt.1 hV
  have a1 := mul_nonneg F.T.ci.b1.le (neg_nonneg.2 hV')
  have a2 := mul_pos F.T.ci.d0 (sub_pos.2 rk)
  have e3 : ⟪x 3 - x 0, x 3 - x 0⟫ = ⟪x 3 - x 0, x 2 - x 0⟫ + ⟪x 3 - x 0, x 3 - x 2⟫ := by linarith
  have X0 : 0 < ⟪x 3 - x 0, x 2 - x 0⟫ := by linarith
  rw [e3] at cb'
  simp only [D] at cb'
  linarith

/-- Three differences of heights are positive in all these views. -/
theorem Rows.order {D1 d1 c Z p V U q t s : ℝ} (R : Rows D1 d1 c Z p V U q) (d10 : 0 < d1) (c0 : 0 < c) (s1 : s < 1) (t0 : 0 ≤ t) :
    0 < Z + d1 * p + c * V + t * (p + d1 * U + c * q) ∧ 0 < V + t * q ∧ 0 < p + (1 - s) * V + t * (U + (1 - s) * q) := by
  obtain ⟨Z0, p0, V0, U0, q0, -⟩ := R
  have := sub_pos.2 s1
  exact ⟨by positivity, by positivity, by positivity⟩

theorem abs_height (m : ℝ³) (a c : Fin 7) (h : ⟪m, x a - x 0⟫ < ⟪m, x c - x 0⟫) : ⟪m, x a⟫ < ⟪m, x c⟫ := by
  rw [inner_sub_right, inner_sub_right] at h; linarith

theorem order_at (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h3 : d 3 ≤ 1) (h2 : d 2 < b 2 1) {c : ℝ} (S : Turn d b s c) (t0 : 0 ≤ t) :
    ⟪x 3 - x 0 + t • turn x s, x 2⟫ < ⟪x 3 - x 0 + t • turn x s, x 1⟫ ∧ ⟪x 3 - x 0 + t • turn x s, x 2⟫ < ⟪x 3 - x 0 + t • turn x s, x 3⟫ ∧
      ⟪x 3 - x 0 + t • turn x s, x 5⟫ < ⟪x 3 - x 0 + t • turn x s, x 3⟫ := by
  obtain ⟨g1, g2, g3⟩ := (rows hS F hN h3 h2 S).order F.T.ci.d0 S.c0 S.s1 t0
  obtain ⟨k1, k2, k5, -, -⟩ := coords F S (x 3 - x 0 + t • turn x s)
  have e1 : ⟪x 3 - x 0 + t • turn x s, x 3 - x 0⟫ = ⟪x 3 - x 0, x 3 - x 0⟫ + t * ⟪x 3 - x 0, turn x s⟫ := by rw [inner_add_left, real_inner_smul_left, real_inner_comm (x 3 - x 0) (turn x s)]
  have e2 : ⟪x 3 - x 0 + t • turn x s, turn x s⟫ = ⟪x 3 - x 0, turn x s⟫ + t * ⟪turn x s, turn x s⟫ := by rw [inner_add_left, real_inner_smul_left]
  have e3 : ⟪x 3 - x 0 + t • turn x s, x 3 - x 2⟫ = ⟪x 3 - x 0, x 3 - x 2⟫ + t * ⟪turn x s, x 3 - x 2⟫ := by rw [inner_add_left, real_inner_smul_left]
  refine ⟨abs_height _ _ _ ?_, abs_height _ _ _ ?_, abs_height _ _ _ ?_⟩
  · rw [k1, k2, e2, e3]; linarith
  · rw [k2, e3]; linarith
  · refine lt_of_mul_lt_mul_left (a := D d b 1 2 3) ?_ F.T.ci.D0.le
    rw [k5, e1, e2, e3]; linarith

/-! ### The heights in the view along the edge -/

theorem cap_not_above (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h3 : d 3 < 1) (h2 : d 2 < b 2 1) :
    ⟪x 3 - x 0, x 6⟫ ≤ ⟪x 3 - x 0, x 1⟫ ∧ ⟪x 3 - x 0, x 6⟫ ≤ ⟪x 3 - x 0, x 3⟫ := by
  have S := exists_turn F h2
  by_contra h
  have h' : ⟪x 3 - x 0, x 1⟫ < ⟪x 3 - x 0, x 6⟫ ∨ ⟪x 3 - x 0, x 3⟫ < ⟪x 3 - x 0, x 6⟫ := by
    by_contra h''; push Not at h''; exact h h''
  obtain ⟨a1, -, a3⟩ := order_at hS F hN h3.le h2 S le_rfl
  simp only [zero_smul, add_zero] at a1 a3
  have o : IsOpen {u : ℝ³ | ⟪u, x 1⟫ < ⟪u, x 6⟫ ∨ ⟪u, x 3⟫ < ⟪u, x 6⟫} := (isOpen_heights 1 6).union (isOpen_heights 3 6)
  have O := o.inter ((isOpen_heights (x := x) 2 1).inter (isOpen_heights (x := x) 5 3))
  have t0' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, t0, t1, t2, t3, t4⟩ := (t0'.and ((path (turn x (d 2 / b 2 1)) O (v := x 3 - x 0) ⟨h', a1, a3⟩).and
    ((ev0 (f := fun t => d 1 - t) (by fun_prop) (by simpa using F.T.ci.d0)).and
      ((ev0 (f := fun t => 1 - d 3 - t * (1 - d 2 / b 2 1)) (by fun_prop) (by simpa using h3)).and
        (ev0 (f := fun t => b 2 1 - t * (b 2 1 + b 2 3 - d 2)) (by fun_prop) (by simpa using F.T.cj.b0)))))).exists
  obtain ⟨hc, hr, -, -⟩ := cell_at F S t0 (sub_pos.1 t2) (sub_pos.1 t3) (sub_pos.1 t4)
  obtain ⟨u, ⟨c1, c2, c3⟩, hu, k, -⟩ := exists_tilt F hc hr.ge O t1 (y := x 5 - x 2) (sub_ne_zero.2 (hS.injective.ne (by decide)))
  exact hN (unimodal (outline hS F hu k) c2 c3 c1)

/-- Next to the view along the edge `03`, the outer face `124` and the hub can be hidden also if this face is parallel to the edge (`d 3 = 1`).

Why: Tilt the view a little away from `1`, and less toward `2`. The quotient `r` of the two tilts is between `b 1 2 / d 1` and `1`. -/
theorem exists_tilt_edge (F : Frame x d b e f g) (h12 : b 1 2 < d 1) (h3 : d 3 ≤ 1) {O : Set ℝ³} (hO : IsOpen O) (hvO : x 3 - x 0 ∈ O) : ∃ u ∈ O, CellAt d b e f g u ∧ 0 < R21 d b e f u := by
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have b21 := F.T.cj.b0
  obtain ⟨r, r0, r1⟩ := exists_between ((div_lt_one d1).2 h12)
  have r2 : 0 < r := (div_pos F.T.ci.b0 d1).trans r0
  rw [div_lt_iff₀ d1] at r0
  have r3 : d 2 < b 2 1 * r := lt_of_mul_lt_mul_left (a := d 1) (by linarith [F.T.ij, mul_pos b21 (sub_pos.2 r0)]) d1.le
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, e0, q, a1, a2, a3⟩ := (pos.and ((path (r • (x 2 - x 0) - (x 1 - x 0)) hO hvO).and
    ((ev0 (f := fun ε => 1 - ε * (1 - r)) (by fun_prop) (by simp)).and
    ((ev0 (f := fun ε => d 2 * (1 - ε * (1 - r)) - ε * r) (by fun_prop) (by simpa using d2)).and
      (ev0 (f := fun ε => d 1 - b 1 3 * ε) (by fun_prop) (by simpa using d1)))))).exists
  refine ⟨_, q, ?_⟩
  have val : ∀ m : ℝ³, ⟪m, x 3 - x 0 + ε • (r • (x 2 - x 0) - (x 1 - x 0))⟫ = ⟪m, x 3 - x 0⟫ + ε * (r * ⟪m, x 2 - x 0⟫ - ⟪m, x 1 - x 0⟫) := fun m => by
    rw [inner_add_right, real_inner_smul_right, inner_sub_right m (r • _), real_inner_smul_right]
  have e1 : ⟪e, x 3 - x 0 + ε • (r • (x 2 - x 0) - (x 1 - x 0))⟫ = -ε := by rw [val, F.e1, F.e2, F.e3]; ring
  have f1 : ⟪f, x 3 - x 0 + ε • (r • (x 2 - x 0) - (x 1 - x 0))⟫ = ε * r := by rw [val, F.f1, F.f2, F.f3]; ring
  have g1 : ⟪g, x 3 - x 0 + ε • (r • (x 2 - x 0) - (x 1 - x 0))⟫ = 1 := by rw [val, F.g1, F.g2, F.g3]; ring
  have k1 := mul_pos e0 (sub_pos.2 r1)
  simp only [CellAt, R21, e1, f1, g1]
  refine ⟨⟨by linarith, ?_, by linarith, ?_, ?_, by linarith, ?_⟩, ?_⟩
  · linarith [mul_pos d1 a1]
  · linarith [mul_nonneg (sub_nonneg.2 h3) a1.le]
  · linarith [mul_pos e0 (sub_pos.2 r0)]
  · linarith [mul_pos F.T.cj.b1 (mul_pos e0 r2)]
  · linarith [mul_pos e0 (sub_pos.2 r3)]

/-- `cap_not_above`, also if the outer face `124` is parallel to the edge. -/
theorem cap_not_above_of_le (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h3 : d 3 ≤ 1) (h3' : d 3 < 1 ∨ b 1 2 < d 1) (h2 : d 2 < b 2 1) :
    ⟪x 3 - x 0, x 6⟫ ≤ ⟪x 3 - x 0, x 1⟫ ∧ ⟪x 3 - x 0, x 6⟫ ≤ ⟪x 3 - x 0, x 3⟫ := by
  rcases h3' with h | h12
  · exact cap_not_above hS F hN h h2
  by_contra h
  have h' : ⟪x 3 - x 0, x 1⟫ < ⟪x 3 - x 0, x 6⟫ ∨ ⟪x 3 - x 0, x 3⟫ < ⟪x 3 - x 0, x 6⟫ := by
    by_contra h''; push Not at h''; exact h h''
  obtain ⟨a1, -, a3⟩ := order_at hS F hN h3 h2 (exists_turn F h2) le_rfl
  simp only [zero_smul, add_zero] at a1 a3
  have o : IsOpen {u : ℝ³ | ⟪u, x 1⟫ < ⟪u, x 6⟫ ∨ ⟪u, x 3⟫ < ⟪u, x 6⟫} := (isOpen_heights 1 6).union (isOpen_heights 3 6)
  obtain ⟨u, ⟨c1, c2, c3⟩, hu, k⟩ := exists_tilt_edge F h12 h3 (o.inter ((isOpen_heights (x := x) 2 1).inter (isOpen_heights (x := x) 5 3))) ⟨h', a1, a3⟩
  exact hN (unimodal (outline hS F hu k) c2 c3 c1)

/-! ### The two comparisons -/

theorem two_comparisons_pos (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 < d 1) {c : ℝ} (S : Turn d b s c) (t0 : 0 < t) (t1 : t * (1 - s) < d 1 - b 1 2) (t2 : t * (1 - s) < 1 - d 3)
    (t3 : t * (b 2 1 + b 2 3 - d 2) < b 2 1) (h56 : ⟪x 3 - x 0 + t • turn x s, x 5⟫ < ⟪x 3 - x 0 + t • turn x s, x 6⟫)
    (h26 : ⟪x 3 - x 0 + t • turn x s, x 2⟫ < ⟪x 3 - x 0 + t • turn x s, x 6⟫) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have s1 := sub_pos.2 S.s1
  have t1' : t < d 1 := lt_of_mul_lt_mul_right (a := 1 - s) (by linarith [S.c0, S.hc]) s1.le
  obtain ⟨hc, hr, e1, e2⟩ := cell_at F S t0 t1' t2 t3
  obtain ⟨a1, a2, a3⟩ := order_at hS F hN (by linarith [mul_pos t0 s1]) (lt_of_fold F h12.le) S t0.le
  exact hN (isLocallyRupert_of_heights hS F hc hr.ge (by rw [e2, e1]; linarith) a1 a2 a3 h56 h26)

theorem two_comparisons (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 < d 1) {c : ℝ} (S : Turn d b s c) (t0 : 0 ≤ t) (t1 : t * (1 - s) < d 1 - b 1 2) (t2 : t * (1 - s) < 1 - d 3)
    (t3 : t * (b 2 1 + b 2 3 - d 2) < b 2 1) (h56 : ⟪x 3 - x 0 + t • turn x s, x 5⟫ < ⟪x 3 - x 0 + t • turn x s, x 6⟫)
    (h26 : ⟪x 3 - x 0 + t • turn x s, x 2⟫ < ⟪x 3 - x 0 + t • turn x s, x 6⟫) : IsLocallyRupert (univ.image x) := by
  rcases t0.eq_or_lt with rfl | t0
  · -- the view along the edge is a limit case
    simp only [zero_smul, add_zero] at h56 h26
    have t0' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, p0, ⟨p1, p2⟩, p3, p4, p5⟩ := (t0'.and ((path (turn x s) ((isOpen_heights (x := x) 5 6).inter (isOpen_heights (x := x) 2 6)) (v := x 3 - x 0) ⟨h56, h26⟩).and
      ((ev0 (f := fun t => d 1 - b 1 2 - t * (1 - s)) (by fun_prop) (by simpa using h12)).and
        ((ev0 (f := fun t => 1 - d 3 - t * (1 - s)) (by fun_prop) (by simpa using t2)).and
          (ev0 (f := fun t => b 2 1 - t * (b 2 1 + b 2 3 - d 2)) (by fun_prop) (by simpa using F.T.cj.b0)))))).exists
    exact two_comparisons_pos hS F h12 S p0 (sub_pos.1 p3) (sub_pos.1 p4) (sub_pos.1 p5) p1 p2
  · exact two_comparisons_pos hS F h12 S t0 t1 t2 t3 h56 h26

/-- The two comparisons, in products. `D1`, `D2` are the denominators of the caps `5` and `6`. -/
theorem of_products (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 < d 1) {c D1 D2 Z p V U q : ℝ} (S : Turn d b s c) (t0 : 0 ≤ t) (t1 : t * (1 - s) < d 1 - b 1 2) (t2 : t * (1 - s) < 1 - d 3)
    (t3 : t * (b 2 1 + b 2 3 - d 2) < b 2 1) (hD1 : D1 = D d b 1 2 3) (hD2 : D2 = D d b 2 1 3) (hZ : Z = ⟪x 3 - x 0, x 3 - x 0⟫) (hp : p = ⟪x 3 - x 0, turn x s⟫) (hV : V = ⟪x 3 - x 0, x 3 - x 2⟫)
    (hU : U = ⟪turn x s, turn x s⟫) (hq : q = ⟪turn x s, x 3 - x 2⟫)
    (H1 : 0 < -(D1 - D2) * Z + (D1 * b 2 1 + D2 * d 1) * p + D2 * c * V + t * ((D1 * b 2 1 + D2 * d 1) * U - (D1 - D2) * p + D2 * c * q))
    (H2 : 0 < b 2 1 * p - Z + D2 * V + t * (b 2 1 * U - p + D2 * q)) : IsLocallyRupert (univ.image x) := by
  obtain ⟨-, k2, k5, k6, -⟩ := coords F S (x 3 - x 0 + t • turn x s)
  have e1 : ⟪x 3 - x 0 + t • turn x s, x 3 - x 0⟫ = Z + t * p := by rw [inner_add_left, real_inner_smul_left, real_inner_comm (x 3 - x 0) (turn x s), hZ, hp]
  have e2 : ⟪x 3 - x 0 + t • turn x s, turn x s⟫ = p + t * U := by rw [inner_add_left, real_inner_smul_left, hp, hU]
  have e3 : ⟪x 3 - x 0 + t • turn x s, x 3 - x 2⟫ = V + t * q := by rw [inner_add_left, real_inner_smul_left, hV, hq]
  rw [e1, e2, e3, ← hD1] at k5
  rw [e1, e2, ← hD2] at k6
  rw [e1, e3] at k2
  have D10 : 0 < D1 := hD1 ▸ F.T.ci.D0
  have D20 : 0 < D2 := hD2 ▸ F.T.cj.D0
  refine two_comparisons hS F h12 S t0 t1 t2 t3 (abs_height _ _ _ ?_) (abs_height _ _ _ ?_)
  · refine lt_of_mul_lt_mul_left (a := D1 * D2) ?_ (mul_pos D10 D20).le
    have g1 := congrArg (fun z => D2 * z) k5
    have g2 := congrArg (fun z => D1 * z) k6
    linarith
  · refine lt_of_mul_lt_mul_left (a := D2) ?_ D20.le
    rw [k6, k2]; linarith

/-! ### Two caps of similar size -/

/-- With `E ≤ c`, both numbers are positive for all `t` between `0` and `d1`. -/
theorem similar {D1 D2 d1 b21 c Z p V U q t : ℝ} (R : Rows D1 d1 c Z p V U q) (D10 : 0 < D1) (D20 : 0 < D2) (d10 : 0 < d1) (b0 : 0 < b21) (c0 : 0 < c) (t0 : 0 < t) (t1 : t < d1) (hE : D1 - D2 ≤ c) :
    0 < -(D1 - D2) * Z + (D1 * b21 + D2 * d1) * p + D2 * c * V + t * ((D1 * b21 + D2 * d1) * U - (D1 - D2) * p + D2 * c * q) ∧ 0 < b21 * p - Z + D2 * V + t * (b21 * U - p + D2 * q) := by
  obtain ⟨Z0, p0, V0, U0, q0, r1⟩ := R
  have B0 : 0 < D1 * b21 + D2 * d1 := by positivity
  have h1 := mul_pos t0 (mul_pos B0 U0)
  have h2 := mul_nonneg t0.le (mul_nonneg (mul_pos D20 c0).le q0)
  have h3 := mul_nonneg B0.le p0
  have h4 := mul_nonneg (sub_pos.2 t1).le p0
  have h5 := mul_nonneg (sub_nonneg.2 hE) V0.le
  constructor
  · rcases le_total (D1 - D2) 0 with g | g
    · have := mul_nonneg (neg_nonneg.2 g) Z0.le
      have := mul_nonneg (neg_nonneg.2 g) (mul_nonneg t0.le p0)
      have := mul_pos (mul_pos D20 c0) V0
      linarith
    · have := mul_nonneg g (sub_nonneg.2 r1)
      have := mul_nonneg g h4
      have := mul_nonneg D10.le h5
      linarith
  · have := mul_pos t0 (mul_pos b0 U0)
    have := mul_nonneg t0.le (mul_nonneg D20.le q0)
    have := mul_nonneg b0.le p0
    linarith

theorem exists_t {a1 a2 a3 : ℝ} (r n : ℝ) (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3) : ∃ t, 0 < t ∧ t * r < a1 ∧ t * r < a2 ∧ t * n < a3 := by
  have t0' : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, t0, t1, t2, t3⟩ := (t0'.and ((ev0 (f := fun t => a1 - t * r) (by fun_prop) (by simpa using h1)).and
    ((ev0 (f := fun t => a2 - t * r) (by fun_prop) (by simpa using h2)).and (ev0 (f := fun t => a3 - t * n) (by fun_prop) (by simpa using h3))))).exists
  exact ⟨t, t0, sub_pos.1 t1, sub_pos.1 t2, sub_pos.1 t3⟩

theorem isLocallyRupert_of_similar (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 ≤ d 1) (h3 : d 3 < 1) (hE : b 1 3 - b 2 3 ≤ (1 - d 2 / b 2 1) * (d 1 + b 2 1)) : IsLocallyRupert (univ.image x) := by
  rcases h12.eq_or_lt with e | h12
  · exact FaceParallelToABaseEdge.isLocallyRupert_of_parallel F.T hS.injective e (Or.inl h3.ne)
  by_contra hN
  have h2 := lt_of_fold F h12.le
  have S := exists_turn F h2
  have R := rows hS F hN h3.le h2 S
  obtain ⟨t, t0, t1, t2, t3⟩ := exists_t (1 - d 2 / b 2 1) (b 2 1 + b 2 3 - d 2) (sub_pos.2 h12) (sub_pos.2 h3) F.T.cj.b0
  have t1' : t < d 1 := lt_of_mul_lt_mul_right (a := 1 - d 2 / b 2 1) (by linarith [S.c0]) (sub_pos.2 S.s1).le
  obtain ⟨H1, H2⟩ := similar R F.T.ci.D0 F.T.cj.D0 F.T.ci.d0 F.T.cj.b0 S.c0 t0 t1' (by simp only [D]; linarith [S.hs])
  exact hN (of_products hS F h12 S t0.le t1 t2 t3 rfl rfl rfl rfl rfl rfl rfl H1 H2)

/-- With `E < c`, both numbers are positive in the view along the edge. -/
theorem similar_edge {D1 D2 d1 b21 c Z p V U q : ℝ} (R : Rows D1 d1 c Z p V U q) (D10 : 0 < D1) (D20 : 0 < D2) (d10 : 0 < d1) (b0 : 0 < b21) (c0 : 0 < c) (hE : D1 - D2 < c) :
    0 < -(D1 - D2) * Z + (D1 * b21 + D2 * d1) * p + D2 * c * V ∧ 0 < b21 * p - Z + D2 * V := by
  obtain ⟨Z0, p0, V0, U0, q0, r1⟩ := R
  have h5 := mul_pos (sub_pos.2 hE) V0
  have h6 := mul_nonneg b0.le p0
  constructor
  · have h3 := mul_nonneg (add_pos (mul_pos D10 b0) (mul_pos D20 d10)).le p0
    rcases le_total (D1 - D2) 0 with g | g
    · linarith [mul_nonneg (neg_nonneg.2 g) Z0.le, mul_pos (mul_pos D20 c0) V0]
    · linarith [mul_nonneg g (sub_nonneg.2 r1), mul_pos D10 h5, mul_nonneg g (mul_nonneg d10.le p0)]
  · linarith [mul_nonneg d10.le p0]

/-- The condition of `isLocallyRupert_of_similar` with `<`, also if the outer face `124` is parallel to the edge `03`.

Why: The two comparisons are true in the view along the edge, so they are true for every small tilt. -/
theorem not_similar (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h3 : d 3 ≤ 1) (h3' : d 3 < 1 ∨ b 1 2 < d 1) :
    (1 - d 2 / b 2 1) * (d 1 + b 2 1) ≤ b 1 3 - b 2 3 := by
  rcases h3' with h | h12'
  · exact (not_le.1 fun g => hN (isLocallyRupert_of_similar hS F h12 h g)).le
  by_contra hE
  replace hE := not_le.1 hE
  have h2 := lt_of_fold F h12
  have S := exists_turn F h2
  have D1 := F.T.ci.D0
  have D2 := F.T.cj.D0
  obtain ⟨H1, H2⟩ := similar_edge (rows hS F hN h3 h2 S) D1 D2 F.T.ci.d0 F.T.cj.b0 S.c0 (by simp only [D]; linarith [S.hs])
  obtain ⟨-, k2, k5, k6, -⟩ := coords F S (x 3 - x 0)
  obtain ⟨a1, a2, a3⟩ := order_at hS F hN h3 h2 S le_rfl
  simp only [zero_smul, add_zero] at a1 a2 a3
  have h56 : ⟪x 3 - x 0, x 5⟫ < ⟪x 3 - x 0, x 6⟫ := by
    refine abs_height _ _ _ (lt_of_mul_lt_mul_left (a := D d b 1 2 3 * D d b 2 1 3) ?_ (mul_pos D1 D2).le)
    have g1 := congrArg (fun z => D d b 2 1 3 * z) k5
    have g2 := congrArg (fun z => D d b 1 2 3 * z) k6
    linarith
  have h26 : ⟪x 3 - x 0, x 2⟫ < ⟪x 3 - x 0, x 6⟫ := by
    refine abs_height _ _ _ (lt_of_mul_lt_mul_left (a := D d b 2 1 3) ?_ D2.le)
    rw [k6, k2]; linarith
  have o : IsOpen {u : ℝ³ | ⟪e, u⟫ + ⟪f, u⟫ < (d 1 - b 1 2) * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫)} := isOpen_lt (by fun_prop) (by fun_prop)
  have far : ⟪e, x 3 - x 0⟫ + ⟪f, x 3 - x 0⟫ < (d 1 - b 1 2) * (⟪e, x 3 - x 0⟫ + ⟪f, x 3 - x 0⟫ + ⟪g, x 3 - x 0⟫) := by rw [F.e3, F.f3, F.g3]; linarith
  obtain ⟨u, ⟨c1, c2, c3, c4, c5, c6⟩, hu, k⟩ := exists_tilt_edge F h12' h3
    (o.inter ((isOpen_heights 2 1).inter ((isOpen_heights 2 3).inter ((isOpen_heights 5 3).inter ((isOpen_heights 5 6).inter (isOpen_heights 2 6)))))) ⟨far, a1, a2, a3, h56, h26⟩
  exact hN (isLocallyRupert_of_heights hS F hu k.le c1 c2 c3 c4 c5 c6)

/-! ### The region -/

/-- Two more products that are not negative. -/
theorem rows' (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) {c τ κ : ℝ} (S : Turn d b s c) (hτ : d 2 * τ = b 2 3) (hκ : d 1 * κ = c) :
    0 ≤ -(D d b 1 2 3 - 1) * ((1 - τ) * ⟪x 3 - x 0, turn x s⟫ + (1 - (1 - τ) * s) * ⟪x 3 - x 0, x 3 - x 2⟫) + d 1 * (1 - τ) * ⟪turn x s, turn x s⟫ +
      (d 1 * (1 - (1 - τ) * s) + c * (1 - τ)) * ⟪turn x s, x 3 - x 2⟫ + c * (1 - (1 - τ) * s) * ⟪x 3 - x 2, x 3 - x 2⟫ ∧
    0 ≤ (D d b 3 1 2 - 1) * (⟪x 3 - x 0, turn x s⟫ + κ * ⟪x 3 - x 0, x 3 - x 2⟫) + b 3 1 * ⟪turn x s, turn x s⟫ + (b 3 1 * κ - (b 3 1 * s + b 3 2)) * ⟪turn x s, x 3 - x 2⟫ -
      (b 3 1 * s + b 3 2) * κ * ⟪x 3 - x 2, x 3 - x 2⟫ := by
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have h32 : d 3 < b 3 2 := one_lt_of_fold F.T.jk h23 F.T.cj.b1 F.T.ck.b1
  have τ1 : τ ≤ 1 := le_of_mul_le_mul_left (a := d 2) (by linarith) d2
  have hκs : d 1 * (κ + s) = b 1 2 := by linarith [S.hc]
  obtain ⟨-, o2, -, -⟩ := interval F.T hS.injective hN h32 (s := τ) (le_of_mul_le_mul_left (a := d 2) (by
    have := F.T.jk
    have e : d 2 * (b 3 2 * τ) = b 2 3 * b 3 2 := by rw [← hτ]; ring
    rw [e]; exact this.le) d2) τ1 hτ.le
  obtain ⟨-, o4, -, -⟩ := interval F.T.rot hS.injective hN (lt_of_fold F h12) (s := κ + s) (le_of_mul_le_mul_left (a := d 1) (by
    have := F.T.ij
    have e : d 1 * (b 2 1 * (κ + s)) = b 1 2 * b 2 1 := by rw [← hκs]; ring
    rw [e]; exact this.le) d1) (le_of_mul_le_mul_left (a := d 1) (by linarith) d1) hκs.le
  have k := fun m => (coords F S m).2.2.1
  have k' := fun m => (coords F S m).2.2.2.2
  have o2' := mul_nonneg F.T.ci.D0.le o2
  have o4' := mul_nonneg F.T.ck.D0.le o4
  -- the two directions in the basis
  have v1 : view x 1 2 3 (1 - τ) τ = (-(1 - τ)) • turn x s + (-(1 - (1 - τ) * s)) • (x 3 - x 2) := by simp only [turn, view]; module
  have v2 : view x 3 1 2 (1 - (κ + s)) (κ + s) = turn x s + κ • (x 3 - x 2) := by simp only [turn, view]; module
  rw [real_inner_comm, k, v1] at o2'
  rw [real_inner_comm, k', v2] at o4'
  simp only [inner_add_left, real_inner_smul_left] at o2' o4'
  rw [real_inner_comm (x 3 - x 0) (turn x s), real_inner_comm (x 3 - x 0) (x 3 - x 2), real_inner_comm (turn x s) (x 3 - x 2)] at o2' o4'
  constructor
  · refine o2'.trans_eq ?_; ring
  · refine o4'.trans_eq ?_; ring

/-- The product `Y` of `x 3 - x 2` with itself cancels. -/
theorem lower_bound {n1 n3 d1 b31 c τ κ σ ω θ p V U q Y : ℝ} (d10 : 0 < d1) (ω0 : 0 < ω) (σ0 : 0 < σ) (θ0 : 0 < θ) (hκ : d1 * κ = c) (hθ : θ = 1 - τ + σ * b31 / ω)
    (r2 : 0 ≤ -n1 * ((1 - τ) * p + σ * V) + d1 * (1 - τ) * U + (d1 * σ + c * (1 - τ)) * q + c * σ * Y)
    (r3 : 0 ≤ n3 * (p + κ * V) + b31 * U + (b31 * κ - ω) * q - ω * κ * Y) :
    (n1 * (1 - τ) - σ * d1 * n3 / ω) / (d1 * θ) * p + σ * (n1 - d1 * κ * n3 / ω) / (d1 * θ) * V ≤ U + κ * q := by
  have h := add_nonneg r2 (mul_nonneg (div_pos (mul_pos σ0 d10) ω0).le r3)
  have e : (n1 * (1 - τ) - σ * d1 * n3 / ω) / (d1 * θ) * p + σ * (n1 - d1 * κ * n3 / ω) / (d1 * θ) * V =
      ((n1 * (1 - τ) - σ * d1 * n3 / ω) * p + σ * (n1 - d1 * κ * n3 / ω) * V) / (d1 * θ) := by ring
  rw [e, div_le_iff₀ (mul_pos d10 θ0), ← sub_nonneg]
  refine h.trans_eq ?_
  rw [hθ, ← hκ]
  field_simp
  ring

/-- Both numbers of `of_products` are positive. -/
theorem region {D1 D2 d1 b21 c κ k a1 a0 Z p V U q t : ℝ} (R : Rows D1 d1 c Z p V U q) (D10 : 0 < D1) (D20 : 0 < D2) (d10 : 0 < d1) (b0 : 0 < b21) (hκ : d1 * κ = c) (t0 : 0 < t) (E0 : 0 ≤ D1 - D2)
    (k0 : 0 < k) (k1 : k ≤ b21) (k2 : k * κ ≤ D2) (lb : a1 * p + a0 * V ≤ U + κ * q)
    (P1 : 0 ≤ D1 * b21 + D2 * d1 + (D1 - D2) * d1 - t * (D1 - D2) + t * (D2 * d1) * a1) (V1 : 0 < t * (D2 * d1) * a0 - (D1 - D2 - c) * D1)
    (P2 : 0 ≤ b21 + d1 - t + t * k * a1) (V2 : 0 < t * k * a0 - (D1 - D2 - c)) :
    0 < -(D1 - D2) * Z + (D1 * b21 + D2 * d1) * p + D2 * c * V + t * ((D1 * b21 + D2 * d1) * U - (D1 - D2) * p + D2 * c * q) ∧ 0 < b21 * p - Z + D2 * V + t * (b21 * U - p + D2 * q) := by
  obtain ⟨Z0, p0, V0, U0, q0, r1⟩ := R
  constructor
  · have h1 := mul_nonneg E0 (sub_nonneg.2 r1)
    have h2 := mul_nonneg (mul_pos t0 (mul_pos D20 d10)).le (sub_nonneg.2 lb)
    have h3 := mul_nonneg P1 p0
    have h4 := mul_pos V1 V0
    have h5 := mul_pos t0 (mul_pos (mul_pos D10 b0) U0)
    subst hκ
    linarith
  · have h2 := mul_nonneg (mul_pos t0 k0).le (sub_nonneg.2 lb)
    have h3 := mul_nonneg P2 p0
    have h4 := mul_pos V2 V0
    have h5 := mul_nonneg t0.le (mul_nonneg (sub_nonneg.2 k1) U0.le)
    have h6 := mul_nonneg t0.le (mul_nonneg (sub_nonneg.2 k2) q0)
    linarith

/-- **The region.** -/
theorem isLocallyRupert_of_region (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 < d 1) (h23 : b 2 3 ≤ d 2) {D1 D2 D3 s τ κ σ ω θ a1 a0 : ℝ} (hD1 : D1 = D d b 1 2 3) (hD2 : D2 = D d b 2 1 3)
    (hD3 : D3 = D d b 3 1 2) (hs : s = d 2 / b 2 1) (hτ : τ = b 2 3 / d 2) (hκ : κ = b 1 2 / d 1 - s) (hσ : σ = 1 - (1 - τ) * s) (hω : ω = b 3 1 * s + b 3 2) (hθ : θ = 1 - τ + σ * b 3 1 / ω)
    (ha1 : a1 = ((D1 - 1) * (1 - τ) - σ * d 1 * (D3 - 1) / ω) / (d 1 * θ)) (ha0 : a0 = σ * (D1 - 1 - d 1 * κ * (D3 - 1) / ω) / (d 1 * θ))
    (t0 : 0 < t) (t1 : t * (1 - s) < d 1 - b 1 2) (t2 : t * (1 - s) < 1 - d 3) (t3 : t * (b 2 1 + b 2 3 - d 2) < b 2 1)
    (P1 : 0 ≤ D1 * b 2 1 + D2 * d 1 + (D1 - D2) * d 1 - t * (D1 - D2) + t * (D2 * d 1) * a1) (V1 : 0 < t * (D2 * d 1) * a0 - (D1 - D2 - d 1 * κ) * D1)
    (P2 : 0 ≤ b 2 1 + d 1 - t + t * min (b 2 1) (D2 / κ) * a1) (V2 : 0 < t * min (b 2 1) (D2 / κ) * a0 - (D1 - D2 - d 1 * κ)) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have h2 := lt_of_fold F h12.le
  have S := exists_turn F h2
  rw [← hs] at S
  have hκ' : d 1 * κ = b 1 2 - d 1 * s := by rw [hκ]; field_simp
  have κ0 : 0 < κ := pos_of_mul_pos_right (a := d 1) (by rw [hκ']; exact S.c0) d1.le
  have h3 : d 3 < 1 := by linarith [mul_pos t0 (sub_pos.2 S.s1)]
  have D10 : 0 < D1 := hD1 ▸ F.T.ci.D0
  have D20 : 0 < D2 := hD2 ▸ F.T.cj.D0
  have hτ' : d 2 * τ = b 2 3 := by rw [hτ]; field_simp
  have τ0 : 0 < τ := hτ ▸ div_pos F.T.cj.b1 d2
  have τ1 : τ ≤ 1 := by rw [hτ, div_le_one d2]; exact h23
  have ω0 : 0 < ω := hω ▸ add_pos (mul_pos F.T.ck.b0 S.s0) F.T.ck.b1
  have σ0 : 0 < σ := by
    have := mul_nonneg (sub_nonneg.2 τ1) (sub_pos.2 S.s1).le
    rw [hσ]; linarith
  have θ0 : 0 < θ := by
    have := div_pos (mul_pos σ0 F.T.ck.b0) ω0
    rw [hθ]; linarith
  -- otherwise the caps are of similar size
  have E0 : d 1 * κ < D1 - D2 := by
    by_contra h
    refine hN (isLocallyRupert_of_similar hS F h12.le h3 ?_)
    rw [hκ', hD1, hD2] at h
    simp only [D] at h
    rw [← hs]
    linarith [S.hs]
  have R := rows hS F hN h3.le h2 S
  obtain ⟨r2, r3⟩ := rows' hS F hN h12.le h23 S hτ' hκ'
  rw [← hD1] at R
  rw [← hD1, ← hσ] at r2
  rw [← hD3, ← hω] at r3
  have lb := lower_bound d1 ω0 σ0 θ0 hκ' hθ r2 r3
  rw [← ha1, ← ha0] at lb
  have dκ := mul_pos d1 κ0
  obtain ⟨H1, H2⟩ := region R D10 D20 d1 F.T.cj.b0 hκ' t0 (by linarith) (lt_min F.T.cj.b0 (div_pos D20 κ0)) (min_le_left _ _) ((le_div_iff₀ κ0).1 (min_le_right _ _)) lb P1
    (by rw [← hκ']; exact V1) P2 (by rw [← hκ']; exact V2)
  exact hN (of_products hS F h12 S t0.le t1 t2 t3 hD1 hD2 rfl rfl rfl rfl rfl H1 H2)

/-! ### The theorems -/

/-- The numbers of a cap are determined by the cap. -/
theorem numbers {i j k p q r : Fin 7} (H : Tent x d b i j k p q r) {d' b' c' : ℝ} (h : IsCapWithNumbers x i j k p d' b' c') : d' = d i ∧ b' = b i j ∧ c' = b i k := by
  obtain ⟨h1, h2⟩ := cap_unique H h (by ring)
  have h3 := (cap_unique H.rot.rot.swap (b₁ := c') (b₂ := b') (d₁ := d') (D₁ := 1 + b' + c' - d') (by rw [← show _ = _ from h]; abel) (by ring)).2
  exact ⟨h1, h2, h3⟩

theorem _root_.MinimalityExtra.heightsInTheViewAlongAHubEdge : HeightsInTheViewAlongAHubEdge := by
  intro x d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c2 c3 h3 h2 hN h
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  obtain ⟨a1, a2, a3⟩ := order_at hS F hN h3.le h2 (exists_turn F h2) le_rfl
  simp only [zero_smul, add_zero] at a1 a2 a3
  have a4 := cap_not_below hS F hN h3.le h2
  rw [inner_sub_right _ (x 2), inner_sub_right _ (x 5)] at a4
  exact ⟨⟨a1, a2, by simp only [h]; linarith⟩, a3, cap_not_above hS F hN h3 h2⟩

theorem _root_.MinimalityExtra.twoComparisonsNextToAHubEdge : TwoComparisonsNextToAHubEdge := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ t hS c1 c2 c3 s u h12 t0 t1 t2 t3 h56 h26
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  have hu : u = x 3 - x 0 + t • turn x s := by simp only [u, turn, view]; congr 2; abel
  rw [hu] at h56 h26
  exact two_comparisons hS F h12 (exists_turn F (lt_of_fold F h12.le)) t0 t1 t2 t3 h56 h26

theorem _root_.MinimalityExtra.tricappedWithTwoSimilarCapsIsLocallyRupert : TricappedWithTwoSimilarCapsIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h12 h3 hE
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  exact isLocallyRupert_of_similar hS F h12 h3 hE

theorem _root_.MinimalityExtra.tricappedWithViewNextToAHubEdgeIsLocallyRupert : TricappedWithViewNextToAHubEdgeIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ t hS c1 c2 c3 D₁ D₂ D₃ s τ κ σ ω θ a₁ a₀ E h12 h23 t0 t1 t2 t3 P1 V1 P2 V2
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  exact isLocallyRupert_of_region hS F h12 h23 (D1 := D₁) (D2 := D₂) (D3 := D₃) (by simp only [D₁, D]; ring) (by simp only [D₂, D]; ring) (by simp only [D₃, D]; ring) rfl rfl rfl rfl rfl rfl rfl rfl
    t0 t1 t2 t3 P1 V1 P2 V2

/-! ### Examples -/

/-- An example for `TricappedWithTwoSimilarCapsIsLocallyRupert`. -/
noncomputable def ex1 : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[2 / 7, 4 / 7, -1 / 7], !₂[-3 / 2, 1, 1], !₂[4 / 5, -2 / 5, 1 / 5]]

/-- An example for `TricappedWithViewNextToAHubEdgeIsLocallyRupert`. -/
noncomputable def ex2 : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[4 / 19, 12 / 19, -1 / 19], !₂[-6 / 5, 1, 1], !₂[4 / 5, -2 / 5, 1 / 5]]

theorem ex1_solid : Solid ex1 := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], ex1 j⟫ = ⟪!₂[a, c, e], ex1 i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], ex1 j⟫ < ⟪!₂[a, c, e], ex1 i⟫)) →
      ∃ m, IsOuterNormal ex1 t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-1) (-4) ?_
  on_goal 2 => refine key _ 0 (-1) (-2) ?_
  on_goal 3 => refine key _ (-1) 0 (-2) ?_
  on_goal 4 => refine key _ (-2) 0 (-3) ?_
  on_goal 5 => refine key _ (-2) (-3) 0 ?_
  on_goal 6 => refine key _ (-1) (-2) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 1 1 (-1) ?_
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
  on_goal 1 => refine key _ 0 (-1) (-12) ?_
  on_goal 2 => refine key _ 0 (-1) (-2) ?_
  on_goal 3 => refine key _ (-1) 0 (-4) ?_
  on_goal 4 => refine key _ (-5) 0 (-6) ?_
  on_goal 5 => refine key _ (-5) (-6) 0 ?_
  on_goal 6 => refine key _ (-1) (-2) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 1 1 (-3) ?_
  on_goal 9 => refine key _ 1 0 1 ?_
  on_goal 10 => refine key _ 5 6 6 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [ex2, inner3] <;> norm_num)

theorem ex1_isLocallyRupert : IsLocallyRupert (univ.image ex1) := by
  refine tricappedWithTwoSimilarCapsIsLocallyRupert ex1 3 2 2 1 2 (1 / 2) (1 / 2) 1 2 ex1_solid ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
  all_goals ext l; fin_cases l <;> norm_num [ex1]

theorem ex2_isLocallyRupert : IsLocallyRupert (univ.image ex2) := by
  refine tricappedWithViewNextToAHubEdgeIsLocallyRupert ex2 6 5 5 1 2 (1 / 2) (1 / 4) 1 3 1 ex2_solid ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [min_def]) (by norm_num [min_def])
  all_goals ext l; fin_cases l <;> norm_num [ex2]

end Minimality.NextToAHubEdge
