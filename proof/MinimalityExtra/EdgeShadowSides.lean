module

public import MinimalityExtra.EdgeShadowVertex

@[expose] public section

/-!
# Three faces that meet in pairs, by the list of faces

1. **The sense of rotation.** The cycles of the faces are given such that each side of a face is a side of another face in the opposite direction. Then
   all cycles turn in the same sense (`turn_mul_pos`): Let `u` be the common side of two faces, `z` and `w` the next vertices on them, `N` and `M`
   the outer normals. The turn `det (u, z, N)` has the sign of `⟪N, w⟫ det (u, z, w)`, and the turn of the other face has the sign of
   `⟪M, z⟫ det (u, z, w)`. Both inner products are negative.
2. **From a side to a sign** (`hasSide_of_side`). Let the face `i` have a side from `x` to `y`, and let `p` be a common vertex of the other two
   faces. Seen from outside, the vertices `v` of the face are to the left of `xy` if the cycles are counterclockwise. Since `p` is behind the plane of the
   face, `det (x - p, y - p, v - p)` is positive on the left. So a side from the face `i + 2` to the face `i + 1` gives the sign `1`, and a side
   from `i + 1` to `i + 2` gives the sign `-1`. If all cycles are clockwise, the two signs are exchanged, and this does not matter.
3. **Planes parallel to a line** (`hasInwardMotion_of_prism`). The shadow along the line is a triangle, and no vertex is below the side on which the face without
   vertices is. If the ends of this side have different heights, or if a vertex over the third corner is higher, then
   `hasInwardMotion_of_cornerShadow` or `LevelCorner.hasInwardMotion` applies. If both sides of the plane fail, then three common vertices are level.
   `hasInwardMotion_of_prismSide` is the case of one side `x₁ x₂` of one of the three faces.
-/

open scoped RealInnerProductSpace
open Finset Minimality MinimalityExtra

namespace Minimality.EdgeShadow

/-! ### The sense of rotation -/

theorem exists_gradient (φ : ℝ³ →ᵃ[ℝ] ℝ) : ∃ N : ℝ³, ∀ v w, φ v - φ w = ⟪N, v - w⟫ := by
  refine ⟨(InnerProductSpace.toDual ℝ ℝ³).symm (LinearMap.toContinuousLinearMap φ.linear), fun v w => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap', linear_sub_eq]

/-- A normal `N` of the plane of `u` and `z`: The orientation of `u, z, N` and the one of `u, z, w` differ by the side of `w`. -/
theorem det3_mul_of_normal {u z N : ℝ³} (w : ℝ³) (hu : ⟪N, u⟫ = 0) (hz : ⟪N, z⟫ = 0) :
    det3 u z N * det3 u z w = ⟪N, w⟫ * ⟪cross u z, cross u z⟫ := by
  simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    cross_apply_zero, cross_apply_one, cross_apply_two] at *
  linear_combination ((u 0 * z 0 + u 1 * z 1 + u 2 * z 2) * (z 0 * w 0 + z 1 * w 1 + z 2 * w 2) -
      (u 0 * w 0 + u 1 * w 1 + u 2 * w 2) * (z 0 * z 0 + z 1 * z 1 + z 2 * z 2)) * hu -
    ((u 0 * u 0 + u 1 * u 1 + u 2 * u 2) * (z 0 * w 0 + z 1 * w 1 + z 2 * w 2) -
      (u 0 * w 0 + u 1 * w 1 + u 2 * w 2) * (u 0 * z 0 + u 1 * z 1 + u 2 * z 2)) * hz

/-- Two vectors `v` and `z` in the plane, and a function `M` that is zero on `u`. -/
theorem det3_cross_ratio {u : ℝ³} (v z N M : ℝ³) (hu : ⟪M, u⟫ = 0) (h : det3 u z v = 0) :
    det3 u v N * ⟪M, z⟫ = det3 u z N * ⟪M, v⟫ := by
  simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at *
  linear_combination (-(N 0 * M 0 + N 1 * M 1 + N 2 * M 2)) * h -
    ((v 1 * z 2 - v 2 * z 1) * N 0 + (v 2 * z 0 - v 0 * z 2) * N 1 + (v 0 * z 1 - v 1 * z 0) * N 2) * hu

theorem mul_pos_trans {a b c : ℝ} (h1 : 0 < a * b) (h2 : 0 < b * c) : 0 < a * c := by
  have h : 0 < (a * c) * (b * b) := by nlinarith [mul_pos h1 h2]
  exact pos_of_mul_pos_left h (mul_self_nonneg b)

section Cycles
variable {V : Finset ℝ³} {m : ℕ} {φ : Fin m → ℝ³ →ᵃ[ℝ] ℝ} {n : Fin m → ℕ} {c : ∀ i, ZMod (n i) → ℝ³}

/-- The turn of the cycle `i` at three successive vertices, seen from the tip of the outer normal `N i`. -/
noncomputable def turn (c : ∀ i, ZMod (n i) → ℝ³) (N : Fin m → ℝ³) (i : Fin m) (k : ZMod (n i)) : ℝ :=
  det3 (c i (k + 1) - c i k) (c i (k + 2) - c i k) (N i)

/-- Two faces with a common side turn in the same sense. -/
theorem turn_opposite (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hc : FaceCycles V φ c) {N : Fin m → ℝ³}
    (hN : ∀ i v w, φ i v - φ i w = ⟪N i, v - w⟫) {i j : Fin m} {k : ZMod (n i)} {l : ZMod (n j)}
    (h : OppositeSides φ c i k j l) : 0 < turn c N i k * turn c N j l := by
  obtain ⟨e1, e2, hz, hw⟩ := h
  have hline := cross_ne_zero_of_convexIndependent hci
  unfold turn
  have x := hc.face i k
  have y := hc.face i (k + 1)
  have z := hc.face i (k + 2)
  have w := hc.face j (l + 2)
  have hxy := hc.side_ne i k
  have y' := hc.face j l
  have x' := hc.face j (l + 1)
  rw [e1] at y' ⊢
  rw [e2] at x' ⊢
  generalize c i k = X at *
  generalize c i (k + 1) = Y at *
  generalize c i (k + 2) = Z at *
  generalize c j (l + 2) = W at *
  have zneg := lt_of_le_of_ne (hc.nonpos j Z z.1) hz
  have wneg := lt_of_le_of_ne (hc.nonpos i W w.1) hw
  have hi : ∀ v u, φ i u = 0 → ⟪N i, v - u⟫ = φ i v := fun v u h => by rw [← hN, h, sub_zero]
  have hj : ∀ v u, φ j u = 0 → ⟪N j, v - u⟫ = φ j v := fun v u h => by rw [← hN, h, sub_zero]
  have g1 := det3_mul_of_normal (u := Y - X) (z := Z - X) (N := N i) (W - X) (by rw [hi _ _ x.2, y.2]) (by rw [hi _ _ x.2, z.2])
  have g2 := det3_mul_of_normal (u := X - Y) (z := W - Y) (N := N j) (Z - Y) (by rw [hj _ _ y'.2, x'.2]) (by rw [hj _ _ y'.2, w.2])
  rw [hi _ _ x.2] at g1
  rw [hj _ _ y'.2] at g2
  have c1 := real_inner_self_pos.2 (hline X x.1 Y y.1 Z z.1 hxy (fun h => hz (h ▸ x'.2)) (fun h => hz (h ▸ y'.2)))
  have c2 := real_inner_self_pos.2 (hline Y y.1 X x.1 W w.1 hxy.symm (fun h => hw (h ▸ y.2)) (fun h => hw (h ▸ x.2)))
  have e : det3 (X - Y) (W - Y) (Z - Y) = det3 (Y - X) (Z - X) (W - X) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  rw [e] at g2
  have k1 := mul_neg_of_neg_of_pos wneg c1
  have k2 := mul_neg_of_neg_of_pos zneg c2
  rw [← g1] at k1
  rw [← g2, mul_comm] at k2
  rw [← neg_neg (det3 (Y - X) (Z - X) (N i)), neg_mul, ← mul_neg]
  have h1 : 0 < -det3 (Y - X) (Z - X) (N i) * det3 (Y - X) (Z - X) (W - X) := by linarith
  have h2 : 0 < det3 (Y - X) (Z - X) (W - X) * -det3 (X - Y) (W - Y) (N j) := by linarith
  exact mul_pos_trans h1 h2

/-- All vertices of a face are on the same side of each side of the face. -/
theorem turn_mul_nonneg (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hc : FaceCycles V φ c) {N : Fin m → ℝ³}
    (hN : ∀ i v w, φ i v - φ i w = ⟪N i, v - w⟫) (i : Fin m) (k : ZMod (n i)) {v : ℝ³} (hv : v ∈ V) (hv0 : φ i v = 0) :
    0 ≤ turn c N i k * det3 (c i (k + 1) - c i k) (v - c i k) (N i) := by
  obtain ⟨j, l, h⟩ := hc.side i k
  have hS := left_ne_zero_of_mul (turn_opposite hci hc hN h).ne'
  obtain ⟨e1, e2, hz, -⟩ := h
  unfold turn at hS ⊢
  have x := hc.face i k
  have y := hc.face i (k + 1)
  have z := hc.face i (k + 2)
  have y' := (hc.face j l).2
  have x' := (hc.face j (l + 1)).2
  rw [e1] at y'
  rw [e2] at x'
  have zneg := lt_of_le_of_ne (hc.nonpos j _ z.1) hz
  have vle := hc.nonpos j v hv
  have hi : ∀ v, ⟪N i, v - c i k⟫ = φ i v := fun v => by rw [← hN, x.2, sub_zero]
  have hj : ∀ v, ⟪N j, v - c i k⟫ = φ j v := fun v => by rw [← hN, x', sub_zero]
  have g := det3_mul_of_normal (u := c i (k + 1) - c i k) (z := c i (k + 2) - c i k) (N := N i) (v - c i k)
    (by rw [hi, y.2]) (by rw [hi, z.2])
  rw [hi, hv0, zero_mul] at g
  have r := det3_cross_ratio (v - c i k) (c i (k + 2) - c i k) (N i) (N j) (by rw [hj, y']) ((mul_eq_zero.1 g).resolve_left hS)
  rw [hj, hj] at r
  by_contra hcon
  have h1 := mul_pos_of_neg_of_neg (not_le.1 hcon) zneg
  have h2 := mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg (det3 (c i (k + 1) - c i k) (c i (k + 2) - c i k) (N i))) vle
  rw [mul_assoc, r] at h1
  linarith

theorem turn_succ (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hc : FaceCycles V φ c) {N : Fin m → ℝ³}
    (hN : ∀ i v w, φ i v - φ i w = ⟪N i, v - w⟫) (i : Fin m) (k : ZMod (n i)) : 0 < turn c N i k * turn c N i (k + 1) := by
  have ne : ∀ k, turn c N i k ≠ 0 := fun k => by
    obtain ⟨j, l, h⟩ := hc.side i k
    exact left_ne_zero_of_mul (turn_opposite hci hc hN h).ne'
  have h := turn_mul_nonneg hci hc hN i (k + 1) (hc.face i k).1 (hc.face i k).2
  have e : det3 (c i (k + 1 + 1) - c i (k + 1)) (c i k - c i (k + 1)) (N i) = turn c N i k := by
    rw [turn, show k + 1 + 1 = k + 2 by ring]
    simp only [det3_expand, PiLp.sub_apply]; ring
  rw [e, mul_comm] at h
  exact lt_of_le_of_ne h (mul_ne_zero (ne k) (ne (k + 1))).symm

/-- All cycles turn in the same sense. -/
theorem turn_mul_pos (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hc : FaceCycles V φ c) {N : Fin m → ℝ³}
    (hN : ∀ i v w, φ i v - φ i w = ⟪N i, v - w⟫) (i j : Fin m) (k : ZMod (n i)) (l : ZMod (n j)) :
    0 < turn c N i k * turn c N j l := by
  have ne : ∀ i k, turn c N i k ≠ 0 := fun i k => by
    obtain ⟨j, l, h⟩ := hc.side i k
    exact left_ne_zero_of_mul (turn_opposite hci hc hN h).ne'
  have s := fun i k => turn_succ hci hc hN i k
  have zero : ∀ i, ∀ k : ℤ, 0 < turn c N i 0 * turn c N i (k : ZMod (n i)) := by
    intro i k
    induction k using Int.induction_on with
    | zero => rw [Int.cast_zero]; exact mul_self_pos.2 (ne i 0)
    | succ k ih => rw [Int.cast_add, Int.cast_one]; exact mul_pos_trans ih (s i _)
    | pred k ih =>
      have h := s i ((-(k : ℤ) - 1 : ℤ) : ZMod (n i))
      rw [show ((-(k : ℤ) - 1 : ℤ) : ZMod (n i)) + 1 = ((-(k : ℤ) : ℤ) : ZMod (n i)) by push_cast; ring, mul_comm] at h
      exact mul_pos_trans ih h
  have same : ∀ i, ∀ k l : ZMod (n i), 0 < turn c N i k * turn c N i l := by
    intro i k l
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
    obtain ⟨l, rfl⟩ := ZMod.intCast_surjective l
    exact mul_pos_trans (by rw [mul_comm]; exact zero i k) (zero i l)
  have all : ∀ l, 0 < turn c N i k * turn c N j l := by
    induction hc.connected i j with
    | refl => exact same i k
    | tail _ h ih =>
      obtain ⟨k', l', h⟩ := h
      exact fun l => mul_pos_trans (mul_pos_trans (ih k' k') (turn_opposite hci hc hN h)) (same _ l' l)
  exact all l

end Cycles

/-- **From a side of a face to the side of the plane.** The face `i` has a side from `x` (common with the face `i + 2`) to `y` (common with
the face `i + 1`), and `p` is a common vertex of these two faces. If the vertices of the face `i` are to the left of `xy`, seen from
outside (`σ = 1`), then they are on the positive side of the plane through the three vertices. For `σ = -1` right and negative. -/
theorem hasSide_of_side {V : Finset ℝ³} {φ : ZMod 3 → ℝ³ →ᵃ[ℝ] ℝ} {σ : ℝ} (hσ : σ ≠ 0) {i : ZMod 3} {p x y N : ℝ³}
    (hN : ∀ v w, φ i v - φ i w = ⟪N, v - w⟫) (hp : p ∈ V ∧ φ i p < 0 ∧ φ (i + 1) p = 0 ∧ φ (i + 2) p = 0)
    (hx : x ∈ V ∧ φ (i + 1) x < 0 ∧ φ (i + 2) x = 0 ∧ φ i x = 0)
    (hy : y ∈ V ∧ φ (i + 2) y < 0 ∧ φ i y = 0 ∧ φ (i + 1) y = 0)
    (hs : ∀ v ∈ V, φ i v = 0 → 0 ≤ σ * det3 (y - x) (v - x) N) : HasSide V φ σ := by
  -- the inequality for the plane through `p`, `x`, `y`
  have key : ∀ v ∈ V, φ i v = 0 → 0 ≤ σ * det3 (x - p) (y - p) (v - p) := by
    intro v hv h
    have hi : ∀ v, ⟪N, v - x⟫ = φ i v := fun v => by rw [← hN, hx.2.2.2, sub_zero]
    have g := det3_mul_of_normal (u := y - x) (z := v - x) (N := N) (p - x) (by rw [hi, hy.2.2.1]) (by rw [hi, h])
    rw [hi] at g
    have e : det3 (x - p) (y - p) (v - p) = -det3 (y - x) (v - x) (p - x) := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    have h1 := hs v hv h
    rw [e]
    by_cases hc : cross (y - x) (v - x) = 0
    · rw [det3, hc, inner_zero_left, neg_zero, mul_zero]
    · have h2 := mul_neg_of_neg_of_pos hp.2.1 (real_inner_self_pos.2 hc)
      rw [← g] at h2
      by_contra hcon
      have h3 : 0 < σ * det3 (y - x) (v - x) (p - x) := by linarith
      have h4 := mul_nonneg h1 h3.le
      have h5 := mul_neg_of_pos_of_neg (mul_self_pos.2 hσ) h2
      linarith
  have hc : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases hc i with rfl | rfl | rfl
  · refine ⟨![p, x, y], fun l => ?_, 0, fun v hv h => ?_⟩
    · rcases hc l with rfl | rfl | rfl
      exacts [hp, hx, hy]
    · rw [det_eq_det3]; exact key v hv h
  · refine ⟨![y, p, x], fun l => ?_, 1, fun v hv h => ?_⟩
    · rcases hc l with rfl | rfl | rfl
      exacts [hy, hp, hx]
    · rw [det_eq_det3]
      refine (key v hv h).trans_eq ?_
      change _ = σ * det3 (p - y) (x - y) (v - y)
      simp only [det3_expand, PiLp.sub_apply]; ring
  · refine ⟨![x, y, p], fun l => ?_, 2, fun v hv h => ?_⟩
    · rcases hc l with rfl | rfl | rfl
      exacts [hx, hy, hp]
    · rw [det_eq_det3]
      refine (key v hv h).trans_eq ?_
      change _ = σ * det3 (y - x) (p - x) (v - x)
      simp only [det3_expand, PiLp.sub_apply]; ring

/-! ### Planes parallel to a line -/

/-- Three common vertices and the direction of the line are a frame. -/
theorem det3_ne_zero_of_prism {V : Finset ℝ³} {φ₀ φ₁ φ₂ : ℝ³ →ᵃ[ℝ] ℝ} {d x₀ x₁ x₂ : ℝ³}
    (hd : d ≠ 0) (d₁ : φ₁.linear d = 0) (d₂ : φ₂.linear d = 0)
    (h₀ : x₀ ∈ V ∧ φ₀ x₀ < 0 ∧ φ₁ x₀ = 0 ∧ φ₂ x₀ = 0) (h₁ : x₁ ∈ V ∧ φ₁ x₁ < 0 ∧ φ₂ x₁ = 0 ∧ φ₀ x₁ = 0)
    (h₂ : x₂ ∈ V ∧ φ₂ x₂ < 0 ∧ φ₀ x₂ = 0 ∧ φ₁ x₂ = 0) : det3 (x₁ - x₀) (x₂ - x₀) d ≠ 0 := by
  apply det3_ne_zero_of_linearIndependent
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have e1 := congrArg φ₁.linear hg
  have e2 := congrArg φ₂.linear hg
  simp only [map_add, map_smul, map_zero, linear_sub_eq, d₁, d₂, h₀, h₁, h₂, sub_zero, smul_eq_mul, mul_zero, add_zero, zero_add,
    mul_eq_zero, h₁.2.1.ne, h₂.2.1.ne, or_false] at e1 e2
  rw [e1, e2, zero_smul, zero_smul, zero_add, zero_add] at hg
  have g2 := (smul_eq_zero.1 hg).resolve_right hd
  intro i; fin_cases i <;> assumption

/-- The planes of three faces are parallel to `d`, and no vertex of the face `φ₀ = 0` is below the line `x₁ x₂`. -/
theorem hasInwardMotion_of_prism {V : Finset ℝ³} {φ₀ φ₁ φ₂ : ℝ³ →ᵃ[ℝ] ℝ} {d x₀ x₁ x₂ : ℝ³}
    (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hd : d ≠ 0) (d₀ : φ₀.linear d = 0) (d₁ : φ₁.linear d = 0) (d₂ : φ₂.linear d = 0)
    (h₀ : x₀ ∈ V ∧ φ₀ x₀ < 0 ∧ φ₁ x₀ = 0 ∧ φ₂ x₀ = 0) (h₁ : x₁ ∈ V ∧ φ₁ x₁ < 0 ∧ φ₂ x₁ = 0 ∧ φ₀ x₁ = 0)
    (h₂ : x₂ ∈ V ∧ φ₂ x₂ < 0 ∧ φ₀ x₂ = 0 ∧ φ₁ x₂ = 0)
    (hV : ∀ v ∈ V, φ₀ v ≤ 0 ∧ φ₁ v ≤ 0 ∧ φ₂ v ≤ 0)
    (hs : ∀ v ∈ V, φ₀ v = 0 → 0 ≤ det3 (x₁ - x₀) (x₂ - x₀) (v - x₀) * det3 (x₁ - x₀) (x₂ - x₀) d) :
    HasInwardMotion V ∨ ⟪x₁, d⟫ = ⟪x₂, d⟫ ∧ ∀ v ∈ V, φ₁ v = 0 → φ₂ v = 0 → ⟪v, d⟫ ≤ ⟪x₁, d⟫ := by
  have hline := cross_ne_zero_of_convexIndependent hci
  have l0 : ∀ r s t : ℝ, φ₀.linear (r • (x₁ - x₀) + s • (x₂ - x₀) + t • d) = -(r + s) * φ₀ x₀ := by
    intro r s t; simp only [map_add, map_smul, linear_sub_eq, d₀, h₁, h₂, smul_eq_mul]; ring
  have l1 : ∀ r s t : ℝ, φ₁.linear (r • (x₁ - x₀) + s • (x₂ - x₀) + t • d) = r * φ₁ x₁ := by
    intro r s t; simp only [map_add, map_smul, linear_sub_eq, d₁, h₀, h₂, smul_eq_mul]; ring
  have l2 : ∀ r s t : ℝ, φ₂.linear (r • (x₁ - x₀) + s • (x₂ - x₀) + t • d) = s * φ₂ x₂ := by
    intro r s t; simp only [map_add, map_smul, linear_sub_eq, d₂, h₀, h₁, smul_eq_mul]; ring
  have hD := det3_ne_zero_of_prism hd d₁ d₂ h₀ h₁ h₂
  have co : ∀ v ∈ V, ∃ x y z : ℝ, v - x₀ = x • (x₁ - x₀) + y • (x₂ - x₀) + z • d ∧
      0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ (x + y = 1 → 0 ≤ z) := by
    intro v hv
    obtain ⟨r, s, t, h⟩ := exists_coords hD (v - x₀)
    have e0 := l0 r s t
    have e1 := l1 r s t
    have e2 := l2 r s t
    rw [← h, linear_sub_eq] at e0 e1 e2
    rw [h₀.2.2.1, sub_zero] at e1
    rw [h₀.2.2.2, sub_zero] at e2
    obtain ⟨v0, v1, v2⟩ := hV v hv
    refine ⟨r, s, t, h, ?_, ?_, ?_, fun e => ?_⟩
    · by_contra hc; linarith [mul_pos_of_neg_of_neg (not_le.1 hc) h₁.2.1]
    · by_contra hc; linarith [mul_pos_of_neg_of_neg (not_le.1 hc) h₂.2.1]
    · by_contra hc; nlinarith [mul_pos_of_neg_of_neg (show 1 - (r + s) < 0 by linarith) h₀.2.1]
    · have h3 := hs v hv (by rw [e] at e0; linarith)
      have h4 : det3 (x₁ - x₀) (x₂ - x₀) (v - x₀) = t * det3 (x₁ - x₀) (x₂ - x₀) d := by
        rw [h]
        generalize x₁ - x₀ = A; generalize x₂ - x₀ = B
        simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h4, mul_assoc] at h3
      exact nonneg_of_mul_nonneg_left h3 (mul_self_pos.2 hD)
  by_cases hl : ⟪x₁ - x₂, d⟫ = 0
  swap
  · exact Or.inl (hasInwardMotion_of_cornerShadow h₀.1 h₁.1 h₂.1 hD hline co hl)
  rw [inner_sub_left] at hl
  by_cases hh : ∀ v ∈ V, φ₁ v = 0 → φ₂ v = 0 → ⟪v, d⟫ ≤ ⟪x₁, d⟫
  · exact Or.inr ⟨by linarith, hh⟩
  push Not at hh
  obtain ⟨p, hp, p1, p2, hh⟩ := hh
  -- `p` is over `x₀`
  obtain ⟨r, s, t, h, -⟩ := co p hp
  have e1 := l1 r s t
  have e2 := l2 r s t
  rw [← h, linear_sub_eq, p1, h₀.2.2.1, sub_zero] at e1
  rw [← h, linear_sub_eq, p2, h₀.2.2.2, sub_zero] at e2
  rw [(mul_eq_zero.1 e1.symm).resolve_right h₁.2.1.ne, (mul_eq_zero.1 e2.symm).resolve_right h₂.2.1.ne,
    zero_smul, zero_smul, zero_add, zero_add, sub_eq_iff_eq_add'] at h
  refine Or.inl (LevelCorner.hasInwardMotion (p := p) (a := x₁) (b := x₂) (d := d)
    ⟨hp, h₁.1, h₂.1, ?_, hline, fun v hv => ?_, by rw [inner_sub_left]; linarith, by rw [inner_sub_left]; linarith⟩)
  · refine fun h0 => hD (h0 ▸ ?_)
    rw [h]
    simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · obtain ⟨x, y, z, hv, h1, h2, h3, h4⟩ := co v hv
    refine ⟨x, y, z - (1 - x - y) * t, ?_, h1, h2, h3, fun e => ?_⟩
    · rw [h, show v - (x₀ + t • d) = (v - x₀) - t • d by abel, hv]; module
    · rw [show 1 - x - y = 0 by linarith, zero_mul, sub_zero]; exact h4 e

/-- **A side of one of three faces with parallel planes.** The segment `x₁ x₂` is a side of the face `φ₀ = 0`: It is also in the supporting plane
`χ = 0`, which does not contain the whole face. The solid has an inward motion, except if `x₁` and `x₂` are level and no common vertex of the
other two faces is on that side of their level on which the face `φ₀ = 0` has its vertices. -/
theorem hasInwardMotion_of_prismSide {V : Finset ℝ³} {φ₀ φ₁ φ₂ χ : ℝ³ →ᵃ[ℝ] ℝ} {d x₀ x₁ x₂ : ℝ³}
    (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hd : d ≠ 0) (d₀ : φ₀.linear d = 0) (d₁ : φ₁.linear d = 0) (d₂ : φ₂.linear d = 0)
    (h₀ : x₀ ∈ V ∧ φ₀ x₀ < 0 ∧ φ₁ x₀ = 0 ∧ φ₂ x₀ = 0) (h₁ : x₁ ∈ V ∧ φ₁ x₁ < 0 ∧ φ₂ x₁ = 0 ∧ φ₀ x₁ = 0)
    (h₂ : x₂ ∈ V ∧ φ₂ x₂ < 0 ∧ φ₀ x₂ = 0 ∧ φ₁ x₂ = 0)
    (hV : ∀ v ∈ V, φ₀ v ≤ 0 ∧ φ₁ v ≤ 0 ∧ φ₂ v ≤ 0)
    (hχ : ∀ v ∈ V, χ v ≤ 0) (χ₁ : χ x₁ = 0) (χ₂ : χ x₂ = 0) (hne : ∃ v ∈ V, φ₀ v = 0 ∧ χ v ≠ 0) :
    HasInwardMotion V ∨ ⟪x₁, d⟫ = ⟪x₂, d⟫ ∧
      ∀ v ∈ V, φ₁ v = 0 → φ₂ v = 0 → χ.linear d * ⟪x₁, d⟫ ≤ χ.linear d * ⟪v, d⟫ := by
  -- a vertex of the face `φ₀ = 0`, for each multiple `e` of `d`
  have co : ∀ e : ℝ³, φ₀.linear e = 0 → det3 (x₁ - x₀) (x₂ - x₀) e ≠ 0 → ∀ v, φ₀ v = 0 →
      ∃ z : ℝ, χ v = z * χ.linear e ∧ det3 (x₁ - x₀) (x₂ - x₀) (v - x₀) = z * det3 (x₁ - x₀) (x₂ - x₀) e := by
    intro e he hE v hv
    obtain ⟨r, s, z, h⟩ := exists_coords hE (v - x₀)
    have e0 := congrArg φ₀.linear h
    simp only [map_add, map_smul, linear_sub_eq, he, hv, h₁.2.2.2, h₂.2.2.1, smul_eq_mul] at e0
    have rs : r + s = 1 := by
      have : (r + s - 1) * φ₀ x₀ = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_right h₀.2.1.ne]
    have e1 := congrArg χ.linear h
    simp only [map_add, map_smul, linear_sub_eq, χ₁, χ₂, smul_eq_mul] at e1
    refine ⟨z, by linear_combination e1 + (-χ x₀) * rs, ?_⟩
    rw [h]
    generalize x₁ - x₀ = A; generalize x₂ - x₀ = B
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have lin : ∀ (ψ : ℝ³ →ᵃ[ℝ] ℝ) (t : ℝ), ψ.linear d = 0 → ψ.linear (t • d) = 0 := fun ψ t h => by
    rw [map_smul, h, smul_zero]
  have dir : ∀ e : ℝ³, e ≠ 0 → φ₀.linear e = 0 → φ₁.linear e = 0 → φ₂.linear e = 0 → χ.linear e ≤ 0 → χ.linear e ≠ 0 →
      HasInwardMotion V ∨ ⟪x₁, e⟫ = ⟪x₂, e⟫ ∧ ∀ v ∈ V, φ₁ v = 0 → φ₂ v = 0 → ⟪v, e⟫ ≤ ⟪x₁, e⟫ := by
    intro e he e₀ e₁ e₂ hle hn
    refine hasInwardMotion_of_prism hci he e₀ e₁ e₂ h₀ h₁ h₂ hV fun v hv h => ?_
    by_cases hE : det3 (x₁ - x₀) (x₂ - x₀) e = 0
    · rw [hE, mul_zero]
    · obtain ⟨z, h1, h2⟩ := co e e₀ hE v h
      have hz : 0 ≤ z := by
        by_contra hc
        linarith [hχ v hv, mul_pos_of_neg_of_neg (not_le.1 hc) (lt_of_le_of_ne hle hn)]
      rw [h2, mul_assoc]
      exact mul_nonneg hz (mul_self_nonneg _)
  have hk : χ.linear d ≠ 0 := by
    intro h0
    obtain ⟨v, hv, h1, h2⟩ := hne
    refine h2 ?_
    by_cases hE : det3 (x₁ - x₀) (x₂ - x₀) d = 0
    · exact absurd hE (det3_ne_zero_of_prism hd d₁ d₂ h₀ h₁ h₂)
    · obtain ⟨z, h3, -⟩ := co d d₀ hE v h1
      rw [h3, h0, mul_zero]
  have hk' : -χ.linear d ≠ 0 := neg_ne_zero.2 hk
  rcases dir (-χ.linear d • d) (smul_ne_zero hk' hd) (lin _ _ d₀) (lin _ _ d₁) (lin _ _ d₂)
    (by rw [map_smul, smul_eq_mul]; nlinarith [mul_self_nonneg (χ.linear d)])
    (by rw [map_smul, smul_eq_mul]; exact mul_ne_zero hk' hk) with h | ⟨h, h'⟩
  · exact Or.inl h
  · simp only [real_inner_smul_right] at h h'
    exact Or.inr ⟨mul_left_cancel₀ hk' h, fun v hv h1 h2 => by linarith [h' v hv h1 h2]⟩

/-- The same for the face `i` of three, with the side `σ` of `HasSide`. -/
theorem prism_of_hasSide {V : Finset ℝ³} {φ : ZMod 3 → ℝ³ →ᵃ[ℝ] ℝ} {d : ℝ³} {σ : ℝ} (hci : ConvexIndependent ℝ ((↑) : V → ℝ³))
    (hV : ∀ v ∈ V, ∀ i, φ i v ≤ 0) (hd : d ≠ 0) (hφ : ∀ i, (φ i).linear d = 0) {x : ZMod 3 → ℝ³}
    (hx : ∀ i, x i ∈ V ∧ φ i (x i) < 0 ∧ φ (i + 1) (x i) = 0 ∧ φ (i + 2) (x i) = 0) {i : ZMod 3}
    (hs : ∀ v ∈ V, φ i v = 0 → 0 ≤ σ * det3 (x 1 - x 0) (x 2 - x 0) (v - x 0))
    (hσ : 0 < σ * det3 (x 1 - x 0) (x 2 - x 0) d) :
    HasInwardMotion V ∨ ⟪x (i + 1), d⟫ = ⟪x (i + 2), d⟫ ∧
      (∀ v ∈ V, φ (i + 1) v = 0 → φ (i + 2) v = 0 → ⟪v, d⟫ ≤ ⟪x (i + 1), d⟫) := by
  have hc : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have pos : ∀ v ∈ V, φ i v = 0 → 0 ≤ det3 (x 1 - x 0) (x 2 - x 0) (v - x 0) * det3 (x 1 - x 0) (x 2 - x 0) d := by
    intro v hv h
    have h1 := mul_nonneg (hs v hv h) hσ.le
    have hσ0 := left_ne_zero_of_mul hσ.ne'
    rw [show ∀ a b : ℝ, σ * a * (σ * b) = σ * σ * (a * b) by intros; ring] at h1
    exact nonneg_of_mul_nonneg_right h1 (mul_self_pos.2 hσ0)
  have x0 := hx 0
  have x1 := hx 1
  have x2 := hx 2
  rcases hc i with rfl | rfl | rfl
  · exact hasInwardMotion_of_prism hci hd (hφ 0) (hφ 1) (hφ 2) x0 x1 x2 (fun v hv => ⟨hV v hv 0, hV v hv 1, hV v hv 2⟩) pos
  · refine hasInwardMotion_of_prism hci hd (hφ 1) (hφ 2) (hφ 0) x1 x2 x0 (fun v hv => ⟨hV v hv 1, hV v hv 2, hV v hv 0⟩)
      fun v hv h => (pos v hv h).trans_eq ?_
    change _ = det3 (x 2 - x 1) (x 0 - x 1) (v - x 1) * det3 (x 2 - x 1) (x 0 - x 1) d
    refine congrArg₂ (· * ·) ?_ ?_ <;> · simp only [det3_expand, PiLp.sub_apply]; ring
  · refine hasInwardMotion_of_prism hci hd (hφ 2) (hφ 0) (hφ 1) x2 x0 x1 (fun v hv => ⟨hV v hv 2, hV v hv 0, hV v hv 1⟩)
      fun v hv h => (pos v hv h).trans_eq ?_
    change _ = det3 (x 0 - x 2) (x 1 - x 2) (v - x 2) * det3 (x 0 - x 2) (x 1 - x 2) d
    refine congrArg₂ (· * ·) ?_ ?_ <;> · simp only [det3_expand, PiLp.sub_apply]; ring

theorem _root_.MinimalityExtra.threeParallelFacesIsLocallyRupert : MinimalityExtra.ThreeParallelFacesIsLocallyRupert := by
  rintro V φ hci hV ⟨x, hx, i, hi⟩ ⟨y, hy, j, hj⟩ ⟨d, hd, hφ⟩ hex
  simp only [det_eq_det3] at hi hj
  apply HasInwardMotion.isLocallyRupert
  have hc : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  -- two common vertices of the same two faces differ by a multiple of `d`
  have hE : det3 (x 1 - x 0) (x 2 - x 0) d ≠ 0 := det3_ne_zero_of_prism hd (hφ 1) (hφ 2) (hx 0) (hx 1) (hx 2)
  have hxy : ∀ l, ∃ t : ℝ, y l = x l + t • d := by
    intro l
    obtain ⟨r, s, t, h⟩ := exists_coords hE (y l - x l)
    have hl : ∀ k, φ k (x l) = 0 → φ k (y l) = 0 → (φ k).linear (y l - x l) = 0 := fun k h1 h2 => by
      rw [linear_sub_eq, h1, h2, sub_zero]
    -- the three functions on the frame
    have f0 : (φ 0).linear (y l - x l) = -(r + s) * φ 0 (x 0) := by
      rw [h, map_add, map_add, map_smul, map_smul, map_smul, linear_sub_eq, linear_sub_eq, hφ,
        show φ 0 (x 1) = 0 from (hx 1).2.2.2, show φ 0 (x 2) = 0 from (hx 2).2.2.1]
      simp only [smul_eq_mul]; ring
    have f1 : (φ 1).linear (y l - x l) = r * φ 1 (x 1) := by
      rw [h, map_add, map_add, map_smul, map_smul, map_smul, linear_sub_eq, linear_sub_eq, hφ,
        show φ 1 (x 0) = 0 from (hx 0).2.2.1, show φ 1 (x 2) = 0 from (hx 2).2.2.2]
      simp only [smul_eq_mul]; ring
    have f2 : (φ 2).linear (y l - x l) = s * φ 2 (x 2) := by
      rw [h, map_add, map_add, map_smul, map_smul, map_smul, linear_sub_eq, linear_sub_eq, hφ,
        show φ 2 (x 0) = 0 from (hx 0).2.2.2, show φ 2 (x 1) = 0 from (hx 1).2.2.1]
      simp only [smul_eq_mul]; ring
    have z0 : (φ 0).linear (y l - x l) = 0 → r + s = 0 := fun h => by
      rw [h] at f0; linarith [(mul_eq_zero.1 f0.symm).resolve_right (hx 0).2.1.ne]
    have z1 : (φ 1).linear (y l - x l) = 0 → r = 0 := fun h => by
      rw [h] at f1; exact (mul_eq_zero.1 f1.symm).resolve_right (hx 1).2.1.ne
    have z2 : (φ 2).linear (y l - x l) = 0 → s = 0 := fun h => by
      rw [h] at f2; exact (mul_eq_zero.1 f2.symm).resolve_right (hx 2).2.1.ne
    have a := hl _ (hx l).2.2.1 (hy l).2.2.1
    have b := hl _ (hx l).2.2.2 (hy l).2.2.2
    have rs : r = 0 ∧ s = 0 := by
      rcases hc l with rfl | rfl | rfl
      · exact ⟨z1 a, z2 b⟩
      · have := z0 b; have := z2 a; constructor <;> linarith
      · have := z0 a; have := z1 b; constructor <;> linarith
    refine ⟨t, ?_⟩
    rw [rs.1, rs.2, zero_smul, zero_smul, zero_add, zero_add] at h
    rw [← h]; abel
  have hEy : det3 (y 1 - y 0) (y 2 - y 0) d = det3 (x 1 - x 0) (x 2 - x 0) d := by
    obtain ⟨t0, h0⟩ := hxy 0
    obtain ⟨t1, h1⟩ := hxy 1
    obtain ⟨t2, h2⟩ := hxy 2
    rw [h0, h1, h2]
    simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  -- let `d` point to the positive side
  wlog hpos : 0 < det3 (x 1 - x 0) (x 2 - x 0) d generalizing d
  · have neg : ∀ a b : ℝ³, det3 a b (-d) = -det3 a b d := fun a b => det3_neg_view a b d
    refine this (-d) (neg_ne_zero.2 hd) (fun i => by rw [map_neg, hφ, neg_zero]) ?_ ?_ ?_ ?_
    · rw [neg]; exact neg_ne_zero.2 hE
    · intro l
      obtain ⟨t, h⟩ := hxy l
      exact ⟨-t, by rw [h, neg_smul_neg]⟩
    · rw [neg, neg, hEy]
    · rw [neg]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) hE)
  rcases prism_of_hasSide hci hV hd hφ hx hi (by rwa [one_mul]) with h | ⟨h1, h2⟩
  · exact h
  rcases prism_of_hasSide hci hV (neg_ne_zero.2 hd) (fun i => by rw [map_neg, hφ, neg_zero]) hy hj
    (by rw [det3_neg_view, hEy]; linarith) with h | ⟨h3, h4⟩
  · exact h
  simp only [inner_neg_right, neg_inj, neg_le_neg_iff] at h3 h4
  -- `y l` is not lower than `x l` for `l ≠ i`, since `x l` is in the plane and the face `i` has no vertex below it
  have dd := real_inner_self_pos.2 hd
  have up : ∀ l, φ i (y l) = 0 → ⟪x l, d⟫ ≤ ⟪y l, d⟫ := by
    intro l h
    obtain ⟨t, ht⟩ := hxy l
    have h5 := hi _ (hy l).1 h
    have h6 : det3 (x 1 - x 0) (x 2 - x 0) (y l - x 0) = t * det3 (x 1 - x 0) (x 2 - x 0) d := by
      rw [ht]
      rcases hc l with rfl | rfl | rfl <;>
      · simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [one_mul, h6] at h5
    have h7 := mul_nonneg (nonneg_of_mul_nonneg_left h5 hpos) dd.le
    rw [ht, inner_add_left, real_inner_smul_left]
    linarith
  have r1 : ∀ i : ZMod 3, i + 1 + 1 = i + 2 := by decide
  have r2 : ∀ i : ZMod 3, i + 1 + 2 = i := by decide
  have r3 : ∀ i : ZMod 3, i + 2 + 1 = i := by decide
  have r4 : ∀ i : ZMod 3, i + 2 + 2 = i + 1 := by decide
  have tri : ∀ i l : ZMod 3, l = i ∨ l = i + 1 ∨ l = i + 2 := by decide
  have u1 := up (i + 1) (by have := (hy (i + 1)).2.2.2; rwa [r2] at this)
  have u2 := up (i + 2) (by have := (hy (i + 2)).2.2.1; rwa [r3] at this)
  have A := h2 _ (hy i).1 (hy i).2.2.1 (hy i).2.2.2
  have B := h4 _ (hy j).1 (hy j).2.2.1 (hy j).2.2.2
  -- so `y i`, `x (i + 1)`, `x (i + 2)` are level
  have lev : ⟪y i, d⟫ = ⟪x (i + 1), d⟫ := by
    refine le_antisymm A ?_
    rcases tri i j with rfl | rfl | rfl
    · linarith
    · rw [r1, r2] at h3; linarith
    · rw [r3, r4] at h3; linarith
  refine absurd ⟨d, hd, hφ, fun l => if l = i then y i else x l, ⟪x (i + 1), d⟫, fun l => ?_⟩ hex
  by_cases hl : l = i
  · subst hl
    simp only [ite_true]
    exact ⟨(hy l).1, (hy l).2.2.1, (hy l).2.2.2, lev⟩
  · dsimp only
    rw [ite_eq_right hl]
    refine ⟨(hx l).1, (hx l).2.2.1, (hx l).2.2.2, ?_⟩
    rcases tri i l with rfl | rfl | rfl
    exacts [absurd rfl hl, rfl, h1.symm]

theorem _root_.MinimalityExtra.threeFacesWithSidesIsLocallyRupert : MinimalityExtra.ThreeFacesWithSidesIsLocallyRupert := by
  intro V m φ n c a hci hc hV hcom hneg hpos hex hex'
  choose N hN using fun i => exists_gradient (φ i)
  have lt : ∀ {i v}, v ∈ V → φ i v ≠ 0 → φ i v < 0 := fun hv h => lt_of_le_of_ne (hc.nonpos _ _ hv) h
  -- the sides of the three faces for both senses
  have sides : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → HasSide V (fun i => φ (a i)) σ := by
    obtain ⟨i, k, p1, p2, p3, p4⟩ := hpos
    obtain ⟨j, l, q1, q2, q3, q4⟩ := hneg
    have t := turn_mul_pos hci hc hN (a i) (a j) k l
    have ti := fun v hv h => turn_mul_nonneg hci hc hN (a i) k (v := v) hv h
    have tj := fun v hv h => turn_mul_nonneg hci hc hN (a j) l (v := v) hv h
    have fi := hc.face (a i) k
    have fi' := hc.face (a i) (k + 1)
    have fj := hc.face (a j) l
    have fj' := hc.face (a j) (l + 1)
    obtain ⟨p, hp, p0, p5, p6⟩ := hcom i
    obtain ⟨q, hq, q0, q5, q6⟩ := hcom j
    have scale : ∀ s t x : ℝ, 0 < s * t → 0 ≤ s * x → 0 ≤ t * x := fun s t x h1 h2 => by
      by_contra h
      have := mul_nonneg h1.le (mul_nonneg h2 (mul_self_nonneg s))
      nlinarith [mul_pos_of_neg_of_neg (not_le.1 h) (neg_lt_zero.2 h1), mul_self_pos.2 (left_ne_zero_of_mul h1.ne')]
    have S1 : ∀ σ : ℝ, 0 < turn c N (a i) k * σ → HasSide V (fun i => φ (a i)) σ := fun σ h =>
      hasSide_of_side (i := i) (right_ne_zero_of_mul h.ne') (hN (a i)) ⟨hp, lt hp p0, p5, p6⟩ ⟨fi.1, lt fi.1 p2, p1, fi.2⟩
        ⟨fi'.1, lt fi'.1 p4, fi'.2, p3⟩ fun v hv h0 => scale _ _ _ h (ti v hv h0)
    have S2 : ∀ σ : ℝ, turn c N (a j) l * σ < 0 → HasSide V (fun i => φ (a i)) σ := fun σ h =>
      hasSide_of_side (i := j) (right_ne_zero_of_mul h.ne) (hN (a j)) ⟨hq, lt hq q0, q5, q6⟩ ⟨fj'.1, lt fj'.1 q4, q3, fj'.2⟩
        ⟨fj.1, lt fj.1 q2, fj.2, q1⟩ fun v hv h0 => by
          have h1 := scale _ (-σ) _ (by linarith) (tj v hv h0)
          refine h1.trans_eq ?_
          simp only [det3_expand, PiLp.sub_apply]; ring
    have two : ∀ σ : ℝ, σ ≠ 0 → HasSide V (fun i => φ (a i)) σ := fun σ hσ => by
      rcases lt_or_gt_of_ne (mul_ne_zero (left_ne_zero_of_mul t.ne') hσ) with h | h
      · refine S2 σ ?_
        by_contra hcon
        have h1 : 0 < turn c N (a j) l * σ := lt_of_le_of_ne (not_lt.1 hcon) (mul_ne_zero (right_ne_zero_of_mul t.ne') hσ).symm
        exact lt_asymm h (mul_pos_trans t h1)
      · exact S1 σ h
    rintro σ (rfl | rfl)
    exacts [two _ one_ne_zero, two _ (by norm_num)]
  have hs := sides 1 (Or.inl rfl)
  have hs' := sides (-1) (Or.inr rfl)
  -- the planes have a common point, or they are parallel to a line
  let L : ℝ³ →ₗ[ℝ] ZMod 3 → ℝ := LinearMap.pi fun i => (φ (a i)).linear
  by_cases hL : Function.Injective L
  · have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [ZMod.card])).1 hL
    obtain ⟨o, ho⟩ := hsurj fun i => -φ (a i) 0
    refine threeFacesWithAllVerticesIsLocallyRupert V (fun i => φ (a i)) hci (fun v hv => ⟨fun i => hc.nonpos _ v hv, hV v hv⟩)
      hs hs' ⟨o, fun i => ?_⟩ hex
    have h1 : (φ (a i)).linear o = -φ (a i) 0 := congrFun ho i
    have h2 := linear_sub_eq (φ (a i)) o 0
    rw [sub_zero, h1] at h2
    change φ (a i) o = 0
    linarith
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hL
    push Not at hL
    obtain ⟨d, hd, hd0⟩ := hL
    exact threeParallelFacesIsLocallyRupert V (fun i => φ (a i)) hci (fun v hv i => hc.nonpos _ v hv) hs hs'
      ⟨d, hd0, fun i => congrFun (LinearMap.mem_ker.1 hd) i⟩ hex'

end Minimality.EdgeShadow

end
