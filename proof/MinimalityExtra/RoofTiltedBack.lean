module

public import MinimalityExtra
public import MinimalityExtra.TiltedRoof

/-!
# Roofs that are tilted against the fold

Proofs of `TwoSlopesOfAPentagonGiveAThird` and `TiltedBackRoofIsLocallyRupert`. The tilt is `t = -s`.

- `outline_down`, `cross_down`: the views `g + x e + y f`, where the outline is `5, 2, 6, 0`.
- `outline_side`, `cross_side`, `side_closed`: the views `e + y f + z g`, where the outline is `5, 4, 6, 1`.
- `outline_ring`: the view `f - 4/5 e - 1/25 g`, where the outline is `1, 0, 4, 3, 2`.
- `down_rows`, `side_closed`, `ring_row`: the inequalities between the products of `e`, `f`, `g` that follow if the solid is not locally Rupert.
- `stage1` to `stage5`, `contradiction`: They contradict each other.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

open LeverPentagon in
theorem twoSlopesOfAPentagonGiveAThird : TwoSlopesOfAPentagonGiveAThird := by
  intro n x w c hc ho hL h1 h2
  constructor
  · by_contra k
    refine hL (locallyRupert_of_outline (by decide) hc ho 4 fun i => ?_)
    fin_cases i
    exacts [fun _ h => absurd rfl h, fun _ _ => .inl (not_le.1 k), fun _ _ => .inl h1, fun _ _ => .inr h2, fun h => absurd rfl h]
  · by_contra k
    refine hL (locallyRupert_of_outline (by decide) hc ho 0 fun i => ?_)
    fin_cases i
    exacts [fun h => absurd rfl h, fun _ h => absurd rfl h, fun _ _ => .inl h1, fun _ _ => .inr h2, fun _ _ => .inr (not_le.1 k)]

namespace TiltedBack

open FoldedRoof (Dual)
open LeverAlongAnEdge (outline_of_cross front_above)
open TiltedRoof (inner_tiltedRoof mul_bd)

variable {e f g : ℝ³} {r h k s p q m a b d x y z : ℝ}

/-- The hypotheses about the shape, with `k = |h|`. -/
structure Shape (r h k s p q m a b d : ℝ) : Prop where
  r0 : 1 / 2 ≤ r
  h0 : -k ≤ h
  h1 : h ≤ k
  k1 : k ≤ 1 / 4
  rk : r + k ≤ 9 / 10
  s0 : 1 / 25 ≤ s
  s1 : s ≤ 1 / 5
  p0 : -(1 / 200) ≤ p
  p1 : p ≤ 1 / 200
  q0 : -(1 / 200) ≤ q
  q1 : q ≤ 1 / 200
  m0 : 0 < m
  m1 : m ≤ 1 / 1000
  d0 : 0 < d
  d1 : d ≤ 1 / 200
  a0 : 0 ≤ a
  ab : a + 3 / 5 ≤ b
  b0 : 1 ≤ b
  b1 : b ≤ 5 / 2
  main : r * (a * (1 + s) + r + k - 47 / 50) ≤ 3 / 2 * (b * s)

/-- The hypotheses can be satisfied. -/
theorem shape_example : Shape (3 / 4) (1 / 20) (1 / 20) (1 / 10) 0 0 (1 / 1000) (1 / 5) 2 (1 / 200) := by constructor <;> norm_num

theorem Shape.k0 (H : Shape r h k s p q m a b d) : 0 ≤ k := by linarith [H.h0, H.h1]

theorem injective (D : Dual e f g) (H : Shape r h k s p q m a b d) : Function.Injective (tiltedRoof e f g r h (-s) p q m a b d) := by
  obtain ⟨n1, a1, a2, a3⟩ := D 1 0 0
  obtain ⟨n2, b1, b2, b3⟩ := D 0 1 0
  obtain ⟨n3, c1, c2, c3⟩ := D 0 0 1
  obtain ⟨r0, -, -, -, -, s0, s1, -, -, -, -, m0, m1, d0, -, -, -, -, -, -⟩ := H
  intro i j hij
  have h1 := congrArg (fun v => ⟪n1, v⟫) hij
  have h2 := congrArg (fun v => ⟪n2, v⟫) hij
  have h3 := congrArg (fun v => ⟪n3, v⟫) hij
  simp only [inner_tiltedRoof a1 a2 a3, inner_tiltedRoof b1 b2 b3, inner_tiltedRoof c1 c2 c3] at h1 h2 h3
  revert h1 h2 h3
  clear hij
  fin_cases i <;> fin_cases j <;> simp [TiltedRoof.val] <;> intros <;> linarith

/-! ### Views from above -/

/-- The quadrilateral with the corners `(A, B)`, `(0, 1)`, `(A - 2, B)`, `(0, -1)` contains a diamond. -/
theorem diamond {A B X Y : ℝ} (A0 : 199 / 200 - 1 / 1000 ≤ A) (A1 : A ≤ 201 / 200 + 1 / 1000) (B0 : -(6 / 1000) ≤ B) (B1 : B ≤ 6 / 1000)
    (h1 : X + Y ≤ 49 / 50) (h2 : X - Y ≤ 49 / 50) (h3 : -X + Y ≤ 49 / 50) (h4 : -X - Y ≤ 49 / 50) :
    0 < (2 - A) * (1 - Y) + (1 - B) * X ∧ 0 < (2 - A) * (1 + Y) + (1 + B) * X ∧ 0 < A * (1 + Y) - (1 + B) * X ∧ 0 < A * (1 - Y) - (1 - B) * X := by
  obtain ⟨u1, u2⟩ := mul_bd (by linarith only [A0] : -(6 / 1000) ≤ A - 1) (by linarith only [A1]) (by linarith : -(49 / 50) ≤ Y)
    (by linarith)
  obtain ⟨u3, u4⟩ := mul_bd B0 B1 (by linarith only [h3, h4] : -(49 / 50) ≤ X) (by linarith only [h1, h2])
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The point next to the corner `(0, -1)`. -/
theorem near_corner {A B X Y : ℝ} (A0 : 199 / 200 - 1 / 1000 ≤ A) (A1 : A ≤ 201 / 200 + 1 / 1000) (B0 : -(6 / 1000) ≤ B) (B1 : B ≤ 6 / 1000) (d0 : 0 < d) (d1 : d ≤ 1 / 200)
    (h1 : X + 1 / 10 ≤ Y) (h2 : -X + 1 / 10 ≤ Y) (h3 : Y ≤ 3) :
    0 < (2 - A) * (1 - (-1 + d * Y)) + (1 - B) * (d * X) ∧ 0 < (2 - A) * (1 + (-1 + d * Y)) + (1 + B) * (d * X) ∧ 0 < A * (1 + (-1 + d * Y)) - (1 + B) * (d * X) ∧
      0 < A * (1 - (-1 + d * Y)) - (1 - B) * (d * X) := by
  obtain ⟨u1, u2⟩ := mul_bd (by linarith only [A0] : -(6 / 1000) ≤ A - 1) (by linarith only [A1])
    (by linarith only [d0, d1, h1, h2] : -3 ≤ Y) h3
  obtain ⟨u3, u4⟩ := mul_bd B0 B1 (by linarith only [d0, d1, h2, h3] : -3 ≤ X) (by linarith only [d0, d1, h1, h3])
  have v1 := mul_pos d0 (by linarith : 0 < (2 - A) * Y + (1 + B) * X)
  have v2 := mul_pos d0 (by linarith only [d0, d1, h1, u1, u4] : 0 < A * Y - (1 + B) * X)
  have v3 := mul_nonneg (by linarith only [d1] : 0 ≤ 1 / 200 - d) (by linarith only [d0, d1, h1, u2, u3] : 0 ≤ (2 - A) * Y - (1 - B) * X)
  have v4 := mul_nonneg (by linarith only [d1] : 0 ≤ 1 / 200 - d) (by linarith only [d0, d1, h2, u1, u4] : 0 ≤ A * Y + (1 - B) * X)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The view `g + x e + y f` is close enough to `g`. -/
structure Down (r k s x y : ℝ) : Prop where
  x0 : -(12 / 25) ≤ x
  x1 : x ≤ 12 / 25
  y0 : -(12 / 25) ≤ y
  y1 : y ≤ 12 / 25
  s1 : x + y ≤ 12 / 25
  s2 : x - y ≤ 12 / 25
  s3 : -x + y ≤ 12 / 25
  s4 : -x - y ≤ 12 / 25
  t1 : r + k + (x + y) * (1 + s) ≤ 49 / 50
  t2 : r + k + (x - y) * (1 + s) ≤ 49 / 50
  t3 : r + k + (-x + y) * (1 + s) ≤ 49 / 50
  t4 : r + k + (-x - y) * (1 + s) ≤ 49 / 50

/-- A view is not zero. -/
theorem view_ne_zero (D : Dual e f g) (hx : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : x • e + y • f + z • g ≠ 0 := by
  obtain ⟨n, a1, a2, a3⟩ := D x y z
  intro h0
  have := congrArg (fun v => ⟪n, v⟫) h0
  simp only [inner_add_right, inner_smul_right, a1, a2, a3, inner_zero_right] at this
  rcases hx with h | h | h <;> linarith only [this, sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_pos_of_ne_zero h]

theorem down_three (H : Shape r h k s p q m a b d) (V : Down r k s x y) :
    let X := -r - x * (1 - s); let Y := h - y * (1 - s); X + Y ≤ 49 / 50 ∧ X - Y ≤ 49 / 50 ∧ -X + Y ≤ 49 / 50 ∧ -X - Y ≤ 49 / 50 := by
  have k0 := H.k0
  obtain ⟨r0, h0, h1, k1, rk, s0, s1, -⟩ := H
  obtain ⟨x0, x1, y0, y1, z1, z2, z3, z4, t1, t2, t3, t4⟩ := V
  -- the point is a mean of the point for `1 + s` and the point for `0`
  have aux : ∀ {c : ℝ}, r + k + c * (1 + s) ≤ 49 / 50 → r + k + c * (1 - s) ≤ 49 / 50 := fun {c} hc => by
    rcases le_total 0 c with u | u
    · linarith only [hc, mul_nonneg u (by linarith : 0 ≤ s)]
    · linarith [mul_nonneg (neg_nonneg.2 u) (by linarith : 0 ≤ 1 - s)]
  have := aux t1; have := aux t2; have := aux t3; have := aux t4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem down_cross (H : Shape r h k s p q m a b d) (V : Down r k s x y) (i : Fin 4) (j : Fin 7) (j1 : j ≠ (![5, 2, 6, 0] : Fin 4 → Fin 7) i)
    (j2 : j ≠ (![5, 2, 6, 0] : Fin 4 → Fin 7) (i + 1)) : let S : Fin 7 → ℝ := ![1 + p - x * m, d * (a + x), -1 + p - x * m, -r - x * (1 - s), r - x * (1 + s), 0, 0]
    let T : Fin 7 → ℝ := ![q - y * m, -1 + d * (b + y), q - y * m, h - y * (1 - s), -h - y * (1 + s), 1, -1]; let r : Fin 4 → Fin 7 := ![5, 2, 6, 0]
    0 < (S (r (i + 1)) - S (r i)) * (T j - T (r i)) - (T (r (i + 1)) - T (r i)) * (S j - S (r i)) := by
  obtain ⟨c1, c2, c3, c4⟩ := down_three H V
  obtain ⟨r0, h0, h1, k1, rk, s0, s1, p0, p1, q0, q1, m0, m1, d0, d1, a0, ab, b0, b1, -⟩ := H
  obtain ⟨x0, x1, y0, y1, z1, z2, z3, z4, t1, t2, t3, t4⟩ := V
  obtain ⟨u1, u2⟩ := mul_bd x0 x1 (by linarith only [m0] : -(1 / 1000) ≤ m) m1
  obtain ⟨u3, u4⟩ := mul_bd y0 y1 (by linarith only [m0, m1] : -(1 / 1000) ≤ m) m1
  have A0 : 199 / 200 - 1 / 1000 ≤ 1 + p - x * m := by linarith only [p0, m0, m1, u2]
  have A1 : 1 + p - x * m ≤ 201 / 200 + 1 / 1000 := by linarith only [p1, m0, m1, u1]
  have B0 : -(6 / 1000) ≤ q - y * m := by linarith only [q0, m0, m1, u4]
  have B1 : q - y * m ≤ 6 / 1000 := by linarith only [q1, m0, m1, u3]
  obtain ⟨v1, v2, v3, v4⟩ := diamond A0 A1 B0 B1 c1 c2 c3 c4
  obtain ⟨w1, w2, w3, w4⟩ := diamond (X := r - x * (1 + s)) (Y := -h - y * (1 + s)) A0 A1 B0 B1 (by linarith only [h0, t4])
    (by linarith only [h1, t3]) (by linarith only [r0, h0, m0, m1, t2]) (by linarith only [r0, h1, m0, m1, t1])
  obtain ⟨o1, o2, o3, o4⟩ := near_corner (X := a + x) (Y := b + y) A0 A1 B0 B1 d0 d1 (by linarith only [c3, r0, h0, m0, m1, ab, t2])
    (by linarith only [m0, m1, a0, b0, z4]) (by linarith only [m0, m1, b1, y1])
  revert j1 j2
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem outline_down (D : Dual e f g) (H : Shape r h k s p q m a b d) (V : Down r k s x y) :
    HasOutline (tiltedRoof e f g r h (-s) p q m a b d) (x • e + y • f + (1 : ℝ) • g) ![5, 2, 6, 0] := by
  obtain ⟨n1, a1, a2, a3⟩ := D 1 0 (-x)
  obtain ⟨n2, b1, b2, b3⟩ := D 0 1 (-y)
  refine outline_of_cross _ _ (m₁ := n1) (m₂ := n2) (view_ne_zero D (by simp)) ?_ ?_ ?_ ?_ (down_cross H V)
  · simp only [inner_add_right, inner_smul_right, a1, a2, a3]; ring
  · simp only [inner_add_right, inner_smul_right, b1, b2, b3]; ring
  · intro j; rw [inner_tiltedRoof a1 a2 a3]; fin_cases j <;> simp [TiltedRoof.val] <;> ring
  · intro j; rw [inner_tiltedRoof b1 b2 b3]; fin_cases j <;> simp [TiltedRoof.val] <;> ring

/-- The diagonal `02` is in front. -/
theorem cross_down (H : Shape r h k s p q m a b d) (V : Down r k s x y) : let c := tiltedRoof e f g r h (-s) p q m a b d
    ∃ y' ∈ segment ℝ (c 2) (c 0), ∃ z' ∈ segment ℝ (c 5) (c 6), ∃ t : ℝ, 0 < t ∧ y' - z' = t • (x • e + y • f + (1 : ℝ) • g) := by
  intro c
  obtain ⟨-, -, -, -, -, -, -, p0, p1, q0, q1, m0, m1, -⟩ := H
  obtain ⟨x0, x1, y0, y1, -⟩ := V
  obtain ⟨u1, u2⟩ := mul_bd x0 x1 (by linarith only [m0, m1] : -(1 / 1000) ≤ m) m1
  obtain ⟨u3, u4⟩ := mul_bd y0 y1 (by linarith only [m0, m1] : -(1 / 1000) ≤ m) m1
  refine ⟨_, ⟨(1 + p - x * m) / 2, (1 - p + x * m) / 2, by linarith only [p0, m0, m1, u2], by linarith only [p1, m0, m1, u1], by ring,
    rfl⟩, _, ⟨(1 + (q - y * m)) / 2, (1 - (q - y * m)) / 2, by linarith only [q0, m0, m1, u4], by linarith only [q1, m0, m1, u3], by ring,
    rfl⟩,
    m, m0, ?_⟩
  simp only [c, tiltedRoof, Matrix.cons_val]; module

/-! ### Views from the side -/

/-- The view `e + y f + z g` has the vertex `3` just inside. -/
structure Side (r h s m y z : ℝ) : Prop where
  y0 : -(9 / 10) ≤ y
  y1 : y ≤ 9 / 10
  z0 : -(99 / 100 * m) ≤ z
  z1 : z ≤ 99 / 100 * m
  l0 : -(s - r * z) < h + r * y
  l1 : h + r * y < s - r * z

theorem side_cross {c v δ ζ S₀ S₂ T₀ T₂ : ℝ} (c0 : -v < c) (c1 : c < v) (v1 : v ≤ 21 / 100) (d0 : 0 < d) (δ0 : 0 < δ) (δ1 : d * δ ≤ 1) (ζ0 : 0 < ζ)
    (s0 : -(91 / 100) ≤ S₀) (s1 : S₀ ≤ 91 / 100) (s2 : -(91 / 100) ≤ S₂) (s3 : S₂ ≤ 91 / 100) (t0 : 0 < T₀) (t1 : T₀ ≤ 1 / 400) (t2 : 0 < T₂) (t3 : T₂ ≤ 1 / 400)
    (i : Fin 4) (j : Fin 7) (j1 : j ≠ (![5, 4, 6, 1] : Fin 4 → Fin 7) i) (j2 : j ≠ (![5, 4, 6, 1] : Fin 4 → Fin 7) (i + 1)) :
    let S : Fin 7 → ℝ := ![S₀, -1 + d * δ, S₂, c, -c, 1, -1]
    let T : Fin 7 → ℝ := ![T₀, -(d * ζ), T₂, 1 - v, 1 + v, 0, 0]; let r : Fin 4 → Fin 7 := ![5, 4, 6, 1]
    0 < (S (r (i + 1)) - S (r i)) * (T j - T (r i)) - (T (r (i + 1)) - T (r i)) * (S j - S (r i)) := by
  have v0 : 0 < v := by linarith only [c0, c1]
  have a1 := mul_pos d0 δ0
  have a2 := mul_pos d0 ζ0
  have upper : ∀ {S T : ℝ}, -(91 / 100) ≤ S → S ≤ 91 / 100 → 0 < T → T ≤ 1 / 400 → 0 < (1 + v) * (1 - S) - (1 + c) * T ∧ 0 < (1 + v) * (1 + S) - (1 - c) * T ∧
      0 < d * δ * T + d * ζ * (1 + S) ∧ 0 < (2 - d * δ) * T + d * ζ * (1 - S) := by
    intro S T h0 h1 h2 h3
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [mul_nonneg v0.le (by linarith only [t0, t1, h1] : 0 ≤ 1 - S),
        mul_nonneg (by linarith only [c1, v1, t0, t1] : 0 ≤ 1 - c) h2.le]
    · linarith [mul_nonneg v0.le (by linarith only [t0, t1, h0] : 0 ≤ 1 + S),
        mul_nonneg (by linarith only [c0, v1, t0, t1] : 0 ≤ 1 + c) h2.le]
    · linarith only [mul_pos a1 h2, mul_pos a2 (by linarith only [t0, t1, h0] : 0 < 1 + S)]
    · linarith only [mul_pos (by linarith only [δ1, t0, t1] : 0 < 2 - d * δ) h2, mul_pos a2 (by linarith only [t0, t1, h1] : 0 < 1 - S)]
  obtain ⟨b1, b2, b3, b4⟩ := upper s0 s1 t0 t1
  obtain ⟨e1, e2, e3, e4⟩ := upper s2 s3 t2 t3
  have g1 := mul_pos a1 (by linarith only [c0, c1, t0, t1] : 0 < 1 + v)
  have g2 := mul_pos a1 (by linarith : 0 < 1 - v)
  have g3 := mul_pos a2 (by linarith only [c0, v1, t0, t1] : 0 < 1 + c)
  have g4 := mul_pos a2 (by linarith only [c1, v1, t0, t1] : 0 < 1 - c)
  have g5 := mul_pos (by linarith only [δ1, t0, t1] : 0 < 2 - d * δ) (by linarith only [c0, c1, t0, t1] : 0 < 1 + v)
  have g6 := mul_pos (by linarith only [δ1, t0, t1] : 0 < 2 - d * δ) (by linarith only [v1, t0, t1] : 0 < 1 - v)
  revert j1 j2
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem side_bounds (H : Shape r h k s p q m a b d) (V : Side r h s m y z) :
    s - r * z ≤ 21 / 100 ∧ 0 < b - y * a ∧ d * (b - y * a) ≤ 1 ∧ 0 < 1 + z * a ∧ -(91 / 100) ≤ q - y * (1 + p) ∧ q - y * (1 + p) ≤ 91 / 100 ∧ -(91 / 100) ≤ q - y * (p - 1) ∧
      q - y * (p - 1) ≤ 91 / 100 ∧ 0 < m - z * (1 + p) ∧ m - z * (1 + p) ≤ 1 / 400 ∧ 0 < m - z * (p - 1) ∧ m - z * (p - 1) ≤ 1 / 400 := by
  have k0 := H.k0
  obtain ⟨r0, h0, h1, k1, rk, s0, s1, p0, p1, q0, q1, m0, m1, d0, d1, a0, ab, b0, b1, -⟩ := H
  obtain ⟨y0, y1, z0, z1, l0, l1⟩ := V
  obtain ⟨u1, u2⟩ := mul_bd (by linarith only [r0, m0, m1] : -1 ≤ r) (by linarith only [k0, rk, m0, m1]) z0 z1
  obtain ⟨u3, u4⟩ := mul_bd y0 y1 p0 p1
  obtain ⟨u5, u6⟩ := mul_bd z0 z1 p0 p1
  obtain ⟨u7, u8⟩ := mul_bd z0 z1 (by linarith only [m0, m1, a0] : -(5 / 2) ≤ a) (by linarith only [m0, m1, ab, b1])
  have w1 := mul_nonneg a0 (by linarith only [y1] : 0 ≤ 9 / 10 - y)
  have w2 := mul_nonneg a0 (by linarith only [y0] : 0 ≤ y + 9 / 10)
  have w3 : 0 < b - y * a := by linarith only [m0, m1, ab, b0, w1]
  have w4 := mul_nonneg (by linarith only [d1] : 0 ≤ 1 / 200 - d) w3.le
  refine ⟨?_, w3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem outline_side (D : Dual e f g) (H : Shape r h k s p q m a b d) (V : Side r h s m y z) :
    HasOutline (tiltedRoof e f g r h (-s) p q m a b d) ((1 : ℝ) • e + y • f + z • g) ![5, 4, 6, 1] := by
  obtain ⟨n1, a1, a2, a3⟩ := D (-y) 1 0
  obtain ⟨n2, b1, b2, b3⟩ := D (-z) 0 1
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12⟩ := side_bounds H V
  refine outline_of_cross _ _ (m₁ := n1) (m₂ := n2) (view_ne_zero D (by simp)) ?_ ?_ ?_ ?_ (side_cross V.l0 V.l1 k1 H.d0 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12)
  · simp only [inner_add_right, inner_smul_right, a1, a2, a3]; ring
  · simp only [inner_add_right, inner_smul_right, b1, b2, b3]; ring
  · intro j; rw [inner_tiltedRoof a1 a2 a3]; fin_cases j <;> simp [TiltedRoof.val] <;> first | ring1 | exact .inl (by ring1)
  · intro j; rw [inner_tiltedRoof b1 b2 b3]; fin_cases j <;> simp [TiltedRoof.val] <;> ring

/-- The diagonal `14` is in front. -/
theorem cross_side (H : Shape r h k s p q m a b d) (V : Side r h s m y z) : let c := tiltedRoof e f g r h (-s) p q m a b d
    ∃ y' ∈ segment ℝ (c 4) (c 1), ∃ z' ∈ segment ℝ (c 5) (c 6), ∃ t : ℝ, 0 < t ∧ y' - z' = t • ((1 : ℝ) • e + y • f + z • g) := by
  intro c
  obtain ⟨k1, k2, k3, k4, -⟩ := side_bounds H V
  have k0 := H.k0
  obtain ⟨r0, h0, h1, k1', rk, s0, s1, -, -, -, -, m0, m1, d0, d1, a0, -⟩ := H
  obtain ⟨y0, y1, z0, z1, l0, l1⟩ := V
  have v0 : 0 < s - r * z := by linarith only [l0, l1]
  have dz := mul_pos d0 k4
  have hN : 0 < 1 + (s - r * z) + d * (1 + z * a) := by linarith only [m0, m1, l0, l1, dz]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = d * (1 + z * a) / (1 + (s - r * z) + d * (1 + z * a)) := ⟨_, rfl⟩
  have e1 : μ * (1 + (s - r * z) + d * (1 + z * a)) = d * (1 + z * a) := by rw [hμ]; exact div_mul_cancel₀ _ hN.ne'
  have μ0 : 0 < μ := by rw [hμ]; exact div_pos dz hN
  have μ1 : μ < 1 := by rw [hμ, div_lt_one hN]; linarith only [m0, m1, l0, l1]
  obtain ⟨c', hc⟩ : ∃ c', c' = (1 - μ) * (-1 + d * (b - y * a)) - μ * (h + r * y) := ⟨_, rfl⟩
  have w1 := mul_nonneg (sub_pos.2 μ1).le (mul_pos d0 k2).le
  have w2 := mul_nonneg (sub_pos.2 μ1).le (by linarith only [k3] : 0 ≤ 1 - d * (b - y * a))
  have w3 := mul_nonneg μ0.le (by linarith only [k1, m0, m1, l1] : 0 ≤ 1 - (h + r * y))
  have w4 := mul_nonneg μ0.le (by linarith only [k1, m0, m1, l0] : 0 ≤ 1 + (h + r * y))
  have t0 : 0 < (1 - μ) * (d * a) + μ * r := add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.2 μ1).le (mul_nonneg d0.le a0))
    (mul_pos μ0 (by linarith only [r0, m0, m1]))
  refine ⟨_, ⟨μ, 1 - μ, μ0.le, by linarith only [μ1], by ring, rfl⟩, c' • f, ⟨(1 + c') / 2, (1 - c') / 2, by linarith only [hc, w1, w3],
    by linarith only [μ1, hc, w2, w4], by ring, ?_⟩, _, t0, ?_⟩
  · simp only [c, tiltedRoof, Matrix.cons_val]; module
  · have e2 : μ * (1 - -s) + (1 - μ) * (-d) - ((1 - μ) * (d * a) + μ * r) * z = 0 := by linear_combination e1
    have e3 : μ * (-h) + (1 - μ) * (-1 + d * b) - c' - ((1 - μ) * (d * a) + μ * r) * y = 0 := by rw [hc]; ring
    have : μ • c 4 + (1 - μ) • c 1 - c' • f - ((1 - μ) * (d * a) + μ * r) • ((1 : ℝ) • e + y • f + z • g) =
        (μ * (-h) + (1 - μ) * (-1 + d * b) - c' - ((1 - μ) * (d * a) + μ * r) * y) • f + (μ * (1 - -s) + (1 - μ) * (-d) - ((1 - μ) * (d * a) + μ * r) * z) • g := by
      simp only [c, tiltedRoof, Matrix.cons_val]; module
    rw [← sub_eq_zero, this, e2, e3]
    simp

/-! ### The ring -/

theorem ring_cross {ω R T σ κ ζ : ℝ} (ω0 : -(1 / 100) ≤ ω) (ω1 : ω ≤ 1 / 100) (T0 : -(1 / 4000) ≤ T) (T1 : T ≤ 1 / 800) (R0 : 3 / 10 ≤ R) (R1 : R ≤ 9 / 10)
    (σ0 : 0 ≤ σ) (σ1 : σ ≤ 21 / 100) (d0 : 0 < d) (d1 : d ≤ 1 / 200) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 39 / 10) (ζ0 : 9 / 10 ≤ ζ) (ζ1 : ζ ≤ 1)
    (i : Fin 5) (j : Fin 7) (j1 : j ≠ (![1, 0, 4, 3, 2] : Fin 5 → Fin 7) i) (j2 : j ≠ (![1, 0, 4, 3, 2] : Fin 5 → Fin 7) (i + 1)) :
    let S : Fin 7 → ℝ := ![1 + ω, -(4 / 5) + d * κ, -1 + ω, -R, R, 4 / 5, -(4 / 5)]
    let T' : Fin 7 → ℝ := ![T, -(1 / 25) - d * ζ, T, 1 - σ, 1 + σ, 1 / 25, -(1 / 25)]; let r : Fin 5 → Fin 7 := ![1, 0, 4, 3, 2]
    0 < (S (r (i + 1)) - S (r i)) * (T' j - T' (r i)) - (T' (r (i + 1)) - T' (r i)) * (S j - S (r i)) := by
  have hκ := mul_nonneg d0.le κ0
  have hκ1 : d * κ ≤ 1 / 50 := by linarith [mul_nonneg (by linarith only [d1] : 0 ≤ 1 / 200 - d) κ0]
  have hζ := mul_pos d0 (by linarith only [d0, d1, ζ0] : 0 < ζ)
  have hζ1 : d * ζ ≤ 1 / 200 := by
    linarith only [ζ1, mul_nonneg (by linarith only [d1] : 0 ≤ 1 / 200 - d) (by linarith only [d0, d1, ζ0] : 0 ≤ ζ)]
  -- the hidden vertex `6`
  have six : 0 < d * ((1 / 5 - ω) * ζ - κ * (1 / 25 + T)) := by
    refine mul_pos d0 ?_
    linarith only [d0, d1, κ1, ζ0, mul_nonneg (by linarith only [ω1] : 0 ≤ 1 / 5 - ω - 19 / 100) (by linarith only [d0, d1, ζ0] : 0 ≤ ζ),
      mul_nonneg κ0 (by linarith only [T1] : 0 ≤ 1 / 800 - T)]
  -- the top side
  have top : 0 < R * (1 - T) - σ * (1 - ω) ∧ 0 < R * (1 - T) + σ * (1 + ω) := by
    have u1 := mul_nonneg (by linarith only [R0] : 0 ≤ R - 3 / 10) (by linarith only [T1, d0, d1] : 0 ≤ 1 - T)
    have u2 := mul_nonneg σ0 (by linarith only [ω0] : 0 ≤ 1 / 100 + ω)
    have u3 := mul_nonneg σ0 (by linarith only [ω0, d0, d1] : 0 ≤ 1 + ω)
    constructor <;> linarith only [T1, σ1, d0, d1, u1, u2, σ0]
  have six' : 0 < (1 / 5 - ω) * (d * ζ) - d * κ * (1 / 25 + T) := by linarith only [six]
  obtain ⟨t1, t2⟩ := top
  clear six κ0 κ1 ζ0 ζ1 d0 d1
  generalize d * κ = K at *
  generalize d * ζ = Z at *
  have x1 : 0 < 9 / 5 + ω - K := by linarith only [ω0, hκ1, hζ, hζ1]
  have y1 : 0 < T + 1 / 25 + Z := by linarith only [T0, hζ, hζ1]
  have x2 : 0 < 1 + ω - R := by linarith only [ω0, R1, hζ, hζ1]
  have y2 : 0 < 1 + σ - T := by linarith only [T1, σ0, hζ, hζ1]
  have x3 : 0 < 1 - ω - R := by linarith only [ω1, R1, hζ, hζ1]
  have y3 : 0 < 1 - σ - T := by linarith only [T1, σ1, hζ, hζ1]
  have x4 : 0 < 1 / 5 + K - ω := by linarith only [ω1, hκ, hζ, hζ1]
  have z1 : 0 < 1 / 25 - T := by linarith only [T1, hζ, hζ1]
  have a1 := mul_pos x1 hζ
  have a2 := mul_nonneg y1.le hκ
  have a3 := mul_nonneg x1.le σ0
  have a4 := mul_nonneg y1.le (by linarith only [R1] : 0 ≤ 9 / 10 - R)
  have a5 := mul_nonneg x1.le (by linarith only [σ1] : 0 ≤ 21 / 100 - σ)
  have a6 := mul_nonneg y1.le (by linarith only [R0, hζ, hζ1] : 0 ≤ R)
  have b1 := mul_nonneg y2.le (by linarith only [ω0] : 0 ≤ 1 / 5 + ω - 19 / 100)
  have b2 := mul_nonneg (by linarith only [ω1, R0] : 0 ≤ 71 / 100 - (1 + ω - R)) z1.le
  have b3 := mul_pos y2 x1
  have b4 := mul_pos x2 y1
  have b5 := mul_pos y2 (by linarith only [ω0, hζ, hζ1] : 0 < 9 / 5 + ω)
  have b6 := mul_pos x2 (by linarith only [T0, hζ, hζ1] : 0 < 1 / 25 + T)
  have c1 := mul_nonneg (by linarith only [R0, hζ, hζ1] : 0 ≤ R) hζ.le
  have c2 := mul_nonneg σ0 hκ
  have e1 := mul_nonneg y3.le (by linarith only [ω1] : 0 ≤ 9 / 5 - ω - 179 / 100)
  have e2 := mul_nonneg (by linarith only [ω0, R0] : 0 ≤ 71 / 100 - (1 - ω - R)) z1.le
  have e3 := mul_pos y3 (by linarith only [ω1] : 0 < 1 / 5 - ω)
  have e4 := mul_pos x3 (by linarith only [T0] : 0 < 1 / 25 + T)
  have e5 := mul_pos y3 x4
  have e6 := mul_pos x3 y1
  have f1 := mul_pos x4 z1
  have f2 := mul_pos y1 (by linarith only [ω1, hζ, hζ1] : 0 < 9 / 5 - ω)
  have f3 := mul_pos x4 y2
  have f4 := mul_pos y1 (by linarith only [ω1, R0, hζ, hζ1] : 0 < R + 1 - ω)
  have f5 := mul_pos x4 y3
  have f6 := mul_pos y1 x3
  revert j1 j2
  fin_cases i
  · clear * - ω0 ω1 T0 T1 R0 R1 σ0 σ1 hκ hκ1 hζ hζ1 y1 a1 a2 a3 a4 a5 a6
    fin_cases j <;> simp <;> linarith
  · clear * - ω0 ω1 T0 T1 R0 R1 σ0 σ1 hκ hκ1 hζ hζ1 y2 t2 b1 b2 b3 b4 b5 b6
    fin_cases j <;> simp <;> linarith
  · clear * - ω0 ω1 T0 T1 R0 R1 σ0 σ1 hκ hκ1 hζ hζ1 t1 t2 c1 c2
    fin_cases j <;> simp <;> linarith
  · clear * - ω0 ω1 T0 T1 R0 R1 σ0 σ1 hκ hκ1 hζ hζ1 y3 t1 e1 e2 e3 e4 e5 e6
    fin_cases j <;> simp <;> linarith
  · clear * - ω0 ω1 T0 T1 R0 R1 σ0 σ1 hκ hκ1 hζ hζ1 y1 six' f1 f2 f3 f4 f5 f6
    fin_cases j <;> simp <;> linarith

theorem outline_ring (D : Dual e f g) (H : Shape r h k s p q m a b d) :
    HasOutline (tiltedRoof e f g r h (-s) p q m a b d) ((-(4 / 5) : ℝ) • e + (1 : ℝ) • f + (-(1 / 25) : ℝ) • g) ![1, 0, 4, 3, 2] := by
  obtain ⟨n1, a1, a2, a3⟩ := D 1 (4 / 5) 0
  obtain ⟨n2, b1, b2, b3⟩ := D 0 (1 / 25) 1
  have k0 := H.k0
  obtain ⟨r0, h0, h1, k1, rk, s0, s1, p0, p1, q0, q1, m0, m1, d0, d1, a0', ab, b0, b1', -⟩ := H
  refine outline_of_cross _ _ (m₁ := n1) (m₂ := n2) (view_ne_zero D (by simp)) ?_ ?_ ?_ ?_
    (ring_cross (ω := p + 4 / 5 * q) (R := r - 4 / 5 * h) (T := m + 1 / 25 * q) (σ := s - 1 / 25 * h) (κ := a + 4 / 5 * b) (ζ := 1 - 1 / 25 * b)
    (by linarith only [p0, q0, m0, m1]) (by linarith only [p1, q1, m0, m1]) (by linarith only [q0, m0, m1])
      (by linarith only [q1, m0, m1]) (by linarith only [r0, h1, k1]) (by linarith only [k0, h0, rk])
      (by linarith only [h1, k1, s0, m0, m1]) (by linarith only [h0, k1, s1]) d0 d1 (by linarith only [m0, m1, a0', b0])
      (by linarith only [ab, b1']) (by linarith only [b1']) (by linarith only [m0, m1, b0]))
  · simp only [inner_add_right, inner_smul_right, a1, a2, a3]; ring
  · simp only [inner_add_right, inner_smul_right, b1, b2, b3]; ring
  · intro j; rw [inner_tiltedRoof a1 a2 a3]; fin_cases j <;> simp [TiltedRoof.val] <;> first | ring1 | exact .inl (by ring1)
  · intro j; rw [inner_tiltedRoof b1 b2 b3]; fin_cases j <;> simp [TiltedRoof.val] <;> ring

/-! ### Linear inequalities between the products

`E`, `C`, `F`, `P`, `Q`, `G` are the products `e e`, `e f`, `f f`, `e g`, `f g`, `g g`, and `M = m G`. -/

/-- A small coefficient. -/
theorem sm {u v A : ℝ} (h1 : -A ≤ u) (h2 : u ≤ A) : -(A * |v|) ≤ u * v ∧ u * v ≤ A * |v| := by
  have : |u * v| ≤ A * |v| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨h1, h2⟩) (abs_nonneg v)
  exact abs_le.1 this

/-- The shape, with `S = s / r`, `η = h / r`, `ρ = r / (1 + s)`. The number `u` is the tilt of the view from above, and `W = a - u`. -/
structure Slopes (r h k s m a b S η ρ u : ℝ) : Prop where
  hS : r * S = s
  hη : r * η = h
  hρ : ρ * (1 + s) = r
  u0 : 0 ≤ u
  u1 : u ≤ 12 / 25
  ua : u ≤ a
  uk : r + k + u * (1 + s) ≤ 49 / 50
  uW : (a - u) * (1 + S / 2) ≤ 3 / 2 * (b * S) - 1 / 25

theorem exists_slopes (H : Shape r h k s p q m a b d) : ∃ S η ρ u, Slopes r h k s m a b S η ρ u := by
  have k0 := H.k0
  obtain ⟨r0, h0, h1, k1, rk, s0, s1, -, -, -, -, -, -, -, -, a0, ab, b0, b1, main⟩ := H
  have r0' : 0 < r := by linarith only [r0]
  have s0' : 0 < 1 + s := by linarith only [s0]
  obtain ⟨S, hS⟩ : ∃ S, r * S = s := ⟨s / r, by field_simp⟩
  obtain ⟨V, hV⟩ : ∃ V, V * (1 + s) = 49 / 50 - r - k := ⟨(49 / 50 - r - k) / (1 + s), by field_simp⟩
  have S0 : 1 / 25 ≤ S := by
    by_contra c
    linarith only [k0, rk, s0, r0', hS, mul_nonneg r0'.le (by linarith only [c] : 0 ≤ 1 / 25 - S)]
  have S1 : S ≤ 2 * s := by linarith [mul_nonneg (by linarith only [r0] : 0 ≤ r - 1 / 2) (by linarith only [S0] : 0 ≤ S)]
  have bS := mul_nonneg (by linarith only [b0] : 0 ≤ b - 1) (by linarith only [S0] : 0 ≤ S)
  have V0 : 0 ≤ V := by
    by_contra c
    linarith only [rk, hV, mul_pos (by linarith only [c] : 0 < -V) s0']
  have V1 : V ≤ 12 / 25 := by linarith only [k0, r0, hV, mul_nonneg V0 (by linarith only [s0] : 0 ≤ s)]
  have key : a * (1 + s) + r + k - 47 / 50 ≤ 3 / 2 * (b * S) := by
    refine le_of_mul_le_mul_left (main.trans_eq ?_) r0'
    rw [← hS]; ring
  refine ⟨S, h / r, r / (1 + s), min a V, hS, by field_simp, by field_simp, le_min a0 V0, (min_le_right _ _).trans V1, min_le_left _ _, ?_, ?_⟩
  · linarith only [hV, mul_nonneg (sub_nonneg.2 (min_le_right a V)) s0'.le]
  · rcases le_total a V with c | c
    · rw [min_eq_left c]; linarith only [k0, rk, r0', S0, bS]
    · rw [min_eq_right c]; linarith only [hV, key, mul_nonneg (sub_nonneg.2 c) (by linarith only [S1] : 0 ≤ s - S / 2)]

/-- Bounds for the slopes. -/
theorem Slopes.bounds {S η ρ u : ℝ} (H : Shape r h k s p q m a b d) (T : Slopes r h k s m a b S η ρ u) :
    2 / 45 ≤ S ∧ S ≤ 2 / 5 ∧ -(1 / 2) ≤ η ∧ η ≤ 1 / 2 ∧ S + η ≤ 9 / 10 ∧ S - η ≤ 9 / 10 ∧ 0 < ρ ∧ ρ ≤ 9 / 10 ∧ ρ + u ≤ 943 / 1000 ∧ a - u ≤ 5 / 4 := by
  obtain ⟨r0, h0, h1, k1, rk, s0, s1, -, -, -, -, -, -, -, -, a0, ab, b0, b1, -⟩ := H
  obtain ⟨hS, hη, hρ, u0, u1, ua, uk, uW⟩ := T
  have r0' : 0 < r := by linarith only [r0]
  have le : ∀ {v w : ℝ}, r * v ≤ r * w → v ≤ w := fun h => le_of_mul_le_mul_left h r0'
  have S0 : 2 / 45 ≤ S := le (by linarith only [h0, h1, rk, s0, hS])
  have S1 : S ≤ 2 / 5 := le (by linarith only [r0, s1, hS])
  have s0' : 0 < 1 + s := by linarith only [s0]
  have ρ0 : 0 < ρ := by by_contra c; linarith only [hρ, r0', mul_nonneg (by linarith only [c] : 0 ≤ -ρ) s0'.le]
  refine ⟨S0, S1, le (by linarith only [r0, h0, k1, hη]), le (by linarith only [r0, h1, k1, hη]),
    le (by linarith only [r0, h1, k1, s1, hS, hη]), le (by linarith only [r0, h0, k1, s1, hS, hη]), ρ0, ?_, ?_, ?_⟩
  · linarith only [h0, h1, rk, hρ, mul_nonneg ρ0.le (by linarith only [s0] : 0 ≤ s)]
  · refine le_of_mul_le_mul_right ?_ s0'
    linarith only [h0, h1, rk, s0, hρ, uk, r0']
  · refine le_of_mul_le_mul_right (?_ : _ * (1 + S / 2) ≤ _) (by linarith only [S0])
    linarith [mul_nonneg (by linarith only [b1] : 0 ≤ 5 / 2 - b) (by linarith only [S0] : 0 ≤ S)]

variable {S η ρ u E C F P Q G M X Y Z μ α δ : ℝ}

/-- The view `g`. -/
theorem bound_PQ (p0 : -(1 / 200) ≤ p) (p1 : p ≤ 1 / 200) (q0 : -(1 / 200) ≤ q) (q1 : q ≤ 1 / 200) (h : |P| + |Q| ≤ p * P + q * Q + M) : |P| + |Q| ≤ 10051 / 10000 * M := by
  have := sm (v := P) p0 p1
  have := sm (v := Q) q0 q1
  linarith [abs_nonneg P, abs_nonneg Q]

/-- Two views `g + x e`, `g - x e` with `x = 1/15`, or the same with `f` instead of `e`. -/
theorem bound_EC (p0 : -(1 / 200) ≤ p) (p1 : p ≤ 1 / 200) (q0 : -(1 / 200) ≤ q) (q1 : q ≤ 1 / 200) (h : |P| + |Q| ≤ 10051 / 10000 * M) (Z : ℝ)
    (h1 : |P + E / 15| + |Q + C / 15| ≤ p * (P + E / 15) + q * (Q + C / 15) + (M + Z)) (h2 : |P - E / 15| + |Q - C / 15| ≤ p * (P - E / 15) + q * (Q - C / 15) + (M - Z)) :
    |E| + |C| ≤ 151 / 10 * M := by
  have := sm (v := P) p0 p1
  have := sm (v := Q) q0 q1
  have a1 : 2 / 15 * |E| ≤ |P + E / 15| + |P - E / 15| := by
    have := abs_sub (P + E / 15) (P - E / 15)
    rwa [show P + E / 15 - (P - E / 15) = 2 / 15 * E by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 15)] at this
  have a2 : 2 / 15 * |C| ≤ |Q + C / 15| + |Q - C / 15| := by
    have := abs_sub (Q + C / 15) (Q - C / 15)
    rwa [show Q + C / 15 - (Q - C / 15) = 2 / 15 * C by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 15)] at this
  linarith [abs_nonneg P, abs_nonneg Q]

/-- In the ring view, `4` is lower than `0`, and `3` is lower than `2`. -/
theorem ring_low (H : Shape r h k s p q m a b d) (M0 : 0 < m * G) (h1 : |P| + |Q| ≤ 10051 / 10000 * (m * G)) (h2 : |E| + |C| ≤ 151 / 10 * (m * G)) (h3 : |C| + |F| ≤ 151 / 10 * (m * G))
    (hX : X = -(4 / 5) * E + C - 1 / 25 * P) (hY : Y = -(4 / 5) * C + F - 1 / 25 * Q) (hZ : Z = -(4 / 5) * P + Q - 1 / 25 * G) :
    r * X - h * Y + (1 + s) * Z < (1 + p) * X + q * Y + m * Z ∧ -(r * X) + h * Y + (1 - s) * Z < (-1 + p) * X + q * Y + m * Z := by
  obtain ⟨r0, h0, h1', k1, rk, s0, s1, p0, p1, q0, q1, m0, m1, -⟩ := H
  have G1 : 1000 * (m * G) ≤ G := by
    have G0 : 0 < G := pos_of_mul_pos_right M0 m0.le
    linarith only [mul_nonneg (by linarith only [m1] : 0 ≤ 1 / 1000 - m) G0.le]
  generalize m * G = M at *
  have aE := abs_le.1 (le_refl |E|)
  have aC := abs_le.1 (le_refl |C|)
  have aF := abs_le.1 (le_refl |F|)
  have aP := abs_le.1 (le_refl |P|)
  have aQ := abs_le.1 (le_refl |Q|)
  have nE := abs_nonneg E
  have nC := abs_nonneg C
  have nF := abs_nonneg F
  have nP := abs_nonneg P
  have nQ := abs_nonneg Q
  have bX : |X| ≤ 152 / 10 * M := abs_le.2 ⟨by linarith only [hX, M0, h1, h2, aE, aC, aP, aQ],
    by linarith only [hX, M0, h1, h2, aE, aC, aP, aQ]⟩
  have bY : |Y| ≤ 152 / 10 * M := abs_le.2 ⟨by linarith only [hY, M0, h1, h3, aC, aF, aP, aQ],
    by linarith only [hY, M0, h1, h3, aC, aF, aP, aQ]⟩
  have bZ : Z ≤ -(38 * M) := by linarith only [hZ, M0, h1, G1, aP, aQ]
  have x1 := sm (v := X) (by linarith only [r0, p1] : -(101 / 200) ≤ r - 1 - p) (by linarith only [h0, h1', rk, p0, m0, m1])
  have x2 := sm (v := X) (by linarith only [h0, h1', rk, p1, m0, m1] : -(101 / 200) ≤ 1 - p - r) (by linarith only [r0, p0])
  have y1 := sm (v := Y) (by linarith only [h0, k1, q0] : -(51 / 200) ≤ h + q) (by linarith only [h1', k1, q1])
  have y2 := sm (v := Y) (by linarith only [h0, k1, q1] : -(51 / 200) ≤ h - q) (by linarith only [h1', k1, q0])
  have z1 := mul_nonneg (by linarith only [s0, m0, m1] : 0 ≤ 1 + s - m - 79 / 100) (by linarith only [hZ, M0, h1, G1, aP, aQ] : 0 ≤ -Z)
  have z2 := mul_nonneg (by linarith only [s1, m0, m1] : 0 ≤ 1 - s - m - 79 / 100) (by linarith only [hZ, M0, h1, G1, aP, aQ] : 0 ≤ -Z)
  constructor <;> linarith

/-- The view `e + δ f`: an upper bound for `C`. -/
theorem stage1 (H : Shape r h k s p q m a b d) (E0 : 0 ≤ E) (F0 : 0 ≤ F) (hC : |C| ≤ (E + F) / 2) (hM : 0 < M) (h1 : |P| + |Q| ≤ 10051 / 10000 * M)
    (δ0 : -(9 / 10) ≤ δ) (δ1 : δ ≤ 9 / 10) (h : (2 - d * b) * (C + δ * F) ≤ d * (a * (E + δ * C) - (P + δ * Q))) :
    C + δ * F ≤ (a * E + a / 2 * F + M) / 250 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, d0, d1, a0, ab, b0, b1, -⟩ := H
  have := sm (v := C) δ0 δ1
  have := sm (v := Q) δ0 δ1
  have := abs_le.1 (le_refl |P|)
  have aE := mul_nonneg a0 E0
  have aF := mul_nonneg a0 F0
  have nQ := abs_nonneg Q
  have w1 : a * (E + δ * C) ≤ a * (29 / 20 * E + 9 / 20 * F) := mul_le_mul_of_nonneg_left (by linarith) a0
  have w2 := mul_nonneg d0.le (by linarith : 0 ≤ a * (29 / 20 * E + 9 / 20 * F) + 10051 / 10000 * M - (a * (E + δ * C) - (P + δ * Q)))
  have w3 := mul_nonneg (by linarith only [d1] : 0 ≤ 1 / 200 - d)
    (by linarith only [hM, aE, aF] : 0 ≤ a * (29 / 20 * E + 9 / 20 * F) + 10051 / 10000 * M)
  have db : d * b ≤ 1 / 80 := by
    linarith only [b1, mul_nonneg (by linarith only [d1] : 0 ≤ 1 / 200 - d) (by linarith only [d0, d1, b0] : 0 ≤ b)]
  by_contra c
  have pos : 0 < C + δ * F := by linarith only [hM, aE, aF, c]
  linarith only [hM, h, aF, w2, w3, c, pos, mul_nonneg (by linarith only [db] : 0 ≤ 1 / 80 - d * b) pos.le]

/-- The ring view: `F` is not much smaller than `4/5 E`. -/
theorem stage2 (H : Shape r h k s p q m a b d) (E0 : 0 ≤ E) (F0 : 0 ≤ F) (hC : |C| ≤ (E + F) / 2) (hM : 0 < m * G) (h1 : |P| + |Q| ≤ 10051 / 10000 * (m * G))
    (h : 0 ≤ (1 + p - d * a) * (-(4 / 5) * E + C - 1 / 25 * P) + (1 + q - d * b) * (-(4 / 5) * C + F - 1 / 25 * Q) + (m + d) * (-(4 / 5) * P + Q - 1 / 25 * G)) :
    389 / 500 * E ≤ 203 / 200 * F + 1 / 5 * C + 13 / 2000 * (m * G) := by
  obtain ⟨-, -, -, -, -, -, -, p0, p1, q0, q1, m0, m1, d0, d1, a0, ab, b0, b1, -⟩ := H
  have dG : 0 ≤ d * G := mul_nonneg d0.le (pos_of_mul_pos_right hM m0.le).le
  have da := mul_nonneg d0.le a0
  have da' : d * a ≤ a / 200 := by linarith only [mul_nonneg (by linarith only [d1] : 0 ≤ 1 / 200 - d) a0]
  have db := mul_nonneg d0.le (by linarith only [m0, m1, b0] : 0 ≤ b)
  have db' : d * b ≤ b / 200 := by
    linarith only [mul_nonneg (by linarith only [d1] : 0 ≤ 1 / 200 - d) (by linarith only [m0, m1, b0] : 0 ≤ b)]
  generalize d * a = x at *
  generalize d * b = y at *
  have c1 := sm (v := C) (by linarith only [p0, q1, m0, m1, ab, b1, da', db] : -(19 / 1000) ≤ p - x - 4 / 5 * (q - y))
    (by linarith only [p1, q0, b1, da, db'])
  have c2 := mul_nonneg (by linarith only [p0, ab, b1, da'] : 0 ≤ p - x + 29 / 2000) E0
  have c3 := mul_nonneg (by linarith only [q1, db] : 0 ≤ 1 / 200 - (q - y)) F0
  have c4 := sm (v := P) (by linarith only [p0, m0, m1, ab, b1, da'] : -(201 / 200) ≤ 1 + p - x) (by linarith only [p1, da])
  have c5 := sm (v := Q) (by linarith only [q0, m0, m1, b1, db'] : -(201 / 200) ≤ 1 + q - y) (by linarith only [q1, db])
  have c6 := sm (v := P) (by linarith only [m0, m1, d0] : -(6 / 1000) ≤ m + d) (by linarith only [m1, d1])
  have c7 := sm (v := Q) (by linarith only [m0, m1, d0] : -(6 / 1000) ≤ m + d) (by linarith only [m1, d1])
  have nP := abs_nonneg P
  have nQ := abs_nonneg Q
  linarith

/-- The views `g - u e` and `e - α f + μ g`. -/
theorem stage3 (H : Shape r h k s p q m a b d) (E0 : 0 ≤ E) (hC : |C| ≤ (E + F) / 2) (hM : 0 < M) (h1 : |P| + |Q| ≤ 10051 / 10000 * M) (u0 : 0 ≤ u) (u1 : u ≤ 12 / 25)
    (α0 : -(9 / 10) ≤ α) (α1 : α ≤ 9 / 10) (μ0 : 0 ≤ μ) (μ1 : μ ≤ 1 / 1000) (h3 : |P - u * E| + |Q - u * C| ≤ p * (P - u * E) + q * (Q - u * C) + (M - u * (m * P)))
    (h5 : 0 ≤ a * (E - α * C + μ * P) + b * (C - α * F + μ * Q) - (P - α * Q + 99 / 100 * M)) :
    0 ≤ (a - u) * E + (b - α * (a - u)) * C - α * b * F + 1 / 250 * E + 3 / 2500 * F + 91 / 5000 * M := by
  obtain ⟨-, -, -, -, -, -, -, p0, p1, q0, q1, m0, m1, d0, d1, a0, ab, b0, b1, -⟩ := H
  have nP := abs_nonneg P
  have nQ := abs_nonneg Q
  have nC := abs_nonneg C
  have k1 := (abs_le.1 (le_refl |P - u * E|)).1
  have k2 := sm (v := Q - u * C) (by linarith only [α0] : -1 ≤ α) (by linarith only [α1])
  have um := mul_nonneg u0 (by linarith only [m1] : 0 ≤ 1 / 1000 - m)
  have um' := mul_nonneg u0 m0.le
  have k3 := sm (v := P) (by linarith only [m0, m1, um'] : -(1 / 2000) ≤ u * m) (by linarith only [u1, m0, m1, um])
  have k4 := sm (v := P) p0 p1
  have k5 := sm (v := Q) q0 q1
  have up := mul_nonneg u0 (by linarith only [p1] : 0 ≤ 1 / 200 - p)
  have up' := mul_nonneg u0 (by linarith only [p0] : 0 ≤ 1 / 200 + p)
  have uq := mul_nonneg u0 (by linarith only [q1] : 0 ≤ 1 / 200 - q)
  have uq' := mul_nonneg u0 (by linarith only [q0] : 0 ≤ 1 / 200 + q)
  have k6 := mul_nonneg (by linarith only [u1, up'] : 0 ≤ 3 / 1250 + u * p) E0
  have k7 := sm (v := C) (by linarith only [u1, uq'] : -(3 / 1250) ≤ u * q) (by linarith only [u1, uq])
  have ma := mul_nonneg (by linarith only [μ1] : 0 ≤ 1 / 1000 - μ) a0
  have ma' := mul_nonneg μ0 a0
  have mb := mul_nonneg (by linarith only [μ1] : 0 ≤ 1 / 1000 - μ) (by linarith only [m0, m1, b0] : 0 ≤ b)
  have mb' := mul_nonneg μ0 (by linarith only [m0, m1, b0] : 0 ≤ b)
  have k8 := sm (v := P) (by linarith only [m0, m1, ma'] : -(1 / 400) ≤ μ * a) (by linarith only [m0, m1, ab, b1, ma])
  have k9 := sm (v := Q) (by linarith only [m0, m1, mb'] : -(1 / 400) ≤ μ * b) (by linarith only [b1, mb])
  linarith only [E0, hC, hM, h1, h3, h5, nQ, k1, k2, k3, k4, k5, k6, k7, k8, k9]

/-- The views `e - α f + μ g` and `e - α f - μ g`. -/
theorem stage5 (H : Shape r h k s p q m a b d) (hM : 0 < M) (h1 : |P| + |Q| ≤ 10051 / 10000 * M) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ 9 / 10) (hρ : ρ * (1 + s) = r)
    (μ0 : 0 ≤ μ) (μ1 : μ ≤ 1 / 1000)
    (h5 : 0 ≤ a * (E - α * C + μ * P) + b * (C - α * F + μ * Q) - (P - α * Q + 99 / 100 * M)) (h6 : 0 ≤ r * (E - α * C - μ * P) + (1 + s) * (P - α * Q - 99 / 100 * M)) :
    1976 / 1000 * M ≤ (a + ρ) * E + (b - α * (a + ρ)) * C - α * b * F := by
  obtain ⟨-, -, -, -, -, s0, s1, p0, p1, q0, q1, m0, m1, d0, d1, a0, ab, b0, b1, -⟩ := H
  have h6' : 0 ≤ ρ * (E - α * C - μ * P) + (P - α * Q - 99 / 100 * M) := by
    refine nonneg_of_mul_nonneg_right (?_ : 0 ≤ (1 + s) * _) (by linarith only [s0, m0, m1])
    rw [← hρ] at h6
    linarith only [h6]
  have nP := abs_nonneg P
  have nQ := abs_nonneg Q
  have ma := mul_nonneg (by linarith only [μ1] : 0 ≤ 1 / 1000 - μ) a0
  have ma' := mul_nonneg μ0 a0
  have mb := mul_nonneg (by linarith only [μ1] : 0 ≤ 1 / 1000 - μ) (by linarith only [m0, m1, b0] : 0 ≤ b)
  have mb' := mul_nonneg μ0 (by linarith only [m0, m1, b0] : 0 ≤ b)
  have mr := mul_nonneg (by linarith only [μ1] : 0 ≤ 1 / 1000 - μ) ρ0.le
  have mr' := mul_nonneg μ0 ρ0.le
  have k8 := sm (v := P) (by linarith only [m0, m1, ma'] : -(1 / 400) ≤ μ * a) (by linarith only [m0, m1, ab, b1, ma])
  have k9 := sm (v := Q) (by linarith only [m0, m1, mb'] : -(1 / 400) ≤ μ * b) (by linarith only [b1, mb])
  have k10 := sm (v := P) (by linarith only [m0, m1, mr'] : -(9 / 10000) ≤ μ * ρ) (by linarith only [ρ1, mr])
  linarith only [hM, h1, h5, h6', nQ, k8, k9, k10]

/-- The coefficient of `C` is positive. -/
theorem coef_pos (H : Shape r h k s p q m a b d) (T : Slopes r h k s m a b S η ρ u) (μ0 : 0 ≤ μ) (hα : α = S + η - μ) : 0 < b - α * (a + ρ) := by
  obtain ⟨S0, S1, η0, η1, z1, z2, ρ0, ρ1, ρu, W1⟩ := T.bounds H
  obtain ⟨r0, h0, h1, k1, rk, s0, s1, -, -, -, -, -, -, -, -, a0, ab, b0, b1, -⟩ := H
  obtain ⟨hS, hη, hρ, -⟩ := T
  have w := mul_nonneg (by linarith only [μ0, S1, η1] : 0 ≤ μ + (9 / 10 - (S + η))) (by linarith only [ρ0, a0] : 0 ≤ a + ρ)
  rcases le_total ρ (7 / 10) with c | c
  · rw [hα]; linarith only [ρ0, ab, b0, w, c]
  · have r1 : 7 / 10 ≤ r := by linarith only [hρ, c, mul_nonneg ρ0.le (by linarith only [ρ0, ρ1, s0] : 0 ≤ s)]
    have : S + η ≤ 3 / 5 := by
      refine le_of_mul_le_mul_left (?_ : r * _ ≤ r * _) (by linarith only [ρ0, ρ1, r1])
      linarith only [ρ0, ρ1, h1, rk, s1, hS, hη, r1]
    have w := mul_nonneg (by linarith only [μ0, this] : 0 ≤ μ + (3 / 5 - (S + η))) (by linarith only [ρ0, a0] : 0 ≤ a + ρ)
    rw [hα]; linarith only [ρ0, ρ1, ab, b0, w]

/-- A lower bound for `E`. -/
theorem lower_E (H : Shape r h k s p q m a b d) (T : Slopes r h k s m a b S η ρ u) (E0 : 0 ≤ E) (F0 : 0 ≤ F) (hM : 0 < M) (μ0 : 0 ≤ μ) (μ1 : μ ≤ 1 / 1000)
    (hα : α = S + η - μ) (hδ : δ = S - η) (h1 : C + δ * F ≤ (a * E + a / 2 * F + M) / 250)
    (h5 : 1976 / 1000 * M ≤ (a + ρ) * E + (b - α * (a + ρ)) * C - α * b * F) : M ≤ ((a - u) / (49 / 25) + 1 / 2) * E := by
  have D0 := coef_pos H T μ0 hα
  obtain ⟨S0, S1, η0, η1, z1, z2, ρ0, ρ1, ρu, W1⟩ := T.bounds H
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a0, ab, b0, b1, -⟩ := H
  obtain ⟨-, -, -, u0, u1, ua, -, -⟩ := T
  obtain ⟨N, hN⟩ : ∃ N, N = a + ρ := ⟨_, rfl⟩
  rw [← hN] at D0 h5
  have N0 : 0 < N := by linarith only [ρ0, a0, hN]
  have N1 : N ≤ 14 / 5 := by linarith only [ρ0, ρ1, ρu, W1, hN]
  have N2 : N ≤ b + 3 / 10 := by linarith only [ρ1, ab, hN]
  have D1 : b - α * N ≤ 39 / 10 := by
    have := mul_nonneg (by linarith only [μ1, hα, S0, η0, ρ0, ρ1] : 0 ≤ α + 501 / 1000) N0.le
    linarith only [ρ0, ρ1, ρu, W1, b1, hN, this]
  have w1 := mul_le_mul_of_nonneg_left h1 D0.le
  -- the coefficient of `F`
  have cF : 0 ≤ α * b + δ * (b - α * N) - (b - α * N) * (a / 500) := by
    have e1 : α * b + δ * (b - α * N) = 2 * (b * S) - μ * b - (S ^ 2 - η ^ 2 - μ * δ) * N := by rw [hα, hδ]; ring
    have v1 := mul_nonneg (mul_nonneg (by linarith only [S0, ρ0, ρ1] : 0 ≤ S) (by linarith only [S1] : 0 ≤ 2 / 5 - S)) N0.le
    have v2 := mul_nonneg (sq_nonneg η) N0.le
    have v3 := mul_nonneg (by linarith only [S0, ρ0, ρ1] : 0 ≤ S) (by linarith only [ρ1, ab, hN] : 0 ≤ b + 3 / 10 - N)
    have v4 := mul_nonneg (by linarith only [S0, ρ0, ρ1] : 0 ≤ S) (by linarith only [b0] : 0 ≤ b - 1)
    have v5 := mul_nonneg (by linarith only [μ1] : 0 ≤ 1 / 1000 - μ) (by linarith only [ρ0, ρ1, a0, ab] : 0 ≤ b)
    have v6 := (mul_bd (by linarith only [μ0, ρ0, ρ1] : -(1 / 1000) ≤ μ) μ1 (by linarith only [hδ, S0, η1, ρ0, ρ1] : -(9 / 10) ≤ δ)
      (by linarith only [hδ, S1, η0])).1
    have v7 := mul_nonneg (by linarith only [v6] : 0 ≤ μ * δ + 1 / 1000 * (9 / 10)) N0.le
    have v8 := mul_nonneg (by linarith only [D1] : 0 ≤ 39 / 10 - (b - α * N)) a0
    rw [e1]
    linarith only [S0, ρ0, ρ1, ρu, W1, b1, hN, v1, v2, v3, v4, v5, v7, v8]
  have w2 := mul_nonneg cF F0
  have w3 := mul_nonneg (by linarith only [D1] : 0 ≤ 39 / 10 - (b - α * N)) (add_nonneg (mul_nonneg a0 E0) hM.le)
  have w4 := mul_nonneg (by linarith only [ab, b1] : 0 ≤ 19 / 10 - a) E0
  have w5 := mul_nonneg (by linarith only [ρu, hN] : 0 ≤ (a - u) + 943 / 1000 - N) E0
  linarith only [E0, hM, h5, w1, w2, w3, w4, w5]

/-- The inequality between the parameters. -/
theorem final_poly {W : ℝ} (S0 : 2 / 45 ≤ S) (S1 : S ≤ 2 / 5) (η0 : -(1 / 2) ≤ η) (η1 : η ≤ 1 / 2) (b0 : 1 ≤ b) (b1 : b ≤ 5 / 2) (W0 : 0 ≤ W)
    (hW : W * (1 + S / 2) ≤ 3 / 2 * (b * S) - 1 / 25) :
    (5079 / 5000 - 1 / 5 * (S - η)) * (10287 / 10000 * W + 257 / 10000) < 96 / 125 * (2 * (b * S) - (S ^ 2 - η ^ 2 + 73 / 10000) * W - 68 / 10000) := by
  have a1 := mul_nonneg W0 (sq_nonneg (η - 67 / 500))
  have a2 := mul_nonneg W0 (mul_nonneg (by linarith only [S0] : 0 ≤ S) (by linarith only [S1] : 0 ≤ 2 / 5 - S))
  have a3 := mul_nonneg W0 (by linarith only [η0] : 0 ≤ 1 / 2 + η)
  have a4 := mul_nonneg W0 (by linarith only [S0] : 0 ≤ S)
  have x0 : S ≤ b * S := by linarith only [mul_nonneg (by linarith only [b0] : 0 ≤ b - 1) (by linarith only [S0] : 0 ≤ S)]
  have x1 : b * S ≤ 5 / 2 * S := by linarith only [mul_nonneg (by linarith only [b1] : 0 ≤ 5 / 2 - b) (by linarith only [S0] : 0 ≤ S)]
  generalize b * S = x at *
  have key : W * (10648 / 10000 + 203 / 2000 * S) < 192 / 125 * x - 17 / 500 := by
    refine lt_of_mul_lt_mul_right ?_ (by linarith only [S0] : 0 ≤ 1 + S / 2)
    have := mul_le_mul_of_nonneg_right hW (by linarith only [S0] : 0 ≤ 10648 / 10000 + 203 / 2000 * S)
    linarith only [S0, x0, this, sq_nonneg (x - 3 / 20), mul_nonneg (by linarith only [x1] : 0 ≤ 5 / 2 * S - x) (by linarith only [S0,
      x0] : 0 ≤ x - 2 / 45)]
  linarith

/-- The inequalities contradict each other. -/
theorem contradiction (H : Shape r h k s p q m a b d) (T : Slopes r h k s m a b S η ρ u) (E0 : 0 < E) (F0 : 0 ≤ F) (hM : 0 < M) (μ0 : 0 ≤ μ) (μ1 : μ ≤ 1 / 1000)
    (hα : α = S + η - μ) (hδ : δ = S - η) (h1 : C + δ * F ≤ (a * E + a / 2 * F + M) / 250)
    (h2 : 389 / 500 * E ≤ 203 / 200 * F + 1 / 5 * C + 13 / 2000 * M)
    (h3 : 0 ≤ (a - u) * E + (b - α * (a - u)) * C - α * b * F + 1 / 250 * E + 3 / 2500 * F + 91 / 5000 * M)
    (h5 : 1976 / 1000 * M ≤ (a + ρ) * E + (b - α * (a + ρ)) * C - α * b * F) : False := by
  have hE := lower_E H T E0.le F0 hM μ0 μ1 hα hδ h1 h5
  obtain ⟨S0, S1, η0, η1, z1, z2, ρ0, ρ1, ρu, W1⟩ := T.bounds H
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a0, ab, b0, b1, -⟩ := H
  obtain ⟨-, -, -, u0, u1, ua, -, uW⟩ := T
  have poly := final_poly S0 S1 η0 η1 b0 b1 (sub_nonneg.2 ua) uW
  generalize hW : a - u = W at *
  have W0 : 0 ≤ W := by linarith only [ua, hW]
  have D0 : 0 ≤ b - α * W := by linarith only [ρ0, ρ1, ab, b0, u0, hW, mul_nonneg (by linarith only [μ0, hα, S1, η1] : 0 ≤ 9 / 10 - α) W0]
  have D1 : b - α * W ≤ 16 / 5 := by
    linarith only [ρ0, ρ1, b1, W1, mul_nonneg (by linarith only [μ1, hα, S0, η0, ρ0, ρ1] : 0 ≤ α + 501 / 1000) W0]
  have w1 := mul_le_mul_of_nonneg_left h1 D0
  have aE := mul_nonneg a0 E0.le
  have aF := mul_nonneg a0 F0
  have w2 := mul_nonneg (by linarith only [D1] : 0 ≤ 16 / 5 - (b - α * W)) (by linarith only [hM, aE, aF] : 0 ≤ a * E + a / 2 * F + M)
  have w3 := mul_nonneg (by linarith only [u1, hW] : 0 ≤ W + 12 / 25 - a) E0.le
  have w4 := mul_nonneg (by linarith only [u1, hW] : 0 ≤ W + 12 / 25 - a) F0
  have w5 := mul_nonneg W0 F0
  have w6 := mul_nonneg W0 E0.le
  have cF : 2 * (b * S) - (S ^ 2 - η ^ 2 + 73 / 10000) * W - 68 / 10000 ≤ α * b + δ * (b - α * W) - 3 / 2500 - (W + 12 / 25) * (4 / 625) := by
    have e1 : α * b + δ * (b - α * W) = 2 * (b * S) - μ * b - (S ^ 2 - η ^ 2 - μ * δ) * W := by rw [hα, hδ]; ring
    have v5 := mul_nonneg (by linarith only [μ1] : 0 ≤ 1 / 1000 - μ) (by linarith only [ρ0, ρ1, b0] : 0 ≤ b)
    have v6 := (mul_bd (by linarith only [μ0, ρ0, ρ1] : -(1 / 1000) ≤ μ) μ1 (by linarith only [hδ, S0, η1, ρ0, ρ1] : -(9 / 10) ≤ δ)
      (by linarith only [hδ, S1, η0])).1
    have v7 := mul_nonneg (by linarith only [v6] : 0 ≤ μ * δ + 1 / 1000 * (9 / 10)) W0
    rw [e1]
    linarith only [ρ0, ρ1, b1, v5, v7]
  have cF' := mul_le_mul_of_nonneg_right cF F0
  have pos : 0 < 5079 / 5000 - 1 / 5 * (S - η) := by linarith only [S1, η0, ρ0, ρ1]
  generalize 2 * (b * S) - (S ^ 2 - η ^ 2 + 73 / 10000) * W - 68 / 10000 = c at *
  have I : c * F ≤ (10287 / 10000 * W + 257 / 10000) * E := by linarith
  have II : 96 / 125 * E ≤ (5079 / 5000 - 1 / 5 * (S - η)) * F := by
    rw [hδ] at h1
    have := mul_nonneg (by linarith only [ab, b1] : 0 ≤ 19 / 10 - a) E0.le
    have := mul_nonneg (by linarith only [ab, b1] : 0 ≤ 19 / 10 - a) F0
    have := mul_nonneg (by linarith only [W1] : 0 ≤ 5 / 4 - W) E0.le
    linarith
  have c0 : 0 ≤ c := by
    have := mul_pos pos (by linarith only [ρ0, ρ1, ua, hW] : 0 < 10287 / 10000 * W + 257 / 10000)
    linarith only [poly, this]
  have k1 := mul_le_mul_of_nonneg_left I pos.le
  have k2 := mul_le_mul_of_nonneg_left II c0
  have k3 := mul_lt_mul_of_pos_right poly E0
  linarith only [k1, k2, k3]

/-! ### The inequalities that follow if the solid is not locally Rupert -/

theorem height {w : ℝ³} {t : ℝ} (hX : ⟪w, e⟫ = X) (hY : ⟪w, f⟫ = Y) (hZ : ⟪w, g⟫ = Z) (j : Fin 7) :
    ⟪tiltedRoof e f g r h t p q m a b d j, w⟫ = TiltedRoof.val r h t p q m a b d X Y Z j := by
  rw [real_inner_comm]; exact inner_tiltedRoof hX hY hZ j

theorem view_e (x y z : ℝ) : ⟪x • e + y • f + z • g, e⟫ = x * ⟪e, e⟫ + y * ⟪e, f⟫ + z * ⟪e, g⟫ := by
  simp only [inner_add_left, real_inner_smul_left, real_inner_comm e f, real_inner_comm e g]

theorem view_f (x y z : ℝ) : ⟪x • e + y • f + z • g, f⟫ = x * ⟪e, f⟫ + y * ⟪f, f⟫ + z * ⟪f, g⟫ := by
  simp only [inner_add_left, real_inner_smul_left, real_inner_comm f g]

theorem view_g (x y z : ℝ) : ⟪x • e + y • f + z • g, g⟫ = x * ⟪e, g⟫ + y * ⟪f, g⟫ + z * ⟪g, g⟫ := by
  simp only [inner_add_left, real_inner_smul_left]

theorem down_rows (D : Dual e f g) (H : Shape r h k s p q m a b d) (hL : ¬ IsLocallyRupert (univ.image (tiltedRoof e f g r h (-s) p q m a b d))) (V : Down r k s x y)
    (hX : X = x * ⟪e, e⟫ + y * ⟪e, f⟫ + ⟪e, g⟫) (hY : Y = x * ⟪e, f⟫ + y * ⟪f, f⟫ + ⟪f, g⟫) (hZ : Z = x * ⟪e, g⟫ + y * ⟪f, g⟫ + ⟪g, g⟫) :
    |X| + |Y| ≤ p * X + q * Y + m * Z := by
  obtain ⟨y', hy, z', hz, t, ht, e1⟩ := cross_down (e := e) (f := f) (g := g) H V
  have A := front_above (injective D H) hL (r := ![5, 2, 6, 0]) (by decide) (outline_down D H V) hy hz ht e1
  have K := height (r := r) (h := h) (t := -s) (p := p) (q := q) (m := m) (a := a) (b := b) (d := d) (view_e (e := e) (f := f) (g := g) x y 1) (view_f x y 1) (view_g x y 1)
  simp only [one_mul, ← hX, ← hY, ← hZ] at K
  simp only [K, max_le_iff, le_min_iff, TiltedRoof.val, Matrix.cons_val] at A
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := A
  rcases abs_cases X with ⟨c1, -⟩ | ⟨c1, -⟩ <;> rcases abs_cases Y with ⟨c2, -⟩ | ⟨c2, -⟩ <;> rw [c1, c2] <;> linarith

/-- An affine function that is not negative next to `0` is not negative at `0`. -/
theorem lim {A B : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ A + ε * B) : 0 ≤ A := by
  have c : Tendsto (fun ε : ℝ => A + ε * B) (𝓝[>] 0) (𝓝 (A + 0 * B)) :=
    ((by fun_prop : Continuous fun ε : ℝ => A + ε * B).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_mul, add_zero] at c
  refine ge_of_tendsto c ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε using h ε hε.1 hε.2

theorem side_rows (D : Dual e f g) (H : Shape r h k s p q m a b d) (hL : ¬ IsLocallyRupert (univ.image (tiltedRoof e f g r h (-s) p q m a b d))) (V : Side r h s m y z)
    (hX : X = ⟪e, e⟫ + y * ⟪e, f⟫ + z * ⟪e, g⟫) (hY : Y = ⟪e, f⟫ + y * ⟪f, f⟫ + z * ⟪f, g⟫) (hZ : Z = ⟪e, g⟫ + y * ⟪f, g⟫ + z * ⟪g, g⟫) :
    0 ≤ d * (a * X + b * Y - Z) - 2 * Y ∧ 0 ≤ d * (a * X + b * Y - Z) ∧ 0 ≤ r * X - h * Y + (1 + s) * Z - Y ∧ 0 ≤ r * X - h * Y + (1 + s) * Z + Y := by
  obtain ⟨y', hy, z', hz, t, ht, e1⟩ := cross_side (e := e) (f := f) (g := g) H V
  have A := front_above (injective D H) hL (r := ![5, 4, 6, 1]) (by decide) (outline_side D H V) hy hz ht e1
  have K := height (r := r) (h := h) (t := -s) (p := p) (q := q) (m := m) (a := a) (b := b) (d := d) (view_e (e := e) (f := f) (g := g) 1 y z) (view_f 1 y z) (view_g 1 y z)
  simp only [one_mul, ← hX, ← hY, ← hZ] at K
  simp only [K, max_le_iff, le_min_iff, TiltedRoof.val, Matrix.cons_val] at A
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := A
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The same if `3` is on the outline. -/
theorem side_closed (D : Dual e f g) (H : Shape r h k s p q m a b d) (hL : ¬ IsLocallyRupert (univ.image (tiltedRoof e f g r h (-s) p q m a b d)))
    (y0 : -(9 / 10) ≤ y) (y1 : y ≤ 9 / 10) (z0 : -(99 / 100 * m) ≤ z) (z1 : z ≤ 99 / 100 * m) (l0 : -(s - r * z) ≤ h + r * y) (l1 : h + r * y ≤ s - r * z)
    (hX : X = ⟪e, e⟫ + y * ⟪e, f⟫ + z * ⟪e, g⟫) (hY : Y = ⟪e, f⟫ + y * ⟪f, f⟫ + z * ⟪f, g⟫) (hZ : Z = ⟪e, g⟫ + y * ⟪f, g⟫ + z * ⟪g, g⟫) :
    0 ≤ d * (a * X + b * Y - Z) - 2 * Y ∧ 0 ≤ d * (a * X + b * Y - Z) ∧ 0 ≤ r * X - h * Y + (1 + s) * Z - Y ∧ 0 ≤ r * X - h * Y + (1 + s) * Z + Y := by
  obtain ⟨c, hc⟩ : ∃ c, r * c = -h := ⟨-h / r, by have := H.r0; field_simp⟩
  have R : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → _ := fun ε h0 h1 => side_rows (y := y + ε * (c - y)) (z := z) D H hL (by
    obtain ⟨r0, h0', h1', k1, rk, s0, s1, -, -, -, -, m0, m1, -⟩ := H
    have c0 : -(9 / 10) ≤ c := le_of_mul_le_mul_left (by linarith only [hc, r0, h1', k1, m0, m1] : r * _ ≤ r * _)
      (by linarith only [r0] : 0 < r)
    have c1 : c ≤ 9 / 10 := le_of_mul_le_mul_left (by linarith only [hc, r0, h0', k1, m0, m1] : r * _ ≤ r * _)
      (by linarith only [r0, m0, m1] : 0 < r)
    have e1 : h + r * (y + ε * (c - y)) = (1 - ε) * (h + r * y) := by linear_combination ε * hc
    have rz := (mul_bd (by linarith only [r0, m0, m1] : -1 ≤ r) (by linarith only [h0', h1', rk, m0, m1]) z0 z1).2
    have v0 : 0 < s - r * z := by linarith only [s0, m0, m1, rz]
    have w1 := mul_nonneg (by linarith only [h1] : 0 ≤ 1 - ε) (by linarith only [l1] : 0 ≤ s - r * z - (h + r * y))
    have w2 := mul_nonneg (by linarith only [h1] : 0 ≤ 1 - ε) (by linarith only [l0] : 0 ≤ s - r * z + (h + r * y))
    have w3 := mul_pos h0 v0
    have w4 := mul_nonneg h0.le (by linarith only [c1] : 0 ≤ 9 / 10 - c)
    have w5 := mul_nonneg h0.le (by linarith only [c0] : 0 ≤ c + 9 / 10)
    have w6 := mul_nonneg (by linarith only [h1] : 0 ≤ 1 - ε) (by linarith only [y1] : 0 ≤ 9 / 10 - y)
    have w7 := mul_nonneg (by linarith only [h1] : 0 ≤ 1 - ε) (by linarith only [y0] : 0 ≤ y + 9 / 10)
    exact ⟨by linarith only [w5, w7], by linarith only [w4, w6], z0, z1, by rw [e1]; linarith only [w2, w3], by rw [e1]; linarith only [w1, w3]⟩) rfl rfl rfl
  subst hX hY hZ
  refine ⟨lim (B := (c - y) * (d * (a * ⟪e, f⟫ + b * ⟪f, f⟫ - ⟪f, g⟫) - 2 * ⟪f, f⟫)) fun ε h0 h1 => ?_, lim (B := (c - y) * (d * (a * ⟪e, f⟫ + b * ⟪f, f⟫ - ⟪f, g⟫))) fun ε h0 h1 => ?_,
    lim (B := (c - y) * (r * ⟪e, f⟫ - h * ⟪f, f⟫ + (1 + s) * ⟪f, g⟫ - ⟪f, f⟫)) fun ε h0 h1 => ?_, lim (B := (c - y) * (r * ⟪e, f⟫ - h * ⟪f, f⟫ + (1 + s) * ⟪f, g⟫ + ⟪f, f⟫)) fun ε h0 h1 => ?_⟩
  · linarith only [(R ε h0 h1).1]
  · linarith only [(R ε h0 h1).2.1]
  · linarith only [(R ε h0 h1).2.2.1]
  · linarith only [(R ε h0 h1).2.2.2]

/-- The ring view, with `twoSlopesOfAPentagonGiveAThird`. -/
theorem ring_row (D : Dual e f g) (H : Shape r h k s p q m a b d) (hL : ¬ IsLocallyRupert (univ.image (tiltedRoof e f g r h (-s) p q m a b d)))
    (hX : X = -(4 / 5) * ⟪e, e⟫ + ⟪e, f⟫ - 1 / 25 * ⟪e, g⟫) (hY : Y = -(4 / 5) * ⟪e, f⟫ + ⟪f, f⟫ - 1 / 25 * ⟪f, g⟫) (hZ : Z = -(4 / 5) * ⟪e, g⟫ + ⟪f, g⟫ - 1 / 25 * ⟪g, g⟫)
    (h4 : r * X - h * Y + (1 + s) * Z < (1 + p) * X + q * Y + m * Z) (h3 : -(r * X) + h * Y + (1 - s) * Z < (-1 + p) * X + q * Y + m * Z) :
    0 ≤ (1 + p - d * a) * X + (1 + q - d * b) * Y + (m + d) * Z := by
  have K := height (e := e) (f := f) (g := g) (r := r) (h := h) (t := -s) (p := p) (q := q) (m := m) (a := a) (b := b) (d := d) (X := X) (Y := Y) (Z := Z)
    ((view_e (-(4 / 5)) 1 (-(1 / 25))).trans (by rw [hX]; ring)) ((view_f (-(4 / 5)) 1 (-(1 / 25))).trans (by rw [hY]; ring)) ((view_g (-(4 / 5)) 1 (-(1 / 25))).trans (by rw [hZ]; ring))
  have A := (twoSlopesOfAPentagonGiveAThird 7 _ _ ![1, 0, 4, 3, 2] (by decide) (outline_ring D H) hL
    (by simp only [K, TiltedRoof.val, Matrix.cons_val]; linarith only [h4])
      (by simp only [K, TiltedRoof.val, Matrix.cons_val]; linarith only [h3])).1
  simp only [K, TiltedRoof.val, Matrix.cons_val] at A
  linarith only [A]

theorem down_small (H : Shape r h k s p q m a b d) (hxy : |x| + |y| ≤ 1 / 15) : Down r k s x y := by
  obtain ⟨r0, h0, h1, k1, rk, s0, s1, -⟩ := H
  have a1 := abs_le.1 (le_refl |x|)
  have a2 := abs_le.1 (le_refl |y|)
  have v : ∀ c : ℝ, c ≤ 1 / 15 → r + k + c * (1 + s) ≤ 49 / 50 := fun c hc => by
    linarith [mul_nonneg (by linarith only [hc] : 0 ≤ 1 / 15 - c) (by linarith : 0 ≤ 1 + s)]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, v _ ?_, v _ ?_, v _ ?_,
    v _ ?_⟩ <;> linarith only [hxy, a1, a2]

/-- The views `g`, `g ± e / 15`, `g ± f / 15`. -/
theorem above (D : Dual e f g) (H : Shape r h k s p q m a b d) (hL : ¬ IsLocallyRupert (univ.image (tiltedRoof e f g r h (-s) p q m a b d))) :
    |⟪e, g⟫| + |⟪f, g⟫| ≤ 10051 / 10000 * (m * ⟪g, g⟫) ∧ |⟪e, e⟫| + |⟪e, f⟫| ≤ 151 / 10 * (m * ⟪g, g⟫) ∧ |⟪e, f⟫| + |⟪f, f⟫| ≤ 151 / 10 * (m * ⟪g, g⟫) := by
  have t0 : ∀ x y : ℝ, |x| + |y| ≤ 1 / 15 → Down r k s x y := fun x y hxy => down_small H hxy
  have PQ := bound_PQ H.p0 H.p1 H.q0 H.q1 (down_rows (X := ⟪e, g⟫) (Y := ⟪f, g⟫) (Z := ⟪g, g⟫) D H hL (t0 0 0 (by norm_num)) (by ring) (by ring) (by ring))
  have EC := bound_EC H.p0 H.p1 H.q0 H.q1 PQ (m * (⟪e, g⟫ / 15)) ((down_rows (X := ⟪e, g⟫ + ⟪e, e⟫ / 15) (Y := ⟪f, g⟫ + ⟪e, f⟫ / 15) D H hL (t0 (1 / 15) 0 (by simp)) (by ring) (by ring) rfl).trans_eq (by ring))
    ((down_rows (X := ⟪e, g⟫ - ⟪e, e⟫ / 15) (Y := ⟪f, g⟫ - ⟪e, f⟫ / 15) D H hL (t0 (-(1 / 15)) 0 (by simp)) (by ring) (by ring) rfl).trans_eq (by ring))
  have CF := bound_EC H.p0 H.p1 H.q0 H.q1 PQ (m * (⟪f, g⟫ / 15)) ((down_rows (X := ⟪e, g⟫ + ⟪e, f⟫ / 15) (Y := ⟪f, g⟫ + ⟪f, f⟫ / 15) D H hL (t0 0 (1 / 15) (by simp)) (by ring) (by ring) rfl).trans_eq (by ring))
    ((down_rows (X := ⟪e, g⟫ - ⟪e, f⟫ / 15) (Y := ⟪f, g⟫ - ⟪f, f⟫ / 15) D H hL (t0 0 (-(1 / 15)) (by simp)) (by ring) (by ring) rfl).trans_eq (by ring))
  exact ⟨PQ, EC, CF⟩

/-- The view `g - u e`. -/
theorem above_u (D : Dual e f g) (H : Shape r h k s p q m a b d) (hL : ¬ IsLocallyRupert (univ.image (tiltedRoof e f g r h (-s) p q m a b d))) (T : Slopes r h k s m a b S η ρ u) :
    |⟪e, g⟫ - u * ⟪e, e⟫| + |⟪f, g⟫ - u * ⟪e, f⟫| ≤ p * (⟪e, g⟫ - u * ⟪e, e⟫) + q * (⟪f, g⟫ - u * ⟪e, f⟫) + (m * ⟪g, g⟫ - u * (m * ⟪e, g⟫)) := by
  obtain ⟨-, -, -, u0, u1, -, uk, -⟩ := T
  have rk := H.rk
  have us := mul_nonneg u0 (by linarith only [H.s0] : 0 ≤ 1 + s)
  exact (down_rows (x := -u) (y := 0) (X := ⟪e, g⟫ - u * ⟪e, e⟫) (Y := ⟪f, g⟫ - u * ⟪e, f⟫) D H hL ⟨by linarith only [u1],
    by linarith only [u0], by linarith only [], by linarith only [], by linarith only [u0], by linarith only [u0], by linarith,
    by linarith only [u1], by linarith only [rk, us], by linarith only [rk, us], by linarith only [uk], by linarith⟩
      (by ring) (by ring) rfl).trans_eq (by ring)

/-- The views `e + δ f`, `e - α f + μ g`, `e - α f - μ g` at the ends of the intervals. -/
theorem side (D : Dual e f g) (H : Shape r h k s p q m a b d) (hL : ¬ IsLocallyRupert (univ.image (tiltedRoof e f g r h (-s) p q m a b d))) (T : Slopes r h k s m a b S η ρ u)
    (hμ : μ = 99 / 100 * m) (hα : α = S + η - μ) (hδ : δ = S - η) :
    (2 - d * b) * (⟪e, f⟫ + δ * ⟪f, f⟫) ≤ d * (a * (⟪e, e⟫ + δ * ⟪e, f⟫) - (⟪e, g⟫ + δ * ⟪f, g⟫)) ∧
      0 ≤ a * (⟪e, e⟫ - α * ⟪e, f⟫ + μ * ⟪e, g⟫) + b * (⟪e, f⟫ - α * ⟪f, f⟫ + μ * ⟪f, g⟫) - (⟪e, g⟫ - α * ⟪f, g⟫ + 99 / 100 * (m * ⟪g, g⟫)) ∧
      0 ≤ r * (⟪e, e⟫ - α * ⟪e, f⟫ - μ * ⟪e, g⟫) + (1 + s) * (⟪e, g⟫ - α * ⟪f, g⟫ - 99 / 100 * (m * ⟪g, g⟫)) := by
  obtain ⟨S0, S1, η0, η1, z1, z2, -⟩ := T.bounds H
  obtain ⟨hS, hη, -⟩ := T
  obtain ⟨r0, h0, h1, k1, rk, s0, s1, -, -, -, -, m0, m1, d0, -⟩ := id H
  have rμ := mul_nonneg (by linarith only [r0] : 0 ≤ r) (by linarith only [hμ, m0] : 0 ≤ μ)
  have rμ' := mul_nonneg (by linarith only [h0, h1, rk, m0, m1] : 0 ≤ 1 - r) (by linarith only [hμ, m0] : 0 ≤ μ)
  have eα : r * α = s + h - r * μ := by rw [hα]; linear_combination hS + hη
  have eδ : r * δ = s - h := by rw [hδ]; linear_combination hS - hη
  have R4 := (side_closed (y := δ) (z := 0) D H hL (by linarith only [hδ, S0, η1]) (by linarith only [hδ, S1, η0])
    (by linarith only [m0]) (by linarith only [m0]) (by linarith only [s0, m0, m1, eδ]) (by linarith only [eδ]) rfl rfl rfl).1
  have R5 := (side_closed (y := -α) (z := μ) D H hL (by linarith only [hμ, hα, S1, η1, m0]) (by linarith only [hμ, hα, S0, η0, m0, m1])
    (by linarith only [hμ, m0]) (by linarith only [hμ]) (by linarith only [eα])
    (by linarith only [hμ, s0, m0, m1, rμ', eα]) rfl rfl rfl).2.1
  obtain ⟨-, -, R6, R6'⟩ := side_closed (y := -α) (z := -μ) D H hL (by linarith only [hμ, hα, S1, η1, m0])
    (by linarith only [hμ, hα, S0, η0, m0, m1]) (by linarith only [hμ]) (by linarith only [hμ, m0]) (by linarith only [rμ, eα])
    (by linarith only [s0, m0, m1, eα]) rfl rfl rfl
  have R5 := nonneg_of_mul_nonneg_right R5 d0
  have eM : μ * ⟪g, g⟫ = 99 / 100 * (m * ⟪g, g⟫) := by rw [hμ]; ring
  -- `6` and `5` are not higher than `4`, so a mean of them is not
  have R6 : 0 ≤ r * (⟪e, e⟫ - α * ⟪e, f⟫ - μ * ⟪e, g⟫) + (1 + s) * (⟪e, g⟫ - α * ⟪f, g⟫ - 99 / 100 * (m * ⟪g, g⟫)) := by
    rw [← eM]
    linarith only [mul_nonneg (by linarith only [h0, k1] : 0 ≤ 1 + h) R6', mul_nonneg (by linarith only [h1, k1, m0, m1] : 0 ≤ 1 - h) R6]
  refine ⟨by linarith only [R4], ?_, R6⟩
  rw [← eM]; linarith only [R5]

theorem locallyRupert (D : Dual e f g) (H : Shape r h k s p q m a b d) : IsLocallyRupert (univ.image (tiltedRoof e f g r h (-s) p q m a b d)) := by
  by_contra hL
  obtain ⟨S, η, ρ, u, T⟩ := exists_slopes H
  obtain ⟨S0, S1, η0, η1, z1, z2, ρ0, ρ1, ρu, W1⟩ := T.bounds H
  have m0 := H.m0
  have m1 := H.m1
  have ne : ∀ {v : ℝ³}, (∃ n : ℝ³, ⟪n, v⟫ = 1) → 0 < ⟪v, v⟫ := by
    rintro v ⟨n, hn⟩
    refine real_inner_self_pos.2 fun c => ?_
    rw [c, inner_zero_right] at hn
    exact zero_ne_one hn
  have E0 : 0 < ⟪e, e⟫ := ne ((D 1 0 0).imp fun _ h => h.1)
  have F0 : 0 ≤ ⟪f, f⟫ := real_inner_self_nonneg
  have M0 : 0 < m * ⟪g, g⟫ := mul_pos m0 (ne ((D 0 0 1).imp fun _ h => h.2.2))
  have hC : |⟪e, f⟫| ≤ (⟪e, e⟫ + ⟪f, f⟫) / 2 := by
    have c1 : 0 ≤ ⟪e + f, e + f⟫ := real_inner_self_nonneg
    have c2 : 0 ≤ ⟪e - f, e - f⟫ := real_inner_self_nonneg
    rw [real_inner_add_add_self] at c1
    rw [real_inner_sub_sub_self] at c2
    exact abs_le.2 ⟨by linarith only [c1], by linarith only [c2]⟩
  obtain ⟨PQ, EC, CF⟩ := above D H hL
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = 99 / 100 * m := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = S + η - μ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = S - η := ⟨_, rfl⟩
  have μ0 : 0 ≤ μ := by linarith only [m0, hμ]
  have μ1 : μ ≤ 1 / 1000 := by linarith only [m0, m1, hμ]
  obtain ⟨R4, R5, R6⟩ := side D H hL T hμ hα hδ
  have s1 := stage1 H E0.le F0 hC M0 PQ (by linarith only [S0, η1, m0, m1, hδ]) (by linarith only [S1, η0, hδ]) R4
  obtain ⟨l4, l3⟩ := ring_low H M0 PQ EC CF rfl rfl rfl
  have s2 := stage2 H E0.le F0 hC M0 PQ (ring_row D H hL rfl rfl rfl l4 l3)
  have s3 := stage3 H E0.le hC M0 PQ T.u0 T.u1 (by linarith only [S0, η0, m0, m1, hμ, hα])
    (by linarith only [S1, η1, m0, hμ, hα]) μ0 μ1 (above_u D H hL T) R5
  have s5 := stage5 H M0 PQ ρ0 ρ1 T.hρ μ0 μ1 R5 R6
  exact contradiction H T E0 F0 M0 μ0 μ1 hα hδ s1 s2 s3 s5

end TiltedBack

open TiltedBack in
theorem tiltedBackRoofIsLocallyRupert : TiltedBackRoofIsLocallyRupert := by
  intro e f g r h s p q m a b d hi r0 h1 rh s0 s1 hp hq m0 m1 d0 d1 a0 ab b0 b1 main
  rw [abs_le] at hp hq
  exact locallyRupert (FoldedRoof.dual hi) ⟨r0, neg_abs_le h, le_abs_self h, h1, rh, s0, s1, hp.1, hp.2, hq.1, hq.2, m0, m1, d0, d1, a0, ab, b0, b1, main⟩

end MinimalityExtra
