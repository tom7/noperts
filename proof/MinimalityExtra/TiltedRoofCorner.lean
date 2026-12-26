module

public import MinimalityExtra
public import MinimalityExtra.TiltedRoof
public import MinimalityExtra.LevelOnAPath

/-!
# Tilted roofs that are nearly flat at the base

Proofs of `RoofWithSmallTiltIsLocallyRupert` and `NearlyFlatTiltedRoofIsLocallyRupert`. The tilt is `t = -s`.

- `outline_down`, `front_down`: the views `g + x e + y f`, where the outline is `5, 2, 6, 0`.
- `outline_quad`, `outline_pent`, `front_side`: the views `e + y f + z g`, where the outline is `1, 5, 4, 6` or `1, 2, 5, 4, 6`. The number `cut` decides which one it is.
- `outline_ring`: the views `f - J e - l g`, where the outline is `1, 0, 4, 3, 2`.
- `path`: a path of views from `1, 5, 4, 6` to `1, 2, 5, 4, 6`, with `pentagonOrQuadrilateralOnAPathOfViews`.
- `Box`, `box_locallyRupert`: the explicit region.
- `Good`, `core`: the limit of a sequence of counterexamples, for a tilt that is not small.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace RoofCorner

section

open FoldedRoof (Dual)
open LeverAlongAnEdge (outline_of_cross front_above)
open TiltedRoof (inner_tiltedRoof)

variable {e f g : ℝ³} {r h s p q m a b d x y z l J : ℝ}

/-- An injectivity condition for the seven vertices. -/
@[mk_iff] structure Basic (r s m : ℝ) : Prop where
  r0 : 0 < r
  ms : m + s < 1
  ms' : m - s < 1

theorem injective (D : Dual e f g) (H : Basic r s m) (m0 : 0 < m) (d0 : 0 < d) : Function.Injective (tiltedRoof e f g r h (-s) p q m a b d) := by
  obtain ⟨n1, a1, a2, a3⟩ := D 1 0 0
  obtain ⟨n2, b1, b2, b3⟩ := D 0 1 0
  obtain ⟨n3, c1, c2, c3⟩ := D 0 0 1
  obtain ⟨r0, ms, ms'⟩ := H
  intro i j hij
  have h1 := congrArg (fun v => ⟪n1, v⟫) hij
  have h2 := congrArg (fun v => ⟪n2, v⟫) hij
  have h3 := congrArg (fun v => ⟪n3, v⟫) hij
  simp only [inner_tiltedRoof a1 a2 a3, inner_tiltedRoof b1 b2 b3, inner_tiltedRoof c1 c2 c3] at h1 h2 h3
  revert h1 h2 h3
  clear hij
  fin_cases i <;> fin_cases j <;> simp [TiltedRoof.val] <;> intros <;> linarith

theorem view_ne_zero (D : Dual e f g) (hx : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : x • e + y • f + z • g ≠ 0 := by
  obtain ⟨n, a1, a2, a3⟩ := D x y z
  intro h0
  have := congrArg (fun v => ⟪n, v⟫) h0
  simp only [inner_add_right, inner_smul_right, a1, a2, a3, inner_zero_right] at this
  rcases hx with h | h | h <;> linarith only [this, sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_pos_of_ne_zero h]

/-! ### Views from above -/

/-- The quadrilateral with the corners `(A, B)`, `(0, 1)`, `(A - 2, B)`, `(0, -1)` contains the point `(X, Y)`. -/
@[mk_iff] structure Within (A B X Y : ℝ) : Prop where
  h1 : 0 < (2 - A) * (1 - Y) + (1 - B) * X
  h2 : 0 < (2 - A) * (1 + Y) + (1 + B) * X
  h3 : 0 < A * (1 + Y) - (1 + B) * X
  h4 : 0 < A * (1 - Y) - (1 - B) * X

/-- The conditions for the view `g + x e + y f`. The last four say that `1` is inside. -/
@[mk_iff] structure Down (r h s p q m a b d x y : ℝ) : Prop where
  A0 : 0 < 1 + p - x * m
  A1 : 1 + p - x * m < 2
  B0 : -1 < q - y * m
  B1 : q - y * m < 1
  three : Within (1 + p - x * m) (q - y * m) (-r - x * (1 - s)) (h - y * (1 - s))
  four : Within (1 + p - x * m) (q - y * m) (r - x * (1 + s)) (-h - y * (1 + s))
  o1 : 0 < (2 - (1 + p - x * m)) * (1 - (-1 + d * (b + y))) + (1 - (q - y * m)) * (d * (a + x))
  o2 : 0 < (2 - (1 + p - x * m)) * (b + y) + (1 + (q - y * m)) * (a + x)
  o3 : 0 < (1 + p - x * m) * (b + y) - (1 + (q - y * m)) * (a + x)
  o4 : 0 < (1 + p - x * m) * (1 - (-1 + d * (b + y))) - (1 - (q - y * m)) * (d * (a + x))

theorem down_cross {A B X₃ Y₃ X₄ Y₄ X₁ Y₁ : ℝ} (A0 : 0 < A) (A1 : A < 2) (B0 : -1 < B) (B1 : B < 1) (v : Within A B X₃ Y₃) (w : Within A B X₄ Y₄) (o : Within A B X₁ Y₁)
    (i : Fin 4) (j : Fin 7) (j1 : j ≠ (![5, 2, 6, 0] : Fin 4 → Fin 7) i) (j2 : j ≠ (![5, 2, 6, 0] : Fin 4 → Fin 7) (i + 1)) :
    let S : Fin 7 → ℝ := ![A, X₁, A - 2, X₃, X₄, 0, 0]
    let T : Fin 7 → ℝ := ![B, Y₁, B, Y₃, Y₄, 1, -1]; let r : Fin 4 → Fin 7 := ![5, 2, 6, 0]
    0 < (S (r (i + 1)) - S (r i)) * (T j - T (r i)) - (T (r (i + 1)) - T (r i)) * (S j - S (r i)) := by
  obtain ⟨v1, v2, v3, v4⟩ := v
  obtain ⟨w1, w2, w3, w4⟩ := w
  obtain ⟨o1, o2, o3, o4⟩ := o
  revert j1 j2
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem outline_down (D : Dual e f g) (V : Down r h s p q m a b d x y) (d0 : 0 < d) :
    HasOutline (tiltedRoof e f g r h (-s) p q m a b d) (x • e + y • f + (1 : ℝ) • g) ![5, 2, 6, 0] := by
  obtain ⟨n1, a1, a2, a3⟩ := D 1 0 (-x)
  obtain ⟨n2, b1, b2, b3⟩ := D 0 1 (-y)
  obtain ⟨A0, A1, B0, B1, v, w, o1, o2, o3, o4⟩ := V
  have o : Within (1 + p - x * m) (q - y * m) (d * (a + x)) (-1 + d * (b + y)) := ⟨o1, by linarith only [mul_pos d0 o2],
    by linarith [mul_pos d0 o3], o4⟩
  refine outline_of_cross _ _ (m₁ := n1) (m₂ := n2) (view_ne_zero D (by simp)) ?_ ?_ ?_ ?_ (down_cross A0 A1 B0 B1 v w o)
  · simp only [inner_add_right, inner_smul_right, a1, a2, a3]; ring
  · simp only [inner_add_right, inner_smul_right, b1, b2, b3]; ring
  · intro j; rw [inner_tiltedRoof a1 a2 a3]; fin_cases j <;> simp [TiltedRoof.val] <;> ring
  · intro j; rw [inner_tiltedRoof b1 b2 b3]; fin_cases j <;> simp [TiltedRoof.val] <;> ring

/-- The diagonal `02` is in front. -/
theorem front_down (V : Down r h s p q m a b d x y) (m0 : 0 < m) : let c := tiltedRoof e f g r h (-s) p q m a b d
    ∃ y' ∈ segment ℝ (c 2) (c 0), ∃ z' ∈ segment ℝ (c 5) (c 6), ∃ t : ℝ, 0 < t ∧ y' - z' = t • (x • e + y • f + (1 : ℝ) • g) := by
  intro c
  obtain ⟨A0, A1, B0, B1, -⟩ := V
  refine ⟨_, ⟨(1 + p - x * m) / 2, (1 - p + x * m) / 2, by linarith, by linarith, by ring, rfl⟩, _, ⟨(1 + (q - y * m)) / 2, (1 - (q - y * m)) / 2, by linarith, by linarith, by ring, rfl⟩,
    m, m0, ?_⟩
  simp only [c, tiltedRoof, Matrix.cons_val]; module

/-! ### Views from the side -/

/-- The conditions for a point `(S, T)` near the diagonal `56`. -/
@[mk_iff] structure Low (c v δ ζ S T : ℝ) : Prop where
  s0 : -1 < S
  s1 : S < 1
  u1 : 0 < (1 + v) * (1 - S) - (1 + c) * T
  u2 : 0 < (1 + v) * (1 + S) - (1 - c) * T
  u3 : 0 < δ * T + ζ * (1 + S)

/-- The conditions for a point `(X, Y)` near the ridge, if `2` is a corner of the outline. The corner `1` is `(-1 + α, -β)`. -/
@[mk_iff] structure High (α β S T X Y : ℝ) : Prop where
  n1 : 0 < (S + 1 - α) * (Y + β) - (T + β) * (X + 1 - α)
  n2 : 0 < (1 - S) * (Y - T) + T * (X - S)

/-- The conditions for the view `e + y f + z g`. -/
@[mk_iff] structure Side (r h s p q m a b d y z : ℝ) : Prop where
  c0 : -(s - r * z) < h + r * y
  c1 : h + r * y < s - r * z
  v1 : s - r * z < 1
  δ0 : 0 < b - y * a
  δ1 : d * (b - y * a) < 1
  ζ0 : 0 < 1 + z * a
  zero : Low (h + r * y) (s - r * z) (b - y * a) (1 + z * a) (q - y * (1 + p)) (m - z * (1 + p))
  two : Low (h + r * y) (s - r * z) (b - y * a) (1 + z * a) (q - y * (p - 1)) (m - z * (p - 1))
  three : High (d * (b - y * a)) (d * (1 + z * a)) (q - y * (p - 1)) (m - z * (p - 1)) (h + r * y) (1 - (s - r * z))
  four : High (d * (b - y * a)) (d * (1 + z * a)) (q - y * (p - 1)) (m - z * (p - 1)) (-(h + r * y)) (1 + (s - r * z))
  front : 0 < (1 + (s - r * z)) * a + (1 + z * a) * r

section cross

variable {c v δ ζ S₀ S₂ T₀ T₂ : ℝ}

theorem quad_cross (c0 : -v < c) (c1 : c < v) (v1 : v < 1) (d0 : 0 < d) (δ0 : 0 < δ) (δ1 : d * δ < 1) (ζ0 : 0 < ζ) (z : Low c v δ ζ S₀ T₀) (w : Low c v δ ζ S₂ T₂) (t0 : 0 < T₀)
    (k : 0 < (2 - d * δ) * T₂ + d * ζ * (1 - S₂)) (i : Fin 4) (j : Fin 7) (j1 : j ≠ (![1, 5, 4, 6] : Fin 4 → Fin 7) i) (j2 : j ≠ (![1, 5, 4, 6] : Fin 4 → Fin 7) (i + 1)) :
    let S : Fin 7 → ℝ := ![S₀, -1 + d * δ, S₂, c, -c, 1, -1]
    let T : Fin 7 → ℝ := ![T₀, -(d * ζ), T₂, 1 - v, 1 + v, 0, 0]; let r : Fin 4 → Fin 7 := ![1, 5, 4, 6]
    0 < (S (r (i + 1)) - S (r i)) * (T j - T (r i)) - (T (r (i + 1)) - T (r i)) * (S j - S (r i)) := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := z
  obtain ⟨w1, w2, w3, w4, w5⟩ := w
  have a1 := mul_pos d0 δ0
  have a2 := mul_pos d0 ζ0
  have g0 := mul_pos (by linarith : 0 < 2 - d * δ) t0
  have g0' := mul_pos a2 (by linarith : 0 < 1 - S₀)
  have b1 := mul_pos d0 z5
  have b2 := mul_pos d0 w5
  have g1 := mul_pos a1 (by linarith : 0 < 1 + v)
  have g2 := mul_pos a1 (by linarith : 0 < 1 - v)
  have g3 := mul_pos a2 (by linarith : 0 < 1 + c)
  have g4 := mul_pos a2 (by linarith : 0 < 1 - c)
  have g5 := mul_pos (by linarith : 0 < 2 - d * δ) (by linarith : 0 < 1 + v)
  have g6 := mul_pos (by linarith only [c0, c1, v1, δ1] : 0 < 2 - d * δ) (by linarith : 0 < 1 - v)
  revert j1 j2
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem pent_cross (c0 : -v < c) (c1 : c < v) (v1 : v < 1) (d0 : 0 < d) (δ0 : 0 < δ) (δ1 : d * δ < 1) (ζ0 : 0 < ζ) (z : Low c v δ ζ S₀ T₀) (w : Low c v δ ζ S₂ T₂) (t0 : 0 < T₀)
    (n : High (d * δ) (d * ζ) S₂ T₂ c (1 - v)) (n' : High (d * δ) (d * ζ) S₂ T₂ (-c) (1 + v))
    (k : (2 - d * δ) * T₂ + d * ζ * (1 - S₂) < 0) (i : Fin 5) (j : Fin 7) (j1 : j ≠ (![1, 2, 5, 4, 6] : Fin 5 → Fin 7) i) (j2 : j ≠ (![1, 2, 5, 4, 6] : Fin 5 → Fin 7) (i + 1)) :
    let S : Fin 7 → ℝ := ![S₀, -1 + d * δ, S₂, c, -c, 1, -1]
    let T : Fin 7 → ℝ := ![T₀, -(d * ζ), T₂, 1 - v, 1 + v, 0, 0]; let r : Fin 5 → Fin 7 := ![1, 2, 5, 4, 6]
    0 < (S (r (i + 1)) - S (r i)) * (T j - T (r i)) - (T (r (i + 1)) - T (r i)) * (S j - S (r i)) := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := z
  obtain ⟨w1, w2, w3, w4, w5⟩ := w
  obtain ⟨n1, n2⟩ := n
  obtain ⟨n3, n4⟩ := n'
  have a1 := mul_pos d0 δ0
  have a2 := mul_pos d0 ζ0
  have b1 := mul_pos d0 z5
  have b2 := mul_pos d0 w5
  have g1 := mul_pos a1 (by linarith : 0 < 1 + v)
  have g2 := mul_pos a1 (by linarith : 0 < 1 - v)
  have g3 := mul_pos a2 (by linarith : 0 < 1 + c)
  have g4 := mul_pos a2 (by linarith : 0 < 1 - c)
  have g5 := mul_pos (by linarith : 0 < 2 - d * δ) (by linarith : 0 < 1 + v)
  have g7 := mul_pos a2 (by linarith only [w2] : 0 < 1 - S₂)
  have t2 : T₂ < 0 := by
    by_contra t
    linarith [mul_nonneg (by linarith only [δ1] : 0 ≤ 2 - d * δ) (not_lt.1 t)]
  have q1 := mul_pos (by linarith only [z1] : 0 < 1 + S₀) (neg_pos.2 k)
  have q2 := mul_pos (by linarith : 0 < 1 - S₀) b2
  have q3 := mul_pos (by linarith only [z2] : 0 < 1 - S₀) (neg_pos.2 t2)
  have q4 := mul_pos t0 (by linarith : 0 < 1 - S₂)
  have q5 : 0 < S₂ + 1 - d * δ := by
    by_contra t
    have := mul_nonneg (by linarith : 0 ≤ 1 + v) (by linarith : 0 ≤ -(S₂ + 1 - d * δ))
    have := mul_nonneg a2.le (by linarith : 0 ≤ -(S₂ + 1 - d * δ))
    nlinarith
  have q6 := mul_pos t0 q5
  revert j1 j2
  fin_cases i <;> fin_cases j <;> simp <;> linarith

end cross

/-- The position of `2` with respect to the line `15`. This is an affine function of `y` and `z`. -/
def cut (p q m a b d y z : ℝ) : ℝ := (2 - d * (b - y * a)) * (m - z * (p - 1)) + d * (1 + z * a) * (1 - (q - y * (p - 1)))

theorem side_coord (D : Dual e f g) : ∃ n1 n2 : ℝ³, ⟪n1, (1 : ℝ) • e + y • f + z • g⟫ = 0 ∧ ⟪n2, (1 : ℝ) • e + y • f + z • g⟫ = 0 ∧
    (∀ j, ⟪n1, tiltedRoof e f g r h (-s) p q m a b d j⟫ = (![q - y * (1 + p), -1 + d * (b - y * a), q - y * (p - 1), h + r * y, -(h + r * y), 1, -1] : Fin 7 → ℝ) j) ∧
    ∀ j, ⟪n2, tiltedRoof e f g r h (-s) p q m a b d j⟫ = (![m - z * (1 + p), -(d * (1 + z * a)), m - z * (p - 1), 1 - (s - r * z), 1 + (s - r * z), 0, 0] : Fin 7 → ℝ) j := by
  obtain ⟨n1, a1, a2, a3⟩ := D (-y) 1 0
  obtain ⟨n2, b1, b2, b3⟩ := D (-z) 0 1
  refine ⟨n1, n2, ?_, ?_, ?_, ?_⟩
  · simp only [inner_add_right, inner_smul_right, a1, a2, a3]; ring
  · simp only [inner_add_right, inner_smul_right, b1, b2, b3]; ring
  · intro j; rw [inner_tiltedRoof a1 a2 a3]; fin_cases j <;> simp [TiltedRoof.val] <;> first | ring1 | exact .inl (by ring1)
  · intro j; rw [inner_tiltedRoof b1 b2 b3]; fin_cases j <;> simp [TiltedRoof.val] <;> ring

/-- `2` is above the line `15`. -/
theorem outline_quad (D : Dual e f g) (V : Side r h s p q m a b d y z) (d0 : 0 < d) (t0 : 0 < m - z * (1 + p))
    (k : 0 < cut p q m a b d y z) :
    HasOutline (tiltedRoof e f g r h (-s) p q m a b d) ((1 : ℝ) • e + y • f + z • g) ![1, 5, 4, 6] := by
  obtain ⟨n1, n2, h1, h2, h3, h4⟩ := side_coord (r := r) (h := h) (s := s) (p := p) (q := q) (m := m) (a := a) (b := b) (d := d) (y := y) (z := z) D
  exact outline_of_cross _ _ (view_ne_zero D (by simp)) h1 h2 h3 h4 (quad_cross V.c0 V.c1 V.v1 d0 V.δ0 V.δ1 V.ζ0 V.zero V.two t0 k)

/-- `2` is below the line `15`. -/
theorem outline_pent (D : Dual e f g) (V : Side r h s p q m a b d y z) (d0 : 0 < d) (t0 : 0 < m - z * (1 + p))
    (k : cut p q m a b d y z < 0) :
    HasOutline (tiltedRoof e f g r h (-s) p q m a b d) ((1 : ℝ) • e + y • f + z • g) ![1, 2, 5, 4, 6] := by
  obtain ⟨n1, n2, h1, h2, h3, h4⟩ := side_coord (r := r) (h := h) (s := s) (p := p) (q := q) (m := m) (a := a) (b := b) (d := d) (y := y) (z := z) D
  exact outline_of_cross _ _ (view_ne_zero D (by simp)) h1 h2 h3 h4 (pent_cross V.c0 V.c1 V.v1 d0 V.δ0 V.δ1 V.ζ0 V.zero V.two t0 V.three V.four k)

/-- The diagonal `14` is in front. -/
theorem front_side (V : Side r h s p q m a b d y z) (d0 : 0 < d) : let c := tiltedRoof e f g r h (-s) p q m a b d
    ∃ y' ∈ segment ℝ (c 4) (c 1), ∃ z' ∈ segment ℝ (c 5) (c 6), ∃ t : ℝ, 0 < t ∧ y' - z' = t • ((1 : ℝ) • e + y • f + z • g) := by
  intro c
  obtain ⟨l0, l1, v1, k2, k3, k4, -, -, -, -, fr⟩ := V
  have dz := mul_pos d0 k4
  have hN : 0 < 1 + (s - r * z) + d * (1 + z * a) := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = d * (1 + z * a) / (1 + (s - r * z) + d * (1 + z * a)) := ⟨_, rfl⟩
  have e1 : μ * (1 + (s - r * z) + d * (1 + z * a)) = d * (1 + z * a) := by rw [hμ]; exact div_mul_cancel₀ _ hN.ne'
  have μ0 : 0 < μ := by rw [hμ]; exact div_pos dz hN
  have μ1 : μ < 1 := by rw [hμ, div_lt_one hN]; linarith
  obtain ⟨c', hc⟩ : ∃ c', c' = (1 - μ) * (-1 + d * (b - y * a)) - μ * (h + r * y) := ⟨_, rfl⟩
  have w1 := mul_nonneg (sub_pos.2 μ1).le (mul_pos d0 k2).le
  have w2 := mul_nonneg (sub_pos.2 μ1).le (by linarith : 0 ≤ 1 - d * (b - y * a))
  have w3 := mul_nonneg μ0.le (by linarith : 0 ≤ 1 - (h + r * y))
  have w4 := mul_nonneg μ0.le (by linarith : 0 ≤ 1 + (h + r * y))
  have t0 : 0 < (1 - μ) * (d * a) + μ * r := by
    refine pos_of_mul_pos_left (b := 1 + (s - r * z) + d * (1 + z * a)) ?_ hN.le
    have : ((1 - μ) * (d * a) + μ * r) * (1 + (s - r * z) + d * (1 + z * a)) = d * ((1 + (s - r * z)) * a + (1 + z * a) * r) := by linear_combination (r - d * a) * e1
    rw [this]; exact mul_pos d0 fr
  refine ⟨_, ⟨μ, 1 - μ, μ0.le, by linarith, by ring, rfl⟩, c' • f, ⟨(1 + c') / 2, (1 - c') / 2, by linarith,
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

/-- The shadow along `f - J e - l g`. -/
noncomputable def ringS (J r h p q a b d : ℝ) : Fin 7 → ℝ := ![1 + p + J * q, -J + d * (a + J * b), -1 + p + J * q, -(r - J * h), r - J * h, J, -J]
/-- The other coordinate of this shadow. -/
noncomputable def ringT (h s q m b d l : ℝ) : Fin 7 → ℝ := ![m + q * l, -l - d * (1 - b * l), m + q * l, 1 - (s - h * l), 1 + (s - h * l), l, -l]

/-- The conditions for this view. The last two say that `6` is inside. -/
structure Ring (S T : Fin 7 → ℝ) (J a b l : ℝ) : Prop where
  main : ∀ i j, j ≠ (![1, 0, 4, 3, 2] : Fin 5 → Fin 7) i → j ≠ (![1, 0, 4, 3, 2] : Fin 5 → Fin 7) (i + 1) → ¬ (j = 6 ∧ (i = 0 ∨ i = 4)) →
    let c : Fin 5 → Fin 7 := ![1, 0, 4, 3, 2]
    0 < (S (c (i + 1)) - S (c i)) * (T j - T (c i)) - (T (c (i + 1)) - T (c i)) * (S j - S (c i))
  k1 : 0 < (S 0 - S 1) * (1 - b * l) + (T 0 - T 1) * (a + J * b)
  k2 : 0 < (S 1 - S 2) * (1 - b * l) + (T 1 - T 2) * (a + J * b)

theorem outline_ring (D : Dual e f g) (V : Ring (ringS J r h p q a b d) (ringT h s q m b d l) J a b l) (d0 : 0 < d) :
    HasOutline (tiltedRoof e f g r h (-s) p q m a b d) (-J • e + (1 : ℝ) • f + (-l) • g) ![1, 0, 4, 3, 2] := by
  obtain ⟨n1, a1, a2, a3⟩ := D 1 J 0
  obtain ⟨n2, b1, b2, b3⟩ := D 0 l 1
  refine outline_of_cross (ringS J r h p q a b d) (ringT h s q m b d l) (m₁ := n1) (m₂ := n2) (view_ne_zero D (by simp)) ?_ ?_ ?_ ?_ fun i j j1 j2 => ?_
  · simp only [inner_add_right, inner_smul_right, a1, a2, a3]; ring
  · simp only [inner_add_right, inner_smul_right, b1, b2, b3]; ring
  · intro j; rw [inner_tiltedRoof a1 a2 a3]; fin_cases j <;> simp [TiltedRoof.val, ringS] <;> first | ring1 | exact .inl (by ring1)
  · intro j; rw [inner_tiltedRoof b1 b2 b3]; fin_cases j <;> simp [TiltedRoof.val, ringT] <;> ring
  · by_cases hj : j = 6 ∧ (i = 0 ∨ i = 4)
    · obtain ⟨rfl, rfl | rfl⟩ := hj
      · have := mul_pos d0 V.k1
        simp [ringS, ringT] at this ⊢
        linarith
      · have := mul_pos d0 V.k2
        simp [ringS, ringT] at this ⊢
        linarith
    · exact V.main i j j1 j2 hj

/-! ### The inequalities that follow if the solid is not locally Rupert -/

variable {X Y Z : ℝ}

theorem height {w : ℝ³} {t : ℝ} (hX : ⟪w, e⟫ = X) (hY : ⟪w, f⟫ = Y) (hZ : ⟪w, g⟫ = Z) (j : Fin 7) :
    ⟪tiltedRoof e f g r h t p q m a b d j, w⟫ = TiltedRoof.val r h t p q m a b d X Y Z j := by
  rw [real_inner_comm]; exact inner_tiltedRoof hX hY hZ j

theorem view_e (x y z : ℝ) : ⟪x • e + y • f + z • g, e⟫ = x * ⟪e, e⟫ + y * ⟪e, f⟫ + z * ⟪e, g⟫ := by
  simp only [inner_add_left, real_inner_smul_left, real_inner_comm e f, real_inner_comm e g]

theorem view_f (x y z : ℝ) : ⟪x • e + y • f + z • g, f⟫ = x * ⟪e, f⟫ + y * ⟪f, f⟫ + z * ⟪f, g⟫ := by
  simp only [inner_add_left, real_inner_smul_left, real_inner_comm f g]

theorem view_g (x y z : ℝ) : ⟪x • e + y • f + z • g, g⟫ = x * ⟪e, g⟫ + y * ⟪f, g⟫ + z * ⟪g, g⟫ := by
  simp only [inner_add_left, real_inner_smul_left]

theorem down_rows (D : Dual e f g) (H : Basic r s m) (m0 : 0 < m) (d0 : 0 < d) (hL : ¬ IsLocallyRupert (univ.image (tiltedRoof e f g r h (-s) p q m a b d)))
    (V : Down r h s p q m a b d x y) (hX : X = x * ⟪e, e⟫ + y * ⟪e, f⟫ + ⟪e, g⟫) (hY : Y = x * ⟪e, f⟫ + y * ⟪f, f⟫ + ⟪f, g⟫) (hZ : Z = x * ⟪e, g⟫ + y * ⟪f, g⟫ + ⟪g, g⟫) :
    |X| + |Y| ≤ p * X + q * Y + m * Z := by
  obtain ⟨y', hy, z', hz, t, ht, e1⟩ := front_down (e := e) (f := f) (g := g) V m0
  have A := front_above (injective D H m0 d0) hL (r := ![5, 2, 6, 0]) (by decide) (outline_down D V d0) hy hz ht e1
  have K := height (r := r) (h := h) (t := -s) (p := p) (q := q) (m := m) (a := a) (b := b) (d := d) (view_e (e := e) (f := f) (g := g) x y 1) (view_f x y 1) (view_g x y 1)
  simp only [one_mul, ← hX, ← hY, ← hZ] at K
  simp only [K, max_le_iff, le_min_iff, TiltedRoof.val, Matrix.cons_val] at A
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := A
  rcases abs_cases X with ⟨c1, -⟩ | ⟨c1, -⟩ <;> rcases abs_cases Y with ⟨c2, -⟩ | ⟨c2, -⟩ <;> rw [c1, c2] <;> linarith

theorem side_rows (D : Dual e f g) (H : Basic r s m) (m0 : 0 < m) (d0 : 0 < d) (hL : ¬ IsLocallyRupert (univ.image (tiltedRoof e f g r h (-s) p q m a b d)))
    (V : Side r h s p q m a b d y z) (t0 : 0 < m - z * (1 + p)) (k : 0 < cut p q m a b d y z)
    (hX : X = ⟪e, e⟫ + y * ⟪e, f⟫ + z * ⟪e, g⟫) (hY : Y = ⟪e, f⟫ + y * ⟪f, f⟫ + z * ⟪f, g⟫) (hZ : Z = ⟪e, g⟫ + y * ⟪f, g⟫ + z * ⟪g, g⟫) :
    0 ≤ d * (a * X + b * Y - Z) - 2 * Y ∧ 0 ≤ a * X + b * Y - Z ∧ 0 ≤ r * X - h * Y + (1 + s) * Z + Y := by
  obtain ⟨y', hy, z', hz, t, ht, e1⟩ := front_side (e := e) (f := f) (g := g) V d0
  have o := outline_quad D V d0 t0 k
  have o' : HasOutline (tiltedRoof e f g r h (-s) p q m a b d) ((1 : ℝ) • e + y • f + z • g) ![5, 4, 6, 1] :=
    ⟨o.1, fun i => by fin_cases i; exacts [o.2 1, o.2 2, o.2 3, o.2 0]⟩
  have A := front_above (injective D H m0 d0) hL (r := ![5, 4, 6, 1]) (by decide) o' hy hz ht e1
  have K := height (r := r) (h := h) (t := -s) (p := p) (q := q) (m := m) (a := a) (b := b) (d := d) (view_e (e := e) (f := f) (g := g) 1 y z) (view_f 1 y z) (view_g 1 y z)
  simp only [one_mul, ← hX, ← hY, ← hZ] at K
  simp only [K, max_le_iff, le_min_iff, TiltedRoof.val, Matrix.cons_val] at A
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := A
  exact ⟨by linarith, nonneg_of_mul_nonneg_right (by linarith only [h4] : 0 ≤ d * (a * X + b * Y - Z)) d0, by linarith only [h2]⟩

theorem ring_row (D : Dual e f g) (d0 : 0 < d) (hL : ¬ IsLocallyRupert (univ.image (tiltedRoof e f g r h (-s) p q m a b d)))
    (V : Ring (ringS J r h p q a b d) (ringT h s q m b d l) J a b l)
    (hX : X = -J * ⟪e, e⟫ + ⟪e, f⟫ - l * ⟪e, g⟫) (hY : Y = -J * ⟪e, f⟫ + ⟪f, f⟫ - l * ⟪f, g⟫) (hZ : Z = -J * ⟪e, g⟫ + ⟪f, g⟫ - l * ⟪g, g⟫)
    (h4 : (r - 1 - p) * X - (h + q) * Y + (1 + s - m) * Z < 0) (h3 : (1 - r - p) * X + (h - q) * Y + (1 - s - m) * Z < 0) :
    0 ≤ (1 + p - d * a) * X + (1 + q - d * b) * Y + (m + d) * Z := by
  have K := height (e := e) (f := f) (g := g) (r := r) (h := h) (t := -s) (p := p) (q := q) (m := m) (a := a) (b := b) (d := d) (X := X) (Y := Y) (Z := Z)
    ((view_e (-J) 1 (-l)).trans (by rw [hX]; ring)) ((view_f (-J) 1 (-l)).trans (by rw [hY]; ring)) ((view_g (-J) 1 (-l)).trans (by rw [hZ]; ring))
  by_contra k
  -- only `1` and `2` can be peaks
  refine hL (LeverPentagon.locallyRupert_of_outline (by decide) (by decide) (outline_ring D V d0) 4 fun i i1 i2 => ?_)
  simp only [K]
  fin_cases i
  · exact absurd rfl i2
  · refine .inl ?_; simp [TiltedRoof.val]; linarith
  · refine .inl ?_; simp [TiltedRoof.val]; linarith
  · refine .inr ?_; simp [TiltedRoof.val]; linarith
  · exact absurd rfl i1

/-- An affine function that is not negative next to `0` is not negative at `0`. -/
theorem lim {A B : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ A + ε * B) : 0 ≤ A := by
  have c : Tendsto (fun ε : ℝ => A + ε * B) (𝓝[>] 0) (𝓝 (A + 0 * B)) :=
    ((by fun_prop : Continuous fun ε : ℝ => A + ε * B).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_mul, add_zero] at c
  refine ge_of_tendsto c ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε using h ε hε.1 hε.2

/-- The same inequalities for a limit of such views. -/
theorem side_closed (D : Dual e f g) (H : Basic r s m) (m0 : 0 < m) (d0 : 0 < d) (hL : ¬ IsLocallyRupert (univ.image (tiltedRoof e f g r h (-s) p q m a b d))) {y' z' : ℝ}
    (V : ∀ ε, 0 < ε → ε ≤ 1 → Side r h s p q m a b d (y + ε * y') (z + ε * z') ∧ 0 < m - (z + ε * z') * (1 + p) ∧ 0 < cut p q m a b d (y + ε * y') (z + ε * z'))
    (hX : X = ⟪e, e⟫ + y * ⟪e, f⟫ + z * ⟪e, g⟫) (hY : Y = ⟪e, f⟫ + y * ⟪f, f⟫ + z * ⟪f, g⟫) (hZ : Z = ⟪e, g⟫ + y * ⟪f, g⟫ + z * ⟪g, g⟫) :
    0 ≤ d * (a * X + b * Y - Z) - 2 * Y ∧ 0 ≤ a * X + b * Y - Z ∧ 0 ≤ r * X - h * Y + (1 + s) * Z + Y := by
  have R : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → _ := fun ε h0 h1 => side_rows D H m0 d0 hL (V ε h0 h1).1 (V ε h0 h1).2.1 (V ε h0 h1).2.2 rfl rfl rfl
  obtain ⟨X', hX'⟩ : ∃ X', X' = y' * ⟪e, f⟫ + z' * ⟪e, g⟫ := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = y' * ⟪f, f⟫ + z' * ⟪f, g⟫ := ⟨_, rfl⟩
  obtain ⟨Z', hZ'⟩ : ∃ Z', Z' = y' * ⟪f, g⟫ + z' * ⟪g, g⟫ := ⟨_, rfl⟩
  refine ⟨lim (B := d * (a * X' + b * Y' - Z') - 2 * Y') fun ε h0 h1 => ?_, lim (B := a * X' + b * Y' - Z') fun ε h0 h1 => ?_, lim (B := r * X' - h * Y' + (1 + s) * Z' + Y') fun ε h0 h1 => ?_⟩
  · subst hX hY hZ hX' hY' hZ'; linarith only [(R ε h0 h1).1]
  · subst hX hY hZ hX' hY' hZ'; linarith [(R ε h0 h1).2.1]
  · subst hX hY hZ hX' hY' hZ'; linarith [(R ε h0 h1).2.2]

/-- The path of views from `e + y₁ f + z₁ g` to `e + y₂ f + z₂ g`. At the end, the outline can have the additional corner `2`. -/
theorem path {y₁ z₁ y₂ z₂ X' Y' Z' : ℝ} (D : Dual e f g) (d0 : 0 < d) (hL : ¬ IsLocallyRupert (univ.image (tiltedRoof e f g r h (-s) p q m a b d)))
    (V : ∀ β, 0 ≤ β → β ≤ 1 → Side r h s p q m a b d (y₁ + β * (y₂ - y₁)) (z₁ + β * (z₂ - z₁)) ∧ 0 < m - (z₁ + β * (z₂ - z₁)) * (1 + p)) (hk : 0 < cut p q m a b d y₁ z₁)
    (hX : X = ⟪e, e⟫ + y₁ * ⟪e, f⟫ + z₁ * ⟪e, g⟫) (hY : Y = ⟪e, f⟫ + y₁ * ⟪f, f⟫ + z₁ * ⟪f, g⟫) (hZ : Z = ⟪e, g⟫ + y₁ * ⟪f, g⟫ + z₁ * ⟪g, g⟫)
    (hX' : X' = ⟪e, e⟫ + y₂ * ⟪e, f⟫ + z₂ * ⟪e, g⟫) (hY' : Y' = ⟪e, f⟫ + y₂ * ⟪f, f⟫ + z₂ * ⟪f, g⟫) (hZ' : Z' = ⟪e, g⟫ + y₂ * ⟪f, g⟫ + z₂ * ⟪g, g⟫)
    (h1 : 0 ≤ r * X - h * Y + (1 + s) * Z + Y) (h2 : r * X' - h * Y' + (1 + s) * Z' + Y' < 0) (h3 : 0 ≤ a * X + b * Y - Z) (h4 : 0 < a * X' + b * Y' - Z') (h5 : Y < 0) (h6 : Y' < 0) : False := by
  have K := height (r := r) (h := h) (t := -s) (p := p) (q := q) (m := m) (a := a) (b := b) (d := d) (view_e (e := e) (f := f) (g := g) 1 y₁ z₁) (view_f 1 y₁ _) (view_g 1 y₁ _)
  have K' := height (r := r) (h := h) (t := -s) (p := p) (q := q) (m := m) (a := a) (b := b) (d := d) (view_e (e := e) (f := f) (g := g) 1 y₂ z₂) (view_f 1 y₂ _) (view_g 1 y₂ _)
  simp only [one_mul, ← hX, ← hY, ← hZ] at K
  simp only [one_mul, ← hX', ← hY', ← hZ'] at K'
  have h3 := mul_nonneg d0.le h3
  have h4 := mul_pos d0 h4
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ³, w = fun β => (1 : ℝ) • e + (y₁ + β * (y₂ - y₁)) • f + (z₁ + β * (z₂ - z₁)) • g := ⟨_, rfl⟩
  have affine : ∀ β, cut p q m a b d (y₁ + β * (y₂ - y₁)) (z₁ + β * (z₂ - z₁)) = cut p q m a b d y₁ z₁ + β * (cut p q m a b d y₂ z₂ - cut p q m a b d y₁ z₁) := fun β => by
    simp only [cut]; ring
  -- there is at most one view where `2` is on the line `15`
  have fin : {β : ℝ | cut p q m a b d (y₁ + β * (y₂ - y₁)) (z₁ + β * (z₂ - z₁)) = 0}.Finite := by
    refine Set.Subsingleton.finite fun β hβ γ hγ => ?_
    rw [Set.mem_ofPred_eq, affine] at hβ hγ
    have n : cut p q m a b d y₂ z₂ - cut p q m a b d y₁ z₁ ≠ 0 := fun h => by rw [h] at hβ; linarith only [hk, hβ]
    exact mul_right_cancel₀ n (by linarith only [hβ, hγ])
  refine hL (pentagonOrQuadrilateralOnAPathOfViews 7 _ ((1 : ℝ) • e + y₁ • f + z₁ • g) ((1 : ℝ) • e + y₂ • f + z₂ • g) ![1, 2, 5, 4, 6] _
    (by decide) (fin.image w) ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rintro u ⟨α, β, α0, β0, αβ, rfl⟩ hu
    have e1 : α • ((1 : ℝ) • e + y₁ • f + z₁ • g) + β • ((1 : ℝ) • e + y₂ • f + z₂ • g) = w β := by
      rw [hw]; obtain rfl : α = 1 - β := by linarith only [αβ]
      module
    rw [e1] at hu ⊢
    obtain ⟨W, t0⟩ := V β β0.le (by linarith)
    rcases lt_trichotomy (cut p q m a b d (y₁ + β * (y₂ - y₁)) (z₁ + β * (z₂ - z₁))) 0 with c | c | c
    · rw [hw]; exact .inl (outline_pent D W d0 t0 c)
    · exact absurd ⟨β, c, rfl⟩ hu
    · rw [hw]; exact .inr (outline_quad D W d0 t0 c)
  all_goals simp only [Matrix.cons_val, K, K', TiltedRoof.val]; linarith

end

section

open FoldedRoof (Dual)
open TiltedRoof (mul_bd)

variable {e f g : ℝ³} {r h s p q m a b d x y z : ℝ}

/-! ### An explicit region -/

/-- The hypotheses about the shape. -/
structure Box (r h s p q m a b d : ℝ) : Prop where
  r0 : 3 / 5 ≤ r
  r1 : r ≤ 4 / 5
  h0 : 0 ≤ h
  h1 : h ≤ 3 / 25
  rh : r + h ≤ 43 / 50
  s0 : 0 ≤ s
  s1 : s ≤ 3 / 20
  p0 : -(1 / 200) ≤ p
  p1 : p ≤ 1 / 200
  q0 : -(1 / 200) ≤ q
  q1 : q ≤ 1 / 200
  m0 : 0 < m
  m1 : m ≤ 1 / 1000
  d0 : 0 < d
  d1 : d ≤ 1 / 200
  a0 : 0 ≤ a
  a1 : a ≤ 4 / 5
  ab : a + 3 / 20 ≤ b
  b1 : b ≤ 3

/-- The hypotheses can be satisfied. -/
theorem box_example : Box (7 / 10) (1 / 20) (1 / 20) 0 0 (1 / 1000) (1 / 5) 1 (1 / 200) := by constructor <;> norm_num

theorem Box.basic (H : Box r h s p q m a b d) : Basic r s m := ⟨by linarith only [H.r0], by linarith [H.m1, H.s1], by linarith [H.m1,
  H.s0]⟩

theorem within_of {A B X Y : ℝ} (A0 : 9948 / 10000 ≤ A) (A1 : A ≤ 10052 / 10000) (B0 : -(52 / 10000) ≤ B) (B1 : B ≤ 52 / 10000)
    (h1 : X + Y ≤ 976 / 1000) (h2 : X - Y ≤ 976 / 1000) (h3 : -X + Y ≤ 976 / 1000) (h4 : -X - Y ≤ 976 / 1000) : Within A B X Y := by
  obtain ⟨u1, u2⟩ := mul_bd (by linarith only [A0] : -(52 / 10000) ≤ A - 1) (by linarith only [A1])
    (by linarith only [h2, h4] : -(976 / 1000) ≤ Y) (by linarith only [h1, h3])
  obtain ⟨u3, u4⟩ := mul_bd B0 B1 (by linarith only [h3, h4] : -(976 / 1000) ≤ X) (by linarith only [h1, h2])
  constructor <;> linarith

/-- The vertex `1` in the views `g + x e + y f`. -/
theorem corner_of {A B X Y : ℝ} (A0 : 9948 / 10000 ≤ A) (A1 : A ≤ 10052 / 10000) (B0 : -(52 / 10000) ≤ B) (B1 : B ≤ 52 / 10000) (d0 : 0 < d) (d1 : d ≤ 1 / 200)
    (X0 : -(1 / 10) ≤ X) (X1 : X ≤ 9 / 10) (XY : X + 1 / 20 ≤ Y) (XY' : -X + 1 / 20 ≤ Y) (Y1 : Y ≤ 31 / 10) :
    0 < (2 - A) * (1 - (-1 + d * Y)) + (1 - B) * (d * X) ∧ 0 < (2 - A) * Y + (1 + B) * X ∧ 0 < A * Y - (1 + B) * X ∧ 0 < A * (1 - (-1 + d * Y)) - (1 - B) * (d * X) := by
  obtain ⟨w1, w2⟩ := mul_bd (by linarith only [A0] : -(52 / 10000) ≤ A - 1) (by linarith only [A1])
    (by linarith only [d0, d1, XY, XY'] : -(31 / 10) ≤ Y) Y1
  obtain ⟨w3, w4⟩ := mul_bd B0 B1 (by linarith only [d0, d1, X0] : -(9 / 10) ≤ X) X1
  obtain ⟨w5, w6⟩ := mul_bd (by linarith only [d0, d1] : -(1 / 200) ≤ d) d1 (by linarith only [d0, d1, XY, w2,
    w3] : -(42 / 10) ≤ (2 - A) * Y - (1 - B) * X) (by linarith only [d0, d1, X0, Y1, w1, w4])
  obtain ⟨w7, w8⟩ := mul_bd (by linarith only [d0, d1] : -(1 / 200) ≤ d) d1 (by linarith only [d0, d1, XY', w1,
    w4] : -(42 / 10) ≤ A * Y + (1 - B) * X) (by linarith only [d0, d1, X1, Y1, w2, w3])
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [A1, d0, d1, w6, XY', w2, w3, XY, w1, w4, A0, w8]

/-- The views `g + x e + y f`. -/
theorem down_of (H : Box r h s p q m a b d) (h1 : x + y ≤ 1 / 10) (h2 : x - y ≤ 1 / 10) (h3 : -x + y ≤ 1 / 10) (h4 : -x - y ≤ 1 / 10) : Down r h s p q m a b d x y := by
  obtain ⟨r0, r1, h0, h1', rh, s0, s1, p0, p1, q0, q1, m0, m1, d0, d1, a0, a1, ab, b1⟩ := H
  obtain ⟨u1, u2⟩ := mul_bd (by linarith only [h3, h4] : -(1 / 10) ≤ x) (by linarith only [h1, h2])
    (by linarith only [m0, m1] : -(1 / 1000) ≤ m) m1
  obtain ⟨u3, u4⟩ := mul_bd (by linarith only [h2, h4] : -(1 / 10) ≤ y) (by linarith only [h1, h3])
    (by linarith only [m0, m1] : -(1 / 1000) ≤ m) m1
  have A0 : 9948 / 10000 ≤ 1 + p - x * m := by linarith only [p0, m0, m1, u2]
  have A1 : 1 + p - x * m ≤ 10052 / 10000 := by linarith only [p1, m0, m1, u1]
  have B0 : -(52 / 10000) ≤ q - y * m := by linarith only [q0, m0, m1, u4]
  have B1 : q - y * m ≤ 52 / 10000 := by linarith only [q1, m0, m1, u3]
  have v : ∀ c : ℝ, c ≤ 1 / 10 → c * (1 + s) ≤ 115 / 1000 ∧ c * (1 - s) ≤ 1 / 10 := fun c hc => by
    have w1 := mul_nonneg (by linarith only [hc] : 0 ≤ 1 / 10 - c) (by linarith only [s0, m0, m1] : 0 ≤ 1 + s)
    have w2 := mul_nonneg (by linarith only [hc] : 0 ≤ 1 / 10 - c) (by linarith only [s1] : 0 ≤ 1 - s)
    constructor <;> linarith only [s1, w1, s0, w2]
  obtain ⟨v1, v1'⟩ := v _ h1
  obtain ⟨v2, v2'⟩ := v _ h2
  obtain ⟨v3, v3'⟩ := v _ h3
  obtain ⟨v4, v4'⟩ := v _ h4
  have three := within_of (X := -r - x * (1 - s)) (Y := h - y * (1 - s)) A0 A1 B0 B1 (by linarith only [h4, r0, h1', m0, m1, v1])
    (by linarith only [h3, r0, h0, m0, m1, v2]) (by linarith only [rh, m0, m1, v2']) (by linarith only [r1, h0, m0, m1, v1'])
  have four := within_of (X := r - x * (1 + s)) (Y := -h - y * (1 + s)) A0 A1 B0 B1 (by linarith only [r1, h0, m0, m1, v4])
    (by linarith only [rh, m0, m1, v3]) (by linarith only [r0, h0, m0, m1, v2]) (by linarith only [r0, h1', m0, m1, v1])
  obtain ⟨o1, o2, o3, o4⟩ := corner_of (X := a + x) (Y := b + y) A0 A1 B0 B1 d0 d1 (by linarith only [h3, h4, a0])
    (by linarith only [h1, h2, a1]) (by linarith only [h2, ab]) (by linarith only [h4, a0, ab]) (by linarith only [h1, h3, b1])
  exact ⟨by linarith only [p0, m0, m1, u2], by linarith only [p1, m0, m1, u1], by linarith only [q0, m0, m1, u4],
    by linarith only [q1, m0, m1, u3], three, four, o1, o2, o3, o4⟩

theorem low_of {c v δ ζ S T : ℝ} (c0 : -v < c) (c1 : c < v) (v1 : v ≤ 166 / 1000) (δ0 : 0 < δ) (δ1 : δ ≤ 34 / 10) (ζ0 : 98 / 100 ≤ ζ)
    (s0 : -(48 / 100) ≤ S) (s1 : S ≤ 48 / 100) (t0 : -(212 / 10000) ≤ T) (t1 : T ≤ 212 / 10000) : Low c v δ ζ S T := by
  obtain ⟨u1, u2⟩ := mul_bd (by linarith only [c0, v1] : -(166 / 1000) ≤ c) (by linarith only [c1, v1]) t0 t1
  obtain ⟨u3, u4⟩ := mul_bd (by linarith only [c0, c1, v1, δ0] : -(34 / 10) ≤ δ) δ1 t0 t1
  have u5 := mul_nonneg (by linarith only [c0, c1] : 0 ≤ v) (by linarith only [c0, c1, v1, s1] : 0 ≤ 1 - S)
  have u6 := mul_nonneg (by linarith only [c0, c1] : 0 ≤ v) (by linarith only [c0, c1, v1, s0] : 0 ≤ 1 + S)
  have u7 := mul_nonneg (by linarith only [ζ0] : 0 ≤ ζ - 98 / 100) (by linarith only [c0, c1, v1, s0] : 0 ≤ 1 + S)
  constructor <;> linarith only [c0, c1, v1, s0, s1, t1, u2, u5, u1, u6, u3, u7]

theorem high_of {α β S T X Y : ℝ} (α0 : 0 ≤ α) (α1 : α ≤ 17 / 1000) (β0 : 0 ≤ β) (β1 : β ≤ 5 / 1000)
    (s0 : -(48 / 100) ≤ S) (s1 : S ≤ 48 / 100) (t0 : -(212 / 10000) ≤ T) (t1 : T ≤ 212 / 10000) (x0 : -(166 / 1000) ≤ X) (x1 : X ≤ 166 / 1000) (y0 : 83 / 100 ≤ Y) : High α β S T X Y := by
  have u1 := mul_nonneg (by linarith only [α1, s0] : 0 ≤ S + 1 - α - 1 / 2) (by linarith only [β0, y0] : 0 ≤ Y + β)
  have u2 := (mul_bd (by linarith only [β0, t0] : -(3 / 100) ≤ T + β) (by linarith only [β1, t1])
    (by linarith only [α1, x0] : -(12 / 10) ≤ X + 1 - α) (by linarith only [α0, x1])).2
  have u3 := mul_nonneg (by linarith only [s1] : 0 ≤ 1 - S - 1 / 2) (by linarith only [t1, y0] : 0 ≤ Y - T)
  have u4 := (mul_bd t0 t1 (by linarith only [s1, x0] : -(7 / 10) ≤ X - S) (by linarith only [s0, x1])).1
  constructor <;> linarith

/-- The views `e + y f + z g`. -/
theorem side_of (H : Box r h s p q m a b d) (y0 : -(47 / 100) ≤ y) (y1 : y ≤ 1 / 50) (z0 : -(1 / 50) ≤ z) (z1 : z ≤ 0) (l0 : -(s - r * z) < h + r * y) (l1 : h + r * y < s - r * z) :
    Side r h s p q m a b d y z ∧ 0 < m - z * (1 + p) := by
  obtain ⟨r0, r1, h0, h1, rh, s0, s1, p0, p1, q0, q1, m0, m1, d0, d1, a0, a1, ab, b1⟩ := H
  obtain ⟨u1, u2⟩ := mul_bd (by linarith only [y0] : -(47 / 100) ≤ y) (by linarith only [y1]) p0 p1
  obtain ⟨u3, u4⟩ := mul_bd z0 (by linarith only [z1, m0, m1]) p0 p1
  have rz := mul_nonneg (by linarith only [r0, m0, m1] : 0 ≤ r) (by linarith only [z1] : 0 ≤ -z)
  have rz' := mul_le_mul r1 (by linarith only [z0] : -z ≤ 1 / 50) (by linarith only [z1]) (by norm_num)
  have za := mul_nonneg (by linarith only [z1] : 0 ≤ -z) a0
  have za' := mul_le_mul (by linarith only [z0] : -z ≤ 1 / 50) a1 a0 (by norm_num)
  have ya := mul_nonneg (by linarith only [y0] : 0 ≤ y + 47 / 100) a0
  have ya' := mul_nonneg (by linarith only [y1] : 0 ≤ 1 / 50 - y) a0
  have δ0 : 0 < b - y * a := by linarith only [m0, m1, a0, ab, ya']
  have δ1 : b - y * a ≤ 34 / 10 := by linarith only [m0, m1, a1, b1, ya]
  have ζ0 : 98 / 100 ≤ 1 + z * a := by linarith only [m0, m1, za']
  have ζ1 : 1 + z * a ≤ 1 := by linarith only [za]
  have dδ := mul_pos d0 δ0
  have dδ' := mul_le_mul d1 δ1 δ0.le (by norm_num)
  have dζ := mul_pos d0 (by linarith only [m0, m1, za'] : 0 < 1 + z * a)
  have dζ' := mul_le_mul d1 ζ1 (by linarith only [m0, m1, za']) (by norm_num)
  have v1 : s - r * z ≤ 166 / 1000 := by linarith only [s1, rz']
  have t0 := mul_nonneg (by linarith only [z1] : 0 ≤ -z) (by linarith only [p0, m0, m1] : 0 ≤ 1 + p)
  exact ⟨⟨l0, l1, by linarith only [s1, m0, m1, rz'], δ0, by linarith only [m0, m1, dδ'], by linarith only [m0, m1, za'],
    low_of l0 l1 v1 δ0 δ1 ζ0 (by linarith only [y1, q0, m0, m1, u2]) (by linarith only [y0, q1, m0, m1, u1])
      (by linarith only [z1, m0, m1, u4]) (by linarith only [z0, m0, m1, u3]),
      low_of l0 l1 v1 δ0 δ1 ζ0 (by linarith only [y0, q0, m0, m1, u2]) (by linarith only [y1, q1, m0, m1, u1])
        (by linarith only [z0, m0, m1, u4]) (by linarith only [z1, m0, m1, u3]),
    high_of dδ.le (by linarith only [dδ']) dζ.le (by linarith only [dζ']) (by linarith only [y0, q0, m0, m1, u2])
      (by linarith only [y1, q1, m0, m1, u1]) (by linarith only [z0, m0, m1, u4]) (by linarith only [z1, m0, m1, u3])
      (by linarith only [l0, s1, rz']) (by linarith only [l1, s1, rz']) (by linarith),
    high_of dδ.le (by linarith) dζ.le (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith),
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) a0) (mul_pos (by linarith) (by linarith))⟩, by linarith⟩

/-- If `-z` is not much larger than `m + d / 2`, then `2` is above the line `15`. -/
theorem cut_pos (H : Box r h s p q m a b d) {k c : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 497 / 500) (c0 : 0 ≤ c) (c1 : c ≤ 12 / 25) (hz : z = -(k * m + c * d)) (y0 : -(47 / 100) ≤ y) (y1 : y ≤ 145 / 10000) :
    0 < cut p q m a b d y z := by
  obtain ⟨r0, r1, h0, h1, rh, s0, s1, p0, p1, q0, q1, m0, m1, d0, d1, a0, a1, ab, b1⟩ := H
  have w1 := mul_nonneg k0 m0.le
  have w2 := mul_nonneg c0 d0.le
  have w3 := mul_le_mul k1 m1 m0.le (by norm_num)
  have w4 := mul_le_mul c1 d1 d0.le (by norm_num)
  have za := mul_nonneg (by linarith only [hz, w1, w2] : 0 ≤ -z) a0
  have za' := mul_le_mul (by linarith only [hz, m0, m1, w3, w4] : -z ≤ 34 / 10000) a1 a0 (by norm_num)
  have yp := (mul_bd (by linarith only [y0] : -(47 / 100) ≤ y) (by linarith only [y1, m0, m1]) p0 p1).2
  have yp' := (mul_bd (by linarith only [y0] : -(47 / 100) ≤ y) (by linarith only [y1, m0, m1]) p0 p1).1
  have yp2 := mul_nonneg (by linarith only [y1] : 0 ≤ 145 / 10000 - y) (by linarith only [p1, m0, m1] : 0 ≤ 1 - p)
  have ya := mul_nonneg (by linarith only [y0] : 0 ≤ y + 47 / 100) a0
  have ya' := mul_nonneg (by linarith only [y1] : 0 ≤ 145 / 10000 - y) a0
  have δ0 : 0 < b - y * a := by linarith only [m0, m1, a0, ab, ya']
  have dδ := mul_pos d0 δ0
  have dδ' := mul_le_mul d1 (by linarith only [m0, m1, a1, b1, ya] : b - y * a ≤ 34 / 10) δ0.le (by norm_num)
  have T : -(4824 / 10000 * d) ≤ m - z * (p - 1) := by
    have e1 := mul_nonneg (mul_nonneg k0 m0.le) (by linarith only [p0] : 0 ≤ 1 / 200 + p)
    have e2 := mul_nonneg w2 (by linarith only [p0] : 0 ≤ 1 / 200 + p)
    have e3 := mul_nonneg (by linarith only [k1] : 0 ≤ 497 / 500 - k) m0.le
    have e4 := mul_nonneg (by linarith only [c1] : 0 ≤ 12 / 25 - c) d0.le
    rw [hz]; linarith only [m0, e1, e2, e3, e4]
  have g1 : 970 / 1000 ≤ (1 + z * a) * (1 - (q - y * (p - 1))) := by
    linarith [mul_nonneg (by linarith only [m0, m1, za'] : 0 ≤ 1 + z * a - 997 / 1000)
      (by linarith only [y1, q1, m0, m1, yp'] : 0 ≤ 1 - (q - y * (p - 1)))]
  have g2 := mul_le_mul_of_nonneg_left g1 d0.le
  have g3 := mul_nonneg (by linarith only [m0, m1, dδ'] : 0 ≤ 2 - d * (b - y * a))
    (by linarith only [T] : 0 ≤ m - z * (p - 1) + 4824 / 10000 * d)
  have g4 := mul_nonneg dδ.le d0.le
  rw [cut]; linarith only [d0, g2, g3, g4]

set_option maxHeartbeats 1600000 in
theorem ring_cross {ω R σ T K β : ℝ} (ω0 : -(96 / 10000) ≤ ω) (ω1 : ω ≤ 96 / 10000) (R0 : 49 / 100 ≤ R) (R1 : R ≤ 8 / 10) (σ0 : -(22 / 10000) ≤ σ) (σ1 : σ ≤ 15 / 100)
    (T0 : -(1 / 10000) ≤ T) (T1 : T ≤ 11 / 10000) (K0 : 0 ≤ K) (K1 : K ≤ 18 / 1000) (β0 : 0 ≤ β) (β1 : β ≤ 5 / 1000) (i : Fin 5) (j : Fin 7)
    (j1 : j ≠ (![1, 0, 4, 3, 2] : Fin 5 → Fin 7) i) (j2 : j ≠ (![1, 0, 4, 3, 2] : Fin 5 → Fin 7) (i + 1)) (j3 : ¬ (j = 6 ∧ (i = 0 ∨ i = 4))) :
    let S : Fin 7 → ℝ := ![1 + ω, -(91 / 100) + K, -1 + ω, -R, R, 91 / 100, -(91 / 100)]
    let T' : Fin 7 → ℝ := ![T, -(18 / 1000) - β, T, 1 - σ, 1 + σ, 18 / 1000, -(18 / 1000)]; let c : Fin 5 → Fin 7 := ![1, 0, 4, 3, 2]
    0 < (S (c (i + 1)) - S (c i)) * (T' j - T' (c i)) - (T' (c (i + 1)) - T' (c i)) * (S j - S (c i)) := by
  obtain ⟨a1, a1'⟩ := mul_bd ω0 ω1 (by linarith only [T0] : -(11 / 10000) ≤ T) T1
  obtain ⟨a2, a2'⟩ := mul_bd ω0 ω1 (by linarith only [β0] : -(5 / 1000) ≤ β) β1
  obtain ⟨a3, a3'⟩ := mul_bd ω0 ω1 (by linarith only [σ0] : -(15 / 100) ≤ σ) σ1
  obtain ⟨a4, a4'⟩ := mul_bd (by linarith only [K0] : -(18 / 1000) ≤ K) K1 (by linarith only [T0] : -(11 / 10000) ≤ T) T1
  obtain ⟨a5, a5'⟩ := mul_bd (by linarith only [K0] : -(18 / 1000) ≤ K) K1 (by linarith only [β0] : -(5 / 1000) ≤ β) β1
  obtain ⟨a6, a6'⟩ := mul_bd (by linarith only [K0] : -(18 / 1000) ≤ K) K1 (by linarith only [σ0] : -(15 / 100) ≤ σ) σ1
  obtain ⟨a7, a7'⟩ := mul_bd (by linarith only [R0] : -(8 / 10) ≤ R) R1 (by linarith only [T0] : -(11 / 10000) ≤ T) T1
  obtain ⟨a8, a8'⟩ := mul_bd (by linarith only [R0] : -(8 / 10) ≤ R) R1 (by linarith only [β0] : -(5 / 1000) ≤ β) β1
  revert j1 j2 j3
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem ring_of (H : Box r h s p q m a b d) : Ring (ringS (91 / 100) r h p q a b d) (ringT h s q m b d (18 / 1000)) (91 / 100) a b (18 / 1000) := by
  obtain ⟨r0, r1, h0, h1, rh, s0, s1, p0, p1, q0, q1, m0, m1, d0, d1, a0, a1, ab, b1⟩ := H
  have K0 := mul_nonneg d0.le (by linarith only [m0, m1, a0, ab] : 0 ≤ a + 91 / 100 * b)
  have K1 := mul_le_mul d1 (by linarith only [m0, m1, a1, b1] : a + 91 / 100 * b ≤ 354 / 100) (by linarith only [m0, m1, a0, ab])
    (by norm_num)
  have β0 := mul_nonneg d0.le (by linarith only [m0, m1, b1] : 0 ≤ 1 - b * (18 / 1000))
  have β1 := mul_le_mul d1 (by linarith only [m0, m1, a0, ab] : 1 - b * (18 / 1000) ≤ 1) (by linarith only [m0, m1, b1]) (by norm_num)
  obtain ⟨ω, hω⟩ : ∃ ω, ω = p + 91 / 100 * q := ⟨_, rfl⟩
  have ω0 : -(96 / 10000) ≤ ω := by linarith only [p0, q0, m0, m1, hω]
  have ω1 : ω ≤ 96 / 10000 := by linarith only [p1, q1, m0, m1, hω]
  have eS : ringS (91 / 100) r h p q a b d = ![1 + ω, -(91 / 100) + d * (a + 91 / 100 * b), -1 + ω, -(r - 91 / 100 * h), r - 91 / 100 * h, 91 / 100, -(91 / 100)] := by
    rw [ringS, hω, add_assoc, add_assoc]
  have k2 : 0 < (91 / 1000 - ω + d * (a + 91 / 100 * b) - 1 / 1000) * (1 - b * (18 / 1000)) - (m + q * (18 / 1000) + 18 / 1000 + d * (1 - b * (18 / 1000))) * (a + 91 / 100 * b) := by
    have e : (91 / 1000 - ω + d * (a + 91 / 100 * b) - 1 / 1000) * (1 - b * (18 / 1000)) - (m + q * (18 / 1000) + 18 / 1000 + d * (1 - b * (18 / 1000))) * (a + 91 / 100 * b) =
      (9 / 100 - ω) * (1 - b * (18 / 1000)) - (m + q * (18 / 1000) + 18 / 1000) * (a + 91 / 100 * b) := by ring
    rw [e]
    have w1 := mul_nonneg (by linarith only [p1, q1, m0, m1, hω] : 0 ≤ 9 / 100 - ω - 804 / 10000)
      (by linarith only [m0, m1, b1] : 0 ≤ 1 - b * (18 / 1000))
    have w2 := mul_nonneg (by linarith only [q1, m0, m1] : 0 ≤ 191 / 10000 - (m + q * (18 / 1000) + 18 / 1000))
      (by linarith only [m0, m1, a0, ab] : 0 ≤ a + 91 / 100 * b)
    linarith only [m0, m1, a1, b1, w1, w2]
  have k1 : 0 < (191 / 100 + ω - d * (a + 91 / 100 * b)) * (1 - b * (18 / 1000)) + (m + q * (18 / 1000) + 18 / 1000 + d * (1 - b * (18 / 1000))) * (a + 91 / 100 * b) :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith only [p0, q0, m0, m1, K1, hω]) (by linarith only [m0, m1, b1]))
      (mul_nonneg (by linarith only [q0, m0, m1, β0]) (by linarith only [m0, m1, a0, ab]))
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · rw [eS, ringT]
    obtain ⟨R, hR⟩ : ∃ R, R = r - 91 / 100 * h := ⟨_, rfl⟩
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = s - h * (18 / 1000) := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T, T = m + q * (18 / 1000) := ⟨_, rfl⟩
    rw [← hR, ← hσ, ← hT]
    exact ring_cross ω0 ω1 (by linarith only [r0, h1, m0, m1, hR]) (by linarith only [r1, h0, hR]) (by linarith only [h1, s0, m0, m1, hσ])
      (by linarith only [h0, s1, hσ])
      (by linarith only [q0, m0, m1, hT]) (by linarith only [q1, m0, m1, hT]) K0 (by linarith only [m0, m1, K1]) β0
        (by linarith only [β1]) i j
  · rw [eS, ringT]; simp only [Matrix.cons_val]; linarith only [k1]
  · rw [eS, ringT]; simp only [Matrix.cons_val]; linarith only [k2]

/-! ### The inequalities for the products -/

variable {E C F P Q G M X Y Z u S D : ℝ}

theorem sm {u v A : ℝ} (h1 : -A ≤ u) (h2 : u ≤ A) : -(A * |v|) ≤ u * v ∧ u * v ≤ A * |v| := by
  have := (abs_mul u v).trans_le (mul_le_mul_of_nonneg_right (abs_le.2 ⟨h1, h2⟩) (abs_nonneg v))
  exact abs_le.1 this

theorem bound (H : Box r h s p q m a b d) (hX : |X| + |Y| ≤ p * X + q * Y + M) : 995 / 1000 * (|X| + |Y|) ≤ M := by
  linarith only [hX, (sm (v := X) H.p0 H.p1).2, (sm (v := Y) H.q0 H.q1).2]

/-- The inequalities from the views `g`, `g ± e / 10`, `g ± f / 10`. -/
structure Above (E C F P Q : ℝ) : Prop where
  PQ : |P| + |Q| ≤ 10051 / 10000
  EC : E + |C| ≤ 1006 / 100
  CF : |C| + F ≤ 1006 / 100
  mix : P + E / 10 - Q - C / 10 ≤ 10052 / 10000

/-- The inequality from the ring. -/
theorem ring_metric (H : Box r h s p q m a b d) (A : Above E C F P Q) (E0 : 0 ≤ E) (F0 : 0 ≤ F) (M : m * G = 1)
    (hX : X = -(91 / 100) * E + C - 18 / 1000 * P) (hY : Y = -(91 / 100) * C + F - 18 / 1000 * Q) (hZ : Z = -(91 / 100) * P + Q - 18 / 1000 * G)
    (R : (r - 1 - p) * X - (h + q) * Y + (1 + s - m) * Z < 0 → (1 - r - p) * X + (h - q) * Y + (1 - s - m) * Z < 0 → 0 ≤ (1 + p - d * a) * X + (1 + q - d * b) * Y + (m + d) * Z)
    {c : ℝ} (c0 : 0 ≤ c) (hc : C ≤ c) : 9018 / 10000 * E ≤ 1005 / 1000 * F + 1132 / 10000 * c + 13 / 10000 := by
  obtain ⟨r0, r1, h0, h1, rh, s0, s1, p0, p1, q0, q1, m0, m1, d0, d1, a0, a1, ab, b1⟩ := H
  obtain ⟨PQ, EC, CF, -⟩ := A
  have P1 := neg_abs_le P
  have P2 := le_abs_self P
  have Q1 := neg_abs_le Q
  have Q2 := le_abs_self Q
  have C1 := neg_abs_le C
  have C2 := le_abs_self C
  have P3 := abs_nonneg P
  have Q3 := abs_nonneg Q
  have G1 : 1000 ≤ G := by
    by_contra k
    have := mul_lt_mul_of_pos_left (not_le.1 k) m0
    linarith only [M, m1, this]
  have Z1 : Z ≤ -(1699 / 100) := by linarith only [hZ, m0, m1, PQ, P1, P2, Q2, G1]
  have XY : |X| + |Y| ≤ 193 / 10 := by
    rcases abs_cases X with ⟨c1, -⟩ | ⟨c1, -⟩ <;> rcases abs_cases Y with ⟨c2, -⟩ | ⟨c2, -⟩ <;> rw [c1, c2] <;> linarith
  have X3 := abs_nonneg X
  have Y3 := abs_nonneg Y
  have R := R (by
    linarith [(sm (v := X) (by linarith only [r0, p1] : -(405 / 1000) ≤ r - 1 - p) (by linarith only [r1, p0, m0, m1])).2, (sm (v := Y)
      (by linarith only [h0, q0, m0, m1] : -(405 / 1000) ≤ h + q) (by linarith only [h1, q1, m0, m1])).1,
      mul_nonneg (by linarith only [s0, m0, m1] : 0 ≤ 1 + s - m - 849 / 1000)
        (by linarith only [hZ, m0, m1, PQ, P1, P2, Q2, G1] : 0 ≤ -Z)]) (by
    linarith [(sm (v := X) (by linarith only [r1, p1, m0, m1] : -(405 / 1000) ≤ 1 - r - p) (by linarith only [r0, p0])).2, (sm (v := Y)
      (by linarith only [h0, q1, m0, m1] : -(405 / 1000) ≤ h - q) (by linarith only [h1, q0, m0, m1])).2,
      mul_nonneg (by linarith only [s1, m1] : 0 ≤ 1 - s - m - 849 / 1000) (by linarith only [hZ, m0, m1, PQ, P1, P2, Q2, G1] : 0 ≤ -Z)])
  have da := mul_nonneg d0.le a0
  have da' := mul_le_mul d1 a1 a0 (by norm_num)
  have db := mul_nonneg d0.le (by linarith : 0 ≤ b)
  have db' := mul_le_mul d1 b1 (by linarith) (by norm_num)
  obtain ⟨U, hU⟩ : ∃ U, U = 1 + p - d * a := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + q - d * b := ⟨_, rfl⟩
  rw [← hU, ← hV, hX, hY] at R
  have dZ := mul_nonneg d0.le (by linarith : 0 ≤ -Z)
  have mZ : m * Z ≤ 11 / 10000 - 18 / 1000 := by
    have : m * Z = m * (-(91 / 100) * P + Q) - 18 / 1000 := by rw [hZ]; linear_combination -(18 / 1000) * M
    rw [this]
    linarith [mul_nonneg m0.le (by linarith : 0 ≤ 10051 / 10000 - (-(91 / 100) * P + Q))]
  have UP := (sm (v := P) (by linarith : -(1005 / 1000) ≤ U) (by linarith)).1
  have VQ := (sm (v := Q) (by linarith : -(1005 / 1000) ≤ V) (by linarith)).1
  have UE := mul_nonneg (by linarith : 0 ≤ U - 991 / 1000) E0
  have VF := mul_nonneg (by linarith : 0 ≤ 1005 / 1000 - V) F0
  have UC := mul_nonneg (by linarith : 0 ≤ U - 91 / 100 * V) (by linarith : 0 ≤ c - C)
  have UC' := mul_nonneg (by linarith : 0 ≤ 1132 / 10000 - (U - 91 / 100 * V)) c0
  linarith

theorem slope (r0 : 3 / 5 ≤ r) (r1 : r ≤ 4 / 5) (h0 : 0 ≤ h) (h1 : h ≤ 3 / 25) (rh : r + h ≤ 43 / 50) (u0 : 0 ≤ u) (hu : r * u = h) (F4 : 2 / 5 ≤ F) (E1 : E ≤ 115 / 100 * F)
    (Y2 : Y ≤ 11 / 1000 * F) (eC : C = u * F + Y) (g5 : -(112 / 10000) + (E - C) / 10 + (1 - u) * F ≤ r * E - h * C + (1 - h) * Y + 1 / 1000) : False := by
  have g6 := mul_nonneg (by linarith only [r0] : 0 ≤ r - 1 / 10) (by linarith only [E1] : 0 ≤ 115 / 100 * F - E)
  have g7 := mul_nonneg (by linarith only [h1] : 0 ≤ 11 / 10 - 2 * h) (by linarith only [Y2] : 0 ≤ 11 / 1000 * F - Y)
  have g8 := mul_nonneg h0 (by linarith only [F4] : 0 ≤ F)
  have huF := mul_nonneg (mul_nonneg h0 u0) (by linarith only [F4] : 0 ≤ F)
  have g10 : (1 - u) * F ≤ ((r - 1 / 10) * (115 / 100) + 1 / 10 * u + 121 / 10000 + 305 / 10000) * F := by
    rw [eC] at g5; linarith only [F4, g5, g6, g7, g8, huF]
  have g11 : 1 - u ≤ (r - 1 / 10) * (115 / 100) + 1 / 10 * u + 121 / 10000 + 305 / 10000 :=
    le_of_mul_le_mul_right g10 (by linarith only [F4])
  have g12 := mul_le_mul_of_nonneg_left g11 (by linarith only [r0] : 0 ≤ r)
  have g14 : r - 11 / 10 * h ≤ r * ((r - 1 / 10) * (115 / 100) + 426 / 10000) := by linarith only [hu, g12]
  rcases le_total r (74 / 100) with c | c
  · linarith only [h1, hu, g12, c, mul_nonneg (by linarith only [r0] : 0 ≤ r - 3 / 5) (by linarith only [c] : 0 ≤ 74 / 100 - r)]
  · linarith only [h1, rh, hu, g12, mul_nonneg (by linarith only [c] : 0 ≤ r - 74 / 100) (by linarith only [r1] : 0 ≤ 4 / 5 - r)]

/-- The bounds from the two views next to `e - u f`, with `X = E - u C`, `Y = C - u F`, `D = P - u Q`. -/
theorem center (H : Box r h s p q m a b d) (A : Above E C F P Q) (F0 : 0 ≤ F) (hC : |C| ≤ (E + F) / 2) (u0 : 0 ≤ u) (u1 : u ≤ 1 / 5) (hu : r * u = h)
    (R : ∀ c, 0 ≤ c → C ≤ c → 9018 / 10000 * E ≤ 1005 / 1000 * F + 1132 / 10000 * c + 13 / 10000)
    (hX : X = E - u * C) (hY : Y = C - u * F) (hD : D = P - u * Q)
    (h1 : 0 ≤ d * (a * X + b * Y - D) - 2 * Y) (h2 : 0 ≤ a * X + b * Y - D) (h3 : 0 ≤ r * X + (1 - h) * Y + (1 + s) * (D - 497 / 500) + 1 / 1000) :
    2 / 5 ≤ F ∧ E ≤ 115 / 100 * F ∧ Y ≤ 11 / 1000 * F ∧ 0 < F + Q := by
  obtain ⟨r0, r1, h0, h1', rh, s0, s1, p0, p1, q0, q1, m0, m1, d0, d1, a0, a1, ab, b1⟩ := H
  obtain ⟨PQ, EC, CF, mix⟩ := A
  have uQ := sm (v := Q) (by linarith only [u0, m0, m1] : -(1 / 5) ≤ u) u1
  have uC := sm (v := C) (by linarith only [u0, m0, m1] : -(1 / 5) ≤ u) u1
  have Q3 := abs_nonneg Q
  have D1 : -(10051 / 10000) ≤ D := by linarith only [hD, PQ, uQ, neg_abs_le P, uQ.2]
  have db := mul_nonneg d0.le (by linarith only [m0, m1, a0, ab] : 0 ≤ b)
  have db' := mul_le_mul d1 b1 (by linarith only [m0, m1, a0, ab]) (by norm_num)
  have Y1 : ∀ c, 0 ≤ c → X ≤ c → Y ≤ 253 / 100000 * (4 / 5 * c + 10051 / 10000) := fun c c0 hc => by
    by_contra k
    have aX := mul_nonneg a0 (by linarith only [hc] : 0 ≤ c - X)
    have ac := mul_nonneg (by linarith only [a1] : 0 ≤ 4 / 5 - a) c0
    have t := mul_nonneg d0.le (by linarith only [D1, aX, ac] : 0 ≤ 4 / 5 * c + 10051 / 10000 - (a * X - D))
    have t' := mul_nonneg (by linarith only [d1] : 0 ≤ 1 / 200 - d) (by linarith only [m0, m1, c0] : 0 ≤ 4 / 5 * c + 10051 / 10000)
    have t2 := mul_nonneg (by linarith only [db'] : 0 ≤ 3 / 200 - d * b) (by linarith only [m0, m1, c0, k] : 0 ≤ Y)
    linarith only [h1, m0, m1, c0, k, t, t', t2]
  have X6 : 3 / 5 ≤ X := by
    by_contra k
    have y1 := Y1 (3 / 5) (by norm_num) (by linarith only [k])
    have t1 := mul_nonneg a0 (by linarith only [k] : 0 ≤ 3 / 5 - X)
    have t2 := mul_nonneg (by linarith only [m0, m1, a0, ab] : 0 ≤ b) (by linarith only [m0, m1, y1] : 0 ≤ 4 / 1000 - Y)
    have D2 : D ≤ 4925 / 10000 := by linarith only [h2, m0, m1, a1, b1, t1, t2]
    have t3 := mul_nonneg s0 (by linarith only [h2, m0, m1, a1, b1, t1, t2] : 0 ≤ 497 / 500 - D)
    have t4 := mul_nonneg (by linarith only [r0, m0, m1] : 0 ≤ r) (by linarith only [k] : 0 ≤ 3 / 5 - X)
    have t5 := mul_nonneg (by linarith only [h1', m0, m1] : 0 ≤ 1 - h) (by linarith only [m0, m1, y1] : 0 ≤ 4 / 1000 - Y)
    linarith only [h2, h3, r1, h0, m0, m1, a1, b1, t1, t2, t3, t4, t5]
  have R1 := R |C| (abs_nonneg C) (le_abs_self C)
  have F4 : 2 / 5 ≤ F := by linarith only [hC, hX, m0, m1, uC, X6, R1]
  have Y2 : Y ≤ 11 / 1000 * F := by linarith only [hC, hX, m0, m1, uC, X6, R1, Y1 X (by linarith only [m0, m1, X6]) le_rfl]
  have uF := mul_nonneg (by linarith : 0 ≤ 1 / 5 - u) F0
  have E1 : E ≤ 115 / 100 * F := by linarith [R (211 / 1000 * F) (by linarith) (by linarith)]
  refine ⟨F4, E1, Y2, ?_⟩
  by_contra k
  have g1 := mul_nonneg (by linarith : 0 ≤ 1 - u) (by linarith : 0 ≤ -(F + Q))
  -- `W` is at most `497/500 - D`
  obtain ⟨W, hW⟩ : ∃ W, W = -(112 / 10000) + (E - C) / 10 + (1 - u) * F := ⟨_, rfl⟩
  have g2 : W ≤ 497 / 500 - D := by linarith
  have g3 : 0 ≤ W := by linarith [le_abs_self C]
  have g4 := mul_nonneg s0 (by linarith : 0 ≤ 497 / 500 - D)
  have g5 : W ≤ r * X + (1 - h) * Y + 1 / 1000 := by linarith
  have rX : r * X = r * E - h * C := by rw [hX]; linear_combination -C * hu
  have eC : C = u * F + Y := by linarith
  rw [rX] at g5
  exact slope r0 r1 h0 h1' rh u0 hu F4 E1 Y2 eC (by linarith)

/-- The first view of the path if the tilt is small. Here `X`, `Y`, `Z` belong to the view `e + (-u + S + L) f - L g`. -/
theorem start (H : Box r h s p q m a b d) (A : Above E C F P Q) (F4 : 2 / 5 ≤ F) (E1 : E ≤ 115 / 100 * F) (u0 : 0 ≤ u) (u1 : u ≤ 1 / 5) (hY₀ : C - u * F ≤ 11 / 1000 * F) (S0 : 0 ≤ S)
    (S1 : S ≤ 11 / 1000) {L : ℝ} (L0 : 12 / 25 * d ≤ L) (L1 : L ≤ 34 / 10000) (hX : X = E + (-u + S + L) * C - L * P) (hY : Y = C + (-u + S + L) * F - L * Q)
    (h1 : 0 ≤ d * (a * X + b * Y - Z) - 2 * Y) (h3 : 0 ≤ r * X - h * Y + (1 + s) * Z + Y) : C - (u + S + L) * F - L * Q < 0 := by
  obtain ⟨r0, r1, h0, h1', rh, s0, s1, p0, p1, q0, q1, m0, m1, d0, d1, a0, a1, ab, b1⟩ := H
  obtain ⟨PQ, -⟩ := A
  have P3 := abs_nonneg P
  have Q3 := abs_nonneg Q
  have L2 : 0 ≤ L := by linarith only [L0, d0]
  by_contra k
  have LQ := sm (v := Q) (by linarith only [L0, d0] : -L ≤ L) le_rfl
  have LP := sm (v := P) (by linarith only [L0, d0] : -L ≤ L) le_rfl
  have LP' := mul_nonneg L2 (by linarith only [PQ, Q3] : 0 ≤ 10051 / 10000 - |P|)
  have LQ' := mul_nonneg L2 (by linarith only [PQ, P3] : 0 ≤ 10051 / 10000 - |Q|)
  have t1 := mul_nonneg (by linarith only [u0, S0, L0, d0] : 0 ≤ u + S + L) (by linarith only [F4, m0, m1] : 0 ≤ F)
  have C0 : -(10051 / 10000 * L) ≤ C := by linarith only [k, LQ, LQ', t1]
  have uF := mul_nonneg (by linarith only [u1] : 0 ≤ 1 / 5 - u) (by linarith only [F4, m0, m1] : 0 ≤ F)
  have C1 : C ≤ 211 / 1000 * F := by linarith only [hY₀, uF]
  have X1 : X ≤ 117 / 100 * F := by
    have : (-u + S + L) * C ≤ 144 / 10000 * (211 / 1000 * F) + 1 / 5 * (10051 / 10000 * L) := by
      rcases le_total 0 (-u + S + L) with c | c
      · linarith only [L0, d0, mul_nonneg c (by linarith only [hY₀, uF] : 0 ≤ 211 / 1000 * F - C),
          mul_nonneg (by linarith only [u0, S1, L1] : 0 ≤ 144 / 10000 - (-u + S + L))
          (by linarith only [F4, m0, m1] : 0 ≤ 211 / 1000 * F)]
      · linarith [mul_nonneg (by linarith only [c] : 0 ≤ -(-u + S + L)) (by linarith only [k, LQ, LQ', t1] : 0 ≤ C + 10051 / 10000 * L),
          mul_nonneg (by linarith only [u1, S0, L0, d0] : 0 ≤ 1 / 5 + (-u + S + L)) L2]
    linarith
  have SF := mul_nonneg (by linarith : 0 ≤ S + L) (by linarith : 0 ≤ F)
  have Y0 : 2 * ((S + L) * F) ≤ Y := by linarith
  have aX := mul_nonneg a0 (by linarith : 0 ≤ 117 / 100 * F - X)
  have aF := mul_nonneg (by linarith : 0 ≤ 4 / 5 - a) (by linarith : 0 ≤ F)
  have rX := mul_nonneg (by linarith : 0 ≤ r) (by linarith : 0 ≤ 117 / 100 * F - X)
  have rF := mul_nonneg (by linarith : 0 ≤ 4 / 5 - r) (by linarith : 0 ≤ F)
  have hY' := mul_nonneg h0 (by linarith : 0 ≤ Y)
  have bY := mul_nonneg (by linarith : 0 ≤ 3 - b) (by linarith : 0 ≤ Y)
  have Z1 : -Z ≤ 936 / 1000 * F + Y := by
    rcases le_total 0 Z with c | c
    · linarith
    · linarith [mul_nonneg s0 (by linarith : 0 ≤ -Z)]
  have t2 := mul_nonneg d0.le (by linarith : 0 ≤ 1872 / 1000 * F + 4 * Y - (a * X + b * Y - Z))
  have t3 := mul_nonneg (by linarith : 0 ≤ 1 / 200 - d) (by linarith : 0 ≤ Y)
  have t4 := mul_nonneg (by linarith : 0 ≤ S + L - 12 / 25 * d) (by linarith : 0 ≤ F)
  have t5 := mul_pos d0 (by linarith : 0 < F)
  linarith

/-! ### The proof -/

set_option maxHeartbeats 1600000 in
theorem box_locallyRupert (D : Dual e f g) (H : Box r h s p q m a b d) (M : m * ⟪g, g⟫ = 1) : IsLocallyRupert (univ.image (tiltedRoof e f g r h (-s) p q m a b d)) := by
  by_contra hL
  have B := H.basic
  obtain ⟨r0, r1, h0, h1, rh, s0, s1, p0, p1, q0, q1, m0, m1, d0, d1, a0, a1, ab, b1⟩ := id H
  have E0 : 0 ≤ ⟪e, e⟫ := real_inner_self_nonneg
  have F0 : 0 ≤ ⟪f, f⟫ := real_inner_self_nonneg
  have hC : |⟪e, f⟫| ≤ (⟪e, e⟫ + ⟪f, f⟫) / 2 := by
    have c1 : 0 ≤ ⟪e + f, e + f⟫ := real_inner_self_nonneg
    have c2 : 0 ≤ ⟪e - f, e - f⟫ := real_inner_self_nonneg
    rw [real_inner_add_add_self] at c1
    rw [real_inner_sub_sub_self] at c2
    exact abs_le.2 ⟨by linarith only [c1], by linarith only [c2]⟩
  have ring := ring_row D d0 hL (ring_of H) rfl rfl rfl
  have down : ∀ x y : ℝ, x + y ≤ 1 / 10 → x - y ≤ 1 / 10 → -x + y ≤ 1 / 10 → -x - y ≤ 1 / 10 → _ := fun x y k1 k2 k3 k4 =>
    bound H ((down_rows D B m0 d0 hL (down_of H k1 k2 k3 k4) rfl rfl rfl).trans_eq (by rw [mul_add m, M]))
  have closed := fun y z y' z' V => side_closed (y := y) (z := z) (y' := y') (z' := z') D B m0 d0 hL V rfl rfl rfl
  have side := fun y z V t k => side_rows (y := y) (z := z) D B m0 d0 hL V t k rfl rfl rfl
  have way := fun y₁ z₁ y₂ z₂ V k => path (y₁ := y₁) (z₁ := z₁) (y₂ := y₂) (z₂ := z₂) D d0 hL V k rfl rfl rfl rfl rfl rfl
  clear hL
  generalize ⟪e, e⟫ = E at *
  generalize ⟪e, f⟫ = C at *
  generalize ⟪f, f⟫ = F at *
  generalize ⟪e, g⟫ = P at *
  generalize ⟪f, g⟫ = Q at *
  generalize ⟪g, g⟫ = G at *
  have A : Above E C F P Q := by
    have d0' := down 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have d1' := down (1 / 10) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have d2' := down (-(1 / 10)) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have d3' := down 0 (1 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have d4' := down 0 (-(1 / 10)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [zero_mul, zero_add, add_zero, mul_zero] at d0' d1' d2' d3' d4'
    have PQ : |P| + |Q| ≤ 10051 / 10000 := by linarith only [m0, m1, d0']
    have mP := sm (v := P) (by linarith only [m0, m1] : -(1 / 1000) ≤ m) m1
    have mQ := sm (v := Q) (by linarith only [m0, m1] : -(1 / 1000) ≤ m) m1
    have P3 := abs_nonneg P
    have Q3 := abs_nonneg Q
    have t1 := abs_le.1 (le_refl |1 / 10 * E + P|)
    have t2 := abs_le.1 (le_refl |-(1 / 10) * E + P|)
    have t3 := abs_le.1 (le_refl |1 / 10 * C + Q|)
    have t4 := abs_le.1 (le_refl |-(1 / 10) * C + Q|)
    have t5 := abs_le.1 (le_refl |1 / 10 * C + P|)
    have t6 := abs_le.1 (le_refl |-(1 / 10) * C + P|)
    have t7 := abs_le.1 (le_refl |1 / 10 * F + Q|)
    have t8 := abs_le.1 (le_refl |-(1 / 10) * F + Q|)
    refine ⟨PQ, ?_, ?_, by linarith only [m0, m1, d0', d1', mP, mQ, t1.2, t3.1]⟩
    · rcases abs_cases C with ⟨c, -⟩ | ⟨c, -⟩ <;> rw [c] <;> linarith only [m0, m1, d1', d2', t1.2, t2.1, t3.1, t3.2, t4.1, t4.2]
    · rcases abs_cases C with ⟨c, -⟩ | ⟨c, -⟩ <;> rw [c] <;> linarith only [m0, m1, d3', d4', t7.2, t8.1, t5.1, t5.2, t6.1, t6.2]
  obtain ⟨u, hu⟩ : ∃ u, r * u = h := ⟨h / r, by field_simp⟩
  obtain ⟨S, hS⟩ : ∃ S, r * S = s := ⟨s / r, by field_simp⟩
  have u0 : 0 ≤ u := le_of_mul_le_mul_left (by linarith only [h0, hu] : r * 0 ≤ r * u) B.r0
  have S0 : 0 ≤ S := le_of_mul_le_mul_left (by linarith only [s0, hS] : r * 0 ≤ r * S) B.r0
  have u1 : u ≤ 1 / 5 := le_of_mul_le_mul_left (by linarith only [r0, h1, hu] : r * u ≤ r * _) B.r0
  have uS : u + S ≤ 45 / 100 := le_of_mul_le_mul_left (by linarith only [r0, h1, s1, hu, hS] : r * (u + S) ≤ r * _) B.r0
  have P1 := neg_abs_le P
  have P2 := le_abs_self P
  have Q1 := neg_abs_le Q
  have Q2 := le_abs_self Q
  have P3 := abs_nonneg P
  have Q3 := abs_nonneg Q
  have PQ := A.PQ
  -- the two views next to `e - u f`
  have c1 := closed (-u) 0 0 (-(497 / 500 * m)) fun ε ε0 ε1 => by
    have w1 := mul_pos ε0 m0
    have w2 := mul_nonneg (by linarith only [ε1] : 0 ≤ 1 - ε) m0.le
    have w3 := mul_pos B.r0 w1
    obtain ⟨V, t⟩ := side_of (y := -u + ε * 0) (z := 0 + ε * -(497 / 500 * m)) H (by linarith only [m0, m1, u1])
      (by linarith only [m0, m1, u0]) (by linarith only [m0, m1, w2]) (by linarith only [w1]) (by linarith only [s0, hu, w3])
      (by linarith only [s0, hu, w3])
    exact ⟨V, t, cut_pos H (k := ε * (497 / 500)) (c := 0) (by linarith only [ε0]) (by linarith only [ε1]) le_rfl (by norm_num) (by ring)
      (by linarith only [m0, m1, u1]) (by linarith only [m0, m1, u0])⟩
  have w3 := mul_pos B.r0 m0
  obtain ⟨V2, t2⟩ := side_of (y := -u) (z := -(497 / 500 * m)) H (by linarith only [m0, m1, u1]) (by linarith only [m0, m1, u0])
    (by linarith only [m0, m1]) (by linarith only [m0]) (by linarith only [s0, hu, w3]) (by linarith only [s0, hu, w3])
  have c2 := (side _ _ V2 t2 (cut_pos H (k := 497 / 500) (c := 0) (by norm_num) le_rfl le_rfl (by norm_num) (by ring)
    (by linarith only [m0, m1, u1]) (by linarith only [m0, m1, u0]))).2.2
  obtain ⟨F4, E1, Y1, FQ⟩ := center H A F0 hC u0 u1 hu (fun c c0 hc => ring_metric H A E0 F0 M rfl rfl rfl (fun k1 k2 => ring k1 k2) c0 hc) rfl rfl rfl
    (c1.1.trans_eq (by ring)) (c1.2.1.trans_eq (by ring)) (by
      have rP := (sm (v := P) (by linarith only [r0, m0, m1] : -1 ≤ r) (by linarith only [r1, m0, m1])).1
      have hQ := (sm (v := Q) (by linarith only [h1, m0, m1] : -1 ≤ 1 - h) (by linarith only [h0])).1
      have := mul_nonneg m0.le (by linarith only [PQ, rP, hQ] : 0 ≤ 10051 / 10000 + (r * P + (1 - h) * Q))
      have M2 : (1 + s) * (m * G) = 1 + s := by rw [M, mul_one]
      linarith only [m0, m1, c2, this, M2])
  -- the first view of the path
  obtain ⟨L, L0, L1, cut, YL⟩ : ∃ L, 0 < L ∧ L ≤ 34 / 10000 ∧ (∀ y, -(47 / 100) ≤ y → y ≤ 145 / 10000 → 0 < cut p q m a b d y (-L)) ∧ C - (u + S + L) * F - L * Q < 0 := by
    rcases le_total (11 / 1000) S with c | c
    · refine ⟨497 / 500 * m, by linarith only [m0], by linarith only [m0, m1], fun y y0 y1 => cut_pos H (k := 497 / 500) (c := 0)
        (by norm_num) le_rfl le_rfl (by norm_num) (by ring) y0 y1, ?_⟩
      linarith only [Y1, mul_pos m0 FQ, mul_nonneg (by linarith only [c] : 0 ≤ S - 11 / 1000) F0]
    · have cp : ∀ y, -(47 / 100) ≤ y → y ≤ 145 / 10000 → 0 < cut p q m a b d y (-(497 / 500 * m + 12 / 25 * d)) := fun y y0 y1 =>
        cut_pos H (k := 497 / 500) (c := 12 / 25) (by norm_num) le_rfl (by norm_num) le_rfl rfl y0 y1
      obtain ⟨L, hL⟩ : ∃ L, L = 497 / 500 * m + 12 / 25 * d := ⟨_, rfl⟩
      rw [← hL] at cp
      have L0 : 0 < L := by linarith only [m0, d0, hL]
      have c3 := closed (-u + S + L) (-L) (-(S + L)) 0 fun ε ε0 ε1 => by
        have w1 := mul_pos B.r0 (mul_pos ε0 L0)
        have w2 := mul_nonneg B.r0.le (mul_nonneg ε0.le S0)
        have w4 := mul_nonneg (by linarith only [ε1] : 0 ≤ 1 - ε) (by linarith only [m0, d0, S0, hL] : 0 ≤ S + L)
        have w5 := mul_nonneg ε0.le (by linarith only [m0, d0, S0, hL] : 0 ≤ S + L)
        have w6 := mul_nonneg B.r0.le w4
        have w7 := mul_pos B.r0 L0
        have ez : -L + ε * 0 = -L := by ring
        obtain ⟨V, t⟩ := side_of (y := -u + S + L + ε * -(S + L)) (z := -L + ε * 0) H (by linarith only [m0, m1, u1, w4])
          (by linarith only [m0, m1, d1, u0, c, hL, w5]) (by linarith only [m0, m1, d1, hL]) (by linarith only [m0, d0, hL])
          (by linarith only [hu, hS, w1, w2, w6]) (by linarith only [hu, hS, w1, w2])
        exact ⟨V, t, by rw [ez]; exact cp _ (by linarith only [m0, m1, u1, w4]) (by linarith only [m0, m1, d1, u0, c, hL, w5])⟩
      exact ⟨L, L0, by linarith only [m0, m1, d1, hL], cp, start H A F4 E1 u0 u1 Y1 S0 c (by linarith only [m0, hL])
        (by linarith only [m0, m1, d1, hL]) (by ring) (by ring) c3.1 c3.2.2⟩
  obtain ⟨η, η0, ηL, ηY⟩ : ∃ η, 0 < η ∧ η ≤ L ∧ C - (u + S + L) * F - L * Q + η * F < 0 := by
    refine ⟨min L (-(C - (u + S + L) * F - L * Q) / (2 * F)), lt_min L0 (div_pos (by linarith only [YL]) (by linarith only [m0, m1, F4])),
      min_le_left _ _, ?_⟩
    have := mul_le_mul_of_nonneg_right (min_le_right L (-(C - (u + S + L) * F - L * Q) / (2 * F))) F0
    have e1 : -(C - (u + S + L) * F - L * Q) / (2 * F) * F = -(C - (u + S + L) * F - L * Q) / 2 := by field_simp
    linarith only [YL, this, e1]
  have G1 : 1000 ≤ G := by
    by_contra k
    have := mul_lt_mul_of_pos_left (not_le.1 k) m0
    linarith only [m1, M, this]
  have V : ∀ β, 0 ≤ β → β ≤ 1 → Side r h s p q m a b d (-(u + S + L) + η + β * (-(u + S + 1 / 50) + η - (-(u + S + L) + η))) (-L + β * (-(1 / 50) - -L)) ∧
      0 < m - (-L + β * (-(1 / 50) - -L)) * (1 + p) := fun β β0 β1 => by
    have w1 := mul_nonneg β0 (by linarith only [m0, m1, L1] : 0 ≤ 1 / 50 - L)
    have w2 := mul_nonneg (by linarith only [β1] : 0 ≤ 1 - β) (by linarith only [m0, m1, L1] : 0 ≤ 1 / 50 - L)
    have w4 := mul_nonneg B.r0.le w1
    have w5 := mul_pos B.r0 η0
    have w6 := mul_nonneg B.r0.le (by linarith only [ηL] : 0 ≤ L - η)
    have w7 := mul_pos B.r0 L0
    exact side_of H (by linarith only [uS, η0, w2]) (by linarith only [m0, m1, u0, S0, ηL, w1]) (by linarith only [w2])
      (by linarith only [L0, w1]) (by linarith only [hu, hS, w5]) (by linarith only [s0, hu, hS, w4, w5, w6])
  have V0 := V 0 le_rfl zero_le_one
  simp only [zero_mul, add_zero] at V0
  have k0 := cut (-(u + S + L) + η) (by linarith only [m0, m1, uS, L1, η0]) (by linarith only [m0, m1, u0, S0, ηL])
  obtain ⟨-, i1, i2⟩ := side _ _ V0.1 V0.2 k0
  obtain ⟨-, EC, CF, -⟩ := A
  have C1 := neg_abs_le C
  have C2 := le_abs_self C
  have C3 := abs_nonneg C
  obtain ⟨y, hy⟩ : ∃ y, y = -(u + S + 1 / 50) + η := ⟨_, rfl⟩
  have y0 : -(47 / 100) ≤ y := by linarith only [uS, η0, hy]
  have y1 : y ≤ 47 / 100 := by linarith only [m0, m1, u0, S0, L1, ηL, hy]
  have yC := sm (v := C) y0 y1
  have yF := mul_nonneg (by linarith only [m0, m1, u0, S0, L1, ηL, hy] : 0 ≤ 47 / 100 - y) F0
  have yQ := sm (v := Q) y0 y1
  have κ0 : 0 < 1 / 50 - L := by linarith only [m0, m1, L1]
  refine way (-(u + S + L) + η) (-L) y (-(1 / 50)) (by rw [hy]; exact V) k0 i2 ?_ i1 ?_ (by linarith only [ηY]) ?_
  · -- `4` is lower than `6`
    have X1 : E + y * C + -(1 / 50) * P ≤ 101 / 10 := by linarith only [m0, m1, P1, Q1, Q2, PQ, EC, C1, C2, yC]
    have Y1 : C + y * F + -(1 / 50) * Q ≤ 101 / 10 := by linarith only [m0, m1, F0, P1, P2, Q1, PQ, CF, C2, yF]
    have Z1 : P + y * Q + -(1 / 50) * G ≤ -(1899 / 100) := by linarith only [m0, m1, P2, Q1, Q2, PQ, G1, yQ]
    have t1 := mul_nonneg B.r0.le (by linarith only [m0, m1, P1, Q1, Q2, PQ, EC, C1, C2, yC] : 0 ≤ 101 / 10 - (E + y * C + -(1 / 50) * P))
    have t2 := mul_nonneg (by linarith only [h1, m0, m1] : 0 ≤ 1 - h)
      (by linarith only [m0, m1, F0, P1, P2, Q1, PQ, CF, C2, yF] : 0 ≤ 101 / 10 - (C + y * F + -(1 / 50) * Q))
    have t3 := mul_nonneg s0 (by linarith only [m0, m1, P2, Q1, Q2, PQ, G1, yQ] : 0 ≤ -(P + y * Q + -(1 / 50) * G))
    linarith only [r1, h0, m0, m1, P2, Q1, Q2, PQ, G1, yQ, t1, t2, t3]
  · -- the difference of `1` and `6` increases
    have t1 := mul_nonneg a0 (by linarith only [m0, m1, E0, P2, Q1, Q2, PQ, EC, C2] : 0 ≤ 111 / 10 - (C + P))
    have t2 := mul_nonneg (by linarith only [m0, m1, a0, ab] : 0 ≤ b)
      (by linarith only [m0, m1, P1, P2, Q2, PQ, CF, C1, C2] : 0 ≤ 111 / 10 - (F + Q))
    have t3 := mul_pos κ0 (by linarith only [m0, m1, a1, b1, P1, P2, Q1, PQ, G1, t1, t2] : 0 < G + Q - a * (C + P) - b * (F + Q))
    rw [hy]
    linear_combination i1 + t3
  · have t1 := mul_pos κ0 FQ
    rw [hy]
    linear_combination ηY + t1

end

section

open FoldedRoof (Dual)

/-! ### Limits -/

theorem lt_near {X : Type*} [TopologicalSpace X] {φ ψ : X → ℝ} {x : X} (h1 : Continuous φ) (h2 : Continuous ψ) (h : φ x < ψ x) : ∀ᶠ y in 𝓝 x, φ y < ψ y :=
  h1.continuousAt.eventually_lt h2.continuousAt h

/-- The conditions for the limit of the parameters `r, h, s, p, q, m, a, b, d`. -/
structure Good (θ : Fin 9 → ℝ) : Prop where
  z3 : θ 3 = 0
  z4 : θ 4 = 0
  z5 : θ 5 = 0
  z8 : θ 8 = 0
  s0 : 0 < θ 2
  r1 : θ 0 + |θ 1| < 1
  sh : θ 2 + |θ 1| < θ 0
  ab : |θ 6| < θ 7
  ar : 0 < θ 6 * (1 + θ 2) + θ 0

variable {θ₀ : Fin 9 → ℝ}

theorem ev_basic (G : Good θ₀) : ∀ᶠ θ : Fin 9 → ℝ in 𝓝 θ₀, Basic (θ 0) (θ 2) (θ 5) := by
  obtain ⟨z3, z4, z5, z8, s0, r1, sh, ab, ar⟩ := G
  have := abs_nonneg (θ₀ 1)
  simp only [basic_iff, eventually_and]
  refine ⟨?_, ?_, ?_⟩ <;> refine lt_near (by fun_prop) (by fun_prop) ?_ <;> try simp only [z5]
  all_goals linarith

theorem ev_down (G : Good θ₀) : ∀ᶠ w : (ℝ × ℝ) × (Fin 9 → ℝ) in 𝓝 ((0, 0), θ₀), Down (w.2 0) (w.2 1) (w.2 2) (w.2 3) (w.2 4) (w.2 5) (w.2 6) (w.2 7) (w.2 8) w.1.1 w.1.2 := by
  obtain ⟨z3, z4, z5, z8, s0, r1, sh, ab, ar⟩ := G
  have h1 := abs_le.1 (le_refl |θ₀ 1|)
  have h2 := abs_lt.1 ab
  have h3 := abs_nonneg (θ₀ 1)
  simp only [down_iff, within_iff, eventually_and]
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> refine lt_near (by fun_prop) (by fun_prop) ?_ <;> simp only [z3, z4, z5, z8] <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem ev_side (G : Good θ₀) {y : ℝ} (y0 : -θ₀ 2 < θ₀ 1 + θ₀ 0 * y) (y1 : θ₀ 1 + θ₀ 0 * y < θ₀ 2) :
    ∀ᶠ w : ℝ × (Fin 9 → ℝ) in 𝓝 (0, θ₀), Side (w.2 0) (w.2 1) (w.2 2) (w.2 3) (w.2 4) (w.2 5) (w.2 6) (w.2 7) (w.2 8) y w.1 := by
  obtain ⟨z3, z4, z5, z8, s0, r1, sh, ab, ar⟩ := G
  have h1 := abs_le.1 (le_refl |θ₀ 1|)
  have h2 := abs_lt.1 ab
  have h3 := abs_nonneg (θ₀ 1)
  have r0 : 0 < θ₀ 0 := by linarith
  have u1 : y < 1 := lt_of_mul_lt_mul_left (by linarith [h1.1] : θ₀ 0 * y < θ₀ 0 * 1) r0.le
  have u0 : -1 < y := lt_of_mul_lt_mul_left (by linarith [h1.2] : θ₀ 0 * (-1) < θ₀ 0 * y) r0.le
  have δ0 : 0 < θ₀ 7 - y * θ₀ 6 := by
    linarith [mul_pos (by linarith only [h2.2] : 0 < θ₀ 7 - θ₀ 6) (by linarith only [u0] : 0 < 1 + y),
      mul_pos (by linarith only [h2.1] : 0 < θ₀ 7 + θ₀ 6) (by linarith only [u1] : 0 < 1 - y)]
  have m1 := mul_pos (by linarith : 0 < 1 + θ₀ 2) (by linarith : 0 < 1 + y)
  have m2 := mul_pos (by linarith : 0 < 1 + θ₀ 2) (by linarith : 0 < 1 - y)
  have m3 := mul_pos (by linarith : 0 < 1 - θ₀ 2) (by linarith : 0 < 1 + y)
  have m4 := mul_pos (by linarith : 0 < 1 - θ₀ 2) (by linarith : 0 < 1 - y)
  simp only [side_iff, low_iff, high_iff, eventually_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> refine lt_near (by fun_prop) (by fun_prop) ?_ <;>
    simp only [z3, z4, z5, z8] <;> linarith

theorem ring_limit (G : Good θ₀) : ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l ∧ Ring (ringS (1 / 2) (θ₀ 0) (θ₀ 1) (θ₀ 3) (θ₀ 4) (θ₀ 6) (θ₀ 7) (θ₀ 8)) (ringT (θ₀ 1) (θ₀ 2) (θ₀ 4) (θ₀ 5) (θ₀ 7) (θ₀ 8) l) (1 / 2) (θ₀ 6) (θ₀ 7) l := by
  obtain ⟨z3, z4, z5, z8, s0, r1, sh, ab, ar⟩ := G
  have h1 := abs_le.1 (le_refl |θ₀ 1|)
  have h3 := abs_nonneg (θ₀ 1)
  have e1 : ∀ᶠ l : ℝ in 𝓝[>] 0, l < 1 / 2 := (gt_mem_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds
  have e2 : ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < θ₀ 2 - θ₀ 1 * l := by
    have : ∀ᶠ l : ℝ in 𝓝 0, 0 < θ₀ 2 - θ₀ 1 * l := lt_near (by fun_prop) (by fun_prop) (by linarith)
    exact this.filter_mono nhdsWithin_le_nhds
  have e3 : ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < 3 / 2 * (1 - θ₀ 7 * l) + l * (θ₀ 6 + 1 / 2 * θ₀ 7) := by
    have : ∀ᶠ l : ℝ in 𝓝 0, 0 < 3 / 2 * (1 - θ₀ 7 * l) + l * (θ₀ 6 + 1 / 2 * θ₀ 7) := lt_near (by fun_prop) (by fun_prop)
      (by linarith only [s0, r1, sh, h1])
    exact this.filter_mono nhdsWithin_le_nhds
  have e4 : ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < 1 / 2 * (1 - θ₀ 7 * l) - l * (θ₀ 6 + 1 / 2 * θ₀ 7) := by
    have : ∀ᶠ l : ℝ in 𝓝 0, 0 < 1 / 2 * (1 - θ₀ 7 * l) - l * (θ₀ 6 + 1 / 2 * θ₀ 7) := lt_near (by fun_prop) (by fun_prop) (by linarith)
    exact this.filter_mono nhdsWithin_le_nhds
  filter_upwards [e1, e2, e3, e4, self_mem_nhdsWithin] with l l1 σ0 k1 k2 l0
  have l0 : 0 < l := l0
  have σR : θ₀ 2 - θ₀ 1 * l < θ₀ 0 - 1 / 2 * θ₀ 1 := by
    linarith only [sh, h1, mul_nonneg l0.le (by linarith only [h1.1] : 0 ≤ θ₀ 1 + |θ₀ 1|),
      mul_nonneg h3 (by linarith only [l1] : 0 ≤ 1 / 2 - l)]
  have R1 : θ₀ 0 - 1 / 2 * θ₀ 1 < 1 := by linarith only [r1, h1, h1.1]
  refine ⟨l0, fun i j => ?_, ?_, ?_⟩
  · simp only [ringS, ringT, z3, z4, z5, z8]
    generalize θ₀ 2 - θ₀ 1 * l = σ at *
    generalize θ₀ 0 - 1 / 2 * θ₀ 1 = R at *
    have m1 := mul_pos l0 (by linarith only [σ0, σR] : 0 < R)
    have m2 := mul_pos l0 (by linarith only [R1] : 0 < 1 - R)
    have m3 := mul_pos σ0 (by linarith only [σ0, σR] : 0 < R)
    have m4 := mul_pos σ0 (by linarith only [R1] : 0 < 1 - R)
    have m5 := mul_pos l0 (by linarith only [R1, σR] : 0 < 1 - σ)
    have m6 := mul_pos (by linarith only [l1] : 0 < 1 / 2 - l) (by linarith only [σR, m3, m4] : 0 < R)
    have m7 := mul_pos (by linarith only [l1] : 0 < 1 / 2 - l) (by linarith only [R1] : 0 < 1 - R)
    fin_cases i <;> fin_cases j <;> simp <;> linarith only [m1, m2, σR, m7, m3, m4, m6]
  · simp [ringS, ringT, z3, z4, z5, z8]; linarith only [k1]
  · simp [ringS, ringT, z3, z4, z5, z8]; linarith only [k2]

theorem ev_ring {l : ℝ} (H : Ring (ringS (1 / 2) (θ₀ 0) (θ₀ 1) (θ₀ 3) (θ₀ 4) (θ₀ 6) (θ₀ 7) (θ₀ 8)) (ringT (θ₀ 1) (θ₀ 2) (θ₀ 4) (θ₀ 5) (θ₀ 7) (θ₀ 8) l) (1 / 2) (θ₀ 6) (θ₀ 7) l) :
    ∀ᶠ θ : Fin 9 → ℝ in 𝓝 θ₀, Ring (ringS (1 / 2) (θ 0) (θ 1) (θ 3) (θ 4) (θ 6) (θ 7) (θ 8)) (ringT (θ 1) (θ 2) (θ 4) (θ 5) (θ 7) (θ 8) l) (1 / 2) (θ 6) (θ 7) l := by
  have cS : ∀ j, Continuous fun θ : Fin 9 → ℝ => ringS (1 / 2) (θ 0) (θ 1) (θ 3) (θ 4) (θ 6) (θ 7) (θ 8) j := fun j => by
    fin_cases j <;> simp only [ringS] <;> simp <;> fun_prop
  have cT : ∀ j, Continuous fun θ : Fin 9 → ℝ => ringT (θ 1) (θ 2) (θ 4) (θ 5) (θ 7) (θ 8) l j := fun j => by
    fin_cases j <;> simp only [ringT] <;> simp <;> fun_prop
  obtain ⟨h1, h2, h3⟩ := H
  have a1 := lt_near (by fun_prop) (by fun_prop) h2 (φ := fun _ : Fin 9 → ℝ => (0 : ℝ))
    (ψ := fun θ => (ringS (1 / 2) (θ 0) (θ 1) (θ 3) (θ 4) (θ 6) (θ 7) (θ 8) 0 - ringS (1 / 2) (θ 0) (θ 1) (θ 3) (θ 4) (θ 6) (θ 7) (θ 8) 1) * (1 - θ 7 * l) +
      (ringT (θ 1) (θ 2) (θ 4) (θ 5) (θ 7) (θ 8) l 0 - ringT (θ 1) (θ 2) (θ 4) (θ 5) (θ 7) (θ 8) l 1) * (θ 6 + 1 / 2 * θ 7))
  have a2 := lt_near (by fun_prop) (by fun_prop) h3 (φ := fun _ : Fin 9 → ℝ => (0 : ℝ))
    (ψ := fun θ => (ringS (1 / 2) (θ 0) (θ 1) (θ 3) (θ 4) (θ 6) (θ 7) (θ 8) 1 - ringS (1 / 2) (θ 0) (θ 1) (θ 3) (θ 4) (θ 6) (θ 7) (θ 8) 2) * (1 - θ 7 * l) +
      (ringT (θ 1) (θ 2) (θ 4) (θ 5) (θ 7) (θ 8) l 1 - ringT (θ 1) (θ 2) (θ 4) (θ 5) (θ 7) (θ 8) l 2) * (θ 6 + 1 / 2 * θ 7))
  have a3 : ∀ᶠ θ : Fin 9 → ℝ in 𝓝 θ₀, ∀ i j, j ≠ (![1, 0, 4, 3, 2] : Fin 5 → Fin 7) i → j ≠ (![1, 0, 4, 3, 2] : Fin 5 → Fin 7) (i + 1) → ¬ (j = 6 ∧ (i = 0 ∨ i = 4)) →
      let c : Fin 5 → Fin 7 := ![1, 0, 4, 3, 2]
      let S := ringS (1 / 2) (θ 0) (θ 1) (θ 3) (θ 4) (θ 6) (θ 7) (θ 8)
      let T := ringT (θ 1) (θ 2) (θ 4) (θ 5) (θ 7) (θ 8) l
      0 < (S (c (i + 1)) - S (c i)) * (T j - T (c i)) - (T (c (i + 1)) - T (c i)) * (S j - S (c i)) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases h : j ≠ (![1, 0, 4, 3, 2] : Fin 5 → Fin 7) i ∧ j ≠ (![1, 0, 4, 3, 2] : Fin 5 → Fin 7) (i + 1) ∧ ¬ (j = 6 ∧ (i = 0 ∨ i = 4))
    · refine (lt_near (by fun_prop) ?_ (h1 i j h.1 h.2.1 h.2.2)).mono fun θ h _ _ _ => h
      fun_prop
    · exact .of_forall fun θ b1 b2 b3 => absurd ⟨b1, b2, b3⟩ h
  filter_upwards [a1, a2, a3] with θ b1 b2 b3
  exact ⟨b3, b1, b2⟩

/-! ### The contradiction -/

/-- The solid with the parameters `θ`. -/
noncomputable def roof (θ : Fin 9 → ℝ) (e f g : ℝ³) : Fin 7 → ℝ³ := tiltedRoof e f g (θ 0) (θ 1) (-(θ 2)) (θ 3) (θ 4) (θ 5) (θ 6) (θ 7) (θ 8)

/-- A solid that is not locally Rupert, with `⟪g, g⟫ = 1 / m`. -/
structure Bad (θ : Fin 9 → ℝ) (e f g : ℝ³) : Prop where
  D : Dual e f g
  hL : ¬ IsLocallyRupert (univ.image (roof θ e f g))
  M : θ 5 * ⟪g, g⟫ = 1
  m0 : 0 < θ 5
  d0 : 0 < θ 8

/-- The products of `e`, `f`, `g` except `⟪g, g⟫`. -/
noncomputable def prods (e f g : ℝ³) : Fin 5 → ℝ := ![⟪e, e⟫, ⟪e, f⟫, ⟪f, f⟫, ⟪e, g⟫, ⟪f, g⟫]

/-- A bound for two numbers. -/
theorem two_bound {p q X Y M : ℝ} (hp : |p| ≤ 1 / 2) (hq : |q| ≤ 1 / 2) (h : |X| + |Y| ≤ p * X + q * Y + M) : |X| ≤ 2 * M ∧ |Y| ≤ 2 * M := by
  have a1 : p * X ≤ 1 / 2 * |X| := (le_abs_self _).trans ((abs_mul p X).trans_le (mul_le_mul_of_nonneg_right hp (abs_nonneg X)))
  have a2 : q * Y ≤ 1 / 2 * |Y| := (le_abs_self _).trans ((abs_mul q Y).trans_le (mul_le_mul_of_nonneg_right hq (abs_nonneg Y)))
  have := abs_nonneg X
  have := abs_nonneg Y
  constructor <;> linarith

variable {ι : Type*} {l : Filter ι} {θ : ι → Fin 9 → ℝ} {e f g : ι → ℝ³}

/-- The five products are bounded. -/
theorem bounded (G : Good θ₀) (T : Tendsto θ l (𝓝 θ₀)) (B : ∀ n, Bad (θ n) (e n) (f n) (g n)) :
    ∃ K : ℝ, ∀ᶠ n in l, prods (e n) (f n) (g n) ∈ Set.Icc (fun _ => -K) (fun _ => K) := by
  have h := (ev_down G).curry_nhds
  have c1 : ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ᶠ θ in 𝓝 θ₀, Down (θ 0) (θ 1) (θ 2) (θ 3) (θ 4) (θ 5) (θ 6) (θ 7) (θ 8) k 0 :=
    (((by fun_prop : Continuous fun k : ℝ => (k, (0 : ℝ))).tendsto 0).mono_left nhdsWithin_le_nhds).eventually h
  have c2 : ∀ᶠ k : ℝ in 𝓝[>] 0, ∀ᶠ θ in 𝓝 θ₀, Down (θ 0) (θ 1) (θ 2) (θ 3) (θ 4) (θ 5) (θ 6) (θ 7) (θ 8) 0 k :=
    (((by fun_prop : Continuous fun k : ℝ => ((0 : ℝ), k)).tendsto 0).mono_left nhdsWithin_le_nhds).eventually h
  have c3 : ∀ᶠ k : ℝ in 𝓝[>] 0, k < 1 := (gt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨k, d1, d2, k1, k0⟩ := (c1.and (c2.and (c3.and self_mem_nhdsWithin))).exists
  have k0 : 0 < k := k0
  have p1 : ∀ᶠ θ : Fin 9 → ℝ in 𝓝 θ₀, |θ 3| < 1 / 2 := lt_near (by fun_prop) (by fun_prop) (by rw [G.z3]; norm_num)
  have p2 : ∀ᶠ θ : Fin 9 → ℝ in 𝓝 θ₀, |θ 4| < 1 / 2 := lt_near (by fun_prop) (by fun_prop) (by rw [G.z4]; norm_num)
  have p3 : ∀ᶠ θ : Fin 9 → ℝ in 𝓝 θ₀, θ 5 < 1 / 2 := lt_near (by fun_prop) (by fun_prop) (by rw [G.z5]; norm_num)
  refine ⟨6 / k, (T.eventually (h.self_of_nhds.and (d1.and (d2.and (p1.and (p2.and (p3.and (ev_basic G)))))))).mono ?_⟩
  rintro n ⟨v0, v1, v2, p1, p2, m1, H⟩
  obtain ⟨D, hL, M, m0, d0⟩ := B n
  have K6 : 6 ≤ 6 / k := by rw [le_div_iff₀ k0]; linarith
  obtain ⟨r1, r2⟩ := two_bound (M := 1) p1.le p2.le ((down_rows (X := ⟪e n, g n⟫) (Y := ⟪f n, g n⟫) (Z := ⟪g n, g n⟫) D H m0 d0 hL v0 (by simp) (by simp) (by simp)).trans_eq (by rw [M]))
  have small : ∀ P : ℝ, |P| ≤ 2 * 1 → θ n 5 * (k * P) ≤ 1 := fun P hP => by
    have hP := abs_le.1 hP
    have := mul_nonneg (mul_pos m0 k0).le (by linarith only [hP.2] : 0 ≤ 2 - P)
    have := mul_le_mul m1.le k1.le k0.le (by norm_num)
    linarith
  obtain ⟨r3, r4⟩ := two_bound (M := 2) p1.le p2.le ((down_rows (X := k * ⟪e n, e n⟫ + ⟪e n, g n⟫) (Y := k * ⟪e n, f n⟫ + ⟪f n, g n⟫) (Z := k * ⟪e n, g n⟫ + ⟪g n, g n⟫) D H m0 d0 hL v1
    (by ring) (by ring) (by ring)).trans (by rw [mul_add (θ n 5), M]; linarith [small _ r1]))
  obtain ⟨r5, r6⟩ := two_bound (M := 2) p1.le p2.le ((down_rows (X := k * ⟪e n, f n⟫ + ⟪e n, g n⟫) (Y := k * ⟪f n, f n⟫ + ⟪f n, g n⟫) (Z := k * ⟪f n, g n⟫ + ⟪g n, g n⟫) D H m0 d0 hL v2
    (by ring) (by ring) (by ring)).trans (by rw [mul_add (θ n 5), M]; linarith [small _ r2]))
  have div : ∀ {A P : ℝ}, |k * A + P| ≤ 2 * 2 → |P| ≤ 2 * 1 → -(6 / k) ≤ A ∧ A ≤ 6 / k := fun {A P} h1 h2 => by
    have h1 := abs_le.1 h1
    have h2 := abs_le.1 h2
    rw [← neg_div, div_le_iff₀ k0, le_div_iff₀ k0]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have r1' := abs_le.1 r1
  have r2' := abs_le.1 r2
  have E := div r3 r1
  have C := div r4 r2
  have F := div r6 r2
  have P : -(6 / k) ≤ ⟪e n, g n⟫ ∧ ⟪e n, g n⟫ ≤ 6 / k := ⟨by linarith only [m1, m0, K6, r1'.1], by linarith only [m1, m0, K6, r1'.2]⟩
  have Q : -(6 / k) ≤ ⟪f n, g n⟫ ∧ ⟪f n, g n⟫ ≤ 6 / k := ⟨by linarith only [m1, m0, K6, r2'.1], by linarith only [m1, m0, K6, r2'.2]⟩
  constructor <;> intro j <;> fin_cases j
  exacts [E.1, C.1, F.1, P.1, Q.1, E.2, C.2, F.2, P.2, Q.2]

/-- The conditions for the views from the side hold for all small `z`. -/
theorem side_all (G : Good θ₀) (T : Tendsto θ l (𝓝 θ₀)) {y : ℝ} (y0 : -θ₀ 2 < θ₀ 1 + θ₀ 0 * y) (y1 : θ₀ 1 + θ₀ 0 * y < θ₀ 2) (K : ℝ) :
    ∀ᶠ n in l, ∀ z, |z| ≤ K * θ n 5 → Side (θ n 0) (θ n 1) (θ n 2) (θ n 3) (θ n 4) (θ n 5) (θ n 6) (θ n 7) (θ n 8) y z := by
  have h := ev_side G y0 y1
  rw [nhds_prod_eq, eventually_prod_iff] at h
  obtain ⟨pa, ha, pb, hb, h⟩ := h
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 ha
  have c : ∀ᶠ θ : Fin 9 → ℝ in 𝓝 θ₀, K * θ 5 < ε := lt_near (by fun_prop) (by fun_prop) (by rw [G.z5]; linarith)
  filter_upwards [T.eventually c, T.eventually hb] with n h1 h2 z hz
  exact h (hε (by rw [Real.dist_eq, sub_zero]; exact hz.trans_lt h1)) h2

end

section

open FoldedRoof (Dual)

variable {θ₀ : Fin 9 → ℝ} {ρ : Fin 5 → ℝ} {ι : Type*} {l : Filter ι} {θ : ι → Fin 9 → ℝ} {e f g : ι → ℝ³}

theorem lim_nonneg [NeBot l] {φ : (Fin 9 → ℝ) × (Fin 5 → ℝ) → ℝ} (hφ : Continuous φ) (T : Tendsto θ l (𝓝 θ₀)) (T' : Tendsto (fun n => prods (e n) (f n) (g n)) l (𝓝 ρ))
    (h : ∀ᶠ n in l, 0 ≤ φ (θ n, prods (e n) (f n) (g n))) : 0 ≤ φ (θ₀, ρ) :=
  ge_of_tendsto ((hφ.tendsto (θ₀, ρ)).comp (T.prodMk_nhds T')) h

theorem ev_pos {φ : (Fin 9 → ℝ) × (Fin 5 → ℝ) → ℝ} (hφ : Continuous φ) (T : Tendsto θ l (𝓝 θ₀)) (T' : Tendsto (fun n => prods (e n) (f n) (g n)) l (𝓝 ρ))
    (h : 0 < φ (θ₀, ρ)) : ∀ᶠ n in l, 0 < φ (θ n, prods (e n) (f n) (g n)) :=
  ((hφ.tendsto (θ₀, ρ)).comp (T.prodMk_nhds T')).eventually (lt_mem_nhds h)

/-- The heights of `0` and `2` over the line `56`. -/
theorem lift_pos {p m ζ : ℝ} (m0 : 0 < m) (hp : |p| < 1 / 10) (hζ : |ζ| ≤ 9 / 10) : 0 < m - ζ * m * (1 + p) ∧ 0 < m - ζ * m * (p - 1) := by
  have h1 : |ζ * p| ≤ 9 / 100 := by rw [abs_mul]; nlinarith only [hp, hζ, abs_nonneg ζ]
  have h1 := abs_le.1 h1
  have h2 := abs_le.1 hζ
  constructor
  · have := mul_pos m0 (by linarith only [h1.2, h2.2] : 0 < 1 - ζ - ζ * p); linarith only [this]
  · have := mul_pos m0 (by linarith only [h1.2, h2.1] : 0 < 1 + ζ - ζ * p); linarith only [this]

/-- The inequalities for the views `e + y f + ζ m g`. -/
theorem side_ev (G : Good θ₀) (T : Tendsto θ l (𝓝 θ₀)) (B : ∀ n, Bad (θ n) (e n) (f n) (g n)) {y ζ : ℝ} (y0 : -θ₀ 2 < θ₀ 1 + θ₀ 0 * y) (y1 : θ₀ 1 + θ₀ 0 * y < θ₀ 2) (hζ : |ζ| ≤ 9 / 10) :
    ∀ᶠ n in l, let ρ := prods (e n) (f n) (g n); let X := ρ 0 + y * ρ 1 + ζ * θ n 5 * ρ 3; let Y := ρ 1 + y * ρ 2 + ζ * θ n 5 * ρ 4; let Z := ρ 3 + y * ρ 4 + ζ
      0 ≤ θ n 8 * (θ n 6 * X + θ n 7 * Y - Z) - 2 * Y ∧ 0 ≤ θ n 6 * X + θ n 7 * Y - Z ∧ 0 ≤ θ n 0 * X - θ n 1 * Y + (1 + θ n 2) * Z + Y := by
  have c : ∀ᶠ θ : Fin 9 → ℝ in 𝓝 θ₀, |θ 3| < 1 / 10 := lt_near (by fun_prop) (by fun_prop) (by rw [G.z3]; norm_num)
  filter_upwards [side_all G T y0 y1 1, T.eventually c, T.eventually (ev_basic G)] with n V hp H
  obtain ⟨D, hL, M, m0, d0⟩ := B n
  obtain ⟨t0, t2⟩ := lift_pos m0 hp hζ
  have V := V (ζ * θ n 5) (by rw [abs_mul, abs_of_pos m0]; exact mul_le_mul_of_nonneg_right (by linarith only [hζ]) m0.le)
  refine side_rows D H m0 d0 hL V t0 (add_pos (mul_pos (by linarith only [V.δ1]) t2) (mul_pos (mul_pos d0 V.ζ0)
    (by linarith only [V.two.s1]))) rfl rfl ?_
  rw [mul_assoc, M]; simp [prods]

/-- The limits of these inequalities. -/
theorem side_limit [NeBot l] (G : Good θ₀) (T : Tendsto θ l (𝓝 θ₀)) (T' : Tendsto (fun n => prods (e n) (f n) (g n)) l (𝓝 ρ)) (B : ∀ n, Bad (θ n) (e n) (f n) (g n))
    {y ζ : ℝ} (y0 : -θ₀ 2 < θ₀ 1 + θ₀ 0 * y) (y1 : θ₀ 1 + θ₀ 0 * y < θ₀ 2) (hζ : |ζ| ≤ 9 / 10) :
    ρ 1 + y * ρ 2 ≤ 0 ∧ 0 ≤ θ₀ 6 * (ρ 0 + y * ρ 1) + θ₀ 7 * (ρ 1 + y * ρ 2) - (ρ 3 + y * ρ 4 + ζ) ∧
      0 ≤ θ₀ 0 * (ρ 0 + y * ρ 1) - θ₀ 1 * (ρ 1 + y * ρ 2) + (1 + θ₀ 2) * (ρ 3 + y * ρ 4 + ζ) + (ρ 1 + y * ρ 2) := by
  have h := side_ev G T B y0 y1 hζ
  have h1 := lim_nonneg (φ := fun w => w.1 8 * (w.1 6 * (w.2 0 + y * w.2 1 + ζ * w.1 5 * w.2 3) + w.1 7 * (w.2 1 + y * w.2 2 + ζ * w.1 5 * w.2 4) - (w.2 3 + y * w.2 4 + ζ)) -
    2 * (w.2 1 + y * w.2 2 + ζ * w.1 5 * w.2 4)) (by fun_prop) T T' (h.mono fun _ h => h.1)
  have h2 := lim_nonneg (φ := fun w => w.1 6 * (w.2 0 + y * w.2 1 + ζ * w.1 5 * w.2 3) + w.1 7 * (w.2 1 + y * w.2 2 + ζ * w.1 5 * w.2 4) - (w.2 3 + y * w.2 4 + ζ))
    (by fun_prop) T T' (h.mono fun _ h => h.2.1)
  have h3 := lim_nonneg (φ := fun w => w.1 0 * (w.2 0 + y * w.2 1 + ζ * w.1 5 * w.2 3) - w.1 1 * (w.2 1 + y * w.2 2 + ζ * w.1 5 * w.2 4) + (1 + w.1 2) * (w.2 3 + y * w.2 4 + ζ) +
    (w.2 1 + y * w.2 2 + ζ * w.1 5 * w.2 4)) (by fun_prop) T T' (h.mono fun _ h => h.2.2)
  simp only [G.z5, G.z8] at h1 h2 h3
  exact ⟨by linarith only [h1], by linarith only [h2], by linarith⟩

/-- The limit of the inequality for the ring. -/
theorem ring_ineq [NeBot l] (G : Good θ₀) (T : Tendsto θ l (𝓝 θ₀)) (T' : Tendsto (fun n => prods (e n) (f n) (g n)) l (𝓝 ρ)) (B : ∀ n, Bad (θ n) (e n) (f n) (g n)) :
    0 ≤ ρ 2 + ρ 1 / 2 - ρ 0 / 2 := by
  have key : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 ≤ ρ 2 + ρ 1 / 2 - ρ 0 / 2 - k * (ρ 3 + ρ 4 + 1) := by
    filter_upwards [ring_limit G] with k ⟨k0, R⟩
    have sm : 0 < (1 + θ₀ 2) * k := mul_pos (by linarith [G.s0]) k0
    have sm' : 0 < (1 - θ₀ 2) * k := mul_pos (by linarith only [G.sh, G.r1, abs_nonneg (θ₀ 1)]) k0
    have h4 := ev_pos (φ := fun w => -(w.1 5 * ((w.1 0 - 1 - w.1 3) * (-(1 / 2) * w.2 0 + w.2 1 - k * w.2 3) - (w.1 1 + w.1 4) * (-(1 / 2) * w.2 1 + w.2 2 - k * w.2 4)) +
      (1 + w.1 2 - w.1 5) * (w.1 5 * (-(1 / 2) * w.2 3 + w.2 4) - k))) (by fun_prop) T T' (by simp only [G.z5]; linarith only [sm])
    have h3 := ev_pos (φ := fun w => -(w.1 5 * ((1 - w.1 0 - w.1 3) * (-(1 / 2) * w.2 0 + w.2 1 - k * w.2 3) + (w.1 1 - w.1 4) * (-(1 / 2) * w.2 1 + w.2 2 - k * w.2 4)) +
      (1 - w.1 2 - w.1 5) * (w.1 5 * (-(1 / 2) * w.2 3 + w.2 4) - k))) (by fun_prop) T T' (by simp only [G.z5]; linarith)
    have := lim_nonneg (φ := fun w => (1 + w.1 3 - w.1 8 * w.1 6) * (-(1 / 2) * w.2 0 + w.2 1 - k * w.2 3) + (1 + w.1 4 - w.1 8 * w.1 7) * (-(1 / 2) * w.2 1 + w.2 2 - k * w.2 4) +
      (w.1 5 + w.1 8) * (-(1 / 2) * w.2 3 + w.2 4) - k) (by fun_prop) T T' (by
        filter_upwards [h4, h3, T.eventually (ev_ring R)] with n h4 h3 V
        obtain ⟨D, hL, M, m0, d0⟩ := B n
        have G0 : 0 ≤ ⟪g n, g n⟫ := real_inner_self_nonneg
        simp only [prods, Matrix.cons_val] at h4 h3 ⊢
        have := ring_row D d0 hL V rfl rfl rfl (neg_of_mul_neg_right (a := θ n 5) (by linear_combination h4 - (1 + θ n 2 - θ n 5) * k * M) m0.le)
          (neg_of_mul_neg_right (a := θ n 5) (by linear_combination h3 - (1 - θ n 2 - θ n 5) * k * M) m0.le)
        have w := mul_nonneg k0.le (mul_nonneg d0.le G0)
        linear_combination this + w - k * M)
    simp only [G.z3, G.z4, G.z5, G.z8] at this
    linarith
  have c : Tendsto (fun k : ℝ => ρ 2 + ρ 1 / 2 - ρ 0 / 2 - k * (ρ 3 + ρ 4 + 1)) (𝓝[>] 0) (𝓝 (ρ 2 + ρ 1 / 2 - ρ 0 / 2 - 0 * (ρ 3 + ρ 4 + 1))) :=
    ((by fun_prop : Continuous fun k : ℝ => ρ 2 + ρ 1 / 2 - ρ 0 / 2 - k * (ρ 3 + ρ 4 + 1)).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_mul, sub_zero] at c
  exact ge_of_tendsto c key

theorem gram [NeBot l] (T : Tendsto θ l (𝓝 θ₀)) (T' : Tendsto (fun n => prods (e n) (f n) (g n)) l (𝓝 ρ)) : 0 ≤ ρ 2 ∧ 0 ≤ ρ 0 * ρ 2 - ρ 1 ^ 2 ∧ 0 ≤ ρ 0 := by
  refine ⟨lim_nonneg (φ := fun w => w.2 2) (by fun_prop) T T' (.of_forall fun n => ?_),
    lim_nonneg (φ := fun w => w.2 0 * w.2 2 - w.2 1 ^ 2) (by fun_prop) T T' (.of_forall fun n => ?_), lim_nonneg (φ := fun w => w.2 0) (by fun_prop) T T' (.of_forall fun n => ?_)⟩
  · exact real_inner_self_nonneg (x := f n)
  · have := real_inner_mul_inner_self_le (e n) (f n)
    simp only [prods, Matrix.cons_val]
    linarith only [this]
  · exact real_inner_self_nonneg (x := e n)

theorem core [NeBot l] (G : Good θ₀) (T : Tendsto θ l (𝓝 θ₀)) (T' : Tendsto (fun n => prods (e n) (f n) (g n)) l (𝓝 ρ)) (B : ∀ n, Bad (θ n) (e n) (f n) (g n)) : False := by
  have s0 := G.s0
  have r0 : 0 < θ₀ 0 := by linarith [G.sh, abs_nonneg (θ₀ 1)]
  obtain ⟨F0, CS, E0⟩ := gram T T'
  have R := ring_ineq G T T' B
  -- the middle of the interval, and a second point
  obtain ⟨y, hy⟩ : ∃ y, θ₀ 0 * y = -θ₀ 1 := ⟨-θ₀ 1 / θ₀ 0, by field_simp⟩
  obtain ⟨t, ht⟩ : ∃ t, θ₀ 0 * t = θ₀ 2 / 2 := ⟨θ₀ 2 / 2 / θ₀ 0, by field_simp⟩
  have t0 : 0 < t := pos_of_mul_pos_right (by linarith only [s0, ht] : 0 < θ₀ 0 * t) r0.le
  have y0 : -θ₀ 2 < θ₀ 1 + θ₀ 0 * y := by linarith only [s0, hy]
  have y1 : θ₀ 1 + θ₀ 0 * y < θ₀ 2 := by linarith only [s0, hy]
  obtain ⟨-, a1, -⟩ := side_limit G T T' B y0 y1 (ζ := 9 / 10) (by norm_num [abs_of_pos])
  obtain ⟨-, a2, b2⟩ := side_limit G T T' B y0 y1 (ζ := -(9 / 10)) (by norm_num [abs_of_pos])
  obtain ⟨c1, -, -⟩ := side_limit G T T' B (y := y + t) (ζ := 0) (by linarith only [s0, hy, ht]) (by linarith only [s0, hy, ht])
    (by norm_num)
  have F1 : 0 < ρ 2 := by
    refine F0.lt_of_ne fun h => ?_
    rw [← h] at CS R a1 b2
    have C : ρ 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith only [CS, sq_nonneg (ρ 1)])
    rw [C] at R a1 b2
    have E : ρ 0 = 0 := by linarith only [E0, R]
    rw [E] at a1 b2
    have := mul_nonneg (by linarith only [s0] : 0 ≤ 1 + θ₀ 2) (by linarith only [a1] : 0 ≤ -(ρ 3 + y * ρ 4 + 9 / 10))
    linarith only [s0, b2, this]
  have Y0 : ρ 1 + y * ρ 2 < 0 := by linarith only [c1, mul_pos t0 F1]
  obtain ⟨N, hN⟩ : ∃ N, N = θ₀ 0 * (ρ 0 + y * ρ 1) - θ₀ 1 * (ρ 1 + y * ρ 2) + (ρ 1 + y * ρ 2) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = |N| + |ρ 3 + y * ρ 4| + 1 := ⟨_, rfl⟩
  have k1 : 1 ≤ k := by linarith only [hk, abs_nonneg N, abs_nonneg (ρ 3 + y * ρ 4)]
  have H4 : N + (1 + θ₀ 2) * (ρ 3 + y * ρ 4 - k) < 0 := by
    have := le_abs_self N
    have := le_abs_self (ρ 3 + y * ρ 4)
    linarith [mul_nonneg s0.le (by linarith only [hk, this, abs_nonneg N] : 0 ≤ k - (ρ 3 + y * ρ 4))]
  have p1 : ∀ᶠ θ : Fin 9 → ℝ in 𝓝 θ₀, |θ 3| < 1 / 10 := lt_near (by fun_prop) (by fun_prop) (by rw [G.z3]; norm_num)
  have q1 := ev_pos (φ := fun w => -(w.1 0 * (w.2 0 + y * w.2 1 + -k * w.1 5 * w.2 3) - w.1 1 * (w.2 1 + y * w.2 2 + -k * w.1 5 * w.2 4) + (1 + w.1 2) * (w.2 3 + y * w.2 4 - k) +
    (w.2 1 + y * w.2 2 + -k * w.1 5 * w.2 4))) (by fun_prop) T T' (by simp only [G.z5]; linarith only [hN, H4])
  have q2 := ev_pos (φ := fun w => w.1 6 * (w.2 0 + y * w.2 1 + -k * w.1 5 * w.2 3) + w.1 7 * (w.2 1 + y * w.2 2 + -k * w.1 5 * w.2 4) - (w.2 3 + y * w.2 4 - k))
    (by fun_prop) T T' (by simp only [G.z5]; linarith only [a1, k1])
  have q3 := ev_pos (φ := fun w => -(w.2 1 + y * w.2 2 + -(9 / 10) * w.1 5 * w.2 4))
    (by fun_prop) T T' (by simp only [G.z5]; linarith only [Y0])
  have q4 := ev_pos (φ := fun w => -(w.2 1 + y * w.2 2 + -k * w.1 5 * w.2 4)) (by fun_prop) T T' (by simp only [G.z5]; linarith only [Y0])
  obtain ⟨n, ⟨-, S1, S2⟩, V, p1, q1, q2, q3, q4⟩ := ((side_ev G T B y0 y1 (ζ := -(9 / 10)) (by norm_num [abs_of_pos])).and ((side_all G T y0 y1 k).and ((T.eventually p1).and
    (q1.and (q2.and (q3.and q4)))))).exists
  obtain ⟨D, hL, M, m0, d0⟩ := B n
  simp only [prods, Matrix.cons_val] at S1 S2 q1 q2 q3 q4
  have p2 := abs_lt.1 p1
  have w := mul_pos (by linarith only [k1] : 0 < k - 9 / 10) m0
  obtain ⟨-, t2⟩ := lift_pos (ζ := -(9 / 10)) m0 p1 (by norm_num [abs_of_pos])
  have W : ∀ β, 0 ≤ β → β ≤ 1 → Side (θ n 0) (θ n 1) (θ n 2) (θ n 3) (θ n 4) (θ n 5) (θ n 6) (θ n 7) (θ n 8) (y + β * (y - y)) (-(9 / 10) * θ n 5 + β * (-k * θ n 5 - -(9 / 10) * θ n 5)) ∧
      0 < θ n 5 - (-(9 / 10) * θ n 5 + β * (-k * θ n 5 - -(9 / 10) * θ n 5)) * (1 + θ n 3) := fun β b0 b1 => by
    have w1 := mul_nonneg b0 w.le
    have w2 := mul_nonneg (by linarith only [b1] : 0 ≤ 1 - β) w.le
    rw [sub_self, mul_zero, add_zero]
    refine ⟨V _ (abs_le.2 ⟨by linarith only [w2], by linarith only [m0, w, w1]⟩), ?_⟩
    linarith only [m0, mul_nonneg (by linarith only [m0, w1] : 0 ≤ -(-(9 / 10) * θ n 5 + β * (-k * θ n 5 - -(9 / 10) * θ n 5)))
      (by linarith only [p2.1] : 0 ≤ 1 + θ n 3)]
  have V0 := (W 0 le_rfl zero_le_one).1
  simp only [zero_mul, add_zero] at V0
  refine path D d0 hL W (add_pos (mul_pos (by linarith only [V0.δ1]) t2) (mul_pos (mul_pos d0 V0.ζ0)
    (by linarith only [V0.two.s1]))) rfl rfl rfl rfl rfl rfl
    ?_ ?_ ?_ ?_ (by linarith only [q3]) (by linarith only [q4])
  · linear_combination S2 + (1 + θ n 2) * (9 / 10) * M
  · linear_combination q1 - (1 + θ n 2) * k * M
  · linear_combination S1 - 9 / 10 * M
  · linear_combination q2 - k * M

end

section

open FoldedRoof (Dual)

variable {r h t p q m a b d : ℝ}

/-- The mirror that exchanges `0` with `2`, and `3` with `4`. -/
theorem mirror (e f g : ℝ³) (r h t p q m a b d : ℝ) :
    univ.image (tiltedRoof e f g r h t p q m a b d) = univ.image (tiltedRoof (-e) f g r (-h) (-t) (-p) q m (-a) b d) := by
  have k : tiltedRoof (-e) f g r (-h) (-t) (-p) q m (-a) b d = tiltedRoof e f g r h t p q m a b d ∘ ![2, 1, 0, 4, 3, 5, 6] := by
    funext j
    fin_cases j <;> simp only [tiltedRoof, Function.comp] <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;> module
  rw [k, ← Finset.image_image, Finset.image_univ_of_surjective (by decide : Function.Surjective (![2, 1, 0, 4, 3, 5, 6] : Fin 7 → Fin 7))]

theorem dual_smul {e f g : ℝ³} (D : Dual e f g) {k : ℝ} (hk : k ≠ 0) : Dual (k • e) (k • f) (k • g) := fun α β γ => by
  obtain ⟨n, h1, h2, h3⟩ := D (α / k) (β / k) (γ / k)
  refine ⟨n, ?_, ?_, ?_⟩ <;> rw [inner_smul_right] <;> simp only [h1, h2, h3] <;> field_simp

theorem dual_neg {e f g : ℝ³} (D : Dual e f g) : Dual (-e) f g := fun α β γ => by
  obtain ⟨n, h1, h2, h3⟩ := D (-α) β γ
  exact ⟨n, by rw [inner_neg_right, h1, neg_neg], h2, h3⟩

/-- We can assume that `⟪g, g⟫ = 1 / m`. -/
theorem normalize {e f g : ℝ³} (D : Dual e f g) (m0 : 0 < m) (hL : ¬ IsLocallyRupert (univ.image (tiltedRoof e f g r h t p q m a b d))) :
    ∃ e' f' g' : ℝ³, Dual e' f' g' ∧ m * ⟪g', g'⟫ = 1 ∧ ¬ IsLocallyRupert (univ.image (tiltedRoof e' f' g' r h t p q m a b d)) := by
  have g0 : 0 < ⟪g, g⟫ := by
    obtain ⟨n, -, -, h3⟩ := D 0 0 1
    refine real_inner_self_pos.2 fun c => ?_
    rw [c, inner_zero_right] at h3
    exact zero_ne_one h3
  have M := mul_pos m0 g0
  obtain ⟨k, hk⟩ : ∃ k, k = (Real.sqrt (m * ⟪g, g⟫))⁻¹ := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; exact inv_pos.2 (Real.sqrt_pos.2 M)
  have kk : k * k * (m * ⟪g, g⟫) = 1 := by
    rw [hk, ← mul_inv, Real.mul_self_sqrt M.le, inv_mul_cancel₀ M.ne']
  refine ⟨k • e, k • f, k • g, dual_smul D k0.ne', by rw [real_inner_smul_left, real_inner_smul_right, ← kk]; ring, fun H => hL ?_⟩
  have H := isLocallyRupert_image_smul k⁻¹ (inv_ne_zero k0.ne') _ H
  rw [Finset.image_image] at H
  have : (fun v : ℝ³ => k⁻¹ • v) ∘ tiltedRoof (k • e) (k • f) (k • g) r h t p q m a b d = tiltedRoof e f g r h t p q m a b d := by
    have e1 : tiltedRoof (k • e) (k • f) (k • g) r h t p q m a b d = fun j => k • tiltedRoof e f g r h t p q m a b d j := by
      funext j
      fin_cases j <;> simp only [tiltedRoof, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;> module
    funext j
    rw [e1, Function.comp]
    exact inv_smul_smul₀ k0.ne' _
  exact this ▸ H

theorem small_tilt {e f g : ℝ³} {s : ℝ} (D : Dual e f g) (H : Box r h s p q m a b d) : IsLocallyRupert (univ.image (tiltedRoof e f g r h (-s) p q m a b d)) := by
  by_contra hL
  obtain ⟨e', f', g', D', M, hL'⟩ := normalize D H.m0 hL
  exact hL' (box_locallyRupert D' H M)

theorem _root_.MinimalityExtra.roofWithSmallTiltIsLocallyRupert : RoofWithSmallTiltIsLocallyRupert := by
  intro e f g r h t p q m a b d hi r0 r1 sg h1 rh t1 hp hq m0 m1 d0 d1 a1 ab b1
  have D := FoldedRoof.dual hi
  rw [abs_le] at hp hq
  rcases sg with ⟨t0, h0, a0⟩ | ⟨t0, h0, a0⟩
  · rw [abs_of_nonneg h0] at h1 rh
    rw [abs_of_nonneg a0] at a1 ab
    rw [abs_of_nonpos t0] at t1
    rw [← neg_neg t]
    exact small_tilt D ⟨r0, r1, h0, h1, rh, by linarith only [t0], t1, hp.1, hp.2, hq.1, hq.2, m0, m1, d0, d1, a0, a1, ab, b1⟩
  · rw [abs_of_nonpos h0] at h1 rh
    rw [abs_of_nonpos a0] at a1 ab
    rw [abs_of_nonneg t0] at t1
    rw [mirror]
    exact small_tilt (dual_neg D) ⟨r0, r1, by linarith only [h0], h1, rh, t0, t1, by linarith only [hp.2], by linarith only [hp.1], hq.1,
      hq.2, m0, m1, d0, d1, by linarith only [a0], a1, ab, b1⟩

/-- The compact family, with `s = -t > 0`. -/
theorem compact_family {K : Set (Fin 5 → ℝ)} (hK : IsCompact K)
    (H : ∀ c ∈ K, 0 < c 2 ∧ c 0 + |c 1| < 1 ∧ c 2 + |c 1| < c 0 ∧ |c 3| < c 4 ∧ 0 < c 3 * (1 + c 2) + c 0) :
    ∃ ε > 0, ∀ c ∈ K, ∀ p q m d : ℝ, |p| < ε → |q| < ε → 0 < m → m < ε → 0 < d → d < ε → ∀ e f g : ℝ³, Dual e f g →
      IsLocallyRupert (univ.image (tiltedRoof e f g (c 0) (c 1) (-(c 2)) p q m (c 3) (c 4) d)) := by
  by_contra hn
  push Not at hn
  have hn' : ∀ n : ℕ, ∃ c ∈ K, ∃ p q m d : ℝ, |p| < 1 / ((n : ℝ) + 1) ∧ |q| < 1 / ((n : ℝ) + 1) ∧ 0 < m ∧ m < 1 / ((n : ℝ) + 1) ∧ 0 < d ∧ d < 1 / ((n : ℝ) + 1) ∧ ∃ e f g : ℝ³,
      Dual e f g ∧ m * ⟪g, g⟫ = 1 ∧ ¬ IsLocallyRupert (univ.image (tiltedRoof e f g (c 0) (c 1) (-(c 2)) p q m (c 3) (c 4) d)) := fun n => by
    obtain ⟨c, hc, p, q, m, d, hp, hq, m0, m1, d0, d1, e, f, g, D, hL⟩ := hn (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
    obtain ⟨e', f', g', D', M, hL'⟩ := normalize D m0 hL
    exact ⟨c, hc, p, q, m, d, hp, hq, m0, m1, d0, d1, e', f', g', D', M, hL'⟩
  choose c hc p q m d hp hq m0 m1 d0 d1 e f g D M hL using hn'
  obtain ⟨c₀, hc₀, T⟩ := hK.ultrafilter_le_nhds ((hyperfilter ℕ).map c) (le_principal_iff.2 (Ultrafilter.mem_map.2 (Filter.univ_mem' hc)))
  have T : Tendsto c (hyperfilter ℕ) (𝓝 c₀) := T
  have z : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have zp : Tendsto p (hyperfilter ℕ) (𝓝 0) := squeeze_zero_norm (fun n => (hp n).le) z
  have zq : Tendsto q (hyperfilter ℕ) (𝓝 0) := squeeze_zero_norm (fun n => (hq n).le) z
  have zm : Tendsto m (hyperfilter ℕ) (𝓝 0) := squeeze_zero (fun n => (m0 n).le) (fun n => (m1 n).le) z
  have zd : Tendsto d (hyperfilter ℕ) (𝓝 0) := squeeze_zero (fun n => (d0 n).le) (fun n => (d1 n).le) z
  have Tc := tendsto_pi_nhds.1 T
  have T' : Tendsto (fun n => (![c n 0, c n 1, c n 2, p n, q n, m n, c n 3, c n 4, d n] : Fin 9 → ℝ)) (hyperfilter ℕ) (𝓝 ![c₀ 0, c₀ 1, c₀ 2, 0, 0, 0, c₀ 3, c₀ 4, 0]) := by
    refine tendsto_pi_nhds.2 fun j => ?_
    fin_cases j
    exacts [Tc 0, Tc 1, Tc 2, zp, zq, zm, Tc 3, Tc 4, zd]
  obtain ⟨h1, h2, h3, h4, h5⟩ := H c₀ hc₀
  have G : Good ![c₀ 0, c₀ 1, c₀ 2, 0, 0, 0, c₀ 3, c₀ 4, 0] := ⟨rfl, rfl, rfl, rfl, h1, h2, h3, h4, h5⟩
  have B : ∀ n, Bad ![c n 0, c n 1, c n 2, p n, q n, m n, c n 3, c n 4, d n] (e n) (f n) (g n) := fun n => ⟨D n, hL n, M n, m0 n, d0 n⟩
  obtain ⟨R, hR⟩ := bounded G T' B
  obtain ⟨ρ, -, Tρ⟩ := (isCompact_Icc (a := fun _ : Fin 5 => -R) (b := fun _ => R)).ultrafilter_le_nhds ((hyperfilter ℕ).map fun n => prods (e n) (f n) (g n)) (le_principal_iff.2 hR)
  exact core G T' Tρ B

theorem _root_.MinimalityExtra.nearlyFlatTiltedRoofIsLocallyRupert : NearlyFlatTiltedRoofIsLocallyRupert := by
  intro K hK H
  have c1 : Continuous fun c : Fin 5 → ℝ => (![c 0, c 1, -(c 2), c 3, c 4] : Fin 5 → ℝ) := continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop
  have c2 : Continuous fun c : Fin 5 → ℝ => (![c 0, -(c 1), c 2, -(c 3), c 4] : Fin 5 → ℝ) := continuous_pi fun j => by fin_cases j <;> simp <;> fun_prop
  obtain ⟨ε₁, e1, F1⟩ := compact_family ((hK.inter_right (isClosed_le (continuous_apply (2 : Fin 5)) continuous_const : IsClosed {c : Fin 5 → ℝ | c 2 ≤ 0})).image c1) (by
    rintro _ ⟨c, ⟨hc, s⟩, rfl⟩
    obtain ⟨h0, h1, h2, h3, h4⟩ := H c hc
    have s : c 2 < 0 := lt_of_le_of_ne s h0
    rw [abs_of_neg s] at h2 h4
    refine ⟨neg_pos.2 s, h1, h2, h3, ?_⟩
    have : 0 < -(c 2) * (c 3 * (1 + -(c 2)) + c 0) := by linarith only [h4]
    exact pos_of_mul_pos_right this (by linarith))
  obtain ⟨ε₂, e2, F2⟩ := compact_family ((hK.inter_right (isClosed_le continuous_const (continuous_apply (2 : Fin 5)) : IsClosed {c : Fin 5 → ℝ | 0 ≤ c 2})).image c2) (by
    rintro _ ⟨c, ⟨hc, s⟩, rfl⟩
    obtain ⟨h0, h1, h2, h3, h4⟩ := H c hc
    have s : 0 < c 2 := lt_of_le_of_ne s h0.symm
    rw [abs_of_pos s] at h2 h4
    refine ⟨s, by simpa using h1, by simpa using h2, by simpa using h3, ?_⟩
    have : 0 < c 2 * (-(c 3) * (1 + c 2) + c 0) := by linarith
    exact pos_of_mul_pos_right this s.le)
  refine ⟨min ε₁ ε₂, lt_min e1 e2, fun c hc p q m d hp hq m0 m1 d0 d1 e f g hi => ?_⟩
  rw [lt_min_iff] at hp hq m1 d1
  have D := FoldedRoof.dual hi
  rcases le_total (c 2) 0 with s | s
  · have := F1 _ ⟨c, ⟨hc, s⟩, rfl⟩ p q m d hp.1 hq.1 m0 m1.1 d0 d1.1 e f g D
    simpa using this
  · rw [mirror]
    exact F2 _ ⟨c, ⟨hc, s⟩, rfl⟩ (-p) q m d (by rw [abs_neg]; exact hp.2) hq.2 m0 m1.2 d0 d1.2 (-e) f g (dual_neg D)

end

end RoofCorner

/-- The hypotheses of `NearlyFlatTiltedRoofIsLocallyRupert` can be satisfied. -/
example : let c : Fin 5 → ℝ := ![7 / 10, 1 / 10, -(1 / 10), 0, 1]
    c 2 ≠ 0 ∧ c 0 + |c 1| < 1 ∧ |c 2| + |c 1| < c 0 ∧ |c 3| < c 4 ∧ c 2 * (c 3 * (1 + |c 2|)) < |c 2| * c 0 := by
  norm_num [abs_of_pos]

end MinimalityExtra
