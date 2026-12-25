module

public import MinimalityExtra
public import MinimalityExtra.LeverAlongAnEdge
public import MinimalityExtra.ClosingRotations

/-!
# Folded roofs

Proof of `FoldedRoofIsLocallyRupert`.

- `outline_of`: outlines from the coordinates of the normals of their sides.
- `outline_right`, `outline_left`, `cross_right`, `cross_left`: the views near the two directions of the ridge.
- `outline_ring`: the ring, seen nearly along the edge from `1` to `5`.
- `cone4`, `cone3`: the lever.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology NNReal
open Finset Filter

namespace MinimalityExtra

namespace FoldedRoof

variable {p f g : ℝ³} {s r R b d k ε : ℝ}

/-- The vectors are independent: A normal can have any three products with them. -/
def Dual (p f g : ℝ³) : Prop := ∀ α β γ : ℝ, ∃ m : ℝ³, ⟪m, p⟫ = α ∧ ⟪m, f⟫ = β ∧ ⟪m, g⟫ = γ

theorem dual (h : LinearIndependent ℝ ![p, f, g]) : Dual p f g := by
  intro α β γ
  obtain ⟨n, hn⟩ := Robust.exists_dual h
  have k : ∀ i j, ⟪n i, ![p, f, g] j⟫ = if j = i then 1 else 0 := hn
  have k0 := fun i => k i 0
  have k1 := fun i => k i 1
  have k2 := fun i => k i 2
  simp only [Matrix.cons_val] at k0 k1 k2
  refine ⟨α • n 0 + β • n 1 + γ • n 2, ?_, ?_, ?_⟩ <;> simp [inner_add_left, real_inner_smul_left, k0, k1, k2]

theorem Dual.shift (h : Dual p f g) (a : ℝ) : Dual p f (g - a • p) := by
  intro α β γ
  obtain ⟨m, h1, h2, h3⟩ := h α β (γ + a * α)
  exact ⟨m, h1, h2, by rw [inner_sub_right, inner_smul_right, h1, h3]; ring⟩

/-- The solid with `a = 0`. -/
noncomputable abbrev X (p f g : ℝ³) (s r R b d : ℝ) : Fin 7 → ℝ³ := foldedRoof p f g s r R 0 b d

theorem recenter (p f g : ℝ³) (s r R a b d : ℝ) : foldedRoof p f g s r R a b d = X p f (g - a • p) s (r + a) (R - a) b d := by
  funext i
  fin_cases i <;> simp [X, foldedRoof] <;> module

/-- The mirror image of the labels. -/
theorem image_neg (p f g : ℝ³) (s r R b d : ℝ) : univ.image (X (-p) f g (-s) R r b d) = univ.image (X p f g s r R b d) := by
  have : X (-p) f g (-s) R r b d = X p f g s r R b d ∘ (Equiv.swap (0 : Fin 7) 2 * Equiv.swap 3 4 : Equiv.Perm (Fin 7)) := by
    funext i
    fin_cases i
    · change -p - (-s) • f = -(p - s • f); module
    · change -f + d • ((0 : ℝ) • -p + b • f - g) = -f + d • ((0 : ℝ) • p + b • f - g); module
    · change -(-p - (-s) • f) = p - s • f; module
    · change -(r • -p) + g = r • p + g; module
    · change R • -p + g = -(R • p) + g; module
    · rfl
    · rfl
  rw [this, ← Finset.image_image, Finset.image_univ_equiv]

/-- The hypotheses about the shape. -/
structure Shape (s r R b d : ℝ) : Prop where
  s0 : 0 ≤ s
  s1 : s < 1
  r0 : 0 < r
  r1 : r ≤ 1
  R0 : 0 < R
  R1 : R ≤ 1
  b0 : 0 < b
  d0 : 0 < d
  d1 : d * (b + 1) ≤ 1

/-- The hypotheses can be satisfied. -/
theorem shape_example : Shape (1 / 2) (1 / 2) (1 / 2) (1 / 4) (1 / 2) := by constructor <;> norm_num

/-- The products of a normal with the vertices. -/
def val (s r R b d α β γ : ℝ) : Fin 7 → ℝ := ![α - s * β, -β + d * (b * β - γ), -(α - s * β), -(R * α) + γ, r * α + γ, β, -β]

theorem inner_X {m : ℝ³} {α β γ : ℝ} (h1 : ⟪m, p⟫ = α) (h2 : ⟪m, f⟫ = β) (h3 : ⟪m, g⟫ = γ) (k : Fin 7) :
    ⟪m, X p f g s r R b d k⟫ = val s r R b d α β γ k := by
  fin_cases k <;> simp [X, foldedRoof, val, inner_add_right, inner_sub_right, inner_smul_right, h1, h2, h3]

theorem view_ne_zero (h : Dual p f g) {P Q G : ℝ} (hne : 0 < P ^ 2 + Q ^ 2 + G ^ 2) : P • p + Q • f + G • g ≠ 0 := by
  obtain ⟨m, h1, h2, h3⟩ := h P Q G
  intro h0
  have := congrArg (fun v => ⟪m, v⟫) h0
  simp only [inner_add_right, inner_smul_right, h1, h2, h3, inner_zero_right] at this
  nlinarith

theorem outline_of (h : Dual p f g) {P Q G : ℝ} (hne : 0 < P ^ 2 + Q ^ 2 + G ^ 2) {k : ℕ} (c : Fin (k + 1) → Fin 7) (α β γ : Fin (k + 1) → ℝ)
    (h0 : ∀ i, P * α i + Q * β i + G * γ i = 0)
    (h1 : ∀ i, val s r R b d (α i) (β i) (γ i) (c (i + 1)) = val s r R b d (α i) (β i) (γ i) (c i))
    (h2 : ∀ i j, j ≠ c i → j ≠ c (i + 1) → val s r R b d (α i) (β i) (γ i) j < val s r R b d (α i) (β i) (γ i) (c i)) :
    HasOutline (X p f g s r R b d) (P • p + Q • f + G • g) c := by
  refine ⟨view_ne_zero h hne, fun i => ?_⟩
  obtain ⟨m, k1, k2, k3⟩ := h (α i) (β i) (γ i)
  refine ⟨m, ?_, ?_, fun j n1 n2 => ?_⟩
  · simp only [inner_add_right, inner_smul_right, k1, k2, k3]; exact h0 i
  · rw [inner_sub_right, inner_X k1 k2 k3, inner_X k1 k2 k3, h1, sub_self]
  · rw [inner_sub_right, inner_X k1 k2 k3, inner_X k1 k2 k3, sub_neg]; exact h2 i j n1 n2

theorem injective (h : Dual p f g) (H : Shape s r R b d) : Function.Injective (X p f g s r R b d) := by
  obtain ⟨m, a1, a2, a3⟩ := h 1 0 0
  obtain ⟨n, b1, b2, b3⟩ := h 0 1 0
  obtain ⟨o, c1, c2, c3⟩ := h 0 0 1
  have r0 := H.r0
  have R0 := H.R0
  have d0 := H.d0
  intro i j hij
  have h1 := congrArg (fun v => ⟪m, v⟫) hij
  have h2 := congrArg (fun v => ⟪n, v⟫) hij
  have h3 := congrArg (fun v => ⟪o, v⟫) hij
  simp only [inner_X a1 a2 a3, inner_X b1 b2 b3, inner_X c1 c2 c3] at h1 h2 h3
  revert h1 h2 h3
  clear hij
  fin_cases i <;> fin_cases j <;> simp [val] <;> intros <;> linarith

theorem small {c : ℝ} (hc : 0 < c) (K : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * K < c := by
  have : ContinuousAt (fun ε : ℝ => ε * K) 0 := by fun_prop
  exact (this.eventually_lt continuousAt_const (by simpa using hc)).filter_mono nhdsWithin_le_nhds

/-- How small `ε` has to be. -/
structure Small (s r R b d k ε : ℝ) : Prop where
  k0 : s < k
  k1 : k < 1
  e0 : 0 < ε
  e1 : ε * 2 < 1 - s
  e2 : ε * b < 1 - s
  e3 : ε * 3 < d * (1 - s)

/-! ### The views near the ridge -/

theorem outline_right (h : Dual p f g) (H : Shape s r R b d) (E : Small s r R b d k ε) :
    HasOutline (X p f g s r R b d) ((1 : ℝ) • p + (-(ε * k)) • f + ε • g) ![1, 5, 3, 6] := by
  obtain ⟨s0, s1, r0, r1, R0, R1, b0, d0, d1⟩ := H
  obtain ⟨k0, k1, e0, e1, e2, e3⟩ := E
  have K0 : 0 < k := by linarith
  have db : 0 < d * b := mul_pos d0 b0
  have db1 : 0 < 1 - d * b := by linarith
  have u1 := mul_pos e0 R0
  have u2 := mul_pos e0 r0
  have u3 := mul_pos e0 K0
  have u4 := mul_pos e0 (sub_pos.2 k1)
  have u5 := mul_pos u1 K0
  have u6 := mul_pos u2 K0
  have u7 := mul_nonneg e0.le (sub_nonneg.2 R1)
  have u8 := mul_nonneg e0.le (sub_nonneg.2 r1)
  have u9 := mul_pos u1 (sub_pos.2 k1)
  have u10 := mul_pos u2 (sub_pos.2 k1)
  have c1 : 0 < 1 - ε * R * k := by linarith
  have v1 := mul_pos b0 (by linarith : 0 < 1 - ε * r)
  have v2 := mul_pos (by linarith : 0 < 2 - d * b) (by linarith : 0 < 1 - ε * r)
  have v3 := mul_pos d0 (by linarith : 0 < 1 - ε * r * k)
  have v4 := mul_pos u1 (by linarith : 0 < 1 - ε * k)
  have v5 := mul_nonneg u1.le s0
  have v6 := mul_pos u1 (sub_pos.2 s1)
  have v7 := mul_pos e0 c1
  have v8 := mul_pos b0 e0
  have v9 := mul_pos (by linarith : 0 < 2 - d * b) e0
  have v10 := mul_pos d0 u3
  have v11 := mul_nonneg d0.le s0
  have v12 := mul_pos db1 u1
  have v13 := mul_pos db u1
  have v14 := mul_pos d0 u5
  have v15 := mul_pos d0 c1
  have v16 := mul_pos (by linarith : 0 < 1 - d) u3
  have v17 := mul_pos b0 u1
  have v18 := mul_pos (by linarith : 0 < 2 - d * b) u1
  have v19 := mul_pos e0 u5
  have v20 := mul_pos db e0
  refine outline_of h (by positivity) _ ![ε * k * d + ε * (2 - d * b), ε * k * (1 + ε * R) - ε * (1 + ε * R * k), -(ε * k * (1 + ε * R)) - ε * (1 - ε * R * k), -(ε * k) + ε * b]
    ![d, 1 + ε * R, -(1 + ε * R), -1] ![-(2 - d * b), 1 + ε * R * k, 1 - ε * R * k, -b] ?_ ?_ ?_
  · intro i; fin_cases i <;> simp <;> ring
  · intro i; fin_cases i <;> simp [val] <;> ring
  · intro i j; fin_cases i <;> fin_cases j <;> simp [val] <;> linarith

theorem outline_left (h : Dual p f g) (H : Shape s r R b d) (E : Small s r R b d k ε) :
    HasOutline (X p f g s r R b d) ((-1 : ℝ) • p + (-(ε * k)) • f + ε • g) ![1, 5, 4, 6] := by
  obtain ⟨s0, s1, r0, r1, R0, R1, b0, d0, d1⟩ := H
  obtain ⟨k0, k1, e0, e1, e2, e3⟩ := E
  have K0 : 0 < k := by linarith
  have db : 0 < d * b := mul_pos d0 b0
  have db1 : 0 < 1 - d * b := by linarith
  have u1 := mul_pos e0 r0
  have u2 := mul_pos e0 R0
  have u3 := mul_pos e0 K0
  have u4 := mul_pos e0 (sub_pos.2 k1)
  have u5 := mul_pos u1 K0
  have u6 := mul_pos u2 K0
  have u7 := mul_nonneg e0.le (sub_nonneg.2 r1)
  have u8 := mul_nonneg e0.le (sub_nonneg.2 R1)
  have u9 := mul_pos u1 (sub_pos.2 k1)
  have u10 := mul_pos u2 (sub_pos.2 k1)
  have c1 : 0 < 1 - ε * r * k := by linarith
  have v1 := mul_pos b0 (by linarith : 0 < 1 - ε * R)
  have v2 := mul_pos (by linarith : 0 < 2 - d * b) (by linarith : 0 < 1 - ε * R)
  have v3 := mul_pos d0 (by linarith : 0 < 1 - ε * R * k)
  have v4 := mul_pos u1 (by linarith : 0 < 1 - s - ε * k)
  have v5 := mul_nonneg u1.le s0
  have v6 := mul_pos u1 (sub_pos.2 s1)
  have v7 := mul_pos e0 c1
  have v8 := mul_pos b0 e0
  have v9 := mul_pos (by linarith : 0 < 2 - d * b) e0
  have v10 := mul_pos d0 u3
  have v11 := mul_nonneg d0.le s0
  have v12 := mul_pos db1 u1
  have v13 := mul_pos db u1
  have v14 := mul_pos d0 u5
  have v15 := mul_pos d0 c1
  have v16 := mul_pos (by linarith : 0 < 1 - d) u3
  have v17 := mul_pos b0 u1
  have v18 := mul_pos (by linarith : 0 < 2 - d * b) u1
  have v19 := mul_pos e0 u5
  have v20 := mul_pos db e0
  refine outline_of h (by positivity) _ ![-(ε * k * d) - ε * (2 - d * b), -(ε * k * (1 + ε * r)) + ε * (1 + ε * r * k), ε * k * (1 + ε * r) + ε * (1 - ε * r * k), ε * k - ε * b]
    ![d, 1 + ε * r, -(1 + ε * r), -1] ![-(2 - d * b), 1 + ε * r * k, 1 - ε * r * k, -b] ?_ ?_ ?_
  · intro i; fin_cases i <;> simp <;> ring
  · intro i; fin_cases i <;> simp [val] <;> ring
  · intro i j; fin_cases i <;> fin_cases j <;> simp [val] <;> linarith

/-- The point where the diagonals cross, for a ridge end at the distance `T`. -/
theorem crossing (H : Shape s r R b d) (E : Small s r R b d k ε) {T : ℝ} (T0 : 0 < T) (T1 : T ≤ 1) :
    ∃ q c : ℝ, 0 < q ∧ q ≤ 1 ∧ d * (1 - q) - q = q * T * ε ∧ -1 ≤ c ∧ c ≤ 1 ∧ c = -((1 - q) * (1 - d * b)) - q * T * (ε * k) := by
  obtain ⟨s0, s1, r0, r1, R0, R1, b0, d0, d1⟩ := H
  obtain ⟨k0, k1, e0, e1, e2, e3⟩ := E
  have K0 : 0 < k := by linarith
  have db : 0 < d * b := mul_pos d0 b0
  have u1 := mul_pos T0 e0
  have hD : 0 < 1 + d + T * ε := by linarith
  have hq : d / (1 + d + T * ε) * (1 + d + T * ε) = d := div_mul_cancel₀ _ hD.ne'
  have q0 : 0 < d / (1 + d + T * ε) := div_pos d0 hD
  have q1 : d / (1 + d + T * ε) ≤ 1 := by rw [div_le_one hD]; linarith
  generalize d / (1 + d + T * ε) = q at *
  have w1 := mul_nonneg (sub_nonneg.2 q1) (by linarith : 0 ≤ 1 - d * b)
  have w2 := mul_nonneg (sub_nonneg.2 q1) db.le
  have w3 : T * (ε * k) ≤ 1 := by linarith [mul_nonneg (sub_nonneg.2 T1) (mul_pos e0 K0).le, mul_pos e0 (sub_pos.2 k1)]
  have w4 := mul_nonneg q0.le (sub_nonneg.2 w3)
  have w5 := mul_pos q0 (mul_pos T0 (mul_pos e0 K0))
  exact ⟨q, _, q0, q1, by linarith, by linarith, by linarith, rfl⟩

theorem mem_segment_axis {c : ℝ} (c0 : -1 ≤ c) (c1 : c ≤ 1) : c • f ∈ segment ℝ (X p f g s r R b d 5) (X p f g s r R b d 6) :=
  ⟨(1 + c) / 2, (1 - c) / 2, by linarith, by linarith, by ring, by simp only [X, foldedRoof, Matrix.cons_val]; module⟩

theorem cross_right (H : Shape s r R b d) (E : Small s r R b d k ε) :
    ∃ y ∈ segment ℝ (X p f g s r R b d 5) (X p f g s r R b d 6), ∃ z ∈ segment ℝ (X p f g s r R b d 1) (X p f g s r R b d 3), ∃ t : ℝ, 0 < t ∧
      y - z = t • ((1 : ℝ) • p + (-(ε * k)) • f + ε • g) := by
  obtain ⟨q, c, q0, q1, hq, c0, c1, hc⟩ := crossing H E H.R0 H.R1
  refine ⟨_, mem_segment_axis c0 c1, _, ⟨1 - q, q, by linarith, q0.le, by ring, rfl⟩, q * R, mul_pos q0 H.R0, ?_⟩
  have : c • f - ((1 - q) • X p f g s r R b d 1 + q • X p f g s r R b d 3) - (q * R) • ((1 : ℝ) • p + (-(ε * k)) • f + ε • g) =
      (d * (1 - q) - q - q * R * ε) • g := by
    rw [hc]; simp only [X, foldedRoof, Matrix.cons_val]; module
  rw [← sub_eq_zero, this, hq, sub_self, zero_smul]

theorem cross_left (H : Shape s r R b d) (E : Small s r R b d k ε) :
    ∃ y ∈ segment ℝ (X p f g s r R b d 5) (X p f g s r R b d 6), ∃ z ∈ segment ℝ (X p f g s r R b d 1) (X p f g s r R b d 4), ∃ t : ℝ, 0 < t ∧
      y - z = t • ((-1 : ℝ) • p + (-(ε * k)) • f + ε • g) := by
  obtain ⟨q, c, q0, q1, hq, c0, c1, hc⟩ := crossing H E H.r0 H.r1
  refine ⟨_, mem_segment_axis c0 c1, _, ⟨1 - q, q, by linarith, q0.le, by ring, rfl⟩, q * r, mul_pos q0 H.r0, ?_⟩
  have : c • f - ((1 - q) • X p f g s r R b d 1 + q • X p f g s r R b d 4) - (q * r) • ((-1 : ℝ) • p + (-(ε * k)) • f + ε • g) =
      (d * (1 - q) - q - q * r * ε) • g := by
    rw [hc]; simp only [X, foldedRoof, Matrix.cons_val]; module
  rw [← sub_eq_zero, this, hq, sub_self, zero_smul]

/-! ### The view along the edge -/

/-- The view `x 5 - x 1 - ε g`. In the coordinates `p` and `g - θ f` of the shadow, `5` is a little above `1`. -/
theorem outline_ring (h : Dual p f g) (H : Shape s r R b d) (e0 : 0 < ε) (e1 : ε < d) :
    HasOutline (X p f g s r R b d) ((0 : ℝ) • p + (2 - d * b) • f + (d - ε) • g) ![1, 0, 4, 3, 2] := by
  obtain ⟨s0, s1, r0, r1, R0, R1, b0, d0, d1⟩ := H
  have db : 0 < d * b := mul_pos d0 b0
  have N0 : 0 < 2 - d * b := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (d - ε) / (2 - d * b) := ⟨_, rfl⟩
  have t0 : 0 < θ := by rw [hθ]; exact div_pos (by linarith) N0
  have t1 : θ < 1 := by rw [hθ, div_lt_one N0]; linarith
  have t2 : θ * (2 - d * b) = d - ε := by rw [hθ]; exact div_mul_cancel₀ _ N0.ne'
  have g1 : r * (θ * (2 - d * b)) = r * (d - ε) := by rw [t2]
  have g2 : R * (θ * (2 - d * b)) = R * (d - ε) := by rw [t2]
  have w1 := mul_nonneg t0.le s0
  have w2 := mul_pos t0 (sub_pos.2 s1)
  have w3 := mul_pos r0 t0
  have w4 := mul_pos R0 t0
  have w5 := mul_nonneg r0.le w1
  have w6 := mul_nonneg R0.le w1
  have w7 := mul_nonneg (sub_nonneg.2 r1) t0.le
  have w8 := mul_nonneg (sub_nonneg.2 R1) t0.le
  have w9 := mul_nonneg (sub_nonneg.2 r1) w1
  have w10 := mul_nonneg (sub_nonneg.2 R1) w1
  have w11 := mul_nonneg (sub_nonneg.2 r1) e0.le
  have w12 := mul_nonneg (sub_nonneg.2 R1) e0.le
  have w13 := mul_pos r0 (by linarith : 0 < 1 - θ * s)
  have w14 := mul_pos R0 (by linarith : 0 < 1 - θ * s)
  have w15 := mul_pos r0 w2
  have w16 := mul_pos R0 w2
  have w17 := mul_pos r0 e0
  have w18 := mul_pos R0 e0
  refine outline_of h (by positivity) _ ![θ * (1 + s) + ε, 1 - θ * s, 0, -(1 + θ * s), -(θ * (1 - s) + ε)] ![θ, -(θ * (1 - r)), -θ, -(θ * (1 - R)), θ]
    ![-1, 1 - r, 1, 1 - R, -1] ?_ ?_ ?_
  · intro i; fin_cases i <;> simp <;> linarith
  · intro i; fin_cases i <;> simp [val] <;> linarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp [val] <;> linarith

theorem edge_eq : X p f g s r R b d 5 - X p f g s r R b d 1 = (0 : ℝ) • p + (2 - d * b) • f + (d - 0) • g := by
  simp only [X, foldedRoof, Matrix.cons_val]; module

theorem mem_closure_ring (h : Dual p f g) (H : Shape s r R b d) :
    X p f g s r R b d 5 - X p f g s r R b d 1 ∈ closure {w | HasOutline (X p f g s r R b d) w ![1, 0, 4, 3, 2]} := by
  have c : Continuous fun ε : ℝ => (0 : ℝ) • p + (2 - d * b) • f + (d - ε) • g := by fun_prop
  rw [edge_eq]
  refine mem_closure_of_tendsto (c.continuousAt.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0 : ℝ)) _) ?_
  filter_upwards [Ioo_mem_nhdsGT H.d0] with ε hε using outline_ring h H hε.1 hε.2

/-- The plane through `0`, `2` and `4`. -/
theorem plane (h : Dual p f g) (H : Shape s r R b d) : let x := X p f g s r R b d
    ∃ m : ℝ³, 0 < ⟪m, x 5 - x 1⟫ ∧ ⟪m, x 2 - x 0⟫ = 0 ∧ ⟪m, x 1 - x 0⟫ < 0 ∧ ⟪m, x 3 - x 0⟫ ≤ 0 ∧ ⟪m, x 4 - x 0⟫ ≤ 0 := by
  intro x
  obtain ⟨m, k1, k2, k3⟩ := h s 1 (-(r * s))
  obtain ⟨s0, s1, r0, r1, R0, R1, b0, d0, d1⟩ := H
  have w1 := mul_nonneg R0.le s0
  have w2 := mul_nonneg r0.le s0
  have w3 := mul_nonneg d0.le (by nlinarith : 0 ≤ 1 - r * s)
  have w4 := mul_pos d0 (by nlinarith : 0 < 1 - r * s)
  refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [x, inner_sub_right (𝕜 := ℝ) m (X _ _ _ _ _ _ _ _ _), inner_X k1 k2 k3] <;> simp only [val, Matrix.cons_val] <;> linarith

/-! ### The lever -/

/-- A vector in the cone of the two views near the ridge. -/
theorem cone {A S : ℝ} (e0 : 0 < ε) (h : ε * |A| ≤ S) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ A • p + (-(S * k)) • f + S • g = c₁ • ((1 : ℝ) • p + (-(ε * k)) • f + ε • g) + c₂ • ((-1 : ℝ) • p + (-(ε * k)) • f + ε • g) := by
  obtain ⟨T, hT⟩ : ∃ T, T = S / ε := ⟨_, rfl⟩
  have h1 : S = T * ε := by rw [hT]; field_simp
  have h2 : |A| ≤ T := by rw [hT, le_div_iff₀ e0]; linarith
  rw [abs_le] at h2
  exact ⟨(T + A) / 2, (T - A) / 2, by linarith, by linarith, by rw [h1]; module⟩

theorem cone_mem {Q : Set ℝ³} {u v : ℝ³} (hu : u ∈ Q) (hv : v ∈ Q) {c₁ c₂ : ℝ} (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂) :
    c₁ • u + c₂ • v ∈ closure (Submodule.span ℝ≥0 Q : Set ℝ³) :=
  subset_closure (add_mem (Submodule.smul_mem _ (⟨c₁, h1⟩ : ℝ≥0) (Submodule.subset_span hu)) (Submodule.smul_mem _ (⟨c₂, h2⟩ : ℝ≥0) (Submodule.subset_span hv)))

theorem locallyRupert (h : Dual p f g) (H : Shape s r R b d) : IsLocallyRupert (univ.image (X p f g s r R b d)) := by
  have hs : 0 < 1 - s := sub_pos.2 H.s1
  have s0 := H.s0
  have d0 := H.d0
  have db : 0 < d * b := mul_pos d0 H.b0
  have hd : d + d * b ≤ 1 := by linarith [H.d1]
  have ds := mul_nonneg d0.le s0
  have ds1 := mul_pos d0 hs
  obtain ⟨k, hk⟩ : ∃ k, k = (1 + s) / 2 := ⟨_, rfl⟩
  have k4 : 0 < k + s := by linarith
  have k3 : 0 < k - s := by linarith
  -- the coefficients of `g - k f`
  obtain ⟨S, hS⟩ : ∃ S, S = (2 - d * b - s * d) / (k + s) := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; exact div_pos (by linarith) k4
  have S1 : S * (k + s) = 2 - d * b - s * d := by rw [hS]; exact div_mul_cancel₀ _ k4.ne'
  obtain ⟨S', hS'⟩ : ∃ S', S' = (2 - d * b + s * d) / (k - s) := ⟨_, rfl⟩
  have S0' : 0 < S' := by rw [hS']; exact div_pos (by linarith) k3
  have S1' : S' * (k - s) = 2 - d * b + s * d := by rw [hS']; exact div_mul_cancel₀ _ k3.ne'
  have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, e0, e1, e2, e3, e4, e5⟩ := (pos.and ((small hs 2).and ((small hs b).and ((small ds1 3).and
    ((small S0 |(S + d) * (r - 1)|).and (small S0' |(S' + d) * (1 - R)|)))))).exists
  have E : Small s r R b d k ε := ⟨by linarith, by linarith, e0, e1, e2, e3⟩
  refine leverAlongAnEdgeIsLocallyRupert _ (injective h H) (mem_closure_ring h H) (plane h H) ?_ ?_
  · obtain ⟨c₁, c₂, h1, h2, hc⟩ := cone (p := p) (f := f) (g := g) (k := k) e0 e4.le
    refine ⟨S + d, by linarith, ?_⟩
    have : (S + d) • (X p f g s r R b d 4 - X p f g s r R b d 0) - (X p f g s r R b d 5 - X p f g s r R b d 1) =
        ((S + d) * (r - 1)) • p + (-(S * k)) • f + S • g := by
      have e : -(S * k) = (S + d) * s - (2 - d * b) := by linarith
      rw [e]; simp only [X, foldedRoof, Matrix.cons_val]; module
    rw [this, hc]
    refine cone_mem ?_ ?_ h1 h2
    · exact ⟨3, 6, by decide, outline_right h H E, cross_right H E⟩
    · exact ⟨4, 6, by decide, outline_left h H E, cross_left H E⟩
  · obtain ⟨c₁, c₂, h1, h2, hc⟩ := cone (p := p) (f := f) (g := g) (k := k) e0 e5.le
    refine ⟨S' + d, by linarith, ?_⟩
    have : (S' + d) • (X p f g s r R b d 3 - X p f g s r R b d 2) - (X p f g s r R b d 5 - X p f g s r R b d 1) =
        ((S' + d) * (1 - R)) • p + (-(S' * k)) • f + S' • g := by
      have e : -(S' * k) = -((S' + d) * s) - (2 - d * b) := by linarith
      rw [e]; simp only [X, foldedRoof, Matrix.cons_val]; module
    rw [this, hc]
    refine cone_mem ?_ ?_ h1 h2
    · exact ⟨3, 6, by decide, outline_right h H E, cross_right H E⟩
    · exact ⟨4, 6, by decide, outline_left h H E, cross_left H E⟩

theorem Dual.neg (h : Dual p f g) : Dual (-p) f g := fun α β γ => by
  obtain ⟨m, h1, h2, h3⟩ := h (-α) β γ
  exact ⟨m, by rw [inner_neg_right, h1, neg_neg], h2, h3⟩

end FoldedRoof

open FoldedRoof in
theorem foldedRoofIsLocallyRupert : FoldedRoofIsLocallyRupert := by
  intro p f g s r R a b d h hs r0 r1 R0 R1 b0 d0 d1
  have h' := (dual h).shift a
  rw [abs_lt] at hs
  rw [recenter]
  rcases le_total 0 s with s0 | s0
  · exact locallyRupert h' ⟨s0, hs.2, r0, r1, R0, R1, b0, d0, d1⟩
  · rw [← image_neg]
    exact locallyRupert h'.neg ⟨by linarith, by linarith, R0, R1, r0, r1, b0, d0, d1⟩

/-- Roofs with a parallel ridge (`roof`) are the case `s = 0`. If both parts of the ridge are positive and at most 1, they are locally Rupert. -/
theorem roof_isLocallyRupert {e f g : ℝ³} {r a b d : ℝ} (h : LinearIndependent ℝ ![e, f, g]) (ha : |a| < r) (hr : r + |a| ≤ 1) (b0 : 0 < b) (d0 : 0 < d)
    (d1 : d * (b + 1) ≤ 1) : IsLocallyRupert (univ.image (roof e f g r a b d)) := by
  have k : roof e f g r a b d = foldedRoof e f g 0 r r a b d := by
    funext i; fin_cases i <;> simp [roof, foldedRoof]
  have a1 := le_abs_self a
  have a2 := neg_abs_le a
  rw [k]
  exact foldedRoofIsLocallyRupert e f g 0 r r a b d h (by simp) (by linarith) (by linarith) (by linarith) (by linarith) b0 d0 d1

end MinimalityExtra
