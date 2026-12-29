module

public import MinimalityExtra
public import MinimalityExtra.FoldedRoof
public import MinimalityExtra.LeverInAnyDirection

/-!
# Two faces at a pole: a quadrilateral and a pentagon

Proofs of `TwoFacesAtAPoleWithAnIntervalIsLocallyRupert`, `TwoFacesAtAPoleIsLocallyRupert` and `BoxOfPentagonalBipyramidsIsLocallyRupert`.

- `outline_quad`, `rises`: next to the common direction `W` of the two faces, the outline is `P, A, Q, D`, and `P Q` is in front.
- `outline_pent`: next to the edge from `A` to `P`, the outline is `B, C, D, E` with `P` or with `A`.
- `unimodal_outline`: one of these two pentagons is unimodal.
- `locallyRupert_of_ends`: it is enough to look at the two ends of the interval.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace TwoFaces

open FoldedRoof (Dual dual)
open LeverAlongAnEdge (outline_of_cross)

variable {A D W : ℝ³} {m n r l t k u v h : ℝ}

/-- The two shadows. -/
structure Shape (m n r l t k u v h : ℝ) : Prop where
  m0 : 0 < m
  m1 : m < 1
  r0 : 0 < r
  r1 : r < 1
  nr : 1 < n + r
  l0 : 0 < l
  t0 : 0 < t
  k0 : 0 < k
  v0 : 0 < v
  h0 : 0 ≤ h
  uv : 1 < u + v
  e1 : v * l + (1 - u) * t < v
  e2 : (1 - v) * l + u * t < u
  q1 : r * h + (1 - n) * v < r
  q2 : (1 - r) * h + n * v < n

/-- The hypotheses can be satisfied, with `1 < l + t`. -/
theorem shape_example : Shape (4 / 5) 1 (4 / 5) (3 / 5) (3 / 5) 1 (4 / 5) (4 / 5) (1 / 10) ∧ (1 : ℝ) < 3 / 5 + 3 / 5 :=
  ⟨by constructor <;> norm_num, by norm_num⟩

/-- The hypotheses can be satisfied, with `l + t < 1` and a positive function on the interval. -/
theorem interval_example : Shape (3 / 10) 1 (9 / 10) (1 / 2) (9 / 20) 1 (4 / 5) (4 / 5) (1 / 10) ∧ (1 / 2 + 9 / 20 : ℝ) < 1 ∧
    ∀ X : ℝ, 0 ≤ X → 0 < 9 / 10 * (1 / 2 + 1 * X) + (1 - 9 / 20) * ((1 - 1) * X - 3 / 10) :=
  ⟨by constructor <;> norm_num, by norm_num, fun X h => by linarith only [h]⟩

theorem Shape.n0 (H : Shape m n r l t k u v h) : 0 < n := by linarith only [H.nr, H.r1]

theorem Shape.v1 (H : Shape m n r l t k u v h) : v < 1 := by
  by_contra c
  linarith only [H.q2, mul_nonneg (sub_nonneg.2 H.r1.le) H.h0, mul_nonneg H.n0.le (sub_nonneg.2 (not_lt.1 c))]

theorem Shape.u0 (H : Shape m n r l t k u v h) : 0 < u := by linarith [H.uv, H.v1]

theorem Shape.t1 (H : Shape m n r l t k u v h) : t < 1 := by
  by_contra c
  linarith only [H.e2, mul_pos (sub_pos.2 H.v1) H.l0, mul_nonneg H.u0.le (sub_nonneg.2 (not_lt.1 c))]

/-- The products of a normal with the vertices. -/
def val (m n r l t k u v h X Y Z : ℝ) : Fin 7 → ℝ := ![0, X, m * X + Z, r * Y + n * Z, Y, l * X + t * Y - k * Z, u * X + v * Y + h * Z]

theorem inner_points {w : ℝ³} {X Y Z : ℝ} (h1 : ⟪w, A⟫ = X) (h2 : ⟪w, D⟫ = Y) (h3 : ⟪w, W⟫ = Z) (j : Fin 7) :
    ⟪w, twoFacesAtAPole A D W m n r l t k u v h j⟫ = val m n r l t k u v h X Y Z j := by
  fin_cases j <;> simp [twoFacesAtAPole, val, inner_add_right, inner_sub_right, inner_smul_right, h1, h2, h3]

/-- A strict inequality is still true next to `0`. -/
theorem near {f : ℝ → ℝ} (hf : Continuous f) (h : 0 < f 0) : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < f ε :=
  hf.continuousAt.eventually_const_lt h

/-! ### The quadrilateral -/

/-- The shadow along `W - ε (A + D)`. The points `B` and `C` are now strictly inside. -/
theorem outline_quad (L : Dual A D W) (H : Shape m n r l t k u v h) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasOutline (twoFacesAtAPole A D W m n r l t k u v h) (W - ε • (A + D)) ![0, 1, 6, 4] := by
  have n0 := H.n0
  have v1 := H.v1
  have u0 := H.u0
  obtain ⟨m0, m1, r0, r1, nr, l0, t0, k0, v0, h0, uv, e1, e2, q1, q2⟩ := H
  have w1 := mul_pos (sub_pos.2 m1) v0
  have w2 := mul_pos (sub_pos.2 m1) (sub_pos.2 v1)
  have w3 := mul_pos r0 (sub_pos.2 uv)
  have w4 := mul_pos (sub_pos.2 r1) v0
  have w5 := mul_pos u0 (sub_pos.2 r1)
  have a1 := near (f := fun ε => t - k * ε) (by fun_prop) (by simpa)
  have a2 := near (f := fun ε => l - k * ε) (by fun_prop) (by simpa)
  have a3 := near (f := fun ε => (u + h * ε - 1) * ε - (v + h * ε) * (m + ε - 1)) (by fun_prop) (by simp; linarith)
  have a4 := near (f := fun ε => (u + h * ε - 1) * (r + n * ε) - (v + h * ε) * (n * ε - 1)) (by fun_prop) (by simp; linarith)
  have a5 := near (f := fun ε => (u + h * ε - 1) * (t - k * ε) - (v + h * ε) * (l - k * ε - 1)) (by fun_prop) (by simp; linarith)
  have a6 := near (f := fun ε => (u + h * ε) * (1 - ε) - (m + ε) * (1 - (v + h * ε))) (by fun_prop) (by simp; linarith)
  have a7 := near (f := fun ε => (u + h * ε) * (1 - (r + n * ε)) - n * ε * (1 - (v + h * ε))) (by fun_prop) (by simp; linarith)
  have a8 := near (f := fun ε => (u + h * ε) * (1 - (t - k * ε)) - (l - k * ε) * (1 - (v + h * ε))) (by fun_prop) (by simp; linarith)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds a1, nhdsWithin_le_nhds a2, nhdsWithin_le_nhds a3, nhdsWithin_le_nhds a4, nhdsWithin_le_nhds a5,
    nhdsWithin_le_nhds a6, nhdsWithin_le_nhds a7, nhdsWithin_le_nhds a8] with ε ε0 a1 a2 a3 a4 a5 a6 a7 a8
  have ε0 : 0 < ε := ε0
  obtain ⟨m₁, b1, b2, b3⟩ := L 1 0 ε
  obtain ⟨m₂, c1, c2, c3⟩ := L 0 1 ε
  obtain ⟨m₃, d1, d2, d3⟩ := L 0 0 1
  have p1 := mul_pos n0 ε0
  have p2 := mul_nonneg h0 ε0.le
  refine outline_of_cross (val m n r l t k u v h 1 0 ε) (val m n r l t k u v h 0 1 ε) (m₁ := m₁) (m₂ := m₂) ?_ ?_ ?_ (inner_points b1 b2 b3) (inner_points c1 c2 c3) ?_
  · intro e
    have := congrArg (fun z => ⟪m₃, z⟫) e
    simp [inner_sub_right, inner_add_right, inner_smul_right, d1, d2, d3] at this
  · simp [inner_sub_right, inner_add_right, inner_smul_right, b1, b2, b3]
  · simp [inner_sub_right, inner_add_right, inner_smul_right, c1, c2, c3]
  · intro i j j1 j2
    revert j1 j2
    fin_cases i <;> fin_cases j <;> simp [val] <;> linarith

/-- `P Q` passes in front of `A D`. So the direction from `A` to `P` rises. -/
theorem rises (L : Dual A D W) (H : Shape m n r l t k u v h) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), RisesInView (twoFacesAtAPole A D W m n r l t k u v h) (W - ε • (A + D)) (-A) := by
  filter_upwards [outline_quad L H, self_mem_nhdsWithin] with ε ho ε0
  have ε0 : 0 < ε := ε0
  have p := mul_nonneg H.h0 ε0.le
  have u0 := H.u0
  have v0 := H.v0
  have uv := H.uv
  have N : 0 < u + v + 2 * (h * ε) := by linarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ * (u + v + 2 * (h * ε)) = 1 := ⟨_, inv_mul_cancel₀ N.ne'⟩
  have τ0 : 0 < τ := pos_of_mul_pos_left (hτ ▸ one_pos) N.le
  have τ1 : τ < 1 := by nlinarith only [p, u0, v0, uv, hτ]
  have s0 : 0 < τ * (v + h * ε) := mul_pos τ0 (by linarith)
  have s1 : 0 < τ * (u + h * ε) := mul_pos τ0 (by linarith)
  refine ⟨_, by decide, ho, ⟨τ • (u • A + v • D + h • W), ⟨1 - τ, τ, by linarith, τ0, by ring, by simp [twoFacesAtAPole]⟩,
    (τ * (u + h * ε)) • A + (τ * (v + h * ε)) • D, ⟨_, _, s1, s0, by linarith, by simp [twoFacesAtAPole]⟩, τ * h, mul_nonneg τ0.le H.h0, by module⟩,
    0, by simpa [twoFacesAtAPole] using left_mem_segment ℝ _ _, A, by simpa [twoFacesAtAPole] using left_mem_segment ℝ _ _, 1, one_pos, by simp⟩

/-! ### The pentagons -/

/-- The shadow along `-A + ε D`, in the coordinates of `W` and `D`. For `0 < ε` the corner `P` hides `A`, and for `ε < 0` the corner `A` hides `P`. -/
theorem outline_pent (L : Dual A D W) (H : Shape m n r l t k u v h) : ∀ᶠ ε in 𝓝 (0 : ℝ),
    (0 < ε → HasOutline (twoFacesAtAPole A D W m n r l t k u v h) (-A + ε • D) ![0, 2, 3, 4, 5]) ∧
    (ε < 0 → HasOutline (twoFacesAtAPole A D W m n r l t k u v h) (-A + ε • D) ![1, 2, 3, 4, 5]) := by
  have n0 := H.n0
  have v1 := H.v1
  have u0 := H.u0
  have t1 := H.t1
  obtain ⟨m0, m1, r0, r1, nr, l0, t0, k0, v0, h0, uv, e1, e2, q1, q2⟩ := H
  have w1 := mul_pos r0 k0
  have w2 := mul_pos t0 (by linarith only [nr] : 0 < n + r - 1)
  have w3 := mul_pos r0 (sub_pos.2 t1)
  have w4 := mul_pos n0 (sub_pos.2 t1)
  have w5 := mul_pos k0 (sub_pos.2 r1)
  have w6 := mul_pos k0 (sub_pos.2 v1)
  have w7 := mul_nonneg (sub_pos.2 t1).le h0
  have w8 := mul_pos k0 r0
  have w9 := mul_pos t0 n0
  have w10 := mul_pos k0 v0
  have w11 := mul_nonneg t0.le h0
  -- the five sides; the first corner is `(0, z)`, where `z` is `0` or `ε`
  have key : ∀ z : ℝ → ℝ, Continuous z → z 0 = 0 → ∀ᶠ ε in 𝓝 (0 : ℝ),
      (0 < r - z ε - n * (m * ε - z ε) ∧ 0 < 1 - z ε ∧ 0 < l * ε + t - z ε + k * (m * ε - z ε) ∧ 0 < u * ε + v - z ε - h * (m * ε - z ε)) ∧
      (0 < (n - 1) * (0 - m * ε) + (r - m * ε) ∧ 0 < (n - 1) * (ε - m * ε) + (r - m * ε) ∧ 0 < (n - 1) * (1 - m * ε) + (r - m * ε) ∧
        0 < (n - 1) * (l * ε + t - m * ε) + (r - m * ε) * (k + 1) ∧ 0 < (n - 1) * (u * ε + v - m * ε) - (r - m * ε) * (h - 1)) ∧
      (0 < n * (1 - ε) ∧ 0 < n * (1 - m * ε) - (1 - r) ∧ 0 < n * (1 - (l * ε + t)) + (1 - r) * k ∧ 0 < n * (1 - (u * ε + v)) - (1 - r) * h) ∧
      (0 < k * (1 - ε) ∧ 0 < k * (1 - m * ε) + (1 - (l * ε + t)) ∧ 0 < k * (1 - r) + (1 - (l * ε + t)) * n ∧ 0 < k * (1 - (u * ε + v)) + (1 - (l * ε + t)) * h) ∧
      (0 < k * (m * ε - z ε) + (l * ε + t - z ε) ∧ 0 < k * (r - z ε) + (l * ε + t - z ε) * n ∧ 0 < k * (1 - z ε) ∧ 0 < k * (u * ε + v - z ε) + (l * ε + t - z ε) * h) := by
    intro z hz z0
    simp only [eventually_and]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
      refine near (by fun_prop) ?_ <;> simp only [z0, mul_zero, zero_add, sub_zero, add_zero] <;> linarith
  filter_upwards [key (fun _ => 0) continuous_const rfl, key (fun ε => ε) continuous_id rfl] with ε a b
  obtain ⟨m₁, b1, b2, b3⟩ := L 0 0 1
  obtain ⟨m₂, c1, c2, c3⟩ := L ε 1 0
  obtain ⟨m₃, d1, d2, d3⟩ := L 1 0 0
  have hw : -A + ε • D ≠ 0 := by
    intro e
    have := congrArg (fun z => ⟪m₃, z⟫) e
    simp [inner_add_right, inner_smul_right, d1, d2] at this
  have o1 : ⟪m₁, -A + ε • D⟫ = 0 := by simp [inner_add_right, inner_smul_right, b1, b2]
  have o2 : ⟪m₂, -A + ε • D⟫ = 0 := by simp [inner_add_right, inner_smul_right, c1, c2]
  constructor
  · intro ε0
    have p1 := mul_pos k0 ε0
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7, a8, a9⟩, ⟨a10, a11, a12, a13⟩, ⟨a14, a15, a16, a17⟩, ⟨a18, a19, a20, a21⟩⟩ := a
    refine outline_of_cross (val m n r l t k u v h 0 0 1) (val m n r l t k u v h ε 1 0) hw o1 o2 (inner_points b1 b2 b3) (inner_points c1 c2 c3) fun i j j1 j2 => ?_
    revert j1 j2
    fin_cases i <;> fin_cases j <;> simp [val] <;> linarith only [ε0, b, p1, a4, n0, k0, a19, a21]
  · intro ε0
    have p1 := mul_neg_of_pos_of_neg k0 ε0
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7, a8, a9⟩, ⟨a10, a11, a12, a13⟩, ⟨a14, a15, a16, a17⟩, ⟨a18, a19, a20, a21⟩⟩ := b
    refine outline_of_cross (val m n r l t k u v h 0 0 1) (val m n r l t k u v h ε 1 0) hw o1 o2 (inner_points b1 b2 b3) (inner_points c1 c2 c3) fun i j j1 j2 => ?_
    revert j1 j2
    fin_cases i <;> fin_cases j <;> simp [val] <;> linarith only [ε0, a, p1, a4, n0, w1, w5, a19, a21]

theorem tendsto_view : Tendsto (fun ε : ℝ => -A + ε • D) (𝓝 0) (𝓝 (-A)) := by
  have : Continuous fun ε : ℝ => -A + ε • D := by fun_prop
  simpa using this.tendsto 0

theorem closure_P (L : Dual A D W) (H : Shape m n r l t k u v h) : -A ∈ closure {w | HasOutline (twoFacesAtAPole A D W m n r l t k u v h) w ![0, 2, 3, 4, 5]} := by
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun ε : ℝ => -A + ε • D) (tendsto_view.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [nhdsWithin_le_nhds (outline_pent L H), self_mem_nhdsWithin] with ε h ε0 using h.1 ε0

theorem closure_A (L : Dual A D W) (H : Shape m n r l t k u v h) : -A ∈ closure {w | HasOutline (twoFacesAtAPole A D W m n r l t k u v h) w ![1, 2, 3, 4, 5]} := by
  refine mem_closure_of_tendsto (b := 𝓝[<] (0 : ℝ)) (f := fun ε : ℝ => -A + ε • D) (tendsto_view.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [nhdsWithin_le_nhds (outline_pent L H), self_mem_nhdsWithin] with ε h ε0 using h.2 ε0

/-! ### The heights -/

/-- Outside one side of the pentagon, each corner has a higher neighbor. The heights are given in the order of the corners. -/
def UnimodalOutline (V : Fin 5 → ℝ) : Prop := ∃ p, ∀ i, i ≠ p → i ≠ p + 1 → V i < V (i - 1) ∨ V i < V (i + 1)

theorem unimodal0 {a b c d e : ℝ} (h2 : c < b) (h3 : d < c) (h4 : e < a) : UnimodalOutline ![a, b, c, d, e] :=
  ⟨0, LeverPentagon.fin5 (fun h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ _ => .inl h2) (fun _ _ => .inl h3) fun _ _ => .inr h4⟩

theorem unimodal1 {a b c d e : ℝ} (h0 : a < b) (h3 : d < c) (h4 : e < d ∨ e < a) : UnimodalOutline ![a, b, c, d, e] :=
  ⟨1, LeverPentagon.fin5 (fun _ _ => .inr h0) (fun h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ _ => .inl h3) fun _ _ => h4⟩

theorem unimodal2 {a b c d e : ℝ} (h0 : a < b) (h1 : b < c) (h4 : e < d) : UnimodalOutline ![a, b, c, d, e] :=
  ⟨2, LeverPentagon.fin5 (fun _ _ => .inr h0) (fun _ _ => .inr h1) (fun h => absurd rfl h) (fun _ h => absurd rfl h) fun _ _ => .inl h4⟩

/-- One of the two pentagons is unimodal. The heights of `A`, `D`, `W` are `-a`, `y`, `z`. -/
theorem unimodal_outline (H : Shape m n r l t k u v h) (F : ∀ X, 0 ≤ X → X ≤ m → l + t + k * X ≤ 1 → 0 < r * (l + k * X) + (1 - t) * ((1 - n) * X - m)) {a y z : ℝ}
    (a0 : 0 < a) (z0 : 0 ≤ z) :
    UnimodalOutline ![0, z - m * a, r * y + n * z, y, -(l * a) + t * y - k * z] ∨ UnimodalOutline ![-a, z - m * a, r * y + n * z, y, -(l * a) + t * y - k * z] := by
  have n0 := H.n0
  have t1 := H.t1
  obtain ⟨m0, m1, r0, r1, nr, l0, t0, k0, -, -, -, -, -, -, -⟩ := H
  have la := mul_pos l0 a0
  have kz := mul_nonneg k0.le z0
  have nz := mul_nonneg n0.le z0
  have ma := mul_pos m0 a0
  have AB : -a < z - m * a := by linarith only [z0, mul_pos (sub_pos.2 m1) a0]
  rcases le_or_gt 0 y with y0 | y0
  · have ED : -(l * a) + t * y - k * z < y := by linarith [mul_nonneg (sub_pos.2 t1).le y0]
    rcases lt_or_ge y (r * y + n * z) with c | c
    · exact .inr (unimodal1 AB c (.inl ED))
    · refine .inr (unimodal2 AB ?_ ED)
      rcases le_or_gt 1 n with n1 | n1
      · linarith [mul_nonneg (sub_nonneg.2 n1) z0, mul_nonneg r0.le y0]
      · by_contra g
        linarith only [mul_nonneg n0.le (sub_nonneg.2 (not_lt.1 g)), mul_nonneg (sub_pos.2 n1).le (sub_nonneg.2 c), mul_pos n0 ma,
          mul_nonneg (by linarith : 0 ≤ n + r - 1) y0]
  · have DC : y < r * y + n * z := by linarith [mul_neg_of_pos_of_neg (sub_pos.2 r1) y0]
    have EP : -(l * a) + t * y - k * z < 0 := by linarith [mul_neg_of_pos_of_neg t0 y0]
    by_cases g1 : 0 < z - m * a
    · exact .inl (unimodal1 g1 DC (.inr EP))
    by_cases g2 : r * y + n * z < z - m * a
    · exact .inl (unimodal0 g2 DC EP)
    by_cases g3 : -(l * a) + t * y - k * z < y
    · exact .inr (unimodal1 AB DC (.inl g3))
    by_cases g4 : -(l * a) + t * y - k * z < -a
    · exact .inr (unimodal1 AB DC (.inr g4))
    exfalso
    rw [not_lt] at g1 g2 g3 g4
    have s1 := mul_nonneg (sub_pos.2 t1).le (sub_nonneg.2 g4)
    have s2 := mul_nonneg t0.le (sub_nonneg.2 g3)
    have s3 := mul_nonneg r0.le (sub_nonneg.2 g3)
    have s4 := mul_nonneg (sub_pos.2 t1).le (sub_nonneg.2 g2)
    obtain ⟨X, rfl⟩ : ∃ X, z = X * a := ⟨z / a, (div_mul_cancel₀ z a0.ne').symm⟩
    have X0 : 0 ≤ X := nonneg_of_mul_nonneg_left z0 a0
    have X1 : X ≤ m := le_of_mul_le_mul_right (by linarith) a0
    have X2 : l + t + k * X ≤ 1 := le_of_mul_le_mul_right (by linarith) a0
    linarith [mul_pos (F X X0 X1 X2) a0]

theorem locallyRupert (L : Dual A D W) (H : Shape m n r l t k u v h)
    (F : ∀ X, 0 ≤ X → X ≤ m → l + t + k * X ≤ 1 → 0 < r * (l + k * X) + (1 - t) * ((1 - n) * X - m)) :
    IsLocallyRupert (univ.image (twoFacesAtAPole A D W m n r l t k u v h)) := by
  refine leverInAnyDirectionIsLocallyRupert 7 _ (-A) ?_ fun w w0 hw => ?_
  · obtain ⟨m₃, d1, -, -⟩ := L 1 0 0
    intro e
    simp [neg_eq_zero.1 e] at d1
  have z0 : 0 ≤ ⟪w, W⟫ := by
    have c : Tendsto (fun ε : ℝ => ⟪w, W - ε • (A + D)⟫) (𝓝[>] 0) (𝓝 ⟪w, W⟫) := by
      have : Continuous fun ε : ℝ => ⟪w, W - ε • (A + D)⟫ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto c ((rises L H).mono fun ε h => (hw _ h).le)
  rw [inner_neg_right] at w0
  have V := fun j => inner_points (m := m) (n := n) (r := r) (l := l) (t := t) (k := k) (u := u) (v := v) (h := h) (w := w) (A := A) (D := D) (W := W) rfl rfl rfl j
  rcases unimodal_outline H F (y := ⟪w, D⟫) w0 z0 with ⟨p, hp⟩ | ⟨p, hp⟩
  · refine ⟨2, _, by decide, closure_P L H, p, fun i i1 i2 => ?_⟩
    have e : ∀ i, ⟪w, twoFacesAtAPole A D W m n r l t k u v h ((![0, 2, 3, 4, 5] : Fin 5 → Fin 7) i)⟫ =
        (![0, ⟪w, W⟫ - m * -⟪w, A⟫, r * ⟪w, D⟫ + n * ⟪w, W⟫, ⟪w, D⟫, -(l * -⟪w, A⟫) + t * ⟪w, D⟫ - k * ⟪w, W⟫] : Fin 5 → ℝ) i := by
      intro i; rw [V]; fin_cases i <;> simp [val]; ring
    simp only [e]
    exact hp i i1 i2
  · refine ⟨2, _, by decide, closure_A L H, p, fun i i1 i2 => ?_⟩
    have e : ∀ i, ⟪w, twoFacesAtAPole A D W m n r l t k u v h ((![1, 2, 3, 4, 5] : Fin 5 → Fin 7) i)⟫ =
        (![- -⟪w, A⟫, ⟪w, W⟫ - m * -⟪w, A⟫, r * ⟪w, D⟫ + n * ⟪w, W⟫, ⟪w, D⟫, -(l * -⟪w, A⟫) + t * ⟪w, D⟫ - k * ⟪w, W⟫] : Fin 5 → ℝ) i := by
      intro i; rw [V]; fin_cases i <;> simp [val]; ring
    simp only [e]
    exact hp i i1 i2

/-- It is enough that the affine function is positive at the two ends of the interval. -/
theorem locallyRupert_of_ends (L : LinearIndependent ℝ ![A, D, W]) (H : Shape m n r l t k u v h) {b : ℝ} (hb : b = min m ((1 - t - l) / k))
    (F0 : 0 < r * l - (1 - t) * m) (F1 : 0 < r * (l + k * b) + (1 - t) * ((1 - n) * b - m)) :
    IsLocallyRupert (univ.image (twoFacesAtAPole A D W m n r l t k u v h)) := by
  refine locallyRupert (dual L) H fun X X0 X1 X2 => ?_
  have Xb : X ≤ b := hb ▸ le_min X1 ((le_div_iff₀ H.k0).2 (by linarith))
  rcases X0.eq_or_lt with rfl | X0
  · linarith
  · have b0 : 0 < b := X0.trans_le Xb
    refine pos_of_mul_pos_right (a := b) ?_ b0.le
    linarith [mul_pos X0 F1, mul_nonneg (sub_nonneg.2 Xb) F0.le]

end TwoFaces

theorem twoFacesAtAPoleWithAnIntervalIsLocallyRupert : TwoFacesAtAPoleWithAnIntervalIsLocallyRupert :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ L m0 m1 r0 r1 nr l0 t0 k0 v0 h0 uv e1 e2 q1 q2 F =>
    TwoFaces.locallyRupert (FoldedRoof.dual L) ⟨m0, m1, r0, r1, nr, l0, t0, k0, v0, h0, uv, e1, e2, q1, q2⟩ F

theorem twoFacesAtAPoleIsLocallyRupert : TwoFacesAtAPoleIsLocallyRupert :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ L m0 m1 r0 r1 nr l0 t0 k0 v0 h0 uv e1 e2 q1 q2 lt =>
    twoFacesAtAPoleWithAnIntervalIsLocallyRupert _ _ _ _ _ _ _ _ _ _ _ _ L m0 m1 r0 r1 nr l0 t0 k0 v0 h0 uv e1 e2 q1 q2
      fun _ X0 _ X2 => absurd X2 (by linarith only [lt, X2, mul_nonneg k0.le X0])

theorem boxOfPentagonalBipyramidsIsLocallyRupert : BoxOfPentagonalBipyramidsIsLocallyRupert := by
  intro A D W m n r l t k u v h L m0 m1 r0 r1 n0 n1 u0 u1 v0 v1 h0 h1 l0 l1 t0 t1 k0
  refine twoFacesAtAPoleIsLocallyRupert A D W m n r l t k u v h L (by linarith only [m0]) m1 (by linarith only [r0, l0,
    l1]) r1 (by linarith only [r0, n0, l0, l1]) (by linarith only [l0, l1])
    (by linarith only [l0, l1, t0]) k0 (by linarith only [v0, l0, l1]) h0 (by linarith only [u0, v0, l0, l1])
    ?_ ?_ ?_ ?_ (by linarith only [l0, t0])
  · linarith [mul_pos (by linarith only [v0] : 0 < v) (by linarith only [u0, l1] : 0 < u - l),
      mul_nonneg (by linarith only [u1] : 0 ≤ 1 - u) (by linarith only [v0, t1] : 0 ≤ v - t)]
  · linarith [mul_pos (by linarith only [u0] : 0 < u) (by linarith only [v0, t1] : 0 < v - t),
      mul_nonneg (by linarith only [v1] : 0 ≤ 1 - v) (by linarith only [u0, l1] : 0 ≤ u - l)]
  · linarith [mul_nonneg (by linarith only [r0] : 0 ≤ r) (by linarith only [h1] : 0 ≤ 1 / 5 - h),
      mul_nonneg (by linarith only [n0] : 0 ≤ n - 3 / 4) (by linarith only [v0] : 0 ≤ v)]
  · linarith [mul_nonneg (by linarith only [r1] : 0 ≤ 1 - r) (by linarith only [h1] : 0 ≤ 1 / 5 - h), mul_nonneg
      (by linarith only [n0, l0, l1] : 0 ≤ n) (by linarith only [v1] : 0 ≤ 9 / 10 - v)]

end MinimalityExtra
