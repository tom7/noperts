module

public import MinimalityExtra
public import Mathlib.Analysis.Matrix.Order

/-!
# Every pentagonal cone is self-polar for one inner product

The cone is spanned by `v 0, …, v 4`. The form `G` is written down with the three linear functions that are zero on two of `v 0`, `v 2`, `v 3`
(`exists_form`). The function `G (v (i + 3))` is zero at `v i` and `v (i + 1)`, so it is a positive multiple of `det (v i) (v (i + 1))`
(`polar`). This gives the dual cone, and it gives the uniqueness: The multiples for another form `H` are the same at neighbors, because `H` is symmetric.
-/

@[expose] public section

namespace Minimality.PentagonalCone
open MinimalityExtra Matrix

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The determinant with the rows `a`, `b`, `c`. -/
def D (a b c : Fin 3 → ℝ) : ℝ := (Matrix.of ![a, b, c]).det

theorem D_expand (a b c : Fin 3 → ℝ) : D a b c = (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 + (a 0 * b 1 - a 1 * b 0) * c 2 := by
  simp [D, Matrix.det_fin_three]; ring

theorem cramer (a b c y : Fin 3 → ℝ) : D a b c • y = D b c y • a + D c a y • b + D a b y • c := by
  ext i; fin_cases i <;> simp [D_expand] <;> ring

theorem D_cycle (a b c : Fin 3 → ℝ) : D b c a = D a b c := by simp only [D_expand]; ring
theorem D_swap (a b c : Fin 3 → ℝ) : D b a c = -D a b c := by simp only [D_expand]; ring
theorem D_left (a b : Fin 3 → ℝ) : D a b a = 0 := by simp only [D_expand]; ring
theorem D_right (a b : Fin 3 → ℝ) : D a b b = 0 := by simp only [D_expand]; ring

variable {G H : Matrix (Fin 3) (Fin 3) ℝ} {v : Fin 5 → Fin 3 → ℝ}

theorem bil_comm (h : G.IsSymm) (x y : Fin 3 → ℝ) : x ⬝ᵥ G *ᵥ y = y ⬝ᵥ G *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

/-- If `s` is perpendicular to `a` and `b`, then the product with `s` is a multiple of `det a b`. -/
theorem polar {a b s : Fin 3 → ℝ} (ha : s ⬝ᵥ G *ᵥ a = 0) (hb : s ⬝ᵥ G *ᵥ b = 0) (y : Fin 3 → ℝ) :
    D a b s * (s ⬝ᵥ G *ᵥ y) = D a b y * (s ⬝ᵥ G *ᵥ s) := by
  have h := congrArg (fun z => s ⬝ᵥ G *ᵥ z) (cramer a b s y)
  simpa [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, ha, hb] using h

/-- The matrix of the form `α p² + β q² + 2 q r + γ r²`, where `p`, `q`, `r` are the products with `P`, `Q`, `R`. -/
def form (α β γ : ℝ) (P Q R : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => α * P i * P j + β * Q i * Q j + (Q i * R j + R i * Q j) + γ * R i * R j

theorem form_apply (α β γ : ℝ) (P Q R x y : Fin 3 → ℝ) : x ⬝ᵥ form α β γ P Q R *ᵥ y =
    α * (P ⬝ᵥ x) * (P ⬝ᵥ y) + β * (Q ⬝ᵥ x) * (Q ⬝ᵥ y) + ((Q ⬝ᵥ x) * (R ⬝ᵥ y) + (R ⬝ᵥ x) * (Q ⬝ᵥ y)) + γ * (R ⬝ᵥ x) * (R ⬝ᵥ y) := by
  simp [form, dotProduct, mulVec, Fin.sum_univ_three]; ring

theorem cross_dot (a b y : Fin 3 → ℝ) : (a ⨯₃ b) ⬝ᵥ y = D a b y := by
  simp [D_expand, cross_apply, dotProduct, Fin.sum_univ_three]

theorem form_symm (α β γ : ℝ) (P Q R : Fin 3 → ℝ) : (form α β γ P Q R).IsSymm := by
  ext i j; simp only [form, transpose_apply, of_apply]; ring

/-- The form exists. -/
theorem exists_form (h : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < D (v i) (v (i + 1)) (v j)) :
    ∃ G : Matrix (Fin 3) (Fin 3) ℝ, G.PosDef ∧ ∀ i, v i ⬝ᵥ G *ᵥ v (i + 2) = 0 := by
  have a0 : 0 < D (v 0) (v 1) (v 2) := h 0 2 (by decide) (by decide)
  have a1 : 0 < D (v 1) (v 2) (v 3) := h 1 3 (by decide) (by decide)
  have a2 : 0 < D (v 2) (v 3) (v 4) := h 2 4 (by decide) (by decide)
  have a3 : 0 < D (v 3) (v 4) (v 0) := h 3 0 (by decide) (by decide)
  have a4 : 0 < D (v 4) (v 0) (v 1) := h 4 1 (by decide) (by decide)
  have b0 : 0 < D (v 0) (v 1) (v 3) := h 0 3 (by decide) (by decide)
  have b2 : 0 < D (v 2) (v 3) (v 0) := h 2 0 (by decide) (by decide)
  have b4 : 0 < D (v 4) (v 0) (v 2) := h 4 2 (by decide) (by decide)
  have pl : D (v 0) (v 1) (v 3) * D (v 4) (v 0) (v 2) = D (v 0) (v 1) (v 2) * D (v 3) (v 4) (v 0) + D (v 4) (v 0) (v 1) * D (v 2) (v 3) (v 0) := by
    simp only [D_expand]; ring
  -- the three functions at the five vectors
  have p0 : D (v 2) (v 3) (v 2) = 0 := D_left _ _
  have p1 : D (v 2) (v 3) (v 3) = 0 := D_right _ _
  have p2 : D (v 2) (v 3) (v 1) = D (v 1) (v 2) (v 3) := D_cycle _ _ _
  have q0 : D (v 3) (v 0) (v 0) = 0 := D_right _ _
  have q1 : D (v 3) (v 0) (v 3) = 0 := D_left _ _
  have q2 : D (v 3) (v 0) (v 2) = D (v 2) (v 3) (v 0) := D_cycle _ _ _
  have q3 : D (v 3) (v 0) (v 1) = D (v 0) (v 1) (v 3) := by simp only [D_expand]; ring
  have q4 : D (v 3) (v 0) (v 4) = -D (v 3) (v 4) (v 0) := by simp only [D_expand]; ring
  have r0 : D (v 0) (v 2) (v 0) = 0 := D_left _ _
  have r1 : D (v 0) (v 2) (v 2) = 0 := D_right _ _
  have r2 : D (v 0) (v 2) (v 3) = D (v 2) (v 3) (v 0) := by simp only [D_expand]; ring
  have r3 : D (v 0) (v 2) (v 1) = -D (v 0) (v 1) (v 2) := by simp only [D_expand]; ring
  have r4 : D (v 0) (v 2) (v 4) = D (v 4) (v 0) (v 2) := by simp only [D_expand]; ring
  have cr := cramer (v 0) (v 2) (v 3)
  rw [r2] at cr
  generalize D (v 0) (v 1) (v 2) = A0 at *
  generalize D (v 1) (v 2) (v 3) = A1 at *
  generalize p4 : D (v 2) (v 3) (v 4) = A2 at *
  generalize D (v 3) (v 4) (v 0) = A3 at *
  generalize D (v 4) (v 0) (v 1) = A4 at *
  generalize D (v 0) (v 1) (v 3) = B0 at *
  generalize D (v 2) (v 3) (v 0) = B2 at *
  generalize D (v 4) (v 0) (v 2) = B4 at *
  refine ⟨form (A4 * B2 / (A1 * A2)) (B4 / A3) (B0 / A0) (v 2 ⨯₃ v 3) (v 3 ⨯₃ v 0) (v 0 ⨯₃ v 2), ?_, ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ((conjTranspose_eq_transpose_of_trivial _).trans (form_symm _ _ _ _ _ _)) fun x hx => ?_
    rw [star_trivial, form_apply]
    simp only [cross_dot]
    have c := cr x
    generalize D (v 2) (v 3) x = p at *
    generalize D (v 3) (v 0) x = q at *
    generalize D (v 0) (v 2) x = r at *
    have e : A4 * B2 / (A1 * A2) * p * p + B4 / A3 * q * q + (q * r + r * q) + B0 / A0 * r * r =
        A4 * B2 / (A1 * A2) * p ^ 2 + (B4 * q + A3 * r) ^ 2 / (A3 * B4) + A4 * B2 / (A0 * B4) * r ^ 2 := by
      have : B0 = (A0 * A3 + A4 * B2) / B4 := by field_simp; linarith
      rw [this]; field_simp; ring
    rw [e]
    by_contra hn
    have t1 : 0 ≤ A4 * B2 / (A1 * A2) * p ^ 2 := by positivity
    have t2 : 0 ≤ (B4 * q + A3 * r) ^ 2 / (A3 * B4) := by positivity
    have t3 : 0 ≤ A4 * B2 / (A0 * B4) * r ^ 2 := by positivity
    have hr : r = 0 := by
      by_contra h0
      have : 0 < A4 * B2 / (A0 * B4) * r ^ 2 := by positivity
      linarith
    have hp : p = 0 := by
      by_contra h0
      have : 0 < A4 * B2 / (A1 * A2) * p ^ 2 := by positivity
      linarith
    subst hr hp
    have hq : q = 0 := by
      by_contra h0
      have : 0 < (B4 * q + A3 * 0) ^ 2 / (A3 * B4) := by rw [mul_zero, add_zero]; positivity
      linarith
    subst hq
    simp only [zero_smul, add_zero] at c
    exact hx ((smul_eq_zero.1 c).resolve_left b2.ne')
  · intro i
    rw [form_apply]
    simp only [cross_dot]
    fin_cases i
    · show _ * D (v 2) (v 3) (v 0) * D (v 2) (v 3) (v 2) + _ * D (v 3) (v 0) (v 0) * D (v 3) (v 0) (v 2) + (D (v 3) (v 0) (v 0) * D (v 0) (v 2) (v 2) +
        D (v 0) (v 2) (v 0) * D (v 3) (v 0) (v 2)) + _ * D (v 0) (v 2) (v 0) * D (v 0) (v 2) (v 2) = 0
      rw [p0, q0, r0]; ring
    · show _ * D (v 2) (v 3) (v 1) * D (v 2) (v 3) (v 3) + _ * D (v 3) (v 0) (v 1) * D (v 3) (v 0) (v 3) + (D (v 3) (v 0) (v 1) * D (v 0) (v 2) (v 3) +
        D (v 0) (v 2) (v 1) * D (v 3) (v 0) (v 3)) + _ * D (v 0) (v 2) (v 1) * D (v 0) (v 2) (v 3) = 0
      rw [p1, q1, q3, r2, r3]; field_simp; ring
    · show _ * D (v 2) (v 3) (v 2) * D (v 2) (v 3) (v 4) + _ * D (v 3) (v 0) (v 2) * D (v 3) (v 0) (v 4) + (D (v 3) (v 0) (v 2) * D (v 0) (v 2) (v 4) +
        D (v 0) (v 2) (v 2) * D (v 3) (v 0) (v 4)) + _ * D (v 0) (v 2) (v 2) * D (v 0) (v 2) (v 4) = 0
      rw [p0, q2, q4, r1, r4]; field_simp; ring
    · show _ * D (v 2) (v 3) (v 3) * D (v 2) (v 3) (v 0) + _ * D (v 3) (v 0) (v 3) * D (v 3) (v 0) (v 0) + (D (v 3) (v 0) (v 3) * D (v 0) (v 2) (v 0) +
        D (v 0) (v 2) (v 3) * D (v 3) (v 0) (v 0)) + _ * D (v 0) (v 2) (v 3) * D (v 0) (v 2) (v 0) = 0
      rw [p1, q0, q1, r0]; ring
    · show _ * D (v 2) (v 3) (v 4) * D (v 2) (v 3) (v 1) + _ * D (v 3) (v 0) (v 4) * D (v 3) (v 0) (v 1) + (D (v 3) (v 0) (v 4) * D (v 0) (v 2) (v 1) +
        D (v 0) (v 2) (v 4) * D (v 3) (v 0) (v 1)) + _ * D (v 0) (v 2) (v 4) * D (v 0) (v 2) (v 1) = 0
      rw [p2, p4, q3, q4, r3, r4]; field_simp; linear_combination -pl

theorem i32 : ∀ i : Fin 5, i + 3 + 2 = i := by decide
theorem i12 : ∀ i : Fin 5, i + 1 + 2 = i + 3 := by decide

/-- `v (i + 3)` is perpendicular to the face between `v i` and `v (i + 1)`. -/
theorem normal (hs : G.IsSymm) (h0 : ∀ i, v i ⬝ᵥ G *ᵥ v (i + 2) = 0) (i : Fin 5) (y : Fin 3 → ℝ) :
    D (v i) (v (i + 1)) (v (i + 3)) * (v (i + 3) ⬝ᵥ G *ᵥ y) = D (v i) (v (i + 1)) y * (v (i + 3) ⬝ᵥ G *ᵥ v (i + 3)) := by
  refine polar ?_ ?_ y
  · have := h0 (i + 3); rwa [i32] at this
  · have := h0 (i + 1); rwa [i12, bil_comm hs] at this

theorem unique (h : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < D (v i) (v (i + 1)) (v j)) (hG : G.PosDef) (hs : G.IsSymm)
    (h0 : ∀ i, v i ⬝ᵥ G *ᵥ v (i + 2) = 0) (hH : H.IsSymm) (h1 : ∀ i, v i ⬝ᵥ H *ᵥ v (i + 2) = 0) : ∃ c : ℝ, H = c • G := by
  have d3 : ∀ i, 0 < D (v i) (v (i + 1)) (v (i + 3)) := fun i => h i _ (by revert i; decide) (by revert i; decide)
  have d4 : ∀ i, 0 < D (v i) (v (i + 1)) (v (i + 4)) := fun i => h i _ (by revert i; decide) (by revert i; decide)
  have g : ∀ i, 0 < v i ⬝ᵥ G *ᵥ v i := fun i => by
    have := hG.dotProduct_mulVec_pos (x := v i) fun e => (d3 i).ne' (by rw [e]; simp [D_expand])
    simpa using this
  -- `H (v i)` is a multiple of `G (v i)`
  let μ : Fin 5 → ℝ := fun i => (v i ⬝ᵥ H *ᵥ v i) / (v i ⬝ᵥ G *ᵥ v i)
  have m3 : ∀ i y, v (i + 3) ⬝ᵥ H *ᵥ y = μ (i + 3) * (v (i + 3) ⬝ᵥ G *ᵥ y) := fun i y => by
    have e1 := normal hs h0 i y
    have e2 := normal hH h1 i y
    have := g (i + 3)
    refine mul_left_cancel₀ (d3 i).ne' ?_
    rw [e2, mul_left_comm, e1]; simp only [μ]; field_simp
  have i23 : ∀ i : Fin 5, i + 2 + 3 = i := by decide
  have m : ∀ i y, v i ⬝ᵥ H *ᵥ y = μ i * (v i ⬝ᵥ G *ᵥ y) := fun i y => by have := m3 (i + 2) y; rwa [i23] at this
  -- neighbors have the same factor
  have nb : ∀ i, μ (i + 3) = μ (i + 4) := fun i => by
    have p : 0 < v (i + 3) ⬝ᵥ G *ᵥ v (i + 4) := by
      have e := normal hs h0 i (v (i + 4))
      exact (pos_iff_pos_of_mul_pos (e ▸ mul_pos (d4 i) (g (i + 3)))).1 (d3 i)
    refine mul_right_cancel₀ p.ne' ?_
    rw [← m, bil_comm hH, m, bil_comm hs]
  have e0 : μ 3 = μ 4 := nb 0
  have e1 : μ 4 = μ 0 := nb 1
  have e2 : μ 0 = μ 1 := nb 2
  have e3 : μ 1 = μ 2 := nb 3
  have b2 : D (v 2) (v 3) (v 0) ≠ 0 := (d3 2).ne'
  refine ⟨μ 0, ?_⟩
  have all : ∀ x y, x ⬝ᵥ H *ᵥ y = x ⬝ᵥ (μ 0 • G) *ᵥ y := fun x y => by
    refine mul_left_cancel₀ b2 ?_
    have c := cramer (v 2) (v 3) (v 0) x
    rw [← smul_eq_mul, ← smul_eq_mul, ← smul_dotProduct, ← smul_dotProduct, c]
    simp only [add_dotProduct, smul_dotProduct, smul_mulVec, dotProduct_smul, m, smul_eq_mul, e0, e1, ← e3, ← e2]
    ring
  ext i j
  simpa using all (Pi.single i 1) (Pi.single j 1)

/-- A vector on the inner side of three planes through pairs of `a`, `b`, `c` is a combination of them. -/
theorem combine {a b c y : Fin 3 → ℝ} (h : 0 < D a b c) (h1 : 0 ≤ D b c y) (h2 : 0 ≤ D c a y) (h3 : 0 ≤ D a b y) :
    ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ y = r • a + s • b + t • c := by
  refine ⟨D b c y / D a b c, D c a y / D a b c, D a b y / D a b c, by positivity, by positivity, by positivity, ?_⟩
  have e := congrArg (fun z => (D a b c)⁻¹ • z) (cramer a b c y)
  simp only [smul_add, smul_smul, inv_mul_cancel₀ h.ne', one_smul] at e
  simpa only [div_eq_inv_mul] using e

/-- A point inside the five faces is in the cone. -/
theorem mem_cone (h : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < D (v i) (v (i + 1)) (v j)) {y : Fin 3 → ℝ} (hy : ∀ i, 0 ≤ D (v i) (v (i + 1)) y) :
    ∃ c : Fin 5 → ℝ, (∀ i, 0 ≤ c i) ∧ y = ∑ i, c i • v i := by
  have y0 : 0 ≤ D (v 0) (v 1) y := hy 0
  have y1 : 0 ≤ D (v 1) (v 2) y := hy 1
  have y2 : 0 ≤ D (v 2) (v 3) y := hy 2
  have y3 : 0 ≤ D (v 3) (v 4) y := hy 3
  have y4 : 0 ≤ D (v 4) (v 0) y := hy 4
  have fin5 : ∀ {f : Fin 5 → ℝ}, 0 ≤ f 0 → 0 ≤ f 1 → 0 ≤ f 2 → 0 ≤ f 3 → 0 ≤ f 4 → ∀ i, 0 ≤ f i := fun a b c d e i => by
    fin_cases i; exacts [a, b, c, d, e]
  rcases le_total (D (v 0) (v 2) y) 0 with k | k
  · obtain ⟨r, s, t, hr, hs, ht, e⟩ := combine (h 0 2 (by decide) (by decide)) y1 (by rw [D_swap]; linarith) y0
    refine ⟨![r, s, t, 0, 0], fin5 hr hs ht le_rfl le_rfl, ?_⟩
    rw [e]; simp [Fin.sum_univ_five]
  · rcases le_total 0 (D (v 0) (v 3) y) with l | l
    · obtain ⟨r, s, t, hr, hs, ht, e⟩ := combine (a := v 3) (b := v 4) (c := v 0) (h 3 0 (by decide) (by decide)) y4 l y3
      refine ⟨![t, 0, 0, r, s], fin5 ht le_rfl le_rfl hr hs, ?_⟩
      rw [e]; simp [Fin.sum_univ_five]; abel
    · obtain ⟨r, s, t, hr, hs, ht, e⟩ := combine (a := v 2) (b := v 3) (c := v 0) (h 2 0 (by decide) (by decide)) (by rw [D_swap]; linarith) k y2
      refine ⟨![t, 0, r, s, 0], fin5 ht le_rfl hr hs le_rfl, ?_⟩
      rw [e]; simp [Fin.sum_univ_five]; abel

theorem _root_.MinimalityExtra.pentagonalConeIsSelfPolar : PentagonalConeIsSelfPolar := by
  intro v h
  obtain ⟨G, hG, h0⟩ := exists_form h
  have hs : G.IsSymm := (conjTranspose_eq_transpose_of_trivial G).symm.trans hG.isHermitian
  refine ⟨G, hG, h0, fun H hH h1 => unique h hG hs h0 hH h1, fun y => ?_⟩
  have d3 : ∀ i, 0 < D (v i) (v (i + 1)) (v (i + 3)) := fun i => h i _ (by revert i; decide) (by revert i; decide)
  have g : ∀ i, 0 < v i ⬝ᵥ G *ᵥ v i := fun i => by
    have := hG.dotProduct_mulVec_pos (x := v i) fun e => (d3 i).ne' (by rw [e]; simp [D_expand])
    simpa using this
  -- the products with `v (i + 3)` and the determinants have the same sign
  have sg : ∀ i y, 0 ≤ v (i + 3) ⬝ᵥ G *ᵥ y ↔ 0 ≤ D (v i) (v (i + 1)) y := fun i y => by
    rw [← mul_nonneg_iff_of_pos_left (d3 i), normal hs h0, mul_nonneg_iff_of_pos_right (g (i + 3))]
  have i23 : ∀ i : Fin 5, i + 2 + 3 = i := by decide
  refine ⟨fun hy => mem_cone h fun i => (sg i y).1 (hy _), ?_⟩
  rintro ⟨c, hc, rfl⟩ i
  have key : ∀ j, 0 ≤ v i ⬝ᵥ G *ᵥ v j := fun j => by
    rw [← i23 i, sg]
    by_cases j1 : j = i + 2
    · rw [j1, D_left]
    by_cases j2 : j = i + 2 + 1
    · rw [j2, D_right]
    exact (h _ j j1 j2).le
  rw [mulVec_sum, dotProduct_sum]
  exact Finset.sum_nonneg fun j _ => by rw [mulVec_smul, dotProduct_smul]; exact mul_nonneg (hc j) (key j)

/-- The matrix of the products of the images under a linear map. -/
theorem gram_of_map (A : ℝ³ →ₗ[ℝ] ℝ³) : ∃ H : Matrix (Fin 3) (Fin 3) ℝ, H.IsSymm ∧ ∀ x y : ℝ³, inner ℝ (A x) (A y) = x.ofLp ⬝ᵥ H *ᵥ y.ofLp := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.toEuclideanLin.symm A
  have hM : ∀ x, (A x).ofLp = M *ᵥ x.ofLp := fun x => by
    have : A = Matrix.toEuclideanLin M := (Matrix.toEuclideanLin.apply_symm_apply A).symm
    rw [this]; rfl
  refine ⟨Mᵀ * M, by simp [Matrix.IsSymm], fun x y => ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, hM, hM, star_trivial, dotProduct_comm, ← mulVec_mulVec, dotProduct_mulVec x.ofLp, vecMul_transpose]

open scoped MatrixOrder in
theorem _root_.MinimalityExtra.pentagonalConeHasSelfPolarImage : PentagonalConeHasSelfPolarImage := by
  intro v h
  obtain ⟨G, hG, h0, hu, -⟩ := pentagonalConeIsSelfPolar (fun i => (v i).ofLp) fun i j h1 h2 => by
    have := h i j h1 h2
    change 0 < D _ _ _
    rw [D_expand]; exact this
  obtain ⟨M, hM⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.posSemidef.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hM
  have ip : ∀ x y : ℝ³, inner ℝ (Matrix.toEuclideanLin M x) (Matrix.toEuclideanLin M y) = x.ofLp ⬝ᵥ G *ᵥ y.ofLp := fun x y => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, hM, ← mulVec_mulVec,
      dotProduct_mulVec x.ofLp, vecMul_transpose]
    rfl
  have inj : Function.Injective (Matrix.toEuclideanLin M) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    by_contra hne
    have := hG.dotProduct_mulVec_pos (x := x.ofLp) fun e => hne (by ext i; simp [e])
    rw [star_trivial, ← ip, hx, inner_zero_left] at this
    exact this.false
  refine ⟨LinearEquiv.ofInjectiveEndo _ inj, fun i => (ip _ _).trans (h0 i), fun A' hA => ?_⟩
  obtain ⟨H, hH, hi⟩ := gram_of_map A'
  obtain ⟨c, hc⟩ := hu H hH fun i => (hi _ _).symm.trans (hA i)
  have sq : ∀ y, ‖A' y‖ ^ 2 = c * ‖Matrix.toEuclideanLin M y‖ ^ 2 := fun y => by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hi, ip, hc, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have c0 : 0 ≤ c := by
    have k : (0 : ℝ) < ‖Matrix.toEuclideanLin M (v 0)‖ ^ 2 := by
      have : v 0 ≠ 0 := fun e => (h 0 2 (by decide) (by decide)).ne' (by rw [e]; simp [det3])
      have := norm_pos_iff.2 ((map_ne_zero_iff _ inj).2 this)
      positivity
    by_contra hn
    linarith [mul_neg_of_neg_of_pos (not_le.1 hn) k, sq (v 0), sq_nonneg ‖A' (v 0)‖]
  refine ⟨√c, Real.sqrt_nonneg c, fun y => ?_⟩
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt c0]
  exact sq y

/-- An example: The hypotheses hold for these five vectors, and the five products are zero for the identity matrix. -/
example : let v : Fin 5 → Fin 3 → ℝ := ![![1, 0, 0], ![1, 1, -1], ![0, 1, 0], ![0, 1, 1], ![1, 0, 1]]
    ∀ i j, j ≠ i → j ≠ i + 1 → 0 < (Matrix.of ![v i, v (i + 1), v j]).det := by
  intro v i j
  fin_cases i <;> fin_cases j <;> norm_num [v, Matrix.det_fin_three]

end Minimality.PentagonalCone
