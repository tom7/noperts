module

public import MinimalityExtra.FiveWrongOrdersChart
public import MinimalityExtra.FiveWrongOrdersParallel
public import MinimalityExtra.EdgeShadowRules

/-!
# Bipyramids over a pentagon with two neighboring quadrilateral outlines

Proofs of `BipyramidWithTwoNeighboringOutlinesIsLocallyRupert` and `BipyramidWithAnOutlineAndTwoMissingOnesIsLocallyRupert`, and the case of `BipyramidWithWrongOrdersIsLocallyRupert` in which all five vertices are balanced (`five`).

- `sides_or`, `limit_view`, `parallel_or`, `visible_or`: The inequalities of `FiveWrongOrdersAlgebra` in terms of the faces.
- `In`, `Out`: The views at `1` and at `2` that are excluded. The other two are the same for the other direction of the pentagon.
- `Out.sign`: The sign of a face, if the view at `2` exists.
- `tip_1`, `tip_2`: A limit view in the plane of `236` or in the plane of `046`.
- `edge`, `spoke`, `spoke'`: The theorems that are applied. `edge` is about the edge `15`, `spoke` about the edge `26`, and `spoke'` about the edge `06`.
- `parallel_edge`: If `125` and `046` are parallel, `edge` applies to the edge `05` or to the edge `16`. `visible_of_wrong`: What is known if `016` and `345` are parallel.
- `Pair`: The outlines around `0` and `1` occur, and those around `2`, `3`, `4` do not. `Pair.loc`: The cases.
- `orient`: All kinds of a wrong order. `Good.loc`: Wrong orders at all vertices. `At.loc`: All rotations. `five`: All five vertices are balanced.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.FiveWrongOrders

open Minimality.TricappedViews (on off off' Side)
open ViewAlongAnApexEdge (Strict)
open CentersOfABipyramid (Bal Cen Lab τ τ_inj cen_of)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {u v w n : ℝ³} {J c k i d f a b m t G H s u₁ G₁ H₁ r₁ G₄ H₄ : ℝ}

/-! ### Vectors in coordinates -/

theorem Five.co (F : Five x U V) (y : ℝ³) : ∃ α β γ : ℝ, y = pt x α β γ := by
  obtain ⟨α, β, γ, h, -⟩ := F.rot.rot.rot.bal.co y
  exact ⟨α, β, γ, h⟩

section
variable (C : Chart x U V J c k i d f a b m t G H s u₁ G₁ H₁ r₁ G₄ H₄)
include C

theorem Chart.v01 : (1 : ℝ) • (x 0 - x 1) = pt x (J - i) (c + d) (k - f) := by
  rw [one_smul, ← sub_sub_sub_cancel_right (x 0) (x 1) (x 3), C.hA, C.hB]; simp only [pt]; module

theorem Chart.v51 : (1 : ℝ) • (x 5 - x 1) = pt x (1 - i) d (0 - f) := by
  rw [one_smul, ← sub_sub_sub_cancel_right (x 5) (x 1) (x 3), C.hB]; simp only [pt]; module

theorem Chart.v60 : (1 : ℝ) • (x 6 - x 0) = pt x (-J) (-c) (1 - k) := by
  rw [one_smul, ← sub_sub_sub_cancel_right (x 6) (x 0) (x 3), C.hA]; simp only [pt]; module

theorem Chart.v62 : a • (x 6 - x 2) = pt x (-1) b (a - m) := by
  rw [← sub_sub_sub_cancel_right (x 6) (x 2) (x 3), smul_sub, C.hC]; simp only [pt]; module

theorem Chart.v12 : a • (x 1 - x 2) = pt x (a * i - 1) (b - a * d) (a * f - m) := by
  rw [← sub_sub_sub_cancel_right (x 1) (x 2) (x 3), smul_sub, C.hC, C.hB]; simp only [pt]; module

theorem Chart.vlim (y : ℝ) : (1 : ℝ) • ((x 1 - x 0) + y • (x 6 - x 0)) = pt x ((i - J) - y * J) (-(c + d) - y * c) ((f - k) + y * (1 - k)) := by
  rw [one_smul, ← sub_sub_sub_cancel_right (x 6) (x 0) (x 3), ← sub_sub_sub_cancel_right (x 1) (x 0) (x 3), C.hA, C.hB]; simp only [pt]; module

theorem Chart.vlab (r : ℝ) : a • (r • (x 5 - x 1) - (x 2 - x 1)) = pt x (a * r * (1 - i) - (1 - a * i)) (a * r * d + (b - a * d)) (a * r * (0 - f) - (m - a * f)) := by
  have e : a • (r • (x 5 - x 1) - (x 2 - x 1)) = (a * r) • ((x 5 - x 3) - (x 1 - x 3)) - (a • (x 2 - x 3) - a • (x 1 - x 3)) := by module
  rw [e, C.hC, C.hB]; simp only [pt]; module

theorem Chart.vtip (M : ℝ) : a • ((x 3 - x 2) - M • (x 6 - x 2)) = pt x (-(1 - M)) ((1 - M) * b) (-(1 - M) * m - M * a) := by
  have e : a • ((x 3 - x 2) - M • (x 6 - x 2)) = -(1 - M) • (a • (x 2 - x 3)) - (M * a) • (x 6 - x 3) := by module
  rw [e, C.hC]; simp only [pt]; module

theorem Chart.v2_pos : 0 < ⟪V 2, x 0 - x 1⟫ ↔ b * J + c < b * i - d := by
  rw [C.v2.pos one_pos C.v01]; constructor <;> intro h <;> linarith

theorem Chart.strict2 (h : Hidden2 b m t G H s u₁ G₁ H₁ r₁) : ∃ w, Strict U V 1 2 0 3 w := by
  obtain ⟨α, β, γ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have o := one_smul ℝ (pt x α β γ)
  exact ⟨pt x α β γ, (C.u1.neg one_pos o).2 (by linarith), (C.v1.neg one_pos o).2 (by linarith), (C.u2.neg one_pos o).2 (by linarith), (C.v2.neg one_pos o).2 (by linarith),
    (C.u0.pos one_pos o).2 (by linarith), (C.v0.pos one_pos o).2 (by linarith), (C.u3.pos one_pos o).2 (by linarith), (C.v3.pos one_pos o).2 (by linarith)⟩

theorem Chart.strict3 (h : Hidden3 b m u₁ G₁ H₁ r₁ G₄ H₄) : ∃ w, Strict U V 2 3 1 4 w := by
  obtain ⟨α, β, γ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have o := one_smul ℝ (pt x α β γ)
  exact ⟨pt x α β γ, (C.u2.neg one_pos o).2 (by linarith), (C.v2.neg one_pos o).2 (by linarith), (C.u3.neg one_pos o).2 (by linarith), (C.v3.neg one_pos o).2 (by linarith),
    (C.u1.pos one_pos o).2 (by linarith), (C.v1.pos one_pos o).2 (by linarith), (C.u4.pos one_pos o).2 (by linarith), (C.v4.pos one_pos o).2 (by linarith)⟩

theorem Chart.strict4 (h : Hidden4 b m t G H s G₄ H₄) : ∃ w, Strict U V 3 4 2 0 w := by
  obtain ⟨α, β, γ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have o := one_smul ℝ (pt x α β γ)
  exact ⟨pt x α β γ, (C.u3.neg one_pos o).2 (by linarith), (C.v3.neg one_pos o).2 (by linarith), (C.u4.neg one_pos o).2 (by linarith), (C.v4.neg one_pos o).2 (by linarith),
    (C.u2.pos one_pos o).2 (by linarith), (C.v2.pos one_pos o).2 (by linarith), (C.u0.pos one_pos o).2 (by linarith), (C.v0.pos one_pos o).2 (by linarith)⟩

theorem Chart.v40 : (1 : ℝ) • (x 4 - x 0) = pt x (0 - J) (1 - c) (0 - k) := by
  rw [one_smul, ← sub_sub_sub_cancel_right (x 4) (x 0) (x 3), C.hA]; simp only [pt]; module

theorem Chart.v50 : (1 : ℝ) • (x 5 - x 0) = pt x (1 - J) (0 - c) (0 - k) := by
  rw [one_smul, ← sub_sub_sub_cancel_right (x 5) (x 0) (x 3), C.hA]; simp only [pt]; module

theorem Chart.v61 : (1 : ℝ) • (x 6 - x 1) = pt x (0 - i) d (1 - f) := by
  rw [one_smul, ← sub_sub_sub_cancel_right (x 6) (x 1) (x 3), C.hB]; simp only [pt]; module

theorem Chart.v25 : a • (x 2 - x 5) = pt x (1 - a) (-b) m := by
  rw [← sub_sub_sub_cancel_right (x 2) (x 5) (x 3), smul_sub, C.hC]; simp only [pt]; module

end

/-! ### The sides of the plane of `3`, `0`, `1` -/

/-- The plane of `3`, `0`, `1` separates `5` and `4` from `6` and `2`. -/
def Sides (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop :=
  ⟪V 3, x 0 - x 3⟫ * ⟪U 3, x 1 - x 3⟫ < ⟪U 3, x 0 - x 3⟫ * ⟪V 3, x 1 - x 3⟫ ∧ ⟪V 2, x 0 - x 3⟫ * ⟪U 2, x 1 - x 3⟫ < ⟪U 2, x 0 - x 3⟫ * ⟪V 2, x 1 - x 3⟫

theorem cross_iff {κ κ' p q r l : ℝ} (h : 0 < κ) (h' : 0 < κ') : κ * p * (κ' * q) < κ' * r * (κ * l) ↔ p * q < r * l := by
  have e1 : κ * p * (κ' * q) = κ * κ' * (p * q) := by ring
  have e2 : κ' * r * (κ * l) = κ * κ' * (r * l) := by ring
  rw [e1, e2]
  exact ⟨fun g => lt_of_mul_lt_mul_left g (mul_pos h h').le, fun g => mul_lt_mul_of_pos_left g (mul_pos h h')⟩

theorem Chart.sides_iff (C : Chart x U V J c k i d f a b m t G H s u₁ G₁ H₁ r₁ G₄ H₄) :
    Sides x U V ↔ J * f < k * i ∧ (b * J + c) * (b * f - m * d) < (b * i - d) * (b * k + m * c) := by
  obtain ⟨κ, κ0, h⟩ := C.v3
  obtain ⟨κ', κ0', h'⟩ := C.u3
  obtain ⟨l, l0, g⟩ := C.v2
  obtain ⟨l', l0', g'⟩ := C.u2
  rw [Sides, C.hA, C.hB, h, h, h', h', g, g, g', g', cross_iff κ0 κ0', cross_iff l0 l0']
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem Chart.sides_iff' (C : Chart x U V J c k i d f a b m t G H s u₁ G₁ H₁ r₁ G₄ H₄) :
    Sides (fun i => x (τ i)) V U ↔ k * i < J * f ∧ (b * i - d) * (b * k + m * c) < (b * J + c) * (b * f - m * d) := by
  obtain ⟨κ, κ0, h⟩ := C.v3
  obtain ⟨κ', κ0', h'⟩ := C.u3
  obtain ⟨l, l0, g⟩ := C.v2
  obtain ⟨l', l0', g'⟩ := C.u2
  change ⟪U 3, x 0 - x 3⟫ * ⟪V 3, x 1 - x 3⟫ < ⟪V 3, x 0 - x 3⟫ * ⟪U 3, x 1 - x 3⟫ ∧ ⟪U 2, x 0 - x 3⟫ * ⟪V 2, x 1 - x 3⟫ < ⟪V 2, x 0 - x 3⟫ * ⟪U 2, x 1 - x 3⟫ ↔ _
  rw [C.hA, C.hB, h, h, h', h', g, g, g', g', cross_iff κ0' κ0, cross_iff l0' l0]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem sides_or (F : Five x U V) (h : 0 < ⟪V 2, x 0 - x 1⟫) (nC : ¬ ∃ w, Strict U V 1 2 0 3 w) : Sides x U V ∨ Sides (fun i => x (τ i)) V U ∧ 0 < ⟪U 2, x 0 - x 1⟫ := by
  obtain ⟨J, c, k, i, d, f, a, b, m, t, G, H, s, u₁, G₁, H₁, r₁, G₄, H₄, C⟩ := F.chart
  rw [C.sides_iff, C.sides_iff', C.u2.pos one_pos C.v01]
  rcases sides C.N (C.v2_pos.1 h) (fun h => nC (C.strict2 h)) with h | ⟨h1, h2, h3⟩
  · exact .inl h
  · exact .inr ⟨⟨h1, h2⟩, by linarith⟩

/-! ### The limit view in the plane of `016` -/

/-- The view at `1` to the side of `2`, in which `346` is seen from the side, and the wrong order of `3` and `4` at `1`. -/
def In (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop := ⟪U 1, x 3 - x 4⟫ < 0 ∧ Lab (V 3) (U 3) (U 4) (V 0) (x 5 - x 1) (x 2 - x 1)

/-- The same at `2`, to the side of `3`, with the apexes exchanged. -/
def Out (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop := ⟪V 2, x 4 - x 0⟫ < 0 ∧ Lab (U 4) (V 4) (V 0) (U 1) (x 6 - x 2) (x 3 - x 2)

/-- The limit view in the plane of `016`. -/
def Lim (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop :=
  ∃ y : ℝ, 0 ≤ y ∧ 0 ≤ ⟪U 1, (x 1 - x 0) + y • (x 6 - x 0)⟫ ∧ 0 ≤ ⟪U 3, (x 1 - x 0) + y • (x 6 - x 0)⟫ ∧ 0 ≤ ⟪V 3, (x 1 - x 0) + y • (x 6 - x 0)⟫

theorem limit_view (F : Five x U V) (cA : Cen x 4 1 5 6 u) (nC : ¬ ∃ w, Strict U V 1 2 0 3 w) (nl : ¬ In x U V) (h : ⟪U 3, x 0 - x 1⟫ ≤ 0 ∨ 0 < ⟪V 2, x 0 - x 1⟫ ∧ Sides x U V) : Lim x U V := by
  obtain ⟨J, c, k, i, d, f, a, b, m, t, G, H, s, u₁, G₁, H₁, r₁, G₄, H₄, C⟩ := F.chart
  have N := C.N
  have hC : ¬ Hidden2 b m t G H s u₁ G₁ H₁ r₁ := fun h => nC (C.strict2 h)
  rw [C.u3.nonpos one_pos C.v01, C.v2_pos, C.sides_iff] at h
  suffices ∃ y : ℝ, 0 ≤ y ∧ (i - J) - y * J ≤ 0 ∧ (f - k) + y * (1 - k) ≤ 0 ∧ 0 ≤ ((i - J) - y * J) + (-(c + d) - y * c) * u₁ + ((f - k) + y * (1 - k)) * G₁ by
    obtain ⟨y, y0, h1, h2, h3⟩ := this
    exact ⟨y, y0, (C.u1.nonneg one_pos (C.vlim y)).2 (by linarith), (C.u3.nonneg one_pos (C.vlim y)).2 (by linarith), (C.v3.nonneg one_pos (C.vlim y)).2 (by linarith)⟩
  rcases le_or_gt i J with iJ | iJ
  · refine limit_a N ?_ iJ
    rcases h with h | ⟨h, -⟩
    · linarith
    · linarith [mul_nonneg N.b0.le (sub_nonneg.2 iJ), N.c0, N.d0]
  have lab : 0 < u₁ → u₁ ≤ s * G₁ := fun hu => by
    have neg : ⟪U 1, x 3 - x 4⟫ < 0 := by
      have e : (1 : ℝ) • (x 3 - x 4) = pt x 0 (-1) 0 := by simp only [pt]; module
      exact (C.u1.neg one_pos e).2 (by linarith)
    obtain ⟨r, r0, -, h1, h2, h3⟩ := F.rot.swap.bal.half (Cen.comp τ_inj (Cen.comp ς_inj cA.swap)) neg
    have h4 : ⟪V 0, r • (x 5 - x 1) - (x 2 - x 1)⟫ ≤ 0 := by
      by_contra! g
      exact nl ⟨neg, r, r0, h1, h2, h3, g⟩
    change ⟪V 3, r • (x 5 - x 1) - (x 2 - x 1)⟫ = 0 at h1
    change ⟪U 3, r • (x 5 - x 1) - (x 2 - x 1)⟫ < 0 at h2
    rw [C.v3.zero N.a0 (C.vlab r)] at h1
    rw [C.u3.neg N.a0 (C.vlab r)] at h2
    rw [C.v0.nonpos N.a0 (C.vlab r)] at h4
    exact label_slope N (r := r) hu (by linarith) (by linarith) (by linarith)
  have s0 : s ≤ 0 := by
    rcases le_or_gt f k with kf | kf
    · by_contra! s0
      have H0 : 0 < H := by
        refine pos_of_mul_pos_right (a := i - J) ?_ (sub_pos.2 iJ).le
        linarith [N.vA, N.vB, mul_pos (cd0 N) s0]
      have q : s ≤ u₁ * H := by
        by_contra! g
        exact hC (criterion N kf s0 H0 g)
      have hu : 0 < u₁ := pos_of_mul_pos_left (lt_of_lt_of_le s0 q) H0.le
      linarith [lab hu, mul_pos hu (sub_pos.2 N.H1), mul_pos s0 (sub_pos.2 N.G₁1)]
    · rcases h with h | ⟨h, h1, h2⟩
      · linarith
      · exact s_nonpos N h kf.le h1 h2 hC
  refine limit_b N iJ s0 ?_
  rcases lt_or_ge 0 u₁ with hu | hu
  · exact lab hu
  rcases le_or_gt 0 G₁ with g | g
  · obtain ⟨w, S, -, -⟩ := signs_0 F cA
    obtain ⟨α, β, γ, rfl⟩ := F.co w
    have o := one_smul ℝ (pt x α β γ)
    have k1 := (C.v3.pos one_pos o).1 S.vl
    have k2 := (C.u3.pos one_pos o).1 S.ul
    have k3 := (C.v0.neg one_pos o).1 S.vj
    have k4 := (C.u1.pos one_pos o).1 S.uk
    exact slope N (α := α) (β := β) (γ := γ) (by linarith) (by linarith) (by linarith) (by linarith) hu g
  · linarith [mul_nonneg (neg_nonneg.2 s0) (neg_pos.2 g).le]

/-! ### Parallel faces -/

theorem proportional (F : Five x U V) {n n' : ℝ³} {X Y Z X' Y' Z' l : ℝ} (h : Ev x n X Y Z) (h' : Ev x n' X' Y' Z') (l0 : l < 0) (e1 : X = l * X') (e2 : Y = l * Y') (e3 : Z = l * Z') :
    ∃ z : ℝ, z < 0 ∧ n = z • n' := by
  obtain ⟨κ, κ0, h⟩ := h
  obtain ⟨κ', κ0', h'⟩ := h'
  refine ⟨κ / κ' * l, mul_neg_of_pos_of_neg (div_pos κ0 κ0') l0, sub_eq_zero.1 ?_⟩
  obtain ⟨α, β, γ, e⟩ := F.co (n - (κ / κ' * l) • n')
  refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
  nth_rewrite 2 [e]
  rw [inner_sub_left, real_inner_smul_left, h, h', e1, e2, e3]
  field_simp
  ring

theorem parallel_or (F : Five x U V) (S : Sides x U V) (nD : ¬ ∃ w, Strict U V 2 3 1 4 w) (e2 : ⟪V 4, x 5 - x 1⟫ ≤ 0) (f2 : ⟪U 1, x 6 - x 0⟫ ≤ 0) : ∃ z : ℝ, z < 0 ∧ U 1 = z • V 4 := by
  obtain ⟨J, c, k, i, d, f, a, b, m, t, G, H, s, u₁, G₁, H₁, r₁, G₄, H₄, C⟩ := F.chart
  rw [C.v4.nonpos one_pos C.v51] at e2
  rw [C.u1.nonpos one_pos C.v60] at f2
  rw [C.sides_iff] at S
  obtain ⟨g0, g1, g2⟩ := parallel C.N S.1 S.2 (by linarith) (by linarith) fun h => nD (C.strict3 h)
  exact proportional F C.u1 C.v4 g0 g2.symm (by rw [g1, mul_one]) (mul_one _).symm

/-- The coordinates of two parallel normals. -/
theorem ratio_of {n n' : ℝ³} {X Y Z X' Y' Z' z : ℝ} (h : Ev x n X Y Z) (h' : Ev x n' X' Y' Z') (z0 : z < 0) (e : n = z • n') : ∃ l < 0, X = l * X' ∧ Y = l * Y' ∧ Z = l * Z' := by
  obtain ⟨κ, κ0, h⟩ := h
  obtain ⟨κ', κ0', h'⟩ := h'
  have q : ∀ α β γ, κ * (α * X + β * Y + γ * Z) = z * (κ' * (α * X' + β * Y' + γ * Z')) := fun α β γ => by rw [← h, ← h', e, real_inner_smul_left]
  refine ⟨z * κ' / κ, div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos z0 κ0') κ0, ?_, ?_, ?_⟩
  · field_simp; linarith [q 1 0 0]
  · field_simp; linarith [q 0 1 0]
  · field_simp; linarith [q 0 0 1]

/-- The face `345` is visible in the view from `0` to `6`, or it is parallel to `016`. -/
theorem visible_or (F : Five x U V) (h : 0 < ⟪V 2, x 0 - x 1⟫) (S : Sides x U V) (nC : ¬ ∃ w, Strict U V 1 2 0 3 w) (h3 : 0 ≤ ⟪U 3, x 0 - x 1⟫) :
    0 < ⟪U 3, x 6 - x 0⟫ ∨ ∃ z : ℝ, z < 0 ∧ V 0 = z • U 3 := by
  obtain ⟨J, c, k, i, d, f, a, b, m, t, G, H, s, u₁, G₁, H₁, r₁, G₄, H₄, C⟩ := F.chart
  rw [C.u3.nonneg one_pos C.v01] at h3
  rw [C.sides_iff] at S
  have kf : k ≤ f := by linarith
  rcases one_lt_k C.N kf S.1 (s_nonpos C.N (C.v2_pos.1 h) kf S.1 S.2 fun h => nC (C.strict2 h)) with h | ⟨h, h'⟩
  · exact .inl ((C.u3.pos one_pos C.v60).2 (by linarith))
  · exact .inr (proportional F C.v0 C.u3 (show (-1 : ℝ) < 0 by norm_num) (by rw [h]; ring) (by rw [h']; ring) (by ring))

/-! ### The two theorems -/

/-- Every image under a linear bijection is locally Rupert. -/
def Loc (x : Fin 7 → ℝ³) : Prop := ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (x i))

theorem Loc.of_comp {σ : Fin 7 → Fin 7} (hσ : Function.Injective σ) (h : Loc fun i => x (σ i)) : Loc x := fun A => by
  have e : (univ.image fun i => A (x (σ i))) = univ.image fun i => A (x i) := by
    ext y
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, h⟩ => ⟨σ i, h⟩, fun ⟨i, h⟩ => by obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective.1 hσ) i; exact ⟨j, h⟩⟩
  rw [← e]; exact h A

/-- `BipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert` for the edge `15`. -/
theorem edge (F : Five x U V) (e0 : 0 < ⟪V 2, x 5 - x 1⟫) (e2 : 0 < ⟪V 4, x 5 - x 1⟫) : Loc x :=
  have W := F.bal
  bipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert x U V W.a0 W.a1 W.b0 W.b1 W.b2 W.b4 (F.o1 0).le e0 e2

/-- `limit_view` for the next vertex, with the apexes exchanged. -/
theorem limit_next (F : Five x U V) (cB : Cen x 0 2 5 6 u) (nD : ¬ ∃ w, Strict U V 2 3 1 4 w) (nl : ¬ Out x U V)
    (h : ⟪V 4, x 1 - x 2⟫ ≤ 0 ∨ 0 < ⟪U 3, x 1 - x 2⟫ ∧ Sides (fun i => x (ς (τ i))) (fun i => V (i + 1)) (fun i => U (i + 1))) :
    ∃ y : ℝ, 0 ≤ y ∧ 0 ≤ ⟪V 2, (x 2 - x 1) + y • (x 5 - x 1)⟫ ∧ 0 ≤ ⟪V 4, (x 2 - x 1) + y • (x 5 - x 1)⟫ ∧ 0 ≤ ⟪U 4, (x 2 - x 1) + y • (x 5 - x 1)⟫ := by
  obtain ⟨y, y0, h1, h2, h3⟩ := limit_view (x := fun i => x (ς (τ i))) (U := fun i => V (i + 1)) (V := fun i => U (i + 1)) F.rot.swap (Cen.comp τ_inj (Cen.comp ς_inj cB.swap)) (fun ⟨w, S⟩ => nD ⟨w, S.vi, S.ui, S.vj, S.uj, S.vk, S.uk, S.vl, S.ul⟩) nl h
  exact ⟨y, y0, h1, h2, h3⟩

/-- `sides_or` for the next vertex, with the apexes exchanged. -/
theorem sides_next (F : Five x U V) (nD : ¬ ∃ w, Strict U V 2 3 1 4 w) (h : 0 < ⟪U 3, x 1 - x 2⟫) :
    Sides (fun i => x (ς (τ i))) (fun i => V (i + 1)) (fun i => U (i + 1)) ∨ ⟪V 3, x 1 - x 3⟫ * ⟪U 3, x 2 - x 3⟫ < ⟪U 3, x 1 - x 3⟫ * ⟪V 3, x 2 - x 3⟫ ∧ 0 < ⟪V 3, x 1 - x 2⟫ := by
  rcases sides_or F.rot.swap h (fun ⟨w, S⟩ => nD ⟨w, S.vi, S.ui, S.vj, S.uj, S.vk, S.uk, S.vl, S.ul⟩) with g | ⟨⟨-, g⟩, g'⟩
  · exact .inl g
  · refine .inr ⟨?_, g'⟩
    change ⟪V 3, x 1 - x 4⟫ * ⟪U 3, x 2 - x 4⟫ < ⟪U 3, x 1 - x 4⟫ * ⟪V 3, x 2 - x 4⟫ at g
    have W := F.bal
    have e : ∀ {n : ℝ³} (j : Fin 7), ⟪n, x 4 - x 3⟫ = 0 → ⟪n, x j - x 4⟫ = ⟪n, x j - x 3⟫ := fun {n} j h => by
      rw [← sub_sub_sub_cancel_right (x j) (x 4) (x 3), inner_sub_right, h, sub_zero]
    rwa [e 1 (on W.b3 4 3), e 2 (on W.a3 4 3), e 1 (on W.a3 4 3), e 2 (on W.b3 4 3)] at g

/-- The second limit view of the theorem on the view along the edge `26`. -/
theorem limit_2 (F : Five x U V) (cB : Cen x 0 2 5 6 u) (nD : ¬ ∃ w, Strict U V 2 3 1 4 w) (nl : ¬ Out x U V) (h : 0 < ⟪V 2, x 0 - x 1⟫) (S : Sides x U V) (e0 : ⟪V 2, x 5 - x 1⟫ ≤ 0) :
    ∃ y : ℝ, 0 ≤ y ∧ 0 ≤ ⟪V 2, (x 2 - x 1) + y • (x 5 - x 1)⟫ ∧ 0 ≤ ⟪V 4, (x 2 - x 1) + y • (x 5 - x 1)⟫ ∧ 0 ≤ ⟪U 4, (x 2 - x 1) + y • (x 5 - x 1)⟫ := by
  refine limit_next F cB nD nl ?_
  rcases le_or_gt ⟪V 4, x 1 - x 2⟫ 0 with h4 | h4
  · exact .inl h4
  obtain ⟨J, c, k, i, d, f, a, b, m, t, G, H, s, u₁, G₁, H₁, r₁, G₄, H₄, C⟩ := F.chart
  have N := C.N
  have hD : ¬ Hidden3 b m u₁ G₁ H₁ r₁ G₄ H₄ := fun h => nD (C.strict3 h)
  have S' := C.sides_iff.1 S
  have h' := C.v2_pos.1 h
  rw [C.v2.nonpos one_pos C.v51] at e0
  rw [C.v4.pos N.a0 C.v12] at h4
  have b1 : 1 < b := by
    obtain ⟨w, S, h3, h3'⟩ := signs_1 F cB
    obtain ⟨α, β, γ, rfl⟩ := F.co w
    have o := one_smul ℝ (pt x α β γ)
    have k0 := (C.u3.pos one_pos o).1 h3
    have k1 := (C.v3.pos one_pos o).1 h3'
    have k2 := (C.v2.pos one_pos o).1 S.vk
    have k3 := (C.u4.pos one_pos o).1 S.ul
    exact one_lt_b N h' (by linarith) (α := α) (β := β) (γ := γ) (by linarith) (by linarith) (by linarith) (by linarith)
  have X1 : a * i ≤ 1 → m * i ≤ f → False := fun g g' => hD (hidden3_a N b1 S'.1 S'.2 g g')
  have q : a * f < m := by
    by_contra! g
    rcases le_or_gt (a * i) 1 with g' | g'
    · refine X1 g' (le_of_mul_le_mul_left (a := a) ?_ N.a0)
      linarith [mul_nonneg N.m0.le (sub_nonneg.2 g')]
    · exact hD (hidden3_b N (by linarith) S'.1 S'.2 g' g (by linarith))
  have u3 : 0 < ⟪U 3, x 1 - x 2⟫ := (C.u3.pos N.a0 C.v12).2 (by linarith)
  rcases sides_next F nD u3 with g | ⟨g, g'⟩
  · exact .inr ⟨u3, g⟩
  · exfalso
    rw [C.v3.pos N.a0 C.v12] at g'
    refine X1 (by linarith) ?_
    obtain ⟨κ, κ0, l⟩ := C.v3
    obtain ⟨κ', κ0', l'⟩ := C.u3
    have q1 : a * ⟪V 3, x 2 - x 3⟫ = κ * (1 * -1 + -b * 0 + m * 0) := by rw [← real_inner_smul_right, C.hC]; exact l _ _ _
    have q2 : a * ⟪U 3, x 2 - x 3⟫ = κ' * (1 * 0 + -b * 0 + m * -1) := by rw [← real_inner_smul_right, C.hC]; exact l' _ _ _
    have g2 : ⟪V 3, x 1 - x 3⟫ * (a * ⟪U 3, x 2 - x 3⟫) < ⟪U 3, x 1 - x 3⟫ * (a * ⟪V 3, x 2 - x 3⟫) := by linarith [mul_lt_mul_of_pos_left g N.a0]
    rw [q1, q2, C.hB, l, l', cross_iff κ0 κ0'] at g2
    linarith

/-! ### The sign of a face, if the view at `2` exists -/

/-- The view and the wrong order at `3`. -/
theorem label_sign (F : Five x U V) (c : Cen x 1 3 5 6 u) (h : ⟪V 3, x 0 - x 1⟫ < 0) (l : Lab (U 0) (V 0) (V 1) (U 2) (x 6 - x 3) (x 4 - x 3)) : ⟪V 3, x 5 - x 2⟫ < 0 := by
  obtain ⟨-, -, g, -⟩ := F.rot.rot.rot.bal.half (Cen.comp ς_inj (Cen.comp ς_inj (Cen.comp ς_inj c))) h
  change 0 < ⟪U 0, x 6 - x 3⟫ at g
  obtain ⟨r, -, h0, -, -, h2⟩ := l
  obtain ⟨J, c, k, i, d, f, a, b, m, t, G, H, s, u₁, G₁, H₁, r₁, G₄, H₄, C⟩ := F.chart
  have e : (1 : ℝ) • (x 6 - x 3) = pt x 0 0 1 := by simp only [pt]; module
  have e' : (1 : ℝ) • (r • (x 6 - x 3) - (x 4 - x 3)) = pt x 0 (-1) r := by simp only [pt]; module
  have e2 : a • (x 5 - x 2) = pt x (a - 1) b (-m) := by
    rw [← sub_sub_sub_cancel_right (x 5) (x 2) (x 3), smul_sub, C.hC]; simp only [pt]; module
  rw [C.u0.pos one_pos e] at g
  rw [C.u0.zero one_pos e'] at h0
  rw [C.u2.pos one_pos e'] at h2
  rw [C.v3.neg C.N.a0 e2]
  have k1 : 0 < (m - b * r) * G := mul_pos (by linarith) (by linarith)
  linarith [C.N.uC, congrArg (b * ·) h0]

theorem Out.sign (l : Out x U V) (F : Five x U V) (c : Cen x 0 2 5 6 u) : ⟪V 2, x 5 - x 1⟫ < 0 :=
  label_sign F.rot.rot.rot.rot (Cen.comp ς_inj (Cen.comp ς_inj (Cen.comp ς_inj (Cen.comp ς_inj c)))) l.1 l.2

/-! ### The limit view in the plane of `236` or of `046` -/

/-- The limit view in the plane of `236`. -/
def Tip (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ⟪U 0, (x 3 - x 2) - M • (x 6 - x 2)⟫ ≤ 0 ∧ ⟪V 0, (x 3 - x 2) - M • (x 6 - x 2)⟫ ≤ 0 ∧ ⟪U 1, (x 3 - x 2) - M • (x 6 - x 2)⟫ ≤ 0 ∧
    0 ≤ ⟪U 4, (x 3 - x 2) - M • (x 6 - x 2)⟫ ∧ 0 ≤ ⟪V 4, (x 3 - x 2) - M • (x 6 - x 2)⟫

/-- A view in the plane of `236`, in which `235` is visible and `126` is hidden. -/
theorem in_plane (F : Five x U V) (z : ℝ³) (h2 : ⟪V 2, z⟫ = 0) (h2' : 0 < ⟪U 2, z⟫) (h1 : ⟪V 1, z⟫ < 0) : ∃ κ M : ℝ, 0 < κ ∧ 0 < M ∧ z = κ • ((x 3 - x 2) - M • (x 6 - x 2)) := by
  obtain ⟨J, c, k, i, d, f, a, b, m, t, G, H, s, u₁, G₁, H₁, r₁, G₄, H₄, C⟩ := F.chart
  obtain ⟨α, β, γ, hz⟩ := F.co z
  have o := (one_smul ℝ z).trans hz
  have N := C.N
  rw [C.v2.zero one_pos o] at h2
  rw [C.u2.pos one_pos o] at h2'
  rw [C.v1.neg one_pos o] at h1
  have hβ : β = -b * α := by linarith
  subst hβ
  have Y0 : 0 < α * m - γ := pos_of_mul_pos_right (a := b) (by linarith) N.b0.le
  obtain ⟨Y, hY⟩ : ∃ Y, Y = α * m - γ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = Y - α * a := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX, hY]; linarith [congrArg (α * ·) N.vC₁]
  refine ⟨X, Y / X, X0, div_pos (by linarith) X0, ?_⟩
  rw [smul_sub, smul_smul, mul_div_cancel₀ _ X0.ne']
  have e : X • (x 3 - x 2) - Y • (x 6 - x 2) = (-(X - Y) / a) • (a • (x 2 - x 3)) - Y • (x 6 - x 3) := by
    rw [smul_smul, div_mul_cancel₀ _ N.a0.ne']; module
  have e' : -(X - Y) / a = α := by rw [hX]; field_simp [N.a0.ne']; ring
  rw [e, e', C.hC, hz, hY]; simp only [pt]; module

/-- The last view between `5 - 1` and `w` in which `236` or `046` is seen from the side, if it is `236`. -/
theorem tip_1 (F : Five x U V) (T : Strict U V 0 1 2 4 w) (e0 : ⟪V 2, x 5 - x 1⟫ ≤ 0) (D : 0 ≤ ⟪V 4, x 5 - x 1⟫ * ⟪V 2, w⟫ - ⟪V 2, x 5 - x 1⟫ * ⟪V 4, w⟫) : Tip x U V := by
  have W := F.bal
  have hz : ∀ n : ℝ³, ⟪n, ⟪V 2, w⟫ • (x 5 - x 1) + (-⟪V 2, x 5 - x 1⟫) • w⟫ = ⟪V 2, w⟫ * ⟪n, x 5 - x 1⟫ + (-⟪V 2, x 5 - x 1⟫) * ⟪n, w⟫ := fun n => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  obtain ⟨p, hp⟩ : ∃ p, p = ⟪V 2, w⟫ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = -⟪V 2, x 5 - x 1⟫ := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; exact T.vk
  have q0 : 0 ≤ q := by rw [hq]; linarith
  rw [← hp, ← hq] at hz
  have ne : ∀ {n : ℝ³}, ⟪n, x 1 - x 5⟫ < 0 → 0 < ⟪n, x 5 - x 1⟫ := fun h => by rw [← neg_sub, inner_neg_right]; linarith
  obtain ⟨κ, M, κ0, M0, e⟩ := in_plane F (p • (x 5 - x 1) + q • w) (by rw [hz, ← hp, ← neg_neg ⟪V 2, x 5 - x 1⟫, ← hq]; ring)
    (by rw [hz]; exact add_pos_of_pos_of_nonneg (mul_pos p0 (ne (off W.a2 1 5))) (mul_nonneg q0 T.uk.le))
    (by rw [hz]; linarith [mul_pos p0 (neg_pos.2 (off W.b1 5 1)), mul_nonneg q0 (neg_pos.2 T.vj).le])
  have np : ∀ n : ℝ³, p * ⟪n, x 5 - x 1⟫ + q * ⟪n, w⟫ ≤ 0 → ⟪n, (x 3 - x 2) - M • (x 6 - x 2)⟫ ≤ 0 := fun n h => by
    rw [← hz, e, real_inner_smul_right] at h
    exact nonpos_of_mul_nonpos_right h κ0
  have nn : ∀ n : ℝ³, 0 ≤ p * ⟪n, x 5 - x 1⟫ + q * ⟪n, w⟫ → 0 ≤ ⟪n, (x 3 - x 2) - M • (x 6 - x 2)⟫ := fun n h => by
    rw [← hz, e, real_inner_smul_right] at h
    exact nonneg_of_mul_nonneg_right h κ0
  refine ⟨M, M0, np _ ?_, np _ ?_, np _ ?_, nn _ ?_, nn _ ?_⟩
  · rw [on W.a0 5 1, mul_zero, zero_add]; exact mul_nonpos_of_nonneg_of_nonpos q0 T.ui.le
  · linarith [mul_pos p0 (neg_pos.2 (off W.b0 5 1)), mul_nonneg q0 (neg_pos.2 T.vi).le]
  · rw [on W.a1 5 1, mul_zero, zero_add]; exact mul_nonpos_of_nonneg_of_nonpos q0 T.uj.le
  · exact add_nonneg (mul_pos p0 (ne (off W.a4 1 5))).le (mul_nonneg q0 T.ul.le)
  · rw [hp, hq]; linarith

/-- The same, if it is `046`. -/
theorem tip_2 (F : Five x U V) (T : Strict U V 0 1 2 4 w) (e2 : ⟪V 4, x 5 - x 1⟫ ≤ 0) (D : ⟪V 4, x 5 - x 1⟫ * ⟪V 2, w⟫ - ⟪V 2, x 5 - x 1⟫ * ⟪V 4, w⟫ ≤ 0) :
    Tip (fun i => x (ν i)) (fun i => U (1 - i)) (fun i => V (1 - i)) := by
  refine tip_1 F.flip (w := w) ⟨T.uj, T.vj, T.ui, T.vi, T.ul, T.vl, T.uk, T.vk⟩ e2 ?_
  change 0 ≤ ⟪V 2, x 5 - x 1⟫ * ⟪V 4, w⟫ - ⟪V 4, x 5 - x 1⟫ * ⟪V 2, w⟫
  linarith

/-! ### The edges `26` and `06` -/

/-- Theorem S. -/
theorem spoke (F : Five x U V) (cB : Cen x 0 2 5 6 u) (T : Tip x U V)
    (L : ∃ y : ℝ, 0 ≤ y ∧ 0 ≤ ⟪V 2, (x 2 - x 1) + y • (x 5 - x 1)⟫ ∧ 0 ≤ ⟪V 4, (x 2 - x 1) + y • (x 5 - x 1)⟫ ∧ 0 ≤ ⟪U 4, (x 2 - x 1) + y • (x 5 - x 1)⟫)
    (h0 : 0 < ⟪U 0, x 6 - x 2⟫) (h3 : ⟪U 3, x 6 - x 2⟫ < 0) : Loc x := by
  obtain ⟨y, y0, l2, l4, l4'⟩ := L
  obtain ⟨M, M0, t0, t0', t1, t4, t4'⟩ := T
  obtain ⟨w, S, -, -⟩ := signs_1 F cB
  have W := F.bal
  exact bipyramidWithAViewAlongAnApexEdgeIsLocallyRupert x U V w M y W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4 (F.o1 0) S.ui S.vi S.uj S.vj S.uk S.vk S.ul S.vl M0
    t0 t0' t1 t4 t4' y0 l2 l4' l4 h0 h3

/-- Theorem S for the edge between the two vertices with an outline. -/
theorem spoke' (F : Five x U V) (cB : Cen x 0 2 5 6 u) (T : Tip (fun i => x (ν i)) (fun i => U (1 - i)) (fun i => V (1 - i)))
    (L : Lim (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i))) (f0 : ⟪U 3, x 6 - x 0⟫ < 0) (f2 : 0 < ⟪U 1, x 6 - x 0⟫) : Loc x :=
  Loc.of_comp ν_inj (spoke F.flip (Cen.comp ν_inj cB.flip) T L f2 f0)

/-- The signs of `015` and `345` in the view `6 - 2`. -/
theorem ends (F : Five x U V) (nC : ¬ ∃ w, Strict U V 1 2 0 3 w) (h : 0 < ⟪V 2, x 0 - x 1⟫) (e0 : ⟪V 2, x 5 - x 1⟫ ≤ 0) : 0 < ⟪U 0, x 6 - x 2⟫ ∧ ⟪U 3, x 6 - x 2⟫ < 0 := by
  obtain ⟨J, c, k, i, d, f, a, b, m, t, G, H, s, u₁, G₁, H₁, r₁, G₄, H₄, C⟩ := F.chart
  rw [C.v2.nonpos one_pos C.v51] at e0
  have Z := front C.N (C.v2_pos.1 h) (by linarith) C.bal
  have am := back C.N Z fun h => nC (C.strict2 h)
  exact ⟨(C.u0.pos C.N.a0 C.v62).2 (by linarith), (C.u3.neg C.N.a0 C.v62).2 (by linarith)⟩

/-- Theorem S from signs. -/
theorem view_along (F : Five x U V) (cB : Cen x 0 2 5 6 u) (nC : ¬ ∃ w, Strict U V 1 2 0 3 w) (nD : ¬ ∃ w, Strict U V 2 3 1 4 w) (nl : ¬ Out x U V) (h : 0 < ⟪V 2, x 0 - x 1⟫) (S : Sides x U V)
    (e0 : ⟪V 2, x 5 - x 1⟫ ≤ 0) (T : Tip x U V) : Loc x :=
  spoke F cB T (limit_2 F cB nD nl h S e0) (ends F nC h e0).1 (ends F nC h e0).2

theorem neg_of_pos {i j : Fin 7} (h : 0 < ⟪n, x i - x j⟫) : ⟪n, x j - x i⟫ < 0 := by rw [← neg_sub, inner_neg_right]; linarith
theorem pos_of_neg {i j : Fin 7} (h : ⟪n, x i - x j⟫ < 0) : 0 < ⟪n, x j - x i⟫ := by rw [← neg_sub, inner_neg_right]; linarith

theorem Sides.mir (S : Sides x U V) : Sides (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i)) := by
  change ⟪U 2, x 1 - x 3⟫ * ⟪V 2, x 0 - x 3⟫ < ⟪V 2, x 1 - x 3⟫ * ⟪U 2, x 0 - x 3⟫ ∧ ⟪U 3, x 1 - x 3⟫ * ⟪V 3, x 0 - x 3⟫ < ⟪V 3, x 1 - x 3⟫ * ⟪U 3, x 0 - x 3⟫
  exact ⟨by linarith [S.2], by linarith [S.1]⟩

/-! ### Wrong orders and parallel faces -/

/-- One of the four faces at `k` has the wrong order of the two opposite vertices. -/
def WrongAt (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (k : Fin 5) : Prop :=
  ⟪V k, x (Fin.castAdd 2 (k + 2)) - x (Fin.castAdd 2 (k + 3))⟫ < 0 ∨ ⟪U k, x (Fin.castAdd 2 (k + 2)) - x (Fin.castAdd 2 (k + 3))⟫ < 0 ∨
    0 < ⟪V (k + 4), x (Fin.castAdd 2 (k + 2)) - x (Fin.castAdd 2 (k + 3))⟫ ∨ 0 < ⟪U (k + 4), x (Fin.castAdd 2 (k + 2)) - x (Fin.castAdd 2 (k + 3))⟫

/-- If `016` and `345` are parallel, then `046` is visible in the view from `1` to `5`. -/
theorem visible_of_wrong (F : Five x U V) (S : Sides x U V) (h : 0 < ⟪V 2, x 0 - x 1⟫) (nD : ¬ ∃ w, Strict U V 2 3 1 4 w) (w : WrongAt x U V 1) {z : ℝ} (z0 : z < 0) (e : V 0 = z • U 3) :
    0 < ⟪V 4, x 5 - x 1⟫ := by
  obtain ⟨J, c, k, i, d, f, a, b, m, t, G, H, s, u₁, G₁, H₁, r₁, G₄, H₄, C⟩ := F.chart
  obtain ⟨l, -, hH, hs, -⟩ := ratio_of C.v0 C.u3 z0 e
  rw [mul_zero] at hH hs
  rw [C.sides_iff] at S
  have o : (1 : ℝ) • (x 3 - x 4) = pt x 0 (-1) 0 := by simp only [pt]; module
  have w' : 0 < r₁ ∨ 0 < u₁ ∨ s < 0 ∨ t < 0 := by
    rcases w with w | w | w | w
    · exact .inl (by linarith [(C.v1.neg one_pos o).1 w])
    · exact .inr (.inl (by linarith [(C.u1.neg one_pos o).1 w]))
    · exact .inr (.inr (.inl (by linarith [(C.v0.pos one_pos o).1 w])))
    · exact .inr (.inr (.inr (by linarith [(C.u0.pos one_pos o).1 w])))
  have := behind C.N hH hs (C.v2_pos.1 h) S.1 S.2 (fun h => nD (C.strict3 h)) w'
  exact (C.v4.pos one_pos C.v51).2 (by linarith)

/-- `125` and `046` are parallel. Then `346` is visible in the view from `0` to `5`, and one of the faces `126` and `045` is visible in the view from `0` to `5` or from `1` to `6`. -/
theorem parallel_half (F : Five x U V) (w : WrongAt x U V 2) (nC : ¬ ∃ w, Strict U V 1 2 0 3 w) (nE : ¬ ∃ w, Strict U V 3 4 2 0 w) {z : ℝ} (z0 : z < 0) (e : U 1 = z • V 4)
    (e0 : 0 < ⟪V 2, x 5 - x 1⟫) (f0 : 0 < ⟪U 3, x 6 - x 0⟫) : 0 < ⟪V 3, x 5 - x 0⟫ ∧ (0 < ⟪V 1, x 5 - x 0⟫ ∨ 0 < ⟪U 4, x 6 - x 1⟫) := by
  have B := F.bal
  obtain ⟨J, c, k, i, d, f, a, b, m, t, G, H, s, u₁, G₁, H₁, r₁, G₄, H₄, C⟩ := F.chart
  obtain ⟨l, l0, e1, hu, hG⟩ := ratio_of C.u1 C.v4 z0 e
  rw [mul_one] at hu hG
  have o : (1 : ℝ) • (x 4 - x 5) = pt x (-1) 1 0 := by simp only [pt]; module
  have o' : (1 : ℝ) • (x 4 - x 6) = pt x 0 1 (-1) := by simp only [pt]; module
  have t1 := (C.u0.neg one_pos o).1 (off B.a0 4 5)
  have r1 := (C.v1.neg one_pos o').1 (off B.b1 4 6)
  have uC₄ := (C.u4.neg C.N.a0 C.v25).1 (off B.a4 2 5)
  rw [C.v2.pos one_pos C.v51] at e0
  rw [C.u3.pos one_pos C.v60] at f0
  have w' : b * J < 1 - c ∨ k * b < (1 - c) * m ∨ 0 < -J * H₁ + (1 - c) * r₁ - k ∨ 0 < -J + (1 - c) * u₁ - k * G₁ := by
    rcases w with w | w | w | w
    · exact .inl (by linarith [(C.v2.neg one_pos C.v40).1 w])
    · exact .inr (.inl (by linarith [(C.u2.neg one_pos C.v40).1 w]))
    · exact .inr (.inr (.inl (by linarith [(C.v1.pos one_pos C.v40).1 w])))
    · exact .inr (.inr (.inr (by linarith [(C.u1.pos one_pos C.v40).1 w])))
  obtain ⟨P, W⟩ := C.N.flat (g := -l) (neg_pos.2 l0) (by rw [hu, neg_neg]) (by rw [hG, neg_neg]) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) w'
  have J1 := P.one_lt_J C.N (by rw [hu, neg_neg]) (by rw [hG, neg_neg]) (by linarith) W (by linarith) (by linarith) (fun h => nC (C.strict2 h)) fun h => nE (C.strict4 h)
  rw [C.v3.pos one_pos C.v50, C.v1.pos one_pos C.v50, C.u4.pos one_pos C.v61]
  exact ⟨by linarith, (P.one_of_two C.N).imp (fun h => by linarith) fun h => by linarith⟩

/-- `edge` for the edge `05` or for the edge `16`. -/
theorem parallel_edge (F : Five x U V) (w : WrongAt x U V 2) (w' : WrongAt x U V 4) (nC : ¬ ∃ w, Strict U V 1 2 0 3 w) (nE : ¬ ∃ w, Strict U V 3 4 2 0 w) {z : ℝ} (z0 : z < 0) (e : U 1 = z • V 4)
    (e0 : 0 < ⟪V 2, x 5 - x 1⟫) (f0 : 0 < ⟪U 3, x 6 - x 0⟫) : Loc x := by
  obtain ⟨h3, h⟩ := parallel_half F w nC nE z0 e e0 f0
  have e' : V 4 = z⁻¹ • U 1 := by rw [e, smul_smul, inv_mul_cancel₀ z0.ne, one_smul]
  have h2 : 0 < ⟪U 2, x 6 - x 1⟫ := by
    refine (parallel_half F.mir.swap ?_ (fun ⟨w, S⟩ => nE ⟨w, S.vj, S.uj, S.vi, S.ui, S.vl, S.ul, S.vk, S.uk⟩) (fun ⟨w, S⟩ => nC ⟨w, S.vj, S.uj, S.vi, S.ui, S.vl, S.ul, S.vk, S.uk⟩)
      (inv_lt_zero.2 z0) e' f0 e0).1
    rcases w' with w | w | w | w
    exacts [.inr (.inr (.inr (pos_of_neg w))), .inr (.inr (.inl (pos_of_neg w))), .inr (.inl (neg_of_pos w)), .inl (neg_of_pos w)]
  rcases h with h | h
  · exact Loc.of_comp (σ := fun i => ς (ς (ς (ς i)))) (ς_inj.comp (ς_inj.comp (ς_inj.comp ς_inj))) (edge F.rot.rot.rot.rot h h3)
  · exact Loc.of_comp τ_inj (edge F.swap h2 h)

/-! ### The cases -/

/-- The outlines around `0` and `1` occur, and those around `2`, `3`, `4` do not. Not both of the views `Out` exist. -/
structure Pair (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop extends Five x U V where
  cA : ∃ u, Cen x 4 1 5 6 u
  cB : ∃ u, Cen x 0 2 5 6 u
  nC : ¬ ∃ w, Strict U V 1 2 0 3 w
  nD : ¬ ∃ w, Strict U V 2 3 1 4 w
  nE : ¬ ∃ w, Strict U V 3 4 2 0 w
  S : Sides x U V
  W : Lim x U V
  W' : Lim (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i))
  oo : ¬ (Out x U V ∧ Out (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i)))

theorem Pair.mir (F : Pair x U V) : Pair (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i)) := by
  obtain ⟨u, hA⟩ := F.cA
  obtain ⟨u', hB⟩ := F.cB
  exact ⟨F.toFive.mir.swap, ⟨u', Cen.comp τ_inj (Cen.comp μ_inj hB.flip.swap)⟩, ⟨u, Cen.comp τ_inj (Cen.comp μ_inj hA.flip.swap)⟩,
    fun ⟨w, S⟩ => F.nE ⟨w, S.vj, S.uj, S.vi, S.ui, S.vl, S.ul, S.vk, S.uk⟩, fun ⟨w, S⟩ => F.nD ⟨w, S.vj, S.uj, S.vi, S.ui, S.vl, S.ul, S.vk, S.uk⟩,
    fun ⟨w, S⟩ => F.nC ⟨w, S.vj, S.uj, S.vi, S.ui, S.vl, S.ul, S.vk, S.uk⟩, F.S.mir, F.W', F.W, fun h => F.oo ⟨h.2, h.1⟩⟩

theorem Pair.back (h : Loc fun i => x (μ (τ i))) : Loc x := Loc.of_comp (μ_inj.comp τ_inj) h

theorem Pair.sign (F : Pair x U V) (e0 : 0 ≤ ⟪V 2, x 5 - x 1⟫) : ¬ Out x U V := fun l => by
  obtain ⟨u, hB⟩ := F.cB
  exact absurd (l.sign F.toFive hB) e0.not_gt

theorem Pair.sign' (F : Pair x U V) (f0 : 0 ≤ ⟪U 3, x 6 - x 0⟫) : ¬ Out (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i)) := F.mir.sign f0

/-- Theorem S for the edge `06`. -/
theorem Pair.between (F : Pair x U V) (e0 : 0 ≤ ⟪V 2, x 5 - x 1⟫) (e2 : ⟪V 4, x 5 - x 1⟫ ≤ 0) (f0 : ⟪U 3, x 6 - x 0⟫ < 0) (f2 : 0 < ⟪U 1, x 6 - x 0⟫) : Loc x := by
  obtain ⟨u, hB⟩ := F.cB
  obtain ⟨w, T, -, -⟩ := signs_1 F.toFive hB
  exact spoke' F.toFive hB (tip_2 F.toFive T e2 (by linarith [mul_nonneg (neg_nonneg.2 e2) T.vk.le, mul_nonneg e0 T.vl.le])) F.W' f0 f2

/-- Theorem S for one of the edges `26` and `06`. -/
theorem Pair.outer (F : Pair x U V) (h : 0 < ⟪V 2, x 0 - x 1⟫) (nl : ¬ Out x U V) (e0 : ⟪V 2, x 5 - x 1⟫ ≤ 0)
    (g : 0 ≤ ⟪V 4, x 5 - x 1⟫ ∨ ⟪U 3, x 6 - x 0⟫ < 0 ∧ 0 < ⟪U 1, x 6 - x 0⟫) : Loc x := by
  obtain ⟨u, hB⟩ := F.cB
  obtain ⟨w, T, -, -⟩ := signs_1 F.toFive hB
  have k := mul_nonneg (neg_nonneg.2 e0) T.vl.le
  rcases le_or_gt 0 (⟪V 4, x 5 - x 1⟫ * ⟪V 2, w⟫ - ⟪V 2, x 5 - x 1⟫ * ⟪V 4, w⟫) with D | D
  · exact view_along F.toFive hB F.nC F.nD nl h F.S e0 (tip_1 F.toFive T e0 D)
  have e2 : ⟪V 4, x 5 - x 1⟫ < 0 := by
    by_contra! e2
    linarith [mul_nonneg e2 T.vk.le]
  rcases g with g | ⟨f0, f2⟩
  · exact absurd g e2.not_ge
  · exact spoke' F.toFive hB (tip_2 F.toFive T e2.le D.le) F.W' f0 f2

/-- The case that `236` is not visible from `1` to `5`, and `345` is not visible from `0` to `6`. -/
theorem Pair.both (F : Pair x U V) (h : 0 < ⟪V 2, x 0 - x 1⟫) (h' : 0 < ⟪U 3, x 1 - x 0⟫) (nl : ¬ Out x U V) (e0 : ⟪V 2, x 5 - x 1⟫ ≤ 0) (f0 : ⟪U 3, x 6 - x 0⟫ ≤ 0)
    (g : 0 < ⟪V 4, x 5 - x 1⟫ ∨ 0 < ⟪U 1, x 6 - x 0⟫) : Loc x := by
  rcases g with g | g
  · exact F.outer h nl e0 (.inl g.le)
  rcases f0.lt_or_eq with f | f
  · exact F.outer h nl e0 (.inr ⟨f, g⟩)
  · exact Pair.back (F.mir.outer h' (F.sign' f.ge) f0 (.inl g.le))

/-- The conditions for parallel faces. -/
structure Par (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (O O' : Prop) : Prop where
  p1 : Sides x U V → 0 < ⟪V 2, x 0 - x 1⟫ → ∀ z : ℝ, z < 0 → V 0 = z • U 3 → 0 < ⟪V 4, x 5 - x 1⟫ ∧ (0 < ⟪V 2, x 5 - x 1⟫ ∨ ¬ O)
  p2 : Sides (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i)) → 0 < ⟪U 3, x 1 - x 0⟫ → ∀ z : ℝ, z < 0 → U 0 = z • V 2 → 0 < ⟪U 1, x 6 - x 0⟫ ∧ (0 < ⟪U 3, x 6 - x 0⟫ ∨ ¬ O')
  p3 : ∀ z : ℝ, z < 0 → U 1 = z • V 4 → ⟪V 2, x 5 - x 1⟫ ≤ 0 ∧ ¬ O ∨ ⟪U 3, x 6 - x 0⟫ ≤ 0 ∧ ¬ O'

theorem inv_eq {n n' : ℝ³} {z : ℝ} (z0 : z < 0) (h : n = z • n') : n' = z⁻¹ • n := by rw [h, smul_smul, inv_mul_cancel₀ z0.ne, one_smul]

theorem Par.mir {O O' : Prop} (P : Par x U V O O') : Par (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i)) O' O :=
  ⟨P.p2, P.p1, fun _ z0 h => (P.p3 _ (inv_lt_zero.2 z0) (inv_eq z0 h)).symm⟩

theorem Pair.loc (F : Pair x U V) (h : 0 < ⟪V 2, x 0 - x 1⟫) (P : Par x U V (Out x U V) (Out (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i)))) : Loc x := by
  have B := F.toFive.bal
  -- the order of `0` and `1` for the face `345`
  have ord : ⟪V 4, x 5 - x 1⟫ ≤ 0 → ⟪U 3, x 6 - x 0⟫ ≤ 0 → 0 < ⟪U 3, x 1 - x 0⟫ := fun e2 f0 => by
    rcases lt_or_ge ⟪U 3, x 0 - x 1⟫ 0 with g | g
    · exact pos_of_neg g
    rcases visible_or F.toFive h F.S F.nC g with g | ⟨z, z0, g⟩
    · exact absurd f0 g.not_ge
    · exact absurd e2 (P.p1 F.S h z z0 g).1.not_ge
  have par : ⟪V 4, x 5 - x 1⟫ ≤ 0 → ⟪U 1, x 6 - x 0⟫ ≤ 0 → Loc x := fun e2 f2 => by
    obtain ⟨z, z0, g⟩ := parallel_or F.toFive F.S F.nD e2 f2
    have e2' : ⟪V 4, x 5 - x 1⟫ = 0 := by
      have := on B.a1 5 1
      rw [g, real_inner_smul_left] at this
      exact (mul_eq_zero.1 this).resolve_left z0.ne
    have f2' : ⟪U 1, x 6 - x 0⟫ = 0 := by rw [g, real_inner_smul_left, on B.b4 6 0, mul_zero]
    rcases P.p3 z z0 g with ⟨e0, nl⟩ | ⟨f0, nl⟩
    · exact F.outer h nl e0 (.inl e2'.ge)
    · exact Pair.back (F.mir.outer (ord e2 f0) nl f0 (.inl f2'.ge))
  rcases lt_or_ge 0 ⟪V 2, x 5 - x 1⟫ with e0 | e0
  · rcases lt_or_ge 0 ⟪V 4, x 5 - x 1⟫ with e2 | e2
    · exact edge F.toFive e0 e2
    rcases lt_or_ge 0 ⟪U 1, x 6 - x 0⟫ with f2 | f2
    · rcases lt_trichotomy ⟪U 3, x 6 - x 0⟫ 0 with f0 | f0 | f0
      · exact F.between e0.le e2 f0 f2
      · exact Pair.back (F.mir.outer (ord e2 f0.le) (F.sign' f0.ge) f0.le (.inl f2.le))
      · exact Pair.back (edge F.mir.toFive f0 f2)
    · exact par e2 f2
  rcases lt_or_ge 0 ⟪U 3, x 6 - x 0⟫ with f0 | f0
  · rcases lt_or_ge 0 ⟪U 1, x 6 - x 0⟫ with f2 | f2
    · exact Pair.back (edge F.mir.toFive f0 f2)
    rcases lt_or_ge 0 ⟪V 4, x 5 - x 1⟫ with e2 | e2
    · rcases e0.lt_or_eq with e | e
      · exact Pair.back (F.mir.between f0.le f2 e e2)
      · exact F.outer h (F.sign e.ge) e0 (.inl e2.le)
    · exact par e2 f2
  rcases lt_or_ge ⟪U 3, x 0 - x 1⟫ 0 with g | g
  · have h' := pos_of_neg g
    rcases le_or_gt ⟪V 4, x 5 - x 1⟫ 0 with e2 | e2 <;> rcases le_or_gt ⟪U 1, x 6 - x 0⟫ 0 with f2 | f2
    · exact par e2 f2
    all_goals
      by_cases l : Out x U V
      · exact Pair.back (F.mir.both h' h (fun l' => F.oo ⟨l, l'⟩) f0 e0 (by first | exact .inl f2 | exact .inr e2))
      · exact F.both h h' l e0 f0 (by first | exact .inl e2 | exact .inr f2)
  · rcases visible_or F.toFive h F.S F.nC g with g | ⟨z, z0, g⟩
    · exact absurd f0 g.not_ge
    · obtain ⟨e2, g⟩ := P.p1 F.S h z z0 g
      exact F.outer h (g.resolve_left e0.not_gt) e0 (.inl e2.le)

/-! ### The kinds of a wrong order -/

/-- The plane of `3`, `0`, `1` does not separate `4` from `5`. -/
def Left (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop := ⟪V 3, x 0 - x 3⟫ * ⟪U 3, x 1 - x 3⟫ < ⟪U 3, x 0 - x 3⟫ * ⟪V 3, x 1 - x 3⟫

theorem left_of (F : Five x U V) (h : 0 < det3 (x 0 - x 3) (x 1 - x 3) (x 5 - x 3) * det3 (x 0 - x 3) (x 1 - x 3) (x 4 - x 3)) : Left x U V := by
  obtain ⟨J, c, k, i, d, f, a, b, m, t, G, H, s, u₁, G₁, H₁, r₁, G₄, H₄, C⟩ := F.chart
  have N := C.N
  obtain ⟨κ, κ0, g⟩ := C.v3
  obtain ⟨κ', κ0', g'⟩ := C.u3
  rw [Left, C.hA, C.hB, g, g, g', g', cross_iff κ0 κ0']
  have e : ∀ p q r : ℝ³, det3 (J • p + c • q + k • r) (i • p + (-d) • q + f • r) p = (c * f + d * k) * det3 p q r ∧
      det3 (J • p + c • q + k • r) (i • p + (-d) • q + f • r) q = (k * i - J * f) * det3 p q r := fun p q r => by
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; constructor <;> ring
  rw [C.hA, C.hB, pt, pt, (e _ _ _).1, (e _ _ _).2] at h
  have h' : 0 < (c * f + d * k) * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ^ 2 * (k * i - J * f) := by linarith
  have := pos_of_mul_pos_right h' (mul_nonneg (add_pos (mul_pos N.c0 N.f0) (mul_pos N.d0 N.k0)).le (sq_nonneg _))
  linarith

/-- A face with a wrong order of `0` and `1` at `3`. -/
def Wrong (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop := ⟪V 3, x 0 - x 1⟫ < 0 ∨ ⟪U 3, x 0 - x 1⟫ < 0 ∨ 0 < ⟪V 2, x 0 - x 1⟫ ∨ 0 < ⟪U 2, x 0 - x 1⟫

theorem swap_strict {i j k l : Fin 5} (h : ¬ ∃ w, Strict U V i j k l w) : ¬ ∃ w, Strict V U i j k l w := fun ⟨w, S⟩ => h ⟨w, S.vi, S.ui, S.vj, S.uj, S.vk, S.uk, S.vl, S.ul⟩

theorem orient (F : Five x U V) (nC : ¬ ∃ w, Strict U V 1 2 0 3 w) (nE : ¬ ∃ w, Strict U V 3 4 2 0 w) (h : Wrong x U V) :
    (Left (fun i => x (τ i)) V U ∨ Left x U V) ∧ (Left x U V → Sides x U V ∧ (0 < ⟪V 2, x 0 - x 1⟫ ∨ ⟪U 3, x 0 - x 1⟫ < 0)) := by
  have F' := F.mir.swap
  have nE' : ¬ ∃ w, Strict (fun i => V (-i)) (fun i => U (-i)) 1 2 0 3 w := fun ⟨w, S⟩ => nE ⟨w, S.vj, S.uj, S.vi, S.ui, S.vl, S.ul, S.vk, S.uk⟩
  have key : ∀ S : Sides x U V, (0 < ⟪V 2, x 0 - x 1⟫ ∨ ⟪U 3, x 0 - x 1⟫ < 0) → (Left (fun i => x (τ i)) V U ∨ Left x U V) ∧ (Left x U V → Sides x U V ∧ (0 < ⟪V 2, x 0 - x 1⟫ ∨ ⟪U 3, x 0 - x 1⟫ < 0)) :=
    fun S g => ⟨.inr S.1, fun _ => ⟨S, g⟩⟩
  have key' : Left (fun i => x (τ i)) V U → (Left (fun i => x (τ i)) V U ∨ Left x U V) ∧ (Left x U V → Sides x U V ∧ (0 < ⟪V 2, x 0 - x 1⟫ ∨ ⟪U 3, x 0 - x 1⟫ < 0)) := fun g =>
    ⟨.inl g, fun g' => by
      change ⟪U 3, x 0 - x 3⟫ * ⟪V 3, x 1 - x 3⟫ < ⟪V 3, x 0 - x 3⟫ * ⟪U 3, x 1 - x 3⟫ at g
      exact absurd g' g.not_gt⟩
  rcases h with h | h | h | h
  · rcases sides_or F'.swap (show 0 < ⟪V 3, x 1 - x 0⟫ from pos_of_neg h) (swap_strict nE') with ⟨-, S⟩ | ⟨S, h'⟩
    · refine key' ?_
      change ⟪V 3, x 1 - x 3⟫ * ⟪U 3, x 0 - x 3⟫ < ⟪U 3, x 1 - x 3⟫ * ⟪V 3, x 0 - x 3⟫ at S
      change ⟪U 3, x 0 - x 3⟫ * ⟪V 3, x 1 - x 3⟫ < ⟪V 3, x 0 - x 3⟫ * ⟪U 3, x 1 - x 3⟫
      linarith
    · exact key (Sides.mir S) (.inr (neg_of_pos (show 0 < ⟪U 3, x 1 - x 0⟫ from h')))
  · rcases sides_or F' (show 0 < ⟪U 3, x 1 - x 0⟫ from pos_of_neg h) nE' with S | ⟨⟨-, S⟩, -⟩
    · exact key S.mir (.inr h)
    · refine key' ?_
      change ⟪V 3, x 1 - x 3⟫ * ⟪U 3, x 0 - x 3⟫ < ⟪U 3, x 1 - x 3⟫ * ⟪V 3, x 0 - x 3⟫ at S
      change ⟪U 3, x 0 - x 3⟫ * ⟪V 3, x 1 - x 3⟫ < ⟪V 3, x 0 - x 3⟫ * ⟪U 3, x 1 - x 3⟫
      linarith
  · rcases sides_or F h nC with S | ⟨S, -⟩
    · exact key S (.inl h)
    · exact key' S.1
  · rcases sides_or F.swap h (swap_strict nC) with S | ⟨S, h'⟩
    · exact key' S.1
    · exact key S (.inl h')

/-- The outlines around `0` and `1` occur, and those around `2`, `3`, `4` do not. The views `In` do not exist, and not both of the views `Out` exist. -/
structure Conf (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop extends Five x U V where
  cA : ∃ u, Cen x 4 1 5 6 u
  cB : ∃ u, Cen x 0 2 5 6 u
  nC : ¬ ∃ w, Strict U V 1 2 0 3 w
  nD : ¬ ∃ w, Strict U V 2 3 1 4 w
  nE : ¬ ∃ w, Strict U V 3 4 2 0 w
  ii : ¬ In x U V
  ii' : ¬ In (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i))
  oo : ¬ (Out x U V ∧ Out (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i)))
  P : Par x U V (Out x U V) (Out (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i)))

theorem Conf.pair (F : Conf x U V) (S : Sides x U V) (h : 0 < ⟪V 2, x 0 - x 1⟫ ∨ ⟪U 3, x 0 - x 1⟫ < 0) : Pair x U V := by
  obtain ⟨u, hA⟩ := F.cA
  obtain ⟨u', hB⟩ := F.cB
  have nE' : ¬ ∃ w, Strict (fun i => V (-i)) (fun i => U (-i)) 1 2 0 3 w := fun ⟨w, S⟩ => F.nE ⟨w, S.vj, S.uj, S.vi, S.ui, S.vl, S.ul, S.vk, S.uk⟩
  have hB' : Cen (fun i => x (μ (τ i))) 4 1 5 6 u' := Cen.comp τ_inj (Cen.comp μ_inj hB.flip.swap)
  refine ⟨F.toFive, F.cA, F.cB, F.nC, F.nD, F.nE, S, limit_view F.toFive hA F.nC F.ii ?_, limit_view F.toFive.mir.swap hB' nE' F.ii' ?_, F.oo⟩
  · exact h.elim (fun h => .inr ⟨h, S⟩) fun h => .inl h.le
  · exact h.elim (fun h => .inl (neg_of_pos (show 0 < ⟪V 2, x 0 - x 1⟫ from h)).le) fun h => .inr ⟨(pos_of_neg h : 0 < ⟪U 3, x 1 - x 0⟫), S.mir⟩

theorem Conf.loc (F : Conf x U V) (l : Left x U V) (h : Wrong x U V) : Loc x := by
  obtain ⟨S, h⟩ := (orient F.toFive F.nC F.nE h).2 l
  have P := F.pair S h
  rcases h with h | h
  · exact P.loc h F.P
  · exact Pair.back (P.mir.loc (pos_of_neg h : 0 < ⟪U 3, x 1 - x 0⟫) F.P.mir)

/-! ### The theorems with named vertices -/

theorem no_2 (W : Bal x U V) (h : ¬ ∃ u, HasOutline x u ![1, 5, 3, 6]) : ¬ ∃ w, Strict U V 1 2 0 3 w := fun ⟨w, S⟩ => h ⟨w, outline_2 W S⟩
theorem no_3 (W : Bal x U V) (h : ¬ ∃ u, HasOutline x u ![2, 5, 4, 6]) : ¬ ∃ w, Strict U V 2 3 1 4 w := fun ⟨w, S⟩ => h ⟨w, outline_3 W S⟩
theorem no_4 (W : Bal x U V) (h : ¬ ∃ u, HasOutline x u ![3, 5, 0, 6]) : ¬ ∃ w, Strict U V 3 4 2 0 w := fun ⟨w, S⟩ => h ⟨w, outline_4 W S⟩

theorem _root_.MinimalityExtra.bipyramidWithTwoNeighboringOutlinesIsLocallyRupert : BipyramidWithTwoNeighboringOutlinesIsLocallyRupert := by
  intro x U V hU hV y o ho hA hB hC hD hE hl hw view O O' i1 i2 oo p1 p2 p3
  have F : Five x U V := ⟨hU, hV, fun k => (ho k).1, fun k => (ho k).2⟩
  have cA : ∃ u, Cen x 4 1 5 6 u := hA.imp fun _ h => cen_of h
  have cB : ∃ u, Cen x 0 2 5 6 u := hB.imp fun _ h => cen_of h
  exact Conf.loc ⟨F, cA, cB, no_2 F.bal hC, no_3 F.bal hD, no_4 F.bal hE, i1, i2, oo, fun _ _ => p1, fun _ _ => p2, p3⟩ (left_of F hl) hw

theorem _root_.MinimalityExtra.bipyramidWithAnOutlineAndTwoMissingOnesIsLocallyRupert : BipyramidWithAnOutlineAndTwoMissingOnesIsLocallyRupert := by
  intro x U V hU hV y o ho ⟨u, hB⟩ hC hD h hl o1 e0 e2
  have F : Five x U V := ⟨hU, hV, fun k => (ho k).1, fun k => (ho k).2⟩
  obtain ⟨w, T, -, -⟩ := signs_1 F (cen_of hB)
  have D : 0 ≤ ⟪V 4, x 5 - x 1⟫ * ⟪V 2, w⟫ - ⟪V 2, x 5 - x 1⟫ * ⟪V 4, w⟫ := by
    have k1 : 0 ≤ ⟪V 4, x 5 - x 1⟫ * ⟪V 2, w⟫ := mul_nonneg e2 T.vk.le
    have k2 : ⟪V 2, x 5 - x 1⟫ * ⟪V 4, w⟫ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg e0 T.vl.le
    linarith
  refine view_along F (cen_of hB) (no_2 F.bal hC) (no_3 F.bal hD) o1 h ?_ e0 (tip_1 F T e0 D)
  rcases sides_or F h (no_2 F.bal hC) with S | ⟨S, -⟩
  · exact S
  · exact absurd (left_of F hl) (show ⟪U 3, x 0 - x 3⟫ * ⟪V 3, x 1 - x 3⟫ < ⟪V 3, x 0 - x 3⟫ * ⟪U 3, x 1 - x 3⟫ from S.1).not_gt

/-! ### Five wrong orders, and the rotation -/

/-- `Five`, without the four views at each vertex, and with a wrong order at each vertex. -/
structure Good (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop extends Five x U V where
  n1 : ∀ k : Fin 5, ¬ Lab (U (k + 2)) (V (k + 2)) (V (k + 3)) (U (k + 4)) (x 6 - x (Fin.castAdd 2 k)) (x (Fin.castAdd 2 (k + 1)) - x (Fin.castAdd 2 k))
  n2 : ∀ k : Fin 5, ¬ Lab (V (k + 2)) (U (k + 2)) (U (k + 3)) (V (k + 4)) (x 5 - x (Fin.castAdd 2 k)) (x (Fin.castAdd 2 (k + 1)) - x (Fin.castAdd 2 k))
  n3 : ∀ k : Fin 5, ¬ Lab (U (k + 2)) (V (k + 2)) (V (k + 1)) (U k) (x 6 - x (Fin.castAdd 2 k)) (x (Fin.castAdd 2 (k + 4)) - x (Fin.castAdd 2 k))
  n4 : ∀ k : Fin 5, ¬ Lab (V (k + 2)) (U (k + 2)) (U (k + 1)) (V k) (x 5 - x (Fin.castAdd 2 k)) (x (Fin.castAdd 2 (k + 4)) - x (Fin.castAdd 2 k))
  wrong : ∀ k : Fin 5, WrongAt x U V k

theorem Good.rot (F : Good x U V) : Good (fun i => x (ς i)) (fun i => U (i + 1)) (fun i => V (i + 1)) := by
  refine ⟨F.toFive.rot, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k
    exacts [F.n1 1, F.n1 2, F.n1 3, F.n1 4, F.n1 0]
  · intro k; fin_cases k
    exacts [F.n2 1, F.n2 2, F.n2 3, F.n2 4, F.n2 0]
  · intro k; fin_cases k
    exacts [F.n3 1, F.n3 2, F.n3 3, F.n3 4, F.n3 0]
  · intro k; fin_cases k
    exacts [F.n4 1, F.n4 2, F.n4 3, F.n4 4, F.n4 0]
  · intro k; fin_cases k
    exacts [F.wrong 1, F.wrong 2, F.wrong 3, F.wrong 4, F.wrong 0]

theorem Good.swap (F : Good x U V) : Good (fun i => x (τ i)) V U := by
  have e : ∀ k : Fin 5, τ (Fin.castAdd 2 k) = Fin.castAdd 2 k := by decide
  refine ⟨F.toFive.swap, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; simp only [e]; exact F.n2 k
  · intro k; simp only [e]; exact F.n1 k
  · intro k; simp only [e]; exact F.n4 k
  · intro k; simp only [e]; exact F.n3 k
  · intro k
    simp only [WrongAt, e]
    rcases F.wrong k with h | h | h | h
    exacts [.inr (.inl h), .inl h, .inr (.inr (.inr h)), .inr (.inr (.inl h))]

/-- The outlines around `0` and `1` occur, and those around `2`, `3`, `4` do not. -/
theorem Good.loc (F : Good x U V) (cA : ∃ u, Cen x 4 1 5 6 u) (cB : ∃ u, Cen x 0 2 5 6 u) (nC : ¬ ∃ w, Strict U V 1 2 0 3 w) (nD : ¬ ∃ w, Strict U V 2 3 1 4 w)
    (nE : ¬ ∃ w, Strict U V 3 4 2 0 w) (l : Left x U V) : Loc x := by
  have o1 : ¬ Out x U V := fun h => F.n1 2 h.2
  have o2 : ¬ Out (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i)) := fun h => F.n4 4 h.2
  by_cases h : 0 < ⟪V 2, x 5 - x 1⟫ ∧ 0 < ⟪U 3, x 6 - x 0⟫ ∧ ∃ z : ℝ, z < 0 ∧ U 1 = z • V 4
  · obtain ⟨e0, f0, z, z0, e⟩ := h
    exact parallel_edge F.toFive (F.wrong 2) (F.wrong 4) nC nE z0 e e0 f0
  refine Conf.loc ⟨F.toFive, cA, cB, nC, nD, nE, fun h => F.n2 1 h.2, fun h => F.n3 0 h.2, fun h => o1 h.1, ⟨fun S g z z0 e => ⟨?_, .inr o1⟩, fun S g z z0 e => ⟨?_, .inr o2⟩, fun z z0 e => ?_⟩⟩ l (F.wrong 3)
  · exact visible_of_wrong F.toFive S g nD (F.wrong 1) z0 e
  · refine visible_of_wrong F.toFive.mir.swap S g (fun ⟨w, S⟩ => nD ⟨w, S.vj, S.uj, S.vi, S.ui, S.vl, S.ul, S.vk, S.uk⟩) ?_ z0 e
    rcases F.wrong 0 with w | w | w | w
    exacts [.inr (.inr (.inr (pos_of_neg w))), .inr (.inr (.inl (pos_of_neg w))), .inr (.inl (neg_of_pos w)), .inl (neg_of_pos w)]
  · rcases le_or_gt ⟪V 2, x 5 - x 1⟫ 0 with e0 | e0
    · exact .inl ⟨e0, o1⟩
    · exact .inr ⟨not_lt.1 fun f0 => h ⟨e0, f0, z, z0, e⟩, o2⟩

/-- The outlines around `k` and `k + 1` occur, and no others. -/
structure At (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (k : Fin 5) : Prop extends Good x U V where
  cen : ∀ j : Fin 5, j = k ∨ j = k + 1 → ∃ u, Cen x (Fin.castAdd 2 (j - 1)) (Fin.castAdd 2 (j + 1)) 5 6 u
  no : ∀ j : Fin 5, ¬ (j = k ∨ j = k + 1) → ¬ ∃ w, Strict U V (j - 1) j (j - 2) (j + 1) w

theorem At.rot {k : Fin 5} (F : At x U V (k + 1)) : At (fun i => x (ς i)) (fun i => U (i + 1)) (fun i => V (i + 1)) k := by
  refine ⟨F.toGood.rot, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨u, C⟩ := F.cen (j + 1) (hj.imp (fun h => by rw [h]) fun h => by rw [h])
    refine ⟨u, Cen.comp ς_inj ?_⟩
    have e : ∀ j : Fin 5, ς (Fin.castAdd 2 (j - 1)) = Fin.castAdd 2 (j + 1 - 1) ∧ ς (Fin.castAdd 2 (j + 1)) = Fin.castAdd 2 (j + 1 + 1) := by decide
    rw [(e j).1, (e j).2]; exact C
  · have h := F.no (j + 1) fun h => hj (h.imp (fun h => add_right_cancel h) fun h => add_right_cancel h)
    have e : ∀ j : Fin 5, j - 1 + 1 = j + 1 - 1 ∧ j - 2 + 1 = j + 1 - 2 := by decide
    rintro ⟨w, S⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := S
    simp only [(e j).1, (e j).2] at h1 h2 h5 h6
    exact h ⟨w, h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem At.loc_zero (F : At x U V 0) : Loc x := by
  have cA := F.cen 0 (by decide)
  have cB := F.cen 1 (by decide)
  have nC := F.no 2 (by decide)
  have nD := F.no 3 (by decide)
  have nE := F.no 4 (by decide)
  rcases (orient F.toFive nC nE (F.wrong 3)).1 with l | l
  · refine Loc.of_comp τ_inj (F.toGood.swap.loc ?_ ?_ (swap_strict nC) (swap_strict nD) (swap_strict nE) l)
    · exact cA.imp fun _ c => Cen.comp τ_inj c.swap
    · exact cB.imp fun _ c => Cen.comp τ_inj c.swap
  · exact F.toGood.loc cA cB nC nD nE l

theorem At.loc {k : Fin 5} (F : At x U V k) : Loc x := by
  have h1 : ∀ {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}, At x U V 1 → Loc x := fun F => Loc.of_comp ς_inj (At.rot (k := 0) F).loc_zero
  have h2 : ∀ {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}, At x U V 2 → Loc x := fun F => Loc.of_comp ς_inj (h1 (At.rot (k := 1) F))
  have h3 : ∀ {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}, At x U V 3 → Loc x := fun F => Loc.of_comp ς_inj (h2 (At.rot (k := 2) F))
  fin_cases k
  exacts [F.loc_zero, h1 F, h2 F, h3 F, Loc.of_comp ς_inj (h3 (At.rot (k := 3) F))]

theorem outline_at (F : Five x U V) (j : Fin 5) (S : Strict U V (j - 1) j (j - 2) (j + 1) u) : HasOutline x u ![Fin.castAdd 2 (j - 1), 5, Fin.castAdd 2 (j + 1), 6] := by
  have W := F.bal
  fin_cases j
  · exact Minimality.QuadOutline.outline4 (ne_zero S.uk) (side_of 4 5 W.a3 W.a4 S.uk S.ui) (side_of 5 1 W.a1 W.a0 S.ul S.uj) (side_of 1 6 W.b1 W.b0 S.vl S.vj) (side_of 6 4 W.b3 W.b4 S.vk S.vi)
  · exact Minimality.QuadOutline.outline4 (ne_zero S.uk) (side_of 0 5 W.a4 W.a0 S.uk S.ui) (side_of 5 2 W.a2 W.a1 S.ul S.uj) (side_of 2 6 W.b2 W.b1 S.vl S.vj) (side_of 6 0 W.b4 W.b0 S.vk S.vi)
  · exact outline_2 W S
  · exact outline_3 W S
  · exact outline_4 W S

/-- All five vertices are balanced, all orders are wrong, and there is no view. -/
theorem five (F : Good x U V) : Loc x := by
  obtain ⟨k, hk⟩ := bipyramidHasTwoNeighboringQuadrilateralOutlines x U V F.hU F.hV (fun k => ⟨F.o1 k, F.o4 k⟩) F.wrong fun k r r0 =>
    ⟨fun h => F.n1 k ⟨r, r0, h⟩, fun h => F.n2 k ⟨r, r0, h⟩, fun h => F.n3 k ⟨r, r0, h⟩, fun h => F.n4 k ⟨r, r0, h⟩⟩
  refine At.loc (k := k) ⟨F, fun j hj => ?_, fun j hj ⟨w, S⟩ => hj ((hk j).1 ⟨w, outline_at F.toFive j S⟩)⟩
  obtain ⟨u, h⟩ := (hk j).2 hj
  exact ⟨u, cen_of h⟩

end MinimalityExtra.FiveWrongOrders
