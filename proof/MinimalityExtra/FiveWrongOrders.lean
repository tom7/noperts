module

public import MinimalityExtra.FiveWrongOrdersChart

/-!
# A bipyramid with a wrong order of distances at every vertex of the pentagon

Proof of `BipyramidWithFiveWrongOrdersIsLocallyRupert`.

- `sides_or`, `limit_view`, `parallel_or`, `visible_or`: The inequalities of `FiveWrongOrdersAlgebra` in terms of the faces.
- `three_views`, `view_along`: The two theorems that are applied.
- `Par`: The condition on parallel faces. `Conf`: The outlines around `0` and `1` occur, and no others.
- `Conf.loc_sides`: The cases. `Conf.loc`: All kinds of a wrong order. `At.loc`: All rotations.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.FiveWrongOrders

open Minimality.TricappedViews (on off off' Side)
open ViewAlongAnApexEdge (Strict)
open CentersOfABipyramid (Cen Lab τ τ_inj cen_of)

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

theorem limit_view (F : Five x U V) (cA : Cen x 4 1 5 6 u) (nC : ¬ ∃ w, Strict U V 1 2 0 3 w) (h : ⟪U 3, x 0 - x 1⟫ ≤ 0 ∨ 0 < ⟪V 2, x 0 - x 1⟫ ∧ Sides x U V) :
    ∃ y : ℝ, 0 ≤ y ∧ 0 ≤ ⟪U 1, (x 1 - x 0) + y • (x 6 - x 0)⟫ ∧ 0 ≤ ⟪U 3, (x 1 - x 0) + y • (x 6 - x 0)⟫ ∧ 0 ≤ ⟪V 3, (x 1 - x 0) + y • (x 6 - x 0)⟫ := by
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
      exact F.rot.swap.n1 0 ⟨r, r0, h1, h2, h3, g⟩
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

/-- Lemma R. -/
theorem three_views (F : Five x U V) (cA : Cen x 4 1 5 6 u) (h : ∃ y : ℝ, 0 ≤ y ∧ 0 ≤ ⟪U 1, (x 1 - x 0) + y • (x 6 - x 0)⟫ ∧ 0 ≤ ⟪U 3, (x 1 - x 0) + y • (x 6 - x 0)⟫ ∧ 0 ≤ ⟪V 3, (x 1 - x 0) + y • (x 6 - x 0)⟫)
    (e0 : 0 < ⟪V 2, x 5 - x 1⟫) (e2 : 0 < ⟪V 4, x 5 - x 1⟫) : Loc x := by
  obtain ⟨y, y0, h1, h2, h3⟩ := h
  obtain ⟨w, S, -, -⟩ := signs_0 F cA
  have W := F.bal
  exact bipyramidWithThreeViewsAtASideIsLocallyRupert x U V w y W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4 (F.o4 1) S.ui S.vi S.uj S.vj S.uk S.vk S.ul S.vl y0 h1 h2 h3 e0 e2

/-- `limit_view` for the next vertex, with the apexes exchanged. -/
theorem limit_next (F : Five x U V) (cB : Cen x 0 2 5 6 u) (nD : ¬ ∃ w, Strict U V 2 3 1 4 w)
    (h : ⟪V 4, x 1 - x 2⟫ ≤ 0 ∨ 0 < ⟪U 3, x 1 - x 2⟫ ∧ Sides (fun i => x (ς (τ i))) (fun i => V (i + 1)) (fun i => U (i + 1))) :
    ∃ y : ℝ, 0 ≤ y ∧ 0 ≤ ⟪V 2, (x 2 - x 1) + y • (x 5 - x 1)⟫ ∧ 0 ≤ ⟪V 4, (x 2 - x 1) + y • (x 5 - x 1)⟫ ∧ 0 ≤ ⟪U 4, (x 2 - x 1) + y • (x 5 - x 1)⟫ := by
  obtain ⟨y, y0, h1, h2, h3⟩ := limit_view (x := fun i => x (ς (τ i))) (U := fun i => V (i + 1)) (V := fun i => U (i + 1)) F.rot.swap (Cen.comp τ_inj (Cen.comp ς_inj cB.swap)) (fun ⟨w, S⟩ => nD ⟨w, S.vi, S.ui, S.vj, S.uj, S.vk, S.uk, S.vl, S.ul⟩) h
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
theorem limit_2 (F : Five x U V) (cB : Cen x 0 2 5 6 u) (nD : ¬ ∃ w, Strict U V 2 3 1 4 w) (h : 0 < ⟪V 2, x 0 - x 1⟫) (S : Sides x U V) (e0 : ⟪V 2, x 5 - x 1⟫ ≤ 0) :
    ∃ y : ℝ, 0 ≤ y ∧ 0 ≤ ⟪V 2, (x 2 - x 1) + y • (x 5 - x 1)⟫ ∧ 0 ≤ ⟪V 4, (x 2 - x 1) + y • (x 5 - x 1)⟫ ∧ 0 ≤ ⟪U 4, (x 2 - x 1) + y • (x 5 - x 1)⟫ := by
  refine limit_next F cB nD ?_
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

/-- Theorem S. -/
theorem view_along (F : Five x U V) (cB : Cen x 0 2 5 6 u) (nC : ¬ ∃ w, Strict U V 1 2 0 3 w) (nD : ¬ ∃ w, Strict U V 2 3 1 4 w) (h : 0 < ⟪V 2, x 0 - x 1⟫) (S : Sides x U V)
    (e0 : ⟪V 2, x 5 - x 1⟫ ≤ 0) (e2 : 0 ≤ ⟪V 4, x 5 - x 1⟫) : Loc x := by
  obtain ⟨y, y0, h1, h2, h3⟩ := limit_2 F cB nD h S e0
  obtain ⟨w, T, t3, t3'⟩ := signs_1 F cB
  obtain ⟨J, c, k, i, d, f, a, b, m, t, G, H, s, u₁, G₁, H₁, r₁, G₄, H₄, C⟩ := F.chart
  have N := C.N
  have W := F.bal
  have h' := C.v2_pos.1 h
  rw [C.v2.nonpos one_pos C.v51] at e0
  rw [C.v4.nonneg one_pos C.v51] at e2
  have Z := front N h' (by linarith) C.bal
  have am := back N Z fun h => nC (C.strict2 h)
  obtain ⟨α, β, γ, hw⟩ := F.co w
  have o := (one_smul ℝ w).trans hw
  have k0 := (C.u0.neg one_pos o).1 T.ui
  have k0' := (C.v0.neg one_pos o).1 T.vi
  have k1 := (C.u1.neg one_pos o).1 T.uj
  have k2 := (C.u2.pos one_pos o).1 T.uk
  have k2' := (C.v2.pos one_pos o).1 T.vk
  have k3 := (C.u3.pos one_pos o).1 t3
  have k3' := (C.v3.pos one_pos o).1 t3'
  have k4 := (C.u4.pos one_pos o).1 T.ul
  have k4' := (C.v4.pos one_pos o).1 T.vl
  have b1 := one_lt_b N h' (by linarith) (α := α) (β := β) (γ := γ) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨M, M0, l0, l0', l1, l4, l4'⟩ := limit_1 N b1 (by linarith) (by linarith) (α := α) (β := β) (γ := γ) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) C.uB₄
  exact bipyramidWithAViewAlongAnApexEdgeIsLocallyRupert x U V w M y W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4 (F.o1 0) T.ui T.vi T.uj T.vj T.uk T.vk T.ul T.vl M0
    ((C.u0.nonpos N.a0 (C.vtip M)).2 (by linarith)) ((C.v0.nonpos N.a0 (C.vtip M)).2 (by linarith)) ((C.u1.nonpos N.a0 (C.vtip M)).2 (by linarith))
    ((C.u4.nonneg N.a0 (C.vtip M)).2 (by linarith)) ((C.v4.nonneg N.a0 (C.vtip M)).2 (by linarith)) y0 h1 h3 h2
    ((C.u0.pos N.a0 C.v62).2 (by linarith)) ((C.u3.neg N.a0 C.v62).2 (by linarith))

/-! ### The cases -/

/-- If the face `U j` is parallel to `V (j + 3)`, then some signs are as they should be. -/
def Par (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop := ∀ (j : Fin 5) (z : ℝ), z < 0 → U j = z • V (j + 3) →
  0 < ⟪U (j + 4), x 6 - x (Fin.castAdd 2 (j + 1))⟫ ∧ 0 < ⟪V (j + 4), x 5 - x (Fin.castAdd 2 (j + 3))⟫ ∧
    (⟪V (j + 1), x 5 - x (Fin.castAdd 2 j)⟫ ≤ 0 ∨ ⟪U (j + 2), x 6 - x (Fin.castAdd 2 (j + 4))⟫ ≤ 0)

/-- `Five`, with a condition on parallel faces. -/
structure Good (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop extends Five x U V where
  p1 : Par x U V
  p2 : Par (fun i => x (τ i)) V U

theorem Good.rot (F : Good x U V) : Good (fun i => x (ς i)) (fun i => U (i + 1)) (fun i => V (i + 1)) := by
  refine ⟨F.toFive.rot, ?_, ?_⟩ <;> intro j z z0 h <;> fin_cases j
  exacts [F.p1 1 z z0 h, F.p1 2 z z0 h, F.p1 3 z z0 h, F.p1 4 z z0 h, F.p1 0 z z0 h, F.p2 1 z z0 h, F.p2 2 z z0 h, F.p2 3 z z0 h, F.p2 4 z z0 h, F.p2 0 z z0 h]

theorem Good.swap (F : Good x U V) : Good (fun i => x (τ i)) V U := by
  refine ⟨F.toFive.swap, F.p2, ?_⟩
  intro j z z0 h; fin_cases j
  exacts [F.p1 0 z z0 h, F.p1 1 z z0 h, F.p1 2 z z0 h, F.p1 3 z z0 h, F.p1 4 z z0 h]

theorem inv_eq {n n' : ℝ³} {z : ℝ} (z0 : z < 0) (h : n = z • n') : n' = z⁻¹ • n := by rw [h, smul_smul, inv_mul_cancel₀ z0.ne, one_smul]

theorem Par.mir {y : Fin 7 → ℝ³} (h5 : y 5 = x 6) (h6 : y 6 = x 5) (hy : ∀ j : Fin 5, y (Fin.castAdd 2 j) = x (Fin.castAdd 2 (1 - j))) (P : Par x U V) : Par y (fun i => V (-i)) (fun i => U (-i)) := by
  intro j z z0 h
  have e : ∀ j : Fin 5, -(j + 3) = 2 - j ∧ -j = 2 - j + 3 ∧ -(j + 4) = 2 - j + 4 ∧ -(j + 1) = 2 - j + 2 ∧ -(j + 2) = 2 - j + 1 ∧
      1 - (j + 1) = 2 - j + 3 ∧ 1 - (j + 3) = 2 - j + 1 ∧ 1 - j = 2 - j + 4 ∧ 1 - (j + 4) = 2 - j := by decide
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := e j
  beta_reduce at h ⊢
  rw [e1, e2] at h
  rw [h5, h6, hy, hy, hy, hy, e3, e4, e5, e6, e7, e8, e9]
  obtain ⟨h1, h2, h3⟩ := P (2 - j) _ (inv_lt_zero.2 z0) (inv_eq z0 h)
  exact ⟨h2, h1, h3.symm⟩

/-- The other direction of the pentagon, with the apexes exchanged. -/
theorem Good.mir (F : Good x U V) : Good (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i)) := by
  have e : ∀ j : Fin 5, μ (τ (Fin.castAdd 2 j)) = Fin.castAdd 2 (1 - j) ∧ μ (τ (τ (Fin.castAdd 2 j))) = τ (Fin.castAdd 2 (1 - j)) := by decide
  exact ⟨F.toFive.mir.swap, F.p1.mir rfl rfl fun j => congrArg x (e j).1, Par.mir (x := fun i => x (τ i)) rfl rfl (fun j => congrArg x (e j).2) F.p2⟩

/-- The outlines around `0` and `1` occur, and those around `2`, `3`, `4` do not. -/
structure Conf (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop extends Good x U V where
  cA : ∃ u, Cen x 4 1 5 6 u
  cB : ∃ u, Cen x 0 2 5 6 u
  nC : ¬ ∃ w, Strict U V 1 2 0 3 w
  nD : ¬ ∃ w, Strict U V 2 3 1 4 w
  nE : ¬ ∃ w, Strict U V 3 4 2 0 w

theorem Conf.swap (F : Conf x U V) : Conf (fun i => x (τ i)) V U := by
  obtain ⟨u, hA⟩ := F.cA
  obtain ⟨u', hB⟩ := F.cB
  exact ⟨F.toGood.swap, ⟨u, Cen.comp τ_inj hA.swap⟩, ⟨u', Cen.comp τ_inj hB.swap⟩, fun ⟨w, S⟩ => F.nC ⟨w, S.vi, S.ui, S.vj, S.uj, S.vk, S.uk, S.vl, S.ul⟩,
    fun ⟨w, S⟩ => F.nD ⟨w, S.vi, S.ui, S.vj, S.uj, S.vk, S.uk, S.vl, S.ul⟩, fun ⟨w, S⟩ => F.nE ⟨w, S.vi, S.ui, S.vj, S.uj, S.vk, S.uk, S.vl, S.ul⟩⟩

theorem Conf.mir (F : Conf x U V) : Conf (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i)) := by
  obtain ⟨u, hA⟩ := F.cA
  obtain ⟨u', hB⟩ := F.cB
  exact ⟨F.toGood.mir, ⟨u', Cen.comp τ_inj (Cen.comp μ_inj hB.flip.swap)⟩, ⟨u, Cen.comp τ_inj (Cen.comp μ_inj hA.flip.swap)⟩,
    fun ⟨w, S⟩ => F.nE ⟨w, S.vj, S.uj, S.vi, S.ui, S.vl, S.ul, S.vk, S.uk⟩, fun ⟨w, S⟩ => F.nD ⟨w, S.vj, S.uj, S.vi, S.ui, S.vl, S.ul, S.vk, S.uk⟩,
    fun ⟨w, S⟩ => F.nC ⟨w, S.vj, S.uj, S.vi, S.ui, S.vl, S.ul, S.vk, S.uk⟩⟩

theorem Sides.mir (S : Sides x U V) : Sides (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i)) := by
  change ⟪U 2, x 1 - x 3⟫ * ⟪V 2, x 0 - x 3⟫ < ⟪V 2, x 1 - x 3⟫ * ⟪U 2, x 0 - x 3⟫ ∧ ⟪U 3, x 1 - x 3⟫ * ⟪V 3, x 0 - x 3⟫ < ⟪V 3, x 1 - x 3⟫ * ⟪U 3, x 0 - x 3⟫
  exact ⟨by linarith [S.2], by linarith [S.1]⟩

theorem neg_of_pos {i j : Fin 7} (h : 0 < ⟪n, x i - x j⟫) : ⟪n, x j - x i⟫ < 0 := by rw [← neg_sub, inner_neg_right]; linarith
theorem pos_of_neg {i j : Fin 7} (h : ⟪n, x i - x j⟫ < 0) : 0 < ⟪n, x j - x i⟫ := by rw [← neg_sub, inner_neg_right]; linarith

theorem Conf.loc_sides (F : Conf x U V) (h : 0 < ⟪V 2, x 0 - x 1⟫) (S : Sides x U V) : Loc x := by
  obtain ⟨u, hA⟩ := F.cA
  obtain ⟨u', hB⟩ := F.cB
  have F' := F.mir
  obtain ⟨v, hA'⟩ := F'.cA
  obtain ⟨v', hB'⟩ := F'.cB
  have back : Loc (fun i => x (μ (τ i))) → Loc x := Loc.of_comp (μ_inj.comp τ_inj)
  have W := limit_view F.toFive hA F.nC (.inr ⟨h, S⟩)
  have W' := limit_view F'.toFive hA' F'.nC (.inl (neg_of_pos h).le)
  -- `V 4` is not hidden
  have key : 0 ≤ ⟪V 4, x 5 - x 1⟫ → ⟪V 2, x 5 - x 1⟫ ≤ 0 → Loc x := fun e2 e0 => view_along F.toFive hB F.nC F.nD h S e0 e2
  have key' : 0 ≤ ⟪U 1, x 6 - x 0⟫ → ⟪U 3, x 6 - x 0⟫ ≤ 0 → 0 < ⟪U 3, x 1 - x 0⟫ → Loc x := fun f2 f0 h3 =>
    back (view_along F'.toFive hB' F'.nC F'.nD h3 S.mir f0 f2)
  rcases lt_or_ge 0 ⟪V 4, x 5 - x 1⟫ with e2 | e2
  · rcases lt_or_ge 0 ⟪V 2, x 5 - x 1⟫ with e0 | e0
    · exact three_views F.toFive hA W e0 e2
    · exact key e2.le e0
  have f0 : 0 ≤ ⟪U 1, x 6 - x 0⟫ → 0 < ⟪U 3, x 6 - x 0⟫ ∨ Loc x := fun f2 => by
    rcases lt_or_ge 0 ⟪U 3, x 6 - x 0⟫ with f0 | f0
    · exact .inl f0
    rcases lt_or_ge ⟪U 3, x 0 - x 1⟫ 0 with h3 | h3
    · exact .inr (key' f2 f0 (pos_of_neg h3))
    · rcases visible_or F.toFive h S F.nC h3 with g | ⟨z, z0, g⟩
      · exact .inl g
      · exact absurd (F.p2 0 z z0 g).1 e2.not_gt
  rcases lt_or_ge 0 ⟪U 1, x 6 - x 0⟫ with f2 | f2
  · rcases f0 f2.le with f0 | f0
    · exact back (three_views F'.toFive hA' W' f0 f2)
    · exact f0
  · obtain ⟨z, z0, g⟩ := parallel_or F.toFive S F.nD e2 f2
    have B := F.toFive.bal
    have e2' : ⟪V 4, x 5 - x 1⟫ = 0 := by
      have := on B.a1 5 1
      rw [g, real_inner_smul_left] at this
      exact (mul_eq_zero.1 this).resolve_left z0.ne
    have f2' : ⟪U 1, x 6 - x 0⟫ = 0 := by rw [g, real_inner_smul_left, on B.b4 6 0, mul_zero]
    rcases le_or_gt ⟪V 2, x 5 - x 1⟫ 0 with e0 | e0
    · exact key e2'.ge e0
    rcases f0 f2'.ge with f0 | f0
    · rcases (F.p1 1 z z0 g).2.2 with g | g
      · exact absurd e0 (not_lt.2 g)
      · exact absurd f0 (not_lt.2 g)
    · exact f0

theorem Conf.loc_v2 (F : Conf x U V) (h : 0 < ⟪V 2, x 0 - x 1⟫) : Loc x := by
  rcases sides_or F.toFive h F.nC with S | ⟨S, h'⟩
  · exact F.loc_sides h S
  · exact Loc.of_comp τ_inj (F.swap.loc_sides h' S)

theorem Conf.loc (F : Conf x U V) (h : ⟪V 3, x 0 - x 1⟫ < 0 ∨ ⟪U 3, x 0 - x 1⟫ < 0 ∨ 0 < ⟪V 2, x 0 - x 1⟫ ∨ 0 < ⟪U 2, x 0 - x 1⟫) : Loc x := by
  have mir : ∀ {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}, Conf x U V → ⟪U 3, x 0 - x 1⟫ < 0 → Loc x := fun F h => Loc.of_comp (μ_inj.comp τ_inj) (F.mir.loc_v2 (pos_of_neg h))
  rcases h with h | h | h | h
  · exact Loc.of_comp τ_inj (mir F.swap h)
  · exact mir F h
  · exact F.loc_v2 h
  · exact Loc.of_comp τ_inj (F.swap.loc_v2 h)

/-! ### The rotation -/

/-- The outlines around `k` and `k + 1` occur, and no others. -/
structure At (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (k : Fin 5) : Prop extends Good x U V where
  wrong : ∀ k : Fin 5, ⟪V k, x (Fin.castAdd 2 (k + 2)) - x (Fin.castAdd 2 (k + 3))⟫ < 0 ∨ ⟪U k, x (Fin.castAdd 2 (k + 2)) - x (Fin.castAdd 2 (k + 3))⟫ < 0 ∨
    0 < ⟪V (k + 4), x (Fin.castAdd 2 (k + 2)) - x (Fin.castAdd 2 (k + 3))⟫ ∨ 0 < ⟪U (k + 4), x (Fin.castAdd 2 (k + 2)) - x (Fin.castAdd 2 (k + 3))⟫
  cen : ∀ j : Fin 5, j = k ∨ j = k + 1 → ∃ u, Cen x (Fin.castAdd 2 (j - 1)) (Fin.castAdd 2 (j + 1)) 5 6 u
  no : ∀ j : Fin 5, ¬ (j = k ∨ j = k + 1) → ¬ ∃ w, Strict U V (j - 1) j (j - 2) (j + 1) w

theorem At.rot {k : Fin 5} (F : At x U V (k + 1)) : At (fun i => x (ς i)) (fun i => U (i + 1)) (fun i => V (i + 1)) k := by
  refine ⟨F.toGood.rot, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · intro l; fin_cases l
    exacts [F.wrong 1, F.wrong 2, F.wrong 3, F.wrong 4, F.wrong 0]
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

theorem At.loc_zero (F : At x U V 0) : Loc x :=
  Conf.loc ⟨F.toGood, F.cen 0 (by decide), F.cen 1 (by decide), F.no 2 (by decide), F.no 3 (by decide), F.no 4 (by decide)⟩ (F.wrong 3)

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

/-! ### The theorem -/

theorem _root_.MinimalityExtra.bipyramidWithFiveWrongOrdersIsLocallyRupert : BipyramidWithFiveWrongOrdersIsLocallyRupert := by
  intro x U V hU hV y o ho hw hn p1 p2
  have F : Five x U V := ⟨hU, hV, fun k => (ho k).1, fun k => (ho k).2, fun k ⟨r, r0, h⟩ => (hn k r r0).1 h, fun k ⟨r, r0, h⟩ => (hn k r r0).2.1 h,
    fun k ⟨r, r0, h⟩ => (hn k r r0).2.2.1 h, fun k ⟨r, r0, h⟩ => (hn k r r0).2.2.2 h⟩
  have p2' : Par (fun i => x (τ i)) V U := by
    intro j z z0 h; fin_cases j
    exacts [p2 0 z z0 h, p2 1 z z0 h, p2 2 z z0 h, p2 3 z z0 h, p2 4 z z0 h]
  obtain ⟨k, hk⟩ := bipyramidHasTwoNeighboringQuadrilateralOutlines x U V hU hV ho hw hn
  refine At.loc (k := k) ⟨⟨F, p1, p2'⟩, hw, fun j hj => ?_, fun j hj ⟨w, S⟩ => hj ((hk j).1 ⟨w, outline_at F j S⟩)⟩
  obtain ⟨u, h⟩ := (hk j).2 hj
  exact ⟨u, cen_of h⟩

/-! ### An example -/

open CentersOfABipyramid (ex exU exV exU_normal exV_normal)

theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (ex i)) := by
  refine bipyramidWithFiveWrongOrdersIsLocallyRupert ex exU exV exU_normal exV_normal ?_ ?_ ?_ ?_ ?_ A
  · intro k; fin_cases k <;> simp [ex, det3] <;> norm_num
  · intro k; fin_cases k <;> simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · intro k r r0
    fin_cases k <;> simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> linarith
  all_goals
    intro k c _ h
    have h0 := congrArg (fun v : ℝ³ => v 0) h
    have h1 := congrArg (fun v : ℝ³ => v 1) h
    exfalso
    revert h0 h1
    clear h
    fin_cases k <;> simp [exU, exV] <;> intros <;> linarith

end MinimalityExtra.FiveWrongOrders
