module

public import MinimalityExtra
public import MinimalityExtra.ContactPassage
public import MinimalityExtra.ExchangedAxes

/-!
# A right-angled solid is Rupert by two bumps on a triangle

The solid has the vertices `p 0`, `p 1`, `p 2` on three perpendicular axes, three more vertices `A l = ∑ m, q l m • p m`, and a tip in the tetrahedron of the origin and the vertices `p l`. Along the vector `∑ l, v l • p l`
with `∑ l, v l = 1`, the point with the coordinates `x` is seen at the point of the plane of `p 0`, `p 1`, `p 2` with the barycentric coordinates `x l - (∑ x - 1) * v l`. In a good view the outline of the solid is the quadrilateral
`p i`, `p j`, `A i`, `p k`: the triangle `p 0 p 1 p 2` with one bump. An exchange of two equal lengths gives a copy with the same triangle and another bump, and the two inequalities of the theorem say that the bump of the copy is
inside the bump of the solid.

* `Faces`, `faces_of_type`: What the proof uses from the faces.
* `Good`: The point of the screen with the given coordinates is inside the quadrilateral.
* `isRupert_of_bumps`: The passage (`MinimalityExtra.ContactPassage.isRupert_of_triangle`).
* `rightAngledSolidIsRupertByTwoBumpsOnATriangle`: The theorem.
* `rightAngledSolidWithEqualLengthsIsRupertByTwoBumps`: Equal lengths and equal differences off the diagonal.
* `Example.isRupert`: An example with rational numbers.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Minimality ExchangedAxes

namespace TwoBumps

theorem sum3 {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : ∑ m, f m = f i + f j + f k := by
  have : (univ : Finset (Fin 3)) = {i, j, k} := by revert i j k; decide
  rw [this, sum_insert (by simp [hij, hik]), sum_pair hjk, add_assoc]

/-- The amount by which the vertex `A a` is beyond the plane of `p 0`, `p 1`, `p 2`. -/
def height (q : Fin 3 → Fin 3 → ℝ) (a : Fin 3) : ℝ := q a 0 + q a 1 + q a 2 - 1

theorem height_eq (q : Fin 3 → Fin 3 → ℝ) (a : Fin 3) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : height q a = q a i + q a j + q a k - 1 := by
  rw [← sum3 _ hij hjk hik, Fin.sum_univ_three]; rfl

/-- What the proof uses from the faces. -/
structure Faces (q : Fin 3 → Fin 3 → ℝ) : Prop where
  pos : ∀ l m, 0 < q l m
  up : ∀ a, 0 < height q a
  low : ∀ a l, l ≠ a → q a a * height q l < height q a * q l a
  high : ∀ a, ∃ α : Fin 3 → ℝ, α a = 1 ∧ (∀ m, 0 < α m) ∧ (∀ l, l ≠ a → ∑ m, α m * q l m = 1) ∧ ∑ m, α m * q a m ≤ 1

/-- The barycentric coordinate at `p m` of the point `A l`, seen along `v`. -/
def bary (q : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) (l m : Fin 3) : ℝ := q l m - height q l * v m

theorem bary_sum (q : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) (l : Fin 3) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hv : v i + v j + v k = 1) : bary q v l i + bary q v l j + bary q v l k = 1 := by
  have h := height_eq q l hij hjk hik
  simp only [bary]; linear_combination (-1) * h - height q l * hv

/-- The point with the barycentric coordinates `1 - X - Y`, `X`, `Y` is strictly inside the quadrilateral whose fourth corner has the coordinates `-D`, `U`, `W`. -/
def Good (U W D X Y : ℝ) : Prop := 0 < X ∧ 0 < Y ∧ (X + Y - 1) * U < D * X ∧ (X + Y - 1) * W < D * Y

/-- A view in which the outline is the quadrilateral of the row `i`. -/
structure View (q : Fin 3 → Fin 3 → ℝ) (v : Fin 3 → ℝ) (i j k : Fin 3) : Prop where
  sum : v i + v j + v k = 1
  pj : 0 < v j
  pk : 0 < v k
  hi : q i i < height q i * v i
  hj : height q j * v j < q j j
  hk : height q k * v k < q k k

theorem View.pos {q v i j k} (F : Faces q) (V : View q v i j k) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : ∀ m, 0 < v m := by
  intro m
  have vi : 0 < v i := pos_of_mul_pos_right ((F.pos i i).trans V.hi) (F.up i).le
  by_cases h : m = j
  · exact h ▸ V.pj
  · rcases other hij hjk hik h with rfl | rfl
    exacts [vi, V.pk]

/-- A vertex `A a` that is below the triangle's corner in the view does not reach past it for the other rows either. -/
theorem lt_of_view {q : Fin 3 → Fin 3 → ℝ} (F : Faces q) {v : Fin 3 → ℝ} {a l : Fin 3} (h : height q a * v a < q a a) : height q l * v a < q l a := by
  by_cases hl : l = a
  · rwa [hl]
  have f := F.low a l hl
  have g := mul_lt_mul_of_pos_right h (F.up l)
  refine lt_of_mul_lt_mul_left ?_ (F.up a).le
  nlinarith

theorem corner_pos {q : Fin 3 → Fin 3 → ℝ} (F : Faces q) {v : Fin 3 → ℝ} {i j k : Fin 3} (V : View q v i j k) : 0 < bary q v i j ∧ 0 < bary q v i k ∧ 0 < -bary q v i i := by
  have h1 := lt_of_view F (l := i) V.hj
  have h2 := lt_of_view F (l := i) V.hk
  have h3 := V.hi
  simp only [bary]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The side `p j`, `A i` of the outline, tested at a lower vertex `x`. It comes from the face `p j p k A i` and the face with `p j` and the two other lower vertices. -/
theorem side {qii qij qik αi αk vi vj vk Ri x_i x_j x_k Rr : ℝ} (hv : vi + vj + vk = 1) (qii0 : 0 < qii) (Ri0 : 0 < Ri) (hRi : Ri = qii + qij + qik - 1) (hR : Rr = x_i + x_j + x_k - 1)
    (D0 : 0 < Ri * vi - qii) (W0 : 0 < qik - Ri * vk) (vi0 : 0 < vi) (vj0 : 0 < vj) (vk0 : 0 < vk) (ai0 : 0 < αi) (ak0 : 0 < αk)
    (h1 : αi * qii + qij + αk * qik = 1) (low : qii * Rr < Ri * x_i) (h : αi * x_i + x_j + αk * x_k ≤ 1) :
    (Rr * vi - x_i) * (qik - Ri * vk) < (Ri * vi - qii) * (x_k - Rr * vk) := by
  obtain ⟨S, hS⟩ : ∃ S, S = αi * vi + vj + αk * vk := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = Ri * vi - qii := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = -(Ri * S - D * (αi - 1)) := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  have Ψ0 : Ψ < 0 := by
    have e : Ψ = -(αi * qii + Ri * vj + Ri * αk * vk + D) := by rw [hΨ, hS, hD]; ring
    have : 0 < αi * qii + Ri * vj + Ri * αk * vk + D := by rw [hD]; positivity
    linarith
  have id1 : -D * Ψ + (qik - Ri * vk) * (D * (αk - 1)) = 0 := by
    rw [hΨ, hS, hD]
    linear_combination (Ri * vi - qii) * (Ri * hv + h1 + hRi)
  have id2 : -(Rr * vi - x_i) * Ψ + (x_k - Rr * vk) * (D * (αk - 1)) = S * (qii * Rr - Ri * x_i) + D * (αi * x_i + x_j + αk * x_k - 1) := by
    rw [hΨ, hS, hD]
    linear_combination (Ri * vi - qii) * (Rr * hv + hR)
  have neg : S * (qii * Rr - Ri * x_i) + D * (αi * x_i + x_j + αk * x_k - 1) < 0 :=
    add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg S0 (by linarith)) (mul_nonpos_of_nonneg_of_nonpos (hD ▸ D0.le) (by linarith))
  rw [← id2] at neg
  have e : (qik - Ri * vk) * (-(Rr * vi - x_i) * Ψ + (x_k - Rr * vk) * (D * (αk - 1))) = Ψ * (D * (x_k - Rr * vk) - (Rr * vi - x_i) * (qik - Ri * vk)) := by
    linear_combination (x_k - Rr * vk) * id1
  have := mul_neg_of_pos_of_neg W0 neg
  rw [e] at this
  have := pos_of_mul_neg_right this Ψ0.le
  rw [← hD]; linarith

/-- The other lower vertices are inside the quadrilateral of the row `i`. -/
theorem good_row {q : Fin 3 → Fin 3 → ℝ} (F : Faces q) {v : Fin 3 → ℝ} {i j k r : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (V : View q v i j k) (hr : r ≠ i) :
    Good (bary q v i j) (bary q v i k) (-bary q v i i) (bary q v r j) (bary q v r k) := by
  have vpos := V.pos F hij hjk hik
  have s := bary_sum q v r hij hjk hik V.sum
  have E : bary q v r j + bary q v r k - 1 = -bary q v r i := by linarith
  obtain ⟨Uc, Wc, Dc⟩ := corner_pos F V
  have half : ∀ j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → r ≠ i → v i + v j + v k = 1 → 0 < bary q v i k →
      -bary q v r i * bary q v i k < -bary q v i i * bary q v r k := by
    intro j k hij hjk hik hr hv W0
    obtain ⟨α, aj, a0, a1, a2⟩ := F.high j
    have h1 := a1 i hij
    have h2 : ∑ m, α m * q r m ≤ 1 := by
      by_cases h : r = j
      exacts [h ▸ a2, (a1 r h).le]
    rw [sum3 _ hij hjk hik, aj, one_mul] at h1 h2
    have Dc' := Dc
    simp only [bary] at Dc' W0 ⊢
    have := side (x_i := q r i) (x_j := q r j) (x_k := q r k) hv (F.pos i i) (F.up i) (height_eq q i hij hjk hik) (height_eq q r hij hjk hik)
      (by linarith) W0 (vpos i) (vpos j) (vpos k) (a0 i) (a0 k) h1 (F.low i r hr) h2
    linear_combination this
  have h1 := half j k hij hjk hik hr V.sum Wc
  have h2 := half k j hik hjk.symm hij hr (by linarith [V.sum]) Uc
  refine ⟨?_, ?_, E ▸ h2, E ▸ h1⟩
  · have := lt_of_view F (l := r) V.hj
    simp only [bary]; linarith
  · have := lt_of_view F (l := r) V.hk
    simp only [bary]; linarith

/-- A point inside the quadrilateral of a lower corner that is inside the upper one is inside the upper one. -/
theorem Good.trans {U W D U' W' D' X Y : ℝ} (U0 : 0 < U) (W0 : 0 < W) (D0 : 0 < D) (D0' : 0 < D') (hU : U * D' < U' * D) (hW : W * D' < W' * D) (h : Good U' W' D' X Y) : Good U W D X Y := by
  obtain ⟨X0, Y0, h1, h2⟩ := h
  have key : ∀ U U' X : ℝ, 0 < U → 0 < X → U * D' < U' * D → (X + Y - 1) * U' < D' * X → (X + Y - 1) * U < D * X := by
    intro U U' X U0 X0 hU h1
    rcases le_or_gt (X + Y - 1) 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h U0.le).trans_lt (mul_pos D0 X0)
    · refine lt_of_mul_lt_mul_left ?_ D0'.le
      nlinarith [mul_lt_mul_of_pos_left hU h, mul_lt_mul_of_pos_left h1 D0]
  refine ⟨X0, Y0, key U U' X U0 X0 hU h1, ?_⟩
  have key' : ∀ W W' : ℝ, 0 < W → W * D' < W' * D → (X + Y - 1) * W' < D' * Y → (X + Y - 1) * W < D * Y := by
    intro W W' W0 hW h2
    rcases le_or_gt (X + Y - 1) 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h W0.le).trans_lt (mul_pos D0 Y0)
    · refine lt_of_mul_lt_mul_left ?_ D0'.le
      nlinarith [mul_lt_mul_of_pos_left hW h, mul_lt_mul_of_pos_left h2 D0]
  exact key' W W' W0 hW h2

/-- A good point is a combination of the four corners with positive coefficients. -/
theorem weights {U W D X Y : ℝ} (U0 : 0 < U) (W0 : 0 < W) (D0 : 0 < D) (hs : U + W = 1 + D) (h : Good U W D X Y) :
    ∃ a b c μ : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < μ ∧ a + b + c + μ = 1 ∧ X = b + μ * U ∧ Y = c + μ * W ∧ a = μ * D - (X + Y - 1) := by
  obtain ⟨X0, Y0, h1, h2⟩ := h
  have lo : max (X + Y - 1) 0 / D < min (X / U) (Y / W) := by
    rw [lt_min_iff, div_lt_div_iff₀ D0 U0, div_lt_div_iff₀ D0 W0]
    rcases max_cases (X + Y - 1) 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · exact ⟨by linarith, by linarith⟩
    · rw [zero_mul, zero_mul]; exact ⟨mul_pos X0 D0, mul_pos Y0 D0⟩
  obtain ⟨μ, m1, m2⟩ := exists_between lo
  have μ0 : 0 < μ := (div_nonneg (le_max_right _ _) D0.le).trans_lt m1
  rw [div_lt_iff₀ D0] at m1
  rw [lt_min_iff, lt_div_iff₀ U0, lt_div_iff₀ W0] at m2
  refine ⟨μ * D - (X + Y - 1), X - μ * U, Y - μ * W, μ, ?_, by linarith [m2.1], by linarith [m2.2], μ0, ?_, by ring, by ring, rfl⟩
  · linarith [le_max_left (X + Y - 1) 0]
  · linear_combination (-μ) * hs

/-- A combination of four independent points with positive coefficients is inside. -/
theorem mem_interior_of_four {K : Set ℝ³} (hK : Convex ℝ K) {P₀ P₁ P₂ P₃ : ℝ³} (h0 : P₀ ∈ K) (h1 : P₁ ∈ K) (h2 : P₂ ∈ K) (h3 : P₃ ∈ K) (hli : LinearIndependent ℝ ![P₁ - P₀, P₂ - P₀, P₃ - P₀])
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hs : a + b + c + d = 1) : a • P₀ + b • P₁ + c • P₂ + d • P₃ ∈ interior K := by
  let F : (Fin 3 → ℝ) →ₗ[ℝ] ℝ³ := Fintype.linearCombination ℝ ![P₁ - P₀, P₂ - P₀, P₃ - P₀]
  have Fe : ∀ w, F w = w 0 • (P₁ - P₀) + w 1 • (P₂ - P₀) + w 2 • (P₃ - P₀) := fun w => by
    simp [F, Fintype.linearCombination_apply, Fin.sum_univ_three]
  have inj : Function.Injective F := hli.fintypeLinearCombination_injective
  have surj : Function.Surjective F := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 inj
  let S : Set (Fin 3 → ℝ) := {w | 0 < w 0 ∧ 0 < w 1 ∧ 0 < w 2 ∧ w 0 + w 1 + w 2 < 1}
  have So : IsOpen S :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter ((isOpen_lt continuous_const (continuous_apply 1)).inter
      ((isOpen_lt continuous_const (continuous_apply 2)).inter (isOpen_lt (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2)) continuous_const)))
  have o : IsOpen ((fun z => P₀ + z) '' (F '' S)) := (isOpenMap_add_left P₀) _ (F.isOpenMap_of_finiteDimensional surj _ So)
  have sub : (fun z => P₀ + z) '' (F '' S) ⊆ K := by
    rintro _ ⟨_, ⟨w, ⟨w0, w1, w2, ws⟩, rfl⟩, rfl⟩
    have := hK.sum_mem (t := univ) (w := ![1 - (w 0 + w 1 + w 2), w 0, w 1, w 2]) (z := ![P₀, P₁, P₂, P₃])
      (fun n _ => by fin_cases n <;> simp <;> linarith) (by simp [Fin.sum_univ_four]; ring) (fun n _ => by fin_cases n <;> simpa)
    convert this using 1
    simp only [Fe, Fin.sum_univ_four, Matrix.cons_val]
    module
  refine interior_maximal sub o ⟨F ![b, c, d], ⟨![b, c, d], ⟨by simpa, by simpa, by simpa, by simp; linarith⟩, rfl⟩, ?_⟩
  have e : a = 1 - (b + c + d) := by linarith
  simp only [Fe, Matrix.cons_val, e]
  module

/-- **The passage.** The inner copy is the solid with the axes permuted by `π`. -/
theorem isRupert_of_bumps {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {L v : Fin 3 → ℝ} {π : Equiv.Perm (Fin 3)} {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hL : ∀ l, 0 < L l) (hp : ∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) (F : Faces q) (hπ : ∀ l, L (π l) = L l) (V : View q v i j k)
    (V' : View q (v ∘ π.symm) (π i) (π j) (π k))
    (hU : bary q v i j * -bary q (v ∘ π.symm) (π i) (π i) < bary q (v ∘ π.symm) (π i) (π j) * -bary q v i i)
    (hW : bary q v i k * -bary q (v ∘ π.symm) (π i) (π i) < bary q (v ∘ π.symm) (π i) (π k) * -bary q v i i)
    {t : Fin 3 → ℝ} (t0 : ∀ l, 0 ≤ t l) (t1 : ∑ l, t l ≤ 1) :
    IsRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m) := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ℝ³, S = ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m) := ⟨_, rfl⟩
  rw [← hS]
  have memp : ∀ l, p l ∈ convexHull ℝ (S : Set ℝ³) := fun l => subset_convexHull ℝ _ (by subst hS; fin_cases l <;> simp)
  have memA : ∀ l, ∑ m, q l m • p m ∈ convexHull ℝ (S : Set ℝ³) := fun l => subset_convexHull ℝ _ (by
    subst hS; exact mem_coe.2 (mem_union_right _ (mem_image_of_mem _ (mem_univ l))))
  have hK : Convex ℝ (convexHull ℝ (S : Set ℝ³)) := convex_convexHull ℝ _
  have p0 : ∀ l, p l ≠ 0 := fun l h => by
    have := hp l l
    rw [h, inner_zero_left, ite_eq_left rfl] at this
    exact (pow_pos (hL l) 2).ne this
  -- the four corners are independent
  have hli : LinearIndependent ℝ ![p j - p i, p k - p i, (∑ m, q i m • p m) - p i] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val] at hg
    rw [sum3 _ hij hjk hik] at hg
    have co : ∀ n, g 0 * ((if n = j then L n ^ 2 else 0) - if n = i then L n ^ 2 else 0) + g 1 * ((if n = k then L n ^ 2 else 0) - if n = i then L n ^ 2 else 0) +
        g 2 * (q i i * (if n = i then L n ^ 2 else 0) + q i j * (if n = j then L n ^ 2 else 0) + q i k * (if n = k then L n ^ 2 else 0) - if n = i then L n ^ 2 else 0) = 0 := by
      intro n
      have := congrArg (fun z => ⟪p n, z⟫) hg
      simpa only [inner_add_right, inner_sub_right, real_inner_smul_right, inner_zero_right, hp] using this
    have nz : ∀ n, L n ^ 2 ≠ 0 := fun n => (pow_pos (hL n) 2).ne'
    have ej := co j
    have ek := co k
    have ei := co i
    simp only [ite_eq_right hij, ite_eq_right hij.symm, ite_eq_right hjk, ite_eq_right hjk.symm, ite_eq_right hik, ite_eq_right hik.symm, ite_true] at ei ej ek
    have ej' : g 0 + g 2 * q i j = 0 := (mul_eq_zero.1 (by linear_combination ej : (g 0 + g 2 * q i j) * L j ^ 2 = 0)).resolve_right (nz j)
    have ek' : g 1 + g 2 * q i k = 0 := (mul_eq_zero.1 (by linear_combination ek : (g 1 + g 2 * q i k) * L k ^ 2 = 0)).resolve_right (nz k)
    have ei' : -g 0 - g 1 + g 2 * (q i i - 1) = 0 := (mul_eq_zero.1 (by linear_combination ei : (-g 0 - g 1 + g 2 * (q i i - 1)) * L i ^ 2 = 0)).resolve_right (nz i)
    have g2 : g 2 = 0 := by
      have h : g 2 * height q i = 0 := by
        rw [height_eq q i hij hjk hik]; linear_combination ei' + ej' + ek'
      exact (mul_eq_zero.1 h).resolve_right (F.up i).ne'
    rw [g2, zero_mul, add_zero] at ej' ek'
    intro n
    fin_cases n
    exacts [ej', ek', g2]
  have four : ∀ {a b c d : ℝ}, 0 < a → 0 < b → 0 < c → 0 < d → a + b + c + d = 1 → a • p i + b • p j + c • p k + d • (∑ m, q i m • p m) ∈ interior (convexHull ℝ (S : Set ℝ³)) :=
    fun ha hb hc hd hs => mem_interior_of_four hK (memp i) (memp j) (memp k) (memA i) hli ha hb hc hd hs
  have hint : (interior (convexHull ℝ (S : Set ℝ³))).Nonempty :=
    ⟨_, four (a := 1 / 4) (b := 1 / 4) (c := 1 / 4) (d := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  -- the view
  obtain ⟨w, hw⟩ : ∃ w : ℝ³, w = v i • p i + v j • p j + v k • p k := ⟨_, rfl⟩
  obtain ⟨Uc, Wc, Dc⟩ := corner_pos F V
  have s := bary_sum q v i hij hjk hik V.sum
  have under : ∀ (z : ℝ³) (X Y r : ℝ), z = (1 - X - Y) • p i + X • p j + Y • p k + r • w → Good (bary q v i j) (bary q v i k) (-bary q v i i) X Y →
      ∃ s : ℝ, z + s • w ∈ interior (convexHull ℝ (S : Set ℝ³)) := by
    intro z X Y r hz h
    obtain ⟨a, b, c, μ, ha, hb, hc, hμ, hs, hX, hY, haE⟩ := weights Uc Wc Dc (by linarith) h
    refine ⟨μ * height q i - r, ?_⟩
    have E : z + (μ * height q i - r) • w = a • p i + b • p j + c • p k + μ • (∑ m, q i m • p m) := by
      have e1 : 1 - X - Y = a - μ * (-bary q v i i) := by rw [haE]; ring
      rw [hz, e1, hX, hY, hw, sum3 _ hij hjk hik]
      simp only [bary]
      module
    rw [E]
    exact four ha hb hc hμ hs
  -- the isometry that permutes the axes
  let e : Fin 3 → ℝ³ := fun l => (L l)⁻¹ • p l
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro a b
    simp only [e, real_inner_smul_left, real_inner_smul_right, hp]
    have := (hL a).ne'
    split_ifs with h
    · subst h; field_simp
    · simp
  let B : OrthonormalBasis (Fin 3) ℝ ℝ³ := (basisOfOrthonormalOfCardEqFinrank he (by simp)).toOrthonormalBasis (by simpa using he)
  have Be : ∀ l, B l = e l := fun l => by simp [B]
  let g : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := B.equiv B π.symm
  have gp : ∀ l, g (p l) = p (π.symm l) := fun l => by
    have pe : ∀ l, p l = L l • B l := fun l => by simp [Be, e, smul_smul, (hL l).ne']
    have h : L l = L (π.symm l) := by simpa using hπ (π.symm l)
    rw [pe l, map_smul, pe (π.symm l), h]
    congr 1
    exact B.equiv_apply_basis B π.symm l
  have gsum : ∀ c : Fin 3 → ℝ, g (∑ m, c m • p m) = ∑ m, c (π m) • p m := fun c => by
    rw [map_sum, ← Equiv.sum_comp π]
    simp only [map_smul, gp, Equiv.symm_apply_apply]
  -- the vertices of the copy
  have lower : ∀ r, ∃ s : ℝ, g (∑ m, q r m • p m) + s • w ∈ interior (convexHull ℝ (S : Set ℝ³)) := by
    intro r
    refine under _ (bary q (v ∘ π.symm) r (π j)) (bary q (v ∘ π.symm) r (π k)) (height q r) ?_ ?_
    · have s := bary_sum q (v ∘ π.symm) r (π.injective.ne hij) (π.injective.ne hjk) (π.injective.ne hik) V'.sum
      have e1 : 1 - bary q (v ∘ π.symm) r (π j) - bary q (v ∘ π.symm) r (π k) = bary q (v ∘ π.symm) r (π i) := by linarith
      rw [gsum, e1, hw, sum3 _ hij hjk hik]
      simp only [bary, Function.comp_apply, Equiv.symm_apply_apply]
      module
    · obtain ⟨Uc', Wc', Dc'⟩ := corner_pos F V'
      by_cases hr : r = π i
      · subst hr
        have s := bary_sum q (v ∘ π.symm) (π i) (π.injective.ne hij) (π.injective.ne hjk) (π.injective.ne hik) V'.sum
        have E : bary q (v ∘ π.symm) (π i) (π j) + bary q (v ∘ π.symm) (π i) (π k) - 1 = -bary q (v ∘ π.symm) (π i) (π i) := by linarith
        refine ⟨Uc', Wc', ?_, ?_⟩
        · rw [E]; linarith
        · rw [E]; linarith
      · exact Good.trans Uc Wc Dc Dc' hU hW (good_row F (π.injective.ne hij) (π.injective.ne hjk) (π.injective.ne hik) V' hr)
  have corner : ∀ l, g (p l) ∈ convexHull ℝ {p 0, p 1, p 2} := fun l => by
    rw [gp]
    refine subset_convexHull ℝ _ ?_
    generalize π.symm l = m
    fin_cases m <;> simp
  have tip : g (∑ l, t l • p l) ∈ convexHull ℝ {p 0, p 1, p 2} ∨ ∃ s : ℝ, g (∑ l, t l • p l) + s • w ∈ interior (convexHull ℝ (S : Set ℝ³)) := by
    rcases t1.eq_or_lt with h | h
    · refine .inl ?_
      rw [map_sum]
      simp only [map_smul]
      exact (convex_convexHull ℝ _).sum_mem (fun l _ => t0 l) h fun l _ => corner l
    · have vpos := V.pos F hij hjk hik
      have ts : t (π i) + t (π j) + t (π k) = ∑ l, t l := by
        rw [← sum3 (fun m => t (π m)) hij hjk hik, Equiv.sum_comp π t]
      have X0 : ∀ m, 0 < t (π m) + (1 - ∑ l, t l) * v m := fun m => add_pos_of_nonneg_of_pos (t0 _) (mul_pos (by linarith) (vpos m))
      have E : t (π j) + (1 - ∑ l, t l) * v j + (t (π k) + (1 - ∑ l, t l) * v k) - 1 < 0 := by
        have e : t (π j) + (1 - ∑ l, t l) * v j + (t (π k) + (1 - ∑ l, t l) * v k) - 1 = -(t (π i) + (1 - ∑ l, t l) * v i) := by
          linear_combination ts + (1 - ∑ l, t l) * V.sum
        rw [e]; exact neg_neg_of_pos (X0 i)
      refine .inr (under _ (t (π j) + (1 - ∑ l, t l) * v j) (t (π k) + (1 - ∑ l, t l) * v k) (∑ l, t l - 1) ?_ ⟨X0 j, X0 k, ?_, ?_⟩)
      · have e1 : 1 - (t (π j) + (1 - ∑ l, t l) * v j) - (t (π k) + (1 - ∑ l, t l) * v k) = t (π i) + (1 - ∑ l, t l) * v i := by
          linear_combination (-1) * ts - (1 - ∑ l, t l) * V.sum
        rw [gsum, e1, hw, sum3 _ hij hjk hik]
        module
      · exact (mul_neg_of_neg_of_pos E Uc).trans (mul_pos Dc (X0 j))
      · exact (mul_neg_of_neg_of_pos E Wc).trans (mul_pos Dc (X0 k))
  have hnc : ¬ Collinear ℝ {p 0, p 1, p 2} := by
    have hai : AffineIndependent ℝ p := by
      have h0 : LinearIndependent ℝ p := by
        have h := he.linearIndependent.units_smul fun l => Units.mk0 (L l) (hL l).ne'
        convert h using 1
        funext l
        simp [e, Units.smul_def, smul_smul, (hL l).ne']
      exact h0.affineIndependent
    have e : p = ![p 0, p 1, p 2] := by
      funext l; fin_cases l <;> rfl
    rw [e] at hai
    exact affineIndependent_iff_not_collinear_set.1 hai
  refine MinimalityExtra.ContactPassage.isRupert_of_triangle (V := S) (w := w) g.isometry (memp 0) (memp 1) (memp 2) hint (MinimalityExtra.ContactPassage.cross_ne_zero_of_not_collinear hnc) fun x hx => ?_
  rw [hS] at hx
  rcases mem_union.1 hx with h | h
  · simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    exacts [tip, .inl (corner 0), .inl (corner 1), .inl (corner 2)]
  · obtain ⟨r, -, rfl⟩ := mem_image.1 h
    exact .inr (lower r)

/-! ## The faces -/

/-- The faces give `Faces`. -/
theorem faces_of_type {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {x : Fin 7 → ℝ³} (hx : x = ![p 0, p 1, p 2, ∑ m, q 0 m • p m, ∑ m, q 1 m • p m, ∑ m, q 2 m • p m, 0])
    (hf : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, MinimalityExtra.IsOuterNormal x t m)
    (hs : ∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, MinimalityExtra.IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) : Faces q := by
  let B : Fin 3 → Fin 7 := ![0, 1, 2]
  let A : Fin 3 → Fin 7 := ![3, 4, 5]
  have xB : ∀ l, x (B l) = p l := fun l => by subst hx; fin_cases l <;> rfl
  have xA : ∀ l, x (A l) = ∑ m, q l m • p m := fun l => by subst hx; fin_cases l <;> rfl
  have x6 : x 6 = 0 := by subst hx; rfl
  have val : ∀ (m : ℝ³) l, ⟪m, x (A l)⟫ = ∑ n, q l n * ⟪m, p n⟫ := fun m l => by
    rw [xA, inner_sum]; simp only [real_inner_smul_right]
  have face : ∀ (t : Finset (Fin 7)) (m : ℝ³), MinimalityExtra.IsOuterNormal x t m → ∀ a ∈ t, (∀ b ∈ t, ⟪m, x b⟫ = ⟪m, x a⟫) ∧ (∀ b ∉ t, ⟪m, x b⟫ < ⟪m, x a⟫) :=
    fun t m h a ha => ⟨fun b hb => (h a ha b).1 hb, fun b hb => (h a ha b).2 hb⟩
  have tip : ∀ i : Fin 3, ∃ m : ℝ³, (∀ n, n ≠ i → ⟪m, p n⟫ = 0) ∧ ⟪m, p i⟫ < 0 ∧ ∀ l, ⟪m, x (A l)⟫ < 0 := by
    intro i
    have key : ∃ t : Finset (Fin 7), (∃ m, MinimalityExtra.IsOuterNormal x t m) ∧ 6 ∈ t ∧ (∀ n, n ≠ i → B n ∈ t) ∧ B i ∉ t ∧ ∀ l, A l ∉ t := by
      fin_cases i
      · exact ⟨{1, 2, 6}, hf _ (by simp), by decide, by decide, by decide, by decide⟩
      · exact ⟨{0, 2, 6}, hf _ (by simp), by decide, by decide, by decide, by decide⟩
      · exact ⟨{0, 1, 6}, hf _ (by simp), by decide, by decide, by decide, by decide⟩
    obtain ⟨t, ⟨m, hm⟩, h6, hB, hBi, hA⟩ := key
    obtain ⟨on, off⟩ := face t m hm 6 h6
    rw [x6, inner_zero_right] at on off
    exact ⟨m, fun n hn => xB n ▸ on _ (hB n hn), xB i ▸ off _ hBi, fun l => off _ (hA l)⟩
  have pos : ∀ l i, 0 < q l i := by
    intro l i
    obtain ⟨m, h0, hi, hA⟩ := tip i
    have h := hA l
    rw [val, sum_eq_single i (fun n _ hn => by rw [h0 n hn, mul_zero]) (by simp)] at h
    exact pos_of_mul_neg_left h hi.le
  -- the face with the two other vertices on the axes and the vertex `A a`
  have low : ∀ a : Fin 3, 0 < height q a ∧ ∀ l, l ≠ a → q a a * height q l < height q a * q l a := by
    intro a
    obtain ⟨b, c, hab, hbc, hac⟩ : ∃ b c : Fin 3, a ≠ b ∧ b ≠ c ∧ a ≠ c := by revert a; decide
    have key : ∃ t : Finset (Fin 7), (∃ m, MinimalityExtra.IsOuterNormal x t m) ∧ (6 : Fin 7) ∉ t ∧ (∀ n, n ≠ a → B n ∈ t) ∧ B a ∉ t ∧ A a ∈ t ∧ ∀ l, l ≠ a → A l ∉ t := by
      clear hab hbc hac
      fin_cases a
      · exact ⟨{1, 2, 3}, hf _ (by simp), by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨{0, 2, 4}, hf _ (by simp), by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨{0, 1, 5}, hf _ (by simp), by decide, by decide, by decide, by decide, by decide⟩
    obtain ⟨t, ⟨m, hm⟩, h6, hB, hBa, hAa, hA⟩ := key
    obtain ⟨on, off⟩ := face t m hm (A a) hAa
    have h0 := off 6 h6
    rw [x6, inner_zero_right] at h0
    obtain ⟨H, hH⟩ : ∃ H, H = ⟪m, x (A a)⟫ := ⟨_, rfl⟩
    rw [← hH] at on off h0
    have pb : ⟪m, p b⟫ = H := xB b ▸ on _ (hB b hab.symm)
    have pc : ⟪m, p c⟫ = H := xB c ▸ on _ (hB c hac.symm)
    have pa : ⟪m, p a⟫ < H := xB a ▸ off _ hBa
    have ea := hH
    rw [val, sum3 _ hab hbc hac, pb, pc] at ea
    have haa := pos a a
    have Ha : q a a * (H - ⟪m, p a⟫) = height q a * H := by
      rw [height_eq q a hab hbc hac]; linear_combination ea
    have up : 0 < height q a := pos_of_mul_pos_left (Ha ▸ mul_pos haa (sub_pos.2 pa)) h0.le
    refine ⟨up, fun l hl => ?_⟩
    have el := off _ (hA l hl)
    rw [val, sum3 _ hab hbc hac, pb, pc] at el
    refine lt_of_mul_lt_mul_right (a := H) ?_ h0.le
    have h := mul_lt_mul_of_pos_left el haa
    have e : q a a * (q l a * ⟪m, p a⟫ + q l b * H + q l c * H) = q a a * H + q a a * height q l * H - height q a * q l a * H := by
      rw [height_eq q l hab hbc hac]; linear_combination (-q l a) * Ha
    linarith
  refine ⟨pos, fun a => (low a).1, fun a => (low a).2, fun a => ?_⟩
  obtain ⟨b, c, hab, hbc, hac⟩ : ∃ b c : Fin 3, a ≠ b ∧ b ≠ c ∧ a ≠ c := by revert a; decide
  have key : ∃ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), (∃ m, MinimalityExtra.IsOuterNormal x t m) ∧ (6 : Fin 7) ∉ t ∧ B a ∈ t ∧ (∀ l, l ≠ a → A l ∈ t) ∧ A a ∉ t := by
    clear hab hbc hac
    fin_cases a
    · exact ⟨{0, 4, 5}, by simp, hf _ (by simp), by decide, by decide, by decide, by decide⟩
    · exact ⟨{1, 3, 5}, by simp, hf _ (by simp), by decide, by decide, by decide, by decide⟩
    · exact ⟨{2, 3, 4}, by simp, hf _ (by simp), by decide, by decide, by decide, by decide⟩
  obtain ⟨t, ht, ⟨m, hm⟩, h6, hBa, hA, hAa⟩ := key
  obtain ⟨on, off⟩ := face t m hm (B a) hBa
  have h0 := off 6 h6
  have sign : ∀ n, 0 < ⟪m, p n⟫ := fun n => by
    have h := hs t ht m hm (B n) (by fin_cases n <;> decide)
    rwa [x6, sub_zero, xB] at h
  rw [x6, inner_zero_right] at h0
  rw [xB] at on off h0
  obtain ⟨H, hH⟩ : ∃ H, H = ⟪m, p a⟫ := ⟨_, rfl⟩
  rw [← hH] at on off h0
  have row : ∀ l, ∑ n, (⟪m, p n⟫ / H) * q l n = ⟪m, x (A l)⟫ / H := fun l => by
    rw [val, sum_div]
    exact sum_congr rfl fun n _ => by ring
  refine ⟨fun n => ⟪m, p n⟫ / H, by simp only [← hH, div_self h0.ne'], fun n => div_pos (sign n) h0, fun l hl => ?_, ?_⟩
  · rw [row, on _ (hA l hl), div_self h0.ne']
  · rw [row]; exact (div_le_one h0).2 (off _ hAa).le

end TwoBumps

namespace MinimalityExtra

open TwoBumps

/-- `RightAngledSolidIsRupertByTwoBumpsOnATriangle` is true. -/
theorem rightAngledSolidIsRupertByTwoBumpsOnATriangle : RightAngledSolidIsRupertByTwoBumpsOnATriangle := by
  intro p q L π i j k hij hjk hik hL hp x hx hf hs hπ R v hR hv vj vk hi hj hk hi' hj' hk' hU hW t t0 t1
  obtain rfl : R = height q := funext hR
  have F := faces_of_type hx hf hs
  have c : ∀ l, (v ∘ π.symm) (π l) = v l := fun l => by simp
  refine isRupert_of_bumps (v := v) (π := π) hij hjk hik hL hp F hπ ⟨hv, vj, vk, hi, hj, hk⟩
    ⟨by simpa only [c] using hv, by simpa only [c] using vj, by simpa only [c] using vk, by simpa only [c] using hi', by simpa only [c] using hj', by simpa only [c] using hk'⟩ ?_ ?_ t0 t1
  · simp only [bary, c, neg_sub]; exact hU
  · simp only [bary, c, neg_sub]; exact hW

/-- `RightAngledSolidWithEqualLengthsIsRupertByTwoBumps` is true. -/
theorem rightAngledSolidWithEqualLengthsIsRupertByTwoBumps : RightAngledSolidWithEqualLengthsIsRupertByTwoBumps := by
  intro p q ℓ d hℓ hp x hx hf hs R hR hS hd hne t t0 t1
  obtain rfl : R = height q := funext hR
  have F := faces_of_type hx hf hs
  -- a view close to the axis at which the two heights differ
  let c : Fin 3 → ℝ := fun l => q l l / height q l
  have c0 : ∀ l, 0 < c l := fun l => div_pos (F.pos _ _) (F.up l)
  have c1 : ∀ l, c l < 1 := fun l => (div_lt_one (F.up l)).2 (hS l)
  obtain ⟨s0, s01, hs0⟩ : ∃ s0 : ℝ, s0 < 1 ∧ ∀ l, c l ≤ s0 ∧ 1 - 2 * c l ≤ s0 := by
    let f : Fin 3 → ℝ := fun l => max (c l) (1 - 2 * c l)
    obtain ⟨m, hm⟩ := Finite.exists_max f
    refine ⟨f m, max_lt (c1 m) (by linarith [c0 m]), fun l => ⟨(le_max_left _ _).trans (hm l), (le_max_right _ _).trans (hm l)⟩⟩
  obtain ⟨s, i, r, ss0, s1, hD⟩ : ∃ (s : ℝ) (i r : Fin 3), s0 < s ∧ s < 1 ∧ s * height q r - q r r < s * height q i - q i i := by
    obtain ⟨a, b, hab⟩ := hne
    obtain ⟨s, ss0, s1, h⟩ : ∃ s, s0 < s ∧ s < 1 ∧ s * height q a - q a a ≠ s * height q b - q b b := by
      by_contra! h
      have h1 := h ((s0 + 1) / 2) (by linarith) (by linarith)
      have h2 := h ((s0 + 3) / 4) (by linarith) (by linarith)
      have e : height q a = height q b := by
        have : (1 - s0) * (height q a - height q b) = 0 := by linear_combination 4 * h2 - 4 * h1
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by linarith))
      rcases hab with hab | hab
      · rw [e] at h1; exact hab (by linarith)
      · exact hab e
    rcases h.lt_or_gt with h | h
    exacts [⟨s, b, a, ss0, s1, h⟩, ⟨s, a, b, ss0, s1, h⟩]
  -- the larger number off the diagonal comes first
  have order : ∀ a : Fin 3, ∃ j k : Fin 3, a ≠ j ∧ j ≠ k ∧ a ≠ k ∧ q a j - q a k = d := by
    intro a
    have n : ∀ a : Fin 3, a ≠ a + 1 ∧ a + 1 ≠ a + 2 ∧ a ≠ a + 2 := by decide
    obtain ⟨h1, h2, h3⟩ := n a
    rcases abs_cases (q a (a + 1) - q a (a + 2)) with ⟨e, -⟩ | ⟨e, -⟩
    · exact ⟨a + 1, a + 2, h1, h2, h3, e.symm.trans (hd a)⟩
    · exact ⟨a + 2, a + 1, h3, h2.symm, h1, by linarith [hd a]⟩
  obtain ⟨j, k, hij, hjk, hik, ed⟩ := order i
  obtain ⟨j', k', hrj, hjk', hrk, ed'⟩ := order r
  obtain ⟨π, πi, πj, πk⟩ : ∃ π : Equiv.Perm (Fin 3), π i = r ∧ π j = j' ∧ π k = k' := by
    clear hD ed ed'
    revert i j k r j' k'; decide
  let v : Fin 3 → ℝ := fun m => if m = i then s else (1 - s) / 2
  have vi : v i = s := ite_eq_left rfl
  have vj : v j = (1 - s) / 2 := ite_eq_right hij.symm
  have vk : v k = (1 - s) / 2 := ite_eq_right hik.symm
  have big : ∀ a, q a a < height q a * s := fun a => by
    have h := (div_lt_iff₀ (F.up a)).1 ((hs0 a).1.trans_lt ss0)
    linarith
  have small : ∀ a, height q a * ((1 - s) / 2) < q a a := fun a => by
    have h : (1 - s) / 2 < q a a / height q a := by
      have := (hs0 a).2
      show (1 - s) / 2 < c a
      linarith
    have := (lt_div_iff₀ (F.up a)).1 h
    linarith
  have d1 : d < 1 := by
    obtain ⟨α, aj, a0, a1, -⟩ := F.high j
    have h := a1 i hij
    rw [sum3 _ hij hjk hik, aj, one_mul] at h
    have h1 := mul_pos (a0 i) (F.pos i i)
    have h2 := mul_pos (a0 k) (F.pos i k)
    have h3 := F.pos i k
    linarith
  have d0 : 0 ≤ d := (hd 0) ▸ abs_nonneg _
  have Ei := height_eq q i hij hjk hik
  have Er := height_eq q r hrj hjk' hrk
  have v2 : 0 < (1 - s) / 2 := by linarith
  refine rightAngledSolidIsRupertByTwoBumpsOnATriangle p q (fun _ => ℓ) π i j k hij hjk hik (fun _ => hℓ) hp x hx hf hs (fun _ => rfl) (height q) v (fun _ => rfl)
    (by rw [vi, vj, vk]; ring) (vj ▸ v2) (vk ▸ v2) (vi ▸ big i) (vj ▸ small j) (vk ▸ small k)
    (πi ▸ vi ▸ big r) (πj ▸ vj ▸ small j') (πk ▸ vk ▸ small k') ?_ ?_ t t0 t1
  all_goals
    rw [πi]
    try rw [πj]
    try rw [πk]
    rw [vi]
    try rw [vj]
    try rw [vk]
  · have eU : q i j - height q i * ((1 - s) / 2) = (1 + d + (height q i * s - q i i)) / 2 := by linear_combination ed / 2 - Ei / 2
    have eU' : q r j' - height q r * ((1 - s) / 2) = (1 + d + (height q r * s - q r r)) / 2 := by linear_combination ed' / 2 - Er / 2
    rw [eU, eU']
    nlinarith [mul_lt_mul_of_pos_left hD (by linarith : 0 < 1 + d)]
  · have eW : q i k - height q i * ((1 - s) / 2) = (1 - d + (height q i * s - q i i)) / 2 := by linear_combination -ed / 2 - Ei / 2
    have eW' : q r k' - height q r * ((1 - s) / 2) = (1 - d + (height q r * s - q r r)) / 2 := by linear_combination -ed' / 2 - Er / 2
    rw [eW, eW']
    nlinarith [mul_lt_mul_of_pos_left hD (by linarith : 0 < 1 - d)]

/-- If every row has one number `z` on the diagonal and the same number `y` elsewhere, then the two bumps of the theorem are equal, so the first inequality fails for every view. -/
example (q : Fin 3 → Fin 3 → ℝ) (z y : ℝ) (hq : ∀ a b, q a b = if a = b then z else y) (π : Equiv.Perm (Fin 3)) (i j : Fin 3) (v : Fin 3 → ℝ) (R : Fin 3 → ℝ) (hR : ∀ a, R a = q a 0 + q a 1 + q a 2 - 1) :
    ¬ (q i j - R i * v j) * (R (π i) * v i - q (π i) (π i)) < (q (π i) (π j) - R (π i) * v j) * (R i * v i - q i i) := by
  have e : ∀ a b, q (π a) (π b) = q a b := fun a b => by simp only [hq, π.injective.eq_iff]
  have eR : ∀ a, R a = z + 2 * y - 1 := fun a => by
    rw [hR, hq, hq, hq]; fin_cases a <;> simp <;> ring
  rw [eR, eR, e, e]
  exact lt_irrefl _

end MinimalityExtra

namespace TwoBumps.Example

/-- The three vertices on the axes. -/
noncomputable def p (l : Fin 3) : ℝ³ := EuclideanSpace.single l 1
/-- Cyclic coordinates except for the first number on the diagonal: in every row the two numbers off the diagonal differ by 1/20. -/
noncomputable def q : Fin 3 → Fin 3 → ℝ := ![![31 / 100, 4 / 5, 3 / 4], ![3 / 4, 3 / 10, 4 / 5], ![4 / 5, 3 / 4, 3 / 10]]
/-- The seven points. -/
noncomputable def x : Fin 7 → ℝ³ := ![p 0, p 1, p 2, ∑ m, q 0 m • p m, ∑ m, q 1 m • p m, ∑ m, q 2 m • p m, 0]
/-- The coordinates of the seven points. -/
noncomputable def co : Fin 7 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], q 0, q 1, q 2, ![0, 0, 0]]

theorem hp (a b : Fin 3) : ⟪p a, p b⟫ = if a = b then (1 : ℝ) ^ 2 else 0 := by
  simp [p, EuclideanSpace.inner_single_left, PiLp.single_apply]

theorem normal_x (n : Fin 3 → ℝ) (r : Fin 7) : ⟪WithLp.toLp 2 n, x r⟫ = n 0 * co r 0 + n 1 * co r 1 + n 2 * co r 2 := by
  have h : ∀ l, ⟪WithLp.toLp 2 n, p l⟫ = n l := fun l => by simp [p, EuclideanSpace.inner_single_right]
  fin_cases r <;> simp [x, co, h, inner_add_right, real_inner_smul_right, Fin.sum_univ_three] <;> ring

theorem faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, MinimalityExtra.IsOuterNormal x t m := by
  have check : ∀ (t : Finset (Fin 7)) (n : Fin 3 → ℝ) (H : ℝ), (∀ r ∈ t, n 0 * co r 0 + n 1 * co r 1 + n 2 * co r 2 = H) → (∀ r ∉ t, n 0 * co r 0 + n 1 * co r 1 + n 2 * co r 2 < H) →
      ∃ m, MinimalityExtra.IsOuterNormal x t m := fun t n H on off =>
    ⟨WithLp.toLp 2 n, fun a ha b => by
      simp only [normal_x]
      exact ⟨fun hb => (on b hb).trans (on a ha).symm, fun hb => (off b hb).trans_eq (on a ha).symm⟩⟩
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine check _ ![-1, 0, 0] 0 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q]
  · refine check _ ![0, -1, 0] 0 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q]
  · refine check _ ![0, 0, -1] 0 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q]
  · refine check _ ![-55 / 31, 1, 1] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![1, -11 / 6, 1] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![1, 1, -11 / 6] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![1, 1 / 6, 1 / 4] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![85 / 338, 1, 55 / 338] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![85 / 507, 251 / 1014, 1] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num

theorem signs : ∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, MinimalityExtra.IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫ := by
  intro t ht m hm i hi
  have x6 : x 6 = 0 := rfl
  have xA : ∀ l : Fin 3, ⟪m, ∑ n, q l n • p n⟫ = q l 0 * ⟪m, x 0⟫ + q l 1 * ⟪m, x 1⟫ + q l 2 * ⟪m, x 2⟫ := fun l => by
    simp only [Fin.sum_univ_three, inner_add_right, real_inner_smul_right]
    rfl
  have x3 : ⟪m, x 3⟫ = _ := xA 0
  have x4 : ⟪m, x 4⟫ = _ := xA 1
  have x5 : ⟪m, x 5⟫ = _ := xA 2
  simp only [q, Matrix.cons_val] at x3 x4 x5
  rw [x6, sub_zero]
  simp only [mem_insert, mem_singleton] at ht hi
  rcases ht with rfl | rfl | rfl
  · have h4 := (hm 0 (by decide) 4).1 (by decide)
    have h5 := (hm 0 (by decide) 5).1 (by decide)
    have h6 := (hm 0 (by decide) 6).2 (by decide)
    rw [x6, inner_zero_right] at h6
    rcases hi with rfl | rfl | rfl <;> linarith
  · have h3 := (hm 1 (by decide) 3).1 (by decide)
    have h5 := (hm 1 (by decide) 5).1 (by decide)
    have h6 := (hm 1 (by decide) 6).2 (by decide)
    rw [x6, inner_zero_right] at h6
    rcases hi with rfl | rfl | rfl <;> linarith
  · have h3 := (hm 2 (by decide) 3).1 (by decide)
    have h4 := (hm 2 (by decide) 4).1 (by decide)
    have h6 := (hm 2 (by decide) 6).2 (by decide)
    rw [x6, inner_zero_right] at h6
    rcases hi with rfl | rfl | rfl <;> linarith

/-- The hypotheses of the theorems can hold: the lengths are 1, the tip is the origin, and the rows of `q` are `(31, 80, 75)`, `(75, 30, 80)`, `(80, 75, 30)`, divided by 100. -/
theorem isRupert : IsRupert ({∑ l : Fin 3, (0 : ℝ) • p l, p 0, p 1, p 2} ∪ univ.image fun l => ∑ m, q l m • p m) := by
  refine MinimalityExtra.rightAngledSolidWithEqualLengthsIsRupertByTwoBumps p q 1 (1 / 20) one_pos hp x rfl faces signs _ (fun _ => rfl) (fun a => ?_) (fun a => ?_)
    ⟨0, 1, .inl (by norm_num [q])⟩ (fun _ => 0) (fun _ => le_rfl) (by simp)
  · fin_cases a <;> norm_num [q]
  · have e : (2 : Fin 3) + 1 = 0 ∧ (2 : Fin 3) + 2 = 1 ∧ (1 : Fin 3) + 2 = 0 ∧ (1 : Fin 3) + 1 = 2 := by decide
    fin_cases a <;> simp [q, e] <;> norm_num [abs_of_pos]

end TwoBumps.Example
