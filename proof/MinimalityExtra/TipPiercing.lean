module

public import MinimalityExtra.UnimodalOutline
public import MinimalityExtra.TriangularShadow
public import Minimality.CornerFrame

/-!
# The tip and the piercing points

The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`. The tip is `x 6`, and `x 3`, `x 4`, `x 5` are opposite to `x 0`, `x 1`, `x 2`. The coordinates of `x 3`, `x 4`, `x 5` are taken from the tip,
in the basis `x 0 - x 6`, `x 1 - x 6`, `x 2 - x 6`.

- `Side`, `rim4`, `rim5`: a closed path of edges between visible and hidden faces is the outline of a view. If it is unimodal, then the solid is locally Rupert.
- `Cap`, `Solid`: the six faces around the tip, and the nine faces that are used, with normalized outer normals. The face `x 3`, `x 4`, `x 5` is not needed.
- `Cap.triangle`: a view between the three edges at the tip whose shadow is the triangle `x 0`, `x 1`, `x 2`.
- `Solid.tip_view`: views next to an edge at the tip. There is no acute angle at the tip.
- `Solid.quad`, `Solid.pentagon`, `Solid.pair`: views next to the altitude from the tip in the face `x 0`, `x 1`, `x 6`.
- `Solid.ratio`, `angle_le`: the angles at the tip are at most 120 degrees.
- `Solid.doubled`: the view along the line from `x 2` to `x 4`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.TipPiercing

/-! ## Determinants -/

theorem det_eq (a b c : ℝ³) : MinimalityExtra.det3 a b c = Minimality.det3 a b c := by
  simp only [det3, Minimality.det3_expand]

/-- The product of two determinants is a Gram determinant. -/
theorem gram (a b c p q r : ℝ³) : det3 a b c * det3 p q r = ⟪a, p⟫ * (⟪b, q⟫ * ⟪c, r⟫ - ⟪b, r⟫ * ⟪c, q⟫) - ⟪a, q⟫ * (⟪b, p⟫ * ⟪c, r⟫ - ⟪b, r⟫ * ⟪c, p⟫) +
    ⟪a, r⟫ * (⟪b, p⟫ * ⟪c, q⟫ - ⟪b, q⟫ * ⟪c, p⟫) := by
  simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- The sign of the determinant of two normals and their common edge. -/
theorem orient {F G e p q : ℝ³} (h1 : ⟪F, e⟫ = 0) (h2 : ⟪G, e⟫ = 0) (h : 0 < (⟪F, p⟫ * ⟪G, q⟫ - ⟪F, q⟫ * ⟪G, p⟫) * det3 p q e) : 0 < det3 F G e := by
  have he : e ≠ 0 := by rintro rfl; simp [det3] at h
  have h3 : 0 < ⟪e, e⟫ := real_inner_self_pos.2 he
  have h4 := gram F G e p q e
  rw [h1, h2] at h4
  have h5 : 0 < det3 F G e * det3 p q e ^ 2 := by
    have := mul_pos h3 h
    linarith [congrArg (· * det3 p q e) h4]
  exact pos_of_mul_pos_left h5 (sq_nonneg _)

theorem det_comb (p q r : ℝ³) (a b c : ℝ) : det3 q r (a • p + b • q + c • r) = a * det3 p q r ∧ det3 r p (a • p + b • q + c • r) = b * det3 p q r ∧
    det3 p q (a • p + b • q + c • r) = c * det3 p q r := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-! ## Other tips -/

/-- `w` is a convex combination of the seven points in which the tip `x 6` has a positive coefficient. -/
def NearTip (x : Fin 7 → ℝ³) (w : ℝ³) : Prop := ∃ c : Fin 7 → ℝ, (∀ i, 0 ≤ c i) ∧ 0 < c 6 ∧ ∑ i, c i = 1 ∧ w = ∑ i, c i • x i

/-- `V` contains the points `x (l i)`, and each other point of `V` is one of the seven points or, if the tip is not among the `x (l i)`, a point as in `NearTip`. So a closed path `l` that is the outline of the seven points is also the outline of `V`. -/
def HasPath {ι : Type*} (x : Fin 7 → ℝ³) (l : ι → Fin 7) (V : Finset ℝ³) : Prop :=
  (∀ i, x (l i) ∈ V) ∧ ∀ w ∈ V, (∃ i, w = x i) ∨ (∀ i, l i ≠ 6) ∧ NearTip x w

/-- `V` contains `x 0`, ..., `x 5`, and the other points of `V` are as in `NearTip`. -/
structure NewTip (x : Fin 7 → ℝ³) (V : Finset ℝ³) : Prop where
  mem : ∀ i, i ≠ 6 → x i ∈ V
  sub : ∀ w ∈ V, (∃ i, w = x i) ∨ NearTip x w

/-- The solid is locally Rupert, and this does not depend on the tip: The tip can be replaced by any points as in `NearTip`. -/
def Opens (x : Fin 7 → ℝ³) : Prop := ∀ V, NewTip x V → IsLocallyRupert V

theorem HasPath.image {ι : Type*} (x : Fin 7 → ℝ³) (l : ι → Fin 7) : HasPath x l (Finset.univ.image x) :=
  ⟨fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ _), fun _ h => .inl ((Finset.mem_image.1 h).imp fun _ h => h.2.symm)⟩

theorem NewTip.path {ι : Type*} {x : Fin 7 → ℝ³} {V : Finset ℝ³} (h : NewTip x V) {l : ι → Fin 7} (hl : ∀ i, l i ≠ 6) : HasPath x l V :=
  ⟨fun i => h.mem _ (hl i), fun w hw => (h.sub w hw).imp_right fun k => ⟨hl, k⟩⟩

theorem Opens.self {x : Fin 7 → ℝ³} (h : Opens x) : IsLocallyRupert (Finset.univ.image x) :=
  h _ ⟨fun _ _ => Finset.mem_image_of_mem _ (Finset.mem_univ _), fun w hw => ((HasPath.image x id).2 w hw).imp_right And.right⟩

theorem not_opens {x : Fin 7 → ℝ³} (h : ¬ IsLocallyRupert (Finset.univ.image x)) : ¬ Opens x := fun k => h k.self

theorem inner_sum_sub {x : Fin 7 → ℝ³} {c : Fin 7 → ℝ} (h : ∑ i, c i = 1) (m p : ℝ³) : ⟪m, ∑ i, c i • x i - p⟫ = ∑ i, c i * ⟪m, x i - p⟫ := by
  simp only [inner_sub_right, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h, one_mul, inner_sum, real_inner_smul_right]

/-- A face plane of the solid is also a supporting plane at the new points, and they are in it only if the tip is. -/
theorem NearTip.inner_le {x : Fin 7 → ℝ³} {w : ℝ³} (h : NearTip x w) {m p : ℝ³} (hm : ∀ i, ⟪m, x i - p⟫ ≤ 0) : ⟪m, w - p⟫ ≤ 0 ∧ (⟪m, w - p⟫ = 0 → ⟪m, x 6 - p⟫ = 0) := by
  obtain ⟨c, c0, c6, hc, rfl⟩ := h
  rw [inner_sum_sub hc]
  have k : ∀ i ∈ Finset.univ, c i * ⟪m, x i - p⟫ ≤ 0 := fun i _ => mul_nonpos_of_nonneg_of_nonpos (c0 i) (hm i)
  exact ⟨Finset.sum_nonpos k, fun h => (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonpos k).1 h 6 (Finset.mem_univ _))).resolve_left c6.ne'⟩

/-- A side of the shadow that does not end at the tip is also a side for the new points. -/
theorem NewTip.left {x : Fin 7 → ℝ³} {V : Finset ℝ³} (hV : NewTip x V) {i j : Fin 7} (hi : i ≠ 6) (hj : j ≠ 6) {u v : ℝ³}
    (h : ∀ k, k ≠ i → k ≠ j → 0 < det3 (x j - x i) (x k - x i) u ∨ det3 (x j - x i) (x k - x i) u = 0 ∧ 0 < det3 (x j - x i) (x k - x i) v) :
    ∀ w ∈ V, w ≠ x i → w ≠ x j → 0 < det3 (x j - x i) (w - x i) u ∨ det3 (x j - x i) (w - x i) u = 0 ∧ 0 < det3 (x j - x i) (w - x i) v := by
  intro w hw w1 w2
  rcases hV.sub w hw with ⟨k, rfl⟩ | ⟨c, c0, c6, hc, rfl⟩
  · exact h k (fun e => w1 (e ▸ rfl)) fun e => w2 (e ▸ rfl)
  have e : ∀ a y z : ℝ³, det3 a z y = ⟪cross y a, z⟫ := fun a y z => by
    simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have z : ∀ y : ℝ³, det3 (x j - x i) (x i - x i) y = 0 ∧ det3 (x j - x i) (x j - x i) y = 0 := fun y => by
    constructor <;> simp only [det3, PiLp.sub_apply] <;> ring
  have s : ∀ y : ℝ³, det3 (x j - x i) (∑ i, c i • x i - x i) y = ∑ k, c k * det3 (x j - x i) (x k - x i) y := fun y => by
    simp only [e]; exact inner_sum_sub hc _ _
  have n : ∀ k, 0 ≤ det3 (x j - x i) (x k - x i) u := fun k => by
    by_cases h1 : k = i
    · rw [h1, (z u).1]
    by_cases h2 : k = j
    · rw [h2, (z u).2]
    exact (h k h1 h2).elim le_of_lt fun h => h.1.ge
  have p : ∀ k ∈ Finset.univ, 0 ≤ c k * det3 (x j - x i) (x k - x i) u := fun k _ => mul_nonneg (c0 k) (n k)
  rw [s, s]
  rcases (Finset.sum_nonneg p).lt_or_eq with h0 | h0
  · exact .inl h0
  refine .inr ⟨h0.symm, ?_⟩
  have zero : ∀ k, c k = 0 ∨ det3 (x j - x i) (x k - x i) u = 0 := fun k => mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg p).1 h0.symm k (Finset.mem_univ _))
  refine Finset.sum_pos' (fun k _ => ?_) ⟨6, Finset.mem_univ _, mul_pos c6 ?_⟩
  · rcases zero k with h1 | h1
    · rw [h1, zero_mul]
    by_cases h2 : k = i
    · rw [h2, (z v).1, mul_zero]
    by_cases h3 : k = j
    · rw [h3, (z v).2, mul_zero]
    exact mul_nonneg (c0 k) ((h k h2 h3).resolve_left h1.not_gt).2.le
  · exact ((h 6 hi.symm hj.symm).resolve_left ((zero 6).resolve_left c6.ne').not_gt).2

theorem NearTip.map {x : Fin 7 → ℝ³} {w : ℝ³} (h : NearTip x w) (s : ℝ) (a : ℝ³) : NearTip (fun i => a + s • x i) (a + s • w) := by
  obtain ⟨c, c0, c6, hc, rfl⟩ := h
  refine ⟨c, c0, c6, hc, ?_⟩
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hc, one_smul, Finset.smul_sum]
  exact congrArg (a + ·) (Finset.sum_congr rfl fun i _ => smul_comm _ _ _)

theorem Opens.of_neg {x : Fin 7 → ℝ³} (h : Opens fun i => -x i) : Opens x := by
  classical
  intro V hV
  refine Minimality.Frame.isLocallyRupert_neg _ (h _ ⟨fun i hi => Finset.mem_image_of_mem _ (hV.mem i hi), fun w hw => ?_⟩)
  obtain ⟨w, hv, rfl⟩ := Finset.mem_image.1 hw
  refine (hV.sub w hv).imp (fun ⟨i, h⟩ => ⟨i, by rw [h]⟩) fun h => ?_
  simpa using h.map (-1) 0

theorem Opens.add {x : Fin 7 → ℝ³} (h : Opens x) (a : ℝ³) : Opens fun i => a + x i := by
  classical
  intro V hV
  have := isLocallyRupert_image_add a (V.image fun w => -a + w) (h _ ⟨fun i hi => Finset.mem_image.2 ⟨_, hV.mem i hi, neg_add_cancel_left _ _⟩, fun w hw => ?_⟩)
  · rw [Finset.image_image] at this
    convert this
    exact (Finset.image_id.symm.trans (congrArg (Finset.image · V) (funext fun w => (add_neg_cancel_left a w).symm)))
  obtain ⟨w, hv, rfl⟩ := Finset.mem_image.1 hw
  refine (hV.sub w hv).imp (fun ⟨i, h⟩ => ⟨i, by rw [h, neg_add_cancel_left]⟩) fun h => ?_
  simpa using h.map 1 (-a)

theorem Opens.comp {x : Fin 7 → ℝ³} (e : Equiv.Perm (Fin 7)) (e6 : e 6 = 6) (h : Opens (x ∘ e)) : Opens x := fun V hV => by
  refine h V ⟨fun i hi => hV.mem _ fun k => hi (e.injective (k.trans e6.symm)), fun w hw => (hV.sub w hw).imp (fun ⟨i, h⟩ => ⟨e.symm i, by simp [h]⟩) ?_⟩
  rintro ⟨c, c0, c6, hc, rfl⟩
  exact ⟨c ∘ e, fun i => c0 _, by simpa [e6] using c6, (Equiv.sum_comp e c).trans hc, (Equiv.sum_comp e fun i => c i • x i).symm⟩

/-- **All solids between the six points and the seven points.** If `Opens x`, then every set of points of the solid that contains `x 0`, ..., `x 5` is locally Rupert. -/
theorem Opens.between {x : Fin 7 → ℝ³} (h : Opens x) {V : Finset ℝ³} (h1 : ∀ i, i ≠ 6 → x i ∈ V) (h2 : (V : Set ℝ³) ⊆ convexHull ℝ (Set.range x)) : IsLocallyRupert V := by
  classical
  have h3 : convexHull ℝ (Set.range x) ⊆ {w | ∃ c : Fin 7 → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧ w = ∑ i, c i • x i} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, fun j => by by_cases k : j = i <;> simp [k], by simp, by simp [Pi.single_apply]⟩
    · rintro _ ⟨c, c0, hc, rfl⟩ _ ⟨d, d0, hd, rfl⟩ a b a0 b0 hab
      refine ⟨fun i => a * c i + b * d i, fun i => add_nonneg (mul_nonneg a0 (c0 i)) (mul_nonneg b0 (d0 i)), ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc, hd, mul_one, mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  -- the points of the hull of `x 0`, ..., `x 5` are not needed
  have k := h (V.filter fun w => (∃ i, w = x i) ∨ NearTip x w) ⟨fun i hi => Finset.mem_filter.2 ⟨h1 i hi, .inl ⟨i, rfl⟩⟩, fun w hw => (Finset.mem_filter.1 hw).2⟩
  have e : convexHull ℝ ((V.filter fun w => (∃ i, w = x i) ∨ NearTip x w : Finset ℝ³) : Set ℝ³) = convexHull ℝ (V : Set ℝ³) := by
    refine (convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _))).antisymm (convexHull_min (fun w hw => ?_) (convex_convexHull ℝ _))
    obtain ⟨c, c0, hc, rfl⟩ := h3 (h2 hw)
    rcases (c0 6).lt_or_eq with c6 | c6
    · exact subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hw, .inr ⟨c, c0, c6, hc, rfl⟩⟩))
    · have : ∑ i, c i • x i = ∑ i, c i • (if i = 6 then x 0 else x i) := Finset.sum_congr rfl fun i _ => by
        by_cases k : i = 6
        · rw [k, ← c6, zero_smul, zero_smul]
        · simp only [k, ite_false]
      rw [this]
      refine (convex_convexHull ℝ _).sum_mem (fun i _ => c0 i) hc fun i _ => subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_filter.2 ?_))
      by_cases k : i = 6
      · simp only [k, ite_true]; exact ⟨h1 0 (by decide), .inl ⟨0, rfl⟩⟩
      · simp only [k, ite_false]; exact ⟨h1 i k, .inl ⟨i, rfl⟩⟩
  unfold IsLocallyRupert at k ⊢
  rwa [e] at k

/-- The solid itself is one of these sets. -/
theorem image_between (x : Fin 7 → ℝ³) : (∀ i, i ≠ 6 → x i ∈ Finset.univ.image x) ∧ ((Finset.univ.image x : Finset ℝ³) : Set ℝ³) ⊆ convexHull ℝ (Set.range x) :=
  ⟨fun _ _ => Finset.mem_image_of_mem _ (Finset.mem_univ _), by simpa using subset_convexHull ℝ (Set.range x)⟩

/-! ## The outline -/

/-- The edge from `x m` to `x n` is between a face that is visible along `u` (after a small tilt toward `v`) and a hidden face. -/
def Side (x : Fin 7 → ℝ³) (u v : ℝ³) (m n : Fin 7) : Prop :=
  ∃ (F G : ℝ³) (S S' : Finset (Fin 7)), IsOuterNormal x S F ∧ IsOuterNormal x S' G ∧ S ∩ S' = {m, n} ∧ 0 < det3 F G (x n - x m) ∧
    (0 < ⟪F, u⟫ ∨ ⟪F, u⟫ = 0 ∧ 0 < ⟪F, v⟫) ∧ (⟪G, u⟫ < 0 ∨ ⟪G, u⟫ = 0 ∧ ⟪G, v⟫ < 0)

theorem inner_eq {x : Fin 7 → ℝ³} {s : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x s m) {i j : Fin 7} (hi : i ∈ s) (hj : j ∈ s) : ⟪m, x j - x i⟫ = 0 := by
  rw [inner_sub_right, (h i hi j).1 hj, sub_self]

theorem inner_lt {x : Fin 7 → ℝ³} {s : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x s m) {i j : Fin 7} (hi : i ∈ s) (hj : j ∉ s) : ⟪m, x j - x i⟫ < 0 := by
  rw [inner_sub_right]; exact sub_neg.2 ((h i hi j).2 hj)

theorem inner_le {x : Fin 7 → ℝ³} {s : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x s m) {i : Fin 7} (hi : i ∈ s) (j : Fin 7) : ⟪m, x j - x i⟫ ≤ 0 := by
  by_cases hj : j ∈ s
  · exact (inner_eq h hi hj).le
  · exact (inner_lt h hi hj).le

theorem rim_of {x : Fin 7 → ℝ³} {V : Finset ℝ³} {u v : ℝ³} (hx : Function.Injective x) (hu : u ≠ 0) (k : ℕ) (hk : 4 ≤ k) (l : ZMod k → Fin 7) (hl : Function.Injective l) (hV : HasPath x l V) (hs : ∀ i, Side x u v (l i) (l (i + 1)))
    (hp : ∀ i j, j ≠ i → j ≠ i + 1 → i ≠ j + 1 → ⟪x (l (i - 1)), u⟫ ≤ ⟪x (l i), u⟫ → ⟪x (l (i + 1)), u⟫ ≤ ⟪x (l i), u⟫ →
      ⟪x (l (j - 1)), u⟫ ≤ ⟪x (l j), u⟫ → ⟪x (l (j + 1)), u⟫ ≤ ⟪x (l j), u⟫ → False) : IsLocallyRupert V := by
  choose F G S S' hF hG hS hd hFv hGv using hs
  have m1 : ∀ i, l i ∈ S i ∧ l i ∈ S' i := fun i => Finset.mem_inter.1 (by rw [hS]; simp)
  have m2 : ∀ i, l (i + 1) ∈ S i ∧ l (i + 1) ∈ S' i := fun i => Finset.mem_inter.1 (by rw [hS]; simp)
  refine unimodalOutlineNextToAViewIsLocallyRupert _ u v k (fun i => x (l i)) F G hu hk (hx.comp hl)
    (fun i => ⟨hV.1 i, inner_eq (hF i) (m1 i).1 (m2 i).1, inner_eq (hG i) (m1 i).2 (m2 i).2, hd i⟩) ?_ hFv hGv hp
  intro i w hw
  rcases hV.2 w hw with ⟨j, rfl⟩ | ⟨h6, hw⟩
  swap
  · have a := hw.inner_le (inner_le (hF i) (m1 i).1)
    have b := hw.inner_le (inner_le (hG i) (m1 i).2)
    refine ⟨a.1, b.1, fun e1 e2 => ?_⟩
    have h1 : 6 ∈ S i := by by_contra h; exact (inner_lt (hF i) (m1 i).1 h).ne (a.2 e1)
    have h2 : 6 ∈ S' i := by by_contra h; exact (inner_lt (hG i) (m1 i).2 h).ne (b.2 e2)
    have h3 : 6 ∈ S i ∩ S' i := Finset.mem_inter.2 ⟨h1, h2⟩
    rw [hS] at h3
    rcases Finset.mem_insert.1 h3 with h | h
    · exact absurd h.symm (h6 i)
    · exact absurd (Finset.mem_singleton.1 h).symm (h6 (i + 1))
  refine ⟨inner_le (hF i) (m1 i).1 j, inner_le (hG i) (m1 i).2 j, fun e1 e2 => ?_⟩
  have h1 : j ∈ S i := by by_contra h; exact (inner_lt (hF i) (m1 i).1 h).ne e1
  have h2 : j ∈ S' i := by by_contra h; exact (inner_lt (hG i) (m1 i).2 h).ne e2
  have h3 : j ∈ S i ∩ S' i := Finset.mem_inter.2 ⟨h1, h2⟩
  rw [hS] at h3
  rcases Finset.mem_insert.1 h3 with h | h
  · exact .inl (by rw [h])
  · exact .inr (by rw [Finset.mem_singleton.1 h])

theorem rim {x : Fin 7 → ℝ³} {u v : ℝ³} (hx : Function.Injective x) (hu : u ≠ 0) (k : ℕ) (hk : 4 ≤ k) (l : ZMod k → Fin 7) (hl : Function.Injective l) (hs : ∀ i, Side x u v (l i) (l (i + 1)))
    (hp : ∀ i j, j ≠ i → j ≠ i + 1 → i ≠ j + 1 → ⟪x (l (i - 1)), u⟫ ≤ ⟪x (l i), u⟫ → ⟪x (l (i + 1)), u⟫ ≤ ⟪x (l i), u⟫ →
      ⟪x (l (j - 1)), u⟫ ≤ ⟪x (l j), u⟫ → ⟪x (l (j + 1)), u⟫ ≤ ⟪x (l j), u⟫ → False) : IsLocallyRupert (Finset.univ.image x) :=
  rim_of hx hu k hk l hl (.image x l) hs hp

theorem heights {x : Fin 7 → ℝ³} {u : ℝ³} (m n : Fin 7) : ⟪x m, u⟫ ≤ ⟪x n, u⟫ ↔ ⟪x m - x 6, u⟫ ≤ ⟪x n - x 6, u⟫ := by
  rw [inner_sub_left, inner_sub_left, sub_le_sub_iff_right]

theorem rim4_of {x : Fin 7 → ℝ³} {V : Finset ℝ³} {u v : ℝ³} (hx : Function.Injective x) (hu : u ≠ 0) (a b c d : Fin 7) (hn : Function.Injective ![a, b, c, d]) (hV : HasPath x ![a, b, c, d] V)
    (h1 : Side x u v a b) (h2 : Side x u v b c) (h3 : Side x u v c d) (h4 : Side x u v d a)
    (p1 : ⟪x b - x 6, u⟫ ≤ ⟪x a - x 6, u⟫ → ⟪x d - x 6, u⟫ ≤ ⟪x a - x 6, u⟫ → ⟪x b - x 6, u⟫ ≤ ⟪x c - x 6, u⟫ → ⟪x d - x 6, u⟫ ≤ ⟪x c - x 6, u⟫ → False)
    (p2 : ⟪x a - x 6, u⟫ ≤ ⟪x b - x 6, u⟫ → ⟪x c - x 6, u⟫ ≤ ⟪x b - x 6, u⟫ → ⟪x a - x 6, u⟫ ≤ ⟪x d - x 6, u⟫ → ⟪x c - x 6, u⟫ ≤ ⟪x d - x 6, u⟫ → False) :
    IsLocallyRupert V := by
  simp only [← heights] at p1 p2
  refine rim_of (v := v) hx hu 4 le_rfl (![a, b, c, d] : Fin 4 → Fin 7) hn hV ?_ ?_
  · intro i; fin_cases i
    exacts [h1, h2, h3, h4]
  · intro i j e1 e2 e3
    fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl e1
    | exact absurd rfl e2
    | exact absurd rfl e3
    | exact fun k1 k2 k3 k4 => p1 k2 k1 k3 k4
    | exact fun k1 k2 k3 k4 => p1 k4 k3 k1 k2
    | exact fun k1 k2 k3 k4 => p2 k1 k2 k4 k3
    | exact fun k1 k2 k3 k4 => p2 k3 k4 k2 k1

theorem rim4 {x : Fin 7 → ℝ³} {u v : ℝ³} (hx : Function.Injective x) (hu : u ≠ 0) (a b c d : Fin 7) (hn : Function.Injective ![a, b, c, d])
    (h1 : Side x u v a b) (h2 : Side x u v b c) (h3 : Side x u v c d) (h4 : Side x u v d a)
    (p1 : ⟪x b - x 6, u⟫ ≤ ⟪x a - x 6, u⟫ → ⟪x d - x 6, u⟫ ≤ ⟪x a - x 6, u⟫ → ⟪x b - x 6, u⟫ ≤ ⟪x c - x 6, u⟫ → ⟪x d - x 6, u⟫ ≤ ⟪x c - x 6, u⟫ → False)
    (p2 : ⟪x a - x 6, u⟫ ≤ ⟪x b - x 6, u⟫ → ⟪x c - x 6, u⟫ ≤ ⟪x b - x 6, u⟫ → ⟪x a - x 6, u⟫ ≤ ⟪x d - x 6, u⟫ → ⟪x c - x 6, u⟫ ≤ ⟪x d - x 6, u⟫ → False) :
    IsLocallyRupert (Finset.univ.image x) :=
  rim4_of hx hu a b c d hn (.image x _) h1 h2 h3 h4 p1 p2

theorem rim5_of {x : Fin 7 → ℝ³} {V : Finset ℝ³} {u v : ℝ³} (hx : Function.Injective x) (hu : u ≠ 0) (a b c d e : Fin 7) (hn : Function.Injective ![a, b, c, d, e]) (hV : HasPath x ![a, b, c, d, e] V)
    (h1 : Side x u v a b) (h2 : Side x u v b c) (h3 : Side x u v c d) (h4 : Side x u v d e) (h5 : Side x u v e a)
    (p1 : ⟪x b - x 6, u⟫ < ⟪x a - x 6, u⟫) (p2 : ⟪x c - x 6, u⟫ < ⟪x b - x 6, u⟫) (p3 : ⟪x d - x 6, u⟫ < ⟪x c - x 6, u⟫) :
    IsLocallyRupert V := by
  have q1 := lt_of_not_ge fun h => not_le.2 p1 ((heights _ _).1 h)
  have q2 := lt_of_not_ge fun h => not_le.2 p2 ((heights _ _).1 h)
  have q3 := lt_of_not_ge fun h => not_le.2 p3 ((heights _ _).1 h)
  refine rim_of (v := v) hx hu 5 (by norm_num) (![a, b, c, d, e] : Fin 5 → Fin 7) hn hV ?_ ?_
  · intro i; fin_cases i
    exacts [h1, h2, h3, h4, h5]
  · intro i j e1 e2 e3
    fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl e1
    | exact absurd rfl e2
    | exact absurd rfl e3
    | exact fun k1 k2 k3 k4 => not_le.2 q1 k1
    | exact fun k1 k2 k3 k4 => not_le.2 q1 k3
    | exact fun k1 k2 k3 k4 => not_le.2 q2 k1
    | exact fun k1 k2 k3 k4 => not_le.2 q2 k3
    | exact fun k1 k2 k3 k4 => not_le.2 q3 k1
    | exact fun k1 k2 k3 k4 => not_le.2 q3 k3

theorem rim5 {x : Fin 7 → ℝ³} {u v : ℝ³} (hx : Function.Injective x) (hu : u ≠ 0) (a b c d e : Fin 7) (hn : Function.Injective ![a, b, c, d, e])
    (h1 : Side x u v a b) (h2 : Side x u v b c) (h3 : Side x u v c d) (h4 : Side x u v d e) (h5 : Side x u v e a)
    (p1 : ⟪x b - x 6, u⟫ < ⟪x a - x 6, u⟫) (p2 : ⟪x c - x 6, u⟫ < ⟪x b - x 6, u⟫) (p3 : ⟪x d - x 6, u⟫ < ⟪x c - x 6, u⟫) :
    IsLocallyRupert (Finset.univ.image x) :=
  rim5_of hx hu a b c d e hn (.image x _) h1 h2 h3 h4 h5 p1 p2 p3

theorem rim5' {x : Fin 7 → ℝ³} {u v : ℝ³} (hx : Function.Injective x) (hu : u ≠ 0) (a b c d e : Fin 7) (hn : Function.Injective ![a, b, c, d, e])
    (h1 : Side x u v a b) (h2 : Side x u v b c) (h3 : Side x u v c d) (h4 : Side x u v d e) (h5 : Side x u v e a)
    (p1 : ⟪x a - x 6, u⟫ < ⟪x e - x 6, u⟫) (p2 : ⟪x b - x 6, u⟫ < ⟪x c - x 6, u⟫) (p3 : ⟪x c - x 6, u⟫ < ⟪x d - x 6, u⟫) :
    IsLocallyRupert (Finset.univ.image x) := by
  have q1 := lt_of_not_ge fun h => not_le.2 p1 ((heights _ _).1 h)
  have q2 := lt_of_not_ge fun h => not_le.2 p2 ((heights _ _).1 h)
  have q3 := lt_of_not_ge fun h => not_le.2 p3 ((heights _ _).1 h)
  refine rim (v := v) hx hu 5 (by norm_num) (![a, b, c, d, e] : Fin 5 → Fin 7) hn ?_ ?_
  · intro i; fin_cases i
    exacts [h1, h2, h3, h4, h5]
  · intro i j e1 e2 e3
    fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl e1
    | exact absurd rfl e2
    | exact absurd rfl e3
    | exact fun k1 k2 k3 k4 => not_le.2 q1 k1
    | exact fun k1 k2 k3 k4 => not_le.2 q1 k3
    | exact fun k1 k2 k3 k4 => not_le.2 q2 k2
    | exact fun k1 k2 k3 k4 => not_le.2 q2 k4
    | exact fun k1 k2 k3 k4 => not_le.2 q3 k2
    | exact fun k1 k2 k3 k4 => not_le.2 q3 k4

/-! ## The solid -/

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-- The six faces around the tip with normalized outer normals, and the coordinates of `x 3`, `x 4`, `x 5`. -/
structure Cap (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (t f : Fin 3 → ℝ³) : Prop where
  t0 : IsOuterNormal x {1, 2, 6} (t 0)
  t1 : IsOuterNormal x {0, 2, 6} (t 1)
  t2 : IsOuterNormal x {0, 1, 6} (t 2)
  f0 : IsOuterNormal x {1, 2, 3} (f 0)
  f1 : IsOuterNormal x {0, 2, 4} (f 1)
  f2 : IsOuterNormal x {0, 1, 5} (f 2)
  nt0 : ⟪t 0, x 0 - x 6⟫ = -1
  nt1 : ⟪t 1, x 1 - x 6⟫ = -1
  nt2 : ⟪t 2, x 2 - x 6⟫ = -1
  nf0 : ⟪f 0, x 1 - x 6⟫ = 1
  nf1 : ⟪f 1, x 2 - x 6⟫ = 1
  nf2 : ⟪f 2, x 0 - x 6⟫ = 1
  a0 : x 3 - x 6 = q 0 0 • (x 0 - x 6) + q 0 1 • (x 1 - x 6) + q 0 2 • (x 2 - x 6)
  a1 : x 4 - x 6 = q 1 0 • (x 0 - x 6) + q 1 1 • (x 1 - x 6) + q 1 2 • (x 2 - x 6)
  a2 : x 5 - x 6 = q 2 0 • (x 0 - x 6) + q 2 1 • (x 1 - x 6) + q 2 2 • (x 2 - x 6)

/-- Nine faces with normalized outer normals, and the coordinates of `x 3`, `x 4`, `x 5`. -/
structure Solid (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (t f g : Fin 3 → ℝ³) : Prop extends Cap x q t f where
  g0 : IsOuterNormal x {0, 4, 5} (g 0)
  g1 : IsOuterNormal x {1, 3, 5} (g 1)
  g2 : IsOuterNormal x {2, 3, 4} (g 2)
  ng0 : ⟪g 0, x 0 - x 6⟫ = 1
  ng1 : ⟪g 1, x 1 - x 6⟫ = 1
  ng2 : ⟪g 2, x 2 - x 6⟫ = 1

theorem same {s : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x s m) {i j : Fin 7} (hi : i ∈ s) (hj : j ∈ s) : ⟪m, x j - x 6⟫ = ⟪m, x i - x 6⟫ := by
  rw [inner_sub_right, inner_sub_right, (h i hi j).1 hj]

theorem less {s : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x s m) {i j : Fin 7} (hi : i ∈ s) (hj : j ∉ s) : ⟪m, x j - x 6⟫ < ⟪m, x i - x 6⟫ := by
  rw [inner_sub_right, inner_sub_right]; exact sub_lt_sub_right ((h i hi j).2 hj) _

theorem comb (m p q r : ℝ³) (a b c : ℝ) : ⟪m, a • p + b • q + c • r⟫ = a * ⟪m, p⟫ + b * ⟪m, q⟫ + c * ⟪m, r⟫ := by
  simp only [inner_add_right, real_inner_smul_right]

theorem comb' (m p q r : ℝ³) (a b c : ℝ) : ⟪a • p + b • q + c • r, m⟫ = a * ⟪p, m⟫ + b * ⟪q, m⟫ + c * ⟪r, m⟫ := by
  simp only [inner_add_left, real_inner_smul_left]

/-- The values of the normals of the faces at the tip. -/
theorem Cap.tip (H : Cap x q t f) : (⟪t 0, x 1 - x 6⟫ = 0 ∧ ⟪t 0, x 2 - x 6⟫ = 0) ∧ (⟪t 1, x 0 - x 6⟫ = 0 ∧ ⟪t 1, x 2 - x 6⟫ = 0) ∧ (⟪t 2, x 0 - x 6⟫ = 0 ∧ ⟪t 2, x 1 - x 6⟫ = 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  exacts [inner_eq H.t0 (by decide) (by decide), inner_eq H.t0 (by decide) (by decide), inner_eq H.t1 (by decide) (by decide), inner_eq H.t1 (by decide) (by decide),
    inner_eq H.t2 (by decide) (by decide), inner_eq H.t2 (by decide) (by decide)]

theorem Cap.pos (H : Cap x q t f) : (0 < q 0 0 ∧ 0 < q 0 1 ∧ 0 < q 0 2) ∧ (0 < q 1 0 ∧ 0 < q 1 1 ∧ 0 < q 1 2) ∧ (0 < q 2 0 ∧ 0 < q 2 1 ∧ 0 < q 2 2) := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  have k (i : Fin 3) (j : Fin 7) (s : Finset (Fin 7)) (h : IsOuterNormal x s (t i)) (h6 : 6 ∈ s) (hj : j ∉ s) := inner_lt h h6 hj
  have a03 := k 0 3 _ H.t0 (by decide) (by decide)
  have a04 := k 0 4 _ H.t0 (by decide) (by decide)
  have a05 := k 0 5 _ H.t0 (by decide) (by decide)
  have a13 := k 1 3 _ H.t1 (by decide) (by decide)
  have a14 := k 1 4 _ H.t1 (by decide) (by decide)
  have a15 := k 1 5 _ H.t1 (by decide) (by decide)
  have a23 := k 2 3 _ H.t2 (by decide) (by decide)
  have a24 := k 2 4 _ H.t2 (by decide) (by decide)
  have a25 := k 2 5 _ H.t2 (by decide) (by decide)
  rw [H.a0, comb] at a03 a13 a23
  rw [H.a1, comb] at a04 a14 a24
  rw [H.a2, comb] at a05 a15 a25
  simp only [H.nt0, H.nt1, H.nt2, e1, e2, e3, e4, e5, e6] at *
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- The values of the normals of the three faces next to the tip. -/
theorem Cap.next (H : Cap x q t f) : (⟪f 0, x 2 - x 6⟫ = 1 ∧ ⟪f 1, x 0 - x 6⟫ = 1 ∧ ⟪f 2, x 1 - x 6⟫ = 1) ∧
    (q 0 0 * ⟪f 0, x 0 - x 6⟫ + q 0 1 + q 0 2 = 1 ∧ q 1 0 + q 1 1 * ⟪f 1, x 1 - x 6⟫ + q 1 2 = 1 ∧ q 2 0 + q 2 1 + q 2 2 * ⟪f 2, x 2 - x 6⟫ = 1) ∧
    (⟪f 0, x 0 - x 6⟫ < 1 ∧ ⟪f 1, x 1 - x 6⟫ < 1 ∧ ⟪f 2, x 2 - x 6⟫ < 1) ∧
    (q 1 0 * ⟪f 0, x 0 - x 6⟫ + q 1 1 + q 1 2 < 1 ∧ q 2 0 * ⟪f 0, x 0 - x 6⟫ + q 2 1 + q 2 2 < 1) ∧
    (q 0 0 + q 0 1 * ⟪f 1, x 1 - x 6⟫ + q 0 2 < 1 ∧ q 2 0 + q 2 1 * ⟪f 1, x 1 - x 6⟫ + q 2 2 < 1) ∧
    (q 0 0 + q 0 1 + q 0 2 * ⟪f 2, x 2 - x 6⟫ < 1 ∧ q 1 0 + q 1 1 + q 1 2 * ⟪f 2, x 2 - x 6⟫ < 1) := by
  have e1 : ⟪f 0, x 2 - x 6⟫ = 1 := (same H.f0 (i := 1) (by decide) (by decide)).trans H.nf0
  have e2 : ⟪f 1, x 0 - x 6⟫ = 1 := (same H.f1 (i := 2) (by decide) (by decide)).trans H.nf1
  have e3 : ⟪f 2, x 1 - x 6⟫ = 1 := (same H.f2 (i := 0) (by decide) (by decide)).trans H.nf2
  have d0 : ⟪f 0, x 3 - x 6⟫ = 1 := (same H.f0 (i := 1) (by decide) (by decide)).trans H.nf0
  have d1 : ⟪f 1, x 4 - x 6⟫ = 1 := (same H.f1 (i := 2) (by decide) (by decide)).trans H.nf1
  have d2 : ⟪f 2, x 5 - x 6⟫ = 1 := (same H.f2 (i := 0) (by decide) (by decide)).trans H.nf2
  have c0 := (less H.f0 (i := 1) (j := 0) (by decide) (by decide)).trans_eq H.nf0
  have c1 := (less H.f1 (i := 2) (j := 1) (by decide) (by decide)).trans_eq H.nf1
  have c2 := (less H.f2 (i := 0) (j := 2) (by decide) (by decide)).trans_eq H.nf2
  have k1 := (less H.f0 (i := 1) (j := 4) (by decide) (by decide)).trans_eq H.nf0
  have k2 := (less H.f0 (i := 1) (j := 5) (by decide) (by decide)).trans_eq H.nf0
  have k3 := (less H.f1 (i := 2) (j := 3) (by decide) (by decide)).trans_eq H.nf1
  have k4 := (less H.f1 (i := 2) (j := 5) (by decide) (by decide)).trans_eq H.nf1
  have k5 := (less H.f2 (i := 0) (j := 3) (by decide) (by decide)).trans_eq H.nf2
  have k6 := (less H.f2 (i := 0) (j := 4) (by decide) (by decide)).trans_eq H.nf2
  rw [H.a0, comb] at d0 k3 k5
  rw [H.a1, comb] at d1 k1 k6
  rw [H.a2, comb] at d2 k2 k4
  simp only [H.nf0, H.nf1, H.nf2, e1, e2, e3, mul_one] at *
  exact ⟨⟨trivial, trivial, trivial⟩, ⟨d0, d1, d2⟩, ⟨c0, c1, c2⟩, ⟨k1, k2⟩, ⟨k3, k4⟩, k5, k6⟩

/-- The heights over the plane of `x 0`, `x 1`, `x 2` are positive, and the three lines from the tip pierce this plane in the right places. -/
theorem Cap.excess (H : Cap x q t f) : (0 < q 0 0 + q 0 1 + q 0 2 - 1 ∧ 0 < q 1 0 + q 1 1 + q 1 2 - 1 ∧ 0 < q 2 0 + q 2 1 + q 2 2 - 1) ∧
    ((q 0 0 + q 0 1 + q 0 2 - 1) * q 1 1 < q 0 1 * (q 1 0 + q 1 1 + q 1 2 - 1) ∧ (q 0 0 + q 0 1 + q 0 2 - 1) * q 2 2 < q 0 2 * (q 2 0 + q 2 1 + q 2 2 - 1)) ∧
    ((q 1 0 + q 1 1 + q 1 2 - 1) * q 0 0 < q 1 0 * (q 0 0 + q 0 1 + q 0 2 - 1) ∧ (q 1 0 + q 1 1 + q 1 2 - 1) * q 2 2 < q 1 2 * (q 2 0 + q 2 1 + q 2 2 - 1)) ∧
    ((q 2 0 + q 2 1 + q 2 2 - 1) * q 0 0 < q 2 0 * (q 0 0 + q 0 1 + q 0 2 - 1) ∧ (q 2 0 + q 2 1 + q 2 2 - 1) * q 1 1 < q 2 1 * (q 1 0 + q 1 1 + q 1 2 - 1)) := by
  obtain ⟨-, ⟨d0, d1, d2⟩, ⟨c0, c1, c2⟩, ⟨k1, k2⟩, ⟨k3, k4⟩, k5, k6⟩ := H.next
  obtain ⟨⟨p0, -, -⟩, ⟨-, p1, -⟩, -, -, p2⟩ := H.pos
  generalize ⟪f 0, x 0 - x 6⟫ = φ₀ at *
  generalize ⟪f 1, x 1 - x 6⟫ = φ₁ at *
  generalize ⟪f 2, x 2 - x 6⟫ = φ₂ at *
  have R0 : q 0 0 + q 0 1 + q 0 2 - 1 = q 0 0 * (1 - φ₀) := by linarith
  have R1 : q 1 0 + q 1 1 + q 1 2 - 1 = q 1 1 * (1 - φ₁) := by linarith
  have R2 : q 2 0 + q 2 1 + q 2 2 - 1 = q 2 2 * (1 - φ₂) := by linarith
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [R0]; exact mul_pos p0 (sub_pos.2 c0)
  · rw [R1]; exact mul_pos p1 (sub_pos.2 c1)
  · rw [R2]; exact mul_pos p2 (sub_pos.2 c2)
  · rw [R1]; linarith [mul_pos p1 (sub_pos.2 k3)]
  · rw [R2]; linarith [mul_pos p2 (sub_pos.2 k5)]
  · rw [R0]; linarith [mul_pos p0 (sub_pos.2 k1)]
  · rw [R2]; linarith [mul_pos p2 (sub_pos.2 k6)]
  · rw [R0]; linarith [mul_pos p0 (sub_pos.2 k2)]
  · rw [R1]; linarith [mul_pos p1 (sub_pos.2 k4)]

theorem Cap.det_ne (H : Cap x q t f) : det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) ≠ 0 := by
  intro h
  have := gram (t 0) (t 1) (t 2) (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  rw [h, H.nt0, H.nt1, H.nt2, e1, e2, e3, e4, e5, e6] at this
  norm_num at this

theorem separated : ∀ i j : Fin 7, i ≠ j → ∃ k : Fin 9, i ∈ (![{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}] : Fin 9 → Finset (Fin 7)) k ∧
    j ∉ (![{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}] : Fin 9 → Finset (Fin 7)) k := by decide +kernel

theorem Solid.injective (H : Solid x q t f g) : Function.Injective x := by
  have h : ∀ k : Fin 9, ∃ m, IsOuterNormal x ((![{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}] : Fin 9 → Finset (Fin 7)) k) m := by
    intro k; fin_cases k
    exacts [⟨_, H.t0⟩, ⟨_, H.t1⟩, ⟨_, H.t2⟩, ⟨_, H.f0⟩, ⟨_, H.f1⟩, ⟨_, H.f2⟩, ⟨_, H.g0⟩, ⟨_, H.g1⟩, ⟨_, H.g2⟩]
  intro i j e
  by_contra hij
  obtain ⟨k, h1, h2⟩ := separated i j hij
  obtain ⟨m, hm⟩ := h k
  exact (((hm i h1 j).2 h2).ne (by rw [e]))

/-! ## Symmetries -/

theorem relabel {s s' : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x s m) (π : Fin 7 → Fin 7) (hs : ∀ i, i ∈ s' ↔ π i ∈ s) : IsOuterNormal (x ∘ π) s' m := fun i hi j =>
  ⟨fun hj => (h (π i) ((hs i).1 hi) (π j)).1 ((hs j).1 hj), fun hj => (h (π i) ((hs i).1 hi) (π j)).2 fun k => hj ((hs j).2 k)⟩

theorem not_swap' (hN : ¬ Opens x) : ¬ Opens (x ∘ ![1, 0, 2, 4, 3, 5, 6]) := fun h => hN (Opens.comp (.ofBijective ![1, 0, 2, 4, 3, 5, 6] (by decide)) rfl h)

theorem not_cycle' (hN : ¬ Opens x) : ¬ Opens (x ∘ ![1, 2, 0, 4, 5, 3, 6]) := fun h => hN (Opens.comp (.ofBijective ![1, 2, 0, 4, 5, 3, 6] (by decide)) rfl h)

theorem image_comp (π : Fin 7 → Fin 7) (hπ : Function.Surjective π) : Finset.univ.image (x ∘ π) = Finset.univ.image x := by
  rw [← Finset.image_image, Finset.image_univ_of_surjective hπ]

theorem Solid.swap (H : Solid x q t f g) : Solid (x ∘ ![1, 0, 2, 4, 3, 5, 6]) (fun i j => q (![1, 0, 2] i) (![1, 0, 2] j)) (t ∘ ![1, 0, 2]) (f ∘ ![1, 0, 2]) (g ∘ ![1, 0, 2]) where
  t0 := relabel H.t1 _ (by decide)
  t1 := relabel H.t0 _ (by decide)
  t2 := relabel H.t2 _ (by decide)
  f0 := relabel H.f1 _ (by decide)
  f1 := relabel H.f0 _ (by decide)
  f2 := relabel H.f2 _ (by decide)
  g0 := relabel H.g1 _ (by decide)
  g1 := relabel H.g0 _ (by decide)
  g2 := relabel H.g2 _ (by decide)
  nt0 := H.nt1
  nt1 := H.nt0
  nt2 := H.nt2
  nf0 := H.next.1.2.1
  nf1 := H.next.1.1
  nf2 := H.next.1.2.2
  ng0 := H.ng1
  ng1 := H.ng0
  ng2 := H.ng2
  a0 := H.a1.trans (by simp; abel)
  a1 := H.a0.trans (by simp; abel)
  a2 := H.a2.trans (by simp; abel)

theorem Solid.cycle (H : Solid x q t f g) : Solid (x ∘ ![1, 2, 0, 4, 5, 3, 6]) (fun i j => q (![1, 2, 0] i) (![1, 2, 0] j)) (t ∘ ![1, 2, 0]) (f ∘ ![1, 2, 0]) (g ∘ ![1, 2, 0]) where
  t0 := relabel H.t1 _ (by decide)
  t1 := relabel H.t2 _ (by decide)
  t2 := relabel H.t0 _ (by decide)
  f0 := relabel H.f1 _ (by decide)
  f1 := relabel H.f2 _ (by decide)
  f2 := relabel H.f0 _ (by decide)
  g0 := relabel H.g1 _ (by decide)
  g1 := relabel H.g2 _ (by decide)
  g2 := relabel H.g0 _ (by decide)
  nt0 := H.nt1
  nt1 := H.nt2
  nt2 := H.nt0
  nf0 := H.nf1
  nf1 := H.nf2
  nf2 := H.nf0
  ng0 := H.ng1
  ng1 := H.ng2
  ng2 := H.ng0
  a0 := H.a1.trans (by simp; abel)
  a1 := H.a2.trans (by simp; abel)
  a2 := H.a0.trans (by simp; abel)

theorem neg_normal {s : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x s m) : IsOuterNormal (fun i => -x i) s (-m) := fun i hi j => by
  simp only [inner_neg_neg]; exact h i hi j

theorem neg_sub' (i : Fin 7) : -x i - -x 6 = -(x i - x 6) := by abel

theorem Solid.neg (H : Solid x q t f g) : Solid (fun i => -x i) q (fun i => -t i) (fun i => -f i) (fun i => -g i) where
  t0 := neg_normal H.t0
  t1 := neg_normal H.t1
  t2 := neg_normal H.t2
  f0 := neg_normal H.f0
  f1 := neg_normal H.f1
  f2 := neg_normal H.f2
  g0 := neg_normal H.g0
  g1 := neg_normal H.g1
  g2 := neg_normal H.g2
  nt0 := by rw [neg_sub', inner_neg_neg, H.nt0]
  nt1 := by rw [neg_sub', inner_neg_neg, H.nt1]
  nt2 := by rw [neg_sub', inner_neg_neg, H.nt2]
  nf0 := by rw [neg_sub', inner_neg_neg, H.nf0]
  nf1 := by rw [neg_sub', inner_neg_neg, H.nf1]
  nf2 := by rw [neg_sub', inner_neg_neg, H.nf2]
  ng0 := by rw [neg_sub', inner_neg_neg, H.ng0]
  ng1 := by rw [neg_sub', inner_neg_neg, H.ng1]
  ng2 := by rw [neg_sub', inner_neg_neg, H.ng2]
  a0 := by simp only [neg_sub', smul_neg, ← neg_add, H.a0]
  a1 := by simp only [neg_sub', smul_neg, ← neg_add, H.a1]
  a2 := by simp only [neg_sub', smul_neg, ← neg_add, H.a2]

theorem of_neg (h : IsLocallyRupert (Finset.univ.image fun i => -x i)) : IsLocallyRupert (Finset.univ.image x) := by
  classical
  refine Minimality.Frame.isLocallyRupert_neg _ ?_
  rw [Finset.image_image]; exact h

theorem det_neg (a b c : ℝ³) : det3 (-a) (-b) (-c) = -det3 a b c := by
  simp only [det3, PiLp.neg_apply]; ring

/-! ## The triangular shadow -/

theorem coef {R S d y r : ℝ} (hR : 0 < R) (hS : 1 < S) (hd : 0 < d) (hr : 0 < r) (h : R * d ≤ y * r) : 0 < y - R * (d / r / S) := by
  have h1 : 0 < d / r := div_pos hd hr
  have h2 : d / r / S < d / r := div_lt_self h1 hS
  have h3 : R * (d / r) ≤ y := by rw [← mul_div_assoc, div_le_iff₀ hr]; exact h
  linarith [mul_lt_mul_of_pos_left h2 hR]

/-- **The triangular shadow.** -/
theorem Cap.triangle' (H : Cap x q t f)
    (hc : 1 < q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1) + q 1 1 / (q 1 0 + q 1 1 + q 1 2 - 1) + q 2 2 / (q 2 0 + q 2 1 + q 2 2 - 1)) : Opens x := by
  intro V hV
  obtain ⟨⟨p00, p01, p02⟩, ⟨p10, p11, p12⟩, p20, p21, p22⟩ := H.pos
  obtain ⟨⟨R0, R1, R2⟩, ⟨c01, c02⟩, ⟨c10, c12⟩, c20, c21⟩ := H.excess
  have a0 := H.a0
  have a1 := H.a1
  have a2 := H.a2
  have hD := H.det_ne
  have r0 : q 0 0 + q 0 1 + q 0 2 = q 0 0 + q 0 1 + q 0 2 - 1 + 1 := by ring
  have r1 : q 1 0 + q 1 1 + q 1 2 = q 1 0 + q 1 1 + q 1 2 - 1 + 1 := by ring
  have r2 : q 2 0 + q 2 1 + q 2 2 = q 2 0 + q 2 1 + q 2 2 - 1 + 1 := by ring
  generalize q 0 0 + q 0 1 + q 0 2 - 1 = r₀ at *
  generalize q 1 0 + q 1 1 + q 1 2 - 1 = r₁ at *
  generalize q 2 0 + q 2 1 + q 2 2 - 1 = r₂ at *
  obtain ⟨S, hS⟩ : ∃ S, S = q 0 0 / r₀ + q 1 1 / r₁ + q 2 2 / r₂ := ⟨_, rfl⟩
  rw [← hS] at hc
  have S0 : 0 < S := one_pos.trans hc
  obtain ⟨v₀, e0⟩ : ∃ v, v = q 0 0 / r₀ / S := ⟨_, rfl⟩
  obtain ⟨v₁, e1⟩ : ∃ v, v = q 1 1 / r₁ / S := ⟨_, rfl⟩
  obtain ⟨v₂, e2⟩ : ∃ v, v = q 2 2 / r₂ / S := ⟨_, rfl⟩
  have hv : v₀ + v₁ + v₂ = 1 := by rw [e0, e1, e2, ← add_div, ← add_div, ← hS, div_self S0.ne']
  have w0 : 0 < v₀ := by rw [e0]; positivity
  have w1 : 0 < v₁ := by rw [e1]; positivity
  have w2 : 0 < v₂ := by rw [e2]; positivity
  have z00 := coef R0 hc p00 R0 (mul_comm _ _).le
  have z01 := coef R0 hc p11 R1 c01.le
  have z02 := coef R0 hc p22 R2 c02.le
  have z10 := coef R1 hc p00 R0 c10.le
  have z11 := coef R1 hc p11 R1 (mul_comm _ _).le
  have z12 := coef R1 hc p22 R2 c12.le
  have z20 := coef R2 hc p00 R0 c20.le
  have z21 := coef R2 hc p11 R1 c21.le
  have z22 := coef R2 hc p22 R2 (mul_comm _ _).le
  rw [← e0] at z00 z10 z20
  rw [← e1] at z01 z11 z21
  rw [← e2] at z02 z12 z22
  have key : ∀ (y : ℝ³) (a b c r : ℝ), y - x 6 = a • (x 0 - x 6) + b • (x 1 - x 6) + c • (x 2 - x 6) → a + b + c = r + 1 → 0 < a - r * v₀ → 0 < b - r * v₁ → 0 < c - r * v₂ →
      ∃ t α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧ y + t • (v₀ • (x 0 - x 6) + v₁ • (x 1 - x 6) + v₂ • (x 2 - x 6)) = α • x 0 + β • x 1 + γ • x 2 := by
    intro y a b c r hy hs h0 h1 h2
    have hs' : a - r * v₀ + (b - r * v₁) + (c - r * v₂) = 1 := by linear_combination hs - r * hv
    refine ⟨-r, _, _, _, h0, h1, h2, hs', ?_⟩
    have e : (a - r * v₀) = 1 - (b - r * v₁) - (c - r * v₂) := by linarith only [hs']
    have hy' : y = x 6 + (a • (x 0 - x 6) + b • (x 1 - x 6) + c • (x 2 - x 6)) := by rw [← hy]; abel
    rw [hy']
    have : (1 : ℝ) • x 6 = (a - r * v₀ + (b - r * v₁) + (c - r * v₂)) • x 6 := by rw [hs']
    rw [one_smul] at this
    nth_rewrite 1 [this]
    module
  refine triangularShadowIsLocallyRupert _ (Minimality.TriangularShadow.hasTriangularShadow_of_weights (u := v₀ • (x 0 - x 6) + v₁ • (x 1 - x 6) + v₂ • (x 2 - x 6))
    (a := x 0) (b := x 1) (c := x 2) (hV.mem 0 (by decide)) (hV.mem 1 (by decide)) (hV.mem 2 (by decide)) ?_ ?_)
  · have : Minimality.det3 (x 1 - x 0) (x 2 - x 0) (v₀ • (x 0 - x 6) + v₁ • (x 1 - x 6) + v₂ • (x 2 - x 6)) = (v₀ + v₁ + v₂) * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by
      rw [← det_eq]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    rw [this, hv, one_mul]; exact hD
  · intro y hy n0 n1 n2
    rcases hV.sub y hy with ⟨i, rfl⟩ | ⟨c, c0, c6, hc, rfl⟩
    swap
    · -- the coordinates of a convex combination
      rw [Fin.sum_univ_seven] at hc
      have pos : ∀ {a b d e : ℝ}, 0 < a → 0 < b → 0 < d → 0 < e → ∀ l, 0 ≤ c l → 0 < c l + c 3 * a + c 4 * b + c 5 * d + c 6 * e := fun ha hb hd he l hl => by
        linarith only [hl, mul_nonneg (c0 3) ha.le, mul_nonneg (c0 4) hb.le, mul_nonneg (c0 5) hd.le, mul_pos c6 he]
      refine key _ (c 0 + c 3 * q 0 0 + c 4 * q 1 0 + c 5 * q 2 0) (c 1 + c 3 * q 0 1 + c 4 * q 1 1 + c 5 * q 2 1) (c 2 + c 3 * q 0 2 + c 4 * q 1 2 + c 5 * q 2 2)
        (c 3 * r₀ + c 4 * r₁ + c 5 * r₂ - c 6) ?_ ?_ ?_ ?_ ?_
      · have : ∑ i, c i • x i - x 6 = c 0 • (x 0 - x 6) + c 1 • (x 1 - x 6) + c 2 • (x 2 - x 6) + c 3 • (x 3 - x 6) + c 4 • (x 4 - x 6) + c 5 • (x 5 - x 6) := by
          rw [Fin.sum_univ_seven]; linear_combination (norm := module) hc • x 6
        rw [this, a0, a1, a2]; module
      · linear_combination hc + c 3 * r0 + c 4 * r1 + c 5 * r2
      · exact lt_of_lt_of_eq (pos z00 z10 z20 w0 0 (c0 0)) (by ring)
      · exact lt_of_lt_of_eq (pos z01 z11 z21 w1 1 (c0 1)) (by ring)
      · exact lt_of_lt_of_eq (pos z02 z12 z22 w2 2 (c0 2)) (by ring)
    fin_cases i
    · exact absurd rfl n0
    · exact absurd rfl n1
    · exact absurd rfl n2
    · exact key _ _ _ _ _ a0 r0 z00 z01 z02
    · exact key _ _ _ _ _ a1 r1 z10 z11 z12
    · exact key _ _ _ _ _ a2 r2 z20 z21 z22
    · exact key (x 6) 0 0 0 (-1) (by simp) (by norm_num) (by linarith) (by linarith) (by linarith)

theorem Cap.triangle (H : Cap x q t f)
    (hc : 1 < q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1) + q 1 1 / (q 1 0 + q 1 1 + q 1 2 - 1) + q 2 2 / (q 2 0 + q 2 1 + q 2 2 - 1)) : IsLocallyRupert (Finset.univ.image x) :=
  (H.triangle' hc).self

/-! ## The edges of the outlines -/

theorem Solid.sides (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) (u v : ℝ³) :
    ((0 < ⟪f 2, u⟫ ∨ ⟪f 2, u⟫ = 0 ∧ 0 < ⟪f 2, v⟫) → (⟪t 2, u⟫ < 0 ∨ ⟪t 2, u⟫ = 0 ∧ ⟪t 2, v⟫ < 0) → Side x u v 0 1) ∧
    ((0 < ⟪g 1, u⟫ ∨ ⟪g 1, u⟫ = 0 ∧ 0 < ⟪g 1, v⟫) → (⟪f 0, u⟫ < 0 ∨ ⟪f 0, u⟫ = 0 ∧ ⟪f 0, v⟫ < 0) → Side x u v 1 3) ∧
    ((0 < ⟪g 2, u⟫ ∨ ⟪g 2, u⟫ = 0 ∧ 0 < ⟪g 2, v⟫) → (⟪f 0, u⟫ < 0 ∨ ⟪f 0, u⟫ = 0 ∧ ⟪f 0, v⟫ < 0) → Side x u v 3 2) ∧
    ((0 < ⟪f 1, u⟫ ∨ ⟪f 1, u⟫ = 0 ∧ 0 < ⟪f 1, v⟫) → (⟪t 1, u⟫ < 0 ∨ ⟪t 1, u⟫ = 0 ∧ ⟪t 1, v⟫ < 0) → Side x u v 2 0) ∧
    ((0 < ⟪g 2, u⟫ ∨ ⟪g 2, u⟫ = 0 ∧ 0 < ⟪g 2, v⟫) → (⟪f 1, u⟫ < 0 ∨ ⟪f 1, u⟫ = 0 ∧ ⟪f 1, v⟫ < 0) → Side x u v 2 4) ∧
    ((0 < ⟪g 0, u⟫ ∨ ⟪g 0, u⟫ = 0 ∧ 0 < ⟪g 0, v⟫) → (⟪f 1, u⟫ < 0 ∨ ⟪f 1, u⟫ = 0 ∧ ⟪f 1, v⟫ < 0) → Side x u v 4 0) ∧
    ((0 < ⟪t 2, u⟫ ∨ ⟪t 2, u⟫ = 0 ∧ 0 < ⟪t 2, v⟫) → (⟪t 0, u⟫ < 0 ∨ ⟪t 0, u⟫ = 0 ∧ ⟪t 0, v⟫ < 0) → Side x u v 6 1) ∧
    ((0 < ⟪t 1, u⟫ ∨ ⟪t 1, u⟫ = 0 ∧ 0 < ⟪t 1, v⟫) → (⟪t 0, u⟫ < 0 ∨ ⟪t 0, u⟫ = 0 ∧ ⟪t 0, v⟫ < 0) → Side x u v 2 6) := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := H.next
  obtain ⟨⟨p00, -, -⟩, ⟨-, p11, -⟩, -⟩ := H.pos
  have b12 := (less H.g1 (i := 1) (j := 2) (by decide) (by decide)).trans_eq H.ng1
  have b21 := (less H.g2 (i := 2) (j := 1) (by decide) (by decide)).trans_eq H.ng2
  have b20 := (less H.g2 (i := 2) (j := 0) (by decide) (by decide)).trans_eq H.ng2
  have b02 := (less H.g0 (i := 0) (j := 2) (by decide) (by decide)).trans_eq H.ng0
  have dc := fun a b c => det_comb (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) a b c
  have s01 : x 1 - x 0 = (-1 : ℝ) • (x 0 - x 6) + (1 : ℝ) • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6) := by module
  have s13 : x 3 - x 1 = q 0 0 • (x 0 - x 6) + (q 0 1 - 1) • (x 1 - x 6) + q 0 2 • (x 2 - x 6) := by
    rw [show x 3 - x 1 = (x 3 - x 6) - (x 1 - x 6) by abel, H.a0]; module
  have s32 : x 2 - x 3 = (-q 0 0) • (x 0 - x 6) + (-q 0 1) • (x 1 - x 6) + (1 - q 0 2) • (x 2 - x 6) := by
    rw [show x 2 - x 3 = (x 2 - x 6) - (x 3 - x 6) by abel, H.a0]; module
  have s20 : x 0 - x 2 = (1 : ℝ) • (x 0 - x 6) + (0 : ℝ) • (x 1 - x 6) + (-1 : ℝ) • (x 2 - x 6) := by module
  have s24 : x 4 - x 2 = q 1 0 • (x 0 - x 6) + q 1 1 • (x 1 - x 6) + (q 1 2 - 1) • (x 2 - x 6) := by
    rw [show x 4 - x 2 = (x 4 - x 6) - (x 2 - x 6) by abel, H.a1]; module
  have s40 : x 0 - x 4 = (1 - q 1 0) • (x 0 - x 6) + (-q 1 1) • (x 1 - x 6) + (-q 1 2) • (x 2 - x 6) := by
    rw [show x 0 - x 4 = (x 0 - x 6) - (x 4 - x 6) by abel, H.a1]; module
  have s61 : x 1 - x 6 = (0 : ℝ) • (x 0 - x 6) + (1 : ℝ) • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6) := by module
  have s26 : x 6 - x 2 = (0 : ℝ) • (x 0 - x 6) + (0 : ℝ) • (x 1 - x 6) + (-1 : ℝ) • (x 2 - x 6) := by module
  refine ⟨fun a b => ⟨_, _, _, _, H.f2, H.t2, by decide, ?_, a, b⟩, fun a b => ⟨_, _, _, _, H.g1, H.f0, by decide, ?_, a, b⟩, fun a b => ⟨_, _, _, _, H.g2, H.f0, by decide, ?_, a, b⟩,
    fun a b => ⟨_, _, _, _, H.f1, H.t1, by decide, ?_, a, b⟩, fun a b => ⟨_, _, _, _, H.g2, H.f1, by decide, ?_, a, b⟩, fun a b => ⟨_, _, _, _, H.g0, H.f1, by decide, ?_, a, b⟩,
    fun a b => ⟨_, _, _, _, H.t2, H.t0, by decide, ?_, a, b⟩, fun a b => ⟨_, _, _, _, H.t1, H.t0, by decide, ?_, a, b⟩⟩
  · refine orient (p := x 2 - x 6) (q := x 0 - x 6) (inner_eq H.f2 (by decide) (by decide)) (inner_eq H.t2 (by decide) (by decide)) ?_
    rw [s01, (dc _ _ _).2.1, H.nf2, H.nt2, e5]; linarith
  · refine orient (p := x 1 - x 6) (q := x 2 - x 6) (inner_eq H.g1 (by decide) (by decide)) (inner_eq H.f0 (by decide) (by decide)) ?_
    rw [s13, (dc _ _ _).1, H.ng1, h1, H.nf0]; exact mul_pos (by linarith) (mul_pos p00 hD)
  · refine orient (p := x 1 - x 6) (q := x 2 - x 6) (inner_eq H.g2 (by decide) (by decide)) (inner_eq H.f0 (by decide) (by decide)) ?_
    rw [s32, (dc _ _ _).1, H.ng2, h1, H.nf0]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith [mul_pos p00 hD])
  · refine orient (p := x 1 - x 6) (q := x 2 - x 6) (inner_eq H.f1 (by decide) (by decide)) (inner_eq H.t1 (by decide) (by decide)) ?_
    rw [s20, (dc _ _ _).1, H.nf1, H.nt1, e4]; linarith
  · refine orient (p := x 2 - x 6) (q := x 0 - x 6) (inner_eq H.g2 (by decide) (by decide)) (inner_eq H.f1 (by decide) (by decide)) ?_
    rw [s24, (dc _ _ _).2.1, H.ng2, H.nf1, h2]; exact mul_pos (by linarith) (mul_pos p11 hD)
  · refine orient (p := x 2 - x 6) (q := x 0 - x 6) (inner_eq H.g0 (by decide) (by decide)) (inner_eq H.f1 (by decide) (by decide)) ?_
    rw [s40, (dc _ _ _).2.1, H.ng0, H.nf1, h2]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith [mul_pos p11 hD])
  · refine orient (p := x 2 - x 6) (q := x 0 - x 6) (inner_eq H.t2 (by decide) (by decide)) (inner_eq H.t0 (by decide) (by decide)) ?_
    have : det3 (x 2 - x 6) (x 0 - x 6) (x 1 - x 6) = det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by simp only [det3]; ring
    rw [this, H.nt2, H.nt0, e2, e5]; linarith
  · refine orient (p := x 0 - x 6) (q := x 1 - x 6) (inner_eq H.t1 (by decide) (by decide)) (inner_eq H.t0 (by decide) (by decide)) ?_
    rw [s26, (dc _ _ _).2.2, H.nt1, H.nt0, e1, e3]; linarith

/-! ## The angles at the tip -/

/-- **A view next to the edge from the tip to `x 0`.** -/
theorem Solid.tip_view_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) (hs : 1 < q 0 1 + q 0 2) (h1 : 0 < ⟪g 1, x 0 - x 6⟫) (h2 : 0 < ⟪g 2, x 0 - x 6⟫)
    (h : 0 < ⟪x 0 - x 6, x 1 - x 6⟫ ∨ 0 < ⟪x 0 - x 6, x 2 - x 6⟫) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨-, ⟨d0, -, -⟩, -⟩ := H.next
  obtain ⟨⟨p00, p01, p02⟩, -⟩ := H.pos
  have hu : x 0 - x 6 ≠ 0 := fun h => by have := H.nt0; rw [h, inner_zero_right] at this; norm_num at this
  have L : 0 < ⟪x 0 - x 6, x 0 - x 6⟫ := real_inner_self_pos.2 hu
  have hf : ⟪f 0, x 0 - x 6⟫ < 0 := by
    by_contra! k
    linarith [mul_nonneg p00.le k]
  obtain ⟨-, k1, k2, -, -, -, k3, k4⟩ := H.sides hD (x 0 - x 6) (-(x 1 - x 6) - (x 2 - x 6))
  have c3 : ⟪x 3 - x 6, x 0 - x 6⟫ = q 0 0 * ⟪x 0 - x 6, x 0 - x 6⟫ + q 0 1 * ⟪x 0 - x 6, x 1 - x 6⟫ + q 0 2 * ⟪x 0 - x 6, x 2 - x 6⟫ := by
    rw [H.a0, comb', real_inner_comm (x 0 - x 6) (x 1 - x 6), real_inner_comm (x 0 - x 6) (x 2 - x 6)]
  refine rim4 (v := -(x 1 - x 6) - (x 2 - x 6)) H.injective hu 6 1 3 2 (by decide) (k3 (.inr ⟨e5, ?_⟩) (.inl (by rw [H.nt0]; norm_num))) (k1 (.inl h1) (.inl hf)) (k2 (.inl h2) (.inl hf))
    (k4 (.inr ⟨e3, ?_⟩) (.inl (by rw [H.nt0]; norm_num))) ?_ ?_
  · rw [inner_sub_right, inner_neg_right, e6, H.nt2]; norm_num
  · rw [inner_sub_right, inner_neg_right, e4, H.nt1]; norm_num
  · simp only [sub_self, inner_zero_right, real_inner_comm (x 0 - x 6)]
    intro a b _ _
    rcases h with h | h <;> linarith
  · rw [c3]
    simp only [sub_self, inner_zero_right, real_inner_comm (x 0 - x 6)]
    intro a b c d
    have m0 := mul_pos p00 L
    rcases le_total ⟪x 0 - x 6, x 1 - x 6⟫ ⟪x 0 - x 6, x 2 - x 6⟫ with k | k
    · linarith [mul_nonneg p02.le (sub_nonneg.2 k), mul_nonneg (sub_pos.2 hs).le a]
    · linarith [mul_nonneg p01.le (sub_nonneg.2 k), mul_nonneg (sub_pos.2 hs).le c]

theorem Solid.tip_view (H : Solid x q t f g) (hs : 1 < q 0 1 + q 0 2) (h1 : 0 < ⟪g 1, x 0 - x 6⟫) (h2 : 0 < ⟪g 2, x 0 - x 6⟫)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0 ∧ ⟪x 0 - x 6, x 2 - x 6⟫ ≤ 0 := by
  by_contra h
  rw [not_and_or, not_le, not_le] at h
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine hN (of_neg (H.neg.tip_view_aux ?_ hs ?_ ?_ ?_))
    · simp only [neg_sub', det_neg]; linarith
    · simpa only [neg_sub', inner_neg_neg] using h1
    · simpa only [neg_sub', inner_neg_neg] using h2
    · simpa only [neg_sub', inner_neg_neg] using h
  · exact hN (H.tip_view_aux hD hs h1 h2 h)

/-! ## The altitude from the tip in the face `x 0`, `x 1`, `x 6` -/

/-- **The outline with four corners.** In the direction `u`, the plane of `x 0`, `x 2`, `x 4` is seen as a line. -/
theorem Solid.quad_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {s₀ s₁ : ℝ} (h0 : 0 < s₀) (h1 : 0 < s₁) {u : ℝ³} (hu : u = s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6))
    (hf0 : ⟪f 0, u⟫ < 0) (hf1 : ⟪f 1, u⟫ = 0) (hg1 : 0 < ⟪g 1, u⟫) (hg2 : 0 < ⟪g 2, u⟫) (hZ : ⟪x 2 - x 6, u⟫ ≤ 0)
    (h : ⟪x 0 - x 6, u⟫ < ⟪x 1 - x 6, u⟫ ∨ ⟪x 3 - x 6, u⟫ < ⟪x 0 - x 6, u⟫ ∧ ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) (hJ : ⟪x 0 - x 6, u⟫ ≤ ⟪x 1 - x 6, u⟫) : Opens x := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨h1', h2', h3'⟩, ⟨d0, d1, -⟩, ⟨-, c1, -⟩, -, ⟨k3, -⟩, -⟩ := H.next
  obtain ⟨⟨p00, p01, p02⟩, -⟩ := H.pos
  have R0 := H.excess.1.1
  have hu0 : u ≠ 0 := fun k => by
    have : ⟪t 0, u⟫ = -s₀ := by rw [hu, comb, H.nt0, e1, e2]; ring
    rw [k, inner_zero_right] at this; linarith
  have U : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu0
  have U' : ⟪u, u⟫ = s₀ * ⟪x 0 - x 6, u⟫ + s₁ * ⟪x 1 - x 6, u⟫ := by
    nth_rewrite 1 [hu]; rw [comb']; ring
  have c3 : ⟪x 3 - x 6, u⟫ = q 0 0 * ⟪x 0 - x 6, u⟫ + q 0 1 * ⟪x 1 - x 6, u⟫ + q 0 2 * ⟪x 2 - x 6, u⟫ := by rw [H.a0, comb']
  have v0 : ⟪f 0, u⟫ = s₀ * ⟪f 0, x 0 - x 6⟫ + s₁ := by rw [hu, comb, H.nf0]; ring
  have v1 : ⟪f 1, u⟫ = s₀ + s₁ * ⟪f 1, x 1 - x 6⟫ := by rw [hu, comb, h2']; ring
  have v2 : ⟪f 2, u⟫ = s₀ + s₁ := by rw [hu, comb, H.nf2, h3']; ring
  have w1 : ⟪t 1, u⟫ = -s₁ := by rw [hu, comb, H.nt1, e3, e4]; ring
  have w2 : ⟪t 2, u⟫ = 0 := by rw [hu, comb, e5, e6]; ring
  obtain ⟨m1, m2, m3, m4, -⟩ := H.sides hD u (x 2 - x 6)
  refine fun V hV => rim4_of (v := x 2 - x 6) H.injective hu0 0 1 3 2 (by decide) (hV.path (by decide))
    (m1 (.inl (by linarith only [h0, h1, v2])) (.inr ⟨w2, by rw [H.nt2]; norm_num⟩)) (m2 (.inl hg1) (.inl hf0)) (m3 (.inl hg2) (.inl hf0))
    (m4 (.inr ⟨hf1, by rw [H.nf1]; norm_num⟩) (.inl (by linarith only [h1, w1]))) ?_ ?_
  · intro a b c d
    rcases h with h | h <;> linarith
  · intro a b c d
    rcases h with h | h
    · rw [c3] at b d
      rw [v0] at hf0
      rw [v1] at hf1
      generalize ⟪x 0 - x 6, u⟫ = I at *
      generalize ⟪x 1 - x 6, u⟫ = J at *
      generalize ⟪x 2 - x 6, u⟫ = Z at *
      generalize ⟪f 0, x 0 - x 6⟫ = φ₀ at *
      generalize ⟪f 1, x 1 - x 6⟫ = φ₁ at *
      have J0 : 0 < J := by
        by_contra! k
        linarith [mul_nonneg h1.le (neg_nonneg.2 k), mul_nonneg h0.le (sub_nonneg.2 (a.trans k)), mul_nonneg h0.le (neg_nonneg.2 (a.trans k))]
      have α : 0 < q 0 1 * (s₀ + s₁) - (q 0 0 + q 0 1 + q 0 2 - 1) * s₁ := by
        have := mul_pos h1 (sub_pos.2 k3)
        have e : q 0 1 * (s₀ + s₁ * φ₁) = 0 := by rw [hf1, mul_zero]
        linarith only [this, e]
      have ρ : 0 < (q 0 0 + q 0 1 + q 0 2 - 1) * s₀ - q 0 0 * (s₀ + s₁) := by
        have := mul_pos p00 (neg_pos.2 hf0)
        have e : s₀ * (q 0 0 * φ₀ + q 0 1 + q 0 2) = s₀ * 1 := by rw [d0]
        linarith
      have t1 := mul_pos R0 U
      have t2 := mul_pos α (sub_pos.2 (hZ.trans_lt J0))
      have t3 := mul_nonneg ρ.le (sub_nonneg.2 c)
      have t4 := mul_nonneg (add_pos h0 h1).le (sub_nonneg.2 d)
      rw [U'] at t1
      linarith
    · linarith

/-- **The outline with five corners.** -/
theorem Solid.pentagon_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {s₀ s₁ : ℝ} (h0 : 0 < s₀) (h1 : 0 < s₁) {u : ℝ³} (hu : u = s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6))
    (hf0 : ⟪f 0, u⟫ < 0) (hf1 : ⟪f 1, u⟫ < 0) (hg0 : 0 < ⟪g 0, u⟫) (hg1 : 0 < ⟪g 1, u⟫) (hg2 : 0 < ⟪g 2, u⟫)
    (hI : ⟪x 1 - x 6, u⟫ < ⟪x 0 - x 6, u⟫) (hP : ⟪x 3 - x 6, u⟫ < ⟪x 1 - x 6, u⟫) (hZ : ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) : Opens x := by
  obtain ⟨⟨e1, e2⟩, -, e5, e6⟩ := H.tip
  obtain ⟨⟨h1', h2', h3'⟩, -⟩ := H.next
  have hu0 : u ≠ 0 := fun k => by rw [k, inner_zero_right] at hf0; exact lt_irrefl _ hf0
  have v2 : ⟪f 2, u⟫ = s₀ + s₁ := by rw [hu, comb, H.nf2, h3']; ring
  have w2 : ⟪t 2, u⟫ = 0 := by rw [hu, comb, e5, e6]; ring
  obtain ⟨m1, m2, m3, -, m5, m6, -⟩ := H.sides hD u (x 2 - x 6)
  exact fun V hV => rim5_of (v := x 2 - x 6) H.injective hu0 0 1 3 2 4 (by decide) (hV.path (by decide)) (m1 (.inl (by linarith)) (.inr ⟨w2, by rw [H.nt2]; norm_num⟩)) (m2 (.inl hg1) (.inl hf0)) (m3 (.inl hg2) (.inl hf0))
    (m5 (.inl hg2) (.inl hf1)) (m6 (.inl hg0) (.inl hf1)) hI hP hZ

theorem Solid.quad (H : Solid x q t f g) {s₀ s₁ : ℝ} (h0 : 0 < s₀) (h1 : 0 < s₁) {u : ℝ³} (hu : u = s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6))
    (hf0 : ⟪f 0, u⟫ < 0) (hf1 : ⟪f 1, u⟫ = 0) (hg1 : 0 < ⟪g 1, u⟫) (hg2 : 0 < ⟪g 2, u⟫) (hZ : ⟪x 2 - x 6, u⟫ ≤ 0)
    (h : ⟪x 0 - x 6, u⟫ < ⟪x 1 - x 6, u⟫ ∨ ⟪x 3 - x 6, u⟫ < ⟪x 0 - x 6, u⟫ ∧ ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) (hJ : ⟪x 0 - x 6, u⟫ ≤ ⟪x 1 - x 6, u⟫) : Opens x := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine Opens.of_neg (H.neg.quad_aux (u := -u) ?_ h0 h1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [neg_sub', det_neg]; linarith
    · rw [hu]; simp only [neg_sub', smul_neg, neg_add]
    all_goals simp only [neg_sub', inner_neg_neg]; assumption
  · exact H.quad_aux hD h0 h1 hu hf0 hf1 hg1 hg2 hZ h hJ

theorem Solid.pentagon (H : Solid x q t f g) {s₀ s₁ : ℝ} (h0 : 0 < s₀) (h1 : 0 < s₁) {u : ℝ³} (hu : u = s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6))
    (hf0 : ⟪f 0, u⟫ < 0) (hf1 : ⟪f 1, u⟫ < 0) (hg0 : 0 < ⟪g 0, u⟫) (hg1 : 0 < ⟪g 1, u⟫) (hg2 : 0 < ⟪g 2, u⟫)
    (hI : ⟪x 1 - x 6, u⟫ < ⟪x 0 - x 6, u⟫) (hP : ⟪x 3 - x 6, u⟫ < ⟪x 1 - x 6, u⟫) (hZ : ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) : Opens x := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine Opens.of_neg (H.neg.pentagon_aux (u := -u) ?_ h0 h1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [neg_sub', det_neg]; linarith
    · rw [hu]; simp only [neg_sub', smul_neg, neg_add]
    all_goals simp only [neg_sub', inner_neg_neg]; assumption
  · exact H.pentagon_aux hD h0 h1 hu hf0 hf1 hg0 hg1 hg2 hI hP hZ

/-- A linear function that is positive on both sides of a cone is positive inside. -/
theorem cone {a b l r A B s₀ s₁ : ℝ} (hΔ : a * b < l * r) (hl : 0 < a * A + l * B) (hr : 0 < r * A + b * B) (h1 : 0 ≤ s₁ * r - s₀ * b) (h2 : 0 < s₀ * l - s₁ * a) : 0 < s₀ * A + s₁ * B := by
  have h3 : 0 < (l * r - a * b) * (s₀ * A + s₁ * B) := by linarith [mul_nonneg h1 hl.le, mul_pos h2 hr]
  exact pos_of_mul_pos_right h3 (sub_pos.2 hΔ).le

theorem small {A₁ B₁ A₂ B₂ A₃ B₃ : ℝ} (h1 : 0 < A₁) (h2 : 0 < A₂) (h3 : 0 < A₃) : ∃ ε : ℝ, 0 < ε ∧ 0 < A₁ + ε * B₁ ∧ 0 < A₂ + ε * B₂ ∧ 0 < A₃ + ε * B₃ := by
  have k : ∀ A B : ℝ, 0 < A → ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < A + ε * B := fun A B h => by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    have : Continuous fun ε : ℝ => A + ε * B := by fun_prop
    exact this.continuousAt.eventually (lt_mem_nhds (by simpa using h))
  obtain ⟨ε, a, b, c, d⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and ((k A₁ B₁ h1).and ((k A₂ B₂ h2).and (k A₃ B₃ h3)))).exists
  exact ⟨ε, a, b, c, d⟩

/-- **The direction of the altitude from the tip.** In this direction `x 0` and `x 1` have the same height, and `x 3` is not lower. The four conditions for the normals `g` are for the two directions in the plane of `x 0`, `x 1`, `x 6` that are
parallel to the plane of `x 1`, `x 2`, `x 3` and to the plane of `x 0`, `x 2`, `x 4`. -/
theorem Solid.pair (H : Solid x q t f g) (h01 : ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0) (h02 : ⟪x 0 - x 6, x 2 - x 6⟫ ≤ 0) (h12 : ⟪x 1 - x 6, x 2 - x 6⟫ ≤ 0) (hq : q 0 2 ≤ 1)
    (hc : q 0 0 * (q 1 0 + q 1 1 + q 1 2 - 1) + q 1 1 * (q 0 0 + q 0 1 + q 0 2 - 1) < (q 0 0 + q 0 1 + q 0 2 - 1) * (q 1 0 + q 1 1 + q 1 2 - 1))
    (g0 : 0 < q 0 0 + (q 0 1 + q 0 2 - 1) * ⟪g 0, x 1 - x 6⟫) (g1 : 0 < (q 1 0 + q 1 2 - 1) * ⟪g 1, x 0 - x 6⟫ + q 1 1)
    (g2 : 0 < q 0 0 * ⟪g 2, x 0 - x 6⟫ + (q 0 1 + q 0 2 - 1) * ⟪g 2, x 1 - x 6⟫) (g2' : 0 < (q 1 0 + q 1 2 - 1) * ⟪g 2, x 0 - x 6⟫ + q 1 1 * ⟪g 2, x 1 - x 6⟫)
    (hN : ¬ Opens x) :
    q 0 2 * -((⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫) * ⟪x 0 - x 6, x 2 - x 6⟫ + (⟪x 0 - x 6, x 0 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫) * ⟪x 1 - x 6, x 2 - x 6⟫) ≤
      (q 0 0 + q 0 1 - 1) * (⟪x 0 - x 6, x 0 - x 6⟫ * ⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫ ^ 2) ∧
    0 < ⟪x 0 - x 6, x 0 - x 6⟫ * ⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫ ^ 2 := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨h1', h2', -⟩, ⟨d0, d1, -⟩, -⟩ := H.next
  obtain ⟨⟨p00, p01, p02⟩, ⟨p10, p11, p12⟩, -⟩ := H.pos
  obtain ⟨⟨R0, R1, -⟩, -⟩ := H.excess
  have L0 : 0 < ⟪x 0 - x 6, x 0 - x 6⟫ := real_inner_self_pos.2 fun h => by have := H.nt0; rw [h, inner_zero_right] at this; norm_num at this
  have L1 : 0 < ⟪x 1 - x 6, x 1 - x 6⟫ := real_inner_self_pos.2 fun h => by have := H.nt1; rw [h, inner_zero_right] at this; norm_num at this
  have hh : ∀ s₀ s₁ : ℝ, ⟪x 0 - x 6, s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6)⟫ = s₀ * ⟪x 0 - x 6, x 0 - x 6⟫ + s₁ * ⟪x 0 - x 6, x 1 - x 6⟫ ∧
      ⟪x 1 - x 6, s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6)⟫ = s₀ * ⟪x 0 - x 6, x 1 - x 6⟫ + s₁ * ⟪x 1 - x 6, x 1 - x 6⟫ ∧
      ⟪x 2 - x 6, s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6)⟫ = s₀ * ⟪x 0 - x 6, x 2 - x 6⟫ + s₁ * ⟪x 1 - x 6, x 2 - x 6⟫ ∧
      ⟪x 3 - x 6, s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6)⟫ = q 0 0 * (s₀ * ⟪x 0 - x 6, x 0 - x 6⟫ + s₁ * ⟪x 0 - x 6, x 1 - x 6⟫) +
        q 0 1 * (s₀ * ⟪x 0 - x 6, x 1 - x 6⟫ + s₁ * ⟪x 1 - x 6, x 1 - x 6⟫) + q 0 2 * (s₀ * ⟪x 0 - x 6, x 2 - x 6⟫ + s₁ * ⟪x 1 - x 6, x 2 - x 6⟫) := by
    intro s₀ s₁
    have k1 := real_inner_comm (x 0 - x 6) (x 1 - x 6)
    have k2 := real_inner_comm (x 0 - x 6) (x 2 - x 6)
    have k3 := real_inner_comm (x 1 - x 6) (x 2 - x 6)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [comb]; ring
    · rw [comb, k1]; ring
    · rw [comb, k2, k3]; ring
    · rw [H.a0, comb', comb, comb, comb, k1, k2, k3]; ring
  have hf : ∀ s₀ s₁ : ℝ, q 0 0 * ⟪f 0, s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6)⟫ = s₁ * q 0 0 - s₀ * (q 0 1 + q 0 2 - 1) ∧
      q 1 1 * ⟪f 1, s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6)⟫ = s₀ * q 1 1 - s₁ * (q 1 0 + q 1 2 - 1) := by
    intro s₀ s₁
    refine ⟨?_, ?_⟩
    · rw [comb, H.nf0]; linear_combination s₀ * d0
    · rw [comb, h2']; linear_combination s₁ * d1
  have hg : ∀ s₀ s₁ : ℝ, ⟪g 0, s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6)⟫ = s₀ * 1 + s₁ * ⟪g 0, x 1 - x 6⟫ ∧
      ⟪g 1, s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6)⟫ = s₀ * ⟪g 1, x 0 - x 6⟫ + s₁ * 1 ∧
      ⟪g 2, s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6)⟫ = s₀ * ⟪g 2, x 0 - x 6⟫ + s₁ * ⟪g 2, x 1 - x 6⟫ := by
    intro s₀ s₁
    refine ⟨?_, ?_, ?_⟩
    · rw [comb, H.ng0]; ring
    · rw [comb, H.ng1]; ring
    · rw [comb]; ring
  -- the mirrored view
  have hB : ∀ s₀ s₁ : ℝ, 0 < s₀ → 0 < s₁ → s₁ * q 0 0 = s₀ * (q 0 1 + q 0 2 - 1) → s₀ * q 1 1 < s₁ * (q 1 0 + q 1 2 - 1) → 0 < s₀ * 1 + s₁ * ⟪g 0, x 1 - x 6⟫ → 0 < s₀ * ⟪g 2, x 0 - x 6⟫ + s₁ * ⟪g 2, x 1 - x 6⟫ →
      ¬ s₀ * ⟪x 0 - x 6, x 1 - x 6⟫ + s₁ * ⟪x 1 - x 6, x 1 - x 6⟫ < s₀ * ⟪x 0 - x 6, x 0 - x 6⟫ + s₁ * ⟪x 0 - x 6, x 1 - x 6⟫ := by
    intro s₀ s₁ h0 h1 k1 k2 k3 k4 k5
    have e : s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6) = s₁ • (x 1 - x 6) + s₀ • (x 0 - x 6) + (0 : ℝ) • (x 2 - x 6) := by abel
    obtain ⟨i0, i1, i2, -⟩ := hh s₀ s₁
    obtain ⟨j0, j1⟩ := hf s₀ s₁
    obtain ⟨l0, -, l2⟩ := hg s₀ s₁
    refine not_swap' hN (H.swap.quad (u := s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6)) h1 h0 e ?_ ?_ ?_ ?_ ?_ (.inl ?_) ?_)
    · exact neg_of_mul_neg_right (a := q 1 1) (j1.trans_lt (by linarith only [k2])) p11.le
    · exact (mul_eq_zero.1 (j0.trans (by linarith only [k1]))).resolve_left p00.ne'
    · exact k3.trans_eq l0.symm
    · exact k4.trans_eq l2.symm
    · exact i2.trans_le (by linarith only [mul_nonneg h0.le (neg_nonneg.2 h02), mul_nonneg h1.le (neg_nonneg.2 h12)])
    · exact i1.trans_lt (k5.trans_eq i0.symm)
    · exact (i1.trans_lt (k5.trans_eq i0.symm)).le
  have hA : ∀ s₀ s₁ : ℝ, 0 < s₀ → 0 < s₁ → s₁ * q 0 0 < s₀ * (q 0 1 + q 0 2 - 1) → s₀ * q 1 1 = s₁ * (q 1 0 + q 1 2 - 1) → 0 < s₀ * ⟪g 1, x 0 - x 6⟫ + s₁ * 1 → 0 < s₀ * ⟪g 2, x 0 - x 6⟫ + s₁ * ⟪g 2, x 1 - x 6⟫ →
      s₀ * ⟪x 0 - x 6, x 0 - x 6⟫ + s₁ * ⟪x 0 - x 6, x 1 - x 6⟫ ≤ s₀ * ⟪x 0 - x 6, x 1 - x 6⟫ + s₁ * ⟪x 1 - x 6, x 1 - x 6⟫ →
      (s₀ * ⟪x 0 - x 6, x 0 - x 6⟫ + s₁ * ⟪x 0 - x 6, x 1 - x 6⟫ < s₀ * ⟪x 0 - x 6, x 1 - x 6⟫ + s₁ * ⟪x 1 - x 6, x 1 - x 6⟫ ∨
        ⟪x 3 - x 6, s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6)⟫ < s₀ * ⟪x 0 - x 6, x 0 - x 6⟫ + s₁ * ⟪x 0 - x 6, x 1 - x 6⟫ ∧
        s₀ * ⟪x 0 - x 6, x 2 - x 6⟫ + s₁ * ⟪x 1 - x 6, x 2 - x 6⟫ < ⟪x 3 - x 6, s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6)⟫) → False := by
    intro s₀ s₁ h0 h1 k1 k2 k3 k4 k5 k6
    obtain ⟨i0, i1, i2, -⟩ := hh s₀ s₁
    obtain ⟨j0, j1⟩ := hf s₀ s₁
    obtain ⟨-, l1, l2⟩ := hg s₀ s₁
    rw [← i0, ← i1, ← i2] at k6
    refine hN (H.quad h0 h1 rfl ?_ ?_ (k3.trans_eq l1.symm) (k4.trans_eq l2.symm) ?_ k6 (i0.trans_le (k5.trans_eq i1.symm)))
    · exact neg_of_mul_neg_right (a := q 0 0) (j0.trans_lt (by linarith only [k1])) p00.le
    · exact (mul_eq_zero.1 (j1.trans (by linarith only [k2]))).resolve_left p11.ne'
    · exact i2.trans_le (by linarith only [mul_nonneg h0.le (neg_nonneg.2 h02), mul_nonneg h1.le (neg_nonneg.2 h12)])
  have hC : ∀ s₀ s₁ : ℝ, 0 < s₀ → 0 < s₁ → s₁ * q 0 0 < s₀ * (q 0 1 + q 0 2 - 1) → s₀ * q 1 1 < s₁ * (q 1 0 + q 1 2 - 1) → 0 < s₀ * 1 + s₁ * ⟪g 0, x 1 - x 6⟫ → 0 < s₀ * ⟪g 1, x 0 - x 6⟫ + s₁ * 1 →
      0 < s₀ * ⟪g 2, x 0 - x 6⟫ + s₁ * ⟪g 2, x 1 - x 6⟫ →
      s₀ * ⟪x 0 - x 6, x 1 - x 6⟫ + s₁ * ⟪x 1 - x 6, x 1 - x 6⟫ < s₀ * ⟪x 0 - x 6, x 0 - x 6⟫ + s₁ * ⟪x 0 - x 6, x 1 - x 6⟫ →
      ⟪x 3 - x 6, s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6)⟫ < s₀ * ⟪x 0 - x 6, x 1 - x 6⟫ + s₁ * ⟪x 1 - x 6, x 1 - x 6⟫ →
      s₀ * ⟪x 0 - x 6, x 2 - x 6⟫ + s₁ * ⟪x 1 - x 6, x 2 - x 6⟫ < ⟪x 3 - x 6, s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6)⟫ → False := by
    intro s₀ s₁ h0 h1 k1 k2 k3 k4 k5 k6 k7 k8
    obtain ⟨i0, i1, i2, -⟩ := hh s₀ s₁
    obtain ⟨j0, j1⟩ := hf s₀ s₁
    obtain ⟨l0, l1, l2⟩ := hg s₀ s₁
    refine hN (H.pentagon h0 h1 rfl ?_ ?_ (k3.trans_eq l0.symm) (k4.trans_eq l1.symm) (k5.trans_eq l2.symm) (i1.trans_lt (k6.trans_eq i0.symm)) (k7.trans_eq i1.symm) (i2.trans_lt k8))
    · exact neg_of_mul_neg_right (a := q 0 0) (j0.trans_lt (by linarith only [k1])) p00.le
    · exact neg_of_mul_neg_right (a := q 1 1) (j1.trans_lt (by linarith only [k2])) p11.le
  have hGram : 0 < ⟪x 0 - x 6, x 0 - x 6⟫ * ⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫ ^ 2 := by
    obtain ⟨w, hw⟩ : ∃ w, w = ⟪x 1 - x 6, x 1 - x 6⟫ • (x 0 - x 6) + (-⟪x 0 - x 6, x 1 - x 6⟫) • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6) := ⟨_, rfl⟩
    have w0 : w ≠ 0 := fun k => by
      have : ⟪t 0, w⟫ = -⟪x 1 - x 6, x 1 - x 6⟫ := by rw [hw, comb, H.nt0, e1]; ring
      rw [k, inner_zero_right] at this; linarith
    have e : ⟪w, w⟫ = ⟪x 1 - x 6, x 1 - x 6⟫ * (⟪x 0 - x 6, x 0 - x 6⟫ * ⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫ ^ 2) := by
      nth_rewrite 1 [hw]
      rw [comb', hw, (hh _ _).1, (hh _ _).2.1]; ring
    exact pos_of_mul_pos_right ((real_inner_self_pos.2 w0).trans_eq e) L1.le
  have h3 := fun s₀ s₁ => (hh s₀ s₁).2.2.2
  simp only [h3] at hA hC
  clear hh hf hg h3 d0 d1 H
  have l0 : 0 < q 0 1 + q 0 2 - 1 := by
    have : 0 < (q 1 0 + q 1 1 + q 1 2 - 1) * (q 0 1 + q 0 2 - 1) := by linarith [mul_pos p11 R0]
    exact pos_of_mul_pos_right this R1.le
  have r0 : 0 < q 1 0 + q 1 2 - 1 := by
    have : 0 < (q 0 0 + q 0 1 + q 0 2 - 1) * (q 1 0 + q 1 2 - 1) := by linarith [mul_pos p00 R1]
    exact pos_of_mul_pos_right this R0.le
  have hΔ : q 0 0 * q 1 1 < (q 0 1 + q 0 2 - 1) * (q 1 0 + q 1 2 - 1) := by linarith
  generalize q 0 1 + q 0 2 - 1 = l at *
  generalize q 1 0 + q 1 2 - 1 = r at *
  generalize ⟪x 0 - x 6, x 0 - x 6⟫ = L₀ at *
  generalize ⟪x 1 - x 6, x 1 - x 6⟫ = L₁ at *
  generalize ⟪x 0 - x 6, x 1 - x 6⟫ = G₀₁ at *
  generalize ⟪x 0 - x 6, x 2 - x 6⟫ = G₀₂ at *
  generalize ⟪x 1 - x 6, x 2 - x 6⟫ = G₁₂ at *
  generalize ⟪g 0, x 1 - x 6⟫ = b₀₁ at *
  generalize ⟪g 1, x 0 - x 6⟫ = b₁₀ at *
  generalize ⟪g 2, x 0 - x 6⟫ = b₂₀ at *
  generalize ⟪g 2, x 1 - x 6⟫ = b₂₁ at *
  obtain ⟨S, eS⟩ : ∃ S, S = L₁ - G₀₁ := ⟨_, rfl⟩
  obtain ⟨T, eT⟩ : ∃ T, T = L₀ - G₀₁ := ⟨_, rfl⟩
  have S0 : 0 < S := by linarith
  have T0 : 0 < T := by linarith
  have hD : 0 < L₀ * L₁ - G₀₁ ^ 2 := hGram
  refine ⟨?_, hD⟩
  rw [← eS, ← eT]
  by_contra! hP
  have hZ : 0 ≤ -(S * G₀₂ + T * G₁₂) := by linarith only [mul_nonneg S0.le (neg_nonneg.2 h02), mul_nonneg T0.le (neg_nonneg.2 h12)]
  have I1 : S * L₀ + T * G₀₁ = L₀ * L₁ - G₀₁ ^ 2 := by rw [eS, eT]; ring
  have I2 : S * G₀₁ + T * L₁ = L₀ * L₁ - G₀₁ ^ 2 := by rw [eS, eT]; ring
  have P1 : 0 < (S * G₀₁ + T * L₁) - (q 0 0 * (S * L₀ + T * G₀₁) + q 0 1 * (S * G₀₁ + T * L₁) + q 0 2 * (S * G₀₂ + T * G₁₂)) := by rw [I1, I2]; linarith
  have P2 : 0 < (q 0 0 * (S * L₀ + T * G₀₁) + q 0 1 * (S * G₀₁ + T * L₁) + q 0 2 * (S * G₀₂ + T * G₁₂)) - (S * G₀₂ + T * G₁₂) := by
    rw [I1, I2]; linarith only [mul_pos p00 hD, mul_pos p01 hD, mul_nonneg (sub_nonneg.2 hq) hZ]
  have hl : S * l < T * q 0 0 → False := fun k =>
    hB (q 0 0) l p00 l0 (by ring) hΔ (by linarith only [g0]) g2 (by rw [eS, eT] at k; linarith only [k])
  have hl' : T * q 0 0 ≤ S * l := not_lt.1 hl
  have g0' : 0 < r * 1 + q 1 1 * b₀₁ := by
    refine pos_of_mul_pos_right (a := l) ?_ l0.le
    linarith only [hΔ, mul_pos p11 g0]
  have g1' : 0 < q 0 0 * b₁₀ + l * 1 := by
    refine pos_of_mul_pos_right (a := r) ?_ r0.le
    linarith only [hΔ, mul_pos p00 g1]
  have g0'' : 0 < q 0 0 * 1 + l * b₀₁ := by linarith only [g0]
  have g1'' : 0 < r * b₁₀ + q 1 1 * 1 := by linarith only [g1]
  rcases lt_trichotomy (S * q 1 1) (T * r) with k | k | k
  · obtain ⟨ε, ε0, w1, w2, w3⟩ := small (B₁ := -q 1 1) (B₂ := G₀₁ - (q 0 0 * L₀ + q 0 1 * G₀₁ + q 0 2 * G₀₂)) (B₃ := q 0 0 * L₀ + q 0 1 * G₀₁ + q 0 2 * G₀₂ - G₀₂) (sub_pos.2 k) P1 P2
    have c1 : 0 ≤ T * r - (S + ε) * q 1 1 := by linarith only [w1]
    have c2 : 0 < (S + ε) * l - T * q 0 0 := by linarith only [hl', mul_pos ε0 l0]
    refine hC (S + ε) T (by linarith only [L1, h01, eS, ε0]) T0 (by linarith only [c2]) (by linarith only [w1]) (cone hΔ g0'' g0' c1 c2)
      (cone hΔ g1' g1'' c1 c2) (cone hΔ g2 g2' c1 c2) ?_ (by linarith only [w2]) (by linarith only [w3])
    have := mul_pos ε0 T0
    rw [eT] at this
    linarith only [I1, I2, this]
  · have c2 : 0 < S * l - T * q 0 0 := by
      refine pos_of_mul_pos_right (a := q 1 1) ?_ p11.le
      have := mul_pos T0 (sub_pos.2 hΔ)
      linarith only [this, congrArg (· * l) k]
    have c1 : 0 ≤ T * r - S * q 1 1 := by linarith only [k]
    exact hA S T S0 T0 (by linarith only [c2]) k (cone hΔ g1' g1'' c1 c2) (cone hΔ g2 g2' c1 c2) (by linarith only [I1, I2])
      (.inr ⟨by linarith only [I1, I2, P1], by linarith only [P2]⟩)
  · have k' : r * L₀ + q 1 1 * G₀₁ < r * G₀₁ + q 1 1 * L₁ := by rw [eS, eT] at k; linarith only [k]
    exact hA r (q 1 1) r0 p11 (by linarith only [hΔ]) (by ring) g1'' g2' k'.le (.inl k')

/-! ## All normals of the faces `x 0`, `x 4`, `x 5` and so on have positive products with the edges at the tip -/

/-- The six products are positive. -/
structure Pos (x : Fin 7 → ℝ³) (g : Fin 3 → ℝ³) : Prop where
  b01 : 0 < ⟪g 0, x 1 - x 6⟫
  b02 : 0 < ⟪g 0, x 2 - x 6⟫
  b10 : 0 < ⟪g 1, x 0 - x 6⟫
  b12 : 0 < ⟪g 1, x 2 - x 6⟫
  b20 : 0 < ⟪g 2, x 0 - x 6⟫
  b21 : 0 < ⟪g 2, x 1 - x 6⟫

theorem Pos.swap (P : Pos x g) : Pos (x ∘ ![1, 0, 2, 4, 3, 5, 6]) (g ∘ ![1, 0, 2]) := ⟨P.b10, P.b12, P.b01, P.b02, P.b21, P.b20⟩

theorem Pos.cycle (P : Pos x g) : Pos (x ∘ ![1, 2, 0, 4, 5, 3, 6]) (g ∘ ![1, 2, 0]) := ⟨P.b12, P.b10, P.b21, P.b20, P.b01, P.b02⟩

theorem not_swap (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : ¬ IsLocallyRupert (Finset.univ.image (x ∘ ![1, 0, 2, 4, 3, 5, 6])) := by rwa [image_comp _ (by decide)]

theorem not_cycle (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : ¬ IsLocallyRupert (Finset.univ.image (x ∘ ![1, 2, 0, 4, 5, 3, 6])) := by rwa [image_comp _ (by decide)]

theorem Cap.sum_le' (H : Cap x q t f) (hN : ¬ Opens x) :
    q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1) + q 1 1 / (q 1 0 + q 1 1 + q 1 2 - 1) + q 2 2 / (q 2 0 + q 2 1 + q 2 2 - 1) ≤ 1 := not_lt.1 fun h => hN (H.triangle' h)

theorem Cap.sum_le (H : Cap x q t f) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1) + q 1 1 / (q 1 0 + q 1 1 + q 1 2 - 1) + q 2 2 / (q 2 0 + q 2 1 + q 2 2 - 1) ≤ 1 :=
  H.sum_le' (not_opens hN)

theorem Cap.two' (H : Cap x q t f) (hN : ¬ Opens x) :
    q 0 0 * (q 1 0 + q 1 1 + q 1 2 - 1) + q 1 1 * (q 0 0 + q 0 1 + q 0 2 - 1) < (q 0 0 + q 0 1 + q 0 2 - 1) * (q 1 0 + q 1 1 + q 1 2 - 1) := by
  have h := H.sum_le' hN
  obtain ⟨⟨R0, R1, R2⟩, -⟩ := H.excess
  have h2 := div_pos H.pos.2.2.2.2 R2
  have h3 : q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1) + q 1 1 / (q 1 0 + q 1 1 + q 1 2 - 1) < 1 := by linarith
  rw [div_add_div _ _ R0.ne' R1.ne', div_lt_one (mul_pos R0 R1)] at h3
  linarith only [h3]

theorem Cap.two (H : Cap x q t f) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    q 0 0 * (q 1 0 + q 1 1 + q 1 2 - 1) + q 1 1 * (q 0 0 + q 0 1 + q 0 2 - 1) < (q 0 0 + q 0 1 + q 0 2 - 1) * (q 1 0 + q 1 1 + q 1 2 - 1) :=
  H.two' (not_opens hN)

theorem Cap.one' (H : Cap x q t f) (hN : ¬ Opens x) : 1 < q 0 1 + q 0 2 := by
  have h := H.two' hN
  obtain ⟨⟨R0, R1, -⟩, -⟩ := H.excess
  have : 0 < (q 1 0 + q 1 1 + q 1 2 - 1) * (q 0 1 + q 0 2 - 1) := by linarith only [h, mul_pos H.pos.2.1.2.1 R0]
  linarith [pos_of_mul_pos_right this R1.le]

theorem Cap.one (H : Cap x q t f) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : 1 < q 0 1 + q 0 2 :=
  H.one' (not_opens hN)

theorem Solid.tips (H : Solid x q t f g) (P : Pos x g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0 ∧ ⟪x 0 - x 6, x 2 - x 6⟫ ≤ 0 ∧ ⟪x 1 - x 6, x 2 - x 6⟫ ≤ 0 :=
  have h := H.tip_view (H.one hN) P.b10 P.b20 hN
  ⟨h.1, h.2, (H.cycle.tip_view (H.cycle.one (not_cycle hN)) P.cycle.b10 P.cycle.b20 (not_cycle hN)).1⟩

theorem Solid.lt_one (H : Solid x q t f g) (P : Pos x g) : q 0 2 < 1 := by
  have h : ⟪g 2, x 3 - x 6⟫ = 1 := (same H.g2 (i := 2) (by decide) (by decide)).trans H.ng2
  rw [H.a0, comb, H.ng2] at h
  linarith [mul_pos H.pos.1.1 P.b20, mul_pos H.pos.1.2.1 P.b21]

theorem Solid.lt_one' (H : Solid x q t f g) (P : Pos x g) : q 0 1 < 1 := by
  have h : ⟪g 1, x 3 - x 6⟫ = 1 := (same H.g1 (i := 1) (by decide) (by decide)).trans H.ng1
  rw [H.a0, comb, H.ng1] at h
  linarith [mul_pos H.pos.1.1 P.b10, mul_pos H.pos.1.2.2 P.b12]

/-- The conclusion of `Solid.pair` if all products are positive. -/
theorem Solid.row' (H : Solid x q t f g) (P : Pos x g) (h1 : ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0) (h2 : ⟪x 0 - x 6, x 2 - x 6⟫ ≤ 0) (h3 : ⟪x 1 - x 6, x 2 - x 6⟫ ≤ 0) (hN : ¬ Opens x) :
    q 0 2 * -((⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫) * ⟪x 0 - x 6, x 2 - x 6⟫ + (⟪x 0 - x 6, x 0 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫) * ⟪x 1 - x 6, x 2 - x 6⟫) ≤
      (q 0 0 + q 0 1 - 1) * (⟪x 0 - x 6, x 0 - x 6⟫ * ⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫ ^ 2) ∧
    0 < ⟪x 0 - x 6, x 0 - x 6⟫ * ⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫ ^ 2 := by
  have l := H.one' hN
  have r := H.swap.one' (not_swap' hN)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at r
  obtain ⟨⟨p0, -⟩, ⟨-, p1, -⟩, -⟩ := H.pos
  have l' := sub_pos.2 l
  have r' := sub_pos.2 r
  exact H.pair h1 h2 h3 (H.lt_one P).le (H.two' hN) (add_pos p0 (mul_pos l' P.b01)) (add_pos (mul_pos r' P.b10) p1) (add_pos (mul_pos p0 P.b20) (mul_pos l' P.b21))
    (add_pos (mul_pos r' P.b20) (mul_pos p1 P.b21)) hN

theorem Solid.row (H : Solid x q t f g) (P : Pos x g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    q 0 2 * -((⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫) * ⟪x 0 - x 6, x 2 - x 6⟫ + (⟪x 0 - x 6, x 0 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫) * ⟪x 1 - x 6, x 2 - x 6⟫) ≤
      (q 0 0 + q 0 1 - 1) * (⟪x 0 - x 6, x 0 - x 6⟫ * ⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫ ^ 2) ∧
    0 < ⟪x 0 - x 6, x 0 - x 6⟫ * ⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫ ^ 2 :=
  have h := H.tips P hN
  H.row' P h.1 h.2.1 h.2.2 (not_opens hN)

theorem Cap.one_le (H : Cap x q t f) (h1 : ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0) (h2 : ⟪x 0 - x 6, x 2 - x 6⟫ ≤ 0) (h3 : ⟪x 1 - x 6, x 2 - x 6⟫ ≤ 0)
    (h : q 0 2 * -((⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫) * ⟪x 0 - x 6, x 2 - x 6⟫ + (⟪x 0 - x 6, x 0 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫) * ⟪x 1 - x 6, x 2 - x 6⟫) ≤
      (q 0 0 + q 0 1 - 1) * (⟪x 0 - x 6, x 0 - x 6⟫ * ⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫ ^ 2) ∧
      0 < ⟪x 0 - x 6, x 0 - x 6⟫ * ⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫ ^ 2) : 1 ≤ q 0 0 + q 0 1 := by
  obtain ⟨k, hD⟩ := h
  have L0 : 0 ≤ ⟪x 0 - x 6, x 0 - x 6⟫ := real_inner_self_nonneg
  have L1 : 0 ≤ ⟪x 1 - x 6, x 1 - x 6⟫ := real_inner_self_nonneg
  have e := mul_nonneg H.pos.1.2.2.le (add_nonneg (mul_nonneg (sub_nonneg.2 (h1.trans L1)) (neg_nonneg.2 h2)) (mul_nonneg (sub_nonneg.2 (h1.trans L0)) (neg_nonneg.2 h3)))
  have : 0 ≤ (q 0 0 + q 0 1 - 1) * (⟪x 0 - x 6, x 0 - x 6⟫ * ⟪x 1 - x 6, x 1 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫ ^ 2) := by
    linarith only [k, e]
  linarith [nonneg_of_mul_nonneg_left this hD]

/-- **The coordinates.** -/
theorem Solid.coordinates' (H : Solid x q t f g) (P : Pos x g) (h1 : ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0) (h2 : ⟪x 0 - x 6, x 2 - x 6⟫ ≤ 0) (h3 : ⟪x 1 - x 6, x 2 - x 6⟫ ≤ 0) (hN : ¬ Opens x) : 1 ≤ q 0 0 + q 0 1 := by
  exact H.one_le h1 h2 h3 (H.row' P h1 h2 h3 hN)

theorem Solid.coordinates (H : Solid x q t f g) (P : Pos x g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : 1 ≤ q 0 0 + q 0 1 :=
  have h := H.tips P hN
  H.coordinates' P h.1 h.2.1 h.2.2 (not_opens hN)

/-- **The altitude.** -/
theorem Solid.altitude (H : Solid x q t f g) (P : Pos x g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {u : ℝ³} {s₀ s₁ : ℝ} (hu : u = s₀ • (x 0 - x 6) + s₁ • (x 1 - x 6))
    (h : ⟪u, x 0 - x 1⟫ = 0) (h0 : 0 < ⟪u, x 0 - x 6⟫) : 0 ≤ ⟪u, x 3 - x 0⟫ := by
  obtain ⟨k, hD⟩ := H.row P hN
  have c1 := real_inner_comm (x 0 - x 6) (x 1 - x 6)
  have w0 : ⟪u, x 0 - x 6⟫ = s₀ * ⟪x 0 - x 6, x 0 - x 6⟫ + s₁ * ⟪x 0 - x 6, x 1 - x 6⟫ := by rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left, c1]
  have w1 : ⟪u, x 1 - x 6⟫ = s₀ * ⟪x 0 - x 6, x 1 - x 6⟫ + s₁ * ⟪x 1 - x 6, x 1 - x 6⟫ := by rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have w2 : ⟪u, x 2 - x 6⟫ = s₀ * ⟪x 0 - x 6, x 2 - x 6⟫ + s₁ * ⟪x 1 - x 6, x 2 - x 6⟫ := by rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e : ⟪u, x 0 - x 6⟫ = ⟪u, x 1 - x 6⟫ := by
    rw [show x 0 - x 1 = (x 0 - x 6) - (x 1 - x 6) by abel, inner_sub_right] at h; linarith only [h]
  have w3 : ⟪u, x 3 - x 0⟫ = (q 0 0 + q 0 1 - 1) * ⟪u, x 0 - x 6⟫ + q 0 2 * ⟪u, x 2 - x 6⟫ := by
    rw [show x 3 - x 0 = (x 3 - x 6) - (x 0 - x 6) by abel, inner_sub_right, H.a0, comb, ← e]; ring
  rw [w3, w2]
  rw [w0] at h0 e ⊢
  rw [w1] at e
  generalize ⟪x 0 - x 6, x 0 - x 6⟫ = L₀ at *
  generalize ⟪x 1 - x 6, x 1 - x 6⟫ = L₁ at *
  generalize ⟪x 0 - x 6, x 1 - x 6⟫ = G₀₁ at *
  generalize ⟪x 0 - x 6, x 2 - x 6⟫ = G₀₂ at *
  generalize ⟪x 1 - x 6, x 2 - x 6⟫ = G₁₂ at *
  obtain ⟨D, eD⟩ : ∃ D, D = L₀ * L₁ - G₀₁ ^ 2 := ⟨_, rfl⟩
  obtain ⟨I, eI⟩ : ∃ I, I = s₀ * L₀ + s₁ * G₀₁ := ⟨_, rfl⟩
  have a0 : D * s₀ = I * (L₁ - G₀₁) := by rw [eD, eI]; linear_combination G₀₁ * e
  have a1 : D * s₁ = I * (L₀ - G₀₁) := by rw [eD, eI]; linear_combination (-L₀) * e
  rw [← eD] at k hD
  rw [← eI] at h0 ⊢
  refine nonneg_of_mul_nonneg_right (a := D) ?_ hD
  have := mul_nonneg h0.le (sub_nonneg.2 k)
  linear_combination this - q 0 2 * G₀₂ * a0 - q 0 2 * G₁₂ * a1

/-- The tilt of the plane of `x 3`, `x 4`, `x 5`. The numbers `H₀`, `H₁`, `H₂` are the products of its normal with the edges at the tip. -/
theorem tilt {R c y z H₀ H₁ H₂ d a b : ℝ} (hR : 0 < R) (eR : R = d + a + b - 1) (hc : c = d / R) (hy : y = a / R) (hz : z = b / R) (h : d * H₀ + a * H₁ + b * H₂ = 1)
    (h1 : H₁ < 1) (h2 : H₂ < 1) (c1 : c < 1) (y0 : 1 - c < y) (z0 : 1 - c < z) (y1 : y ≤ 1) (z1 : z ≤ 1) :
    1 - c * H₀ / (1 - c) < H₁ + H₂ ∧ H₁ + H₂ ≤ 1 + c * (1 - H₀) := by
  have e : c * (1 - H₀) + y * (1 - H₁) + z * (1 - H₂) = 1 := by
    rw [hc, hy, hz]; field_simp; linarith
  have q := sub_pos.2 c1
  refine ⟨?_, ?_⟩
  · rw [sub_lt_comm, lt_div_iff₀ q]
    linarith [mul_pos (sub_pos.2 y0) (sub_pos.2 h1), mul_pos (sub_pos.2 z0) (sub_pos.2 h2)]
  · linarith [mul_nonneg (sub_nonneg.2 y1) (sub_pos.2 h1).le, mul_nonneg (sub_nonneg.2 z1) (sub_pos.2 h2).le]

/-! ## Normalized normals -/

theorem scale {s : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x s m) {c : ℝ} (hc : 0 < c) : IsOuterNormal x s (c • m) := fun i hi j => by
  simp only [real_inner_smul_left]
  exact ⟨fun hj => by rw [(h i hi j).1 hj], fun hj => mul_lt_mul_of_pos_left ((h i hi j).2 hj) hc⟩

theorem normal_tip {s : Finset (Fin 7)} (h : ∃ m, IsOuterNormal x s m) (i : Fin 7) (h6 : 6 ∈ s) (hi : i ∉ s) : ∃ m, IsOuterNormal x s m ∧ ⟪m, x i - x 6⟫ = -1 := by
  obtain ⟨m, hm⟩ := h
  have k := inner_lt hm h6 hi
  refine ⟨(-⟪m, x i - x 6⟫)⁻¹ • m, scale hm (inv_pos.2 (neg_pos.2 k)), ?_⟩
  rw [real_inner_smul_left, inv_neg, neg_mul, inv_mul_cancel₀ k.ne]

theorem normal_top {s : Finset (Fin 7)} (h : ∃ m, IsOuterNormal x s m) (i : Fin 7) (h6 : 6 ∉ s) (hi : i ∈ s) : ∃ m, IsOuterNormal x s m ∧ ⟪m, x i - x 6⟫ = 1 := by
  obtain ⟨m, hm⟩ := h
  have k : 0 < ⟪m, x i - x 6⟫ := by rw [inner_sub_right]; exact sub_pos.2 ((hm i hi 6).2 h6)
  exact ⟨(⟪m, x i - x 6⟫)⁻¹ • m, scale hm (inv_pos.2 k), by rw [real_inner_smul_left, inv_mul_cancel₀ k.ne']⟩

/-- The coordinates in the form of a sum. -/
def Coordinates (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) : Prop := ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)

theorem exists_cap (h : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) (hq : Coordinates x q) : ∃ t f, Cap x q t f := by
  obtain ⟨t0, a0, b0⟩ := normal_tip (h {1, 2, 6} (by decide)) 0 (by decide) (by decide)
  obtain ⟨t1, a1, b1⟩ := normal_tip (h {0, 2, 6} (by decide)) 1 (by decide) (by decide)
  obtain ⟨t2, a2, b2⟩ := normal_tip (h {0, 1, 6} (by decide)) 2 (by decide) (by decide)
  obtain ⟨f0, a3, b3⟩ := normal_top (h {1, 2, 3} (by decide)) 1 (by decide) (by decide)
  obtain ⟨f1, a4, b4⟩ := normal_top (h {0, 2, 4} (by decide)) 2 (by decide) (by decide)
  obtain ⟨f2, a5, b5⟩ := normal_top (h {0, 1, 5} (by decide)) 0 (by decide) (by decide)
  have k0 := hq 0
  have k1 := hq 1
  have k2 := hq 2
  rw [Fin.sum_univ_three] at k0 k1 k2
  exact ⟨![t0, t1, t2], ![f0, f1, f2], a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5, k0, k1, k2⟩

theorem exists_solid (h : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : Coordinates x q) : ∃ t f g, Solid x q t f g := by
  obtain ⟨t, f, H⟩ := exists_cap (fun s hs => h s (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; tauto)) hq
  obtain ⟨g0, a0, b0⟩ := normal_top (h {0, 4, 5} (by decide)) 0 (by decide) (by decide)
  obtain ⟨g1, a1, b1⟩ := normal_top (h {1, 3, 5} (by decide)) 1 (by decide) (by decide)
  obtain ⟨g2, a2, b2⟩ := normal_top (h {2, 3, 4} (by decide)) 2 (by decide) (by decide)
  exact ⟨t, f, ![g0, g1, g2], H, a0, a1, a2, b0, b1, b2⟩

theorem Solid.positive (H : Solid x q t f g) (h : ∀ s ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x s m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫) :
    Pos x g :=
  ⟨h _ (by decide) _ H.g0 1 (by decide), h _ (by decide) _ H.g0 2 (by decide), h _ (by decide) _ H.g1 0 (by decide), h _ (by decide) _ H.g1 2 (by decide), h _ (by decide) _ H.g2 0 (by decide),
    h _ (by decide) _ H.g2 1 (by decide)⟩

theorem cramer (p q r v : ℝ³) : det3 p q r • v = det3 v q r • p + det3 p v r • q + det3 p q v • r := by
  ext i
  fin_cases i <;> simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem exists_coordinates (h : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) : ∃ q, Coordinates x q := by
  obtain ⟨t0, a0, b0⟩ := normal_tip (h {1, 2, 6} (by decide)) 0 (by decide) (by decide)
  obtain ⟨t1, a1, b1⟩ := normal_tip (h {0, 2, 6} (by decide)) 1 (by decide) (by decide)
  obtain ⟨t2, a2, b2⟩ := normal_tip (h {0, 1, 6} (by decide)) 2 (by decide) (by decide)
  have hD : det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) ≠ 0 := fun k => by
    have := gram t0 t1 t2 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)
    rw [k, b0, b1, b2, inner_eq a0 (i := 6) (j := 1) (by decide) (by decide), inner_eq a0 (i := 6) (j := 2) (by decide) (by decide), inner_eq a1 (i := 6) (j := 0) (by decide) (by decide),
      inner_eq a1 (i := 6) (j := 2) (by decide) (by decide), inner_eq a2 (i := 6) (j := 0) (by decide) (by decide), inner_eq a2 (i := 6) (j := 1) (by decide) (by decide)] at this
    norm_num at this
  have key : ∀ v : ℝ³, ∃ c : Fin 3 → ℝ, v = ∑ j, c j • (![x 0, x 1, x 2] j - x 6) := fun v => by
    refine ⟨![(det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6))⁻¹ * det3 v (x 1 - x 6) (x 2 - x 6), (det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6))⁻¹ * det3 (x 0 - x 6) v (x 2 - x 6),
      (det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6))⁻¹ * det3 (x 0 - x 6) (x 1 - x 6) v], ?_⟩
    rw [Fin.sum_univ_three]
    change v = (_ * _) • (x 0 - x 6) + (_ * _) • (x 1 - x 6) + (_ * _) • (x 2 - x 6)
    rw [mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add, ← cramer, smul_smul, inv_mul_cancel₀ hD, one_smul]
  choose c hc using fun i => key (![x 3, x 4, x 5] i - x 6)
  exact ⟨c, hc⟩

/-- The six orders of the three indices. -/
theorem six_of {N : (Fin 7 → ℝ³) → Prop} (hs : ∀ {x}, N x → N (x ∘ ![1, 0, 2, 4, 3, 5, 6])) (hc : ∀ {x}, N x → N (x ∘ ![1, 2, 0, 4, 5, 3, 6])) {C : (Fin 7 → ℝ³) → (Fin 3 → Fin 3 → ℝ) → Prop} (h : ∀ {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}, Solid x q t f g → Pos x g → N x → C x q)
    (H : Solid x q t f g) (P : Pos x g) (hN : N x) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    C ![![x 0, x 1, x 2] i, ![x 0, x 1, x 2] j, ![x 0, x 1, x 2] k, ![x 3, x 4, x 5] i, ![x 3, x 4, x 5] j, ![x 3, x 4, x 5] k, x 6] (fun l m => q (![i, j, k] l) (![i, j, k] m)) := by
  have e : ∀ {y y' : Fin 7 → ℝ³} {r r' : Fin 3 → Fin 3 → ℝ}, C y r → (∀ i, y i = y' i) → (∀ i j, r i j = r' i j) → C y' r' := fun h h1 h2 => by
    rwa [← funext h1, ← funext fun i => funext (h2 i)]
  have s1 := H.cycle
  have p1 := P.cycle
  have n1 := hc hN
  fin_cases i <;> fin_cases j <;> fin_cases k <;> (try exact absurd rfl hij) <;> (try exact absurd rfl hjk) <;> (try exact absurd rfl hik)
  · exact e (h H P hN) (fun i => by fin_cases i <;> rfl) (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
  · exact e (h s1.cycle.swap p1.cycle.swap (hs (hc n1))) (fun i => by fin_cases i <;> rfl) (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
  · exact e (h H.swap P.swap (hs hN)) (fun i => by fin_cases i <;> rfl) (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
  · exact e (h s1 p1 n1) (fun i => by fin_cases i <;> rfl) (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
  · exact e (h s1.cycle p1.cycle (hc n1)) (fun i => by fin_cases i <;> rfl) (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
  · exact e (h s1.swap p1.swap (hs n1)) (fun i => by fin_cases i <;> rfl) (fun i j => by fin_cases i <;> fin_cases j <;> rfl)

theorem six {C : (Fin 7 → ℝ³) → (Fin 3 → Fin 3 → ℝ) → Prop} (h : ∀ {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}, Solid x q t f g → Pos x g → ¬ IsLocallyRupert (Finset.univ.image x) → C x q)
    (H : Solid x q t f g) (P : Pos x g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    C ![![x 0, x 1, x 2] i, ![x 0, x 1, x 2] j, ![x 0, x 1, x 2] k, ![x 3, x 4, x 5] i, ![x 3, x 4, x 5] j, ![x 3, x 4, x 5] k, x 6] (fun l m => q (![i, j, k] l) (![i, j, k] m)) :=
  six_of (N := fun x => ¬ IsLocallyRupert (Finset.univ.image x)) not_swap not_cycle h H P hN i j k hij hjk hik

/-- All inequalities for the coordinates, in one order of the indices. -/
theorem Solid.bounds (H : Solid x q t f g) (P : Pos x g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    0 < q 0 0 + q 0 1 + q 0 2 - 1 ∧ 1 ≤ q 0 0 + q 0 1 ∧ q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1) < 1 ∧ q 2 2 / (q 2 0 + q 2 1 + q 2 2 - 1) < q 0 2 / (q 0 0 + q 0 1 + q 0 2 - 1) ∧
      1 - q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1) < q 0 2 / (q 0 0 + q 0 1 + q 0 2 - 1) ∧ q 0 2 / (q 0 0 + q 0 1 + q 0 2 - 1) ≤ 1 := by
  obtain ⟨⟨R0, R1, R2⟩, ⟨-, c02⟩, -⟩ := H.excess
  have l := H.one hN
  have k := H.coordinates P hN
  have m := H.lt_one' P
  refine ⟨R0, k, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_one R0]; linarith
  · rw [div_lt_div_iff₀ R2 R0]; linarith
  · rw [sub_lt_iff_lt_add, ← add_div, one_lt_div R0]; linarith only [m]
  · rw [div_le_one R0]; linarith

/-! ## Upper bounds for the products of the edges at the tip -/

/-- The products are bounded by the shape: `c₀ = q 0 0 / R 0`. -/
theorem Solid.ratio (H : Solid x q t f g) (P : Pos x g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    -⟪x 0 - x 6, x 2 - x 6⟫ ≤ q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1) / (1 - q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1)) * ⟪x 0 - x 6, x 0 - x 6⟫ ∧
    -⟪x 1 - x 6, x 2 - x 6⟫ ≤ q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1) / (1 - q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1)) * ⟪x 1 - x 6, x 1 - x 6⟫ := by
  obtain ⟨h1, h2, h3⟩ := H.tips P hN
  obtain ⟨k, hD⟩ := H.row P hN
  obtain ⟨R0, -, c1, -, y, -⟩ := H.bounds P hN
  have l := H.one hN
  have p0 := H.pos.1.1
  have p2 := H.pos.1.2.2
  have L0 : 0 ≤ ⟪x 0 - x 6, x 0 - x 6⟫ := real_inner_self_nonneg
  have L1 : 0 ≤ ⟪x 1 - x 6, x 1 - x 6⟫ := real_inner_self_nonneg
  have e : q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1) / (1 - q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1)) = q 0 0 / (q 0 1 + q 0 2 - 1) := by
    have : q 0 1 + q 0 2 - 1 ≠ 0 := (sub_pos.2 l).ne'
    have e : 1 - q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1) = (q 0 1 + q 0 2 - 1) / (q 0 0 + q 0 1 + q 0 2 - 1) := by field_simp; ring
    rw [e, div_div_div_cancel_right₀ R0.ne']
  have m : q 0 1 < 1 := H.lt_one' P
  rw [e]
  have l' := sub_pos.2 l
  generalize ⟪x 0 - x 6, x 0 - x 6⟫ = L₀ at *
  generalize ⟪x 1 - x 6, x 1 - x 6⟫ = L₁ at *
  generalize ⟪x 0 - x 6, x 1 - x 6⟫ = G₀₁ at *
  generalize ⟪x 0 - x 6, x 2 - x 6⟫ = G₀₂ at *
  generalize ⟪x 1 - x 6, x 2 - x 6⟫ = G₁₂ at *
  obtain ⟨a, rfl⟩ : ∃ a, G₀₁ = -a := ⟨-G₀₁, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, G₀₂ = -b := ⟨-G₀₂, by ring⟩
  obtain ⟨c, rfl⟩ : ∃ c, G₁₂ = -c := ⟨-G₁₂, by ring⟩
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith only [h2]
  have hc : 0 ≤ c := by linarith
  obtain ⟨D, eD⟩ : ∃ D, D = L₀ * L₁ - (-a) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Z, eZ⟩ : ∃ Z, Z = (L₁ + a) * b + (L₀ + a) * c := ⟨_, rfl⟩
  rw [← eD] at k hD
  have k1 : q 0 2 * Z ≤ (q 0 0 + q 0 1 - 1) * D := by rw [eZ]; linarith only [k]
  have Z0 : 0 ≤ Z := by rw [eZ]; positivity
  -- the ratio `Z / D` is at most `q 0 0 / (q 0 1 + q 0 2 - 1)`
  have k2 : (q 0 1 + q 0 2 - 1) * Z ≤ q 0 0 * D := by
    linarith only [k1, mul_nonneg (sub_pos.2 m).le Z0, mul_nonneg (sub_pos.2 m).le hD.le]
  have z0 : b * D ≤ Z * L₀ := by
    have : 0 ≤ a * b * L₀ + (L₀ + a) * c * L₀ + b * a ^ 2 := by positivity
    rw [eD, eZ]; linarith only [this]
  have z1 : c * D ≤ Z * L₁ := by
    have : 0 ≤ a * c * L₁ + (L₁ + a) * b * L₁ + c * a ^ 2 := by positivity
    rw [eD, eZ]; linarith
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ l', neg_neg]
    refine le_of_mul_le_mul_right ?_ hD
    linarith [mul_le_mul_of_nonneg_left z0 l'.le, mul_le_mul_of_nonneg_right k2 L0]
  · rw [div_mul_eq_mul_div, le_div_iff₀ l', neg_neg]
    refine le_of_mul_le_mul_right ?_ hD
    linarith [mul_le_mul_of_nonneg_left z1 l'.le, mul_le_mul_of_nonneg_right k2 L1]

theorem quarter {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (h : a + 2 * b ≤ 1) : a / (1 - a) * (b / (1 - b)) ≤ 1 / 4 := by
  have h1 : 0 < 1 - a := by linarith
  have h2 : 0 < 1 - b := by linarith only [ha, hab, h]
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos h1 h2) (by norm_num)]
  linarith only [h, mul_nonneg ha.le (sub_nonneg.2 h), mul_nonneg h1.le (show 0 ≤ 1 - 3 * a by linarith only [hab, h])]

/-- The angle is at most 120 degrees. -/
theorem angle_le {A B a c₀ c₁ c₂ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 ≤ a) (h0 : 0 < c₀) (h1 : 0 < c₁) (h2 : 0 < c₂) (hs : c₀ + c₁ + c₂ ≤ 1)
    (b1 : a ≤ c₁ / (1 - c₁) * B ^ 2) (b2 : a ≤ c₂ / (1 - c₂) * B ^ 2) (a1 : a ≤ c₀ / (1 - c₀) * A ^ 2) (a2 : a ≤ c₂ / (1 - c₂) * A ^ 2) : a ≤ 1 / 2 * (A * B) := by
  have key : ∀ r s : ℝ, a ≤ r * B ^ 2 → a ≤ s * A ^ 2 → r * s ≤ 1 / 4 → a ≤ 1 / 2 * (A * B) := fun r s h3 h4 h5 => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_le_mul h3 h4 ha (ha.trans h3)
    have := mul_le_mul_of_nonneg_right h5 (sq_nonneg (A * B))
    linarith
  rcases le_total c₀ c₁ with h | h <;> rcases le_total c₁ c₂ with h' | h' <;> rcases le_total c₀ c₂ with h'' | h''
  · exact key _ _ b1 a1 (by rw [mul_comm]; exact quarter h0 h (by linarith only [hs, h']))
  · exact key _ _ b1 a1 (by rw [mul_comm]; exact quarter h0 h (by linarith only [hs, h']))
  · exact key _ _ b2 a1 (by rw [mul_comm]; exact quarter h0 h'' (by linarith))
  · exact key _ _ b2 a1 (quarter h2 h'' (by linarith))
  · exact key _ _ b1 a1 (quarter h1 h (by linarith only [hs, h'']))
  · exact key _ _ b1 a2 (quarter h1 h' (by linarith only [hs, h'']))
  · exact key _ _ b2 a2 (by have e : c₂ = c₁ := by linarith only [h, h', h'']
                            subst e; exact quarter h2 le_rfl (by linarith only [hs, h]))
  · exact key _ _ b1 a2 (by rw [mul_comm]; exact quarter h2 h' (by linarith))

/-! ## The view from `x 2` to `x 4` -/

theorem det_two (p q r : ℝ³) (a b c a' b' c' : ℝ) : det3 r (-(a • p + b • q + c • r)) (a' • p + b' • q + c' • r) = (b * a' - a * b') * det3 p q r := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring

/-- **The view along the line from `x 2` to `x 4`.** Both are at the same place in the picture, and a small tilt hides `x 2`. The outline is the tip, `x 1`, `x 3`, `x 4`, `x 0`. -/
theorem Solid.doubled_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (b10 : 0 < ⟪g 1, x 0 - x 6⟫) (h12 : q 1 2 < 1) (hs : 1 ≤ q 1 1 + q 1 2)
    (k0 : 0 < ⟪x 0 - x 6, x 4 - x 2⟫) (k1 : ⟪x 3 - x 6, x 4 - x 2⟫ < ⟪x 4 - x 6, x 4 - x 2⟫) (k2 : ⟪x 1 - x 6, x 4 - x 2⟫ < ⟪x 3 - x 6, x 4 - x 2⟫) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨p00, p01, -⟩, ⟨p10, p11, -⟩, -⟩ := H.pos
  obtain ⟨⟨R0, R1, -⟩, ⟨c01, -⟩, ⟨c10, -⟩, -⟩ := H.excess
  have u0 : x 4 - x 2 ≠ 0 := fun k => by rw [k, inner_zero_right] at k0; exact lt_irrefl _ k0
  have eu : x 4 - x 2 = q 1 0 • (x 0 - x 6) + q 1 1 • (x 1 - x 6) + (q 1 2 - 1) • (x 2 - x 6) := by
    rw [show x 4 - x 2 = (x 4 - x 6) - (x 2 - x 6) by abel, H.a1]; module
  have b12 := (less H.g1 (i := 1) (j := 2) (by decide) (by decide)).trans_eq H.ng1
  have v0 : ⟪t 0, x 4 - x 2⟫ = -q 1 0 := by rw [eu, comb, H.nt0, e1, e2]; ring
  have v1 : ⟪t 1, x 4 - x 2⟫ = -q 1 1 := by rw [eu, comb, H.nt1, e3, e4]; ring
  have v2 : ⟪t 2, x 4 - x 2⟫ = 1 - q 1 2 := by rw [eu, comb, H.nt2, e5, e6]; ring
  have w1 : 0 < ⟪g 1, x 4 - x 2⟫ := by
    rw [eu, comb, H.ng1]
    linarith only [hs, mul_pos p10 b10, mul_pos (sub_pos.2 h12) (sub_pos.2 b12)]
  have w0 : 0 < ⟪g 0, x 4 - x 2⟫ := by rw [inner_sub_right]; exact sub_pos.2 ((H.g0 4 (by decide) 2).2 (by decide))
  have w3 : 0 < ⟪h, x 4 - x 2⟫ := by rw [inner_sub_right]; exact sub_pos.2 ((hh 4 (by decide) 2).2 (by decide))
  have w4 : ⟪f 0, x 4 - x 2⟫ < 0 := inner_lt H.f0 (by decide) (by decide)
  have w5 : ⟪f 1, x 4 - x 2⟫ = 0 := inner_eq H.f1 (by decide) (by decide)
  have w6 : ⟪g 2, x 4 - x 2⟫ = 0 := inner_eq H.g2 (by decide) (by decide)
  have Δ : 0 < q 0 1 * q 1 0 - q 0 0 * q 1 1 := by
    have := mul_lt_mul'' c01 c10 (mul_pos R0 p11).le (mul_pos R1 p00).le
    refine pos_of_mul_pos_right (a := (q 0 0 + q 0 1 + q 0 2 - 1) * (q 1 0 + q 1 1 + q 1 2 - 1)) ?_ (mul_pos R0 R1).le
    linarith only [this]
  obtain ⟨-, m2, -, -, -, m6, m7, -⟩ := H.sides hD (x 4 - x 2) (-(x 2 - x 6))
  refine rim5' (v := -(x 2 - x 6)) H.injective u0 6 1 3 4 0 (by decide) (m7 (.inl (by linarith only [h12, v2]))
    (.inl (by linarith only [p10, v0]))) (m2 (.inl w1) (.inl w4))
    ⟨h, g 2, _, _, hh, H.g2, by decide, ?_, .inl w3, .inr ⟨w6, by rw [inner_neg_right, H.ng2]; norm_num⟩⟩
    (m6 (.inl w0) (.inr ⟨w5, by rw [inner_neg_right, H.nf1]; norm_num⟩))
    ⟨t 2, t 1, _, _, H.t2, H.t1, by decide, ?_, .inl (by linarith), .inl (by linarith only [h12, hs, v1])⟩ ?_ k2 k1
  · refine orient (p := x 2 - x 3) (q := x 6 - x 3) (inner_eq hh (by decide) (by decide)) (inner_eq H.g2 (by decide) (by decide)) (mul_pos ?_ ?_)
    · rw [inner_eq H.g2 (i := 3) (j := 2) (by decide) (by decide), mul_zero, sub_zero]
      exact mul_pos_of_neg_of_neg (inner_lt hh (by decide) (by decide)) (inner_lt H.g2 (by decide) (by decide))
    · have e : det3 (x 2 - x 3) (x 6 - x 3) (x 4 - x 3) = det3 (x 2 - x 6) (-(x 3 - x 6)) (x 4 - x 6) := by
        simp only [det3, PiLp.sub_apply, PiLp.neg_apply]; ring
      rw [e, H.a0, H.a1, det_two]
      exact mul_pos Δ hD
  · refine orient (p := x 1 - x 6) (q := x 2 - x 6) (inner_eq H.t2 (by decide) (by decide)) (inner_eq H.t1 (by decide) (by decide)) ?_
    have : det3 (x 1 - x 6) (x 2 - x 6) (x 6 - x 0) = -det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by simp only [det3, PiLp.sub_apply]; ring
    rw [this, H.nt2, H.nt1, e6]; linarith only [hD]
  · rw [sub_self, inner_zero_left]; exact k0

theorem Solid.doubled (H : Solid x q t f g) (P : Pos x g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h)
    (k0 : 0 < ⟪x 0 - x 6, x 4 - x 2⟫) (k1 : ⟪x 3 - x 6, x 4 - x 2⟫ < ⟪x 4 - x 6, x 4 - x 2⟫) : ⟪x 3 - x 6, x 4 - x 2⟫ ≤ ⟪x 1 - x 6, x 4 - x 2⟫ := by
  by_contra! k2
  have a : q 1 2 < 1 := H.swap.lt_one P.swap
  have b : 1 ≤ q 1 1 + q 1 2 := H.cycle.coordinates P.cycle (not_cycle hN)
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · have e : -x 4 - -x 2 = -(x 4 - x 2) := by abel
    refine hN (of_neg (H.neg.doubled_aux ?_ (neg_normal hh) ?_ a b ?_ ?_ ?_))
    · simp only [neg_sub', det_neg]; linarith
    · simpa only [neg_sub', inner_neg_neg] using P.b10
    · simpa only [neg_sub', e, inner_neg_neg] using k0
    · simpa only [neg_sub', e, inner_neg_neg] using k1
    · simpa only [neg_sub', e, inner_neg_neg] using k2
  · exact hN (H.doubled_aux hD hh P.b10 a b k0 k1 k2)

theorem top_perm {m : ℝ³} (h : IsOuterNormal x {3, 4, 5} m) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    IsOuterNormal ![![x 0, x 1, x 2] i, ![x 0, x 1, x 2] j, ![x 0, x 1, x 2] k, ![x 3, x 4, x 5] i, ![x 3, x 4, x 5] j, ![x 3, x 4, x 5] k, x 6] {3, 4, 5} m := by
  have e : ∀ {y : Fin 7 → ℝ³} (π : Fin 7 → Fin 7), (∀ i, i ∈ ({3, 4, 5} : Finset (Fin 7)) ↔ π i ∈ ({3, 4, 5} : Finset (Fin 7))) → (∀ l, x (π l) = y l) → IsOuterNormal y {3, 4, 5} m := fun π h1 h2 => by
    rw [← funext h2]; exact relabel h π h1
  fin_cases i <;> fin_cases j <;> fin_cases k <;> (try exact absurd rfl hij) <;> (try exact absurd rfl hjk) <;> (try exact absurd rfl hik)
  · exact e ![0, 1, 2, 3, 4, 5, 6] (by decide) fun l => by fin_cases l <;> rfl
  · exact e ![0, 2, 1, 3, 5, 4, 6] (by decide) fun l => by fin_cases l <;> rfl
  · exact e ![1, 0, 2, 4, 3, 5, 6] (by decide) fun l => by fin_cases l <;> rfl
  · exact e ![1, 2, 0, 4, 5, 3, 6] (by decide) fun l => by fin_cases l <;> rfl
  · exact e ![2, 0, 1, 5, 3, 4, 6] (by decide) fun l => by fin_cases l <;> rfl
  · exact e ![2, 1, 0, 5, 4, 3, 6] (by decide) fun l => by fin_cases l <;> rfl

/-! ## The Septopert with right angles at the tip -/

/-- The solid with the coordinates of the Septopert, `2 / 7` and `11 / 14`, and right angles at the tip. All lengths are multiplied by 14. -/
noncomputable def example34 : Fin 7 → ℝ³ := ![!₂[14, 0, 0], !₂[0, 14, 0], !₂[0, 0, 14], !₂[4, 11, 11], !₂[11, 4, 11], !₂[11, 11, 4], !₂[0, 0, 0]]

theorem example_coordinates : Coordinates example34 fun i j => if i = j then 2 / 7 else 11 / 14 := by
  intro i
  ext l
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases l <;> simp [example34] <;> norm_num

theorem example_normal (a b c h : ℝ) (s : Finset (Fin 7)) (hs : ∀ j, (j ∈ s → ⟪!₂[a, b, c], example34 j⟫ = h) ∧ (j ∉ s → ⟪!₂[a, b, c], example34 j⟫ < h)) : IsOuterNormal example34 s !₂[a, b, c] :=
  fun i hi j => ⟨fun hj => ((hs j).1 hj).trans ((hs i).1 hi).symm, fun hj => ((hs j).2 hj).trans_eq ((hs i).1 hi).symm⟩

theorem example_solid : Solid example34 (fun i j => if i = j then 2 / 7 else 11 / 14) ![!₂[-(1 / 14), 0, 0], !₂[0, -(1 / 14), 0], !₂[0, 0, -(1 / 14)]]
    ![!₂[-(1 / 7), 1 / 14, 1 / 14], !₂[1 / 14, -(1 / 7), 1 / 14], !₂[1 / 14, 1 / 14, -(1 / 7)]] ![!₂[1 / 14, 1 / 70, 1 / 70], !₂[1 / 70, 1 / 14, 1 / 70], !₂[1 / 70, 1 / 70, 1 / 14]] := by
  have h := example_coordinates
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [Fin.sum_univ_three] at h0 h1 h2
  refine ⟨⟨example_normal _ _ _ 0 _ ?_, example_normal _ _ _ 0 _ ?_, example_normal _ _ _ 0 _ ?_, example_normal _ _ _ 1 _ ?_, example_normal _ _ _ 1 _ ?_, example_normal _ _ _ 1 _ ?_, ?_, ?_, ?_, ?_, ?_, ?_, h0, h1, h2⟩,
    example_normal _ _ _ 1 _ ?_, example_normal _ _ _ 1 _ ?_, example_normal _ _ _ 1 _ ?_, ?_, ?_, ?_⟩
  all_goals first
  | (intro j; fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)
  | simp [example34, PiLp.inner_apply, Fin.sum_univ_three]

theorem example_pos : Pos example34 ![!₂[1 / 14, 1 / 70, 1 / 70], !₂[1 / 70, 1 / 14, 1 / 70], !₂[1 / 70, 1 / 70, 1 / 14]] := by
  constructor <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three]

theorem example_top : IsOuterNormal example34 {3, 4, 5} !₂[1, 1, 1] := by
  refine example_normal _ _ _ 26 _ ?_
  intro j; fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

end MinimalityExtra.TipPiercing
