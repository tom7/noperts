module

public import MinimalityExtra
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Convex.StdSimplex

/-!
# Moving one vertex: It is enough to test the edges

A finite set `S` of points stays fixed and one more vertex `T` moves. Two linear maps `P` and `Q`, the inner and the outer
projection, take the solid to the screen. The inner copy is moved by a translation `o`. Let `T a` be finitely many
positions of the moving vertex, each with its own translation `o a`. Suppose that for every pair `a`, `b` the passage works on
the whole segment from `T a` to `T b`, with the translation interpolated between `o a` and `o b`. Then it works on the
convex hull of all the `T a`, with the translation interpolated by the same weights. The solids need not have the same faces
for different `T`, and nothing is assumed about `P` and `Q` except that they are linear.

- `weighted_neg`: the inequality between two affine functions of the weights, if it holds on the edges of the simplex.
- `weighted_lt_max`: the same for "smaller than the maximum of a constant and an affine function".
- `not_mem_interior`: a point that is not inside a convex set is separated from it by a linear function.
- `edgeTestForOneMovingVertex`, `edgeTestForOneMovingVertexRupert`: the theorems.
-/

@[expose] public section

open Finset

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra.EdgeTest

/-- Let `α` and `β` be affine functions on a simplex. `β` is negative where `α` is not positive, if this holds at the corners
and at the points of the edges where `α` changes sign. -/
theorem weighted_neg {ι : Type*} [Fintype ι] {α β w : ι → ℝ} (hv : ∀ a, α a ≤ 0 → β a < 0)
    (he : ∀ a b, α a < 0 → 0 < α b → α b * β a - α a * β b < 0)
    (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) (hα : ∑ a, w a * α a ≤ 0) : ∑ a, w a * β a < 0 := by
  classical
  obtain ⟨c, c0, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ a, β a - c * α a < 0 := by
    set L : Finset ℝ := insert 0 ((univ.filter fun a => 0 < α a).image fun a => β a / α a) with hL
    set U : Finset ℝ := (univ.filter fun a => α a < 0).image fun a => β a / α a with hU
    have Lne : L.Nonempty := insert_nonempty _ _
    have LU : ∀ l ∈ L, ∀ u ∈ U, l < u := by
      intro l hl u hu
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
      have ha := (mem_filter.1 ha).2
      have u0 : 0 < β a / α a := div_pos_of_neg_of_neg (hv a ha.le) ha
      rcases mem_insert.1 hl with rfl | hl
      · exact u0
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hl
      have hb := (mem_filter.1 hb).2
      have k := he a b ha hb
      rw [div_lt_iff₀ hb, div_mul_eq_mul_div, lt_div_iff_of_neg ha]
      linarith
    obtain ⟨c, c1, c2⟩ : ∃ c, L.max' Lne < c ∧ ∀ u ∈ U, c < u := by
      rcases U.eq_empty_or_nonempty with h | h
      · exact ⟨L.max' Lne + 1, by linarith, by simp [h]⟩
      obtain ⟨c, c1, c2⟩ := exists_between (LU _ (L.max'_mem Lne) _ (U.min'_mem h))
      exact ⟨c, c1, fun u hu => c2.trans_le (U.min'_le u hu)⟩
    have c0 : 0 < c := (L.le_max' 0 (mem_insert_self _ _)).trans_lt c1
    refine ⟨c, c0.le, fun a => ?_⟩
    rcases lt_trichotomy (α a) 0 with h | h | h
    · have := c2 _ (mem_image_of_mem (fun a => β a / α a) (mem_filter.2 ⟨mem_univ a, h⟩))
      rw [lt_div_iff_of_neg h] at this
      linarith
    · have := hv a h.le
      rw [h]; linarith
    · have := (L.le_max' _ (mem_insert_of_mem (mem_image_of_mem (fun a => β a / α a) (mem_filter.2 ⟨mem_univ a, h⟩)))).trans_lt c1
      rw [div_lt_iff₀ h] at this
      linarith
  have e : ∑ a, w a * β a = ∑ a, w a * (β a - c * α a) + c * ∑ a, w a * α a := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  have neg : ∑ a, w a * (β a - c * α a) < 0 := by
    obtain ⟨a, -, ha⟩ : ∃ a ∈ (univ : Finset ι), (0 : ℝ) < w a := exists_lt_of_sum_lt (by simp [hw1])
    have := sum_lt_sum (s := univ) (f := fun a => w a * (β a - c * α a)) (g := fun _ => (0 : ℝ))
      (fun a _ => mul_nonpos_of_nonneg_of_nonpos (hw a) (hc a).le) ⟨a, mem_univ a, mul_neg_of_pos_of_neg ha (hc a)⟩
    simpa using this
  have := mul_nonpos_of_nonneg_of_nonpos c0 hα
  linarith

/-- An affine function stays below the maximum of `0` and another affine function on the simplex, if it does so on the
edges. -/
theorem weighted_lt_max {ι : Type*} [Fintype ι] {α β w : ι → ℝ}
    (h : ∀ a b, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (1 - r) * β a + r * β b < max 0 ((1 - r) * α a + r * α b))
    (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) : ∑ a, w a * β a < max 0 (∑ a, w a * α a) := by
  have vert : ∀ a, β a < max 0 (α a) := fun a => by simpa using h a a 0 le_rfl zero_le_one
  have cross : ∀ a b, α a < 0 → 0 < α b → α b * β a - α a * β b < 0 := fun a b ha hb => by
    have d : 0 < α b - α a := by linarith
    obtain ⟨r, hr⟩ : ∃ r, r = -α a / (α b - α a) := ⟨_, rfl⟩
    have e : r * (α b - α a) = -α a := by rw [hr, div_mul_cancel₀ _ d.ne']
    have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) d.le
    have r1 : r ≤ 1 := by rw [hr, div_le_one d]; linarith
    have k := h a b r r0 r1
    rw [show (1 - r) * α a + r * α b = 0 by linear_combination e, max_self] at k
    have : α b * β a - α a * β b = (α b - α a) * ((1 - r) * β a + r * β b) := by
      linear_combination (β a - β b) * e
    rw [this]
    exact mul_neg_of_pos_of_neg d k
  rcases le_or_gt (∑ a, w a * α a) 0 with k | k
  · rw [max_eq_left k]
    exact weighted_neg (fun a ha => by simpa [max_eq_left ha] using vert a) cross hw hw1 k
  · rw [max_eq_right k.le]
    have := weighted_neg (α := fun a => -α a) (β := fun a => β a - α a) (w := w)
      (fun a ha => by
        have ha : 0 ≤ α a := by linarith
        have := vert a
        rw [max_eq_right ha] at this
        linarith)
      (fun a b ha hb => by
        have := cross b a (by linarith) (by linarith)
        linear_combination this)
      hw hw1 (by simp only [mul_neg, sum_neg_distrib]; linarith)
    simp only [mul_sub, sum_sub_distrib] at this
    linarith

/-- A point that is not inside a convex set has a linear function that is nowhere on the set larger than at the point. -/
theorem not_mem_interior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Set F}
    (hK : Convex ℝ K) (ne : K.Nonempty) {z : F} (hz : z ∉ interior K) : ∃ m : F →ₗ[ℝ] ℝ, m ≠ 0 ∧ ∀ y ∈ K, m y ≤ m z := by
  rcases (interior K).eq_empty_or_nonempty with h | h
  · obtain ⟨y0, hy0⟩ := ne
    have span : vectorSpan ℝ K < ⊤ := by
      refine lt_top_iff_ne_top.2 fun top => ?_
      have : affineSpan ℝ K = ⊤ := (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ F F ⟨y0, hy0⟩).2 top
      have := hK.interior_nonempty_iff_affineSpan_eq_top.2 this
      rw [h] at this
      exact this.ne_empty rfl
    obtain ⟨m, m0, hm⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top span inferInstance
    have const : ∀ y ∈ K, m y = m y0 := fun y hy => by
      have : m (y -ᵥ y0) ∈ (vectorSpan ℝ K).map m := Submodule.mem_map_of_mem (vsub_mem_vectorSpan ℝ hy hy0)
      rwa [hm, Submodule.mem_bot, vsub_eq_sub, map_sub, sub_eq_zero] at this
    rcases le_total (m y0) (m z) with k | k
    · exact ⟨m, m0, fun y hy => (const y hy).le.trans k⟩
    · refine ⟨-m, neg_ne_zero.2 m0, fun y hy => ?_⟩
      simp only [LinearMap.neg_apply, neg_le_neg_iff, const y hy]
      exact k
  · obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK.interior isOpen_interior hz
    refine ⟨f.toLinearMap, fun e => ?_, fun y hy => ?_⟩
    · obtain ⟨a, ha⟩ := h
      have k := hf a ha
      have e1 : f a = 0 := LinearMap.congr_fun e a
      have e2 : f z = 0 := LinearMap.congr_fun e z
      linarith
    · have sub : closure (interior K) ⊆ {y | f y ≤ f z} :=
        closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const)
      rw [hK.closure_interior_eq_closure_of_nonempty_interior h] at sub
      exact sub (subset_closure hy)

/-- Inside a set, every nonzero linear function can still be increased. -/
theorem lt_of_mem_interior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set F} {z : F} (hz : z ∈ interior K)
    {m : F →ₗ[ℝ] ℝ} (hm : m ≠ 0) {c : ℝ} (hc : ∀ y ∈ K, m y ≤ c) : m z < c := by
  obtain ⟨v, hv⟩ : ∃ v, 0 < m v := by
    obtain ⟨v, hv⟩ : ∃ v, m v ≠ 0 := by
      by_contra h
      exact hm (LinearMap.ext fun v => not_not.1 fun k => h ⟨v, k⟩)
    rcases hv.lt_or_gt with k | k
    · exact ⟨-v, by rw [map_neg]; linarith⟩
    · exact ⟨v, k⟩
  have t : Filter.Tendsto (fun e : ℝ => z + e • v) (nhdsWithin 0 (Set.Ioi 0)) (nhds z) := by
    have : Continuous fun e : ℝ => z + e • v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨e, h1, h2⟩ := ((t.eventually (mem_interior_iff_mem_nhds.1 hz)).and self_mem_nhdsWithin).exists
  have k := hc _ h1
  rw [map_add, map_smul, smul_eq_mul] at k
  linarith [mul_pos (show 0 < e from h2) hv]

theorem shadow {E F : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι] {S : Finset E} {P Q : E →ₗ[ℝ] F} {T : ι → E} {o : ι → F}
    (h : ∀ a b : ι, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ s ∈ insert ((1 - r) • T a + r • T b) S,
      P s + ((1 - r) • o a + r • o b) ∈ interior (convexHull ℝ (Q '' (insert ((1 - r) • T a + r • T b) S : Finset E))))
    {w : ι → ℝ} (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) {s : E} (hs : s ∈ insert (∑ a, w a • T a) S) :
    P s + ∑ a, w a • o a ∈ interior (convexHull ℝ (Q '' (insert (∑ a, w a • T a) S : Finset E))) := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · have : convexHull ℝ (Q '' (insert (∑ a, w a • T a) S : Finset E)) = Set.univ := by
      refine Set.eq_univ_of_forall fun y => ?_
      rw [Subsingleton.elim y (Q (∑ a, w a • T a))]
      exact subset_convexHull ℝ _ (Set.mem_image_of_mem _ (by simp))
    rw [this, interior_univ]; trivial
  -- The fixed vertices are not empty.
  have hS : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · obtain ⟨a, -, -⟩ : ∃ a ∈ (univ : Finset ι), (0 : ℝ) < w a := exists_lt_of_sum_lt (by simp [hw1])
      have k := h a a 0 le_rfl zero_le_one (T a) (by simp)
      simp at k
    · exact hS
  by_contra hz
  obtain ⟨m, m0, hm⟩ := not_mem_interior (convex_convexHull ℝ _)
    ⟨_, subset_convexHull ℝ _ (Set.mem_image_of_mem Q (mem_insert_self (∑ a, w a • T a) S))⟩ hz
  set H := S.sup' hS fun s => m (Q s) with hH
  -- The point of the moving vertex or of a fixed one, at the corner `a`.
  obtain ⟨p, hp, ps⟩ : ∃ p : ι → E, (∀ a b : ι, ∀ r : ℝ, (1 - r) • p a + r • p b ∈ insert ((1 - r) • T a + r • T b) S) ∧
      ∑ a, w a • p a = s := by
    rcases mem_insert.1 hs with e | e
    · exact ⟨T, fun a b r => mem_insert_self _ _, e.symm⟩
    · refine ⟨fun _ => s, fun a b r => ?_, by rw [← sum_smul, hw1, one_smul]⟩
      rw [← add_smul, sub_add_cancel, one_smul]
      exact mem_insert_of_mem e
  have edges : ∀ a b : ι, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      (1 - r) * (m (P (p a) + o a) - H) + r * (m (P (p b) + o b) - H) <
        max 0 ((1 - r) * (m (Q (T a)) - H) + r * (m (Q (T b)) - H)) := by
    intro a b r r0 r1
    have k := h a b r r0 r1 _ (hp a b r)
    have le : ∀ y ∈ convexHull ℝ (Q '' (insert ((1 - r) • T a + r • T b) S : Finset E)),
        m y ≤ max H (m (Q ((1 - r) • T a + r • T b))) := by
      refine fun y hy => convexHull_min ?_ (convex_halfSpace_le m.isLinear _) hy
      rintro _ ⟨v, hv, rfl⟩
      rcases mem_insert.1 hv with rfl | hv
      · exact le_max_right _ _
      · exact (le_sup' (fun s => m (Q s)) hv).trans (le_max_left _ _)
    have lt := lt_of_mem_interior k m0 le
    have e : max 0 ((1 - r) * (m (Q (T a)) - H) + r * (m (Q (T b)) - H)) = max H (m (Q ((1 - r) • T a + r • T b))) - H := by
      rw [← max_sub_sub_right, sub_self]
      congr 1
      simp only [map_add, map_smul, smul_eq_mul]; ring
    rw [e]
    refine lt_of_eq_of_lt ?_ (sub_lt_sub_right lt H)
    simp only [map_add, map_smul, smul_eq_mul]; ring
  have key := weighted_lt_max edges hw hw1
  have sum : ∀ f : ι → ℝ, ∑ a, w a * (f a - H) = ∑ a, w a * f a - H := fun f => by
    simp only [mul_sub, sum_sub_distrib]; rw [← sum_mul, hw1, one_mul]
  have e1 : ∑ a, w a * m (P (p a) + o a) = m (P s + ∑ a, w a • o a) := by
    rw [← ps]
    simp only [map_add, map_sum, map_smul, smul_eq_mul, mul_add, sum_add_distrib]
  have e2 : ∑ a, w a * m (Q (T a)) = m (Q (∑ a, w a • T a)) := by
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [sum, sum, e1, e2] at key
  have top : H ≤ m (P s + ∑ a, w a • o a) := sup'_le _ _ fun v hv =>
    hm _ (subset_convexHull ℝ _ (Set.mem_image_of_mem Q (mem_insert_of_mem hv)))
  have mov := hm _ (subset_convexHull ℝ _ (Set.mem_image_of_mem Q (mem_insert_self (∑ a, w a • T a) S)))
  have : max 0 (m (Q (∑ a, w a • T a)) - H) ≤ m (P s + ∑ a, w a • o a) - H := max_le (by linarith) (by linarith)
  linarith

theorem _root_.MinimalityExtra.edgeTestForOneMovingVertex : EdgeTestForOneMovingVertex :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ hw hw1 _ hs => shadow h hw hw1 hs

theorem _root_.MinimalityExtra.edgeTestForOneMovingVertexRupert : EdgeTestForOneMovingVertexRupert := by
  intro ι _ S A B hA hB T o h T' hT'
  classical
  obtain ⟨w, hw, hw1, rfl⟩ : ∃ w : ι → ℝ, (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧ ∑ a, w a • T a = T' := by
    let K := {v : ℝ³ | ∃ w : ι → ℝ, (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧ ∑ a, w a • T a = v}
    refine convexHull_min (t := K) ?_ ?_ hT'
    · rintro _ ⟨a, rfl⟩
      refine ⟨Pi.single a 1, fun b => ?_, by simp, by simp [Pi.single_apply, ite_smul]⟩
      rw [Pi.single_apply]; split <;> norm_num
    · rintro _ ⟨u, u0, u1, rfl⟩ _ ⟨v, v0, v1, rfl⟩ c d c0 d0 cd
      refine ⟨fun a => c * u a + d * v a, fun a => add_nonneg (mul_nonneg c0 (u0 a)) (mul_nonneg d0 (v0 a)), ?_, ?_⟩
      · rw [sum_add_distrib, ← mul_sum, ← mul_sum, u1, v1, mul_one, mul_one, cd]
      · simp only [add_smul, mul_smul, sum_add_distrib, smul_sum]
  let proj : ℝ³ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := proj_xy
      map_add' := fun u v => by ext i; fin_cases i <;> simp [proj_xy]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [proj_xy] }
  let P := proj.comp A.toEuclideanLin
  let Q := proj.comp B.toEuclideanLin
  set V := insert (∑ a, w a • T a) S with hV
  set c := ∑ a, w a • o a with hc
  have key : ∀ s ∈ V, P s + c ∈ interior (convexHull ℝ (Q '' V)) := fun s hs =>
    shadow (P := P) (Q := Q) (o := o) (T := T) (S := S)
      (fun a b r r0 r1 s hs => by rw [add_comm (P s)]; exact h a b r r0 r1 s hs) hw hw1 hs
  refine ⟨A, hA, c, B, hB, ?_⟩
  intro hull inner outer
  have eo : outer = convexHull ℝ (Q '' V) := by
    rw [← LinearMap.image_convexHull]; rfl
  rw [eo]
  rintro _ ⟨p, hp, rfl⟩
  have sub : convexHull ℝ (V : Set ℝ³) ⊆ (fun p => P p + c) ⁻¹' interior (convexHull ℝ (Q '' V)) := by
    refine convexHull_min key ?_
    have := ((convex_convexHull ℝ (Q '' V)).interior.translate_preimage_right c).linear_preimage P
    simpa only [Set.preimage_preimage, add_comm] using this
  have := sub hp
  rw [add_comm]; exact this

end MinimalityExtra.EdgeTest
