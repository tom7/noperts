module

public import MinimalityExtra.EdgeShadowOneFace

@[expose] public section

/-!
# A tree of faces

1. **Edges that go up** (`exists_edge_up`). If a vertex is not highest, then an edge from it goes up. For the proof, take the vertex figure, where the edges are
   the corners. `exists_edge_up_of_max` is the same inside of the set of the highest vertices.
2. **The crossing** (`exists_crossing`). Let `F` and `G` be faces with a common vertex and `F'` another face. Turn the direction `t F' - (1 - t) F` from
   `t = 0` on. The vertices farthest from `F` are highest at first. Suppose that one of them is in a set `S` that one can leave only over edges that end
   on `F` or are edges of `G` and some `G'`. No highest vertex is on `F` for `t < 1`. So at the last `t` with a highest vertex in `S`, the direction is
   in the normal cone of an edge of `G` and `G'`: `t F' = (1 - t) F + a G + b G'` with `a ≥ 0` and `b > 0`.
3. **Two faces do not block each other** (`no_mutual_crossing`). Use this for `F` and `G` in turn. Then each `F'` is `p F + q G + r F''` with another `F''` and
   positive `p`, `q`, `r`. This relation is transitive, so in a finite set some `F'` is related to itself. But `F'` is not in the span of `F` and `G`.
4. **The tree** (`exists_turn`). A walk without turns on a finite graph without cycles ends. So for some face the farthest vertex is not behind a neighbor.
5. **The list of faces** (`isEdge_iff`). At a vertex `v`, let `u` be the neighbor in the cycles with the greatest `χ / h`. The two faces at the edge `vu`
   have further neighbors `u'` and `u''` of `v`, and the solid is in the cone of these two and the line `vu`. So `χ / h` is not greater at
   any vertex.
-/

open scoped RealInnerProductSpace
open Finset Minimality MinimalityExtra

namespace Minimality.EdgeShadow

/-! ### Edges that go up -/

/-- A point outside of the convex hull of a finite set is strictly higher than the set in some direction. -/
theorem exists_separating {P : Set ℝ³} (hP : P.Finite) {x : ℝ³} (hx : x ∉ convexHull ℝ P) :
    ∃ f : ℝ³ →L[ℝ] ℝ, ∀ y ∈ P, f y < f x := by
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ P) (hP.isCompact_convexHull (𝕜 := ℝ)).isClosed hx
  exact ⟨f, fun y hy => (h1 y (subset_convexHull ℝ P hy)).trans h2⟩

/-- If a linear function is positive somewhere on a finite set, then it is positive at a corner of the convex hull. -/
theorem exists_corner_pos {P : Set ℝ³} (hP : P.Finite) (g : ℝ³ →ₗ[ℝ] ℝ) {q : ℝ³} (hq : q ∈ P) (hg : 0 < g q) :
    ∃ p ∈ P, 0 < g p ∧ p ∉ convexHull ℝ (P \ {p}) := by
  by_contra hcon
  push Not at hcon
  have hcl : closure (convexHull ℝ ((convexHull ℝ P).extremePoints ℝ)) ⊆ {x | g x ≤ 0} := by
    refine closure_minimal (convexHull_min (fun p hp => ?_) (convex_halfSpace_le g.isLinear 0))
      (isClosed_le (LinearMap.continuous_of_finiteDimensional g) continuous_const)
    by_contra h
    have hpP := extremePoints_convexHull_subset (𝕜 := ℝ) hp
    have h1 := hcon p hpP (not_le.1 h)
    have h2 := ((convex_convexHull ℝ P).mem_extremePoints_iff_convex_sdiff.1 hp).2
    have h3 : P \ {p} ⊆ convexHull ℝ P \ {p} := fun y hy => ⟨subset_convexHull ℝ P hy.1, hy.2⟩
    exact (convexHull_min h3 h2 h1).2 rfl
  rw [closure_convexHull_extremePoints (hP.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ P)] at hcl
  exact absurd (hcl (subset_convexHull ℝ P hq)) (not_le.2 hg)

/-- **From a vertex that is not highest, an edge goes up.** -/
theorem exists_edge_up {V : Finset ℝ³} (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (g : ℝ³ →ₗ[ℝ] ℝ) {x y : ℝ³}
    (hx : x ∈ V) (hy : y ∈ V) (hg : g x < g y) : ∃ w, IsEdge V x w ∧ g x < g w := by
  have hline := cross_ne_zero_of_convexIndependent hci
  obtain ⟨f, hf⟩ := exists_separating (V.finite_toSet.subset Set.sdiff_subset)
    ((convexIndependent_set_iff_notMem_convexHull_sdiff (s := (V : Set ℝ³))).1 hci x hx)
  have hs : ∀ z ∈ V, z ≠ x → 0 < f x - f z := fun z hz h => sub_pos.2 (hf z ⟨hz, h⟩)
  have hyx : y ≠ x := by rintro rfl; exact lt_irrefl _ hg
  -- the vertex figure at `x`
  obtain ⟨p, ⟨w, ⟨hw, hwx⟩, rfl⟩, h1, h2⟩ := exists_corner_pos (P := (fun z => (f x - f z)⁻¹ • (z - x)) '' ((V : Set ℝ³) \ {x}))
    ((V.finite_toSet.subset Set.sdiff_subset).image _) g ⟨y, ⟨hy, hyx⟩, rfl⟩
    (by simp only [map_smul, map_sub, smul_eq_mul]; exact mul_pos (inv_pos.2 (hs y hy hyx)) (sub_pos.2 hg))
  obtain ⟨k, hk⟩ := exists_separating (((V.finite_toSet.subset Set.sdiff_subset).image _).subset Set.sdiff_subset) h2
  have hwx : w ≠ x := hwx
  have sw := hs w hw hwx
  simp only [map_smul, map_sub, smul_eq_mul] at h1 hk
  refine ⟨w, ⟨hx, hw, hwx.symm, ?_⟩, by linarith [pos_of_mul_pos_right h1 (inv_pos.2 sw).le]⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (f x - f w)⁻¹ * (k w - k x) := ⟨_, rfl⟩
  have hcw : c * (f x - f w) = k w - k x := by rw [hc]; field_simp
  set L : ℝ³ →ₗ[ℝ] ℝ := k.toLinearMap + c • f.toLinearMap with hL
  have hLz : ∀ z, L z = k z + c * f z := fun z => rfl
  have hχ : ∀ z, (L.toAffineMap - AffineMap.const ℝ ℝ³ (L x)) z = k z + c * f z - (k x + c * f x) := fun z => by
    rw [← hLz, ← hLz]; rfl
  refine ⟨L.toAffineMap - AffineMap.const ℝ ℝ³ (L x), by rw [hχ, sub_self], by rw [hχ]; linarith only [hcw], fun z hz h3 h4 => ?_⟩
  have sz := hs z hz h3
  have h5 := hk _ ⟨⟨z, ⟨hz, h3⟩, rfl⟩, fun h => ?_⟩
  · simp only [map_smul, map_sub, smul_eq_mul] at h5
    rw [← hc, inv_mul_lt_iff₀ sz] at h5
    rw [hχ]; linarith
  · -- `x`, `w`, `z` are not on a line
    have e : z - x = ((f x - f z) * (f x - f w)⁻¹) • (w - x) := by
      rw [mul_smul, ← show (f x - f z)⁻¹ • (z - x) = (f x - f w)⁻¹ • (w - x) from h, smul_smul, mul_inv_cancel₀ sz.ne', one_smul]
    refine hline x hx w hw z hz hwx.symm h3.symm h4.symm ?_
    rw [e]
    ext i; fin_cases i <;> simp <;> ring

/-- A large multiple of `z` decides, except at ties. -/
theorem exists_large_multiple {α : Type*} (V : Finset α) (z w : α → ℝ) (x : α) (M₀ : ℝ) :
    ∃ M, M₀ ≤ M ∧ ∀ v ∈ V, z v < z x → w v + M * z v ≤ w x + M * z x := by
  have h : ∀ᶠ M in Filter.atTop, ∀ v ∈ V, z v < z x → w v + M * z v ≤ w x + M * z x := by
    refine (Finset.eventually_all V).2 fun v _ => ?_
    filter_upwards [Filter.eventually_ge_atTop ((w v - w x) / (z x - z v))] with M hM hz
    rw [div_le_iff₀ (sub_pos.2 hz)] at hM
    linarith
  obtain ⟨M, h1, h2⟩ := ((Filter.eventually_ge_atTop M₀).and h).exists
  exact ⟨M, h1, h2⟩

/-- **An edge of a face that goes up.** The vertices `x` and `y` are highest for `z`, and `y` is higher than `x` for `w`. Then there is an edge
from `x` to a vertex that is highest for `z` and is higher than `x` for `w`. -/
theorem exists_edge_up_of_max {V : Finset ℝ³} (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (z w : ℝ³ →ₗ[ℝ] ℝ) {x y : ℝ³}
    (hx : x ∈ V) (hy : y ∈ V) (hmax : ∀ v ∈ V, z v ≤ z x) (hz : z y = z x) (hw : w x < w y) :
    ∃ x', IsEdge V x x' ∧ z x' = z x ∧ w x < w x' := by
  obtain ⟨M, -, hM⟩ := exists_large_multiple V z w x 0
  obtain ⟨x', he, h⟩ := exists_edge_up hci (w + M • z) hx hy (by simp [hz, hw])
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
  have h1 : z x' = z x := (hmax x' he.2.1).eq_of_not_lt fun h1 => absurd (hM x' he.2.1 h1) (not_le.2 h)
  exact ⟨x', he, h1, by rw [h1] at h; linarith⟩

/-! ### The normal cone of an edge -/

/-- The faces `G = 0` and `H = 0` have the edge `x x'`, and `z` is highest on it. Then `z` is a combination of `G` and `H`. -/
theorem exists_combination {V : Finset ℝ³} {G H : ℝ³ →ᵃ[ℝ] ℝ} {z : ℝ³ →ₗ[ℝ] ℝ} {x x' p q : ℝ³}
    (hG : ∀ v ∈ V, G v ≤ 0) (hH : ∀ v ∈ V, H v ≤ 0) (hne : x ≠ x') (Gx : G x = 0) (Gx' : G x' = 0) (Hx : H x = 0) (Hx' : H x' = 0)
    (hmax : ∀ v ∈ V, z v ≤ z x) (hz : z x' = z x) (hp : p ∈ V) (Gp : G p ≠ 0) (Hp : H p = 0) (hq : q ∈ V) (Gq : G q = 0) (Hq : H q ≠ 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • G.linear + b • H.linear := by
  replace Gp := lt_of_le_of_ne (hG p hp) Gp
  replace Hq := lt_of_le_of_ne (hH q hq) Hq
  have li : LinearIndependent ℝ ![x' - x, p - x, q - x] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have e1 := congrArg G.linear hg
    have e2 := congrArg H.linear hg
    simp only [map_add, map_smul, map_zero, linear_sub_eq, Gx, Gx', Hx, Hx', Gq, Hp, sub_zero, smul_eq_mul, mul_zero, add_zero, zero_add,
      mul_eq_zero, Gp.ne, Hq.ne, or_false] at e1 e2
    rw [e1, e2, zero_smul, zero_smul, add_zero, add_zero] at hg
    have g0 := (smul_eq_zero.1 hg).resolve_right (sub_ne_zero.2 hne.symm)
    intro i; fin_cases i <;> assumption
  have hD := det3_ne_zero_of_linearIndependent li
  refine ⟨(z p - z x) / G p, (z q - z x) / H q, div_nonneg_of_nonpos (by linarith only [hmax p hp]) Gp.le,
    div_nonneg_of_nonpos (by linarith [hmax q hq]) Hq.le, LinearMap.ext fun v => ?_⟩
  obtain ⟨r, s, t, h⟩ := exists_coords hD v
  have z1 : z (x' - x) = 0 := by rw [map_sub, hz, sub_self]
  have z2 : z (p - x) = (z p - z x) / G p * G p := by rw [map_sub, div_mul_cancel₀ _ Gp.ne]
  have z3 : z (q - x) = (z q - z x) / H q * H q := by rw [map_sub, div_mul_cancel₀ _ Hq.ne]
  rw [h]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, linear_sub_eq, Gx, Gx', Hx, Hx', Gq, Hp, z1, z2, z3, smul_eq_mul]
  ring

/-! ### The crossing -/

/-- **The crossing.** `F` and `G` are faces with a common vertex `c`, and `F'` is another face that is not a part of `F`. The set `S` contains a vertex farthest from
`F`, but no vertex on `F` or `F'`. One can leave `S` only over edges that end on `F` or are common edges of `G` and a face `φ j` with `j ∈ N`. Turn the
direction from `-F` to `F'`. The highest vertices leave `S` over an edge of `G` and some `φ j`, and at this moment the direction is
in the normal cone of this edge. -/
theorem exists_crossing {V : Finset ℝ³} (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) {F G F' : ℝ³ →ᵃ[ℝ] ℝ} {ι : Type*}
    {φ : ι → ℝ³ →ᵃ[ℝ] ℝ} {N : Set ι} {S : Set ℝ³} {v c u : ℝ³}
    (hF : ∀ x ∈ V, F x ≤ 0) (hG : ∀ x ∈ V, G x ≤ 0) (hF' : ∀ x ∈ V, F' x ≤ 0) (hφ : ∀ j ∈ N, ∀ x ∈ V, φ j x ≤ 0)
    (hN : ∀ j ∈ N, (∃ x ∈ V, G x ≠ 0 ∧ φ j x = 0) ∧ ∃ x ∈ V, G x = 0 ∧ φ j x ≠ 0)
    (hc : c ∈ V) (Fc : F c = 0) (Gc : G c = 0) (hu : u ∈ V) (Fu : F u ≠ 0) (F'u : F' u = 0)
    (hv : v ∈ V) (hvS : v ∈ S) (far : ∀ x ∈ V, F v ≤ F x) (hS : ∀ x ∈ S, F' x ≠ 0)
    (hE : ∀ x ∈ S, ∀ y, IsEdge V x y → y ∈ S ∨ F y = 0 ∨ ∃ j ∈ N, G x = 0 ∧ G y = 0 ∧ φ j x = 0 ∧ φ j y = 0) :
    (∃ j ∈ N, ∃ t a b : ℝ, 0 ≤ t ∧ t < 1 ∧ 0 ≤ a ∧ 0 < b ∧
      t • F'.linear = (1 - t) • F.linear + a • G.linear + b • (φ j).linear) ∧
    ∀ p q : ℝ, F'.linear ≠ p • F.linear + q • G.linear := by
  classical
  replace Fu := lt_of_le_of_ne (hF u hu) Fu
  set S' := V.filter (· ∈ S) with hS'
  have mS' : ∀ x, x ∈ S' ↔ x ∈ V ∧ x ∈ S := fun x => mem_filter
  let Z : ℝ → ℝ³ → ℝ := fun t x => t * F' x - (1 - t) * F x
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ∩ ⋃ x ∈ S', ⋂ y ∈ V, {t | Z t y ≤ Z t x}) := by
    refine isCompact_Icc.inter_right (isClosed_biUnion_finset fun x _ => isClosed_biInter fun y _ => isClosed_le ?_ ?_) <;>
      fun_prop
  obtain ⟨t, ⟨⟨t0, t1⟩, ht⟩, tmax⟩ := hcomp.exists_isGreatest
    ⟨0, ⟨le_refl _, zero_le_one⟩, by
      simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨v, (mS' v).2 ⟨hv, hvS⟩, fun y hy => by simp only [Z]; linarith [far y hy]⟩⟩
  simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, exists_prop] at ht
  -- the turn does not reach `F'`
  have t1 : t < 1 := by
    refine lt_of_le_of_ne t1 fun h => ?_
    obtain ⟨x, hx, h1⟩ := ht
    have h2 := h1 u hu
    simp only [Z, h, F'u] at h2
    exact hS x ((mS' x).1 hx).2 (le_antisymm (hF' x ((mS' x).1 hx).1) (by linarith))
  -- no highest vertex is on `F`
  have offF : ∀ y ∈ V, (∀ x ∈ V, Z t x ≤ Z t y) → F y ≠ 0 := by
    intro y hy h h0
    have h1 := h u hu
    simp only [Z, F'u, h0] at h1
    linarith only [h1, mul_nonneg t0 (neg_nonneg.2 (hF' y hy)), mul_pos (sub_pos.2 t1) (neg_pos.2 Fu)]
  -- the highest vertex in `S` that is the last one in the sense of the turn
  obtain ⟨x, hx, xmax⟩ := exists_max_image (S'.filter fun x => ∀ y ∈ V, Z t y ≤ Z t x) (fun x => F x + F' x)
    (by obtain ⟨x, h1, h2⟩ := ht; exact ⟨x, mem_filter.2 ⟨h1, h2⟩⟩)
  obtain ⟨hxS', hxm⟩ := mem_filter.1 hx
  obtain ⟨hxV, hxS⟩ := (mS' x).1 hxS'
  obtain ⟨y, hy, hyx, hyw⟩ : ∃ y ∈ V, Z t y = Z t x ∧ F x + F' x < F y + F' y := by
    by_contra hcon
    push Not at hcon
    obtain ⟨M, hM0, hM⟩ := exists_large_multiple V (Z t) (fun x => F x + F' x) x (1 - t)⁻¹
    have hp : 0 < (1 - t)⁻¹ := inv_pos.2 (sub_pos.2 t1)
    have Mpos := hp.trans_le hM0
    have hle : M⁻¹ ≤ 1 - t := inv_le_of_inv_le₀ (sub_pos.2 t1) hM0
    have hMp := inv_pos.2 Mpos
    refine absurd (tmax (a := t + M⁻¹) ⟨⟨by linarith, by linarith⟩, ?_⟩) (by linarith)
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq, exists_prop]
    refine ⟨x, hxS', fun y hy => ?_⟩
    have h1 : F y + F' y + M * Z t y ≤ F x + F' x + M * Z t x := by
      rcases (hxm y hy).lt_or_eq with h | h
      · exact hM y hy h
      · rw [h]; linarith [hcon y hy h]
    have h2 := mul_le_mul_of_nonneg_left h1 hMp.le
    have e : ∀ x, Z (t + M⁻¹) x = M⁻¹ * (F x + F' x + M * Z t x) := fun x => by
      simp only [Z]; field_simp; ring
    rw [e, e]; exact h2
  let z : ℝ³ →ₗ[ℝ] ℝ := t • F'.linear - (1 - t) • F.linear
  have hz : ∀ p q, z p - z q = Z t p - Z t q := by
    intro p q
    rw [← map_sub]
    simp only [z, Z, LinearMap.sub_apply, LinearMap.smul_apply, linear_sub_eq, smul_eq_mul]; ring
  have hw : ∀ p q, (F.linear + F'.linear) p - (F.linear + F'.linear) q = F p + F' p - (F q + F' q) := by
    intro p q
    rw [← map_sub]
    simp only [LinearMap.add_apply, linear_sub_eq]; ring
  obtain ⟨x', he, h1, h2⟩ := exists_edge_up_of_max hci z (F.linear + F'.linear) hxV hy
    (fun v hv => by linarith [hz v x, hxm v hv]) (by linarith [hz y x]) (by linarith [hw y x])
  have hx'V := he.2.1
  have hZ : Z t x' = Z t x := by linarith [hz x' x]
  have hW : F x + F' x < F x' + F' x' := by linarith [hw x' x]
  have hx'm : ∀ y ∈ V, Z t y ≤ Z t x' := fun y hy => hZ ▸ hxm y hy
  obtain ⟨j, hj, Gx, Gx', Hx, Hx'⟩ := ((hE x hxS x' he).resolve_left fun h =>
    absurd (xmax x' (mem_filter.2 ⟨(mS' x').2 ⟨hx'V, h⟩, hx'm⟩)) (not_le.2 hW)).resolve_left (offF x' hx'V hx'm)
  obtain ⟨⟨p, hp, Gp, Hp⟩, q, hq, Gq, Hq⟩ := hN j hj
  obtain ⟨a, b, ha, hb, hab⟩ := exists_combination hG (hφ j hj) he.2.2.1 Gx Gx' Hx Hx' (z := z)
    (fun v hv => by linarith [hz v x, hxm v hv]) h1 hp Gp Hp hq Gq Hq
  have hb : 0 < b := by
    refine lt_of_le_of_ne hb fun h0 => ?_
    have h3 := hz c x
    rw [← map_sub, hab, ← h0, zero_smul, add_zero, LinearMap.smul_apply, linear_sub_eq, Gc, Gx, sub_zero, smul_zero] at h3
    exact offF c hc (fun y hy => by linarith [hxm y hy]) Fc
  refine ⟨⟨j, hj, t, a, b, t0, t1, ha, hb, ?_⟩, fun p' q' hpq => ?_⟩
  · rw [add_assoc, ← hab]; simp only [z]; abel
  -- `F'` is not in the span of `F` and `G`
  have e1 := congrArg (fun l => l (x' - x)) hpq
  simp only [LinearMap.add_apply, LinearMap.smul_apply, linear_sub_eq, Gx, Gx', sub_zero, smul_eq_mul, mul_zero, add_zero] at e1
  simp only [Z] at hZ
  have Fd : F x' - F x ≠ 0 := fun h => by rw [h, mul_zero] at e1; linarith
  have e2 : t * p' = 1 - t := by
    have : (t * p' - (1 - t)) * (F x' - F x) = 0 := by linear_combination hZ - t * e1
    linarith only [(mul_eq_zero.1 this).resolve_right Fd]
  have e3 := congrArg (fun l => l (q - x)) hab
  have e4 := congrArg (fun l => l (q - x)) hpq
  simp only [z, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, linear_sub_eq, Gx, Gq, Hx, sub_zero, smul_eq_mul, mul_zero, add_zero,
    zero_add] at e3 e4
  have : b * φ j q = 0 := by rw [← e3, e4]; linear_combination (F q - F x) * e2
  exact (mul_ne_zero hb.ne' Hq) this

/-! ### Two faces cannot both be blocked -/

/-- Each `L i` with `i ∈ A` leads over some `L j` with `j ∈ B`, and each `L j` over some `L i`. In a finite set this is impossible. -/
theorem no_mutual_crossing {M ι : Type*} [AddCommGroup M] [Module ℝ M] {L : ι → M} {A B : Set ι} (hfin : A.Finite) {f g : M}
    (h0 : ∀ p q : ℝ, 0 < p → 0 < q → p • f + q • g ≠ 0) (hne : A.Nonempty)
    (h1 : ∀ i ∈ A, (∃ j ∈ B, ∃ t a b : ℝ, 0 ≤ t ∧ t < 1 ∧ 0 ≤ a ∧ 0 < b ∧ t • L i = (1 - t) • f + a • g + b • L j) ∧
      ∀ p q : ℝ, L i ≠ p • f + q • g)
    (h2 : ∀ j ∈ B, (∃ i ∈ A, ∃ t a b : ℝ, 0 ≤ t ∧ t < 1 ∧ 0 ≤ a ∧ 0 < b ∧ t • L j = (1 - t) • g + a • f + b • L i) ∧
      ∀ p q : ℝ, L j ≠ p • g + q • f) : False := by
  have pos : ∀ {t a b : ℝ} {x y f g : M}, 0 ≤ t → 0 < b → t • x = (1 - t) • f + a • g + b • y →
      (∀ p q : ℝ, y ≠ p • g + q • f) → 0 < t := by
    intro t a b x y f g ht hb h hy
    refine lt_of_le_of_ne ht fun h0 => hy (-(a / b)) (-(1 / b)) ?_
    rw [← h0, zero_smul, sub_zero] at h
    have : y = b⁻¹ • (b • y) := by rw [smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
    rw [this, show b • y = -((1 : ℝ) • f + a • g) from eq_neg_of_add_eq_zero_right h.symm]
    module
  have div : ∀ {t a b : ℝ} {x y f g : M}, 0 < t → t • x = (1 - t) • f + a • g + b • y →
      x = ((1 - t) / t) • f + (a / t) • g + (b / t) • y := by
    intro t a b x y f g ht h
    have : x = t⁻¹ • (t • x) := by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    rw [this, h]; module
  let r : A → A → Prop := fun k i => ∃ p q s : ℝ, 0 < p ∧ 0 < q ∧ 0 < s ∧ L i = p • f + q • g + s • L k
  have step : ∀ i, ∃ k, r k i := by
    rintro ⟨i, hi⟩
    obtain ⟨⟨j, hj, t, a, b, t0, t1, ha, hb, e⟩, -⟩ := h1 i hi
    obtain ⟨⟨k, hk, t', a', b', t0', t1', ha', hb', e'⟩, nj⟩ := h2 j hj
    have ht := pos t0 hb e nj
    have ht' := pos t0' hb' e' (h1 k hk).2
    have s1 := sub_pos.2 t1
    have s1' := sub_pos.2 t1'
    refine ⟨⟨k, hk⟩, (1 - t) / t + b / t * (a' / t'), a / t + b / t * ((1 - t') / t'), b / t * (b' / t'), by positivity, by positivity,
      by positivity, ?_⟩
    change L i = _
    rw [div ht e, div ht' e']; module
  have trans : ∀ i j k, r i j → r j k → r i k := by
    rintro i j k ⟨p, q, s, hp, hq, hs, e⟩ ⟨p', q', s', hp', hq', hs', e'⟩
    exact ⟨p' + s' * p, q' + s' * q, s' * s, by positivity, by positivity, by positivity, by rw [e', e]; module⟩
  have irrefl : ∀ i, ¬ r i i := by
    rintro ⟨i, hi⟩ ⟨p, q, s, hp, hq, hs, e⟩
    change L i = p • f + q • g + s • L i at e
    have e' : (1 - s) • L i = p • f + q • g := by rw [sub_smul, one_smul, sub_eq_iff_eq_add]; exact e
    by_cases h : 1 - s = 0
    · rw [h, zero_smul] at e'; exact h0 p q hp hq e'.symm
    · refine (h1 i hi).2 (p / (1 - s)) (q / (1 - s)) ?_
      have : L i = (1 - s)⁻¹ • ((1 - s) • L i) := by rw [smul_smul, inv_mul_cancel₀ h, one_smul]
      rw [this, e']; module
  have := hfin.to_subtype
  have : IsTrans A r := ⟨trans⟩
  have : Std.Irrefl r := ⟨irrefl⟩
  obtain ⟨m, -, hm⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ ⟨⟨_, hne.some_mem⟩, trivial⟩
  obtain ⟨k, hk⟩ := step m
  exact hm k trivial hk

/-- **A walk on a finite tree turns back.** -/
theorem exists_turn {α : Type*} [Finite α] [Nonempty α] {T : SimpleGraph α} (hT : T.IsAcyclic) (f : α → α) (hf : ∀ x, T.Adj x (f x)) :
    ∃ x, f (f x) = x := by
  by_contra hcon
  push Not at hcon
  have h := hT.ncard_edgeSet_add_one_le_card
  have inj : Function.Injective fun x => (⟨s(x, f x), hf x⟩ : T.edgeSet) := by
    intro x y hxy
    rcases Sym2.eq_iff.1 (congrArg Subtype.val hxy) with h | h
    · exact h.1
    · exact absurd (by rw [h.2, ← h.1]) (hcon x)
  have h2 := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_coe_set_eq] at h2
  omega

/-! ### The tree -/

/-- **In a tree of faces, some inner face has a farthest vertex that is not behind a neighbor.** The graph `T` has no cycles. Neighbors in `T` are faces with a
common vertex, and none contains the other. -/
theorem exists_not_isBehind {V : Finset ℝ³} (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) {ι : Type} [Finite ι] {φ : ι → ℝ³ →ᵃ[ℝ] ℝ}
    {T : SimpleGraph ι} (hT : T.IsAcyclic) (hφ : ∀ i, ∀ x ∈ V, φ i x ≤ 0)
    (hadj : ∀ i j, T.Adj i j → (∃ x ∈ V, φ i x = 0 ∧ φ j x = 0) ∧ ∃ x ∈ V, φ i x = 0 ∧ φ j x ≠ 0)
    (hin : ∃ f g g', T.Adj f g ∧ T.Adj f g' ∧ g ≠ g') :
    ∃ f, (∃ g g', T.Adj f g ∧ T.Adj f g' ∧ g ≠ g') ∧
      ∀ v ∈ V, (∀ x ∈ V, φ f v ≤ φ f x) → ∀ g, T.Adj f g → ¬ IsBehind V φ T f g v := by
  by_contra hcon
  push Not at hcon
  -- the crossing for each pair
  have cross : ∀ f g v, v ∈ V → (∀ x ∈ V, φ f v ≤ φ f x) → T.Adj f g → IsBehind V φ T f g v → ∀ f' ∈ {f' | T.Adj f f' ∧ f' ≠ g},
      (∃ j ∈ {g' | T.Adj g g' ∧ g' ≠ f}, ∃ t a b : ℝ, 0 ≤ t ∧ t < 1 ∧ 0 ≤ a ∧ 0 < b ∧
        t • (φ f').linear = (1 - t) • (φ f).linear + a • (φ g).linear + b • (φ j).linear) ∧
      ∀ p q : ℝ, (φ f').linear ≠ p • (φ f).linear + q • (φ g).linear := by
    intro f g v hv far hfg ⟨S, hvS, hS, hE⟩ f' hf'
    obtain ⟨⟨c, hc, Fc, Gc⟩, -⟩ := hadj f g hfg
    obtain ⟨-, u, hu, F'u, Fu⟩ := hadj f' f hf'.1.symm
    exact exists_crossing hci (hφ f) (hφ g) (hφ f') (φ := φ) (N := {g' | T.Adj g g' ∧ g' ≠ f}) (fun j _ => hφ j)
      (fun j hj => by
        obtain ⟨-, x, hx, h1, h2⟩ := hadj j g hj.1.symm
        exact ⟨⟨x, hx, h2, h1⟩, (hadj g j hj.1).2⟩)
      hc Fc Gc hu Fu F'u hv hvS far (fun x hx => hS x hx f' hf'.1 hf'.2)
      (fun x hx y hy => (hE x hx y hy).imp id (Or.imp id fun ⟨j, h1, h2, h3⟩ => ⟨j, ⟨h1, h2⟩, h3⟩))
  have other : ∀ f g, (∃ g g', T.Adj f g ∧ T.Adj f g' ∧ g ≠ g') → {f' | T.Adj f f' ∧ f' ≠ g}.Nonempty := by
    rintro f g ⟨a, b, ha, hb, hab⟩
    by_cases h : a = g
    · exact ⟨b, hb, fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a, ha, h⟩
  let I := {f // ∃ g g', T.Adj f g ∧ T.Adj f g' ∧ g ≠ g'}
  have next : ∀ f : I, ∃ g : I, T.Adj f g ∧ ∃ v ∈ V, (∀ x ∈ V, φ f v ≤ φ f x) ∧ IsBehind V φ T f g v := by
    rintro ⟨f, hf⟩
    obtain ⟨v, hv, far, g, hfg, hb⟩ := hcon f hf
    obtain ⟨f', hf'⟩ := other f g hf
    obtain ⟨⟨g', hg', -⟩, -⟩ := cross f g v hv far hfg hb f' hf'
    exact ⟨⟨g, f, g', hfg.symm, hg'.1, hg'.2.symm⟩, hfg, v, hv, far, hb⟩
  choose n hn using next
  have : Nonempty I := ⟨⟨hin.choose, hin.choose_spec⟩⟩
  obtain ⟨f, hf⟩ := exists_turn (hT.induce {f | ∃ g g', T.Adj f g ∧ T.Adj f g' ∧ g ≠ g'}) n fun x => (hn x).1
  obtain ⟨hfg, v, hv, far, hb⟩ := hn f
  obtain ⟨hgf, v', hv', far', hb'⟩ := hn (n f)
  rw [hf] at hgf hb'
  obtain ⟨⟨c, hc, Fc, Gc⟩, u, hu, Fu, Gu⟩ := hadj _ _ hfg
  refine no_mutual_crossing (L := fun i => (φ i).linear) (f := (φ f).linear) (g := (φ (n f)).linear) (Set.toFinite _) ?_ (other f (n f) f.2)
    (cross _ _ v hv far hfg hb) (cross _ _ v' hv' far' hgf hb')
  intro p q _ hq h
  have e := congrArg (fun l => l (u - c)) h
  simp only [LinearMap.add_apply, LinearMap.smul_apply, linear_sub_eq, Fc, Gc, Fu, sub_zero, smul_eq_mul, mul_zero, zero_add, LinearMap.zero_apply] at e
  exact mul_ne_zero hq.ne' Gu e

/-! ### Edges and the list of faces -/

section Cycles
variable {V : Finset ℝ³} {m : ℕ} {φ : Fin m → ℝ³ →ᵃ[ℝ] ℝ} {n : Fin m → ℕ} {c : ∀ i, ZMod (n i) → ℝ³}

/-- Two faces with a common side have no other common vertices. -/
theorem eq_or_eq_of_oppositeSides (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hc : FaceCycles V φ c) {i j : Fin m} {k : ZMod (n i)}
    {l : ZMod (n j)} (h : OppositeSides φ c i k j l) {x : ℝ³} (hx : x ∈ V) (ix : φ i x = 0) (jx : φ j x = 0) :
    x = c i k ∨ x = c i (k + 1) := by
  obtain ⟨e1, e2, hC, hB⟩ := h
  by_contra hcon
  push Not at hcon
  have fB := hc.face j (l + 2)
  have fC := hc.face i (k + 2)
  have fu := hc.face i (k + 1)
  have fu' := (hc.face j l).2
  have fv := hc.face i k
  have fv' := (hc.face j (l + 1)).2
  rw [e1] at fu'
  rw [e2] at fv'
  have cr := cross_ne_zero_of_convexIndependent hci _ fv.1 _ fu.1 x hx (hc.side_ne i k) hcon.1.symm hcon.2.symm
  generalize c i (k + 1) = u at *
  generalize c i (k + 2) = C at *
  generalize c j (l + 2) = B at *
  generalize c i k = v at *
  have hD : det3 (u - v) (x - v) (cross (u - v) (x - v)) ≠ 0 := by rw [det3]; exact (real_inner_self_pos.2 cr).ne'
  generalize cross (u - v) (x - v) = N at hD
  obtain ⟨r, s, t, e⟩ := exists_coords hD (C - v)
  obtain ⟨r', s', t', e'⟩ := exists_coords hD (B - v)
  have g1 := congrArg (φ i).linear e
  have g2 := congrArg (φ i).linear e'
  have g3 := congrArg (φ j).linear e
  simp only [map_add, map_smul, linear_sub_eq, fu.2, fv.2, ix, fC.2, fu', fv', jx, sub_zero, smul_eq_mul, mul_zero, zero_add] at g1 g2 g3
  have h1 : (φ i).linear N ≠ 0 := fun h => hB (by rw [g2, h, mul_zero])
  rw [(mul_eq_zero.1 g1.symm).resolve_right h1, zero_mul] at g3
  exact hC g3

/-- Each side of a face in the list is an edge of the solid. -/
theorem isEdge_of_side (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hc : FaceCycles V φ c) (i : Fin m) (k : ZMod (n i)) :
    IsEdge V (c i k) (c i (k + 1)) := by
  obtain ⟨j, l, h⟩ := hc.side i k
  have e1 := (hc.face j l).2
  have e2 := (hc.face j (l + 1)).2
  rw [h.1] at e1
  rw [h.2.1] at e2
  refine ⟨(hc.face i k).1, (hc.face i (k + 1)).1, hc.side_ne i k, φ i + φ j, ?_, ?_, fun x hx h1 h2 => ?_⟩
  · change φ i _ + φ j _ = 0; rw [(hc.face i k).2, e2, add_zero]
  · change φ i _ + φ j _ = 0; rw [(hc.face i (k + 1)).2, e1, add_zero]
  · change φ i x + φ j x < 0
    have a := hc.nonpos i x hx
    have b := hc.nonpos j x hx
    refine lt_of_le_of_ne (by linarith) fun h0 => ?_
    rcases eq_or_eq_of_oppositeSides hci hc h hx (by linarith) (by linarith) with h | h
    exacts [h1 h, h2 h]

/-- At a vertex of the cycles, take the side for which `χ` is greatest in relation to `h`. Then `χ` is not greater in relation to `h` at any vertex of the solid. -/
theorem exists_side_max (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hc : FaceCycles V φ c) (χ h : ℝ³ →ₗ[ℝ] ℝ) {i₀ : Fin m} {k₀ : ZMod (n i₀)}
    (hh : ∀ y ∈ V, y ≠ c i₀ k₀ → 0 < h (y - c i₀ k₀)) :
    ∃ i k, c i k = c i₀ k₀ ∧ ∀ y ∈ V, χ (y - c i₀ k₀) * h (c i (k + 1) - c i₀ k₀) ≤ χ (c i (k + 1) - c i₀ k₀) * h (y - c i₀ k₀) := by
  classical
  have v0 := (hc.face i₀ k₀).1
  have first : ∃ i k, c i k = c i₀ k₀ ∧ c i (k + 1) = c i₀ (k₀ + 1) := ⟨i₀, k₀, rfl, rfl⟩
  have mem1 := (hc.face i₀ (k₀ + 1)).1
  generalize c i₀ (k₀ + 1) = u₀ at first mem1
  generalize c i₀ k₀ = v at *
  obtain ⟨u, hu, umax⟩ := exists_max_image (V.filter fun u => ∃ i k, c i k = v ∧ c i (k + 1) = u) (fun u => χ (u - v) / h (u - v))
    ⟨u₀, mem_filter.2 ⟨mem1, first⟩⟩
  obtain ⟨huV, i, k, rfl, rfl⟩ := mem_filter.1 hu
  refine ⟨i, k, rfl, ?_⟩
  have key : ∀ i' k', c i' k' = c i k → χ (c i' (k' + 1) - c i k) * h (c i (k + 1) - c i k) ≤ χ (c i (k + 1) - c i k) * h (c i' (k' + 1) - c i k) := by
    intro i' k' e
    have w := (hc.face i' (k' + 1)).1
    have h1 := umax (c i' (k' + 1)) (mem_filter.2 ⟨w, i', k', e, rfl⟩)
    exact (div_le_div_iff₀ (hh _ w (e ▸ (hc.side_ne i' k').symm)) (hh _ huV (hc.side_ne i k).symm)).1 h1
  -- the next side on the other face
  obtain ⟨j, l, hop⟩ := hc.side i k
  have two := fun x => eq_or_eq_of_oppositeSides hci hc (x := x) hop
  obtain ⟨e1, e2, -, hB⟩ := hop
  have kB := key j (l + 1) e2
  rw [show l + 1 + 1 = l + 2 by ring] at kB
  -- the side before on the same face
  obtain ⟨j', l', e3, e4, hA, -⟩ := hc.side i (k - 1)
  rw [show k - 1 + 1 = k by ring] at e3
  rw [show k - 1 + 2 = k + 1 by ring] at hA
  have kA := key j' l' e3
  rw [e4] at kA
  have fA := hc.face i (k - 1)
  have fA' := (hc.face j' (l' + 1)).2
  rw [e4] at fA'
  have fB := hc.face j (l + 2)
  have fu := hc.face i (k + 1)
  have fu' := (hc.face j l).2
  have fv := hc.face i k
  have fv' := (hc.face j (l + 1)).2
  rw [e1] at fu'
  rw [e2] at fv'
  have nvu := hc.side_ne i k
  have nAv := hc.side_ne i (k - 1)
  rw [show k - 1 + 1 = k by ring] at nAv
  have nAu : c i (k - 1) ≠ c i (k + 1) := fun h => hA (h ▸ fA')
  have jA : φ j (c i (k - 1)) ≠ 0 := fun h => (two _ fA.1 fA.2 h).elim nAv nAu
  clear two
  generalize c i (k + 1) = u at *
  generalize c i (k - 1) = A at *
  generalize c j (l + 2) = B at *
  generalize c i k = v at *
  have hD : det3 (u - v) (A - v) (B - v) ≠ 0 := by
    apply det3_ne_zero_of_linearIndependent
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have g1 := congrArg (φ i).linear hg
    have g2 := congrArg (φ j).linear hg
    simp only [map_add, map_smul, map_zero, linear_sub_eq, fu.2, fv.2, fA.2, fB.2, fu', fv', sub_zero, smul_eq_mul, mul_zero, zero_add, add_zero,
      mul_eq_zero, jA, hB, or_false] at g1 g2
    rw [g1, g2, zero_smul, zero_smul, add_zero, add_zero] at hg
    have g0 := (smul_eq_zero.1 hg).resolve_right (sub_ne_zero.2 nvu.symm)
    intro i; fin_cases i <;> assumption
  intro y hy
  obtain ⟨r, s, t, e⟩ := exists_coords hD (y - v)
  have g1 := congrArg (φ i).linear e
  have g2 := congrArg (φ j).linear e
  simp only [map_add, map_smul, linear_sub_eq, fu.2, fv.2, fA.2, fB.2, fu', fv', sub_zero, smul_eq_mul, mul_zero, zero_add, add_zero] at g1 g2
  have ht : 0 ≤ t := by
    by_contra h0
    linarith only [g1, mul_pos_of_neg_of_neg (not_le.1 h0) (lt_of_le_of_ne (hc.nonpos i B fB.1) hB), hc.nonpos i y hy]
  have hs : 0 ≤ s := by
    by_contra h0
    linarith only [g2, mul_pos_of_neg_of_neg (not_le.1 h0) (lt_of_le_of_ne (hc.nonpos j A fA.1) jA), hc.nonpos j y hy]
  rw [e]
  simp only [map_add, map_smul, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left kA hs, mul_le_mul_of_nonneg_left kB ht]

/-- A vertex and a linear function that is less at all other vertices. -/
theorem exists_expose (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) {v : ℝ³} (hv : v ∈ V) :
    ∃ h : ℝ³ →ₗ[ℝ] ℝ, ∀ y ∈ V, y ≠ v → 0 < h (y - v) := by
  obtain ⟨f, hf⟩ := exists_separating (V.finite_toSet.subset Set.sdiff_subset)
    ((convexIndependent_set_iff_notMem_convexHull_sdiff (s := (V : Set ℝ³))).1 hci v hv)
  refine ⟨-f.toLinearMap, fun y hy hne => ?_⟩
  have := hf y ⟨hy, hne⟩
  change 0 < -(f (y - v))
  rw [map_sub]; linarith

/-- The cycles contain all vertices. -/
theorem exists_eq_cycle (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hc : FaceCycles V φ c) (i₀ : Fin m) {w : ℝ³} (hw : w ∈ V) :
    ∃ i k, c i k = w := by
  classical
  obtain ⟨g, hg⟩ := exists_expose hci hw
  obtain ⟨v, hv, vmin⟩ := exists_min_image (V.filter fun v => ∃ i k, c i k = v) g ⟨c i₀ 0, mem_filter.2 ⟨(hc.face i₀ 0).1, i₀, 0, rfl⟩⟩
  obtain ⟨hvV, i, k, rfl⟩ := mem_filter.1 hv
  by_contra hcon
  push Not at hcon
  obtain ⟨h, hh⟩ := exists_expose hci hvV
  obtain ⟨i', k', e, hmax⟩ := exists_side_max hci hc (-g) h hh
  have f' := hc.face i' (k' + 1)
  have h1 := hmax w hw
  have h2 := vmin _ (mem_filter.2 ⟨f'.1, i', k' + 1, rfl⟩)
  have h3 := hg _ hvV (hcon i k)
  have h4 := hh w hw (hcon i k).symm
  have h5 := hh _ f'.1 (e ▸ (hc.side_ne i' k').symm)
  simp only [LinearMap.neg_apply] at h1
  rw [map_sub] at h3
  rw [map_sub g, map_sub g] at h1
  linarith only [h1, mul_pos h3 h5, mul_nonneg (sub_nonneg.2 h2) h4.le]

/-- **Each edge of the solid is a side of a face in the list.** -/
theorem exists_side_of_isEdge (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hc : FaceCycles V φ c) (i₀ : Fin m) {v w : ℝ³} (he : IsEdge V v w) :
    ∃ i k, c i k = v ∧ c i (k + 1) = w := by
  obtain ⟨hv, hw, hne, χ, χv, χw, hχ⟩ := he
  obtain ⟨i₁, k₁, rfl⟩ := exists_eq_cycle hci hc i₀ hv
  obtain ⟨h, hh⟩ := exists_expose hci hv
  obtain ⟨i, k, e, hmax⟩ := exists_side_max hci hc χ.linear h hh
  refine ⟨i, k, e, ?_⟩
  by_contra hcon
  have f' := (hc.face i (k + 1)).1
  have n1 : c i (k + 1) ≠ c i₁ k₁ := e ▸ (hc.side_ne i k).symm
  have h1 := hmax w hw
  rw [linear_sub_eq, linear_sub_eq, χv, χw, sub_zero, sub_zero, zero_mul] at h1
  linarith [mul_neg_of_neg_of_pos (hχ _ f' n1 hcon) (hh w hw hne.symm)]

/-- **The edges of the solid are the sides of the faces in the list.** -/
theorem isEdge_iff (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hc : FaceCycles V φ c) (i₀ : Fin m) {v w : ℝ³} :
    IsEdge V v w ↔ ∃ i k, c i k = v ∧ c i (k + 1) = w :=
  ⟨exists_side_of_isEdge hci hc i₀, by rintro ⟨i, k, rfl, rfl⟩; exact isEdge_of_side hci hc i k⟩

end Cycles

/-! ### The theorems -/

theorem _root_.MinimalityExtra.treeOfFacesIsLocallyRupert : MinimalityExtra.TreeOfFacesIsLocallyRupert := by
  intro V ι _ φ T hci hT hφ hadj hin H
  obtain ⟨f, hf, hnot⟩ := exists_not_isBehind hci hT hφ hadj hin
  obtain ⟨v, hv, far, h⟩ := H f hf
  have good := h.resolve_right fun ⟨g, hfg, hb⟩ => hnot v hv far g hfg hb
  obtain ⟨g, -, hfg, -⟩ := hf
  obtain ⟨-, x, hx, -, fx⟩ := hadj g f hfg.symm
  exact MinimalityExtra.oneFaceWithNeighborsIsLocallyRupert V (φ f) hci (hφ f)
    ⟨v, hv, ((far x hx).trans_lt (lt_of_le_of_ne (hφ f x hx) fx)).ne, far, good⟩

theorem _root_.MinimalityExtra.edgesAreSidesOfFaces : MinimalityExtra.EdgesAreSidesOfFaces :=
  fun _ _ _ _ _ _ _ hci hc hm => isEdge_iff hci hc ⟨0, hm⟩

end Minimality.EdgeShadow
