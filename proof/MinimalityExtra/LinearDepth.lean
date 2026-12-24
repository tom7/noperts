module

public import MinimalityExtra
public import MinimalityExtra.QuadrilateralTwoSides

/-!
# Depths that change like a linear function on the screen

Look at a solid along `u`. If the depth changes along each side of the shadow in the same sense as some linear function on the screen, then the
rim has one hill: Let `y` be a vertex of the rim that is higher than its neighbors `x` and `z`. Then the linear function is greater at
`y` than at `x` and `z`. All other vertices are in the angle at `y`, and so `y` is the maximum of the linear function. There is
only one such point.

This is used for solids with all vertices on two parallel faces, and for a face that hides all other vertices.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality.EdgeShadow

namespace MinimalityExtra

namespace LinearDepth

theorem det3_eq_inner_view (d v w : ℝ³) : Minimality.det3 d v w = ⟪Minimality.cross w d, v⟫ := by
  change _ = Minimality.det3 w d v
  simp only [Minimality.det3_expand]; ring

/-- A condition on the pairs over one side of the shadow, if it is open, also holds at the views close to `u`. -/
theorem eventually_of_isOverOneSide {V : Finset ℝ³} {u v w : ℝ³} (R : ℝ³ → Prop) (hR : IsOpen {x | R x})
    (h : IsOverOneSide V u v w → R u) : ∀ᶠ z in 𝓝 u, IsOverOneSide V z v w → R z := by
  by_cases hu : R u
  · exact Filter.mem_of_superset (IsOpen.mem_nhds hR hu) fun z hz _ => hz
  have loc : ∀ m ∈ Metric.sphere (0 : ℝ³) 1, ∀ᶠ q : ℝ³ × ℝ³ in 𝓝 (u, m),
      ¬ (⟪q.2, q.1⟫ = 0 ∧ ⟪q.2, v⟫ = ⟪q.2, w⟫ ∧ ∀ x ∈ V, ⟪q.2, x⟫ ≤ ⟪q.2, v⟫) := by
    intro m hm
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    have hc (x : ℝ³) : Continuous fun q : ℝ³ × ℝ³ => ⟪q.2, x⟫ := by fun_prop
    have hc' : Continuous fun q : ℝ³ × ℝ³ => ⟪q.2, q.1⟫ := by fun_prop
    by_cases h1 : ⟪m, u⟫ = 0
    · by_cases h2 : ⟪m, v⟫ = ⟪m, w⟫
      · obtain ⟨x, hx, hlt⟩ : ∃ x ∈ V, ⟪m, v⟫ < ⟪m, x⟫ := by
          by_contra hcon
          push Not at hcon
          exact hu (h ⟨m, hm0, h1, h2, hcon⟩)
        exact ((hc v).continuousAt.eventually_lt (hc x).continuousAt hlt).mono
          fun q hq hh => absurd (hh.2.2 x hx) (not_le.2 hq)
      · exact (((hc v).sub (hc w)).continuousAt.eventually_ne (sub_ne_zero.2 h2)).mono fun q hq hh => hq (sub_eq_zero.2 hh.2.1)
    · exact (hc'.continuousAt.eventually_ne h1).mono fun q hq hh => hq hh.1
  refine ((isCompact_sphere (0 : ℝ³) 1).eventually_forall_of_forall_eventually
    (P := fun z m => ¬ (⟪m, z⟫ = 0 ∧ ⟪m, v⟫ = ⟪m, w⟫ ∧ ∀ x ∈ V, ⟪m, x⟫ ≤ ⟪m, v⟫)) loc).mono ?_
  rintro z hz ⟨m, hm, h1, h2, h3⟩
  refine absurd ?_ (hz (‖m‖⁻¹ • m) (by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hm)]))
  simp only [real_inner_smul_left]
  exact ⟨by rw [h1, mul_zero], by rw [h2],
    fun x hx => mul_le_mul_of_nonneg_left (h3 x hx) (inv_nonneg.2 (norm_nonneg m))⟩

theorem _root_.Minimality.EdgeShadow.RimEdge.isOverOneSide {V : Finset ℝ³} {w x y : ℝ³} (h : RimEdge V w x y)
    (hw : Minimality.cross w (y - x) ≠ 0) : IsOverOneSide V w x y := by
  refine ⟨-Minimality.cross w (y - x), neg_ne_zero.2 hw, ?_, ?_, fun v hv => ?_⟩
  · rw [inner_neg_left, ← det3_eq_inner_view]; simp only [Minimality.det3_expand]; ring
  · have : ⟪Minimality.cross w (y - x), y - x⟫ = 0 := by
      rw [← det3_eq_inner_view]; simp only [Minimality.det3_expand]; ring
    rw [inner_sub_right] at this
    rw [inner_neg_left, inner_neg_left]; linarith
  · have := h.nonneg v hv
    rw [det3_eq_inner_view, inner_sub_right] at this
    rw [inner_neg_left, inner_neg_left]; linarith

theorem _root_.MinimalityExtra.IsEdge.symm {V : Finset ℝ³} {v w : ℝ³} (h : IsEdge V v w) : IsEdge V w v := by
  obtain ⟨hv, hw, hne, χ, h1, h2, h3⟩ := h
  exact ⟨hw, hv, hne.symm, χ, h2, h1, fun x hx a b => h3 x hx b a⟩

/-- An edge of the rim is an edge of the solid: The plane through it and the direction of the view touches no other vertex. -/
theorem _root_.Minimality.EdgeShadow.RimEdge.isEdge {V : Finset ℝ³} {w x y : ℝ³} (h : RimEdge V w x y) : IsEdge V x y := by
  obtain ⟨hx, hy, hne, h⟩ := h
  have e : ∀ z, ((innerₛₗ ℝ (-Minimality.cross w (y - x))).toAffineMap -
      AffineMap.const ℝ ℝ³ ⟪-Minimality.cross w (y - x), x⟫) z = -Minimality.det3 (y - x) (z - x) w := by
    intro z
    rw [det3_eq_inner_view]
    simp only [FunLike.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap, innerₛₗ_apply_apply, AffineMap.const_apply,
      inner_neg_left, inner_sub_right]
    ring
  refine ⟨hx, hy, hne, _, (e x).trans ?_, (e y).trans ?_, fun z hz h1 h2 => ?_⟩
  · simp only [Minimality.det3_expand, PiLp.sub_apply]; ring
  · simp only [Minimality.det3_expand, PiLp.sub_apply]; ring
  · rw [e]; linarith [h z hz h1 h2]

/-- **The rim has one hill.** Only the edges of the solid over the sides of the shadow need the condition. The screen function is `⟪n, u⟫ ⟪u, x⟫ - ⟪u, u⟫ ⟪n, x⟫`, which is zero at `x = u`. It depends
continuously on `u`, and so the condition survives a small change of the view. -/
theorem hasInwardMotion {V : Finset ℝ³} {n u : ℝ³}
    (hline : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → Minimality.cross (y - x) (z - x) ≠ 0)
    (hcard : 3 ≤ V.card) (hN : ⟪n, u⟫ ≠ 0)
    (h : ∀ v w, IsEdge V v w → IsOverOneSide V u v w → ⟪n, w - v⟫ = 0 ∨
      0 < ⟪n, u⟫ * ⟪u, w - v⟫ * (⟪n, u⟫ * ⟪u, w - v⟫ - ⟪u, u⟫ * ⟪n, w - v⟫)) :
    Minimality.HasInwardMotion V := by
  classical
  have hev : ∀ᶠ z in 𝓝 u, ⟪n, z⟫ ≠ 0 ∧ ∀ t ∈ V ×ˢ V, IsEdge V t.1 t.2 → IsOverOneSide V z t.1 t.2 → ⟪n, t.2 - t.1⟫ = 0 ∨
      0 < ⟪n, z⟫ * ⟪z, t.2 - t.1⟫ * (⟪n, z⟫ * ⟪z, t.2 - t.1⟫ - ⟪z, z⟫ * ⟪n, t.2 - t.1⟫) := by
    refine ((show Continuous fun z : ℝ³ => ⟪n, z⟫ by fun_prop).continuousAt.eventually_ne hN).and
      ((eventually_all_finset _).2 fun t ht => ?_)
    by_cases hE : IsEdge V t.1 t.2
    swap
    · exact Eventually.of_forall fun z h => absurd h hE
    refine (eventually_of_isOverOneSide (fun z => ⟪n, t.2 - t.1⟫ = 0 ∨
      0 < ⟪n, z⟫ * ⟪z, t.2 - t.1⟫ * (⟪n, z⟫ * ⟪z, t.2 - t.1⟫ - ⟪z, z⟫ * ⟪n, t.2 - t.1⟫)) ?_
      (h _ _ hE)).mono fun z hz _ => hz
    by_cases h0 : ⟪n, t.2 - t.1⟫ = 0
    · simp [h0]
    · simp only [h0, false_or]
      exact isOpen_lt continuous_const (by fun_prop)
  obtain ⟨O, hO, hOo, huO⟩ := eventually_nhds_iff.1 hev
  let M : Finset ℝ³ := ((V ×ˢ V ×ˢ V).image fun t => Minimality.cross (t.2.1 - t.1) (t.2.2 - t.1)) ∪
    ((V ×ˢ V).image fun t => t.2 - t.1)
  obtain ⟨w, hwO, hgen⟩ := Minimality.TwoSides.exists_view (G := fun w => w ∈ O) hOo ⟨u, huO⟩ M
  obtain ⟨hNw, hP⟩ := hO w hwO
  have hw0 : w ≠ 0 := by rintro rfl; simp at hNw
  have hgen3 : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → Minimality.det3 (y - x) (z - x) w ≠ 0 :=
    fun x hx y hy z hz h1 h2 h3 => hgen _ (mem_union_left _ (mem_image.2 ⟨(x, y, z), by simp [hx, hy, hz], rfl⟩))
      (hline x hx y hy z hz h1 h2 h3)
  have hdepth : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ⟪w, y - x⟫ ≠ 0 := by
    intro x hx y hy hne
    rw [real_inner_comm]
    exact hgen _ (mem_union_right _ (mem_image.2 ⟨(x, y), by simp [hx, hy], rfl⟩)) (sub_ne_zero.2 hne.symm)
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 hcard
  obtain ⟨p, q, hpq⟩ := Minimality.TwoSides.exists_rimEdge hgen3 ha hb hc hab hac hbc
  have third := Minimality.TwoSides.exists_third ha hb hc hab hac hbc
  have hcr : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → Minimality.cross w (y - x) ≠ 0 := by
    intro x hx y hy hne h0
    obtain ⟨r, hr, h1, h2⟩ := third x y
    exact hgen3 x hx y hy r hr hne h1.symm h2.symm (by rw [det3_eq_inner_view, h0, inner_zero_left])
  -- the screen function
  set L : ℝ³ → ℝ := fun v => ⟪n, w⟫ * (⟪n, w⟫ * ⟪w, v⟫ - ⟪w, w⟫ * ⟪n, v⟫) with hL
  have hLadd : ∀ (r s t : ℝ) (e f : ℝ³), L (r • e + s • f + t • w) = r * L e + s * L f := by
    intro r s t e f
    simp only [hL, inner_add_right, real_inner_smul_right]; ring
  have hLsub : ∀ e f, L (e - f) = L e - L f := by
    intro e f; simp only [hL, inner_sub_right]; ring
  -- on the rim it changes like the depth
  have hdown : ∀ x ∈ V, ∀ y ∈ V, IsEdge V x y → IsOverOneSide V w x y → ⟪x, w⟫ ≤ ⟪y, w⟫ → L (x - y) < 0 := by
    intro x hx y hy hE hs hle
    have hne := hE.2.2.1
    have h1 : 0 < ⟪w, y - x⟫ := by
      refine lt_of_le_of_ne ?_ (hdepth x hx y hy hne).symm
      rw [inner_sub_right, real_inner_comm, real_inner_comm x w]; linarith
    have e : L (x - y) = -(⟪n, w⟫ * (⟪n, w⟫ * ⟪w, y - x⟫ - ⟪w, w⟫ * ⟪n, y - x⟫)) := by
      simp only [hL, inner_sub_right]; ring
    rw [e, neg_lt_zero]
    rcases hP (x, y) (by simp [hx, hy]) hE hs with h2 | h2
    · simp only at h2
      rw [h2, mul_zero, sub_zero, ← mul_assoc]
      exact mul_pos (mul_self_pos.2 hNw) h1
    · simp only at h2
      exact (mul_pos_iff_of_pos_left h1).1 (by linarith)
  obtain ⟨top, htop, hmax⟩ := V.exists_max_image L ⟨a, ha⟩
  obtain ⟨r, hr, hrp, hrq⟩ := third p q
  refine hasInwardMotion_of_localPeaks (p := p) (q := q) (r := r) (top := top) (σ := 1) (Or.inl rfl) hw0 hgen3
    (by rwa [one_smul]) hr hrp hrq ?_
  rw [one_smul]
  intro x y z hxy hyz hyt
  by_contra hcon
  push Not at hcon
  obtain ⟨hyx, hzy⟩ := hcon
  have hx := hxy.1
  have hy := hxy.2.1
  have hz := hyz.2.1
  have hxz : x ≠ z := by
    rintro rfl
    obtain ⟨t, ht, t1, t2⟩ := third x y
    have a1 := hxy.2.2.2 t ht t1 t2
    have a2 := hyz.2.2.2 t ht t2 t1
    rw [Minimality.EdgeShadow.det3_reverse] at a1
    linarith
  have L1 : L (x - y) < 0 := hdown x hx y hy hxy.isEdge (hxy.isOverOneSide (hcr x hx y hy hxy.2.2.1)) hyx
  have L2 : L (z - y) < 0 := by
    obtain ⟨m, m0, m1, m2, m3⟩ := hyz.isOverOneSide (hcr y hy z hz hyz.2.2.1)
    exact hdown z hz y hy hyz.isEdge.symm ⟨m, m0, m1, m2.symm, by rwa [← m2]⟩ hzy
  obtain ⟨r, s, t, hr, hs, e⟩ := Minimality.TwoSides.cone hxy hyz hxz top htop
  have L3 : 0 ≤ L (top - y) := by rw [hLsub]; linarith [hmax y hy]
  have hxt : x ≠ top := by rintro rfl; linarith
  have e' := e
  rw [e, hLadd] at L3
  have hr0 : r = 0 := by nlinarith [mul_nonneg hr (neg_nonneg.2 L1.le), mul_nonneg hs (neg_nonneg.2 L2.le)]
  have hs0 : s = 0 := by nlinarith [mul_nonneg hr (neg_nonneg.2 L1.le), mul_nonneg hs (neg_nonneg.2 L2.le)]
  rw [hr0, hs0, zero_smul, zero_smul, zero_add, zero_add] at e'
  refine hgen3 y hy x hx top htop hxy.2.2.1.symm hyt hxt ?_
  rw [e']; simp only [Minimality.det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

/-- A vertex whose shadow is inside of the shadow of `A` is not over a side. -/
theorem exists_lt_of_mem_interior {A : Set ℝ³} {u v m : ℝ³} (hm : m ≠ 0) (hu : ⟪m, u⟫ = 0)
    (hv : v ∈ interior {x : ℝ³ | ∃ t : ℝ, x + t • u ∈ convexHull ℝ A}) : ∃ x ∈ A, ⟪m, v⟫ < ⟪m, x⟫ := by
  have hc : Continuous fun ε : ℝ => v + ε • m := by fun_prop
  have h0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), v + ε • m ∈ {x : ℝ³ | ∃ t : ℝ, x + t • u ∈ convexHull ℝ A} :=
    mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds
      (by rw [zero_smul, add_zero]; exact mem_interior_iff_mem_nhds.1 hv))
  obtain ⟨ε, ⟨t, ht⟩, hε⟩ := (h0.and self_mem_nhdsWithin).exists
  by_contra hcon
  push Not at hcon
  have h1 : convexHull ℝ A ⊆ {x | ⟪m, x⟫ ≤ ⟪m, v⟫} :=
    convexHull_min hcon (convex_halfSpace_le (innerₛₗ ℝ m).isLinear _)
  have h2 : ⟪m, v + ε • m + t • u⟫ ≤ ⟪m, v⟫ := h1 ht
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hu, mul_zero, add_zero] at h2
  have h3 : 0 < ε * ⟪m, m⟫ := mul_pos hε (real_inner_self_pos.2 hm)
  linarith

theorem not_isOverOneSide_left {V : Finset ℝ³} {A : Set ℝ³} {u v w : ℝ³} (hA : ∀ x ∈ A, x ∈ V)
    (hv : v ∈ interior {x : ℝ³ | ∃ t : ℝ, x + t • u ∈ convexHull ℝ A}) : ¬ IsOverOneSide V u v w := by
  rintro ⟨m, hm, h1, -, h3⟩
  obtain ⟨x, hx, hlt⟩ := exists_lt_of_mem_interior hm h1 hv
  exact absurd (h3 x (hA x hx)) (not_le.2 hlt)

theorem _root_.MinimalityExtra.IsOverOneSide.symm {V : Finset ℝ³} {u v w : ℝ³} (h : IsOverOneSide V u v w) :
    IsOverOneSide V u w v := by
  obtain ⟨m, h0, h1, h2, h3⟩ := h
  exact ⟨m, h0, h1, h2.symm, by rwa [← h2]⟩

end LinearDepth

open LinearDepth

theorem depthsLikeALinearFunctionIsLocallyRupert : DepthsLikeALinearFunctionIsLocallyRupert := by
  intro V u l hV hcard hu hl h
  have hW : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  have hN : ⟪u - l, u⟫ = ⟪u, u⟫ := by rw [inner_sub_left, hl, sub_zero]
  refine (LinearDepth.hasInwardMotion (n := u - l) (u := u) (Minimality.EdgeShadow.cross_ne_zero_of_convexIndependent hV)
    hcard (by rw [hN]; exact hW.ne') fun v w hE hs => ?_).isLocallyRupert
  obtain ⟨hv, hw, hne, -⟩ := hE
  rcases h v hv w hw hne hs with h1 | h1
  · left; rw [inner_sub_left, h1, sub_self]
  · right
    rw [hN, inner_sub_left]
    have := mul_pos (mul_pos hW hW) h1
    linarith

theorem twoParallelFacesAtAnAngleIsLocallyRupert : TwoParallelFacesAtAnAngleIsLocallyRupert := by
  intro V n u hV hcard hN hin h
  refine (LinearDepth.hasInwardMotion (n := n) (u := u) (Minimality.EdgeShadow.cross_ne_zero_of_convexIndependent hV)
    hcard hN.ne' fun v w hE hs => ?_).isLocallyRupert
  obtain ⟨hv, hw, -⟩ := hE
  have hW : 0 ≤ ⟪u, u⟫ := real_inner_self_nonneg
  have key : ∀ g ∈ V, ∀ f ∈ V, ⟪n, g⟫ = 0 → ⟪n, f⟫ = 1 → IsOverOneSide V u g f →
      0 < ⟪n, u⟫ * ⟪u, f - g⟫ * (⟪n, u⟫ * ⟪u, f - g⟫ - ⟪u, u⟫) := by
    intro g hg f hf g0 f1 hs
    rcases h g hg f hf g0 f1 hs with h1 | h1
    · have h2 := mul_neg_of_pos_of_neg hN h1
      exact mul_pos_of_neg_of_neg h2 (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  rcases hin v hv with v0 | v1 | hv'
  · rcases hin w hw with w0 | w1 | hw'
    · left; rw [inner_sub_right, v0, w0, sub_zero]
    · right
      have := key v hv w hw v0 w1 hs
      rwa [inner_sub_right n, v0, w1, sub_zero, mul_one]
    · exact absurd hs.symm (not_isOverOneSide_left (fun x hx => hx) hw')
  · rcases hin w hw with w0 | w1 | hw'
    · right
      have := key w hw v hv w0 v1 hs.symm
      rw [inner_sub_right n, v1, w0]
      rw [← neg_sub w v, inner_neg_right] at this
      linarith
    · left; rw [inner_sub_right, v1, w1, sub_self]
    · exact absurd hs.symm (not_isOverOneSide_left (fun x hx => hx) hw')
  · exact absurd hs (not_isOverOneSide_left (fun x hx => hx) hv')

theorem faceThatHidesTheRestIsLocallyRupert : FaceThatHidesTheRestIsLocallyRupert := by
  intro V n d c hV hcard hN hin
  refine (LinearDepth.hasInwardMotion (n := n) (u := d) (Minimality.EdgeShadow.cross_ne_zero_of_convexIndependent hV)
    hcard hN fun v w hE hs => Or.inl ?_).isLocallyRupert
  obtain ⟨hv, hw, -⟩ := hE
  rcases hin v hv with v0 | hv'
  · rcases hin w hw with w0 | hw'
    · rw [inner_sub_right, v0, w0, sub_self]
    · exact absurd hs.symm (not_isOverOneSide_left (fun _ => And.left) hw')
  · exact absurd hs (not_isOverOneSide_left (fun _ => And.left) hv')

end MinimalityExtra

end
