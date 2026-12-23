module

public import Minimality.Type29.ChamberFifthCollar
public import Mathlib.Topology.Algebra.Affine

@[expose] public section

/-! Finite band certificates along Type 29 cap rays. -/

set_option autoImplicit false
open scoped Topology
open Minimality.NF29 Minimality.H29K1

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- Contracting the far hull towards vertex 5 fits inside the near hull. -/
theorem fifthRayHull_contract_subset (w : ℝ³) {a s : ℝ}
    (ha : 0 ≤ a) (has : a ≤ s) (hs : 0 < s) :
    AffineMap.homothety (x 5) (a/s) '' fifthRayHull x w s ⊆ fifthRayHull x w a := by
  let H := AffineMap.homothety (x 5) (a/s)
  let y := Function.update x 6 (x 5 - a • w)
  change H '' convexHull ℝ (Set.range (Function.update x 6 (x 5 - s • w))) ⊆ convexHull ℝ (Set.range y)
  rw [AffineMap.image_convexHull]
  apply convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  by_cases hi : i = 6
  · subst i
    have he : H (x 5 - s • w) = x 5 - a • w := by
      dsimp only [H]
      rw [AffineMap.homothety_apply]
      change (a/s) • ((x 5 - s • w) - x 5) + x 5 = x 5 - a • w
      rw [show (x 5 - s • w) - x 5 = -(s • w) by abel, smul_neg, smul_smul,
        div_mul_cancel₀ _ hs.ne']
      abel
    rw [Function.update_self, he]
    exact subset_convexHull ℝ _ ⟨6, by simp [y]⟩
  · rw [Function.update_of_ne hi]
    have h5 : x 5 ∈ convexHull ℝ (Set.range y) := subset_convexHull ℝ _ ⟨5, by simp [y]⟩
    have hx : x i ∈ convexHull ℝ (Set.range y) :=
      subset_convexHull ℝ _ ⟨i, by simp [y, Function.update_of_ne hi]⟩
    have hmix := (convex_convexHull ℝ (Set.range y)) h5 hx
      (sub_nonneg.mpr ((div_le_one hs).2 has)) (div_nonneg ha hs.le) (sub_add_cancel 1 (a/s))
    have he : (1-a/s) • x 5 + (a/s) • x i = H (x i) := by
      dsimp only [H]
      rw [AffineMap.homothety_apply]
      change _ = (a/s) • (x i-x 5) + x 5
      module
    rwa [he] at hmix

set_option maxHeartbeats 400000 in
/-- Any strict fit at a positive cap distance certifies a band
straddling that distance. -/
theorem fifthRay_exists_band (w : ℝ³) {s : ℝ} (hs : 0 < s)
    (hfit : IsRupertSet (fifthRayHull x w s)) :
    ∃ a b : ℝ, 0 < a ∧ a < s ∧ s < b ∧ IsRupertPair (fifthRayHull x w b) (fifthRayHull x w a) := by
  obtain ⟨R,hR,d,Q,hQ,hfit⟩ := hfit
  let f := full_transform_affine d ⟨R,hR⟩
  let g := proj_xy_rotation_is_affine ⟨Q,hQ⟩
  let z := g (x 5)
  let V (b : ℝ) := Function.update x 6 (x 5-b • w)
  let U := interior (g '' fifthRayHull x w s)
  rw [proj_xy_eq_proj_xyL] at hfit
  change closure (f '' fifthRayHull x w s) ⊆ U at hfit
  let F (a b : ℝ) (i : Fin 7) := AffineMap.homothety z (s/a) (f (V b i))
  have hV (i : Fin 7) : Continuous fun b => V b i := by
    by_cases hi : i = 6
    · subst i
      simpa [V] using (show Continuous (fun b : ℝ => x 5-b • w) by fun_prop)
    · simp [V, Function.update_of_ne hi, continuous_const]
  have hF (i : Fin 7) : ContinuousAt (fun p : ℝ × ℝ => F p.1 p.2 i) (s,s) := by
    have hf := f.continuous_of_finiteDimensional.comp (hV i)
    have hdiv : ContinuousAt (fun p : ℝ × ℝ => s/p.1) (s,s) :=
      continuousAt_const.div continuous_fst.continuousAt hs.ne'
    change ContinuousAt (fun p : ℝ × ℝ => (s/p.1) • (f (V p.2 i)-z)+z) (s,s)
    exact (hdiv.smul ((hf.comp continuous_snd).continuousAt.sub continuousAt_const)).add continuousAt_const
  have hcenter (i : Fin 7) : F s s i ∈ U := by
    have hm : V s i ∈ fifthRayHull x w s := subset_convexHull ℝ _ ⟨i,rfl⟩
    have hi := hfit (subset_closure ⟨V s i,hm,rfl⟩)
    dsimp only [F]
    rw [div_self hs.ne', AffineMap.homothety_one]
    exact hi
  have hall : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,s), ∀ i, F p.1 p.2 i ∈ U := by
    rw [Filter.eventually_all]
    intro i
    exact (hF i) (isOpen_interior.mem_nhds (hcenter i))
  have hall' : {p : ℝ × ℝ | ∀ i, F p.1 p.2 i ∈ U} ∈ 𝓝 ((s,s) : ℝ × ℝ) := hall
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hall'
  let δ := min ε s / 2
  have hδ : 0 < δ := half_pos (lt_min hε hs)
  have hδε : δ < ε := (half_lt_self (lt_min hε hs)).trans_le (min_le_left _ _)
  have hδs : δ < s := (half_lt_self (lt_min hε hs)).trans_le (min_le_right _ _)
  let a := s-δ
  let b := s+δ
  have ha : 0 < a := sub_pos.mpr hδs
  have has : a < s := sub_lt_self _ hδ
  have hsb : s < b := lt_add_of_pos_right _ hδ
  have hab : (a,b) ∈ Metric.ball (s,s) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    dsimp [a,b]
    rw [show s-δ-s = -δ by ring, show s+δ-s = δ by ring, abs_neg, abs_of_pos hδ]
    exact ⟨hδε,hδε⟩
  have hverts := hball (a := (a,b)) hab
  change ∀ i : Fin 7, F a b i ∈ U at hverts
  let H := AffineMap.homothety z (s/a)
  let J := AffineMap.homothety z (a/s)
  have hU : Convex ℝ U := (((convex_convexHull ℝ _).affine_image g).interior)
  have hsub : (H.comp f) '' fifthRayHull x w b ⊆ U := by
    change (H.comp f) '' convexHull ℝ (Set.range (V b)) ⊆ U
    rw [AffineMap.image_convexHull]
    apply convexHull_min ?_ hU
    rintro _ ⟨_, ⟨i,rfl⟩,rfl⟩
    exact hverts i
  have hJ : J '' (g '' fifthRayHull x w s) ⊆ g '' fifthRayHull x w a := by
    rintro _ ⟨_, ⟨p,hp,rfl⟩,rfl⟩
    refine ⟨AffineMap.homothety (x 5) (a/s) p,
      fifthRayHull_contract_subset w ha.le has.le hs ⟨p,hp,rfl⟩, ?_⟩
    dsimp only [J, z]
    simp only [AffineMap.homothety_apply, AffineMap.map_vadd, map_smul, AffineMap.linear_apply_vsub]
  have hhome : IsOpenMap J := AffineMap.homothety_isOpenMap z (a/s) (div_ne_zero ha.ne' hs.ne')
  have hJint : J '' U ⊆ interior (g '' fifthRayHull x w a) := by
    apply interior_maximal _ (hhome _ isOpen_interior)
    exact (Set.image_mono interior_subset).trans hJ
  refine ⟨a,b,ha,has,hsb,R,hR,d,Q,hQ,?_⟩
  rw [proj_xy_eq_proj_xyL]
  change closure (f '' fifthRayHull x w b) ⊆ interior (g '' fifthRayHull x w a)
  have hclosed : IsClosed (f '' fifthRayHull x w b) :=
    ((Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)).image f.continuous_of_finiteDimensional |>.isClosed
  rw [hclosed.closure_eq]
  rintro _ ⟨p,hp,rfl⟩
  apply hJint
  refine ⟨H (f p), hsub ⟨p,hp,rfl⟩, ?_⟩
  have hr : (a/s)*(s/a)=1 := by field_simp [ha.ne',hs.ne']
  change J (H (f p)) = f p
  simp only [J,H,AffineMap.homothety_apply]
  change (a/s) • ((s/a) • (f p-z)+z-z)+z = f p
  rw [add_sub_cancel_right, smul_smul, hr, one_smul,sub_add_cancel]

/-- A finite family of endpoint fits covers a set of cap distances. -/
def FifthRayBandCover (x : Fin 7 → ℝ³) (w : ℝ³) (D : Set ℝ) : Prop :=
  ∃ B : Finset (ℝ × ℝ),
    (∀ p ∈ B, 0 < p.1 ∧ IsRupertPair (fifthRayHull x w p.2) (fifthRayHull x w p.1)) ∧
    D ⊆ ⋃ p ∈ B, Set.Ioo p.1 p.2

/-- A closed positive cap-distance interval is entirely Rupert
exactly when finitely many strict endpoint fits cover the interval. -/
theorem fifthRay_finite_band_cover_iff (w : ℝ³) {l u : ℝ} (hl : 0 < l) :
    (∀ s ∈ Set.Icc l u, IsRupertSet (fifthRayHull x w s)) ↔
      FifthRayBandCover x w (Set.Icc l u) := by
  classical
  constructor
  · intro h
    let I := {p : ℝ × ℝ // 0 < p.1 ∧ IsRupertPair (fifthRayHull x w p.2) (fifthRayHull x w p.1)}
    have hcover : Set.Icc l u ⊆ ⋃ p : I, Set.Ioo p.val.1 p.val.2 := by
      intro s hs
      obtain ⟨a,b,ha,has,hsb,hf⟩ := fifthRay_exists_band w (hl.trans_le hs.1) (h s hs)
      exact Set.mem_iUnion.mpr ⟨⟨(a,b),ha,hf⟩,has,hsb⟩
    obtain ⟨B,hB⟩ := isCompact_Icc.elim_finite_subcover (fun p : I => Set.Ioo p.val.1 p.val.2) (fun _ => isOpen_Ioo) hcover
    refine ⟨B.image Subtype.val, ?_, ?_⟩
    · intro p hp
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
      exact q.property
    · intro s hs
      obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hB hs)
      obtain ⟨hp,hs'⟩ := Set.mem_iUnion.mp hp
      exact Set.mem_iUnion.mpr ⟨p.val, Set.mem_iUnion.mpr ⟨Finset.mem_image_of_mem Subtype.val hp,hs'⟩⟩
  · rintro ⟨B,hB,hcover⟩ s hs
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hcover hs)
    obtain ⟨hp,hs⟩ := Set.mem_iUnion.mp hp
    obtain ⟨ha,hfit⟩ := hB p hp
    have h := rupert_fifth_ray_of_band w ha.le hs.1.le hs.2.le hfit
    have hrange : (↑(Finset.univ.image (Function.update x 6 (x 5-s • w))) : Set ℝ³) =
        Set.range (Function.update x 6 (x 5-s • w)) := by ext p; simp
    simpa only [hrange, fifthRayHull] using (rupert_iff_rupert_set _).1 h

/-- A fit with the base as outer hull covers an initial segment,
including the collapsed cap. The rest can be covered by positive bands. -/
def FifthEdgeIntervalBandCover (N : NF29 x) : Prop :=
  let r := (1 - N.t) / N.s
  let w := (x 1 - x 4) + r • (x 5 - x 1)
  let D := fifthEdgeCapDistances N r
  (0 < sInf D ∧ FifthRayBandCover x w (Set.Icc (sInf D) (sSup D))) ∨
    ∃ c > 0, IsRupertPair (fifthRayHull x w c) (fifthRayHull x w 0) ∧
      FifthRayBandCover x w (Set.Icc c (sSup D))

private theorem fifthRay_rupertSet_of_band (w : ℝ³) {a s b : ℝ}
    (ha : 0 ≤ a) (has : a ≤ s) (hsb : s ≤ b)
    (hfit : IsRupertPair (fifthRayHull x w b) (fifthRayHull x w a)) :
    IsRupertSet (fifthRayHull x w s) := by
  have hf := rupert_fifth_ray_of_band w ha has hsb hfit
  have hrange : (↑(Finset.univ.image (Function.update x 6 (x 5-s • w))) : Set ℝ³) =
      Set.range (Function.update x 6 (x 5-s • w)) := by ext p; simp
  simpa only [hrange, fifthRayHull] using (rupert_iff_rupert_set _).1 hf

/-- The collapsed cap has an initial certified band of positive length
on every ray because the six fixed vertices admit a strict fit. -/
theorem fifthRay_initial_band (N : NF29 x) (w : ℝ³) :
    ∃ c > 0, IsRupertPair (fifthRayHull x w c) (fifthRayHull x w 0) := by
  obtain ⟨ε, hε, hcollar⟩ := fifthEdge_base_cap_collar N
  let c := ε / (2 * (‖w‖ + 1))
  have hden : 0 < 2 * (‖w‖ + 1) := mul_pos (by norm_num) (by positivity)
  have hc : 0 < c := div_pos hε hden
  have hce : c * (2 * (‖w‖ + 1)) = ε := div_mul_cancel₀ _ hden.ne'
  have hd : dist (x 5 - c • w) (x 5) < ε := by
    rw [dist_eq_norm, show (x 5-c • w)-x 5 = -(c • w) by abel, norm_neg,
      norm_smul, Real.norm_of_nonneg hc.le]
    nlinarith only [hce, hc, mul_nonneg hc.le (norm_nonneg w)]
  have h5 : x 5 ∈ fifthEdgeBaseHull x := subset_convexHull ℝ _ ⟨5, by decide, rfl⟩
  refine ⟨c, hc, ?_⟩
  rw [fifthRayHull_zero]
  exact hcollar _ ⟨x 5, h5, hd⟩

/-- Finite band coverage is complete for the closed admissible interval,
including when the near endpoint is zero. -/
theorem fifthEdge_interval_band_cover_iff (N : NF29 x) (ht : N.t < 1) (hOB : OB6 x) :
    let r := (1 - N.t) / N.s
    let w := (x 1 - x 4) + r • (x 5 - x 1)
    let D := fifthEdgeCapDistances N r
    FifthEdgeIntervalBandCover N ↔
      ∀ s ∈ Set.Icc (sInf D) (sSup D), IsRupertSet (fifthRayHull x w s) := by
  let r := (1 - N.t) / N.s
  let w := (x 1 - x 4) + r • (x 5 - x 1)
  let D := fifthEdgeCapDistances N r
  have hmem : N.s ∈ D := mem_fifthEdgeCapDistances N ht hOB
  have hl : 0 ≤ sInf D := le_csInf ⟨N.s, hmem⟩ fun _ hs => hs.1.1.le
  change FifthEdgeIntervalBandCover N ↔
    ∀ s ∈ Set.Icc (sInf D) (sSup D), IsRupertSet (fifthRayHull x w s)
  constructor
  · rintro (⟨ha, hbands⟩ | ⟨c, hc, hinitial, hbands⟩) s hs
    · exact (fifthRay_finite_band_cover_iff w ha).2 hbands s hs
    · by_cases hsc : s ≤ c
      · exact fifthRay_rupertSet_of_band w le_rfl (hl.trans hs.1) hsc hinitial
      · exact (fifthRay_finite_band_cover_iff w hc).2 hbands s ⟨(le_of_not_ge hsc), hs.2⟩
  · intro h
    rcases hl.eq_or_lt with hzero | hpos
    · obtain ⟨c, hc, hfit⟩ := fifthRay_initial_band N w
      refine Or.inr ⟨c, hc, hfit, (fifthRay_finite_band_cover_iff w hc).1 ?_⟩
      intro s hs
      exact h s ⟨hzero ▸ hc.le.trans hs.1, hs.2⟩
    · exact Or.inl ⟨hpos, (fifthRay_finite_band_cover_iff w hpos).1 h⟩

theorem rupert_of_fifthEdge_interval_band_cover (N : NF29 x)
    (ht : N.t < 1) (hOB : OB6 x) (hcover : FifthEdgeIntervalBandCover N) :
    IsRupert (Finset.univ.image x) := by
  let r := (1 - N.t) / N.s
  let w := (x 1 - x 4) + r • (x 5 - x 1)
  let D := fifthEdgeCapDistances N r
  have hmem : N.s ∈ D := mem_fifthEdgeCapDistances N ht hOB
  have hlower : BddBelow D := ⟨0, fun _ hs => hs.1.1.le⟩
  have hupper : BddAbove D := ⟨_, fun _ hs => hs.2.1.le⟩
  have hf : IsRupertSet (fifthRayHull x w N.s) :=
    (fifthEdge_interval_band_cover_iff N ht hOB).1 hcover N.s
      ⟨csInf_le hlower hmem, le_csSup hupper hmem⟩
  have hx := congrArg (fun v : ℝ³ => x 5-v) (fifthEdge_eq_smul_of_slope N)
  rw [sub_sub_cancel] at hx
  have hrange : (↑(Finset.univ.image x) : Set ℝ³) = Set.range x := by ext p; simp
  apply (rupert_iff_rupert_set _).2
  simpa only [fifthRayHull, w, r, ← hx, Function.update_eq_self, hrange] using hf

end Minimality.H29

end
