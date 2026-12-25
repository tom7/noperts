module

public import MinimalityExtra.EdgeShadowLevel
public import Minimality.SixClass
public import Minimality.InwardOpen

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

/-!
# Vertices close together

Let `K0` be a solid with a marked point `x`, and let `u` be a view direction. Suppose that a rigid motion moves the
shadow of every vertex except `x` strictly inwards, and moves `x` to a point whose shadow is well inside the shadow of
`K0`. Then `x` may be replaced by any number of points close to `x`: the same motion moves the whole shadow strictly
inwards, so the new solid is locally Rupert. "Close" has an explicit size in terms of the depth `r` of the moved `x`
and the rotation speed `|w|`.
-/

namespace MinimalityExtra

/-- A rotation velocity is orthogonal to the point it moves, so adding it lengthens a vector by a bounded factor. -/
theorem norm_add_smul_cross_le (w e : ℝ³) (s : ℝ) : ‖e + s • cross w e‖ ≤ √(1 + s ^ 2 * ‖w‖ ^ 2) * ‖e‖ := by
  have h : ‖e + s • cross w e‖ ^ 2 ≤ (1 + s ^ 2 * ‖w‖ ^ 2) * ‖e‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, cross, PiLp.inner_apply, Fin.sum_univ_three, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (w 0 * e 0 + w 1 * e 1 + w 2 * e 2))]
  calc ‖e + s • cross w e‖ = √(‖e + s • cross w e‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((1 + s ^ 2 * ‖w‖ ^ 2) * ‖e‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = √(1 + s ^ 2 * ‖w‖ ^ 2) * ‖e‖ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

/-- A linear bound that holds at a point of the hull holds at one of the points. -/
theorem exists_inner_ge_of_mem_convexHull {K : Finset ℝ³} {q : ℝ³} (hq : q ∈ convexHull ℝ (K : Set ℝ³)) (m : ℝ³) :
    ∃ p ∈ K, ⟪m, q⟫ ≤ ⟪m, p⟫ :=
  ((innerₛₗ ℝ m).convexOn convex_univ).exists_ge_of_mem_convexHull (Set.subset_univ _) hq

/-- A criterion for an inward motion with velocity `w × p + τ` at the view `u`: it moves every point that is extreme
in a direction `m` of the screen against `m`. The second condition says that the shadow contains a disc. -/
theorem hasInwardMotion_of_screen {K : Finset ℝ³} {u w τ : ℝ³} (hu : u ≠ 0)
    (hdisc : ∀ v ∈ K, ∃ c : ℝ³, ∃ ρ > 0, ∀ m : ℝ³, ⟪m, u⟫ = 0 → ∃ q ∈ K, ⟪m, c⟫ + ρ * ‖m‖ ≤ ⟪m, q⟫)
    (h : ∀ v ∈ K, ∀ m : ℝ³, ⟪m, u⟫ = 0 → m ≠ 0 → (∀ q ∈ K, ⟪m, q⟫ ≤ ⟪m, v⟫) → ⟪m, cross w v + τ⟫ < 0) :
    HasInwardMotion K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨1, one_mem _, 0, 0, by simp [FirstOrderInward]⟩
  obtain ⟨c, ρ, hρ, H⟩ := hdisc x hx
  -- in every screen direction the shadow has positive width
  have wide : ∀ m : ℝ³, ⟪m, u⟫ = 0 → m ≠ 0 → ∃ q ∈ K, ⟪m, q - x⟫ ≠ 0 := by
    intro m hm hm0
    by_contra hc
    push Not at hc
    obtain ⟨q₁, hq₁, h1⟩ := H m hm
    obtain ⟨q₂, hq₂, h2⟩ := H (-m) (by rw [inner_neg_left, hm, neg_zero])
    have e1 := hc q₁ hq₁
    have e2 := hc q₂ hq₂
    rw [inner_sub_right] at e1 e2
    rw [inner_neg_left, inner_neg_left, norm_neg] at h2
    have := mul_pos hρ (norm_pos_iff.2 hm0)
    linarith
  have hex : ∃ m : ℝ³, ⟪m, u⟫ = 0 ∧ m ≠ 0 := by
    have key : ∀ a : ℝ³, cross u a ≠ 0 → ∃ m : ℝ³, ⟪m, u⟫ = 0 ∧ m ≠ 0 :=
      fun a ha => ⟨cross u a, inner_cross_left u a, ha⟩
    by_contra hc
    have z : ∀ a : ℝ³, cross u a = 0 := fun a => by
      by_contra ha; exact hc (key a ha)
    apply hu
    have h0 := z !₂[1, 0, 0]
    have h1 := z !₂[0, 1, 0]
    have a1 := congrArg (fun v : ℝ³ => v 1) h0
    have a2 := congrArg (fun v : ℝ³ => v 2) h0
    have b2 := congrArg (fun v : ℝ³ => v 2) h1
    simp [cross] at a1 a2 b2
    ext i
    fin_cases i <;> simp [a1, a2, b2]
  obtain ⟨m, hm, hm0⟩ := hex
  obtain ⟨y, hy, hym⟩ := wide m hm hm0
  have hn0 : cross u (y - x) ≠ 0 := by
    intro h0
    apply hym
    have e : ⟪u, u⟫ * ⟪m, y - x⟫ = ⟪m, u⟫ * ⟪u, y - x⟫ := by
      have a0 := congrArg (fun v : ℝ³ => v 0) h0
      have a1 := congrArg (fun v : ℝ³ => v 1) h0
      have a2 := congrArg (fun v : ℝ³ => v 2) h0
      simp only [cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.zero_apply] at a0 a1 a2
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      linear_combination (m 2 * u 1 - m 1 * u 2) * a0 + (m 0 * u 2 - m 2 * u 0) * a1 +
        (m 1 * u 0 - m 0 * u 1) * a2
    rw [hm, zero_mul] at e
    exact (mul_eq_zero.1 e).resolve_left (inner_self_ne_zero.2 hu)
  obtain ⟨z, hz, hzn⟩ := wide _ (inner_cross_left u (y - x)) hn0
  have hdet : Minimality.det3 (y - x) (z - x) u ≠ 0 := by
    have e : Minimality.det3 (y - x) (z - x) u = ⟪cross u (y - x), z - x⟫ := by
      simp only [Minimality.det3, Minimality.cross, cross, PiLp.inner_apply,
        Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rwa [e]
  refine Minimality.EdgeShadow.hasInwardMotion_of_normals (ω := w) (τ := τ) hu hx hy hz hdet
    fun v hv n hn hnu hmax => ?_
  exact h v hv n hnu (by rintro rfl; simp at hn) hmax

/-- **A vertex split into close points.** `K0` lies in the hull of `K`. At the view `u` the motion
`p ↦ w × (p - x) + t` moves every point of `K0` except `x` that is extreme in a screen direction `m` against `m`, and
the disc of radius `r` about the shadow of `x + t` lies in the shadow of `K0`. Every point of `K` is a point of `K0`
other than `x`, or has distance less than `r / √(1 + |w|²)` from `x`. Then `K` has an inward motion at the view `u`,
so it is locally Rupert. -/
theorem hasInwardMotion_of_close_points {K0 K : Finset ℝ³} {u w t x : ℝ³} {r : ℝ} (hu : u ≠ 0) (hr : 0 < r)
    (h0 : ∀ p ∈ K0, p ∈ convexHull ℝ (K : Set ℝ³))
    (hin : ∀ m : ℝ³, ⟪m, u⟫ = 0 → m ≠ 0 → ∀ p ∈ K0, p ≠ x → (∀ q ∈ K0, ⟪m, q⟫ ≤ ⟪m, p⟫) →
      ⟪m, cross w (p - x) + t⟫ < 0)
    (hdisc : ∀ m : ℝ³, ⟪m, u⟫ = 0 → ∃ p ∈ K0, ⟪m, x + t⟫ + r * ‖m‖ ≤ ⟪m, p⟫)
    (hnear : ∀ v ∈ K, v ∈ K0 ∧ v ≠ x ∨ ‖v - x‖ < r / √(1 + ‖w‖ ^ 2)) : HasInwardMotion K := by
  have vel : ∀ v : ℝ³, cross w v + (t - cross w x) = cross w (v - x) + t := fun v => by
    have : cross w (v - x) = cross w v - cross w x := by
      ext i; fin_cases i <;> simp [cross] <;> ring
    rw [this]; abel
  refine hasInwardMotion_of_screen (w := w) (τ := t - cross w x) hu (fun _ _ => ⟨x + t, r, hr, fun m hm => ?_⟩)
    fun v hv m hm hm0 hmax => ?_
  · obtain ⟨p, hp, hle⟩ := hdisc m hm
    obtain ⟨q, hq, hpq⟩ := exists_inner_ge_of_mem_convexHull (h0 p hp) m
    exact ⟨q, hq, hle.trans hpq⟩
  have top : ∀ p ∈ K0, ⟪m, p⟫ ≤ ⟪m, v⟫ := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := exists_inner_ge_of_mem_convexHull (h0 p hp) m
    exact hpq.trans (hmax q hq)
  rw [vel]
  rcases hnear v hv with ⟨hv0, hvx⟩ | hlt
  · exact hin m hm hm0 v hv0 hvx top
  obtain ⟨p, hp, hle⟩ := hdisc m hm
  have hlen : ‖(v - x) + cross w (v - x)‖ < r := by
    have := norm_add_smul_cross_le w (v - x) 1
    rw [one_smul, one_pow, one_mul] at this
    rw [lt_div_iff₀ (by positivity), mul_comm] at hlt
    exact this.trans_lt hlt
  have hcs := (real_inner_le_norm m ((v - x) + cross w (v - x))).trans_lt
    (mul_lt_mul_of_pos_left hlen (norm_pos_iff.2 hm0))
  have := hle.trans (top p hp)
  simp only [inner_add_right, inner_sub_right] at hcs this ⊢
  linarith

/-- **A short edge.** Contract the edge `xy` of `K` to its midpoint `z`, giving `K0`. If the motion satisfies the two
conditions for `K0` and `z`, and the edge is shorter than `2 r / √(1 + |w|²)`, then `K` has an inward motion. -/
theorem hasInwardMotion_of_short_edge {K : Finset ℝ³} {u w t x y z : ℝ³} {r : ℝ} (hu : u ≠ 0) (hr : 0 < r)
    (hx : x ∈ K) (hy : y ∈ K) (hz : z = midpoint ℝ x y)
    (hin : ∀ m : ℝ³, ⟪m, u⟫ = 0 → m ≠ 0 → ∀ p ∈ insert z ((K.erase x).erase y), p ≠ z →
      (∀ q ∈ insert z ((K.erase x).erase y), ⟪m, q⟫ ≤ ⟪m, p⟫) → ⟪m, cross w (p - z) + t⟫ < 0)
    (hdisc : ∀ m : ℝ³, ⟪m, u⟫ = 0 → ∃ p ∈ insert z ((K.erase x).erase y), ⟪m, z + t⟫ + r * ‖m‖ ≤ ⟪m, p⟫)
    (hshort : ‖x - y‖ < 2 * r / √(1 + ‖w‖ ^ 2)) : HasInwardMotion K := by
  have hρ : 0 < r / √(1 + ‖w‖ ^ 2) := by positivity
  rw [mul_div_assoc] at hshort
  refine hasInwardMotion_of_close_points hu hr (fun p hp => ?_) hin hdisc fun v hv => ?_
  · rcases mem_insert.1 hp with rfl | hp
    · rw [hz]
      exact (convex_convexHull ℝ _).midpoint_mem (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy)
    · exact subset_convexHull ℝ _ (mem_coe.2 (mem_of_mem_erase (mem_of_mem_erase hp)))
  · have hxz : ‖x - z‖ = ‖x - y‖ / 2 := by
      have e : x - z = (2 : ℝ)⁻¹ • (x - y) := by rw [hz, midpoint_eq_smul_add, invOf_eq_inv]; module
      rw [e, norm_smul]; norm_num; ring
    have hyz : ‖y - z‖ = ‖x - y‖ / 2 := by
      have e : y - z = -(2 : ℝ)⁻¹ • (x - y) := by rw [hz, midpoint_eq_smul_add, invOf_eq_inv]; module
      rw [e, norm_smul]; norm_num; ring
    by_cases h1 : v = x
    · right; rw [h1, hxz]; linarith
    by_cases h2 : v = y
    · right; rw [h2, hyz]; linarith
    by_cases h3 : v = z
    · right; rw [h3, sub_self, norm_zero]; exact hρ
    exact .inl ⟨mem_insert_of_mem (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hv⟩⟩), h3⟩

/-- **All points move.** Take base points `p j`, the motion `V q = w × q + τ`, and for each `j` a disc of radius `r j`
about the shadow of `p j + s j • V (p j)` inside the shadow of the base points. Let `K` come within `a` of every base
point, and let every point of `K` be within `b j` of some `p j` with `a + b j √(1 + (s j)² |w|²) < r j`. Then `K` has
an inward motion. -/
theorem hasInwardMotion_of_close_families {ι : Type*} {K : Finset ℝ³} {p : ι → ℝ³} {s r b : ι → ℝ} {u w τ : ℝ³}
    {a : ℝ} (hu : u ≠ 0)
    (hdisc : ∀ j, ∀ m : ℝ³, ⟪m, u⟫ = 0 → ∃ i, ⟪m, p j + s j • (cross w (p j) + τ)⟫ + r j * ‖m‖ ≤ ⟪m, p i⟫)
    (hcover : ∀ i, ∃ q ∈ convexHull ℝ (K : Set ℝ³), ‖q - p i‖ ≤ a)
    (hnear : ∀ v ∈ K, ∃ j, 0 ≤ s j ∧ ‖v - p j‖ ≤ b j ∧ a + b j * √(1 + s j ^ 2 * ‖w‖ ^ 2) < r j) :
    HasInwardMotion K := by
  have low : ∀ i, ∀ m : ℝ³, ∃ q ∈ K, ⟪m, p i⟫ - a * ‖m‖ ≤ ⟪m, q⟫ := fun i m => by
    obtain ⟨q', hq', hd⟩ := hcover i
    obtain ⟨q, hq, hle⟩ := exists_inner_ge_of_mem_convexHull hq' m
    refine ⟨q, hq, le_trans ?_ hle⟩
    have h1 := (abs_le.1 (abs_real_inner_le_norm m (q' - p i))).1
    have h2 := mul_le_mul_of_nonneg_left hd (norm_nonneg m)
    rw [inner_sub_right] at h1
    linarith
  refine hasInwardMotion_of_screen (w := w) (τ := τ) hu (fun v hv => ?_) fun v hv m hm hm0 hmax => ?_
  · obtain ⟨j, -, hb, hlt⟩ := hnear v hv
    have hbs := mul_nonneg ((norm_nonneg _).trans hb) (Real.sqrt_nonneg (1 + s j ^ 2 * ‖w‖ ^ 2))
    refine ⟨p j + s j • (cross w (p j) + τ), r j - a, by linarith, fun m hm => ?_⟩
    obtain ⟨i, hi⟩ := hdisc j m hm
    obtain ⟨q, hq, hle⟩ := low i m
    exact ⟨q, hq, by linarith⟩
  obtain ⟨j, hs, hb, hlt⟩ := hnear v hv
  obtain ⟨i, hi⟩ := hdisc j m hm
  obtain ⟨q, hq, hle⟩ := low i m
  have hlen : ‖(v - p j) + s j • cross w (v - p j)‖ + a < r j := by
    have h1 := (norm_add_smul_cross_le w (v - p j) (s j)).trans
      (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))
    rw [mul_comm (√_)] at h1
    linarith
  have hcs := (real_inner_le_norm m ((v - p j) + s j • cross w (v - p j)))
  have hm' := mul_lt_mul_of_pos_left hlen (norm_pos_iff.2 hm0)
  have hsub : cross w (v - p j) = cross w v - cross w (p j) := by
    ext i; fin_cases i <;> simp [cross] <;> ring
  have htop := hmax q hq
  have key : s j * ⟪m, cross w v + τ⟫ < 0 := by
    rw [hsub] at hcs hm'
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right] at hcs hm' hi ⊢
    linarith
  exact neg_of_mul_neg_right key hs

/-- **The conditions can be met** for every solid `K0` with at most six vertices: there are a view and a motion
which moves every extreme point inwards, and which moves every point of `K0` to a point deep inside the shadow. So the hypotheses of
`hasInwardMotion_of_close_families` can also be met (`K` the points of `K0`, `s = 1`, `a = b = 0`). -/
theorem exists_motion_with_depth {K0 : Finset ℝ³} (hK : K0.card ≤ 6)
    (hint : (interior (convexHull ℝ (K0 : Set ℝ³))).Nonempty) :
    ∃ u w τ : ℝ³, ∃ r : ℝ, u ≠ 0 ∧ 0 < r ∧
      (∀ m : ℝ³, ⟪m, u⟫ = 0 → m ≠ 0 → ∀ p ∈ K0, (∀ q ∈ K0, ⟪m, q⟫ ≤ ⟪m, p⟫) → ⟪m, cross w p + τ⟫ < 0) ∧
      ∀ x ∈ K0, ∀ m : ℝ³, ⟪m, u⟫ = 0 → ∃ p ∈ K0, ⟪m, x + (cross w x + τ)⟫ + r * ‖m‖ ≤ ⟪m, p⟫ := by
  classical
  obtain ⟨Q, hQ, ω, τ, hF⟩ := hasInwardMotion_of_card_le_six K0 hK hint
  set e := so3Isometry hQ with he
  set P : ℝ³ → ℝ² := fun y => proj_xy (e y) with hP
  set S := proj_xy '' convexHull ℝ ((K0.image Q.toEuclideanLin : Finset ℝ³) : Set ℝ³) with hS
  have hSc : Convex ℝ S := by
    rw [hS, show (proj_xy : ℝ³ → ℝ²) = projL from rfl]
    exact (convex_convexHull ℝ _).linear_image projL
  have hSP : ∀ z : ℝ², z ∈ S ↔ ∃ y ∈ convexHull ℝ (K0 : Set ℝ³), P y = z := fun z => by
    rw [hS, Finset.coe_image, ← Q.toEuclideanLin.image_convexHull, Set.image_image]
    rfl
  have hmem : ∀ y ∈ K0, P y ∈ S := fun y hy => (hSP _).2 ⟨y, subset_convexHull ℝ _ hy, rfl⟩
  have hin : ∀ x ∈ K0, IsInwardAt S (P x) (screenVel ω τ (e x)) := fun x hx =>
    hF (e x) (mem_image_of_mem _ hx)
  have hu : e.symm ez ≠ 0 := by
    intro h0
    have := congrArg (fun v : ℝ³ => (e v) 2) h0
    simp [ez] at this
  have flat : ∀ m : ℝ³, ⟪m, e.symm ez⟫ = 0 → (e m) 2 = 0 := fun m hm => by
    rw [← e.inner_map_map, e.apply_symm_apply] at hm
    simpa [PiLp.inner_apply, Fin.sum_univ_three, ez] using hm
  have proj : ∀ a b : ℝ³, a 2 = 0 → ⟪a, b⟫ = ⟪proj_xy a, proj_xy b⟫ := fun a b ha => by
    simp [proj_xy, PiLp.inner_apply, Fin.sum_univ_three, ha]
  have hip : ∀ m y : ℝ³, ⟪m, e.symm ez⟫ = 0 → ⟪m, y⟫ = ⟪P m, P y⟫ := fun m y hm =>
    (e.inner_map_map m y).symm.trans (proj _ _ (flat m hm))
  have hvel : ∀ m p : ℝ³, ⟪m, e.symm ez⟫ = 0 →
      ⟪m, cross (e.symm ω) p + e.symm τ⟫ = ⟪P m, screenVel ω τ (e p)⟫ := fun m p hm => by
    have : e (cross (e.symm ω) p + e.symm τ) = Minimality.cross ω (e p) + τ := by
      have hc : e (cross (e.symm ω) p) = Minimality.cross (e (e.symm ω)) (e p) := cross_toEuclideanLin hQ _ _
      rw [map_add, hc, e.apply_symm_apply, e.apply_symm_apply]
    rw [hip m _ hm]
    simp only [screenVel, crossMatrix_apply, hP, this]
  have hPm : ∀ m : ℝ³, ⟪m, e.symm ez⟫ = 0 → ‖P m‖ = ‖m‖ := fun m hm => by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, ← hip m m hm]
  -- one step length and one radius for all points
  have hstep : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ x ∈ K0, P x + s • screenVel ω τ (e x) ∈ interior S := by
    rw [eventually_all_finset]
    intro x hx
    obtain ⟨ε, hε, h⟩ := hin x hx
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
    have h' := hSc.combo_self_interior_mem_interior (hmem x hx) h
      (sub_nonneg.mpr ((div_le_one hε).mpr hδ.2.le)) (div_pos hδ.1 hε) (sub_add_cancel 1 (δ / ε))
    convert h' using 1
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hε.ne', sub_smul, one_smul]
    abel
  obtain ⟨s, hs, hs0⟩ := (hstep.and self_mem_nhdsWithin).exists
  have hs0 : (0 : ℝ) < s := hs0
  have hrad : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ K0, Metric.closedBall (P x + s • screenVel ω τ (e x)) r ⊆ S := by
    rw [eventually_all_finset]
    intro x hx
    obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 isOpen_interior _ (hs x hx)
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
    exact (Metric.closedBall_subset_ball hr.2).trans (h.trans interior_subset)
  obtain ⟨r, hr, hr0⟩ := (hrad.and self_mem_nhdsWithin).exists
  have hr0 : (0 : ℝ) < r := hr0
  have vs : ∀ p : ℝ³, cross (s • e.symm ω) p + s • e.symm τ = s • (cross (e.symm ω) p + e.symm τ) := fun p => by
    have : cross (s • e.symm ω) p = s • cross (e.symm ω) p := by
      ext i; fin_cases i <;> simp [cross] <;> ring
    rw [this, smul_add]
  refine ⟨e.symm ez, s • e.symm ω, s • e.symm τ, r, hu, hr0, fun m hm hm0 p hp hmax => ?_, fun x hx m hm => ?_⟩
  · rw [vs, real_inner_smul_right, hvel m p hm]
    refine mul_neg_of_pos_of_neg hs0 ((hin p hp).inner_neg ?_ fun q hq => ?_)
    · rw [← norm_ne_zero_iff, hPm m hm, norm_ne_zero_iff]; exact hm0
    · obtain ⟨y, hy, rfl⟩ := (hSP q).1 hq
      obtain ⟨q', hq', hle⟩ := exists_inner_ge_of_mem_convexHull hy m
      rw [inner_sub_right, ← hip m y hm, ← hip m p hm, sub_nonpos]
      exact hle.trans (hmax q' hq')
  · rcases eq_or_ne m 0 with rfl | hm0
    · exact ⟨x, hx, by simp⟩
    have hn : 0 < ‖m‖ := norm_pos_iff.2 hm0
    have hball : P x + s • screenVel ω τ (e x) + (r / ‖m‖) • P m ∈ S := by
      refine hr x hx ?_
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hPm m hm, Real.norm_eq_abs,
        abs_of_pos (div_pos hr0 hn), div_mul_cancel₀ _ hn.ne']
    obtain ⟨y, hy, hyb⟩ := (hSP _).1 hball
    obtain ⟨q, hq, hle⟩ := exists_inner_ge_of_mem_convexHull hy m
    refine ⟨q, hq, le_of_eq_of_le ?_ hle⟩
    rw [hip m y hm, hyb]
    simp only [inner_add_right, real_inner_smul_right, vs]
    rw [real_inner_self_eq_norm_sq, hPm m hm, ← inner_add_right m (cross (e.symm ω) x) (e.symm τ), hvel m x hm,
      ← hip m x hm]
    field_simp

/-- **Each vertex of a solid with at most six vertices can be split.** There is a distance `c > 0` such that `K` has an
inward motion whenever its hull contains `K0` and each of its points is a point of `K0` other than `x` or is closer
than `c` to `x`. In particular the hypotheses of `hasInwardMotion_of_close_points` can be satisfied. -/
theorem exists_split_radius {K0 : Finset ℝ³} (hK : K0.card ≤ 6)
    (hint : (interior (convexHull ℝ (K0 : Set ℝ³))).Nonempty) {x : ℝ³} (hx : x ∈ K0) :
    ∃ c > 0, ∀ K : Finset ℝ³, (∀ p ∈ K0, p ∈ convexHull ℝ (K : Set ℝ³)) →
      (∀ v ∈ K, v ∈ K0 ∧ v ≠ x ∨ ‖v - x‖ < c) → HasInwardMotion K := by
  obtain ⟨u, w, τ, r, hu, hr, hin, hdisc⟩ := exists_motion_with_depth hK hint
  refine ⟨r / √(1 + ‖w‖ ^ 2), by positivity, fun K h0 hnear => ?_⟩
  refine hasInwardMotion_of_close_points (t := cross w x + τ) hu hr h0 (fun m hm hm0 p hp _ hmax => ?_)
    (hdisc x hx) hnear
  have : cross w (p - x) + (cross w x + τ) = cross w p + τ := by
    have : cross w (p - x) = cross w p - cross w x := by
      ext i; fin_cases i <;> simp [cross] <;> ring
    rw [this]; abel
  rw [this]
  exact hin m hm hm0 p hp hmax

/-- A set of points whose width is positive in every direction spans a solid. -/
theorem interior_nonempty_of_width {K : Finset ℝ³}
    (h : ∀ n : ℝ³, ‖n‖ = 1 → ∃ p ∈ K, ∃ q ∈ K, 0 < ⟪n, p - q⟫) :
    (interior (convexHull ℝ (K : Set ℝ³))).Nonempty := by
  rw [(convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top, affineSpan_convexHull,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial]
  by_contra hc
  obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff _).1 (mt Submodule.orthogonal_eq_bot_iff.1 hc)
  obtain ⟨p, hp, q, hq, hpq⟩ := h (‖n‖⁻¹ • n) (norm_smul_inv_norm (𝕜 := ℝ) hn0)
  have : ⟪p - q, n⟫ = 0 := (Submodule.mem_orthogonal _ _).1 hn _ (vsub_mem_vectorSpan ℝ hp hq)
  rw [real_inner_smul_left, real_inner_comm, this, mul_zero] at hpq
  exact lt_irrefl _ hpq

/-- **Seven vertices, two of them close.** For each width `w > 0` there is a distance `c > 0`: every solid with seven
vertices, diameter at most 1 and width at least `w`, two of whose vertices are closer than `c`, is locally Rupert. -/
theorem exists_dist_isLocallyRupert_seven (w : ℝ) (hw : 0 < w) :
    ∃ c > 0, ∀ v : Fin 7 → ℝ³, (∀ i j, ‖v i - v j‖ ≤ 1) →
      (∀ n : ℝ³, ‖n‖ = 1 → ∃ i j, w ≤ ⟪n, v i - v j⟫) →
      ∀ i j, i ≠ j → ‖v i - v j‖ < c → IsLocallyRupert (univ.image v) := by
  classical
  -- the limit solids: two of the seven points coincide
  let C : Set (Fin 7 → ℝ³) := Metric.closedBall 0 1 ∩
    (⋂ n ∈ Metric.sphere (0 : ℝ³) 1, ⋃ i, ⋃ j, {v | w / 2 ≤ ⟪n, v i - v j⟫}) ∩
    ⋃ i, ⋃ j, {v | i ≠ j ∧ v i = v j}
  have hC : IsCompact C := by
    refine ((isCompact_closedBall _ _).inter_right (isClosed_biInter fun n _ => ?_)).inter_right ?_
    · exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
        isClosed_le continuous_const (continuous_const.inner ((continuous_apply i).sub (continuous_apply j)))
    · exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
        (isClosed_const (p := i ≠ j)).inter (isClosed_eq (continuous_apply i) (continuous_apply j))
  have hCU : C ⊆ interior {v : Fin 7 → ℝ³ | HasInwardMotion (univ.image v)} := by
    rintro v ⟨⟨-, hwid⟩, hpair⟩
    obtain ⟨i, j, hij, he⟩ : ∃ i j, i ≠ j ∧ v i = v j := by simpa using hpair
    rw [mem_interior_iff_mem_nhds]
    refine (hasInwardMotion_of_card_le_six _ ?_ ?_).eventually
    · have : univ.image v = (univ.erase j).image v := by
        refine Subset.antisymm (fun y hy => ?_) (image_subset_image (erase_subset _ _))
        obtain ⟨k, -, rfl⟩ := mem_image.1 hy
        by_cases hk : k = j
        · rw [hk, ← he]; exact mem_image_of_mem _ (mem_erase.2 ⟨hij, mem_univ _⟩)
        · exact mem_image_of_mem _ (mem_erase.2 ⟨hk, mem_univ _⟩)
      rw [this]; exact card_image_le.trans (by simp)
    · refine interior_nonempty_of_width fun n hn => ?_
      have := Set.mem_iInter₂.1 hwid n (by simpa using hn)
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at this
      obtain ⟨a, b, hab⟩ := this
      exact ⟨v a, mem_image_of_mem _ (mem_univ _), v b, mem_image_of_mem _ (mem_univ _), by linarith⟩
  obtain ⟨δ, hδ, hsub⟩ := hC.exists_thickening_subset_open isOpen_interior hCU
  refine ⟨min δ (w / 4), lt_min hδ (by positivity), fun v hd hwid i j hij hclose => ?_⟩
  have hclδ := hclose.trans_le (min_le_left _ _)
  have hclw := hclose.trans_le (min_le_right _ _)
  set v' : Fin 7 → ℝ³ := fun k => v k - v i with hv'
  set v'' := Function.update v' j (v' i) with hv''
  have hcl : ∀ k, ‖v'' k - v' k‖ ≤ ‖v i - v j‖ := fun k => by
    by_cases hk : k = j
    · subst hk; simp [hv'', hv']
    · simp [hv'', hk]
  have hmem : v'' ∈ C := by
    refine ⟨⟨?_, Set.mem_iInter₂.2 fun n hn => ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      by_cases hk : k = j
      · subst hk; simp [hv'', hv']
      · simp [hv'', hk, hv', hd]
    · have hn1 : ‖n‖ = 1 := by simpa using hn
      obtain ⟨a, b, hab⟩ := hwid n hn1
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨a, b, ?_⟩
      have small : ∀ k, |⟪n, v'' k - v' k⟫| ≤ w / 4 := fun k =>
        (abs_real_inner_le_norm _ _).trans (by rw [hn1, one_mul]; exact (hcl k).trans hclw.le)
      have ha := (abs_le.1 (small a)).1
      have hb := (abs_le.1 (small b)).2
      have e : ⟪n, v' a - v' b⟫ = ⟪n, v a - v b⟫ := by rw [hv']; simp
      simp only [inner_sub_right] at ha hb e hab ⊢
      linarith
    · simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨i, j, hij, by simp [hv'', hij]⟩
  have hv'mem : v' ∈ Metric.thickening δ C := by
    refine Metric.mem_thickening_iff.2 ⟨v'', hmem, (dist_pi_lt_iff hδ).2 fun k => ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (hcl k).trans_lt hclδ
  have hI : HasInwardMotion (univ.image v') := interior_subset (hsub hv'mem)
  have := hasInwardMotion_image_add (v i) _ hI
  rw [image_image, show (fun x => v i + x) ∘ v' = v by funext k; simp [hv']] at this
  exact this.isLocallyRupert

end MinimalityExtra
