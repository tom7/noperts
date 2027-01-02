module

public import MinimalityExtra.CappedOctahedron.Statements16
public import MinimalityExtra.LongSide
public import MinimalityExtra.NopertWidth
public import MinimalityExtra.SectionShadow

/-!
# Two groups of vertices that are far apart

The vertices of a solid are in two groups that are small in comparison with their distance. If the shadow along the line between them is not fat, then the solid is Rupert.

- `level`: one of two points is moved toward the far group, until both have the same height.
- `twoGroupsOfVerticesFarApart`: the theorem.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.TwoGroups

/-- The part of a vector perpendicular to `a`. -/
noncomputable def across (a v : ℝ³) : ℝ³ := v - (⟪v, a⟫ / ‖a‖ ^ 2) • a

theorem across_sub (a v w : ℝ³) : across a v - across a w = across a (v - w) := by
  simp only [across, inner_sub_left, sub_div]; module

theorem across_smul (a v : ℝ³) (r : ℝ) : across a (r • v) = r • across a v := by
  simp only [across, real_inner_smul_left, mul_div_assoc]; module

theorem across_self (a : ℝ³) : across a a = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp [across]
  · rw [across, real_inner_self_eq_norm_sq, div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 h)), one_smul, sub_self]

theorem across_of_perp {a v : ℝ³} (h : ⟪v, a⟫ = 0) : across a v = v := by
  simp [across, h]

/-- The point `y` is moved toward `B`, until it has the height of `z` along the line `T B`. Here `D` is the distance of the shadows of `y` and `z`, and it is at least the distance of the
shadows of `y` and `T`. -/
theorem level {T B y z : ℝ³} {D α β ρ : ℝ} (L0 : 0 < ‖B - T‖) (h1 : ‖y - T‖ ≤ α * ‖B - T‖) (h2 : ‖z - y‖ ≤ β * ‖B - T‖) (α1 : α < 1) (ρ1 : ρ ≤ 1) (hρ : β ≤ ρ * (1 - α))
    (le : ⟪y, B - T⟫ ≤ ⟪z, B - T⟫) (hT : ‖across (B - T) (T - y)‖ ≤ D) (hD : ‖across (B - T) (z - y)‖ = D) :
    ∃ y' ∈ segment ℝ y B, ⟪B - T, z - y'⟫ = 0 ∧ (1 - ρ) * D ≤ ‖z - y'‖ := by
  obtain ⟨a, ha⟩ : ∃ a, a = B - T := ⟨_, rfl⟩
  rw [← ha] at L0 h1 h2 le hT hD ⊢
  have aa : ⟪a, a⟫ = ‖a‖ ^ 2 := real_inner_self_eq_norm_sq a
  have L2 := pow_pos L0 2
  have s1 : ⟪y - T, a⟫ ≤ α * ‖a‖ ^ 2 := by
    have := real_inner_le_norm (y - T) a
    linarith [mul_le_mul_of_nonneg_right h1 L0.le]
  have s2 : ⟪z - y, a⟫ ≤ β * ‖a‖ ^ 2 := by
    have := real_inner_le_norm (z - y) a
    linarith [mul_le_mul_of_nonneg_right h2 L0.le]
  have e0 : B - y = a - (y - T) := by rw [ha]; abel
  have s3 : (1 - α) * ‖a‖ ^ 2 ≤ ⟪B - y, a⟫ := by rw [e0, inner_sub_left, aa]; linarith
  have s4 : 0 < ⟪B - y, a⟫ := (mul_pos (sub_pos.2 α1) L2).trans_le s3
  have s5 : 0 ≤ ⟪z - y, a⟫ := by rw [inner_sub_left]; linarith
  have β0 : 0 ≤ β := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h2) L0
  have ρ0 : 0 ≤ ρ := nonneg_of_mul_nonneg_left (β0.trans hρ) (sub_pos.2 α1)
  obtain ⟨r, hr⟩ : ∃ r, r = ⟪z - y, a⟫ / ⟪B - y, a⟫ := ⟨_, rfl⟩
  have hr' : r * ⟪B - y, a⟫ = ⟪z - y, a⟫ := by rw [hr]; exact div_mul_cancel₀ _ s4.ne'
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have r1 : r ≤ ρ := by
    rw [hr, div_le_iff₀ s4]
    linarith [mul_le_mul_of_nonneg_right hρ L2.le, mul_le_mul_of_nonneg_left s3 ρ0]
  have e1 : z - (y + r • (B - y)) = (z - y) - r • (B - y) := by abel
  have perp : ⟪z - (y + r • (B - y)), a⟫ = 0 := by rw [e1, inner_sub_left, real_inner_smul_left, hr', sub_self]
  refine ⟨y + r • (B - y), ?_, by rw [real_inner_comm]; exact perp, ?_⟩
  · rw [segment_eq_image']
    exact ⟨r, ⟨r0, r1.trans ρ1⟩, rfl⟩
  · have e2 : across a (B - y) = across a (T - y) := sub_eq_zero.1 (by rw [across_sub, show B - y - (T - y) = a by rw [ha]; abel, across_self])
    rw [← across_of_perp perp, e1, ← across_sub, across_smul, e2]
    have h3 := norm_sub_norm_le (across a (z - y)) (r • across a (T - y))
    rw [norm_smul, Real.norm_of_nonneg r0, hD] at h3
    linarith [mul_le_mul r1 hT (norm_nonneg _) ρ0]

theorem _root_.MinimalityExtra.twoGroupsOfVerticesFarApart : TwoGroupsOfVerticesFarApart := by
  intro V N F hsol hV T hT B hB hN hF shadow D hD hyz g hg hgB hW
  have sh : ∀ v w, shadow v - shadow w = across (B - T) (v - w) := fun v w => across_sub _ v w
  simp only [sh] at hD hyz
  have NV : ∀ v ∈ N, v ∈ V := fun v hv => by rw [hV]; exact mem_union_left _ hv
  have FV : ∀ v ∈ F, v ∈ V := fun v hv => by rw [hV]; exact mem_union_right _ hv
  have gg : ⟪g, g⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hg, one_pow]
  obtain ⟨y, hy, z, hz, hyz⟩ := hyz
  have D0 : 0 < D := by
    refine (hyz ▸ norm_nonneg _ : 0 ≤ D).lt_of_ne fun h0 => ?_
    obtain ⟨c, hc⟩ := hsol
    have flat : ∀ v ∈ V, ⟪g, v⟫ = ⟪g, T⟫ := fun v hv => by
      have h1 := hW v hv T (NV T hT)
      have h2 := hW T (NV T hT) v hv
      rw [← h0, inner_sub_right] at h1 h2
      linarith
    have g0 : g ≠ 0 := by rintro rfl; simp at hg
    have h1 := SectionShadow.inner_lt_of_interior (V := V) (m := g) (x := T) g0 (fun v hv => (flat v hv).le) hc
    have h2 := SectionShadow.inner_lt_of_interior (V := V) (m := -g) (x := T) (neg_ne_zero.2 g0) (fun v hv => by rw [inner_neg_left, inner_neg_left, flat v hv]) hc
    rw [inner_neg_left, inner_neg_left] at h2
    linarith
  have L0 : 0 < ‖B - T‖ := by
    refine (norm_nonneg _).lt_of_ne fun h0 => ?_
    have h1 := hN y hy z hz
    rw [← h0] at h1
    have h2 : y - z = 0 := norm_le_zero_iff.1 (by linarith)
    rw [h2] at hyz
    simp [across] at hyz
    linarith
  obtain ⟨h, hh, ha, hgh⟩ := NopertWidth.exists_unit_orth (B - T) g
  obtain ⟨m, hm, hm'⟩ := V.exists_min_image (fun v => ⟪g, v⟫) ⟨T, NV T hT⟩
  have hn : ‖h‖ = 1 := by
    have h1 := real_inner_self_eq_norm_sq h
    rw [hh] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg h) two_ne_zero).1 h1.symm
  have small : ∀ v w, 13 * ‖v - w‖ ≤ ‖B - T‖ → |⟪h, v⟫ - ⟪h, w⟫| ≤ 1 / 13 * ‖B - T‖ := fun v w h1 => by
    have h2 := abs_real_inner_le_norm h (v - w)
    rw [hn, one_mul, inner_sub_right] at h2
    linarith
  have hTB : ⟪h, B⟫ = ⟪h, T⟫ := by rw [inner_sub_right] at ha; linarith
  have box : ∀ v ∈ V, ⟪h, T⟫ - 1 / 13 * ‖B - T‖ ≤ ⟪h, v⟫ ∧ ⟪h, v⟫ ≤ ⟪h, T⟫ - 1 / 13 * ‖B - T‖ + 2 / 13 * ‖B - T‖ ∧ ⟪g, m⟫ ≤ ⟪g, v⟫ ∧ ⟪g, v⟫ ≤ ⟪g, m⟫ + 3 / 4 * D := fun v hv => by
    have h1 : |⟪h, v⟫ - ⟪h, T⟫| ≤ 1 / 13 * ‖B - T‖ := by
      rw [hV] at hv
      rcases mem_union.1 hv with h1 | h1
      · exact small v T (hN v h1 T hT)
      · rw [← hTB]; exact small v B (hF v h1 B hB)
    have h2 := abs_le.1 h1
    have h3 := hW v hv m hm
    rw [inner_sub_right] at h3
    exact ⟨by linarith, by linarith, hm' v hv, by linarith⟩
  have hull : ∀ v ∈ V, v ∈ convexHull ℝ (V : Set ℝ³) := fun v hv => subset_convexHull ℝ _ (mem_coe.2 hv)
  have main : ∀ y ∈ N, ∀ z ∈ N, ‖across (B - T) (z - y)‖ = D → ⟪y, B - T⟫ ≤ ⟪z, B - T⟫ → IsRupert V := fun y hy z hz hyz le => by
    obtain ⟨y', h1, h2, h3⟩ := level (α := 1 / 13) (β := 1 / 13) (ρ := 1 / 12) L0 (by linarith [hN y hy T hT]) (by linarith [hN z hz y hy]) (by norm_num) (by norm_num) (by norm_num) le (hD T hT y hy) hyz
    have hy' : y' ∈ convexHull ℝ (V : Set ℝ³) := (convex_convexHull ℝ _).segment_subset (hull y (NV y hy)) (hull B (FV B hB)) h1
    refine isRupert_of_perpendicular_chords V hsol T B y' z (hull T (NV T hT)) (hull B (FV B hB)) hy' (hull z (NV z hz)) h2 h g hh gg hgh _ _ _ _ box ?_
    have h4 : 3 / 4 * D < 11 / 13 * ‖z - y'‖ := by linarith
    linarith [mul_lt_mul_of_pos_left h4 L0]
  rcases le_total ⟪y, B - T⟫ ⟪z, B - T⟫ with c | c
  · refine main y hy z hz ?_ c
    have e : z - y = (-1 : ℝ) • (y - z) := by module
    rw [e, across_smul, norm_smul, hyz]; norm_num
  · exact main z hz y hy hyz c

/-! ## An example -/

/-- The conditions of `TwoGroupsOfVerticesFarApart` can be satisfied: a tetrahedron with one vertex far from the other three. -/
example : IsRupert ({!₂[0, 0, 0], !₂[4, 0, 0], !₂[0, 1, 0]} ∪ {!₂[0, 0, 100]} : Finset ℝ³) := by
  have nB : ‖(!₂[0, 0, 100] : ℝ³) - !₂[0, 0, 0]‖ = 100 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp
  have dist : ∀ v ∈ ({!₂[0, 0, 0], !₂[4, 0, 0], !₂[0, 1, 0]} : Finset ℝ³), ∀ w ∈ ({!₂[0, 0, 0], !₂[4, 0, 0], !₂[0, 1, 0]} : Finset ℝ³), ‖v - w‖ ≤ √17 ∧ ⟪v - w, !₂[0, 0, 100] - !₂[0, 0, 0]⟫ = 0 := by
    intro v hv w hw
    simp only [mem_insert, mem_singleton] at hv hw
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      refine ⟨by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; exact Real.sqrt_le_sqrt (by norm_num), by simp [PiLp.inner_apply, Fin.sum_univ_three]⟩
  have r5 : √17 ≤ 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have r4 : 4 ≤ √17 := Real.le_sqrt_of_sq_le (by norm_num)
  have flat : ∀ v ∈ ({!₂[0, 0, 0], !₂[4, 0, 0], !₂[0, 1, 0]} : Finset ℝ³), ∀ w ∈ ({!₂[0, 0, 0], !₂[4, 0, 0], !₂[0, 1, 0]} : Finset ℝ³),
      (v - (⟪v, !₂[0, 0, 100] - !₂[0, 0, 0]⟫ / ‖(!₂[0, 0, 100] : ℝ³) - !₂[0, 0, 0]‖ ^ 2) • ((!₂[0, 0, 100] : ℝ³) - !₂[0, 0, 0])) -
        (w - (⟪w, !₂[0, 0, 100] - !₂[0, 0, 0]⟫ / ‖(!₂[0, 0, 100] : ℝ³) - !₂[0, 0, 0]‖ ^ 2) • ((!₂[0, 0, 100] : ℝ³) - !₂[0, 0, 0])) = v - w := fun v hv w hw => by
    have h := across_sub ((!₂[0, 0, 100] : ℝ³) - !₂[0, 0, 0]) v w
    rw [across_of_perp (dist v hv w hw).2] at h
    exact h
  refine twoGroupsOfVerticesFarApart _ {!₂[0, 0, 0], !₂[4, 0, 0], !₂[0, 1, 0]} {!₂[0, 0, 100]} ?_ rfl !₂[0, 0, 0] (by simp) !₂[0, 0, 100] (by simp)
    (fun v hv w hw => by rw [nB]; linarith [(dist v hv w hw).1]) (fun v hv w hw => by rw [mem_singleton.1 hv, mem_singleton.1 hw]; simp) √17
    (fun v hv w hw => by rw [flat v hv w hw]; exact (dist v hv w hw).1)
    ⟨!₂[4, 0, 0], by simp, !₂[0, 1, 0], by simp, by
      rw [flat _ (by simp) _ (by simp), EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp; norm_num⟩
    !₂[0, 1, 0] (by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp) (by simp [PiLp.inner_apply, Fin.sum_univ_three]) ?_
  · refine MirrorSection.interior_nonempty_of_det (p := !₂[0, 0, 0]) (q := !₂[4, 0, 0]) (r := !₂[0, 1, 0]) (s := !₂[0, 0, 100]) (by simp) (by simp) (by simp) (by simp) ?_
    simp [Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]
  · intro v hv w hw
    have h1 : ∀ v ∈ ({!₂[0, 0, 0], !₂[4, 0, 0], !₂[0, 1, 0]} ∪ {!₂[0, 0, 100]} : Finset ℝ³), 0 ≤ ⟪(!₂[0, 1, 0] : ℝ³), v⟫ ∧ ⟪(!₂[0, 1, 0] : ℝ³), v⟫ ≤ 1 := by
      intro v hv
      simp only [mem_union, mem_insert, mem_singleton] at hv
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      rcases hv with (rfl | rfl | rfl) | rfl <;> simp
    rw [inner_sub_right]
    linarith [(h1 v hv).2, (h1 w hw).1]

end MinimalityExtra.TwoGroups

/-- info: 'MinimalityExtra.twoGroupsOfVerticesFarApart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.twoGroupsOfVerticesFarApart
