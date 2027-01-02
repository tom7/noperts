module

public import MinimalityExtra.LongEdges.FlatOverTheBase
public import MinimalityExtra.LongEdges.TwoGroupsFarApart

/-!
# A capped octahedron with one long edge at the tip

If one edge at a vertex is thirty times as long as two others, and the solid is in the prism over the parallelogram of the two short edges, then the solid is Rupert. The angles are arbitrary.

- `width_le`: a parallelogram with the sides `a`, `b` has at most the width `√3 / 2` times the largest one of `|a|`, `|b|`, `|a - b|`.
- `rupert_of_prism`: the passage.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.LongTipEdge

open TwoGroups

/-- Here `A`, `B`, `C` are the products of `a`, `b` with each other, and `b` is not longer than `a`. So `A * B - C ^ 2` is the square of the area. -/
theorem area_le {A B C M : ℝ} (B0 : 0 ≤ B) (BA : B ≤ A) (h1 : A ≤ M) (h2 : A - 2 * C + B ≤ M) : A * B - C ^ 2 ≤ 3 / 4 * (A * M) := by
  have A0 := B0.trans BA
  by_contra! h
  have h3 := mul_le_mul_of_nonneg_left h1 A0
  have h4 := mul_le_mul_of_nonneg_left h2 A0
  have h5 := mul_le_mul_of_nonneg_left BA A0
  have c1 : C ^ 2 < (A / 2) ^ 2 := by linarith
  have c2 := abs_lt_of_sq_lt_sq c1 (by linarith)
  have c3 := (abs_lt.1 c2).2
  have h6 : 0 ≤ (A - C) * (A - 2 * C) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem width_le {a b g : ℝ³} {D : ℝ} (gg : ⟪g, g⟫ = 1) (ga : ⟪g, a⟫ = 0) (ba : ‖b‖ ≤ ‖a‖) (D0 : 0 ≤ D) (h1 : ‖a‖ ≤ D) (h2 : ‖a - b‖ ≤ D) : |⟪g, b⟫| ≤ 8661 / 10000 * D := by
  rcases eq_or_ne a 0 with rfl | a0
  · have : b = 0 := norm_le_zero_iff.1 (by simpa using ba)
    rw [this, inner_zero_right, abs_zero]; positivity
  have aa : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.2 a0) 2
  have B := FlatOverTheBase.bessel gg ga b
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at B
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [norm_sub_sq_real] at h3
  have h4 := area_le (sq_nonneg ‖b‖) (pow_le_pow_left₀ (norm_nonneg _) ba 2) (pow_le_pow_left₀ (norm_nonneg _) h1 2) h3
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  refine le_of_mul_le_mul_right ?_ aa
  linarith [mul_nonneg aa.le (sq_nonneg D)]

/-- The edge `p i` is the long one, and the shadow of `p k` is not longer than that of `p j`. -/
theorem rupert_of_prism {V : Finset ℝ³} {T : ℝ³} {p : Fin 3 → ℝ³} (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (hT : T ∈ V) (hp : ∀ l, T + p l ∈ V) {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hV : ∀ v ∈ V, ∃ m : Fin 3 → ℝ, (0 ≤ m j ∧ m j ≤ 1) ∧ (0 ≤ m k ∧ m k ≤ 1) ∧ v - T = ∑ l, m l • p l)
    (hj : 30 * ‖p j‖ ≤ ‖p i‖) (hk : 30 * ‖p k‖ ≤ ‖p i‖) (o : ‖across (p i) (p k)‖ ≤ ‖across (p i) (p j)‖) : IsRupert V := by
  obtain ⟨a, ha⟩ : ∃ a, a = across (p i) (p j) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = across (p i) (p k) := ⟨_, rfl⟩
  rw [← ha, ← hb] at o
  obtain ⟨g, gg, gi, ga⟩ := NopertWidth.exists_unit_orth (p i) a
  obtain ⟨h, hh, hi, hg⟩ := NopertWidth.exists_unit_orth (p i) g
  have ac : ∀ v, ⟪g, across (p i) v⟫ = ⟪g, v⟫ := fun v => by rw [across, inner_sub_right, real_inner_smul_right, gi, mul_zero, sub_zero]
  have gj : ⟪g, p j⟫ = 0 := by rw [← ac, ← ha]; exact ga
  obtain ⟨D, hD⟩ : ∃ D, D = max ‖a‖ ‖a - b‖ := ⟨_, rfl⟩
  have h1 : ‖a‖ ≤ D := by rw [hD]; exact le_max_left _ _
  have h2 : ‖a - b‖ ≤ D := by rw [hD]; exact le_max_right _ _
  have D0 : 0 ≤ D := (norm_nonneg _).trans h1
  have W := width_le gg ga o D0 h1 h2
  rw [hb, ac] at W
  obtain ⟨w, hw⟩ : ∃ w, w = ⟪g, p k⟫ := ⟨_, rfl⟩
  rw [← hw] at W
  have gv : ∀ v ∈ V, ∃ m : ℝ, (0 ≤ m ∧ m ≤ 1) ∧ ⟪g, v⟫ = ⟪g, T⟫ + m * w := fun v hv => by
    obtain ⟨m, -, mk, e⟩ := hV v hv
    have f := congrArg (fun z => ⟪g, z⟫) e
    rw [SameFaces.sum_three hij hjk hik] at f
    simp only [inner_sub_right, TipPiercing.comb, gi, gj, ← hw] at f
    exact ⟨m k, mk, by linarith⟩
  have Dp : 0 < D := by
    refine D0.lt_of_ne fun h0 => ?_
    have w0 : w = 0 := abs_eq_zero.1 (le_antisymm (by rw [← h0] at W; linarith) (abs_nonneg _))
    have flat : ∀ v ∈ V, ⟪g, v⟫ = ⟪g, T⟫ := fun v hv => by
      obtain ⟨m, -, e⟩ := gv v hv
      rw [e, w0, mul_zero, add_zero]
    have g0 : g ≠ 0 := by rintro rfl; simp at gg
    obtain ⟨c, hc⟩ := hsol
    have h1 := SectionShadow.inner_lt_of_interior (V := V) (m := g) (x := T) g0 (fun v hv => (flat v hv).le) hc
    have h2 := SectionShadow.inner_lt_of_interior (V := V) (m := -g) (x := T) (neg_ne_zero.2 g0) (fun v hv => by rw [inner_neg_left, inner_neg_left, flat v hv]) hc
    rw [inner_neg_left, inner_neg_left] at h2
    linarith
  have L0 : 0 < ‖p i‖ := by
    refine (norm_nonneg _).lt_of_ne fun h0 => ?_
    rw [← h0] at hj hk
    have j0 : p j = 0 := norm_le_zero_iff.1 (by linarith)
    have k0 : p k = 0 := norm_le_zero_iff.1 (by linarith)
    rw [j0] at ha
    rw [k0] at hb
    have z : across (p i) 0 = 0 := by simp [across]
    rw [hD, ha, hb, z] at Dp
    simp at Dp
  have hn : ‖h‖ = 1 := by
    have h1 := real_inner_self_eq_norm_sq h
    rw [hh] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg h) two_ne_zero).1 h1.symm
  have small : ∀ v, |⟪h, v⟫| ≤ ‖v‖ := fun v => by
    have := abs_real_inner_le_norm h v
    rwa [hn, one_mul] at this
  obtain ⟨y, hy⟩ : ∃ y, y = ⟪h, p j⟫ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = ⟪h, p k⟫ := ⟨_, rfl⟩
  have y1 := small (p j)
  have z1 := small (p k)
  rw [← hy] at y1
  rw [← hz] at z1
  have part : ∀ m w : ℝ, 0 ≤ m → m ≤ 1 → min 0 w ≤ m * w ∧ m * w ≤ min 0 w + |w| := fun m w m0 m1 => by
    rcases le_total 0 w with c | c
    · rw [min_eq_left c, abs_of_nonneg c]
      constructor <;> linarith [mul_nonneg m0 c, mul_le_mul_of_nonneg_right m1 c]
    · rw [min_eq_right c, abs_of_nonpos c]
      constructor <;> linarith [mul_nonneg m0 (neg_nonneg.2 c), mul_le_mul_of_nonneg_right m1 (neg_nonneg.2 c)]
  have box : ∀ v ∈ V, ⟪h, T⟫ + min 0 y + min 0 z ≤ ⟪h, v⟫ ∧ ⟪h, v⟫ ≤ ⟪h, T⟫ + min 0 y + min 0 z + 1 / 15 * ‖p i‖ ∧
      ⟪g, T⟫ + min 0 w ≤ ⟪g, v⟫ ∧ ⟪g, v⟫ ≤ ⟪g, T⟫ + min 0 w + 8661 / 10000 * D := fun v hv => by
    obtain ⟨m, mj, mk, e⟩ := hV v hv
    have f := congrArg (fun z => ⟪h, z⟫) e
    rw [SameFaces.sum_three hij hjk hik] at f
    simp only [inner_sub_right, TipPiercing.comb, hi, ← hy, ← hz] at f
    obtain ⟨n, hn, e2⟩ := gv v hv
    have p1 := part _ y mj.1 mj.2
    have p2 := part _ z mk.1 mk.2
    have p3 := part _ w hn.1 hn.2
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hull : ∀ v ∈ V, v ∈ convexHull ℝ (V : Set ℝ³) := fun v hv => subset_convexHull ℝ _ (mem_coe.2 hv)
  have eB : T + p i - T = p i := add_sub_cancel_left _ _
  have main : ∀ y ∈ V, ∀ z ∈ V, 30 * ‖y - T‖ ≤ ‖p i‖ → 15 * ‖z - y‖ ≤ ‖p i‖ → ‖across (p i) (T - y)‖ ≤ D → ‖across (p i) (z - y)‖ = D → ⟪y, p i⟫ ≤ ⟪z, p i⟫ → IsRupert V :=
      fun y hy z hz c1 c2 c3 c4 le => by
    obtain ⟨y', d1, d2, d3⟩ := level (T := T) (B := T + p i) (y := y) (z := z) (D := D) (α := 1 / 30) (β := 1 / 15) (ρ := 2 / 29) (by rw [eB]; exact L0) (by rw [eB]; linarith)
      (by rw [eB]; linarith) (by norm_num) (by norm_num) (by norm_num) (by rw [eB]; exact le) (by rw [eB]; exact c3) (by rw [eB]; exact c4)
    have hy' : y' ∈ convexHull ℝ (V : Set ℝ³) := (convex_convexHull ℝ _).segment_subset (hull y hy) (hull _ (hp i)) d1
    refine isRupert_of_perpendicular_chords V hsol T (T + p i) y' z (hull T hT) (hull _ (hp i)) hy' (hull z hz) d2 h g hh gg hg _ _ _ _ box ?_
    rw [eB]
    have h4 : 8661 / 10000 * D < 14 / 15 * ‖z - y'‖ := by linarith
    linarith [mul_lt_mul_of_pos_left h4 L0]
  have neg : ∀ v, ‖across (p i) (-v)‖ = ‖across (p i) v‖ := fun v => by rw [← neg_one_smul ℝ v, across_smul, norm_smul]; norm_num
  -- both orders
  have both : ∀ y ∈ V, ∀ z ∈ V, 30 * ‖y - T‖ ≤ ‖p i‖ → 30 * ‖z - T‖ ≤ ‖p i‖ → ‖across (p i) (y - T)‖ ≤ D → ‖across (p i) (z - T)‖ ≤ D → ‖across (p i) (z - y)‖ = D → IsRupert V :=
      fun y hy z hz c1 c2 c3 c4 c5 => by
    have c6 : ‖z - y‖ ≤ ‖z - T‖ + ‖y - T‖ := by
      have e : z - y = (z - T) - (y - T) := by abel
      rw [e]; exact norm_sub_le _ _
    rcases le_total ⟪y, p i⟫ ⟪z, p i⟫ with c | c
    · exact main y hy z hz c1 (by linarith) (by rw [← neg, neg_sub]; exact c3) c5 c
    · exact main z hz y hy c2 (by rw [norm_sub_rev]; linarith) (by rw [← neg, neg_sub]; exact c4) (by rw [← neg, neg_sub]; exact c5) c
  have eT : ∀ l, T + p l - T = p l := fun l => add_sub_cancel_left _ _
  have zero : ‖across (p i) (T - T)‖ ≤ D := by rw [sub_self]; simp [across, D0]
  rcases le_total ‖a - b‖ ‖a‖ with c | c
  · refine both T hT (T + p j) (hp j) (by rw [sub_self, norm_zero]; linarith) (by rw [eT]; exact hj) zero (by rw [eT, ← ha]; exact h1) ?_
    rw [eT, ← ha, hD, max_eq_left c]
  · refine both (T + p k) (hp k) (T + p j) (hp j) (by rw [eT]; exact hk) (by rw [eT]; exact hj) (by rw [eT, ← hb]; exact o.trans h1) (by rw [eT, ← ha]; exact h1) ?_
    rw [add_sub_add_left_eq_sub, ← across_sub, ← ha, ← hb, hD, max_eq_right c]

theorem _root_.MinimalityExtra.solidInPrismAlongAnEdgeThirtyTimesTwoOthers : SolidInPrismAlongAnEdgeThirtyTimesTwoOthers := by
  intro V T p hsol hT hp i j k hij hjk hik hV hj hk
  rcases le_total ‖across (p i) (p k)‖ ‖across (p i) (p j)‖ with o | o
  · exact rupert_of_prism hsol hT hp hij hjk hik hV hj hk o
  · exact rupert_of_prism hsol hT hp hik hjk.symm hij (fun v hv => by obtain ⟨m, h1, h2, h3⟩ := hV v hv; exact ⟨m, h2, h1, h3⟩) hk hj o

theorem _root_.MinimalityExtra.cappedOctahedronWithATipEdgeThirtyTimesTheOthers : CappedOctahedronWithATipEdgeThirtyTimesTheOthers := by
  intro x q nine hq i hc long
  obtain ⟨t, f, g, H⟩ := TipPiercing.exists_solid nine hq
  obtain ⟨j, k, hij, hjk, hik⟩ := RightAngledComparison.others i
  obtain ⟨p, hp⟩ : ∃ p, p = fun l => ![x 0, x 1, x 2] l - x 6 := ⟨_, rfl⟩
  have base : ∀ n : Fin 3, ∃ m : Fin 3 → ℝ, (∀ l, 0 ≤ m l ∧ m l ≤ 1) ∧ ![x 0, x 1, x 2] n - x 6 = ∑ l, m l • p l := fun n => by
    refine ⟨fun l => if l = n then 1 else 0, fun l => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp [hp]
  have base' : ∀ n : Fin 3, ∃ m : Fin 3 → ℝ, (0 ≤ m j ∧ m j ≤ 1) ∧ (0 ≤ m k ∧ m k ≤ 1) ∧ ![x 0, x 1, x 2] n - x 6 = ∑ l, m l • p l := fun n => by
    obtain ⟨m, h1, h2⟩ := base n
    exact ⟨m, h1 j, h1 k, h2⟩
  have cap : ∀ n : Fin 3, ∃ m : Fin 3 → ℝ, (0 ≤ m j ∧ m j ≤ 1) ∧ (0 ≤ m k ∧ m k ≤ 1) ∧ ![x 3, x 4, x 5] n - x 6 = ∑ l, m l • p l := fun n =>
    ⟨q n, ⟨(H.nums.pos n j).le, hc n j hij.symm⟩, ⟨(H.nums.pos n k).le, hc n k hik.symm⟩, by rw [hq, hp]⟩
  refine solidInPrismAlongAnEdgeThirtyTimesTwoOthers _ (x 6) p (LongSide.solid_interior H) (mem_image_of_mem x (mem_univ _)) (fun l => ?_) i j k hij hjk hik (fun v hv => ?_)
    (by rw [hp]; exact long j hij.symm) (by rw [hp]; exact long k hik.symm)
  · rw [hp]
    fin_cases l <;> simp
  · obtain ⟨n, -, rfl⟩ := mem_image.1 hv
    fin_cases n
    exacts [base' 0, base' 1, base' 2, cap 0, cap 1, cap 2, ⟨fun _ => 0, by norm_num, by norm_num, by simp⟩]

/-! ## An example -/

/-- A solid with perpendicular edges of the lengths `100`, `1`, `1` at the tip. -/
noncomputable def needleExample : Fin 7 → ℝ³ :=
  ![!₂[100, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[100 / 3, 5 / 6, 5 / 6], !₂[250 / 3, 1 / 3, 5 / 6], !₂[250 / 3, 5 / 6, 1 / 3], !₂[0, 0, 0]]

theorem needleExample_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))),
    ∃ m, IsOuterNormal needleExample t m := by
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨!₂[-1, 0, 0], TipPiercing.normal_of_values 0 ?_⟩
    intro j; fin_cases j <;> simp [needleExample, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[0, -1, 0], TipPiercing.normal_of_values 0 ?_⟩
    intro j; fin_cases j <;> simp [needleExample, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[0, 0, -1], TipPiercing.normal_of_values 0 ?_⟩
    intro j; fin_cases j <;> simp [needleExample, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[-2 / 100, 1, 1], TipPiercing.normal_of_values 1 ?_⟩
    intro j; fin_cases j <;> simp [needleExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[1 / 100, -2, 1], TipPiercing.normal_of_values 1 ?_⟩
    intro j; fin_cases j <;> simp [needleExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[1 / 100, 1, -2], TipPiercing.normal_of_values 1 ?_⟩
    intro j; fin_cases j <;> simp [needleExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[7 / 100, 1, 1], TipPiercing.normal_of_values 7 ?_⟩
    intro j; fin_cases j <;> simp [needleExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[1 / 100, 7, 1], TipPiercing.normal_of_values 7 ?_⟩
    intro j; fin_cases j <;> simp [needleExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[1 / 100, 1, 7], TipPiercing.normal_of_values 7 ?_⟩
    intro j; fin_cases j <;> simp [needleExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

/-- The conditions of `CappedOctahedronWithATipEdgeThirtyTimesTheOthers` can be satisfied, and so can those of `SolidInPrismAlongAnEdgeThirtyTimesTwoOthers`. -/
example : IsRupert (univ.image needleExample) := by
  refine cappedOctahedronWithATipEdgeThirtyTimesTheOthers needleExample LongSide.longExampleCoordinates needleExample_faces (fun i => ?_) 0 (fun l j _ => ?_) fun j hj => ?_
  · rw [Fin.sum_univ_three]
    ext n
    fin_cases i <;> fin_cases n <;> simp [needleExample, LongSide.longExampleCoordinates] <;> norm_num
  · simp only [LongSide.longExampleCoordinates]
    split_ifs <;> norm_num
  · have h0 : ‖needleExample 0 - needleExample 6‖ = 100 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [needleExample]
    have h1 : ∀ j : Fin 3, j ≠ 0 → ‖![needleExample 0, needleExample 1, needleExample 2] j - needleExample 6‖ = 1 := by
      intro j hj
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      fin_cases j
      · exact absurd rfl hj
      · simp [needleExample]
      · simp [needleExample]
    rw [h1 j hj]
    show 30 * 1 ≤ ‖needleExample 0 - needleExample 6‖
    rw [h0]; norm_num

end MinimalityExtra.LongTipEdge

/-- info: 'MinimalityExtra.solidInPrismAlongAnEdgeThirtyTimesTwoOthers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.solidInPrismAlongAnEdgeThirtyTimesTwoOthers

/-- info: 'MinimalityExtra.cappedOctahedronWithATipEdgeThirtyTimesTheOthers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cappedOctahedronWithATipEdgeThirtyTimesTheOthers
