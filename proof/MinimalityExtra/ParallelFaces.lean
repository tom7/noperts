module

public import MinimalityExtra
public import MinimalityExtra.QuadrilateralTwoSides
public import MinimalityExtra.FreeCorners

/-!
# Two parallel faces, seen from the side

Proofs of `ChordsOnTwoSidesOfAPlaneIsLocallyRupert`, `TwoParallelFacesWithLargestRatioIsLocallyRupert` and
`TwoParallelFacesOutsideSpecialPositionsIsLocallyRupert`. All vertices are in two parallel planes with the normal `n`. We look along `d = cross n l`, so that both faces
are seen from the side. The shadow is a trapezoid, and each corner is under one vertex or one edge, an *end* of a face.

- `free` is the explicit motion for four points, one over each corner.
- `of_turn` treats the case where one face is deeper than the other at both ends after a small turn of the view.
- `chords_of_parallel` finds the depths of the four points, or shows that we are in the case of `of_turn`. It is a statement on four intervals.
- `slope_le` compares the steepest chords over the ends of the two faces, at a local maximum of the ratio of the widths.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace ParallelFaces

/-! ### Vectors -/

theorem det3_cross (n l u v : ℝ³) : det3 u v (cross n l) = ⟪n, u⟫ * ⟪l, v⟫ - ⟪n, v⟫ * ⟪l, u⟫ := by
  simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem inner_cross_self (n l : ℝ³) : ⟪cross n l, cross n l⟫ = ⟪n, n⟫ * ⟪l, l⟫ - ⟪n, l⟫ ^ 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp [cross]; ring

theorem inner_left_cross (n l : ℝ³) : ⟪n, cross n l⟫ = 0 := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem inner_right_cross (n l : ℝ³) : ⟪l, cross n l⟫ = 0 := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem inner_cross_neg (n l x : ℝ³) : ⟪cross (-n) l, x⟫ = -⟪cross n l, x⟫ := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem inner_cross_turn (n l v x : ℝ³) (ε : ℝ) : ⟪cross n (l + ε • v), x⟫ = ⟪cross n l, x⟫ + ε * ⟪cross n v, x⟫ := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- A vector perpendicular to `n` and `l` is a multiple of `cross n l`. -/
theorem exists_smul {n l w : ℝ³} (hd : cross n l ≠ 0) (h1 : ⟪n, w⟫ = 0) (h2 : ⟪l, w⟫ = 0) : ∃ κ : ℝ, w = κ • cross n l := by
  refine ⟨_, Minimality.eq_smul_of_cross_eq_zero (e := cross n l) hd ?_⟩
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h1 h2
  ext i
  fin_cases i <;> simp [Minimality.cross, cross]
  · linear_combination l 0 * h1 - n 0 * h2
  · linear_combination l 1 * h1 - n 1 * h2
  · linear_combination l 2 * h1 - n 2 * h2

/-- Three vectors perpendicular to a nonzero vector. -/
theorem det3_eq_zero {m u v w : ℝ³} (hm : m ≠ 0) (h1 : ⟪m, u⟫ = 0) (h2 : ⟪m, v⟫ = 0) (h3 : ⟪m, w⟫ = 0) : det3 u v w = 0 := by
  have h : ⟪m, m⟫ * det3 u v w = 0 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h1 h2 h3 ⊢
    simp only [det3]
    linear_combination (m 0 * (v 1 * w 2 - v 2 * w 1) + m 1 * (v 2 * w 0 - v 0 * w 2) + m 2 * (v 0 * w 1 - v 1 * w 0)) * h1 +
      (m 0 * (w 1 * u 2 - w 2 * u 1) + m 1 * (w 2 * u 0 - w 0 * u 2) + m 2 * (w 0 * u 1 - w 1 * u 0)) * h2 +
      (m 0 * (u 1 * v 2 - u 2 * v 1) + m 1 * (u 2 * v 0 - u 0 * v 2) + m 2 * (u 0 * v 1 - u 1 * v 0)) * h3
  exact (mul_eq_zero.1 h).resolve_left (real_inner_self_pos.2 hm).ne'

/-- The motion for two chords: its component along `n`. -/
theorem motion_n {n l m : ℝ³} (hnl : ⟪n, l⟫ = 0) (hmn : ⟪m, n⟫ = 0) (S c e : ℝ) (x : ℝ³) :
    ⟪n, cross (-(cross m n) + S • n) x + (c • n + e • l)⟫ = -(⟪n, n⟫ * (⟪m, x⟫ - c)) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at hnl hmn ⊢
  simp [cross]
  linear_combination e * hnl + (n 0 * x 0 + n 1 * x 1 + n 2 * x 2) * hmn

/-- The motion for two chords: its component along `l`. -/
theorem motion_l {n l m : ℝ³} (hnl : ⟪n, l⟫ = 0) (S c e : ℝ) (x : ℝ³) :
    ⟪l, cross (-(cross m n) + S • n) x + (c • n + e • l)⟫ = ⟪l, m⟫ * ⟪n, x⟫ - S * ⟪cross n l, x⟫ + e * ⟪l, l⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at hnl ⊢
  simp [cross]
  linear_combination (c - (m 0 * x 0 + m 1 * x 1 + m 2 * x 2)) * hnl

theorem inner_eq_of_mem_convexHull {A : Set ℝ³} {n x : ℝ³} {a : ℝ} (h : ∀ y ∈ A, ⟪n, y⟫ = a) (hx : x ∈ convexHull ℝ A) :
    ⟪n, x⟫ = a :=
  convexHull_min (t := {y | ⟪n, y⟫ = a}) h (convex_hyperplane (innerₛₗ ℝ n).isLinear _) hx

theorem isLocallyRupert_of_convexHull_eq {V W : Finset ℝ³} (h : convexHull ℝ (V : Set ℝ³) = convexHull ℝ (W : Set ℝ³))
    (hV : IsLocallyRupert V) : IsLocallyRupert W := by
  unfold IsLocallyRupert at hV ⊢
  rwa [← h]

/-! ### Two chords on two sides of a plane -/

theorem free {n l m p q r s : ℝ³} {a b c t : ℝ} (hab : b < a) (hnl : ⟪n, l⟫ = 0)
    (hp : ⟪n, p⟫ = a) (hq : ⟪n, q⟫ = a) (hr : ⟪n, r⟫ = b) (hs : ⟪n, s⟫ = b) (h1 : ⟪l, q⟫ < ⟪l, p⟫) (h2 : ⟪l, s⟫ < ⟪l, r⟫)
    (tp : t < ⟪cross n l, p⟫) (tr : t < ⟪cross n l, r⟫) (tq : ⟪cross n l, q⟫ < t) (ts : ⟪cross n l, s⟫ < t)
    (hmn : ⟪m, n⟫ = 0) (mp : c < ⟪m, p⟫) (mq : c < ⟪m, q⟫) (mr : ⟪m, r⟫ < c) (ms : ⟪m, s⟫ < c) :
    FreeAt {p, q, r, s} (cross n l) := by
  have hn : 0 < ⟪n, n⟫ := by
    refine real_inner_self_pos.2 ?_
    rintro rfl
    simp only [inner_zero_left] at hp hr
    linarith
  have hl : 0 < ⟪l, l⟫ := by
    refine real_inner_self_pos.2 ?_
    rintro rfl
    simp at h1
  have ev : ∀ u v : ℝ, 0 < u → ∀ᶠ S : ℝ in atTop, 0 < S * u + v := by
    intro u v hu
    filter_upwards [eventually_gt_atTop (-v / u)] with S hS
    rw [div_lt_iff₀ hu] at hS
    linarith
  have hab' := sub_pos.2 hab
  have h1' := sub_pos.2 h1
  have h2' := sub_pos.2 h2
  have pp := mul_pos hn (sub_pos.2 mp)
  have pq := mul_pos hn (sub_pos.2 mq)
  have pr := mul_pos hn (sub_pos.2 mr)
  have ps := mul_pos hn (sub_pos.2 ms)
  obtain ⟨S, Sp, Sr, Sq, Ss⟩ := ((ev _ (-((a - b) * (⟪l, m⟫ * a)) + ⟪n, n⟫ * (⟪m, p⟫ - c) * (⟪l, r⟫ - ⟪l, p⟫))
      (mul_pos hab' (sub_pos.2 tp))).and
    ((ev _ (-((a - b) * (⟪l, m⟫ * b)) - ⟪n, n⟫ * (c - ⟪m, r⟫) * (⟪l, r⟫ - ⟪l, p⟫)) (mul_pos hab' (sub_pos.2 tr))).and
    ((ev _ ((a - b) * (⟪l, m⟫ * a) + ⟪n, n⟫ * (⟪m, q⟫ - c) * (⟪l, q⟫ - ⟪l, s⟫)) (mul_pos hab' (sub_pos.2 tq))).and
    (ev _ ((a - b) * (⟪l, m⟫ * b) - ⟪n, n⟫ * (c - ⟪m, s⟫) * (⟪l, q⟫ - ⟪l, s⟫)) (mul_pos hab' (sub_pos.2 ts)))))).exists
  have he : S * t / ⟪l, l⟫ * ⟪l, l⟫ = S * t := div_mul_cancel₀ _ hl.ne'
  refine ⟨-(cross m n) + S • n, c • n + (S * t / ⟪l, l⟫) • l, ?_⟩
  intro y hy
  simp only [mem_insert, mem_singleton] at hy
  left
  rcases hy with rfl | rfl | rfl | rfl
  · refine ⟨q, by simp, r, by simp, ?_⟩
    simp only [det3_cross, motion_n hnl hmn, motion_l hnl, inner_sub_right n, inner_sub_right l, hp, hq, hr, he]
    refine ⟨?_, ?_, ?_⟩
    · linarith [mul_pos hab' h1']
    · linarith
    · linarith [mul_pos pp h1']
  · refine ⟨s, by simp, p, by simp, ?_⟩
    simp only [det3_cross, motion_n hnl hmn, motion_l hnl, inner_sub_right n, inner_sub_right l, hp, hq, hs, he]
    refine ⟨?_, ?_, ?_⟩
    · linarith [mul_pos hab' h1']
    · linarith [mul_pos pq h1']
    · linarith
  · refine ⟨p, by simp, s, by simp, ?_⟩
    simp only [det3_cross, motion_n hnl hmn, motion_l hnl, inner_sub_right n, inner_sub_right l, hp, hr, hs, he]
    refine ⟨?_, ?_, ?_⟩
    · linarith [mul_pos hab' h2']
    · linarith [mul_pos pr h2']
    · linarith
  · refine ⟨r, by simp, q, by simp, ?_⟩
    simp only [det3_cross, motion_n hnl hmn, motion_l hnl, inner_sub_right n, inner_sub_right l, hq, hr, hs, he]
    refine ⟨?_, ?_, ?_⟩
    · linarith [mul_pos hab' h2']
    · linarith
    · linarith [mul_pos ps h2']

/-- A point at the height of `p` and `q`, and between them on the screen, has the same shadow as a point of the chord. -/
theorem exists_shift {n l p q v : ℝ³} {A : Set ℝ³} (hd : cross n l ≠ 0) (hp : p ∈ convexHull ℝ A) (hq : q ∈ convexHull ℝ A)
    (h1 : ⟪l, q⟫ < ⟪l, p⟫) (e1 : ⟪n, p⟫ = ⟪n, v⟫) (e2 : ⟪n, q⟫ = ⟪n, v⟫) (h2 : ⟪l, q⟫ ≤ ⟪l, v⟫) (h3 : ⟪l, v⟫ ≤ ⟪l, p⟫) :
    ∃ s : ℝ, v + s • cross n l ∈ convexHull ℝ A := by
  have hw := sub_pos.2 h1
  set θ := (⟪l, v⟫ - ⟪l, q⟫) / (⟪l, p⟫ - ⟪l, q⟫) with hθ
  have e : θ * (⟪l, p⟫ - ⟪l, q⟫) = ⟪l, v⟫ - ⟪l, q⟫ := div_mul_cancel₀ _ hw.ne'
  have t0 : 0 ≤ θ := div_nonneg (by linarith) hw.le
  have t1 : θ ≤ 1 := (div_le_one hw).2 (by linarith)
  obtain ⟨κ, hκ⟩ := exists_smul (w := (θ • p + (1 - θ) • q) - v) hd
    (by simp only [inner_sub_right, inner_add_right, real_inner_smul_right, e1, e2]; ring)
    (by simp only [inner_sub_right, inner_add_right, real_inner_smul_right]; linarith)
  refine ⟨κ, ?_⟩
  rw [← hκ, add_sub_cancel]
  exact (convex_convexHull ℝ A) hp hq t0 (by linarith) (by ring)

theorem chords_aux {F G : Finset ℝ³} {n l m p q r s : ℝ³} {a b c t : ℝ} (hab : b < a)
    (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b) (hnl : ⟪n, l⟫ = 0) (h1 : ⟪l, q⟫ < ⟪l, p⟫) (h2 : ⟪l, s⟫ < ⟪l, r⟫)
    (hp : p ∈ convexHull ℝ (F : Set ℝ³)) (hq : q ∈ convexHull ℝ (F : Set ℝ³))
    (hr : r ∈ convexHull ℝ (G : Set ℝ³)) (hs : s ∈ convexHull ℝ (G : Set ℝ³))
    (bF : ∀ x ∈ F, ⟪l, q⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, p⟫) (bG : ∀ x ∈ G, ⟪l, s⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, r⟫)
    (tp : t < ⟪cross n l, p⟫) (tr : t < ⟪cross n l, r⟫) (tq : ⟪cross n l, q⟫ < t) (ts : ⟪cross n l, s⟫ < t)
    (hmn : ⟪m, n⟫ = 0) (mp : c < ⟪m, p⟫) (mq : c < ⟪m, q⟫) (mr : ⟪m, r⟫ < c) (ms : ⟪m, s⟫ < c) : IsLocallyRupert (F ∪ G) := by
  classical
  have np := inner_eq_of_mem_convexHull hF hp
  have nq := inner_eq_of_mem_convexHull hF hq
  have nr := inner_eq_of_mem_convexHull hG hr
  have ns := inner_eq_of_mem_convexHull hG hs
  have hd : cross n l ≠ 0 := by
    intro h0; rw [h0, inner_zero_left] at tp tq; linarith
  have hfree := free hab hnl np nq nr ns h1 h2 tp tr tq ts hmn mp mq mr ms
  set W : Finset ℝ³ := {p, q, r, s} with hW
  have sub : (W : Set ℝ³) ⊆ convexHull ℝ ((F ∪ G : Finset ℝ³) : Set ℝ³) := by
    have iF := convexHull_mono (𝕜 := ℝ) (show (F : Set ℝ³) ⊆ ((F ∪ G : Finset ℝ³) : Set ℝ³) by simp)
    have iG := convexHull_mono (𝕜 := ℝ) (show (G : Set ℝ³) ⊆ ((F ∪ G : Finset ℝ³) : Set ℝ³) by simp)
    intro x hx
    simp only [hW, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [iF hp, iF hq, iG hr, iG hs]
  have hull : convexHull ℝ (((F ∪ G) ∪ W : Finset ℝ³) : Set ℝ³) = convexHull ℝ ((F ∪ G : Finset ℝ³) : Set ℝ³) := by
    refine (convexHull_min ?_ (convex_convexHull ℝ _)).antisymm (convexHull_mono (coe_subset.2 subset_union_left))
    rw [coe_union (F ∪ G) W]
    exact Set.union_subset (subset_convexHull ℝ _) sub
  refine isLocallyRupert_of_convexHull_eq hull
    (freeViewOfSomeVerticesIsEnough _ W (cross n l) subset_union_right ⟨p, by simp [hW]⟩ (fun v hv => ?_) hfree)
  have iW : ∀ x ∈ W, x ∈ convexHull ℝ (W : Set ℝ³) := fun x hx => subset_convexHull ℝ _ hx
  rcases mem_union.1 hv with hv | hv
  · rcases mem_union.1 hv with hv | hv
    · exact exists_shift hd (iW p (by simp [hW])) (iW q (by simp [hW])) h1 (by rw [np, hF v hv]) (by rw [nq, hF v hv])
        (bF v hv).1 (bF v hv).2
    · exact exists_shift hd (iW r (by simp [hW])) (iW s (by simp [hW])) h2 (by rw [nr, hG v hv]) (by rw [ns, hG v hv])
        (bG v hv).1 (bG v hv).2
  · exact ⟨0, by rw [zero_smul, add_zero]; exact iW v hv⟩

theorem _root_.MinimalityExtra.chordsOnTwoSidesOfAPlaneIsLocallyRupert : ChordsOnTwoSidesOfAPlaneIsLocallyRupert := by
  intro F G n l m p q r s a b c t hab hF hG hnl h1 h2 hp hq hr hs bF bG tp tr tq ts hmn mp mq mr ms
  rcases lt_or_gt_of_ne hab with h | h
  · rw [union_comm]
    refine chords_aux (m := -m) (c := -c) h hG hF hnl h2 h1 hr hs hp hq bG bF tr tp ts tq ?_ ?_ ?_ ?_ ?_ <;>
      simp only [inner_neg_left] <;> linarith
  · exact chords_aux h hF hG hnl h1 h2 hp hq hr hs bF bG tp tr tq ts hmn mp mq mr ms

/-! ### One face deeper than the other at both ends -/

/-- The affine function `⟪v, x⟫ + c`. -/
noncomputable def aff (v : ℝ³) (c : ℝ) : ℝ³ →ᵃ[ℝ] ℝ := (innerₛₗ ℝ v).toAffineMap + AffineMap.const ℝ ℝ³ c

theorem aff_apply (v : ℝ³) (c : ℝ) (x : ℝ³) : aff v c x = ⟪v, x⟫ + c := rfl

theorem aff_linear (v : ℝ³) (c : ℝ) (x : ℝ³) : (aff v c).linear x = ⟪v, x⟫ := by simp [aff]

/-- If `F` is deeper than `G` at both ends, then the solid is locally Rupert. -/
theorem of_deeper {F G : Finset ℝ³} {n l d p q r s : ℝ³} {a b : ℝ} (hV : ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³)) (hab : a ≠ b)
    (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b) (hnd : ⟪n, d⟫ = 0) (hld : ⟪l, d⟫ = 0)
    (hp : p ∈ F) (hq : q ∈ F) (hr : r ∈ G) (hs : s ∈ G) (h1 : ⟪l, q⟫ < ⟪l, p⟫) (h2 : ⟪l, s⟫ < ⟪l, r⟫)
    (bF : ∀ x ∈ F, ⟪l, q⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, p⟫) (bG : ∀ x ∈ G, ⟪l, s⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, r⟫)
    (hR : ∀ x ∈ F, ∀ y ∈ G, ⟪l, x⟫ = ⟪l, p⟫ → ⟪l, y⟫ = ⟪l, r⟫ → ⟪d, y⟫ < ⟪d, x⟫)
    (hL : ∀ x ∈ F, ∀ y ∈ G, ⟪l, x⟫ = ⟪l, q⟫ → ⟪l, y⟫ = ⟪l, s⟫ → ⟪d, y⟫ < ⟪d, x⟫) : IsLocallyRupert (F ∪ G) := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  have hsq : 0 < (b - a) * (b - a) := mul_self_pos.2 hba
  set e := (⟪l, r⟫ - ⟪l, p⟫) / (b - a) with he
  set f := (⟪l, s⟫ - ⟪l, q⟫) / (b - a) with hf
  have ee : e * (b - a) = ⟪l, r⟫ - ⟪l, p⟫ := div_mul_cancel₀ _ hba
  have ff : f * (b - a) = ⟪l, s⟫ - ⟪l, q⟫ := div_mul_cancel₀ _ hba
  let φ := aff ((a - b) • n) (-((a - b) * a))
  let ψ := aff ((b - a) • n) (-((b - a) * b))
  let α := aff (l - e • n) (e * a - ⟪l, p⟫)
  let β := aff (f • n - l) (⟪l, q⟫ - f * a)
  have φF : ∀ x ∈ F, φ x = 0 := fun x hx => by simp only [φ, aff_apply, real_inner_smul_left, hF x hx]; ring
  have φG : ∀ x ∈ G, φ x = -((b - a) * (b - a)) := fun x hx => by simp only [φ, aff_apply, real_inner_smul_left, hG x hx]; ring
  have ψF : ∀ x ∈ F, ψ x = -((b - a) * (b - a)) := fun x hx => by simp only [ψ, aff_apply, real_inner_smul_left, hF x hx]; ring
  have ψG : ∀ x ∈ G, ψ x = 0 := fun x hx => by simp only [ψ, aff_apply, real_inner_smul_left, hG x hx]; ring
  have αF : ∀ x ∈ F, α x = ⟪l, x⟫ - ⟪l, p⟫ := fun x hx => by
    simp only [α, aff_apply, inner_sub_left, real_inner_smul_left, hF x hx]; ring
  have αG : ∀ x ∈ G, α x = ⟪l, x⟫ - ⟪l, r⟫ := fun x hx => by
    simp only [α, aff_apply, inner_sub_left, real_inner_smul_left, hG x hx]; linarith
  have βF : ∀ x ∈ F, β x = ⟪l, q⟫ - ⟪l, x⟫ := fun x hx => by
    simp only [β, aff_apply, inner_sub_left, real_inner_smul_left, hF x hx]; ring
  have βG : ∀ x ∈ G, β x = ⟪l, s⟫ - ⟪l, x⟫ := fun x hx => by
    simp only [β, aff_apply, inner_sub_left, real_inner_smul_left, hG x hx]; linarith
  refine twoSidesOfAQuadrilateralShadowIsLocallyRupert (F ∪ G) φ ψ α β d hV ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [φ, aff_linear, real_inner_smul_left, hnd, mul_zero]
  · simp only [ψ, aff_linear, real_inner_smul_left, hnd, mul_zero]
  · simp only [α, aff_linear, inner_sub_left, real_inner_smul_left, hnd, hld, mul_zero, sub_zero]
  · simp only [β, aff_linear, inner_sub_left, real_inner_smul_left, hnd, hld, mul_zero, sub_zero]
  · intro v hv
    rcases mem_union.1 hv with hv | hv
    · have := bF v hv
      rw [φF v hv, ψF v hv, αF v hv, βF v hv]
      exact ⟨le_rfl, by linarith, by linarith, by linarith⟩
    · have := bG v hv
      rw [φG v hv, ψG v hv, αG v hv, βG v hv]
      exact ⟨by linarith, le_rfl, by linarith, by linarith⟩
  · intro v hv
    rcases mem_union.1 hv with hv | hv
    · rw [φF v hv, ψF v hv, αF v hv, βF v hv]
      exact ⟨fun h => by linarith [h.2], fun h => by linarith [h.1, h.2]⟩
    · rw [φG v hv, ψG v hv, αG v hv, βG v hv]
      exact ⟨fun h => by linarith [h.1], fun h => by linarith [h.1, h.2]⟩
  · intro v hv _
    rcases mem_union.1 hv with hv | hv
    exacts [Or.inl (φF v hv), Or.inr (ψG v hv)]
  · exact ⟨p, mem_union_left _ hp, φF p hp, by rw [αF p hp, sub_self]⟩
  · exact ⟨q, mem_union_left _ hq, φF q hq, by rw [βF q hq, sub_self]⟩
  · exact ⟨r, mem_union_right _ hr, ψG r hr, by rw [αG r hr, sub_self]⟩
  · exact ⟨s, mem_union_right _ hs, ψG s hs, by rw [βG s hs, sub_self]⟩
  · intro x hx y hy hφ hψ h
    have hx' : x ∈ F := by
      rcases mem_union.1 hx with hx | hx
      · exact hx
      · rw [φG x hx] at hφ; linarith
    have hy' : y ∈ G := by
      rcases mem_union.1 hy with hy | hy
      · rw [ψF y hy] at hψ; linarith
      · exact hy
    rw [αF x hx', αG y hy', βF x hx', βG y hy'] at h
    rw [real_inner_comm d y, real_inner_comm d x]
    rcases h with ⟨u, v⟩ | ⟨u, v⟩
    · exact hR x hx' y hy' (by linarith) (by linarith)
    · exact hL x hx' y hy' (by linarith) (by linarith)

/-! ### The ends of a face, and a small turn -/

/-- `T` and `B` are the deepest and the shallowest vertex over the end of `F` in the direction `l`. Depths are measured along `d`. -/
structure IsEnd (F : Finset ℝ³) (l d T B : ℝ³) : Prop where
  memT : T ∈ F
  memB : B ∈ F
  le : ∀ x ∈ F, ⟪l, x⟫ ≤ ⟪l, T⟫
  eq : ⟪l, B⟫ = ⟪l, T⟫
  depth : ∀ x ∈ F, ⟪l, x⟫ = ⟪l, T⟫ → ⟪d, B⟫ ≤ ⟪d, x⟫ ∧ ⟪d, x⟫ ≤ ⟪d, T⟫

theorem exists_isEnd {F : Finset ℝ³} (hF : F.Nonempty) (l d : ℝ³) : ∃ T B, IsEnd F l d T B := by
  classical
  obtain ⟨m, hm, hmax⟩ := F.exists_max_image (fun x => ⟪l, x⟫) hF
  have hne : (F.filter fun x => ⟪l, x⟫ = ⟪l, m⟫).Nonempty := ⟨m, by simp [hm]⟩
  obtain ⟨T, hT, h1⟩ := exists_max_image _ (fun x => ⟪d, x⟫) hne
  obtain ⟨B, hB, h2⟩ := exists_min_image _ (fun x => ⟪d, x⟫) hne
  rw [mem_filter] at hT hB
  refine ⟨T, B, hT.1, hB.1, fun x hx => by rw [hT.2]; exact hmax x hx, by rw [hT.2, hB.2], fun x hx h => ?_⟩
  have hx' : x ∈ F.filter fun x => ⟪l, x⟫ = ⟪l, m⟫ := mem_filter.2 ⟨hx, h.trans hT.2⟩
  exact ⟨h2 x hx', h1 x hx'⟩

theorem IsEnd.flip {F : Finset ℝ³} {l d T B : ℝ³} (h : IsEnd F l d T B) : IsEnd F l (-d) B T where
  memT := h.memB
  memB := h.memT
  le x hx := by rw [h.eq]; exact h.le x hx
  eq := h.eq.symm
  depth x hx e := by
    have := h.depth x hx (e.trans h.eq)
    simp only [inner_neg_left, neg_le_neg_iff]
    exact ⟨this.2, this.1⟩

/-- The end contains points at all depths between the extreme ones. -/
theorem IsEnd.exists_depth {F : Finset ℝ³} {l d T B : ℝ³} (h : IsEnd F l d T B) {y : ℝ} (h1 : ⟪d, B⟫ ≤ y) (h2 : y ≤ ⟪d, T⟫) :
    ∃ x ∈ endToward F l, ⟪l, x⟫ = ⟪l, T⟫ ∧ ⟪d, x⟫ = y := by
  have hc : Convex ℝ ((innerₛₗ ℝ d) '' endToward F l) := (convex_convexHull ℝ _).linear_image _
  have mT : T ∈ endToward F l := subset_convexHull ℝ _ ⟨h.memT, h.le⟩
  have mB : B ∈ endToward F l := subset_convexHull ℝ _ ⟨h.memB, fun x hx => by rw [h.eq]; exact h.le x hx⟩
  obtain ⟨x, hx, e⟩ := hc.ordConnected.out ⟨B, mB, rfl⟩ ⟨T, mT, rfl⟩ ⟨h1, h2⟩
  exact ⟨x, hx, inner_eq_of_mem_convexHull (A := {x | x ∈ F ∧ ∀ v ∈ F, ⟪l, v⟫ ≤ ⟪l, x⟫})
    (fun y hy => le_antisymm (h.le y hy.1) (hy.2 T h.memT)) hx, e⟩

theorem endToward_subset (F : Finset ℝ³) (l : ℝ³) : endToward F l ⊆ convexHull ℝ (F : Set ℝ³) :=
  convexHull_mono fun _ hx => hx.1

theorem eventually_lt {u v : ℝ} (h : u < v) (u' v' : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, u + ε * u' < v + ε * v' := by
  have c1 : Continuous fun ε : ℝ => u + ε * u' := by fun_prop
  have c2 : Continuous fun ε : ℝ => v + ε * v' := by fun_prop
  exact (c1.continuousAt.eventually_lt c2.continuousAt (by simpa using h)).filter_mono nhdsWithin_le_nhds

/-- After a small turn, `T` is still over the end. -/
theorem IsEnd.eventually_le {F : Finset ℝ³} {l d T B : ℝ³} (h : IsEnd F l d T B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ F, ⟪l, x⟫ + ε * ⟪d, x⟫ ≤ ⟪l, T⟫ + ε * ⟪d, T⟫ := by
  refine (eventually_all_finset _).2 fun x hx => ?_
  rcases (h.le x hx).lt_or_eq with h1 | h1
  · exact (eventually_lt h1 _ _).mono fun ε h => h.le
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have := mul_le_mul_of_nonneg_left (h.depth x hx h1).2 (le_of_lt (show (0 : ℝ) < ε from hε))
    linarith

/-- After a small turn, all vertices over the end are at the place of `T`. -/
theorem IsEnd.eventually_eq {F : Finset ℝ³} {l d T B : ℝ³} (h : IsEnd F l d T B) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ F, ⟪l, x⟫ + ε * ⟪d, x⟫ = ⟪l, T⟫ + ε * ⟪d, T⟫ → ⟪d, x⟫ = ⟪d, T⟫ := by
  refine (eventually_all_finset _).2 fun x hx => ?_
  rcases (h.le x hx).lt_or_eq with h1 | h1
  · exact (eventually_lt h1 _ _).mono fun ε h e => absurd e h.ne
  · filter_upwards [self_mem_nhdsWithin] with ε hε e
    rw [h1] at e
    exact mul_left_cancel₀ (ne_of_gt (show (0 : ℝ) < ε from hε)) (add_left_cancel e)

/-- The deepest vertices over the right ends and the shallowest over the left ends: If those of `F` are deeper than those of `G`, then
the solid is locally Rupert. A small turn makes them the only vertices over the ends. -/
theorem of_turn {F G : Finset ℝ³} {n l pT pB qT qB rT rB sT sB : ℝ³} {a b : ℝ} (hV : ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³))
    (hab : a ≠ b) (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b)
    (hp : IsEnd F l (cross n l) pT pB) (hq : IsEnd F (-l) (cross n l) qT qB)
    (hr : IsEnd G l (cross n l) rT rB) (hs : IsEnd G (-l) (cross n l) sT sB)
    (h1 : ⟪l, qB⟫ < ⟪l, pT⟫) (h2 : ⟪l, sB⟫ < ⟪l, rT⟫)
    (k1 : ⟪cross n l, rT⟫ < ⟪cross n l, pT⟫) (k2 : ⟪cross n l, sB⟫ < ⟪cross n l, qB⟫) : IsLocallyRupert (F ∪ G) := by
  set d := cross n l with hd
  have hq' := hq.flip
  have hs' := hs.flip
  have e1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ F, ∀ y ∈ G, ⟪d, x⟫ = ⟪d, pT⟫ → ⟪d, y⟫ = ⟪d, rT⟫ →
      ⟪d, y⟫ + ε * ⟪cross n d, y⟫ < ⟪d, x⟫ + ε * ⟪cross n d, x⟫ := by
    refine (eventually_all_finset _).2 fun x _ => (eventually_all_finset _).2 fun y _ => ?_
    by_cases h : ⟪d, x⟫ = ⟪d, pT⟫ ∧ ⟪d, y⟫ = ⟪d, rT⟫
    · exact (eventually_lt (by rw [h.1, h.2]; exact k1) _ _).mono fun ε h _ _ => h
    · exact Eventually.of_forall fun ε a b => absurd ⟨a, b⟩ h
  have e2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ F, ∀ y ∈ G, ⟪d, x⟫ = ⟪d, qB⟫ → ⟪d, y⟫ = ⟪d, sB⟫ →
      ⟪d, y⟫ + ε * ⟪cross n d, y⟫ < ⟪d, x⟫ + ε * ⟪cross n d, x⟫ := by
    refine (eventually_all_finset _).2 fun x _ => (eventually_all_finset _).2 fun y _ => ?_
    by_cases h : ⟪d, x⟫ = ⟪d, qB⟫ ∧ ⟪d, y⟫ = ⟪d, sB⟫
    · exact (eventually_lt (by rw [h.1, h.2]; exact k2) _ _).mono fun ε h _ _ => h
    · exact Eventually.of_forall fun ε a b => absurd ⟨a, b⟩ h
  obtain ⟨ε, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, c1, c2, c3, c4⟩ :=
    ((hp.eventually_le.and (hq'.eventually_le.and (hr.eventually_le.and hs'.eventually_le))).and
      ((hp.eventually_eq.and (hq'.eventually_eq.and (hr.eventually_eq.and hs'.eventually_eq))).and
        (e1.and (e2.and ((eventually_lt h1 ⟪d, qB⟫ ⟪d, pT⟫).and (eventually_lt h2 ⟪d, sB⟫ ⟪d, rT⟫)))))).exists
  simp only [inner_neg_left] at a2 a4 b2 b4
  have il : ∀ x, ⟪l + ε • d, x⟫ = ⟪l, x⟫ + ε * ⟪d, x⟫ := fun x => by rw [inner_add_left, real_inner_smul_left]
  have id : ∀ x, ⟪cross n (l + ε • d), x⟫ = ⟪d, x⟫ + ε * ⟪cross n d, x⟫ := fun x => inner_cross_turn n l d x ε
  refine of_deeper (l := l + ε • d) (d := cross n (l + ε • d)) hV hab hF hG (inner_left_cross _ _) (inner_right_cross _ _)
    hp.memT hq.memB hr.memT hs.memB ?_ ?_ ?_ ?_ ?_ ?_
  · rw [il, il]; exact c3
  · rw [il, il]; exact c4
  · intro x hx; rw [il, il, il]; exact ⟨by linarith [a2 x hx], a1 x hx⟩
  · intro x hx; rw [il, il, il]; exact ⟨by linarith [a4 x hx], a3 x hx⟩
  · intro x hx y hy u v
    rw [il, il] at u v; rw [id, id]
    exact c1 x hx y hy (b1 x hx u) (b3 y hy v)
  · intro x hx y hy u v
    rw [il, il] at u v; rw [id, id]
    exact c2 x hx y hy (neg_injective (b2 x hx (by linarith))) (neg_injective (b4 y hy (by linarith)))

/-! ### The choice of the chords -/

/-- The depths can be chosen as in the theorem on two chords. The ends of the first face are at `x = x₁` (right) and `x = x₂` (left), and those of the second
one at `x = z₁` and `x = z₂`. The possible depths are the intervals from `a₁` to `a₂`, from `b₁` to `b₂`, from `c₁` to `c₂` and from `e₁` to `e₂`. -/
def HasChords (x₁ x₂ z₁ z₂ a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂ : ℝ) : Prop :=
  ∃ p q r s μ κ c : ℝ, (a₁ ≤ p ∧ p ≤ a₂) ∧ (b₁ ≤ q ∧ q ≤ b₂) ∧ (c₁ ≤ r ∧ r ≤ c₂) ∧ (e₁ ≤ s ∧ s ≤ e₂) ∧
    q < p ∧ s < p ∧ q < r ∧ s < r ∧ c < μ * p + κ * x₁ ∧ c < μ * q + κ * x₂ ∧ μ * r + κ * z₁ < c ∧ μ * s + κ * z₂ < c

theorem HasChords.symm {x₁ x₂ z₁ z₂ a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂ : ℝ} (h : HasChords x₁ x₂ z₁ z₂ a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂) :
    HasChords z₁ z₂ x₁ x₂ c₁ c₂ e₁ e₂ a₁ a₂ b₁ b₂ := by
  obtain ⟨p, q, r, s, μ, κ, c, hp, hq, hr, hs, h1, h2, h3, h4, k1, k2, k3, k4⟩ := h
  exact ⟨r, s, p, q, -μ, -κ, -c, hr, hs, hp, hq, h4, h3, h2, h1, by linarith, by linarith, by linarith, by linarith⟩

/-- Two chords, where one ends (almost) at the depth `Y` at which the other one begins, have disjoint projections. -/
theorem separate {x₁ x₂ z₁ z₂ p s Y : ℝ} (hx : x₂ < x₁) (hz : z₂ < z₁) (hp : Y < p) (hs : s < Y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q r : ℝ, Y - δ < q → q < r → r < Y + δ → s < q ∧ r < p ∧
      ∃ μ κ c : ℝ, c < μ * p + κ * x₁ ∧ c < μ * q + κ * x₂ ∧ μ * r + κ * z₁ < c ∧ μ * s + κ * z₂ < c := by
  rcases lt_trichotomy x₂ z₁ with h | h | h
  · -- a line that rises a little
    obtain ⟨ν, hν, h1, h2⟩ : ∃ ν : ℝ, 0 < ν ∧ ν * (x₁ - x₂) ≤ p - Y ∧ ν * (z₁ - z₂) ≤ Y - s := by
      refine ⟨min ((p - Y) / (x₁ - x₂)) ((Y - s) / (z₁ - z₂)), lt_min (div_pos (by linarith) (by linarith))
        (div_pos (by linarith) (by linarith)), ?_, ?_⟩
      · exact (le_div_iff₀ (by linarith)).1 (min_le_left _ _)
      · exact (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    have h3 : 0 < ν * (z₁ - x₂) := mul_pos hν (by linarith)
    refine ⟨min (ν * (z₁ - x₂) / 2) (min (p - Y) (Y - s)), lt_min (by linarith) (lt_min (by linarith) (by linarith)),
      fun q r hq hqr hr => ?_⟩
    have m1 := min_le_left (ν * (z₁ - x₂) / 2) (min (p - Y) (Y - s))
    have m2 := (min_le_right (ν * (z₁ - x₂) / 2) (min (p - Y) (Y - s)))
    have m3 := m2.trans (min_le_left _ _)
    have m4 := m2.trans (min_le_right _ _)
    exact ⟨by linarith, by linarith, 1, -ν, Y - ν * (x₂ + z₁) / 2, by linarith, by linarith, by linarith, by linarith⟩
  · -- a steep line
    subst h
    refine ⟨min (p - Y) (Y - s), lt_min (by linarith) (by linarith), fun q r hq hqr hr => ?_⟩
    have m3 := min_le_left (p - Y) (Y - s)
    have m4 := min_le_right (p - Y) (Y - s)
    obtain ⟨ν, hν, h1, h2⟩ : ∃ ν : ℝ, 0 < ν ∧ ν * (p - q) ≤ x₁ - x₂ ∧ ν * (r - s) ≤ x₂ - z₂ := by
      refine ⟨min ((x₁ - x₂) / (p - q)) ((x₂ - z₂) / (r - s)), lt_min (div_pos (by linarith) (by linarith))
        (div_pos (by linarith) (by linarith)), ?_, ?_⟩
      · exact (le_div_iff₀ (by linarith)).1 (min_le_left _ _)
      · exact (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    have h3 : 0 < ν * (r - q) := mul_pos hν (by linarith)
    exact ⟨by linarith, by linarith, -ν, 1, x₂ - ν * (q + r) / 2, by linarith, by linarith, by linarith, by linarith⟩
  · -- a line that falls
    refine ⟨min ((x₂ - z₁) / 2) (min (p - Y) (Y - s)), lt_min (by linarith) (lt_min (by linarith) (by linarith)),
      fun q r hq hqr hr => ?_⟩
    have m1 := min_le_left ((x₂ - z₁) / 2) (min (p - Y) (Y - s))
    have m2 := (min_le_right ((x₂ - z₁) / 2) (min (p - Y) (Y - s)))
    have m3 := m2.trans (min_le_left _ _)
    have m4 := m2.trans (min_le_right _ _)
    exact ⟨by linarith, by linarith, 1, 1, Y + (x₂ + z₁) / 2, by linarith, by linarith, by linarith, by linarith⟩

/-- The case where the whole first chord is at least as deep as the second one. -/
theorem chords_of_le {x₁ x₂ z₁ z₂ a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂ p q r s : ℝ} (hx : x₂ < x₁) (hz : z₂ < z₁)
    (hp : a₁ ≤ p ∧ p ≤ a₂) (hq : b₁ ≤ q ∧ q ≤ b₂) (hr : c₁ ≤ r ∧ r ≤ c₂) (hs : e₁ ≤ s ∧ s ≤ e₂)
    (h1 : q < p) (h2 : s < r) (h : r ≤ q) :
    (c₂ < a₂ ∧ e₁ < b₁) ∨ HasChords x₁ x₂ z₁ z₂ a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂ := by
  rcases le_or_gt c₂ b₁ with hc | hc
  · exact Or.inl ⟨by linarith, by linarith⟩
  right
  -- it is enough to find a depth in the ranges of both ends, with a little room on one side
  suffices H : ∃ Y, r ≤ Y ∧ Y ≤ q ∧ b₁ ≤ Y ∧ Y ≤ c₂ ∧ (b₁ < Y ∨ Y < c₂) by
    obtain ⟨Y, y1, y2, y3, y4, y5⟩ := H
    obtain ⟨δ, hδ, h⟩ := separate (p := p) (s := s) (Y := Y) hx hz (by linarith) (by linarith)
    rcases y5 with y5 | y5
    · have m0 : 0 < min δ (Y - b₁) := lt_min hδ (by linarith)
      have m1 := min_le_left δ (Y - b₁)
      have m2 := min_le_right δ (Y - b₁)
      obtain ⟨k1, k2, μ, κ, c, k3, k4, k5, k6⟩ := h (Y - min δ (Y - b₁) / 2) Y (by linarith) (by linarith) (by linarith)
      exact ⟨p, _, Y, s, μ, κ, c, hp, ⟨by linarith, by linarith⟩, ⟨by linarith, y4⟩, hs, by linarith, by linarith, by linarith,
        by linarith, k3, k4, k5, k6⟩
    · have m0 : 0 < min δ (c₂ - Y) := lt_min hδ (by linarith)
      have m1 := min_le_left δ (c₂ - Y)
      have m2 := min_le_right δ (c₂ - Y)
      obtain ⟨k1, k2, μ, κ, c, k3, k4, k5, k6⟩ := h Y (Y + min δ (c₂ - Y) / 2) (by linarith) (by linarith) (by linarith)
      exact ⟨p, Y, _, s, μ, κ, c, hp, ⟨y3, by linarith⟩, ⟨by linarith, by linarith⟩, hs, by linarith, by linarith, by linarith,
        by linarith, k3, k4, k5, k6⟩
  rcases hq.1.lt_or_eq with h3 | h3
  · exact ⟨min c₂ q, le_min hr.2 h, min_le_right _ _, le_min hc.le hq.1, min_le_left _ _, Or.inl (lt_min hc h3)⟩
  · exact ⟨q, h, le_rfl, hq.1, by linarith, Or.inr (by linarith)⟩

/-- Two parallel chords that are not on one line. -/
theorem chords_of_parallel {x₁ x₂ z₁ z₂ a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂ p q r s : ℝ} (hx : x₂ < x₁) (hz : z₂ < z₁)
    (hp : a₁ ≤ p ∧ p ≤ a₂) (hq : b₁ ≤ q ∧ q ≤ b₂) (hr : c₁ ≤ r ∧ r ≤ c₂) (hs : e₁ ≤ s ∧ s ≤ e₂)
    (h1 : q < p) (h2 : s < r) (hpar : (p - q) * (z₁ - z₂) = (r - s) * (x₁ - x₂))
    (hne : (x₁ - x₂) * q - (p - q) * x₂ ≠ (x₁ - x₂) * s - (p - q) * z₂) :
    (c₂ < a₂ ∧ e₁ < b₁) ∨ (a₂ < c₂ ∧ b₁ < e₁) ∨ HasChords x₁ x₂ z₁ z₂ a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂ := by
  rcases le_or_gt r q with h3 | h3
  · exact (chords_of_le hx hz hp hq hr hs h1 h2 h3).imp id Or.inr
  rcases le_or_gt p s with h4 | h4
  · exact Or.inr ((chords_of_le hz hx hr hs hp hq h2 h1 h4).imp id HasChords.symm)
  right; right
  rcases lt_or_gt_of_ne hne with h5 | h5
  · refine ⟨p, q, r, s, -(x₁ - x₂), p - q, -(((x₁ - x₂) * q - (p - q) * x₂ + ((x₁ - x₂) * s - (p - q) * z₂)) / 2), hp, hq, hr, hs,
      h1, h4, h3, h2, ?_, ?_, ?_, ?_⟩ <;> linarith
  · refine ⟨p, q, r, s, x₁ - x₂, -(p - q), ((x₁ - x₂) * q - (p - q) * x₂ + ((x₁ - x₂) * s - (p - q) * z₂)) / 2, hp, hq, hr, hs,
      h1, h4, h3, h2, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem of_hasChords {F G : Finset ℝ³} {n l pT pB qT qB rT rB sT sB : ℝ³} {a b : ℝ}
    (hab : a ≠ b) (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b) (hnl : ⟪n, l⟫ = 0)
    (hp : IsEnd F l (cross n l) pT pB) (hq : IsEnd F (-l) (cross n l) qT qB)
    (hr : IsEnd G l (cross n l) rT rB) (hs : IsEnd G (-l) (cross n l) sT sB)
    (h1 : ⟪l, qB⟫ < ⟪l, pT⟫) (h2 : ⟪l, sB⟫ < ⟪l, rT⟫)
    (h : HasChords ⟪l, pT⟫ ⟪l, qB⟫ ⟪l, rT⟫ ⟪l, sB⟫ ⟪cross n l, pB⟫ ⟪cross n l, pT⟫ ⟪cross n l, qB⟫ ⟪cross n l, qT⟫
      ⟪cross n l, rB⟫ ⟪cross n l, rT⟫ ⟪cross n l, sB⟫ ⟪cross n l, sT⟫) : IsLocallyRupert (F ∪ G) := by
  obtain ⟨yp, yq, yr, ys, μ, κ, c, ⟨p1, p2⟩, ⟨q1, q2⟩, ⟨r1, r2⟩, ⟨s1, s2⟩, k1, k2, k3, k4, m1, m2, m3, m4⟩ := h
  obtain ⟨p, hp', lp, dp⟩ := hp.exists_depth p1 p2
  obtain ⟨q, hq', lq, dq⟩ := hq.exists_depth q1 q2
  obtain ⟨r, hr', lr, dr⟩ := hr.exists_depth r1 r2
  obtain ⟨s, hs', ls, ds⟩ := hs.exists_depth s1 s2
  have eq := hq.eq
  have es := hs.eq
  have bq := hq.le
  have bs := hs.le
  simp only [inner_neg_left, neg_inj, neg_le_neg_iff] at lq ls eq es bq bs
  rw [← eq] at lq bq
  rw [← es] at ls bs
  have im : ∀ x, ⟪μ • cross n l + κ • l, x⟫ = μ * ⟪cross n l, x⟫ + κ * ⟪l, x⟫ := fun x => by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  obtain ⟨t, t1, t2⟩ := exists_between (show max yq ys < min yp yr from max_lt (lt_min k1 k3) (lt_min k2 k4))
  rw [max_lt_iff] at t1
  rw [lt_min_iff] at t2
  refine chordsOnTwoSidesOfAPlaneIsLocallyRupert F G n l (μ • cross n l + κ • l) p q r s a b c t hab hF hG hnl ?_ ?_
    (endToward_subset _ _ hp') (endToward_subset _ _ hq') (endToward_subset _ _ hr') (endToward_subset _ _ hs')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [lp, lq]; exact h1
  · rw [lr, ls]; exact h2
  · intro x hx; rw [lp, lq]; exact ⟨bq x hx, hp.le x hx⟩
  · intro x hx; rw [lr, ls]; exact ⟨bs x hx, hr.le x hx⟩
  · rw [dp]; exact t2.1
  · rw [dr]; exact t2.2
  · rw [dq]; exact t1.1
  · rw [ds]; exact t1.2
  · rw [im, real_inner_comm, inner_left_cross, real_inner_comm, hnl]; ring
  · rw [im, dp, lp]; exact m1
  · rw [im, dq, lq]; exact m2
  · rw [im, dr, lr]; exact m3
  · rw [im, ds, ls]; exact m4

/-- No line on the screen from above meets all four ends. -/
def NoLine (F G : Finset ℝ³) (n l : ℝ³) : Prop :=
  ¬ ∃ (m : ℝ³) (c : ℝ), m ≠ 0 ∧ ⟪m, n⟫ = 0 ∧ (∃ x ∈ endToward F l, ⟪m, x⟫ = c) ∧ (∃ x ∈ endToward F (-l), ⟪m, x⟫ = c) ∧
      (∃ x ∈ endToward G l, ⟪m, x⟫ = c) ∧ (∃ x ∈ endToward G (-l), ⟪m, x⟫ = c)

/-- The case of parallel chords that are not perpendicular to the view. -/
theorem of_slope {F G : Finset ℝ³} {n l pT pB qT qB rT rB sT sB : ℝ³} {a b p q r s : ℝ} (hV : ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³))
    (hab : a ≠ b) (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b) (hnl : ⟪n, l⟫ = 0) (hno : NoLine F G n l)
    (hp : IsEnd F l (cross n l) pT pB) (hq : IsEnd F (-l) (cross n l) qT qB)
    (hr : IsEnd G l (cross n l) rT rB) (hs : IsEnd G (-l) (cross n l) sT sB)
    (h1 : ⟪l, qB⟫ < ⟪l, pT⟫) (h2 : ⟪l, sB⟫ < ⟪l, rT⟫)
    (ip : ⟪cross n l, pB⟫ ≤ p ∧ p ≤ ⟪cross n l, pT⟫) (iq : ⟪cross n l, qB⟫ ≤ q ∧ q ≤ ⟪cross n l, qT⟫)
    (ir : ⟪cross n l, rB⟫ ≤ r ∧ r ≤ ⟪cross n l, rT⟫) (is : ⟪cross n l, sB⟫ ≤ s ∧ s ≤ ⟪cross n l, sT⟫)
    (hqp : q < p) (hpar : (p - q) * (⟪l, rT⟫ - ⟪l, sB⟫) = (r - s) * (⟪l, pT⟫ - ⟪l, qB⟫)) : IsLocallyRupert (F ∪ G) := by
  have w1 := sub_pos.2 h1
  have w2 := sub_pos.2 h2
  have hsr : s < r := by
    have := mul_pos (sub_pos.2 hqp) w2
    rw [hpar] at this
    exact sub_pos.1 ((mul_pos_iff_of_pos_right w1).1 this)
  have hne : (⟪l, pT⟫ - ⟪l, qB⟫) * q - (p - q) * ⟪l, qB⟫ ≠ (⟪l, pT⟫ - ⟪l, qB⟫) * s - (p - q) * ⟪l, sB⟫ := by
    intro e
    obtain ⟨p', hp', lp, dp⟩ := hp.exists_depth ip.1 ip.2
    obtain ⟨q', hq', lq, dq⟩ := hq.exists_depth iq.1 iq.2
    obtain ⟨r', hr', lr, dr⟩ := hr.exists_depth ir.1 ir.2
    obtain ⟨s', hs', ls, ds⟩ := hs.exists_depth is.1 is.2
    have eq := hq.eq
    have es := hs.eq
    simp only [inner_neg_left, neg_inj] at lq ls eq es
    rw [← eq] at lq
    rw [← es] at ls
    set d := cross n l with hd
    have im : ∀ x, ⟪(⟪l, pT⟫ - ⟪l, qB⟫) • d - (p - q) • l, x⟫ = (⟪l, pT⟫ - ⟪l, qB⟫) * ⟪d, x⟫ - (p - q) * ⟪l, x⟫ := fun x => by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    refine hno ⟨(⟪l, pT⟫ - ⟪l, qB⟫) • d - (p - q) • l, (⟪l, pT⟫ - ⟪l, qB⟫) * q - (p - q) * ⟪l, qB⟫, ?_, ?_,
      ⟨p', hp', ?_⟩, ⟨q', hq', ?_⟩, ⟨r', hr', ?_⟩, ⟨s', hs', ?_⟩⟩
    · intro h0
      have h3 := im l
      rw [h0, inner_zero_left, show ⟪d, l⟫ = 0 from (real_inner_comm _ _).trans (inner_right_cross n l)] at h3
      have hl : 0 < ⟪l, l⟫ := by
        refine real_inner_self_pos.2 ?_
        rintro rfl
        simp at h1
      have := mul_pos (sub_pos.2 hqp) hl
      linarith
    · rw [im, show ⟪d, n⟫ = 0 from (real_inner_comm _ _).trans (inner_left_cross n l), show ⟪l, n⟫ = 0 from (real_inner_comm _ _).trans hnl]; ring
    · rw [im, dp, lp]; ring
    · rw [im, dq, lq]
    · rw [im, dr, lr]; linarith
    · rw [im, ds, ls]; linarith
  rcases chords_of_parallel h1 h2 ip iq ir is hqp hsr hpar hne with h | h | h
  · exact of_turn hV hab hF hG hp hq hr hs h1 h2 h.1 h.2
  · rw [union_comm] at hV ⊢
    exact of_turn hV hab.symm hG hF hr hs hp hq h2 h1 h.1 h.2
  · exact of_hasChords hab hF hG hnl hp hq hr hs h1 h2 h

/-! ### Widths -/

theorem bddAbove_width (F : Finset ℝ³) (m : ℝ³) : BddAbove (Set.range fun t : F × F => ⟪m, (t.1 : ℝ³) - t.2⟫) :=
  Set.finite_range _ |>.bddAbove

theorem le_widthAlong {F : Finset ℝ³} {m x y : ℝ³} (hx : x ∈ F) (hy : y ∈ F) : ⟪m, x⟫ - ⟪m, y⟫ ≤ widthAlong F m := by
  rw [← inner_sub_right]
  exact le_ciSup (bddAbove_width F m) (⟨x, hx⟩, ⟨y, hy⟩)

theorem widthAlong_eq {F : Finset ℝ³} {m p q : ℝ³} (hp : p ∈ F) (hq : q ∈ F) (h : ∀ x ∈ F, ⟪m, q⟫ ≤ ⟪m, x⟫ ∧ ⟪m, x⟫ ≤ ⟪m, p⟫) :
    widthAlong F m = ⟪m, p⟫ - ⟪m, q⟫ := by
  refine le_antisymm ?_ (le_widthAlong hp hq)
  have : Nonempty (F × F) := ⟨(⟨p, hp⟩, ⟨p, hp⟩)⟩
  refine ciSup_le fun t => ?_
  rw [inner_sub_right]
  linarith [(h t.1 t.1.2).2, (h t.2 t.2.2).1]

theorem nonempty_of_width {F : Finset ℝ³} {m : ℝ³} (h : 0 < widthAlong F m) : F.Nonempty := by
  by_contra h0
  rw [not_nonempty_iff_eq_empty] at h0
  subst h0
  simp [widthAlong] at h

theorem IsEnd.width_turn {F : Finset ℝ³} {l d pT pB qT qB : ℝ³} (hp : IsEnd F l d pT pB) (hq : IsEnd F (-l) d qT qB) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, widthAlong F (l + ε • d) = ⟪l, pT⟫ - ⟪l, qB⟫ + ε * (⟪d, pT⟫ - ⟪d, qB⟫) := by
  filter_upwards [hp.eventually_le, hq.flip.eventually_le] with ε h1 h2
  simp only [inner_neg_left] at h2
  have il : ∀ x, ⟪l + ε • d, x⟫ = ⟪l, x⟫ + ε * ⟪d, x⟫ := fun x => by rw [inner_add_left, real_inner_smul_left]
  rw [widthAlong_eq hp.memT hq.memB, il, il]
  · ring
  · intro x hx; rw [il, il, il]; exact ⟨by linarith [h2 x hx], h1 x hx⟩

theorem IsEnd.width {F : Finset ℝ³} {l d pT pB qT qB : ℝ³} (hp : IsEnd F l d pT pB) (hq : IsEnd F (-l) d qT qB) :
    widthAlong F l = ⟪l, pT⟫ - ⟪l, qB⟫ := by
  refine widthAlong_eq hp.memT hq.memB fun x hx => ⟨?_, hp.le x hx⟩
  have h1 := hq.le x hx
  have h2 := hq.eq
  simp only [inner_neg_left] at h1 h2
  linarith

/-- At a local maximum of the ratio of the widths, the steepest chord of `F` is not steeper than the steepest chord of `G`. -/
theorem slope_le {F G : Finset ℝ³} {n l d pT pB qT qB rT rB sT sB : ℝ³} (hnd : ⟪n, d⟫ = 0) (hnl : ⟪n, l⟫ = 0)
    (hp : IsEnd F l d pT pB) (hq : IsEnd F (-l) d qT qB) (hr : IsEnd G l d rT rB) (hs : IsEnd G (-l) d sT sB)
    (h2 : ⟪l, sB⟫ < ⟪l, rT⟫) (hloc : IsLocalMaxOn (fun m => widthAlong F m / widthAlong G m) {m | ⟪n, m⟫ = 0} l) :
    (⟪d, pT⟫ - ⟪d, qB⟫) * (⟪l, rT⟫ - ⟪l, sB⟫) ≤ (⟪d, rT⟫ - ⟪d, sB⟫) * (⟪l, pT⟫ - ⟪l, qB⟫) := by
  have ht : Tendsto (fun ε : ℝ => l + ε • d) (𝓝[>] 0) (𝓝[{m | ⟪n, m⟫ = 0}] l) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun ε => ?_⟩
    · have hc : Continuous fun ε : ℝ => l + ε • d := by fun_prop
      have := hc.tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right, hnd, hnl, mul_zero, add_zero]
  have hw := sub_pos.2 h2
  obtain ⟨ε, ⟨⟨e1, e2⟩, e3, e4⟩, hε⟩ := (((hp.width_turn hq).and (hr.width_turn hs)).and
    ((ht.eventually hloc).and (eventually_lt hw 0 (⟪d, rT⟫ - ⟪d, sB⟫))) |>.and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  simp only at e3
  rw [e1, e2, hp.width hq, hr.width hs, div_le_div_iff₀ (by linarith) hw] at e3
  refine le_of_mul_le_mul_left (a := ε) ?_ hε
  linarith

/-- A number between `c₁ - e₂` and `c₂ - e₁` is a difference of numbers in the two intervals. -/
theorem exists_sub {c₁ c₂ e₁ e₂ δ : ℝ} (hc : c₁ ≤ c₂) (he : e₁ ≤ e₂) (h1 : c₁ - e₂ ≤ δ) (h2 : δ ≤ c₂ - e₁) :
    ∃ r s : ℝ, (c₁ ≤ r ∧ r ≤ c₂) ∧ (e₁ ≤ s ∧ s ≤ e₂) ∧ r - s = δ := by
  rcases le_total (c₁ - δ) e₁ with h | h
  · exact ⟨e₁ + δ, e₁, ⟨by linarith, by linarith⟩, ⟨le_rfl, he⟩, by ring⟩
  · exact ⟨c₁, c₁ - δ, ⟨le_rfl, hc⟩, ⟨h, by linarith⟩, by ring⟩

/-- The case where the steepest chord of `F` rises. -/
theorem of_rise {F G : Finset ℝ³} {n l pT pB qT qB rT rB sT sB : ℝ³} {a b : ℝ} (hV : ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³))
    (hab : a ≠ b) (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b) (hnl : ⟪n, l⟫ = 0) (hno : NoLine F G n l)
    (hp : IsEnd F l (cross n l) pT pB) (hq : IsEnd F (-l) (cross n l) qT qB)
    (hr : IsEnd G l (cross n l) rT rB) (hs : IsEnd G (-l) (cross n l) sT sB)
    (h1 : ⟪l, qB⟫ < ⟪l, pT⟫) (h2 : ⟪l, sB⟫ < ⟪l, rT⟫)
    (k1 : (⟪cross n l, pT⟫ - ⟪cross n l, qB⟫) * (⟪l, rT⟫ - ⟪l, sB⟫) ≤ (⟪cross n l, rT⟫ - ⟪cross n l, sB⟫) * (⟪l, pT⟫ - ⟪l, qB⟫))
    (k2 : (⟪cross n l, rB⟫ - ⟪cross n l, sT⟫) * (⟪l, pT⟫ - ⟪l, qB⟫) ≤ (⟪cross n l, pB⟫ - ⟪cross n l, qT⟫) * (⟪l, rT⟫ - ⟪l, sB⟫))
    (h : ⟪cross n l, qB⟫ < ⟪cross n l, pT⟫) : IsLocallyRupert (F ∪ G) := by
  have w1 := sub_pos.2 h1
  have w2 := sub_pos.2 h2
  have ip := hp.depth _ hp.memB hp.eq
  have iq := hq.depth _ hq.memB hq.eq
  have ir := hr.depth _ hr.memB hr.eq
  have is := hs.depth _ hs.memB hs.eq
  have k3 : (⟪cross n l, pB⟫ - ⟪cross n l, qT⟫) * (⟪l, rT⟫ - ⟪l, sB⟫) ≤ (⟪cross n l, pT⟫ - ⟪cross n l, qB⟫) * (⟪l, rT⟫ - ⟪l, sB⟫) :=
    mul_le_mul_of_nonneg_right (by linarith [ip.2, iq.2]) w2.le
  obtain ⟨r, s, hr', hs', e⟩ := exists_sub ir.2 is.2 ((le_div_iff₀ w1).2 (k2.trans k3)) ((div_le_iff₀ w1).2 k1)
  exact of_slope hV hab hF hG hnl hno hp hq hr hs h1 h2 ⟨ip.2, le_rfl⟩ ⟨le_rfl, iq.2⟩ hr' hs' h
    (by rw [e, div_mul_cancel₀ _ w1.ne'])

theorem _root_.MinimalityExtra.twoParallelFacesWithLargestRatioIsLocallyRupert : TwoParallelFacesWithLargestRatioIsLocallyRupert := by
  intro F G n l a b hV hab hF hG hnl wF wG hloc hno
  have hno' : NoLine F G n l := hno
  obtain ⟨pT, pB, hp⟩ := exists_isEnd (nonempty_of_width wF) l (cross n l)
  obtain ⟨qT, qB, hq⟩ := exists_isEnd (nonempty_of_width wF) (-l) (cross n l)
  obtain ⟨rT, rB, hr⟩ := exists_isEnd (nonempty_of_width wG) l (cross n l)
  obtain ⟨sT, sB, hs⟩ := exists_isEnd (nonempty_of_width wG) (-l) (cross n l)
  rw [hp.width hq] at wF
  rw [hr.width hs] at wG
  have h1 := sub_pos.1 wF
  have h2 := sub_pos.1 wG
  have ep := hp.eq
  have er := hr.eq
  have eq := hq.eq
  have es := hs.eq
  simp only [inner_neg_left, neg_inj] at eq es
  have k1 := slope_le (inner_left_cross n l) hnl hp hq hr hs h2 hloc
  have k2 := slope_le (d := -cross n l) (by rw [inner_neg_right, inner_left_cross, neg_zero]) hnl hp.flip hq.flip hr.flip hs.flip
    (by rw [er, ← es]; exact h2) hloc
  simp only [inner_neg_left, ep, er, ← eq, ← es] at k2
  rcases lt_or_ge ⟪cross n l, qB⟫ ⟪cross n l, pT⟫ with h | h
  · exact of_rise hV hab hF hG hnl hno' hp hq hr hs h1 h2 k1 (by linarith) h
  rcases lt_or_ge ⟪cross n l, pB⟫ ⟪cross n l, qT⟫ with h' | h'
  · -- the mirror image: change the sign of the normal
    have tr : ∀ {H : Finset ℝ³} {m T B : ℝ³}, IsEnd H m (cross n l) T B → IsEnd H m (cross (-n) l) B T := by
      intro H m T B h
      have h := h.flip
      have e : -cross n l = cross (-n) l := by ext i; fin_cases i <;> simp [cross] <;> ring
      rwa [e] at h
    refine of_rise (n := -n) (l := l) (a := -a) (b := -b) hV (fun h => hab (neg_injective h)) (fun x hx => by rw [inner_neg_left, hF x hx])
      (fun x hx => by rw [inner_neg_left, hG x hx]) (by rw [inner_neg_left, hnl, neg_zero]) ?_ (tr hp) (tr hq) (tr hr) (tr hs) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨m, c, m0, m1, m2⟩
      exact hno ⟨m, c, m0, by rwa [inner_neg_right, neg_eq_zero] at m1, m2⟩
    · rw [ep, ← eq]; exact h1
    · rw [er, ← es]; exact h2
    · simp only [inner_cross_neg, ep, er, ← eq, ← es]; linarith
    · simp only [inner_cross_neg, ep, er, ← eq, ← es]; linarith
    · simp only [inner_cross_neg]; linarith
  -- both ends of `F` are at one depth
  have ip := (hp.depth _ hp.memB hp.eq).2
  have iq := (hq.depth _ hq.memB hq.eq).2
  have e1 : ⟪cross n l, pB⟫ = ⟪cross n l, pT⟫ := by linarith
  have e2 : ⟪cross n l, qB⟫ = ⟪cross n l, pT⟫ := by linarith
  have e3 : ⟪cross n l, qT⟫ = ⟪cross n l, pT⟫ := by linarith
  rw [e2, sub_self, zero_mul] at k1
  rw [e1, e3] at k2
  have k1' := nonneg_of_mul_nonneg_left k1 wF
  have k2' : 0 ≤ ⟪cross n l, sT⟫ - ⟪cross n l, rB⟫ := nonneg_of_mul_nonneg_left (b := ⟪l, pT⟫ - ⟪l, qB⟫) (by linarith) wF
  set d := cross n l with hd
  rcases lt_or_ge ⟪d, rT⟫ ⟪d, pT⟫ with u1 | u1
  · exact of_turn hV hab hF hG hp hq hr hs h1 h2 u1 (by rw [← hd, e2]; linarith)
  rcases lt_or_ge ⟪d, pT⟫ ⟪d, sB⟫ with u2 | u2
  · rw [union_comm] at hV ⊢
    exact of_turn hV hab.symm hG hF hr hs hp hq h2 h1 (by rw [← hd]; linarith) (by rw [← hd, e2]; exact u2)
  have tr : ∀ {H : Finset ℝ³} {m T B : ℝ³}, IsEnd H m d T B → IsEnd H m (cross (-n) l) B T := by
    intro H m T B h
    have h := h.flip
    have e : -cross n l = cross (-n) l := by ext i; fin_cases i <;> simp [cross] <;> ring
    rwa [hd, e] at h
  have hF' : ∀ x ∈ F, ⟪-n, x⟫ = -a := fun x hx => by rw [inner_neg_left, hF x hx]
  have hG' : ∀ x ∈ G, ⟪-n, x⟫ = -b := fun x hx => by rw [inner_neg_left, hG x hx]
  have hab' : -a ≠ -b := fun h => hab (neg_injective h)
  have h1' : ⟪l, qT⟫ < ⟪l, pB⟫ := by rw [ep, ← eq]; exact h1
  have h2' : ⟪l, sT⟫ < ⟪l, rB⟫ := by rw [er, ← es]; exact h2
  rcases lt_or_ge ⟪d, pT⟫ ⟪d, rB⟫ with u3 | u3
  · exact of_turn hV hab' hF' hG' (tr hp) (tr hq) (tr hr) (tr hs) h1' h2'
      (by simp only [inner_cross_neg, ← hd, e1]; linarith) (by simp only [inner_cross_neg, ← hd, e3]; linarith)
  rcases lt_or_ge ⟪d, sT⟫ ⟪d, pT⟫ with u4 | u4
  · rw [union_comm] at hV ⊢
    exact of_turn hV hab'.symm hG' hF' (tr hr) (tr hs) (tr hp) (tr hq) h2' h1'
      (by simp only [inner_cross_neg, ← hd, e1]; linarith) (by simp only [inner_cross_neg, ← hd, e3]; linarith)
  -- the line at this depth meets all ends
  obtain ⟨p', hp', -, dp⟩ := hp.exists_depth e1.le le_rfl
  obtain ⟨q', hq', -, dq⟩ := hq.exists_depth e2.le e3.ge
  obtain ⟨r', hr', -, dr⟩ := hr.exists_depth u3 u1
  obtain ⟨s', hs', -, ds⟩ := hs.exists_depth u2 u4
  refine absurd ⟨d, ⟪d, pT⟫, ?_, ?_, ⟨p', hp', dp⟩, ⟨q', hq', dq⟩, ⟨r', hr', dr⟩, ⟨s', hs', ds⟩⟩ hno
  · have hn : n ≠ 0 := by
      rintro rfl
      have := hF _ hp.memT
      have := hG _ hr.memT
      simp only [inner_zero_left] at *
      exact hab (by linarith)
    have hl : l ≠ 0 := by rintro rfl; simp at h1
    rw [← real_inner_self_pos, hd, inner_cross_self, hnl]
    have := mul_pos (real_inner_self_pos.2 hn) (real_inner_self_pos.2 hl)
    linarith
  · rw [real_inner_comm]; exact inner_left_cross n l

/-! ### Outside of special positions -/

theorem widthAlong_smul (F : Finset ℝ³) (m : ℝ³) {c : ℝ} (hc : 0 ≤ c) : widthAlong F (c • m) = c * widthAlong F m := by
  unfold widthAlong
  rw [Real.mul_iSup_of_nonneg hc]
  simp only [real_inner_smul_left]

theorem continuous_widthAlong {F : Finset ℝ³} (hF : F.Nonempty) : Continuous (widthAlong F) := by
  obtain ⟨p, hp⟩ := hF
  have : Nonempty (F × F) := ⟨(⟨p, hp⟩, ⟨p, hp⟩)⟩
  have e : widthAlong F = fun m => univ.sup' univ_nonempty fun t : F × F => ⟪m, (t.1 : ℝ³) - t.2⟫ := by
    funext m
    exact (sup'_univ_eq_ciSup _).symm
  rw [e]
  exact Continuous.finset_sup'_apply _ fun t _ => by fun_prop

/-- A face with at least three vertices has a positive width in all directions. -/
theorem width_pos {G : Finset ℝ³} {n m : ℝ³} {b : ℝ} (hG : ∀ x ∈ G, ⟪n, x⟫ = b) (hcard : 3 ≤ G.card) (hn : n ≠ 0) (hm : m ≠ 0)
    (hnm : ⟪n, m⟫ = 0) (hline : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, x ≠ y → x ≠ z → y ≠ z → Minimality.cross (y - x) (z - x) ≠ 0) :
    0 < widthAlong G m := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 hcard
  by_contra! h
  have h1 := le_widthAlong (m := m) hx hy
  have h2 := le_widthAlong (m := m) hy hx
  have h3 := le_widthAlong (m := m) hx hz
  have h4 := le_widthAlong (m := m) hz hx
  have hd : cross n m ≠ 0 := by
    rw [← real_inner_self_pos, inner_cross_self, hnm]
    have := mul_pos (real_inner_self_pos.2 hn) (real_inner_self_pos.2 hm)
    linarith
  obtain ⟨κ, e1⟩ := exists_smul (w := y - x) hd (by rw [inner_sub_right, hG x hx, hG y hy, sub_self]) (by rw [inner_sub_right]; linarith)
  obtain ⟨ν, e2⟩ := exists_smul (w := z - x) hd (by rw [inner_sub_right, hG x hx, hG z hz, sub_self]) (by rw [inner_sub_right]; linarith)
  refine hline x hx y hy z hz hxy hxz hyz ?_
  rw [e1, e2]
  ext i
  fin_cases i <;> simp [Minimality.cross] <;> ring

/-- An end is a single vertex, or it contains two vertices. -/
theorem end_cases {F : Finset ℝ³} {l x : ℝ³} (hx : x ∈ endToward F l) :
    (x ∈ F ∧ ∀ v ∈ F, ⟪l, v⟫ ≤ ⟪l, x⟫) ∨
      ∃ u ∈ F, ∃ v ∈ F, u ≠ v ∧ (∀ w ∈ F, ⟪l, w⟫ ≤ ⟪l, u⟫) ∧ ⟪l, u⟫ = ⟪l, v⟫ := by
  by_cases h : {x | x ∈ F ∧ ∀ v ∈ F, ⟪l, v⟫ ≤ ⟪l, x⟫}.Subsingleton
  · left
    rw [endToward, h.convex.convexHull_eq] at hx
    exact hx
  · right
    rw [Set.not_subsingleton_iff] at h
    obtain ⟨u, hu, v, hv, hne⟩ := h
    exact ⟨u, hu.1, v, hv.1, hne, hu.2, le_antisymm (hv.2 u hu.1) (hu.2 v hv.1)⟩

theorem _root_.MinimalityExtra.twoParallelFacesOutsideSpecialPositionsIsLocallyRupert :
    TwoParallelFacesOutsideSpecialPositionsIsLocallyRupert := by
  intro F G n a b hV hab hF hG cF cG H1 H2
  obtain ⟨f₁, hf₁, f₂, hf₂, hf⟩ := one_lt_card.1 cF
  have neG : G.Nonempty := card_pos.1 (by omega)
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨g, hg⟩ := neG
    have h1 := hF f₁ hf₁
    have h2 := hG g hg
    simp only [inner_zero_left] at h1 h2
    exact hab (h1.symm.trans h2)
  have wG : ∀ m, m ≠ 0 → ⟪n, m⟫ = 0 → 0 < widthAlong G m := fun m hm hnm => width_pos hG cG hn hm hnm
    fun x hx y hy z hz => Minimality.EdgeShadow.cross_ne_zero_of_convexIndependent hV x (mem_union_right _ hx) y (mem_union_right _ hy)
      z (mem_union_right _ hz)
  -- the largest ratio of the widths
  set ρ : ℝ³ → ℝ := fun m => widthAlong F m / widthAlong G m with hρ
  have hom : ∀ m : ℝ³, ∀ c : ℝ, 0 < c → ρ (c • m) = ρ m := fun m c hc => by
    simp only [hρ, widthAlong_smul _ _ hc.le, mul_div_mul_left _ _ hc.ne']
  set K : Set ℝ³ := Metric.sphere 0 1 ∩ {m | ⟪n, m⟫ = 0} with hK
  have hKc : IsCompact K := (isCompact_sphere 0 1).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have norm : ∀ m : ℝ³, m ≠ 0 → ⟪n, m⟫ = 0 → ‖m‖⁻¹ • m ∈ K := fun m hm hnm => by
    refine ⟨by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hm)], ?_⟩
    simp only [Set.mem_ofPred_eq, real_inner_smul_right, hnm, mul_zero]
  have K0 : ∀ m ∈ K, m ≠ 0 := by rintro m ⟨h1, -⟩ rfl; simp at h1
  have hf0 : f₁ - f₂ ≠ 0 := sub_ne_zero.2 hf
  have hfn : ⟪n, f₁ - f₂⟫ = 0 := by rw [inner_sub_right, hF _ hf₁, hF _ hf₂, sub_self]
  obtain ⟨l, hl, hmax⟩ := hKc.exists_isMaxOn ⟨_, norm _ hf0 hfn⟩ (f := ρ)
    ((continuous_widthAlong ⟨f₁, hf₁⟩).continuousOn.div (continuous_widthAlong neG).continuousOn fun m hm => (wG m (K0 m hm) hm.2).ne')
  have hle : ∀ m, m ≠ 0 → ⟪n, m⟫ = 0 → ρ m ≤ ρ l := fun m hm hnm => by
    rw [← hom m ‖m‖⁻¹ (inv_pos.2 (norm_pos_iff.2 hm))]
    exact hmax (norm m hm hnm)
  have hl0 := K0 l hl
  have hnl : ⟪n, l⟫ = 0 := hl.2
  have wGl := wG l hl0 hnl
  have wFl : 0 < widthAlong F l := by
    have h1 : 0 < widthAlong F (f₁ - f₂) := by
      have := le_widthAlong (m := f₁ - f₂) hf₁ hf₂
      rw [← inner_sub_right] at this
      exact (real_inner_self_pos.2 hf0).trans_le this
    have h2 : 0 < ρ l := (div_pos h1 (wG _ hf0 hfn)).trans_le (hle _ hf0 hfn)
    exact (div_pos_iff_of_pos_right wGl).1 h2
  refine twoParallelFacesWithLargestRatioIsLocallyRupert F G n l a b hV hab hF hG hnl wFl wGl ?_ ?_
  · refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (isOpen_ne.mem_nhds hl0)) fun m hm => hle m hm.2 hm.1
  -- two ends with two vertices each
  have two : ∀ u ∈ F ∪ G, ∀ v ∈ F ∪ G, ∀ u' ∈ F ∪ G, ∀ v' ∈ F ∪ G, u ≠ v → u' ≠ v' → ⟪n, u⟫ = ⟪n, v⟫ → ⟪n, u'⟫ = ⟪n, v'⟫ →
      ⟪l, u⟫ = ⟪l, v⟫ → ⟪l, u'⟫ = ⟪l, v'⟫ → (⟪l, u⟫ ≠ ⟪l, u'⟫ ∨ ⟪n, u⟫ ≠ ⟪n, u'⟫) → False := by
    intro u hu v hv u' hu' v' hv' h1 h2 h3 h4 h5 h6 h7
    have ne : ∀ x y : ℝ³, ⟪l, x⟫ = ⟪l, u⟫ → ⟪n, x⟫ = ⟪n, u⟫ → ⟪l, y⟫ = ⟪l, u'⟫ → ⟪n, y⟫ = ⟪n, u'⟫ → x ≠ y := by
      rintro x y a1 a2 a3 a4 rfl
      rcases h7 with h7 | h7
      · exact h7 (a1.symm.trans a3)
      · exact h7 (a2.symm.trans a4)
    refine H2 u hu v hv u' hu' v' hv' h1 h2 (ne _ _ rfl rfl rfl rfl) (ne _ _ rfl rfl h6.symm h4.symm) (ne _ _ h5.symm h3.symm rfl rfl)
      (ne _ _ h5.symm h3.symm h6.symm h4.symm) h3 h4 (det3_eq_zero hl0 (by rw [real_inner_comm]; exact hnl) ?_ ?_)
    · rw [inner_sub_right, h5, sub_self]
    · rw [inner_sub_right, h6, sub_self]
  rintro ⟨m, c, hm, hmn, ⟨x₁, i₁, m₁⟩, ⟨x₂, i₂, m₂⟩, ⟨x₃, i₃, m₃⟩, ⟨x₄, i₄, m₄⟩⟩
  -- three vertices on a line
  have three : ∀ x ∈ F ∪ G, ∀ y ∈ F ∪ G, ∀ z ∈ F ∪ G, ⟪l, x⟫ ≠ ⟪l, y⟫ → ⟪n, x⟫ = ⟪n, y⟫ → ⟪n, z⟫ ≠ ⟪n, x⟫ →
      ⟪m, x⟫ = c → ⟪m, y⟫ = c → ⟪m, z⟫ = c → False := by
    intro x hx y hy z hz h1 h2 h3 a1 a2 a3
    refine H1 x hx y hy z hz (fun h => h1 (by rw [h])) h2 h3 (det3_eq_zero hm hmn ?_ ?_)
    · rw [inner_sub_right, a1, a2, sub_self]
    · rw [inner_sub_right, a1, a3, sub_self]
  -- right and left ends are at different places
  have rl : ∀ {H : Finset ℝ³} {x y : ℝ³}, 0 < widthAlong H l → (∀ v ∈ H, ⟪l, v⟫ ≤ ⟪l, x⟫) → (∀ v ∈ H, ⟪-l, v⟫ ≤ ⟪-l, y⟫) → ⟪l, x⟫ ≠ ⟪l, y⟫ := by
    intro H x y hw h1 h2 h3
    refine absurd hw (not_lt.2 ?_)
    have : Nonempty (H × H) := (nonempty_of_width hw).elim fun p hp => ⟨(⟨p, hp⟩, ⟨p, hp⟩)⟩
    refine ciSup_le fun t => ?_
    have a1 := h1 t.1 t.1.2
    have a2 := h2 t.2 t.2.2
    simp only [inner_neg_left] at a2
    rw [inner_sub_right]
    linarith
  have mF : ∀ x ∈ F, x ∈ F ∪ G := fun x hx => mem_union_left _ hx
  have mG : ∀ x ∈ G, x ∈ F ∪ G := fun x hx => mem_union_right _ hx
  have nF : ∀ x ∈ F, ∀ y ∈ F, ⟪n, x⟫ = ⟪n, y⟫ := fun x hx y hy => (hF x hx).trans (hF y hy).symm
  have nG : ∀ x ∈ G, ∀ y ∈ G, ⟪n, x⟫ = ⟪n, y⟫ := fun x hx y hy => (hG x hx).trans (hG y hy).symm
  have nFG : ∀ x ∈ F, ∀ y ∈ G, ⟪n, x⟫ ≠ ⟪n, y⟫ := fun x hx y hy h => hab ((hF x hx).symm.trans (h.trans (hG y hy)))
  have neg : ∀ {x y : ℝ³}, ⟪-l, x⟫ = ⟪-l, y⟫ → ⟪l, x⟫ = ⟪l, y⟫ := fun h => by simpa only [inner_neg_left, neg_inj] using h
  rcases end_cases i₁ with ⟨a₁, b₁⟩ | ⟨u₁, a₁, v₁, a₁', d₁, b₁, e₁⟩ <;> rcases end_cases i₂ with ⟨a₂, b₂⟩ | ⟨u₂, a₂, v₂, a₂', d₂, b₂, e₂⟩
  · rcases end_cases i₃ with ⟨a₃, b₃⟩ | ⟨u₃, a₃, v₃, a₃', d₃, b₃, e₃⟩
    · exact three _ (mF _ a₁) _ (mF _ a₂) _ (mG _ a₃) (rl wFl b₁ b₂) (nF _ a₁ _ a₂) (nFG _ a₁ _ a₃).symm m₁ m₂ m₃
    rcases end_cases i₄ with ⟨a₄, b₄⟩ | ⟨u₄, a₄, v₄, a₄', d₄, b₄, e₄⟩
    · exact three _ (mF _ a₁) _ (mF _ a₂) _ (mG _ a₄) (rl wFl b₁ b₂) (nF _ a₁ _ a₂) (nFG _ a₁ _ a₄).symm m₁ m₂ m₄
    · exact two _ (mG _ a₃) _ (mG _ a₃') _ (mG _ a₄) _ (mG _ a₄') d₃ d₄ (nG _ a₃ _ a₃') (nG _ a₄ _ a₄') e₃ (neg e₄) (Or.inl (rl wGl b₃ b₄))
  · rcases end_cases i₃ with ⟨a₃, b₃⟩ | ⟨u₃, a₃, v₃, a₃', d₃, b₃, e₃⟩
    · rcases end_cases i₄ with ⟨a₄, b₄⟩ | ⟨u₄, a₄, v₄, a₄', d₄, b₄, e₄⟩
      · exact three _ (mG _ a₃) _ (mG _ a₄) _ (mF _ a₁) (rl wGl b₃ b₄) (nG _ a₃ _ a₄) (nFG _ a₁ _ a₃) m₃ m₄ m₁
      · exact two _ (mF _ a₂) _ (mF _ a₂') _ (mG _ a₄) _ (mG _ a₄') d₂ d₄ (nF _ a₂ _ a₂') (nG _ a₄ _ a₄') (neg e₂) (neg e₄) (Or.inr (nFG _ a₂ _ a₄))
    · exact two _ (mF _ a₂) _ (mF _ a₂') _ (mG _ a₃) _ (mG _ a₃') d₂ d₃ (nF _ a₂ _ a₂') (nG _ a₃ _ a₃') (neg e₂) e₃ (Or.inr (nFG _ a₂ _ a₃))
  · rcases end_cases i₃ with ⟨a₃, b₃⟩ | ⟨u₃, a₃, v₃, a₃', d₃, b₃, e₃⟩
    · rcases end_cases i₄ with ⟨a₄, b₄⟩ | ⟨u₄, a₄, v₄, a₄', d₄, b₄, e₄⟩
      · exact three _ (mG _ a₃) _ (mG _ a₄) _ (mF _ a₂) (rl wGl b₃ b₄) (nG _ a₃ _ a₄) (nFG _ a₂ _ a₃) m₃ m₄ m₂
      · exact two _ (mF _ a₁) _ (mF _ a₁') _ (mG _ a₄) _ (mG _ a₄') d₁ d₄ (nF _ a₁ _ a₁') (nG _ a₄ _ a₄') e₁ (neg e₄) (Or.inr (nFG _ a₁ _ a₄))
    · exact two _ (mF _ a₁) _ (mF _ a₁') _ (mG _ a₃) _ (mG _ a₃') d₁ d₃ (nF _ a₁ _ a₁') (nG _ a₃ _ a₃') e₁ e₃ (Or.inr (nFG _ a₁ _ a₃))
  · exact two _ (mF _ a₁) _ (mF _ a₁') _ (mF _ a₂) _ (mF _ a₂') d₁ d₂ (nF _ a₁ _ a₁') (nF _ a₂ _ a₂') e₁ (neg e₂) (Or.inl (rl wFl b₁ b₂))

end ParallelFaces

end MinimalityExtra

end
