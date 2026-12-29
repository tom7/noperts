module

public import MinimalityExtra
public import MinimalityExtra.UnimodalOutline
public import MinimalityExtra.SymmetricTricapped
public import MinimalityExtra.EdgeShadowOneFace

/-!
# A unimodal view next to the plane of a face

Proof of `UnimodalOutlineReachesAFacePlane`. The views with a given outline form an open convex cone that contains no line. For an outline with at most
five corners, there are two strict linear inequalities that hold at a unimodal view (perhaps after a small change of the view), and that imply unimodality
at every view of the cone (`two4`, `two5`). A line of views on which both linear functions are constant leaves the cone at some point (`exit`).

For the pentagon `y 0, …, y 4` let `vol y i` be the volume of the tetrahedron of the other four corners. If `y i` is between its two neighbors
in height, then the sign of `vol y i` tells whether the other four corners can alternate (`suffices5`). The numbers `vol y i` are the coefficients of the
affine relation between the five corners (`vol_rel`). So not all signs are bad (`exists_good`).
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.FacePlane

open MinimalityExtra.SymmetricTricapped (smul_eq_of_perp)

theorem in3 (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

/-! ### Leaving the cone -/

theorem exit {ι : Type*} [Fintype ι] {n : ι → ℝ³} {u b c : ℝ³} (hn : ∀ z, (∀ j, ⟪n j, z⟫ = 0) → z = 0) (hu : ∀ j, 0 < ⟪n j, u⟫)
    (hb : 0 < ⟪b, u⟫) (hc : 0 < ⟪c, u⟫) : ∃ u₀ : ℝ³, u₀ ≠ 0 ∧ (∃ j, ⟪n j, u₀⟫ = 0) ∧ (∀ j, 0 ≤ ⟪n j, u₀⟫) ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → (∀ j, 0 < ⟪n j, u₀ + t • (u - u₀)⟫) ∧ 0 < ⟪b, u₀ + t • (u - u₀)⟫ ∧ 0 < ⟪c, u₀ + t • (u - u₀)⟫ := by
  classical
  obtain ⟨w, w0, wb, wc⟩ := Minimality.EdgeShadow.exists_direction (innerₗ ℝ³ b).toAffineMap (innerₗ ℝ³ c).toAffineMap
  have wb : ⟪b, w⟫ = 0 := by simpa using wb
  have wc : ⟪c, w⟫ = 0 := by simpa using wc
  obtain ⟨w, wb, wc, j, hj⟩ : ∃ w : ℝ³, ⟪b, w⟫ = 0 ∧ ⟪c, w⟫ = 0 ∧ ∃ j, ⟪n j, w⟫ < 0 := by
    have : ∃ j, ⟪n j, w⟫ ≠ 0 := by
      by_contra h; push Not at h; exact w0 (hn w h)
    obtain ⟨j, hj⟩ := this
    rcases lt_or_gt_of_ne hj with h | h
    · exact ⟨w, wb, wc, j, h⟩
    · exact ⟨-w, by rw [inner_neg_right, wb, neg_zero], by rw [inner_neg_right, wc, neg_zero], j, by rw [inner_neg_right]; linarith⟩
  obtain ⟨m, hm, hmin⟩ := exists_min_image (univ.filter fun j => ⟪n j, w⟫ < 0) (fun j => ⟪n j, u⟫ / -⟪n j, w⟫) ⟨j, by simp [hj]⟩
  have hm : ⟪n m, w⟫ < 0 := by simpa using hm
  set T := ⟪n m, u⟫ / -⟪n m, w⟫ with hT
  have T0 : 0 < T := div_pos (hu m) (by linarith)
  have e : ∀ y : ℝ³, ⟪y, u + T • w⟫ = ⟪y, u⟫ + T * ⟪y, w⟫ := fun y => by rw [inner_add_right, real_inner_smul_right]
  have s : ∀ (y : ℝ³) (t : ℝ), ⟪y, u + T • w + t • (u - (u + T • w))⟫ = (1 - t) * ⟪y, u + T • w⟫ + t * ⟪y, u⟫ := fun y t => by
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]; ring
  have ge : ∀ j, 0 ≤ ⟪n j, u + T • w⟫ := by
    intro j
    rw [e]
    rcases lt_or_ge ⟪n j, w⟫ 0 with h | h
    · have := hmin j (by simp [h])
      rw [le_div_iff₀ (by linarith)] at this
      linarith
    · have := mul_nonneg T0.le h; linarith [hu j]
  have eb : ⟪b, u + T • w⟫ = ⟪b, u⟫ := by rw [e, wb, mul_zero, add_zero]
  have ec : ⟪c, u + T • w⟫ = ⟪c, u⟫ := by rw [e, wc, mul_zero, add_zero]
  refine ⟨u + T • w, ?_, ⟨m, ?_⟩, ge, fun t t0 t1 => ⟨fun j => ?_, ?_, ?_⟩⟩
  · intro h; rw [h, inner_zero_right] at eb; linarith
  · rw [e, hT]; field_simp [hm.ne]; ring
  · rw [s]; have := mul_nonneg (by linarith : 0 ≤ 1 - t) (ge j); have := mul_pos t0 (hu j); linarith
  · rw [s, eb]; linarith
  · rw [s, ec]; linarith

/-! ### The outline -/

/-- A side of the outline is between a visible and a hidden face. So all other points are on one side of it. -/
theorem area_pos {F G e z w : ℝ³} (hF : ⟪F, e⟫ = 0) (hG : ⟪G, e⟫ = 0) (hd : 0 < det3 F G e) (h1 : ⟪F, z⟫ ≤ 0) (h2 : ⟪G, z⟫ ≤ 0)
    (h3 : ¬ (⟪F, z⟫ = 0 ∧ ⟪G, z⟫ = 0)) (v : 0 < ⟪F, w⟫) (hh : ⟪G, w⟫ < 0) : 0 < det3 e z w := by
  obtain ⟨l, l0, rfl⟩ := Minimality.UnimodalOutline.exists_smul_cross hF hG hd
  have : det3 (l • Minimality.cross F G) z w = l * (⟪F, z⟫ * ⟪G, w⟫ - ⟪G, z⟫ * ⟪F, w⟫) := by
    simp only [det3, in3, PiLp.smul_apply, smul_eq_mul]; simp [Minimality.cross]; ring
  rw [this]
  refine mul_pos l0 ?_
  have p := mul_nonneg_of_nonpos_of_nonpos h1 hh.le
  have q := mul_nonneg (neg_nonneg.2 h2) v.le
  by_contra hc
  have p0 : ⟪F, z⟫ * ⟪G, w⟫ = 0 := by linarith
  have q0 : -⟪G, z⟫ * ⟪F, w⟫ = 0 := by linarith
  exact h3 ⟨(mul_eq_zero.1 p0).resolve_right hh.ne, by linarith [(mul_eq_zero.1 q0).resolve_right v.ne']⟩

/-- The planes at two sides of the outline have no common direction. -/
theorem no_line {F G F' G' e' z : ℝ³} (h : ¬ (⟪F, e'⟫ = 0 ∧ ⟪G, e'⟫ = 0)) (hF : ⟪F', e'⟫ = 0) (hG : ⟪G', e'⟫ = 0) (hd : 0 < det3 F' G' e')
    (z1 : ⟪F, z⟫ = 0) (z2 : ⟪G, z⟫ = 0) (z3 : ⟪F', z⟫ = 0) (z4 : ⟪G', z⟫ = 0) : z = 0 := by
  obtain ⟨l, l0, rfl⟩ := Minimality.UnimodalOutline.exists_smul_cross hF hG hd
  set c := Minimality.cross F' G'
  have k : ⟪c, c⟫ • z = ⟪z, c⟫ • c := smul_eq_of_perp (a := F') (b := G') (n := z) (by rwa [real_inner_comm]) (by rwa [real_inner_comm])
  have c0 : c ≠ 0 := by intro h0; apply h; rw [h0, smul_zero, inner_zero_right, inner_zero_right]; exact ⟨rfl, rfl⟩
  by_contra hz
  have s : ⟪z, c⟫ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at k
    exact (smul_eq_zero.1 k).elim (real_inner_self_pos.2 c0).ne' hz
  have a : ∀ y : ℝ³, ⟪y, z⟫ = 0 → ⟪y, l • c⟫ = 0 := by
    intro y hy
    have := congrArg (fun v => ⟪y, v⟫) k
    simp only [real_inner_smul_right, hy, mul_zero] at this
    rw [real_inner_smul_right, (mul_eq_zero.1 this.symm).resolve_left s, mul_zero]
  exact h ⟨a F z1, a G z2⟩

/-! ### Heights around the outline -/

/-- No two corners that are not neighbors are both peaks. -/
def UnimodalOutline {k : ℕ} (r : ZMod k → ℝ³) (w : ℝ³) : Prop := ∀ i j, j ≠ i → j ≠ i + 1 → i ≠ j + 1 →
  ⟪r (i - 1), w⟫ ≤ ⟪r i, w⟫ → ⟪r (i + 1), w⟫ ≤ ⟪r i, w⟫ → ⟪r (j - 1), w⟫ ≤ ⟪r j, w⟫ → ⟪r (j + 1), w⟫ ≤ ⟪r j, w⟫ → False

theorem unimodalOutline3 (r : ZMod 3 → ℝ³) (w : ℝ³) : UnimodalOutline r w := by
  intro i j h1 h2 h3
  exact absurd h3 ((by decide : ∀ i j : ZMod 3, j ≠ i → j ≠ i + 1 → ¬ i ≠ j + 1) i j h1 h2)

/-- Two inequalities for a quadrilateral. -/
theorem two4 {r : ZMod 4 → ℝ³} {u : ℝ³} (h : UnimodalOutline r u) : ∃ b c : ℝ³, 0 < ⟪b, u⟫ ∧ 0 < ⟪c, u⟫ ∧
    ∀ w, 0 < ⟪b, w⟫ → 0 < ⟪c, w⟫ → UnimodalOutline r w := by
  have h02 := h 0 2 (by decide) (by decide) (by decide)
  have h13 := h 1 3 (by decide) (by decide) (by decide)
  simp only [show (0 : ZMod 4) - 1 = 3 by decide, show (0 : ZMod 4) + 1 = 1 by decide, show (2 : ZMod 4) - 1 = 1 by decide,
    show (2 : ZMod 4) + 1 = 3 by decide, show (1 : ZMod 4) - 1 = 0 by decide, show (1 : ZMod 4) + 1 = 2 by decide,
    show (3 : ZMod 4) - 1 = 2 by decide, show (3 : ZMod 4) + 1 = 0 by decide] at h02 h13
  have key : ∀ i j : ZMod 4, j ≠ i → j ≠ i + 1 → i ≠ j + 1 → (i = 0 ∧ i - 1 = 3 ∧ i + 1 = 1 ∧ j = 2 ∧ j - 1 = 1 ∧ j + 1 = 3) ∨
      (i = 2 ∧ i - 1 = 1 ∧ i + 1 = 3 ∧ j = 0 ∧ j - 1 = 3 ∧ j + 1 = 1) ∨ (i = 1 ∧ i - 1 = 0 ∧ i + 1 = 2 ∧ j = 3 ∧ j - 1 = 2 ∧ j + 1 = 0) ∨
      (i = 3 ∧ i - 1 = 2 ∧ i + 1 = 0 ∧ j = 1 ∧ j - 1 = 0 ∧ j + 1 = 2) := by decide
  obtain ⟨b, hb, hb'⟩ : ∃ b : ℝ³, 0 < ⟪b, u⟫ ∧ ∀ w, 0 < ⟪b, w⟫ →
      ⟪r 3, w⟫ ≤ ⟪r 0, w⟫ → ⟪r 1, w⟫ ≤ ⟪r 0, w⟫ → ⟪r 1, w⟫ ≤ ⟪r 2, w⟫ → ⟪r 3, w⟫ ≤ ⟪r 2, w⟫ → False := by
    by_contra hc
    push Not at hc
    refine h02 ?_ ?_ ?_ ?_ <;> by_contra hl
    · obtain ⟨w, h, _⟩ := hc (r 3 - r 0) (by rw [inner_sub_left]; linarith); rw [inner_sub_left] at h; linarith
    · obtain ⟨w, h, _⟩ := hc (r 1 - r 0) (by rw [inner_sub_left]; linarith); rw [inner_sub_left] at h; linarith
    · obtain ⟨w, h, _⟩ := hc (r 1 - r 2) (by rw [inner_sub_left]; linarith); rw [inner_sub_left] at h; linarith
    · obtain ⟨w, h, _⟩ := hc (r 3 - r 2) (by rw [inner_sub_left]; linarith); rw [inner_sub_left] at h; linarith
  obtain ⟨c, hc, hc'⟩ : ∃ b : ℝ³, 0 < ⟪b, u⟫ ∧ ∀ w, 0 < ⟪b, w⟫ →
      ⟪r 0, w⟫ ≤ ⟪r 1, w⟫ → ⟪r 2, w⟫ ≤ ⟪r 1, w⟫ → ⟪r 2, w⟫ ≤ ⟪r 3, w⟫ → ⟪r 0, w⟫ ≤ ⟪r 3, w⟫ → False := by
    by_contra hc
    push Not at hc
    refine h13 ?_ ?_ ?_ ?_ <;> by_contra hl
    · obtain ⟨w, h, _⟩ := hc (r 0 - r 1) (by rw [inner_sub_left]; linarith); rw [inner_sub_left] at h; linarith
    · obtain ⟨w, h, _⟩ := hc (r 2 - r 1) (by rw [inner_sub_left]; linarith); rw [inner_sub_left] at h; linarith
    · obtain ⟨w, h, _⟩ := hc (r 2 - r 3) (by rw [inner_sub_left]; linarith); rw [inner_sub_left] at h; linarith
    · obtain ⟨w, h, _⟩ := hc (r 0 - r 3) (by rw [inner_sub_left]; linarith); rw [inner_sub_left] at h; linarith
  refine ⟨b, c, hb, hc, fun w wb wc i j h1 h2 h3 p1 p2 p3 p4 => ?_⟩
  rcases key i j h1 h2 h3 with ⟨a, a1, a2, b, b1, b2⟩ | ⟨a, a1, a2, b, b1, b2⟩ | ⟨a, a1, a2, b, b1, b2⟩ | ⟨a, a1, a2, b, b1, b2⟩ <;>
    rw [a1, a] at p1 <;> rw [a2, a] at p2 <;> rw [b1, b] at p3 <;> rw [b2, b] at p4
  exacts [hb' w wb p1 p2 p3 p4, hb' w wb p3 p4 p1 p2, hc' w wc p1 p2 p3 p4, hc' w wc p3 p4 p1 p2]

/-! ### Pentagons -/

/-- The volume of the tetrahedron of the four corners other than `i`. -/
noncomputable def vol (y : ZMod 5 → ℝ³) (i : ZMod 5) : ℝ := det3 (y (i + 2) - y (i + 1)) (y (i + 3) - y (i + 1)) (y (i + 4) - y (i + 1))

/-- `w` is a view with the outline `y`. -/
def Convex5 (y : ZMod 5 → ℝ³) (w : ℝ³) : Prop := ∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (y (i + 1) - y i) (y j - y i) w

theorem height_rel (Q R S w : ℝ³) : ⟪w, w⟫ * det3 Q R S = ⟪Q, w⟫ * det3 R S w - ⟪R, w⟫ * det3 Q S w + ⟪S, w⟫ * det3 Q R w := by
  simp only [det3, in3]; ring

/-- If the first and the third corner are high, the tetrahedron has negative orientation. -/
theorem neg_of_high {q r s qr qs rs t : ℝ} (h1 : 0 < qr) (h2 : 0 < qs) (h3 : 0 < rs) (ht : 0 < t) (e : rs + qr = qs + t)
    (q0 : q ≤ 0) (s0 : s < 0) (qr' : q ≤ r) (sr : s ≤ r) : q * rs - r * qs + s * qr < 0 := by
  rcases lt_or_ge q 0 with hq | hq
  · rcases le_total q s with h | h
    · have a1 := mul_le_mul_of_nonneg_right h h3.le
      have a2 := mul_le_mul_of_nonneg_right sr h2.le
      have a3 := mul_neg_of_neg_of_pos s0 ht
      have : s * rs + s * qr = s * qs + s * t := by rw [← mul_add, e, mul_add]
      linarith
    · have a1 := mul_le_mul_of_nonneg_right h h1.le
      have a2 := mul_le_mul_of_nonneg_right qr' h2.le
      have a3 := mul_neg_of_neg_of_pos hq ht
      have : q * rs + q * qr = q * qs + q * t := by rw [← mul_add, e, mul_add]
      linarith
  · have q1 : q = 0 := le_antisymm q0 hq
    subst q1
    have a1 := mul_neg_of_neg_of_pos s0 h1
    have a2 := mul_nonneg qr' h2.le
    linarith

theorem cyc (a b c w : ℝ³) : det3 (b - a) (c - a) w = det3 (c - b) (a - b) w := by simp only [det3, PiLp.sub_apply]; ring

theorem tri_sum (p q r s w : ℝ³) : det3 (r - p) (s - p) w + det3 (q - p) (r - p) w = det3 (q - p) (s - p) w + det3 (r - q) (s - q) w := by
  simp only [det3, PiLp.sub_apply]; ring

/-- The good sign of `vol y 0`. -/
def Good (y : ZMod 5 → ℝ³) (i : ZMod 5) (w : ℝ³) : Prop :=
  0 < ⟪y (i + 1) - y i, w⟫ ∧ 0 < ⟪y i - y (i + 4), w⟫ ∧ 0 ≤ vol y i ∨ ⟪y (i + 1) - y i, w⟫ < 0 ∧ ⟪y i - y (i + 4), w⟫ < 0 ∧ vol y i ≤ 0

theorem suffices5₀ {y : ZMod 5 → ℝ³} {w : ℝ³} (hy : Convex5 y w) (h : Good y 0 w) : UnimodalOutline y w := by
  have key : ∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 → i ≠ j + 1 → ∃ a ∈ ({0, 1, 2, 3, 4} : Finset (ZMod 5)),
      (i = a ∧ i - 1 = a + 4 ∧ i + 1 = a + 1 ∧ j = a + 2 ∧ j - 1 = a + 1 ∧ j + 1 = a + 3) ∨
      (j = a ∧ j - 1 = a + 4 ∧ j + 1 = a + 1 ∧ i = a + 2 ∧ i - 1 = a + 1 ∧ i + 1 = a + 3) := by decide
  suffices H : ∀ a ∈ ({0, 1, 2, 3, 4} : Finset (ZMod 5)), ⟪y (a + 4), w⟫ ≤ ⟪y a, w⟫ → ⟪y (a + 1), w⟫ ≤ ⟪y a, w⟫ →
      ⟪y (a + 1), w⟫ ≤ ⟪y (a + 2), w⟫ → ⟪y (a + 3), w⟫ ≤ ⟪y (a + 2), w⟫ → False by
    intro i j h1 h2 h3 p1 p2 p3 p4
    obtain ⟨a, ha, ⟨e, e1, e2, f, f1, f2⟩ | ⟨e, e1, e2, f, f1, f2⟩⟩ := key i j h1 h2 h3
    · rw [e1, e] at p1; rw [e2, e] at p2; rw [f1, f] at p3; rw [f2, f] at p4
      exact H a ha p1 p2 p3 p4
    · rw [f1, f] at p1; rw [f2, f] at p2; rw [e1, e] at p3; rw [e2, e] at p4
      exact H a ha p3 p4 p1 p2
  have w0 : 0 < ⟪w, w⟫ := by
    rw [real_inner_self_pos]; rintro rfl
    have := hy 0 2 (by decide) (by decide); simp [det3] at this
  -- the quadrilateral `1 2 3 4`
  have a1 := hy 1 3 (by decide) (by decide)
  have a2 := hy 1 4 (by decide) (by decide)
  have a3 := hy 3 1 (by decide) (by decide)
  have a4 := hy 2 4 (by decide) (by decide)
  simp only [show (1 : ZMod 5) + 1 = 2 by decide, show (2 : ZMod 5) + 1 = 3 by decide, show (3 : ZMod 5) + 1 = 4 by decide] at a1 a2 a3 a4
  rw [← cyc] at a3
  have e := tri_sum (y 1) (y 2) (y 3) (y 4) w
  have hr := height_rel (y 2 - y 1) (y 3 - y 1) (y 4 - y 1) w
  have hv : vol y 0 = det3 (y 2 - y 1) (y 3 - y 1) (y 4 - y 1) := by
    unfold vol; simp only [zero_add]
  rw [← hv] at hr
  unfold Good at h
  simp only [zero_add, inner_sub_left] at h hr
  intro a ha
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    simp only [zero_add, show (1 : ZMod 5) + 1 = 2 by decide, show (1 : ZMod 5) + 2 = 3 by decide, show (1 : ZMod 5) + 3 = 4 by decide,
      show (1 : ZMod 5) + 4 = 0 by decide, show (2 : ZMod 5) + 1 = 3 by decide, show (2 : ZMod 5) + 2 = 4 by decide, show (2 : ZMod 5) + 3 = 0 by decide,
      show (2 : ZMod 5) + 4 = 1 by decide, show (3 : ZMod 5) + 1 = 4 by decide, show (3 : ZMod 5) + 2 = 0 by decide, show (3 : ZMod 5) + 3 = 1 by decide,
      show (3 : ZMod 5) + 4 = 2 by decide, show (4 : ZMod 5) + 1 = 0 by decide, show (4 : ZMod 5) + 2 = 1 by decide, show (4 : ZMod 5) + 3 = 2 by decide,
      show (4 : ZMod 5) + 4 = 3 by decide] <;>
    intro p1 p2 p3 p4 <;> rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> try linarith
  · -- `1` and `3` are high
    have := neg_of_high a1 a2 a3 a4 e (q := ⟪y 2, w⟫ - ⟪y 1, w⟫) (r := ⟪y 3, w⟫ - ⟪y 1, w⟫) (s := ⟪y 4, w⟫ - ⟪y 1, w⟫)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith [mul_nonneg w0.le h3]
  · -- `2` and `4` are high
    have := neg_of_high a1 a2 a3 a4 e (q := -(⟪y 2, w⟫ - ⟪y 1, w⟫)) (r := -(⟪y 3, w⟫ - ⟪y 1, w⟫)) (s := -(⟪y 4, w⟫ - ⟪y 1, w⟫))
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith [mul_nonneg w0.le (neg_nonneg.2 h3)]

theorem suffices5 {y : ZMod 5 → ℝ³} {w : ℝ³} (hy : Convex5 y w) (i : ZMod 5) (h : Good y i w) : UnimodalOutline y w := by
  have e : ∀ a b : ZMod 5, a + b + i = a + i + b := fun a b => by ring
  have g := suffices5₀ (y := fun a => y (a + i)) (w := w) (fun a b h1 h2 => ?_) ?_
  · intro a b h1 h2 h3 p1 p2 p3 p4
    refine g (a - i) (b - i) (fun h => h1 (sub_left_inj.1 h)) (fun h => h2 ?_) (fun h => h3 ?_) ?_ ?_ ?_ ?_
    · linear_combination h
    · linear_combination h
    all_goals beta_reduce
    · rwa [show a - i - 1 + i = a - 1 by ring, sub_add_cancel]
    · rwa [show a - i + 1 + i = a + 1 by ring, sub_add_cancel]
    · rwa [show b - i - 1 + i = b - 1 by ring, sub_add_cancel]
    · rwa [show b - i + 1 + i = b + 1 by ring, sub_add_cancel]
  · beta_reduce
    rw [e]
    exact hy (a + i) (b + i) (fun h => h1 (add_left_injective i h)) (fun h => h2 (by linear_combination h))
  · unfold Good vol at h ⊢
    beta_reduce
    simp only [zero_add]
    simpa only [add_comm i] using h

/-- The volumes are the coefficients of the affine relation between the corners. -/
theorem vol_rel (P Q R S E w : ℝ³) : det3 (R - Q) (S - Q) (-Q) * det3 E P w + det3 (S - R) (-R) (P - R) * det3 E Q w +
    det3 (-S) (P - S) (Q - S) * det3 E R w + det3 P Q R * det3 E S w = 0 := by
  simp only [det3, PiLp.sub_apply, PiLp.neg_apply]; ring

theorem vol_rel' (y : ZMod 5 → ℝ³) (c : ZMod 5) (E w : ℝ³) : vol y (c + 1) * det3 E (y (c + 1) - y c) w + vol y (c + 2) * det3 E (y (c + 2) - y c) w +
    vol y (c + 3) * det3 E (y (c + 3) - y c) w + vol y (c + 4) * det3 E (y (c + 4) - y c) w = 0 := by
  have n : ∀ c : ZMod 5, c + 1 + 1 = c + 2 ∧ c + 1 + 2 = c + 3 ∧ c + 1 + 3 = c + 4 ∧ c + 1 + 4 = c ∧ c + 2 + 1 = c + 3 ∧ c + 2 + 2 = c + 4 ∧
      c + 2 + 3 = c ∧ c + 2 + 4 = c + 1 ∧ c + 3 + 1 = c + 4 ∧ c + 3 + 2 = c ∧ c + 3 + 3 = c + 1 ∧ c + 3 + 4 = c + 2 ∧
      c + 4 + 1 = c ∧ c + 4 + 2 = c + 1 ∧ c + 4 + 3 = c + 2 ∧ c + 4 + 4 = c + 3 := by decide
  obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4, d1, d2, d3, d4⟩ := n c
  have := vol_rel (y (c + 1) - y c) (y (c + 2) - y c) (y (c + 3) - y c) (y (c + 4) - y c) E w
  simp only [sub_sub_sub_cancel_right, neg_sub] at this
  unfold vol
  rwa [a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4, d1, d2, d3, d4]

theorem not_three {y : ZMod 5 → ℝ³} {w : ℝ³} (hy : Convex5 y w) (c : ZMod 5) {s : ℝ} (h1 : 0 < s * vol y (c + 1)) (h2 : 0 < s * vol y (c + 2))
    (h3 : 0 < s * vol y (c + 3)) : False := by
  have r := vol_rel' y c (y (c + 4) - y c) w
  have a := fun j h h' => hy (c + 4) j h h'
  have n : ∀ c : ZMod 5, c + 4 + 1 = c ∧ (c + 1 ≠ c + 4 ∧ c + 1 ≠ c) ∧ (c + 2 ≠ c + 4 ∧ c + 2 ≠ c) ∧ (c + 3 ≠ c + 4 ∧ c + 3 ≠ c) := by decide
  obtain ⟨n0, n1, n2, n3⟩ := n c
  rw [n0] at a
  have e : ∀ j, det3 (y (c + 4) - y c) (y j - y c) w = -det3 (y c - y (c + 4)) (y j - y (c + 4)) w := fun j => by
    simp only [det3, PiLp.sub_apply]; ring
  have z : det3 (y (c + 4) - y c) (y (c + 4) - y c) w = 0 := by simp only [det3]; ring
  rw [e (c + 1), e (c + 2), e (c + 3), z] at r
  have p1 := mul_pos h1 (a _ n1.1 n1.2)
  have p2 := mul_pos h2 (a _ n2.1 n2.2)
  have p3 := mul_pos h3 (a _ n3.1 n3.2)
  have := congrArg (s * ·) r
  simp only [mul_zero] at this
  linarith

theorem not_two_one {y : ZMod 5 → ℝ³} {w : ℝ³} (hy : Convex5 y w) (c : ZMod 5) {s : ℝ} (h1 : 0 < s * vol y (c + 1)) (h2 : 0 < s * vol y (c + 2))
    (h4 : s * vol y (c + 4) < 0) : False := by
  have r := vol_rel' y c (y (c + 3) - y c) w
  have n : ∀ c : ZMod 5, c + 2 + 1 = c + 3 ∧ c + 3 + 1 = c + 4 ∧ (c + 3 ≠ c ∧ c + 3 ≠ c + 1) ∧ (c ≠ c + 2 ∧ c ≠ c + 3) ∧ (c ≠ c + 3 ∧ c ≠ c + 4) := by decide
  obtain ⟨m1, m2, n1, n2, n3⟩ := n c
  have a1 := hy c (c + 3) n1.1 n1.2
  have a2 := hy (c + 2) c n2.1 (by rw [m1]; exact n2.2)
  have a3 := hy (c + 3) c n3.1 (by rw [m2]; exact n3.2)
  rw [m1] at a2
  rw [m2] at a3
  rw [← cyc] at a2 a3
  have e1 : det3 (y (c + 3) - y c) (y (c + 1) - y c) w = -det3 (y (c + 1) - y c) (y (c + 3) - y c) w := by simp only [det3]; ring
  have e2 : det3 (y (c + 3) - y c) (y (c + 2) - y c) w = -det3 (y (c + 2) - y c) (y (c + 3) - y c) w := by simp only [det3]; ring
  have z : det3 (y (c + 3) - y c) (y (c + 3) - y c) w = 0 := by simp only [det3]; ring
  rw [e1, e2, z] at r
  have p1 := mul_pos h1 a1
  have p2 := mul_pos h2 a2
  have p3 := mul_neg_of_neg_of_pos h4 a3
  have := congrArg (s * ·) r
  simp only [mul_zero] at this
  linarith

/-- The signs of the slopes around a pentagon. -/
theorem slopes : ∀ b : ZMod 5 → Bool, (∃ v, ∀ i, b i = v) ∨ (∃ c v, b c = v ∧ b (c + 1) = v ∧ b (c + 2) = v ∧ b (c + 3) = v) ∨
    (∃ c v, b c = v ∧ b (c + 1) = v ∧ b (c + 2) = v ∧ b (c + 3) = !v ∧ b (c + 4) = !v) ∨
    ∃ i j, (j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1) ∧ b (i - 1) = true ∧ b i = false ∧ b (j - 1) = true ∧ b j = false := by decide +kernel

theorem exists_good {y : ZMod 5 → ℝ³} {w : ℝ³} (hy : Convex5 y w) (h : UnimodalOutline y w) (hd : ∀ i, ⟪y (i + 1) - y i, w⟫ ≠ 0) : ∃ i, Good y i w := by
  by_contra hc
  push Not at hc
  have q : ∀ i : ZMod 5, i + 1 + 4 = i := by decide
  have up : ∀ i, 0 < ⟪y (i + 1) - y i, w⟫ → 0 < ⟪y (i + 1 + 1) - y (i + 1), w⟫ → 0 < -1 * vol y (i + 1) := by
    intro i a b
    by_contra hn
    exact hc (i + 1) (.inl ⟨b, by rwa [q], by linarith⟩)
  have down : ∀ i, ⟪y (i + 1) - y i, w⟫ < 0 → ⟪y (i + 1 + 1) - y (i + 1), w⟫ < 0 → 0 < 1 * vol y (i + 1) := by
    intro i a b
    by_contra hn
    exact hc (i + 1) (.inr ⟨b, by rwa [q], by linarith⟩)
  let b : ZMod 5 → Bool := fun i => decide (0 < ⟪y (i + 1) - y i, w⟫)
  have bt : ∀ i, b i = true → 0 < ⟪y (i + 1) - y i, w⟫ := fun i h => of_decide_eq_true h
  have bf : ∀ i, b i = false → ⟪y (i + 1) - y i, w⟫ < 0 := fun i h => lt_of_le_of_ne (not_lt.1 (of_decide_eq_false h)) (hd i)
  have n : ∀ c : ZMod 5, c + 1 + 1 = c + 2 ∧ c + 2 + 1 = c + 3 ∧ c + 3 + 1 = c + 4 := by decide
  rcases slopes b with ⟨v, hv⟩ | ⟨c, v, h0, h1, h2, h3⟩ | ⟨c, v, h0, h1, h2, h3, h4⟩ | ⟨i, j, hij, h1, h2, h3, h4⟩
  · have s : ⟪y (0 + 1) - y 0, w⟫ + ⟪y (1 + 1) - y 1, w⟫ + ⟪y (2 + 1) - y 2, w⟫ + ⟪y (3 + 1) - y 3, w⟫ + ⟪y (4 + 1) - y 4, w⟫ = 0 := by
      simp only [show (0 : ZMod 5) + 1 = 1 by decide, show (1 : ZMod 5) + 1 = 2 by decide, show (2 : ZMod 5) + 1 = 3 by decide,
        show (3 : ZMod 5) + 1 = 4 by decide, show (4 : ZMod 5) + 1 = 0 by decide, inner_sub_left]; ring
    cases v
    · linarith [bf 0 (hv 0), bf 1 (hv 1), bf 2 (hv 2), bf 3 (hv 3), bf 4 (hv 4)]
    · linarith [bt 0 (hv 0), bt 1 (hv 1), bt 2 (hv 2), bt 3 (hv 3), bt 4 (hv 4)]
  · obtain ⟨n1, n2, n3⟩ := n c
    cases v
    · have a1 := down c (bf _ h0) (bf _ h1)
      have a2 := down (c + 1) (bf _ h1) (by rw [n1]; exact bf _ h2)
      have a3 := down (c + 2) (bf _ h2) (by rw [n2]; exact bf _ h3)
      rw [n1] at a2; rw [n2] at a3
      exact not_three hy c a1 a2 a3
    · have a1 := up c (bt _ h0) (bt _ h1)
      have a2 := up (c + 1) (bt _ h1) (by rw [n1]; exact bt _ h2)
      have a3 := up (c + 2) (bt _ h2) (by rw [n2]; exact bt _ h3)
      rw [n1] at a2; rw [n2] at a3
      exact not_three hy c a1 a2 a3
  · obtain ⟨n1, n2, n3⟩ := n c
    cases v
    · have a1 := down c (bf _ h0) (bf _ h1)
      have a2 := down (c + 1) (bf _ h1) (by rw [n1]; exact bf _ h2)
      have a3 := up (c + 3) (bt _ h3) (by rw [n3]; exact bt _ h4)
      rw [n1] at a2; rw [n3] at a3
      exact not_two_one hy c a1 a2 (by linarith)
    · have a1 := up c (bt _ h0) (bt _ h1)
      have a2 := up (c + 1) (bt _ h1) (by rw [n1]; exact bt _ h2)
      have a3 := down (c + 3) (bf _ h3) (by rw [n3]; exact bf _ h4)
      rw [n1] at a2; rw [n3] at a3
      exact not_two_one hy c a1 a2 (by linarith)
  · have a1 := bt _ h1
    have a2 := bf _ h2
    have a3 := bt _ h3
    have a4 := bf _ h4
    rw [sub_add_cancel] at a1 a3
    rw [inner_sub_left] at a1 a2 a3 a4
    exact h i j hij.1 hij.2.1 hij.2.2 (by linarith) (by linarith) (by linarith) (by linarith)

/-- Two inequalities for a pentagon. -/
theorem two5 {y : ZMod 5 → ℝ³} {u : ℝ³} (hy : Convex5 y u) (h : UnimodalOutline y u) (hd : ∀ i, ⟪y (i + 1) - y i, u⟫ ≠ 0) :
    ∃ b c : ℝ³, 0 < ⟪b, u⟫ ∧ 0 < ⟪c, u⟫ ∧ ∀ w, Convex5 y w → 0 < ⟪b, w⟫ → 0 < ⟪c, w⟫ → UnimodalOutline y w := by
  obtain ⟨i, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := exists_good hy h hd
  · exact ⟨_, _, h1, h2, fun w hw a b => suffices5 hw i (.inl ⟨a, b, h3⟩)⟩
  · refine ⟨-(y (i + 1) - y i), -(y i - y (i + 4)), by rw [inner_neg_left]; linarith, by rw [inner_neg_left]; linarith, fun w hw a b => ?_⟩
    rw [inner_neg_left] at a b
    exact suffices5 hw i (.inr ⟨by linarith, by linarith, h3⟩)

/-! ### The theorem -/

theorem _root_.MinimalityExtra.unimodalOutlineReachesAFacePlane : UnimodalOutlineReachesAFacePlane := by
  classical
  intro V u k r F G hk3 hk5 hr he hV outline unimodalOutline hu h1
  have : NeZero k := ⟨by omega⟩
  have cast : ∀ m : ℕ, 0 < m → m < k → (m : ZMod k) ≠ 0 := fun m h0 h1 h => by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd h0 h) (by omega)
  have c1 : (1 : ZMod k) ≠ 0 := by exact_mod_cast cast 1 (by omega) (by omega)
  have c2 : (2 : ZMod k) ≠ 0 := by exact_mod_cast cast 2 (by omega) (by omega)
  have off : ∀ i j, j ≠ i → j ≠ i + 1 → ¬ (⟪F i, r j - r i⟫ = 0 ∧ ⟪G i, r j - r i⟫ = 0) := fun i j a b h => by
    rcases (hV i _ (he j).1).2.2 h.1 h.2 with h | h
    exacts [a (hr h), b (hr h)]
  -- a small change makes all heights different
  let M : Finset ℝ³ := (univ.image F ∪ univ.image fun i => -G i) ∪ univ.image fun p : ZMod k × ZMod k => r p.1 - r p.2
  obtain ⟨u₁, m1, m2⟩ := Minimality.EdgeShadow.exists_generic_view M u 0
  have mF : ∀ i, F i ∈ M := fun i => mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  have mG : ∀ i, -G i ∈ M := fun i => mem_union_left _ (mem_union_right _ (mem_image.2 ⟨i, mem_univ _, rfl⟩))
  have mr : ∀ i j, r i - r j ∈ M := fun i j => mem_union_right _ (mem_image.2 ⟨(i, j), mem_univ _, rfl⟩)
  have out₁ : outline u₁ := fun i => by
    refine ⟨m1 _ (mF i) (.inl (hu i).1), ?_⟩
    have := m1 _ (mG i) (.inl (by rw [inner_neg_left]; linarith [(hu i).2]))
    rw [inner_neg_left] at this; linarith
  have back : ∀ i j, ⟪r i, u₁⟫ ≤ ⟪r j, u₁⟫ → ⟪r i, u⟫ ≤ ⟪r j, u⟫ := fun i j h => by
    by_contra hc
    have := m1 _ (mr i j) (.inl (by rw [inner_sub_left]; linarith))
    rw [inner_sub_left] at this; linarith
  have unimodal₁ : UnimodalOutline r u₁ := fun i j a b c p1 p2 p3 p4 => h1 i j a b c (back _ _ p1) (back _ _ p2) (back _ _ p3) (back _ _ p4)
  have ne₁ : ∀ i, ⟪r (i + 1) - r i, u₁⟫ ≠ 0 := fun i => m2 _ (mr _ _) (sub_ne_zero.2 (hr.ne (by simpa using c1)))
  have area : ∀ w, outline w → ∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (r (i + 1) - r i) (r j - r i) w := fun w hw i j a b =>
    area_pos (he i).2.1 (he i).2.2.1 (he i).2.2.2 (hV i _ (he j).1).1 (hV i _ (he j).1).2.1 (off i j a b) (hw i).1 (hw i).2
  obtain ⟨b, c, hb, hc, suff⟩ : ∃ b c : ℝ³, 0 < ⟪b, u₁⟫ ∧ 0 < ⟪c, u₁⟫ ∧ ∀ w, outline w → 0 < ⟪b, w⟫ → 0 < ⟪c, w⟫ → UnimodalOutline r w := by
    obtain rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 := by omega
    · have : 0 < ⟪u₁, u₁⟫ := by
        rw [real_inner_self_pos]; rintro h; have := (out₁ 0).1; rw [h, inner_zero_right] at this; exact lt_irrefl _ this
      exact ⟨u₁, u₁, this, this, fun w _ _ _ => unimodalOutline3 r w⟩
    · obtain ⟨b, c, hb, hc, h⟩ := two4 unimodal₁
      exact ⟨b, c, hb, hc, fun w _ => h w⟩
    · obtain ⟨b, c, hb, hc, h⟩ := two5 (area u₁ out₁) unimodal₁ ne₁
      exact ⟨b, c, hb, hc, fun w hw => h w (area w hw)⟩
  have span : ∀ z, (∀ j : ZMod k ⊕ ZMod k, ⟪Sum.elim F (fun i => -G i) j, z⟫ = 0) → z = 0 := by
    intro z hz
    have zF : ∀ i, ⟪F i, z⟫ = 0 := fun i => hz (.inl i)
    have zG : ∀ i, ⟪G i, z⟫ = 0 := fun i => by
      have : ⟪-G i, z⟫ = 0 := hz (.inr i)
      rwa [inner_neg_left, neg_eq_zero] at this
    have e2 : (0 : ZMod k) + 1 + 1 = 2 := by rw [zero_add, one_add_one_eq_two]
    refine no_line (F := F 0) (G := G 0) (e' := r (0 + 1 + 1) - r (0 + 1)) (fun h => off 0 2 c2 ?_ ?_) (he (0 + 1)).2.1 (he (0 + 1)).2.2.1 (he (0 + 1)).2.2.2
      (zF _) (zG _) (zF _) (zG _)
    · rw [zero_add]; intro h; exact c1 (by linear_combination h)
    · rw [e2] at h
      rw [show r 2 - r 0 = (r 2 - r (0 + 1)) + (r (0 + 1) - r 0) by abel, inner_add_right, inner_add_right, h.1, h.2, (he 0).2.1, (he 0).2.2.1]
      simp
  obtain ⟨u₀, h0, ⟨j, hj⟩, ge, seg⟩ := exit (n := Sum.elim F fun i => -G i) (u := u₁) span
    (by rintro (i | i)
        · exact (out₁ i).1
        · change 0 < ⟪-G i, u₁⟫; rw [inner_neg_left]; linarith [(out₁ i).2]) hb hc
  have sG : ∀ i (z : ℝ³), ⟪Sum.elim F (fun i => -G i) (.inr i), z⟫ = -⟪G i, z⟫ := fun i z => inner_neg_left _ _
  refine ⟨u₀, u₁, h0, ?_, fun i => ⟨ge (.inl i), ?_⟩, fun t t0 t1 => ?_⟩
  · rcases j with i | i
    · exact ⟨i, .inl hj⟩
    · exact ⟨i, .inr (by rw [sG] at hj; linarith)⟩
  · have := ge (.inr i); rw [sG] at this; linarith
  · obtain ⟨s1, s2, s3⟩ := seg t t0 t1
    have o : outline (u₀ + t • (u₁ - u₀)) := fun i => ⟨s1 (.inl i), by have := s1 (.inr i); rw [sG] at this; linarith⟩
    exact ⟨o, suff _ o s2 s3⟩

end MinimalityExtra.FacePlane
