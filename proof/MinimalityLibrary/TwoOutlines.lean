module

public import Minimality.RimCellClosed
public import MinimalityLibrary.OneMoreCorner

/-!
# Two outlines at a view in the plane of a quadrilateral face

Look along a line in the plane of a quadrilateral face `A p B q`. The face is seen as a segment. Suppose that its ends are the opposite corners `A`
and `B`. Then `p` and `q` are hidden in the middle, one in front of the segment and one behind it. If we tilt the view a little, so that the face
becomes visible or hidden, one of them comes out and becomes a corner of the outline between `A` and `B`. Which one it is depends on the side to
which we tilt. So this one view gives two outlines, and we can take the better one.

If the heights along an outline have one peak, there is an inward motion. The *height* of a vertex is its coordinate in the direction of the view.
When does one of the two outlines have one peak? The diagonals `AB` and `pq` of the face cross. So `p` and `q` are not both as high as the
higher one of `A` and `B`, and not both as low as the lower one. This gives the exact answer (`robUni_addCorner_or_iff`): The outline before the tilt
has to have one peak, and one of these has to be true:
* The height of `p` or of `q` is strictly between those of `A` and `B`.
* All other corners of the outline are higher than the lower one of `A` and `B`. Then the lower one of `p` and `q` can be the only valley.
* All other corners are lower than the higher one of `A` and `B`. Then the higher one of `p` and `q` can be the only peak.

The bad case is an outline that goes up (or down) before `A`, from `A` to `B`, and after `B`, with one of `p`, `q` below both and the other one above
both. `both_have_two_peaks` is an example. If some of these heights are equal, a small change of the view in the plane of the face can still help.

* `hasInwardMotion_of_quad_edgeOn`: If one of the three conditions is true, there is an inward motion.
* `hasInwardMotion_of_triangle_quad_edgeOn`: If the outline before the tilt is a triangle, there is always an inward motion. There is no
  condition on the heights, because there is only one other corner. The examples at the end show how to use this for a given type.

When to use this: for a solid with a quadrilateral face, at views along lines in the plane of this face. The hypotheses about the faces can be
decided for each type. Some other faces may be seen as segments too, if a tilt `d` in the plane of the quadrilateral makes them visible or hidden.
For example, `u` may be parallel to a side of the quadrilateral or to the plane of another face. If the ends of the segment are neighbors in the
quadrilateral, the lemma is not needed: A tilt to one side gives the outline without the two other corners, and the outline with both of
them has at least as many peaks. Then use `Minimality.H21.hasInwardMotion_of_closedCell`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21

namespace MinimalityLibrary

namespace TwoOutlines

open OneMoreCorner

/-! ### The quadrilateral face -/

variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

/-- In the list `S` of the faces of a solid, `a`, `b`, `c`, `d` are corners of the face `t`, in this order around it. For each side there is another
face that contains this side, but not the two other corners. For a given list this can be decided. -/
def QuadFace (S : Fin m → Finset (Fin n)) (t : Fin m) (a b c d : Fin n) : Prop :=
  (a ∈ S t ∧ b ∈ S t ∧ c ∈ S t ∧ d ∈ S t) ∧ (∃ j, j ∉ S t) ∧ (∃ s, a ∈ S s ∧ b ∈ S s ∧ c ∉ S s ∧ d ∉ S s) ∧
    (∃ s, b ∈ S s ∧ c ∈ S s ∧ d ∉ S s ∧ a ∉ S s) ∧ (∃ s, c ∈ S s ∧ d ∈ S s ∧ a ∉ S s ∧ b ∉ S s) ∧ ∃ s, d ∈ S s ∧ a ∈ S s ∧ b ∉ S s ∧ c ∉ S s

instance (S : Fin m → Finset (Fin n)) (t : Fin m) (a b c d : Fin n) : Decidable (QuadFace S t a b c d) := by
  unfold QuadFace; infer_instance

/-- A face that doesn't contain all vertices has a normal. -/
theorem normal_ne_zero (F : S0xFac m S x) {t : Fin m} {i j : Fin n} (hj : j ∉ S t) (hi : i ∈ S t) : F.N t ≠ 0 := fun h0 => by
  have := F.inner_sub t j i
  rw [h0, inner_zero_left, F.zero _ _ hi, sub_zero] at this
  exact (F.neg _ _ hj).ne this.symm

/-- **The diagonals of the face cross.** The coordinates of `B - A` along the sides `P - A` and `Q - A` are positive, because of the faces at
these two sides. The sum of the coordinates is larger than 1, because of the face at the side `PB`. -/
theorem diagonals_cross (F : S0xFac m S x) {t : Fin m} {A P B Q : Fin n} (h : QuadFace S t A P B Q) :
    ∃ y ∈ openSegment ℝ (x A) (x B), y ∈ openSegment ℝ (x P) (x Q) := by
  obtain ⟨⟨t0, t1, t2, t3⟩, ⟨j, hj⟩, ⟨r, r0, r1, r2, r3⟩, ⟨s, s1, s2, s3, s0⟩, -, ⟨q, q3, q0, q1, q2⟩⟩ := h
  set a := F.f q (x B) / F.f q (x P)
  set b := F.f r (x B) / F.f r (x Q)
  have ha : 0 < a := div_pos_of_neg_of_neg (F.neg _ _ q2) (F.neg _ _ q1)
  have hb : 0 < b := div_pos_of_neg_of_neg (F.neg _ _ r2) (F.neg _ _ r3)
  have ea : a * F.f q (x P) = F.f q (x B) := div_mul_cancel₀ _ (F.neg _ _ q1).ne
  have eb : b * F.f r (x Q) = F.f r (x B) := div_mul_cancel₀ _ (F.neg _ _ r3).ne
  have ev : ∀ k, ⟪F.N k, (x B - x A) - a • (x P - x A) - b • (x Q - x A)⟫ =
      (F.f k (x B) - F.f k (x A)) - a * (F.f k (x P) - F.f k (x A)) - b * (F.f k (x Q) - F.f k (x A)) := fun k => by
    simp only [inner_sub_right (F.N k) (_ - _), inner_smul_right, F.inner_sub]
  -- the normals of the faces `t`, `r` and `q` are linearly independent
  have hN := normal_ne_zero F hj t0
  have hc : cross (F.N t) (F.N r) ≠ 0 := fun h0 => by
    have := F.inner_sub r Q A
    rw [eq_smul_of_cross_eq_zero hN h0, inner_smul_left, F.inner_sub, F.zero _ _ t3, F.zero _ _ t0, F.zero _ _ r0, sub_zero, mul_zero, sub_zero]
      at this
    exact (F.neg _ _ r3).ne this.symm
  obtain ⟨l, hl⟩ := h21_mul_cross hc (d := x P - x A) (by rw [F.inner_sub, F.zero _ _ t1, F.zero _ _ t0, sub_zero])
    (by rw [F.inner_sub, F.zero _ _ r1, F.zero _ _ r0, sub_zero])
  obtain ⟨l', hl'⟩ := h21_mul_cross hc (d := (x B - x A) - a • (x P - x A) - b • (x Q - x A))
    (by rw [ev, F.zero _ _ t0, F.zero _ _ t1, F.zero _ _ t2, F.zero _ _ t3]; ring)
    (by rw [ev, F.zero _ _ r0, F.zero _ _ r1]; linear_combination -eb)
  have hq : ⟪F.N q, cross (F.N t) (F.N r)⟫ ≠ 0 := fun h0 => by
    have := F.inner_sub q P A
    rw [hl, inner_smul_right, h0, mul_zero, F.zero _ _ q0, sub_zero] at this
    exact (F.neg _ _ q1).ne this.symm
  have hv : (x B - x A) - a • (x P - x A) - b • (x Q - x A) = 0 := by
    have := ev q
    rw [hl', inner_smul_right, F.zero _ _ q0, F.zero _ _ q3] at this
    rw [hl', (mul_eq_zero.1 (this.trans (by linear_combination -ea))).resolve_right hq, zero_smul]
  have hab : 1 < a + b := by
    have := ev s
    rw [hv, inner_zero_right, F.zero _ _ s1, F.zero _ _ s2] at this
    have h3 := mul_neg_of_pos_of_neg hb (F.neg _ _ s3)
    by_contra! hle
    have h0 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hle) (F.neg _ _ s0).le
    linarith only [this, h3, h0]
  have h0 : 0 < a + b := ha.trans (lt_add_of_pos_right a hb)
  refine ⟨(a + b)⁻¹ • (a • x P + b • x Q), ⟨1 - (a + b)⁻¹, (a + b)⁻¹, sub_pos.2 (inv_lt_one_of_one_lt₀ hab), inv_pos.2 h0, sub_add_cancel _ _, ?_⟩,
    (a + b)⁻¹ * a, (a + b)⁻¹ * b, mul_pos (inv_pos.2 h0) ha, mul_pos (inv_pos.2 h0) hb, by rw [← mul_add, inv_mul_cancel₀ h0.ne'], by module⟩
  have e := inv_mul_cancel₀ h0.ne'
  linear_combination (norm := module) (a + b)⁻¹ • hv - e • x A

/-- **A view in the plane of the face doesn't see it as one point.** So the four corners don't all have the same height, or the view is zero. -/
theorem eq_zero_of_level (F : S0xFac m S x) {t : Fin m} {A P B Q : Fin n} (h : QuadFace S t A P B Q) {u : ℝ³} (hu : ⟪F.N t, u⟫ = 0)
    (h02 : ⟪x A, u⟫ = ⟪x B, u⟫) (h13 : ⟪x P, u⟫ = ⟪x Q, u⟫) : u = 0 := by
  obtain ⟨⟨t0, t1, t2, t3⟩, ⟨j, hj⟩, ⟨r, r0, r1, r2, r3⟩, -, -, ⟨q, q3, q0, q1, q2⟩⟩ := h
  -- the two diagonals are not parallel
  have hd : cross (x B - x A) (x Q - x P) ≠ 0 := by
    intro h0
    have e : ∀ k, ⟪F.N k, x Q - x P⟫ = _ * ⟪F.N k, x B - x A⟫ := fun k => by
      rw [eq_smul_of_cross_eq_zero (fun h => ?_) h0, inner_smul_right]
      have := F.inner_sub r B A
      rw [h, inner_zero_right, F.zero _ _ r0, sub_zero] at this
      exact (F.neg _ _ r2).ne this.symm
    have er := e r
    have eq := e q
    rw [F.inner_sub, F.inner_sub, F.zero _ _ r0, F.zero _ _ r1, sub_zero, sub_zero] at er
    rw [F.inner_sub, F.inner_sub, F.zero _ _ q0, F.zero _ _ q3, sub_zero, zero_sub] at eq
    have hpos := pos_of_mul_neg_left (er ▸ F.neg _ _ r3) (F.neg _ _ r2).le
    exact (neg_pos.2 (F.neg _ _ q1)).not_gt (eq ▸ mul_neg_of_pos_of_neg hpos (F.neg _ _ q2))
  -- so a vector that is orthogonal to both is a multiple of the normal, and `u` is orthogonal to the normal
  obtain ⟨a, ha⟩ := h21_mul_cross hd (d := F.N t) (by rw [real_inner_comm, F.inner_sub, F.zero _ _ t2, F.zero _ _ t0, sub_zero])
    (by rw [real_inner_comm, F.inner_sub, F.zero _ _ t3, F.zero _ _ t1, sub_zero])
  obtain ⟨b, hb⟩ := h21_mul_cross hd (d := u) (by rw [inner_sub_left, h02, sub_self]) (by rw [inner_sub_left, h13, sub_self])
  have ha0 : a ≠ 0 := fun h => normal_ne_zero F hj t0 (by rw [ha, h, zero_smul])
  rw [ha, hb, inner_smul_left, inner_smul_right] at hu
  rw [hb, ((mul_eq_zero.1 ((mul_eq_zero.1 hu).resolve_left ha0)).resolve_right (inner_self_ne_zero.2 hd)), zero_smul]

/-! ### The two outlines -/

/-- **A small tilt.** At the view `u` the faces in `U` are visible and those in `D` are hidden. Some of them may be seen as segments, but then the
direction `d` of the tilt decides. So for a small step in this direction, all are strictly visible or hidden. -/
theorem exists_tilt (F : S0xFac m S x) {U D : Finset (Fin m)} {u d : ℝ³}
    (hU : ∀ s ∈ U, 0 < ⟪F.N s, u⟫ ∨ ⟪F.N s, u⟫ = 0 ∧ 0 < ⟪F.N s, d⟫) (hD : ∀ s ∈ D, ⟪F.N s, u⟫ < 0 ∨ ⟪F.N s, u⟫ = 0 ∧ ⟪F.N s, d⟫ < 0) :
    ∃ ε : ℝ, 0 < ε ∧ CellAt F U D (u + ε • d) := by
  have e : ∀ s (ε : ℝ), ⟪F.N s, u + ε • d⟫ = ⟪F.N s, u⟫ + ε * ⟪F.N s, d⟫ := fun s ε => by rw [inner_add_right, inner_smul_right]
  have h1 := (Filter.eventually_all_finset U).2 fun s hs => eventually_pos_affine (hU s hs)
  have h2 := (Filter.eventually_all_finset D).2 fun s hs =>
    eventually_pos_affine (A := -⟪F.N s, u⟫) (B := -⟪F.N s, d⟫) ((hD s hs).imp neg_pos.2 (And.imp neg_eq_zero.2 neg_pos.2))
  obtain ⟨ε, h1, h2, h0⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  exact ⟨ε, h0, fun s hs => by rw [e]; exact h1 s hs, fun s hs => by rw [e]; linarith only [h2 s hs]⟩

/-- **Two outlines at one view.** The outline at the view `u` is `r 0, …, r (-1)`. The face `t` is seen as the segment between its opposite corners
`B = r 0` and `A = r (-1)`, and `p` and `q` are its other corners. If a tilt makes this face visible, the outline is `r 0, …, r (-1), p`. If a tilt
hides it, the outline is `r 0, …, r (-1), q`. The faces in `U` are visible and those in `D` are hidden, or this is so after a small tilt in the
direction `d`, which is in the plane of `t`. Suppose that the outline `r` has one peak, and one of these is true for the heights `z`:
* `p` or `q` is strictly between `A` and `B`,
* all other corners are higher than the lower one of `A` and `B`,
* all other corners are lower than the higher one of `A` and `B`.

Then there is an inward motion. -/
theorem hasInwardMotion_of_quad_edgeOn (F : S0xFac m S x) (hx : Function.Injective x) {k : ℕ} (hk : 2 ≤ k) {r : ZMod (k + 1) → Fin n} {p q : Fin n}
    {t : Fin m} {U D : Finset (Fin m)} (hQ : QuadFace S t (r 0) p (r (-1)) q)
    (ip : Function.Injective (addCorner r p)) (iq : Function.Injective (addCorner r q)) (cp : S0xCycUD S (addCorner r p) (insert t U) D)
    (cq : S0xCycUD S (addCorner r q) U (insert t D)) {u d : ℝ³} (hu : ⟪F.N t, u⟫ = 0) (hd : ⟪F.N t, d⟫ = 0)
    (hU : ∀ s ∈ U, 0 < ⟪F.N s, u⟫ ∨ ⟪F.N s, u⟫ = 0 ∧ 0 < ⟪F.N s, d⟫) (hD : ∀ s ∈ D, ⟪F.N s, u⟫ < 0 ∨ ⟪F.N s, u⟫ = 0 ∧ ⟪F.N s, d⟫ < 0)
    {z : Fin n → ℝ} (hz : ∀ i, z i = ⟪x i, u⟫) (h1 : RobUni (fun i => z (r i)))
    (h : (∃ y ∈ ({z p, z q} : Set ℝ), min (z (r 0)) (z (r (-1))) < y ∧ y < max (z (r 0)) (z (r (-1)))) ∨
      (∀ i, i ≠ 0 → i ≠ -1 → min (z (r 0)) (z (r (-1))) < z (r i)) ∨
      ∀ i, i ≠ 0 → i ≠ -1 → z (r i) < max (z (r 0)) (z (r (-1)))) : HasInwardMotion (univ.image x) := by
  obtain rfl : z = fun i => ⟪x i, u⟫ := funext hz
  -- the heights of the two diagonals
  have hX : ∃ y ∈ openSegment ℝ ⟪x (r 0), u⟫ ⟪x (r (-1)), u⟫, y ∈ openSegment ℝ ⟪x p, u⟫ ⟪x q, u⟫ := by
    have height : ∀ {a b y : ℝ³}, y ∈ openSegment ℝ a b → ⟪y, u⟫ ∈ openSegment ℝ ⟪a, u⟫ ⟪b, u⟫ := by
      rintro a b _ ⟨s, s', hs, hs', e, rfl⟩
      exact ⟨s, s', hs, hs', e, by rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, smul_eq_mul, smul_eq_mul]⟩
    obtain ⟨y, h1, h2⟩ := diagonals_cross F hQ
    exact ⟨_, height h1, height h2⟩
  have hne : ⟪x (r 0), u⟫ ≠ ⟪x (r (-1)), u⟫ ∨ ⟪x p, u⟫ ≠ ⟪x q, u⟫ := by
    by_contra! hl
    obtain rfl := eq_zero_of_level F hQ hu hl.1 hl.2
    have v1 : (1 : ZMod (k + 1)).val = 1 := ZMod.val_one'' (by omega)
    have h01 : (1 : ZMod (k + 1)) ≠ 0 := fun e => by rw [e, ZMod.val_zero] at v1; exact absurd v1 (by decide)
    have hkl : (1 : ZMod (k + 1)) ≠ -1 := fun e => by rw [e, ZMod.val_neg_one] at v1; omega
    simp only [inner_zero_right] at h
    rcases h with ⟨y, -, h1, h2⟩ | h | h
    exacts [(h1.trans h2).ne (by simp), (h 1 h01 hkl).ne (by simp), (h 1 h01 hkl).ne (by simp)]
  -- the tilt makes `t` visible or hidden
  obtain ⟨ε, -, hv⟩ := exists_tilt F hU hD
  set v := u + ε • d
  have htv : ⟪F.N t, v⟫ = 0 := by rw [inner_add_right, inner_smul_right, hu, hd, mul_zero, add_zero]
  obtain ⟨j, hj⟩ := hQ.2.1
  have hN : 0 < ⟪F.N t, F.N t⟫ := real_inner_self_pos.2 (normal_ne_zero F hj hQ.1.1)
  have weakU : ∀ s ∈ U, 0 ≤ ⟪F.N s, u⟫ := fun s hs => (hU s hs).elim le_of_lt fun h => h.1.ge
  have weakD : ∀ s ∈ D, ⟪F.N s, u⟫ ≤ 0 := fun s hs => (hD s hs).elim le_of_lt fun h => h.1.le
  rcases (robUni_addCorner_or_iff hX hne).2 ⟨h1, h⟩ with h | h
  · obtain ⟨δ, -, hc⟩ := exists_tilt F (U := insert t U) (D := D) (u := v) (d := F.N t)
      (forall_mem_insert _ _ _ |>.2 ⟨Or.inr ⟨htv, hN⟩, fun s hs => Or.inl (hv.1 s hs)⟩) fun s hs => Or.inl (hv.2 s hs)
    exact hasInwardMotion_of_closedCell (by omega) F hx ip cp hc ⟨forall_mem_insert _ _ _ |>.2 ⟨hu.ge, weakU⟩, weakD⟩
      (comp_addCorner (fun j => ⟪x j, u⟫) r p ▸ h)
  · obtain ⟨δ, -, hc⟩ := exists_tilt F (U := U) (D := insert t D) (u := v) (d := -F.N t) (fun s hs => Or.inl (hv.1 s hs))
      (forall_mem_insert _ _ _ |>.2 ⟨Or.inr ⟨htv, by rw [inner_neg_right]; exact neg_neg_of_pos hN⟩, fun s hs => Or.inl (hv.2 s hs)⟩)
    exact hasInwardMotion_of_closedCell (by omega) F hx iq cq hc ⟨weakU, forall_mem_insert _ _ _ |>.2 ⟨hu.le, weakD⟩⟩
      (comp_addCorner (fun j => ⟪x j, u⟫) r q ▸ h)

/-- **A triangle with a quadrilateral that is seen as one side.** In `hasInwardMotion_of_quad_edgeOn`, let the outline at the view `u` be the triangle
`B C A`. Then there is an inward motion, for all heights. The only other corner `C` is higher than the lower one of `A` and `B`, or lower than the
higher one, except if all three have the same height. In this case, turn the view a little toward the direction of `AB`. This direction is in the
plane of the face, so the face is still seen as a segment, and then `A` and `B` have different heights. -/
theorem hasInwardMotion_of_triangle_quad_edgeOn (F : S0xFac m S x) (hx : Function.Injective x) {A B C p q : Fin n} {t : Fin m} {U D : Finset (Fin m)}
    (hQ : QuadFace S t B p A q) (ip : Function.Injective (addCorner (k := 2) ![B, C, A] p))
    (iq : Function.Injective (addCorner (k := 2) ![B, C, A] q))
    (cp : S0xCycUD S (addCorner (k := 2) ![B, C, A] p) (insert t U) D) (cq : S0xCycUD S (addCorner (k := 2) ![B, C, A] q) U (insert t D))
    {u d : ℝ³} (hu : ⟪F.N t, u⟫ = 0) (hd : ⟪F.N t, d⟫ = 0) (hU : ∀ s ∈ U, 0 < ⟪F.N s, u⟫ ∨ ⟪F.N s, u⟫ = 0 ∧ 0 < ⟪F.N s, d⟫)
    (hD : ∀ s ∈ D, ⟪F.N s, u⟫ < 0 ∨ ⟪F.N s, u⟫ = 0 ∧ ⟪F.N s, d⟫ < 0) : HasInwardMotion (univ.image x) := by
  -- the theorem for a view at which `A` and `B` have different heights
  have good : ∀ w, ⟪F.N t, w⟫ = 0 → CellAt F U D w → ⟪x B, w⟫ ≠ ⟪x A, w⟫ → HasInwardMotion (univ.image x) := by
    intro w hw hc hne
    refine hasInwardMotion_of_quad_edgeOn F hx le_rfl (r := ![B, C, A]) (p := p) (q := q) hQ ip iq cp cq hw hd
      (fun s hs => Or.inl (hc.1 s hs)) (fun s hs => Or.inl (hc.2 s hs)) (fun _ => rfl) (fun _ b c d hb hbc hcd hd => by omega) (Or.inr ?_)
    have only : ∀ i : ZMod 3, i ≠ 0 → i ≠ -1 → i = 1 := by decide
    rcases lt_or_ge (min ⟪x B, w⟫ ⟪x A, w⟫) ⟪x C, w⟫ with h | h
    · exact Or.inl fun i h0 hl => by rw [only i h0 hl]; exact h
    · exact Or.inr fun i h0 hl => by rw [only i h0 hl]; exact h.trans_lt (min_lt_max.2 hne)
  obtain ⟨ε, -, hv⟩ := exists_tilt F hU hD
  set v := u + ε • d
  have htv : ⟪F.N t, v⟫ = 0 := by rw [inner_add_right, inner_smul_right, hu, hd, mul_zero, add_zero]
  by_cases hne : ⟪x B, v⟫ = ⟪x A, v⟫
  · obtain ⟨δ, h0, hw⟩ := exists_tilt F (d := x B - x A) (fun s hs => Or.inl (hv.1 s hs)) fun s hs => Or.inl (hv.2 s hs)
    refine good _ ?_ hw fun h => ?_
    · rw [inner_add_right, inner_smul_right, htv, F.inner_sub, F.zero t B hQ.1.1, F.zero t A hQ.1.2.2.1, sub_zero, mul_zero, add_zero]
    · have hAB : x B - x A ≠ 0 := sub_ne_zero.2 (hx.ne fun e => absurd (ip (a₁ := 0) (a₂ := 2) e) (by decide))
      rw [← sub_eq_zero, ← inner_sub_left, inner_add_right, inner_sub_left, hne, sub_self, zero_add, inner_smul_right] at h
      exact (mul_pos h0 (real_inner_self_pos.2 hAB)).ne' h
  · exact good v htv hv hne

/-! ### Examples for the solids with the faces 012, 016, 025, 0345, 046, 126, 235, 236, 346 (type 24) -/

section Examples

variable {x : Fin 7 → ℝ³} (F : S0xFac 9 ![{0, 1, 2}, {0, 1, 6}, {0, 2, 5}, {0, 3, 4, 5}, {0, 4, 6}, {1, 2, 6}, {2, 3, 5}, {2, 3, 6}, {3, 4, 6}] x)
  (hx : Function.Injective x) {u : ℝ³} (h3 : ⟪F.N 3, u⟫ = 0)
include hx h3

/-- The solid has an inward motion if there is a view in the plane of 0345 at which 025 and 235 are visible and the six other faces are hidden. The
shadow is the triangle 023. The two outlines after a tilt are 0234 and 0235. -/
example (hU : ∀ s ∈ ({2, 6} : Finset (Fin 9)), 0 < ⟪F.N s, u⟫) (hD : ∀ s ∈ ({0, 1, 4, 5, 7, 8} : Finset (Fin 9)), ⟪F.N s, u⟫ < 0) :
    HasInwardMotion (univ.image x) :=
  hasInwardMotion_of_triangle_quad_edgeOn F hx (B := 0) (C := 2) (A := 3) (p := 4) (q := 5) (t := 3) (d := 0) (by decide) (by decide) (by decide)
    (by decide) (by decide) h3 (inner_zero_right _) (fun s hs => Or.inl (hU s hs)) fun s hs => Or.inl (hD s hs)

/-- Another view in the plane of 0345. The shadow is the quadrilateral 5264, and the two outlines after a tilt are 52640 and 52643. If the outline 5264
has one peak, and 2 and 6 are both higher than 4, there is an inward motion. -/
example (hU : ∀ s ∈ ({6, 7, 8} : Finset (Fin 9)), 0 < ⟪F.N s, u⟫) (hD : ∀ s ∈ ({2, 4, 5} : Finset (Fin 9)), ⟪F.N s, u⟫ < 0)
    (h : RobUni (k := 4) fun i => ⟪x ((![5, 2, 6, 4] : Fin 4 → Fin 7) i), u⟫) (h2 : ⟪x 4, u⟫ < ⟪x 2, u⟫) (h6 : ⟪x 4, u⟫ < ⟪x 6, u⟫) :
    HasInwardMotion (univ.image x) := by
  refine hasInwardMotion_of_quad_edgeOn F hx (k := 3) (by decide) (r := ![5, 2, 6, 4]) (p := 0) (q := 3) (t := 3) (d := 0) (by decide) (by decide)
    (by decide) (by decide) (by decide) h3 (inner_zero_right _) (fun s hs => Or.inl (hU s hs)) (fun s hs => Or.inl (hD s hs)) (fun _ => rfl) h
    (Or.inr (Or.inl fun i h0 hl => (min_le_right _ _).trans_lt ?_))
  obtain rfl | rfl : i = 1 ∨ i = 2 := by revert i; decide
  exacts [h2, h6]

end Examples

end TwoOutlines

end MinimalityLibrary
