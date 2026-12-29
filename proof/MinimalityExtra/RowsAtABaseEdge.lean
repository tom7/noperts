module

public import MinimalityExtra
public import MinimalityExtra.AcuteBase
public import MinimalityExtra.BelowRightAngles
public import MinimalityExtra.HeightsAlongABaseEdge

/-!
# Rows at a base edge of a solid with coordinates below one

Proofs of `BaseEdgePiercingForCoordinatesBelowOne`, `TwoAnglesAtABaseEdgeForCoordinatesBelowOne` and
`TwoLinearRowsAtABaseEdgeForCoordinatesBelowOne`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Filter

namespace MinimalityExtra.BaseEdgeRows


open TipPiercing Below AcuteBase

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-! ## The two views along `t (x 1 - x 6) - (x 0 - x 6)` -/

/-- The values of the view and of its tilt. -/
private theorem view_val (s : ℝ) (y : ℝ³) : ⟪y, (x 0 - x 6) - s • (x 1 - x 6)⟫ = ⟪y, x 0 - x 6⟫ - s * ⟪y, x 1 - x 6⟫ := by
  rw [inner_sub_right, real_inner_smul_right]

/-- The quadrilateral `x 6`, `x 1`, `x 3`, `x 2`. -/
private theorem quad_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {s : ℝ} (s0 : 0 < s)
    (b : s < ⟪g 1, x 0 - x 6⟫) (φ : ⟪f 0, x 0 - x 6⟫ < 0) (n : s * ⟪g 2, x 1 - x 6⟫ < ⟪g 2, x 0 - x 6⟫)
    (PQ : ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0) (R : 0 < ⟪x 2 - x 6, (x 0 - x 6) - s • (x 1 - x 6)⟫) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := H.tip
  obtain ⟨⟨-, -, e21⟩, -⟩ := H.next
  have hx := H.injective
  have Q0 : 0 < ⟪x 1 - x 6, x 1 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  obtain ⟨u, hu⟩ : ∃ u : ℝ³, u = (x 0 - x 6) - s • (x 1 - x 6) := ⟨_, rfl⟩
  have val : ∀ y : ℝ³, ⟪y, u⟫ = ⟪y, x 0 - x 6⟫ - s * ⟪y, x 1 - x 6⟫ := fun y => by rw [hu, view_val]
  have t0 : ⟪t 0, u⟫ = -1 := by rw [val, H.nt0, a1]; ring
  have t1 : ⟪t 1, u⟫ = s := by rw [val, H.nt1, a3]; ring
  have t2 : ⟪t 2, u⟫ = 0 := by rw [val, a5, a6]; ring
  have t2v : ⟪t 2, -(x 2 - x 6)⟫ = 1 := by rw [inner_neg_right, H.nt2, neg_neg]
  have f0 : ⟪f 0, u⟫ < 0 := by
    have e : ⟪f 0, x 1 - x 6⟫ = 1 := H.nf0
    rw [val, e]; linarith
  have g1 : 0 < ⟪g 1, u⟫ := by rw [val, H.ng1]; linarith
  have g2 : 0 < ⟪g 2, u⟫ := by rw [val]; linarith
  have hu0 : u ≠ 0 := fun e => by rw [e, inner_zero_right] at t0; norm_num at t0
  obtain ⟨-, s13, s32, -, -, -, s61, s26⟩ := H.sides hD u (-(x 2 - x 6))
  have h1 := s61 (.inr ⟨t2, by rw [t2v]; exact one_pos⟩) (.inl (by rw [t0]; norm_num))
  have h2 := s13 (.inl g1) (.inl f0)
  have h3 := s32 (.inl g2) (.inl f0)
  have h4 := s26 (.inl (by rw [t1]; exact s0)) (.inl (by rw [t0]; norm_num))
  rw [← hu] at R
  have z : ⟪x 6 - x 6, u⟫ = 0 := by rw [sub_self, inner_zero_left]
  have Qv : ⟪x 1 - x 6, u⟫ < 0 := by
    rw [val, real_inner_comm]
    have := mul_pos s0 Q0
    linarith
  refine rim4 hx hu0 6 1 3 2 (List.nodup_ofFn.1 (by decide)) h1 h2 h3 h4 (fun _ k _ _ => ?_) (fun k _ _ _ => ?_)
  · rw [z] at k; linarith
  · rw [z] at k; linarith

/-- The pentagon `x 6`, `x 1`, `x 5`, `x 3`, `x 2`. -/
private theorem pent_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) {s : ℝ} (s0 : 0 < s) (s1 : s < 1)
    (b : ⟪g 1, x 0 - x 6⟫ < s) (φ : ⟪f 0, x 0 - x 6⟫ < 0) (n : s * ⟪g 2, x 1 - x 6⟫ < ⟪g 2, x 0 - x 6⟫) (m : s * ⟪h, x 1 - x 6⟫ < ⟪h, x 0 - x 6⟫)
    (PQ : ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0) (R : 0 < ⟪x 2 - x 6, (x 0 - x 6) - s • (x 1 - x 6)⟫)
    (X : ⟪x 2 - x 6, (x 0 - x 6) - s • (x 1 - x 6)⟫ < ⟪x 3 - x 6, (x 0 - x 6) - s • (x 1 - x 6)⟫) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := H.tip
  obtain ⟨⟨-, -, e21⟩, -⟩ := H.next
  have hx := H.injective
  have Q0 : 0 < ⟪x 1 - x 6, x 1 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  obtain ⟨u, hu⟩ : ∃ u : ℝ³, u = (x 0 - x 6) - s • (x 1 - x 6) := ⟨_, rfl⟩
  have val : ∀ y : ℝ³, ⟪y, u⟫ = ⟪y, x 0 - x 6⟫ - s * ⟪y, x 1 - x 6⟫ := fun y => by rw [hu, view_val]
  have t0 : ⟪t 0, u⟫ = -1 := by rw [val, H.nt0, a1]; ring
  have t1 : ⟪t 1, u⟫ = s := by rw [val, H.nt1, a3]; ring
  have t2 : ⟪t 2, u⟫ = 0 := by rw [val, a5, a6]; ring
  have t2v : ⟪t 2, -(x 2 - x 6)⟫ = 1 := by rw [inner_neg_right, H.nt2, neg_neg]
  have f0 : ⟪f 0, u⟫ < 0 := by
    have e : ⟪f 0, x 1 - x 6⟫ = 1 := H.nf0
    rw [val, e]; linarith
  have f2 : 0 < ⟪f 2, u⟫ := by rw [val, H.nf2, e21]; linarith
  have g1 : ⟪g 1, u⟫ < 0 := by rw [val, H.ng1]; linarith
  have g2 : 0 < ⟪g 2, u⟫ := by rw [val]; linarith
  have hv : 0 < ⟪h, u⟫ := by rw [val]; linarith
  have hu0 : u ≠ 0 := fun e => by rw [e, inner_zero_right] at t0; norm_num at t0
  obtain ⟨-, -, s32, -, -, -, s61, s26⟩ := H.sides hD u (-(x 2 - x 6))
  obtain ⟨s15, s53, -⟩ := H.top_sides hD hh u (-(x 2 - x 6))
  have h1 := s61 (.inr ⟨t2, by rw [t2v]; exact one_pos⟩) (.inl (by rw [t0]; norm_num))
  have h2 := s15 (.inl f2) (.inl g1)
  have h3 := s53 (.inl hv) (.inl g1)
  have h4 := s32 (.inl g2) (.inl f0)
  have h5 := s26 (.inl (by rw [t1]; exact s0)) (.inl (by rw [t0]; norm_num))
  rw [← hu] at R X
  have z : ⟪x 6 - x 6, u⟫ = 0 := by rw [sub_self, inner_zero_left]
  have Qv : ⟪x 1 - x 6, u⟫ < 0 := by
    rw [val, real_inner_comm]
    have := mul_pos s0 Q0
    linarith
  refine rim5 hx hu0 3 2 6 1 5 (List.nodup_ofFn.1 (by decide)) h4 h5 h1 h2 h3 X ?_ ?_
  · rw [z]; exact R
  · rw [z]; exact Qv

/-! ## Either orientation -/

private theorem neg_sub' (i : Fin 7) : -x i - -x 6 = -(x i - x 6) := TipPiercing.neg_sub' i

private theorem quad (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {s : ℝ} (s0 : 0 < s)
    (b : s < ⟪g 1, x 0 - x 6⟫) (φ : ⟪f 0, x 0 - x 6⟫ < 0) (n : s * ⟪g 2, x 1 - x 6⟫ < ⟪g 2, x 0 - x 6⟫)
    (PQ : ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0) : ⟪x 2 - x 6, (x 0 - x 6) - s • (x 1 - x 6)⟫ ≤ 0 := by
  by_contra! R
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  swap
  · exact hN (quad_aux H hD s0 b φ n PQ R)
  have e : -(x 0 - x 6) - s • -(x 1 - x 6) = -((x 0 - x 6) - s • (x 1 - x 6)) := by module
  refine hN (of_neg (quad_aux H.neg (by simp only [neg_sub', det_neg]; linarith) s0 ?_ ?_ ?_ ?_ ?_))
  all_goals simp only [neg_sub', e, inner_neg_neg]
  exacts [b, φ, n, PQ, R]

private theorem pent (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {s : ℝ} (s0 : 0 < s) (s1 : s < 1)
    (b : ⟪g 1, x 0 - x 6⟫ < s) (φ : ⟪f 0, x 0 - x 6⟫ < 0) (n : s * ⟪g 2, x 1 - x 6⟫ < ⟪g 2, x 0 - x 6⟫) (m : s * ⟪h, x 1 - x 6⟫ < ⟪h, x 0 - x 6⟫)
    (PQ : ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0) (R : 0 < ⟪x 2 - x 6, (x 0 - x 6) - s • (x 1 - x 6)⟫) :
    ⟪x 3 - x 6, (x 0 - x 6) - s • (x 1 - x 6)⟫ ≤ ⟪x 2 - x 6, (x 0 - x 6) - s • (x 1 - x 6)⟫ := by
  by_contra! X
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  swap
  · exact hN (pent_aux H hD hh s0 s1 b φ n m PQ R X)
  have e : -(x 0 - x 6) - s • -(x 1 - x 6) = -((x 0 - x 6) - s • (x 1 - x 6)) := by module
  refine hN (of_neg (pent_aux H.neg (by simp only [neg_sub', det_neg]; linarith) (neg_normal hh) s0 s1 ?_ ?_ ?_ ?_ ?_ ?_ ?_))
  all_goals simp only [neg_sub', e, inner_neg_neg]
  exacts [b, φ, n, m, PQ, R, X]

/-! ## The angles, in the order `0`, `1`, `2` -/

/-- The height of the face `x 3`, `x 4`, `x 5` at `x 0` is positive. -/
private theorem top_pos (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (B : ∀ i l, i ≠ l → q i l < 1)
    (m : ⟪h, x 1 - x 6⟫ ≤ ⟪h, x 0 - x 6⟫) : 0 < ⟪h, x 0 - x 6⟫ := by
  obtain ⟨⟨p00, p01, p02⟩, -⟩ := H.pos
  have η : 0 < ⟪h, x 3 - x 6⟫ := by have := less hh (i := 3) (j := 6) (by decide) (by decide); simpa using this
  have J := less hh (i := 3) (j := 2) (by decide) (by decide)
  have r : q 0 0 * ⟪h, x 0 - x 6⟫ + q 0 1 * ⟪h, x 1 - x 6⟫ + q 0 2 * ⟪h, x 2 - x 6⟫ = ⟪h, x 3 - x 6⟫ := by rw [← TipPiercing.comb, ← H.a0]
  by_contra! P
  have a := mul_nonpos_of_nonneg_of_nonpos p00.le P
  have b := mul_nonpos_of_nonneg_of_nonpos p01.le (m.trans P)
  have c := mul_lt_mul_of_pos_left J p02
  have d := mul_lt_mul_of_pos_right (B 0 2 (by decide)) η
  linarith

/-- The line from the tip to `x 3` pierces the base beyond the face at the tip. -/
private theorem face_neg (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : ⟪f 0, x 0 - x 6⟫ < 0 := by
  obtain ⟨-, ⟨d0, -, -⟩, -⟩ := H.next
  obtain ⟨⟨p00, -, -⟩, -⟩ := H.pos
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, ∀ i, c i = q i i / (∑ l, q i l - 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨cp, cs⟩ := piercing H (not_opens hN) hc
  have R := H.nums.height 0
  have s := cs 0 1 2 (by decide) (by decide) (by decide)
  have c0 : c 0 < 1 := by linarith [cp 1, cp 2]
  rw [hc, div_lt_one R, Fin.sum_univ_three] at c0
  refine neg_of_mul_neg_right (a := q 0 0) ?_ p00.le
  linarith

/-- The angle row: the height of the face with `x 1`, `x 3`, `x 5` bounds the ratio of the two products with `x 2 - x 6`. -/
private theorem angle_row (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (nP : 0 < ⟪g 2, x 0 - x 6⟫) (nE : ⟪g 2, x 1 - x 6⟫ ≤ ⟪g 2, x 0 - x 6⟫)
    (PQ : ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0) (PR : ⟪x 2 - x 6, x 0 - x 6⟫ ≤ 0) (QR : ⟪x 2 - x 6, x 1 - x 6⟫ ≤ 0) :
    ⟪g 1, x 0 - x 6⟫ * -⟪x 2 - x 6, x 1 - x 6⟫ ≤ -⟪x 2 - x 6, x 0 - x 6⟫ := by
  have b1 : ⟪g 1, x 0 - x 6⟫ < 1 := (less H.g1 (i := 1) (j := 0) (by decide) (by decide)).trans_eq H.ng1
  by_contra! c
  obtain ⟨u, hu⟩ : ∃ u, u = -⟪x 2 - x 6, x 0 - x 6⟫ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = -⟪x 2 - x 6, x 1 - x 6⟫ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ⟪g 1, x 0 - x 6⟫ := ⟨_, rfl⟩
  rw [← hu, ← hw, ← hβ] at c
  rw [← hβ] at b1
  have u0 : 0 ≤ u := by linarith
  have w0 : 0 ≤ w := by linarith
  have wp : 0 < w := by
    rcases w0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at c; linarith
  have r : u / w < β := (div_lt_iff₀ wp).2 c
  have r0 : 0 ≤ u / w := div_nonneg u0 w0
  obtain ⟨s, hs⟩ : ∃ s, s = (u / w + β) / 2 := ⟨_, rfl⟩
  have s0 : 0 < s := by linarith
  have sb : s < β := by linarith
  have rs : u / w < s := by linarith
  have us : u < s * w := (div_lt_iff₀ wp).1 rs
  have n : s * ⟪g 2, x 1 - x 6⟫ < ⟪g 2, x 0 - x 6⟫ :=
    (mul_le_mul_of_nonneg_left nE s0.le).trans_lt (mul_lt_of_lt_one_left nP (by linarith))
  have := quad H hN s0 (hβ ▸ sb) (face_neg H hN) n PQ
  rw [view_val] at this
  have e : s * ⟪x 2 - x 6, x 1 - x 6⟫ = -(s * w) := by rw [hw]; ring
  rw [e] at this
  linarith

/-- The linear row for `x 3`. -/
private theorem upper_row (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1)
    (nP : 0 < ⟪g 2, x 0 - x 6⟫) (nE : ⟪g 2, x 1 - x 6⟫ ≤ ⟪g 2, x 0 - x 6⟫) (mE : ⟪h, x 1 - x 6⟫ ≤ ⟪h, x 0 - x 6⟫)
    (PQ : ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0) (PR : ⟪x 2 - x 6, x 0 - x 6⟫ ≤ 0) (QR : ⟪x 2 - x 6, x 1 - x 6⟫ ≤ 0)
    (uw : ⟪x 2 - x 6, x 1 - x 6⟫ ≤ ⟪x 2 - x 6, x 0 - x 6⟫)
    (RX : ⟪x 2 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ < ⟪x 3 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫) :
    0 ≤ ⟪x 3 - x 6, ⟪x 1 - x 6, x 2 - x 6⟫ • (x 0 - x 6) - ⟪x 0 - x 6, x 2 - x 6⟫ • (x 1 - x 6)⟫ := by
  have row := angle_row H hN nP nE PQ PR QR
  have b1 : ⟪g 1, x 0 - x 6⟫ < 1 := (less H.g1 (i := 1) (j := 0) (by decide) (by decide)).trans_eq H.ng1
  obtain ⟨u, hu⟩ : ∃ u, u = -⟪x 2 - x 6, x 0 - x 6⟫ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = -⟪x 2 - x 6, x 1 - x 6⟫ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ⟪g 1, x 0 - x 6⟫ := ⟨_, rfl⟩
  have eu : ⟪x 0 - x 6, x 2 - x 6⟫ = -u := by rw [hu, real_inner_comm, neg_neg]
  have ew : ⟪x 1 - x 6, x 2 - x 6⟫ = -w := by rw [hw, real_inner_comm, neg_neg]
  rw [← hu, ← hw, ← hβ] at row
  rw [← hβ] at b1
  have u0 : 0 ≤ u := by linarith
  have w0 : 0 ≤ w := by linarith
  have uw' : u ≤ w := by linarith
  have goal : ⟪x 3 - x 6, ⟪x 1 - x 6, x 2 - x 6⟫ • (x 0 - x 6) - ⟪x 0 - x 6, x 2 - x 6⟫ • (x 1 - x 6)⟫ =
      u * ⟪x 3 - x 6, x 1 - x 6⟫ - w * ⟪x 3 - x 6, x 0 - x 6⟫ := by
    rw [eu, ew, inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
  rw [goal]
  rcases w0.lt_or_eq with wp | wz
  swap
  · have uz : u = 0 := by linarith
    rw [uz, ← wz]; simp
  rcases uw'.lt_or_eq with lt | eq
  swap
  · have e : ⟪x 2 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ = 0 := by rw [inner_sub_right]; linarith
    rw [e, inner_sub_right] at RX
    rw [eq, ← mul_sub]
    exact (mul_pos wp RX).le
  by_contra! neg
  obtain ⟨r, hr⟩ : ∃ r, r = u / w := ⟨_, rfl⟩
  have rw' : r * w = u := by rw [hr]; exact div_mul_cancel₀ _ wp.ne'
  have r0 : 0 ≤ r := hr ▸ div_nonneg u0 w0
  have r1 : r < 1 := by rw [hr, div_lt_one wp]; exact lt
  have br : β ≤ r := by rw [hr, le_div_iff₀ wp]; exact row
  have Fr : r * ⟪x 3 - x 6, x 1 - x 6⟫ - ⟪x 3 - x 6, x 0 - x 6⟫ < 0 := by
    refine neg_of_mul_neg_right (a := w) ?_ wp.le
    have e : w * (r * ⟪x 3 - x 6, x 1 - x 6⟫ - ⟪x 3 - x 6, x 0 - x 6⟫) = u * ⟪x 3 - x 6, x 1 - x 6⟫ - w * ⟪x 3 - x 6, x 0 - x 6⟫ := by
      rw [← rw']; ring
    rw [e]; exact neg
  have ev : ∀ᶠ s : ℝ in 𝓝[>] r, s * ⟪x 3 - x 6, x 1 - x 6⟫ - ⟪x 3 - x 6, x 0 - x 6⟫ + (s * w - u) < 0 ∧ s < 1 := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds (Filter.Eventually.and ?_ (eventually_lt_nhds r1))
    have c : Continuous fun s : ℝ => s * ⟪x 3 - x 6, x 1 - x 6⟫ - ⟪x 3 - x 6, x 0 - x 6⟫ + (s * w - u) := by fun_prop
    exact c.continuousAt.eventually_lt_const (by simp only [rw', sub_self, add_zero]; exact Fr)
  obtain ⟨s, ⟨Fs, s1⟩, rs : r < s⟩ := (ev.and eventually_mem_nhdsWithin).exists
  have s0 : 0 < s := r0.trans_lt rs
  have us : u < s * w := rw' ▸ mul_lt_mul_of_pos_right rs wp
  have n : s * ⟪g 2, x 1 - x 6⟫ < ⟪g 2, x 0 - x 6⟫ :=
    (mul_le_mul_of_nonneg_left nE s0.le).trans_lt (mul_lt_of_lt_one_left nP s1)
  have P0 := top_pos H hh B mE
  have m : s * ⟪h, x 1 - x 6⟫ < ⟪h, x 0 - x 6⟫ :=
    (mul_le_mul_of_nonneg_left mE s0.le).trans_lt (mul_lt_of_lt_one_left P0 s1)
  have R : ⟪x 2 - x 6, (x 0 - x 6) - s • (x 1 - x 6)⟫ = s * w - u := by rw [view_val, hu, hw]; ring
  have := pent H hh hN s0 s1 (hβ ▸ br.trans_lt rs) (face_neg H hN) n m PQ (by rw [R]; linarith)
  rw [R, view_val] at this
  linarith

/-! ## All orders -/

/-- A positive multiple of an outer normal is an outer normal. -/
private theorem smul_normal {s : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x s m) {a : ℝ} (a0 : 0 < a) : IsOuterNormal x s (a • m) := fun i hi j => by
  simp only [real_inner_smul_left]
  exact ⟨fun hj => by rw [(h i hi j).1 hj], fun hj => mul_lt_mul_of_pos_left ((h i hi j).2 hj) a0⟩

private theorem with_normals {y : Fin 7 → ℝ³} {r : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³} (H : Solid y r t f g) {n m : ℝ³} (hn : IsOuterNormal y {1, 3, 5} n) (hm : IsOuterNormal y {2, 3, 4} m)
    (en : ⟪n, y 1 - y 6⟫ = 1) (em : ⟪m, y 2 - y 6⟫ = 1) : Solid y r t f ![g 0, n, m] :=
  { H.toCap with g0 := H.g0, g1 := hn, g2 := hm, ng0 := H.ng0, ng1 := en, ng2 := em }

private theorem perm_normal (x : Fin 7 → ℝ³) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (l : Fin 3) {n : ℝ³}
    (h : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] (![i, j, k] l)) n) : IsOuterNormal (perm x i j k) (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) n := by
  have e : perm x i j k = x ∘ ![![0, 1, 2] i, ![0, 1, 2] j, ![0, 1, 2] k, ![3, 4, 5] i, ![3, 4, 5] j, ![3, 4, 5] k, 6] := by
    funext a
    fin_cases a <;> first | (fin_cases i <;> rfl) | (fin_cases j <;> rfl) | (fin_cases k <;> rfl)
  have key : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ∀ l : Fin 3, ∀ a : Fin 7, a ∈ (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l : Finset (Fin 7)) ↔
      (![![0, 1, 2] i, ![0, 1, 2] j, ![0, 1, 2] k, ![3, 4, 5] i, ![3, 4, 5] j, ![3, 4, 5] k, 6] : Fin 7 → Fin 7) a ∈
        (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] (![i, j, k] l) : Finset (Fin 7)) := by decide
  rw [e]
  exact relabel h _ (key i j k hij hjk hik l)

theorem two_angles : TwoAnglesAtABaseEdgeForCoordinatesBelowOne := by
  intro x q ten hq B hN i j k hij hjk hik P Q R X hP hQ hR hX m h hm hh mP mE hE
  subst hP hQ hR hX
  have e2 : ∀ l n, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] n = (![x 0, x 1, x 2] l - x 6) - (![x 0, x 1, x 2] n - x 6) := fun l n => (sub_sub_sub_cancel_right _ _ _).symm
  have three := (BaseEdgeHeights.three_heights_along x q ten hq B hN i j k hij hjk hik _ rfl m h hm hh (by rw [e2]; exact mE) (by rw [e2]; exact hE)).1
  have RX := (BaseEdgeHeights.heights_along x q ten hq B hN i j k hij hjk hik _ rfl).2
  rw [e2] at three RX
  have uw : ⟪![x 0, x 1, x 2] k - x 6, ![x 0, x 1, x 2] j - x 6⟫ ≤ ⟪![x 0, x 1, x 2] k - x 6, ![x 0, x 1, x 2] i - x 6⟫ := by
    rw [inner_sub_right] at three; linarith
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten ten) hq
  have G : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0 := fun i j k a b c =>
    no_acute_perm a b c H hh hN B
  have PQ := G i j k hij hjk hik
  have PR := G k i j hik.symm hij hjk.symm
  have QR := G k j i hjk.symm hij.symm hik.symm
  have H' := H.perm hij hjk hik
  have hh' := top_perm hh i j k hij hjk hik
  have hN' := not_perm hij hjk hik hN
  have B' := below_perm hij hjk hik B
  have p0 : perm x i j k 0 = ![x 0, x 1, x 2] i := rfl
  have p1 : perm x i j k 1 = ![x 0, x 1, x 2] j := rfl
  have p2 : perm x i j k 2 = ![x 0, x 1, x 2] k := rfl
  have p3 : perm x i j k 3 = ![x 3, x 4, x 5] i := rfl
  have p6 : perm x i j k 6 = x 6 := rfl
  -- outer normals of the faces, normalized
  have pos : ∀ l : Fin 3, ∀ n : ℝ³, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) n → 0 < ⟪n, ![x 0, x 1, x 2] l - x 6⟫ := fun l n hn =>
    (exists_solid_with (nine_of_ten ten) hq l hn).1
  have mk := pos k m hm
  have inK : IsOuterNormal (perm x i j k) {2, 3, 4} (⟪m, ![x 0, x 1, x 2] k - x 6⟫⁻¹ • m) :=
    smul_normal (show IsOuterNormal (perm x i j k) {2, 3, 4} m from perm_normal x hij hjk hik 2 (by exact hm)) (inv_pos.2 mk)
  have nP : 0 < ⟪⟪m, ![x 0, x 1, x 2] k - x 6⟫⁻¹ • m, ![x 0, x 1, x 2] i - x 6⟫ := by rw [real_inner_smul_left]; exact mul_pos (inv_pos.2 mk) mP
  have nE : ⟪⟪m, ![x 0, x 1, x 2] k - x 6⟫⁻¹ • m, ![x 0, x 1, x 2] j - x 6⟫ ≤ ⟪⟪m, ![x 0, x 1, x 2] k - x 6⟫⁻¹ • m, ![x 0, x 1, x 2] i - x 6⟫ := by
    rw [real_inner_smul_left, real_inner_smul_left]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 mk).le
    rw [inner_sub_right] at mE; linarith
  have ngk : ⟪⟪m, ![x 0, x 1, x 2] k - x 6⟫⁻¹ • m, ![x 0, x 1, x 2] k - x 6⟫ = 1 := by rw [real_inner_smul_left]; exact inv_mul_cancel₀ mk.ne'
  refine ⟨uw, fun n hn => ?_, ?_⟩
  · have nj := pos j n hn
    have inJ : IsOuterNormal (perm x i j k) {1, 3, 5} (⟪n, ![x 0, x 1, x 2] j - x 6⟫⁻¹ • n) :=
      smul_normal (perm_normal x hij hjk hik 1 (by exact hn)) (inv_pos.2 nj)
    have ngj : ⟪⟪n, ![x 0, x 1, x 2] j - x 6⟫⁻¹ • n, ![x 0, x 1, x 2] j - x 6⟫ = 1 := by rw [real_inner_smul_left]; exact inv_mul_cancel₀ nj.ne'
    have H'' := with_normals H' inJ inK ngj ngk
    have := angle_row H'' hN'
    simp only [p0, p1, p2, p6, Matrix.cons_val] at this
    have row := this nP nE PQ PR QR
    have c : ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] k - x 6⟫ = ⟪![x 0, x 1, x 2] k - x 6, ![x 0, x 1, x 2] j - x 6⟫ := real_inner_comm _ _
    have c' : ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] k - x 6⟫ = ⟪![x 0, x 1, x 2] k - x 6, ![x 0, x 1, x 2] i - x 6⟫ := real_inner_comm _ _
    rw [c, c']
    rw [real_inner_smul_left, mul_assoc] at row
    exact (inv_mul_le_iff₀ nj).1 row
  · have H'' := with_normals H' H'.g1 inK H'.ng1 ngk
    have := upper_row H'' hh' hN' B'
    simp only [p0, p1, p2, p3, p6, Matrix.cons_val] at this
    refine this nP nE ?_ PQ PR QR uw RX
    rw [inner_sub_right] at hE; linarith

/-! ## The two linear rows -/

private theorem cauchy_strict {p r v : ℝ³} (D : det3 p r v ≠ 0) (A : 0 < ⟪p, p⟫) : ⟪p, r⟫ ^ 2 < ⟪p, p⟫ * ⟪r, r⟫ := by
  obtain ⟨d, hd⟩ : ∃ d, d = ⟪p, p⟫ • r - ⟪p, r⟫ • p := ⟨_, rfl⟩
  have nz : d ≠ 0 := fun e => by
    have h : det3 p d v = ⟪p, p⟫ * det3 p r v := by
      rw [hd]; simp only [det3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h0 : det3 p 0 v = 0 := by simp [det3]
    rw [e, h0] at h
    exact mul_ne_zero A.ne' D h.symm
  have pos : 0 < ⟪d, d⟫ := real_inner_self_pos.2 nz
  have e : ⟪d, d⟫ = ⟪p, p⟫ * (⟪p, p⟫ * ⟪r, r⟫ - ⟪p, r⟫ ^ 2) := by
    rw [hd]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p r]
    ring
  rw [e] at pos
  exact sub_pos.1 (pos_of_mul_pos_right pos A.le)

/-- The altitude of the base, the angle row and the two identities. -/
private theorem rows {x' b G A C s u w : ℝ} (x0 : 0 < x') (b0 : 0 < b) (A0 : 0 < A) (C0 : 0 < C) (s0 : 0 ≤ s) (u0 : 0 ≤ u) (uw : u ≤ w) (D : s ^ 2 < A * C)
    (N : 0 ≤ b * (u * C + w * s) - x' * (w * A + u * s)) (W : (C + s) * u + (A + s) * w ≤ G * (A * C - s ^ 2))
    (z : w = 0 → 0 < b * (C + s) - x' * (A + s)) :
    (x' + b) * w ≤ G * (b * C - x' * s) ∧ (x' + b) * (w - u) ≤ G * (b * (C + s) - x' * (A + s)) := by
  have L : 0 < A + s := by linarith
  have M : 0 < C + s := by linarith
  have w0 : 0 ≤ w := u0.trans uw
  have xb : 0 < x' + b := by linarith
  have Dp : 0 < A * C - s ^ 2 := by linarith
  obtain ⟨V, hV⟩ : ∃ V, V = (C + s) * u + (A + s) * w := ⟨_, rfl⟩
  have i1 : (x' + b) * (A * C - s ^ 2) * w = (b * C - x' * s) * V - (C + s) * (b * (u * C + w * s) - x' * (w * A + u * s)) := by rw [hV]; ring
  have i2 : (x' + b) * (A * C - s ^ 2) * (w - u) = (b * (C + s) - x' * (A + s)) * V - ((A + s) + (C + s)) * (b * (u * C + w * s) - x' * (w * A + u * s)) := by
    rw [hV]; ring
  have V0 : 0 ≤ V := hV ▸ add_nonneg (mul_nonneg M.le u0) (mul_nonneg L.le w0)
  have h1 : (x' + b) * (A * C - s ^ 2) * w ≤ (b * C - x' * s) * V := by
    rw [i1]; exact sub_le_self _ (mul_nonneg M.le N)
  have h2 : (x' + b) * (A * C - s ^ 2) * (w - u) ≤ (b * (C + s) - x' * (A + s)) * V := by
    rw [i2]; exact sub_le_self _ (mul_nonneg (add_pos L M).le N)
  have G0 : 0 ≤ G := by
    refine le_of_mul_le_mul_right ?_ Dp
    rw [zero_mul]; exact V0.trans (hV ▸ W)
  have signs : 0 ≤ b * C - x' * s ∧ 0 ≤ b * (C + s) - x' * (A + s) := by
    rcases V0.lt_or_eq with Vp | Vz
    · constructor
      · refine le_of_mul_le_mul_right ?_ Vp
        rw [zero_mul]; exact (mul_nonneg (mul_nonneg xb.le Dp.le) w0).trans h1
      · refine le_of_mul_le_mul_right ?_ Vp
        rw [zero_mul]; exact (mul_nonneg (mul_nonneg xb.le Dp.le) (sub_nonneg.2 uw)).trans h2
    · have wz : w = 0 := by
        have a := mul_nonneg M.le u0
        have : (A + s) * w ≤ 0 := by linarith
        exact le_antisymm (nonpos_of_mul_nonpos_right this L) w0
      have pos := z wz
      refine ⟨?_, pos.le⟩
      by_contra! n
      have e1 : x' * A < b * s := by nlinarith only [pos, n]
      have e2 : b * C < x' * s := by linarith
      have := mul_lt_mul'' e1 e2 (mul_nonneg x0.le A0.le) (mul_nonneg b0.le C0.le)
      nlinarith only [this, D, mul_pos x0 b0]
  have W' : V ≤ G * (A * C - s ^ 2) := hV ▸ W
  have key : ∀ k y : ℝ, 0 ≤ k → (x' + b) * (A * C - s ^ 2) * y ≤ k * V → (x' + b) * y ≤ G * k := fun k y k0 h => by
    refine le_of_mul_le_mul_right ?_ Dp
    have := h.trans (mul_le_mul_of_nonneg_left W' k0)
    linear_combination this
  exact ⟨key _ _ signs.1 h1, key _ _ signs.2 h2⟩

theorem two_rows : TwoLinearRowsAtABaseEdgeForCoordinatesBelowOne := by
  intro x q ten hq B hN i j k hij hjk hik P Q R hP hQ hR m h hm hh mP mE hE G hG
  have two := two_angles x q ten hq B hN i j k hij hjk hik P Q R _ hP hQ hR rfl m h hm hh mP mE hE
  subst hP hQ hR
  obtain ⟨uw, -, N⟩ := two
  have e2 : ∀ l n, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] n = (![x 0, x 1, x 2] l - x 6) - (![x 0, x 1, x 2] n - x 6) := fun l n => (sub_sub_sub_cancel_right _ _ _).symm
  have RX := (BaseEdgeHeights.heights_along x q ten hq B hN i j k hij hjk hik _ rfl).2
  have RY := (BaseEdgeHeights.heights_along x q ten hq B hN j i k hij.symm hik hjk _ rfl).2
  rw [e2] at RX RY
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten ten) hq
  have Gr : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0 := fun i j k a b c =>
    no_acute_perm a b c H hh hN B
  have PQ := Gr i j k hij hjk hik
  have PR := Gr k i j hik.symm hij hjk.symm
  have QR := Gr k j i hjk.symm hij.symm hik.symm
  have len : ∀ l, 0 < ⟪![x 0, x 1, x 2] l - x 6, ![x 0, x 1, x 2] l - x 6⟫ := fun l =>
    real_inner_self_pos.2 (sub_ne_zero.2 (by fin_cases l <;> exact H.injective.ne (by decide)))
  have expand : ∀ (l : Fin 3) (w : ℝ³), ⟪![x 3, x 4, x 5] l - x 6, w⟫ = q l i * ⟪![x 0, x 1, x 2] i - x 6, w⟫ + q l j * ⟪![x 0, x 1, x 2] j - x 6, w⟫ +
      q l k * ⟪![x 0, x 1, x 2] k - x 6, w⟫ := fun l w => by
    rw [hq l, sum_inner]
    simp only [real_inner_smul_left]
    exact RightAngledTipBounds.sum_three (fun n => q l n * ⟪![x 0, x 1, x 2] n - x 6, w⟫) hij hjk hik
  have alt := fun a b (hab : a ≠ b) => altitudeForCoordinatesBelowOneAtAnyMetric x q ten hq B hN a b hab
  have pos := H.pos
  have qpos : ∀ l n, 0 < q l n := fun l n => H.nums.pos l n
  have altI := alt i j hij
  have altJ := alt j i hij.symm
  -- the strict Cauchy-Schwarz inequality
  have CS : ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ ^ 2 <
      ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] i - x 6⟫ * ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] j - x 6⟫ := by
    have D : det3 (![x 0, x 1, x 2] i - x 6) (![x 0, x 1, x 2] j - x 6) (![x 0, x 1, x 2] k - x 6) ≠ 0 := (H.perm hij hjk hik).det_ne
    exact cauchy_strict D (len i)
  have X := expand i
  have Y := expand j
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → ℝ³, p = fun l => ![x 0, x 1, x 2] l - x 6 := ⟨_, rfl⟩
  have e' : ∀ l, ![x 0, x 1, x 2] l - x 6 = p l := fun l => by rw [hp]
  have e2' : ∀ l n, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] n = p l - p n := fun l n => by rw [e2, e', e']
  have e3 : ∀ l n, ![x 3, x 4, x 5] l - ![x 0, x 1, x 2] n = (![x 3, x 4, x 5] l - x 6) - p n := fun l n => by rw [← e']; exact (sub_sub_sub_cancel_right _ _ _).symm
  simp only [e'] at RX RY altI altJ CS X Y uw N PQ PR QR len mP hG ⊢
  simp only [e2', e3] at altI altJ
  -- the altitude gives a bound for the projection
  obtain ⟨A, hA⟩ : ∃ A, A = ⟪p i, p i⟫ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ⟪p j, p j⟫ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = -⟪p i, p j⟫ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = -⟪p i, p k⟫ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = -⟪p j, p k⟫ := ⟨_, rfl⟩
  have A0 : 0 < A := hA ▸ len i
  have C0 : 0 < C := hC ▸ len j
  have s0 : 0 ≤ s := by rw [hs]; linarith
  have u0 : 0 ≤ u := by rw [hu, real_inner_comm]; linarith
  have w0 : 0 ≤ w := by rw [hw, real_inner_comm]; linarith
  have D : s ^ 2 < A * C := by rw [hs, hA, hC, neg_sq]; exact CS
  have ij : ⟪p i, p j⟫ = -s := by rw [hs, neg_neg]
  have ji : ⟪p j, p i⟫ = -s := by rw [real_inner_comm, ij]
  have ik' : ⟪p i, p k⟫ = -u := by rw [hu, neg_neg]
  have ki : ⟪p k, p i⟫ = -u := by rw [real_inner_comm, ik']
  have jk' : ⟪p j, p k⟫ = -w := by rw [hw, neg_neg]
  have kj : ⟪p k, p j⟫ = -w := by rw [real_inner_comm, jk']
  have Qv : ⟪p j, p j - p i⟫ = C + s := by rw [inner_sub_right, ji, ← hC]; ring
  have Pv : ⟪p i, p i - p j⟫ = A + s := by rw [inner_sub_right, ij, ← hA]; ring
  have M : 0 < C + s := by linarith
  have L : 0 < A + s := by linarith
  have bound : (C + s) * u + (A + s) * w ≤ G * (A * C - s ^ 2) := by
    have Dp : 0 ≤ A * C - s ^ 2 := by linarith
    rcases hG with ⟨n, hn, nP, hG⟩ | ⟨n, hn, nQ, hG⟩
    · have nQ : 0 < ⟪n, p j⟫ := by
        obtain ⟨n0, -⟩ := exists_solid_with (nine_of_ten ten) hq j hn
        rwa [e'] at n0
      have V := altI _ n rfl hn (by
        rw [Qv, Pv, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        exact add_pos_of_nonneg_of_pos (mul_nonneg M.le nP) (mul_pos L nQ))
      rw [Qv, Pv, inner_sub_left, X] at V
      simp only [inner_add_right, real_inner_smul_right, ij, ji, ki, kj, ← hA, ← hC] at V
      have h1 : q i k * ((C + s) * u + (A + s) * w) ≤ (q i i + q i j - 1) * (A * C - s ^ 2) := by linear_combination V
      refine le_of_mul_le_mul_left ?_ (qpos i k)
      linear_combination h1 + mul_le_mul_of_nonneg_right hG Dp
    · have nP : 0 < ⟪n, p i⟫ := by
        obtain ⟨n0, -⟩ := exists_solid_with (nine_of_ten ten) hq i hn
        rwa [e'] at n0
      have V := altJ _ n rfl hn (by
        rw [Qv, Pv, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        exact add_pos_of_nonneg_of_pos (mul_nonneg L.le nQ) (mul_pos M nP))
      rw [Qv, Pv, inner_sub_left, Y] at V
      simp only [inner_add_right, real_inner_smul_right, ij, ji, ki, kj, ← hA, ← hC] at V
      have h1 : q j k * ((C + s) * u + (A + s) * w) ≤ (q j j + q j i - 1) * (A * C - s ^ 2) := by linear_combination V
      refine le_of_mul_le_mul_left ?_ (qpos j k)
      linear_combination h1 + mul_le_mul_of_nonneg_right hG Dp
  have N' : 0 ≤ q i j * (u * C + w * s) - q i i * (w * A + u * s) := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, X, X] at N
    simp only [ij, ji, ik', ki, jk', kj, ← hA, ← hC] at N
    linear_combination N
  have z : w = 0 → 0 < q i j * (C + s) - q i i * (A + s) := fun wz => by
    have uz : u = 0 := by rw [hu, real_inner_comm]; rw [hu, real_inner_comm] at u0; rw [hw, real_inner_comm] at wz; linarith
    have V := RX
    rw [X] at V
    simp only [inner_sub_right, ij, ji, ki, kj, ← hA, ← hC, uz, wz] at V
    linear_combination V
  have uw' : u ≤ w := by rw [hu, hw, real_inner_comm (p k), real_inner_comm (p k) (p j)]; linarith
  have K := rows (qpos i i) (qpos i j) A0 C0 s0 u0 uw' D N' bound z
  rw [Qv, Pv, ← hC, ← hs, ← hw, ← hu]
  exact K

/-! ## Piercing along the edge -/

theorem base_edge_piercing : BaseEdgePiercingForCoordinatesBelowOne := by
  intro x q ten hq B i j k hij hjk hik E hE c hc m h hm hh mE hhE lt
  subst hE
  by_contra hN
  have three := BaseEdgeHeights.three_heights_along x q ten hq B hN i j k hij hjk hik _ rfl m h hm hh mE hhE
  have e2 : ∀ l n, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] n = (![x 0, x 1, x 2] l - x 6) - (![x 0, x 1, x 2] n - x 6) := fun l n => (sub_sub_sub_cancel_right _ _ _).symm
  have piv := viewThroughTwoPiercingPointsForCoordinatesBelowOne x q (fun i => ∑ j, q i j - 1) c (nine_of_ten ten) hq (fun _ => rfl) hc B hN i k j hik hjk.symm hij _ rfl
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten ten) hq
  have Gij : ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0 := no_acute_perm hij hjk hik H hh hN B
  have len : 0 < ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] j - x 6⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (by fin_cases j <;> exact H.injective.ne (by decide)))
  have ci := (piercing H (not_opens hN) hc).1 i
  have ck := (piercing H (not_opens hN) hc).1 k
  have Rk := H.nums.height k
  have pi := H.nums.pierce i k hik
  have qpos := H.nums.pos k i
  have ei : c i * (∑ n, q i n - 1) = q i i := by rw [hc]; exact div_mul_cancel₀ _ (H.nums.height i).ne'
  have ek : c k * (∑ n, q k n - 1) = q k k := by rw [hc]; exact div_mul_cancel₀ _ Rk.ne'
  have face : c i * (∑ n, q k n - 1) < q k i := by
    refine lt_of_mul_lt_mul_right ?_ (H.nums.height i).le
    linear_combination pi + (∑ n, q k n - 1) * ei
  have Z : ⟪![x 3, x 4, x 5] k - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ = q k i * ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ +
      q k j * ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ + q k k * ⟪![x 0, x 1, x 2] k - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ := by
    rw [hq k, sum_inner]
    simp only [real_inner_smul_left]
    exact RightAngledTipBounds.sum_three (fun n => q k n * ⟪![x 0, x 1, x 2] n - x 6, _⟫) hij hjk hik
  have M : 0 < ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ := by
    rw [e2, inner_sub_right, real_inner_comm (![x 0, x 1, x 2] i - x 6)]; linarith
  have V : 0 ≤ c i * ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ + (1 - c i - c k) * ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ +
      c k * ⟪![x 0, x 1, x 2] k - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ := by
    have v := piv
    rw [← sub_nonneg, ← inner_sub_left, ← e2, real_inner_comm] at v
    simp only [inner_add_left, real_inner_smul_left] at v
    linear_combination v
  obtain ⟨D, ZE, -⟩ := three
  generalize ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ = L at *
  generalize ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ = Mv at *
  generalize ⟪![x 0, x 1, x 2] k - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ = Dv at *
  rw [Z] at ZE
  have a := mul_nonneg qpos.le V
  have b := mul_nonpos_of_nonneg_of_nonpos ci.le ZE
  have d : (q k i * (1 - c i - c k) - q k j * c i) * Mv < 0 := mul_neg_of_neg_of_pos (sub_neg.2 lt) M
  have e : 0 ≤ c k * (q k i - c i * (∑ n, q k n - 1)) := mul_nonneg ck.le (sub_nonneg.2 face.le)
  have f' := mul_nonpos_of_nonneg_of_nonpos e D
  have : q k i * (c i * L + (1 - c i - c k) * Mv + c k * Dv) - c i * (q k i * L + q k j * Mv + q k k * Dv) =
      (q k i * (1 - c i - c k) - q k j * c i) * Mv + c k * (q k i - c i * (∑ n, q k n - 1)) * Dv := by
    rw [← ek]; ring
  linarith

/-- info: 'MinimalityExtra.BaseEdgeRows.base_edge_piercing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms base_edge_piercing
/-- info: 'MinimalityExtra.BaseEdgeRows.two_angles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms two_angles
/-- info: 'MinimalityExtra.BaseEdgeRows.two_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms two_rows

end MinimalityExtra.BaseEdgeRows
