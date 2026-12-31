module

public import MinimalityExtra.RowsOfAQuadrilateralView
public import MinimalityExtra.ShearInThePentagon
public import MinimalityExtra.LeverPentagon
public import MinimalityExtra.TricappedViews
public import MinimalityExtra.FullLargeRow

/-!
# The pentagon seen along the edge from a base vertex to a cap vertex

The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. Let `p l = x l - x 6` and
`x (3 + l) - x 6 = ∑ m, q l m • p m`, and let `a`, `b`, `d` be different. The view is `V = x (3 + b) - x d`.

- `no_peak_tip_capb`, `no_peak_tip_capa`, `no_peak_base_capa`: algebra, pairs of corners which are not both peaks.
- `pentagonFromABaseVertexToACapVertex`, `pentagonFromABaseVertexToACapVertexWithoutFactor`: the two statements of `MinimalityExtra`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology

namespace MinimalityExtra

namespace PentagonFromABaseVertexToACapVertex

open TipPiercing Below AcuteBase OneWrongSign

/-! In the next three lemmas `A`, `B`, `D` are the heights of `x a`, `x b`, `x d`, the rows `x y w` and `s t r` are those of `x (3 + a)` and `x (3 + b)`, and the
tip has height `0`. -/

/-- **The tip and `x (3 + b)` are not both peaks.** -/
theorem no_peak_tip_capb {x y w s t r A B D m : ℝ} (x0 : 0 < x) (w0 : 0 < w) (s0 : 0 < s) (t0 : 0 < t) (r0 : 0 < r) (r1 : r < 1) (y1 : y < 1)
    (sr : 1 < s + r) (m1 : 1 ≤ m) (dE : D < s * A + t * B + r * D) (row : m * B < x * A + y * B + w * D) (A0 : A ≤ 0) (B0 : B ≤ 0)
    (AE : A ≤ s * A + t * B + r * D) : False := by
  obtain ⟨E, hE⟩ : ∃ E, E = s * A + t * B + r * D := ⟨_, rfl⟩
  rw [← hE] at dE AE
  have k0 : 0 < 1 - r := sub_pos.2 r1
  have my : 0 < m - y := by linarith
  have S1 : 0 < s * A + t * B - (1 - r) * E := by
    have e : s * A + t * B - (1 - r) * E = r * (E - D) := by linear_combination -hE
    rw [e]; exact mul_pos r0 (sub_pos.2 dE)
  have S2 : 0 < w * E - (w * s - r * x) * A - (w * t - r * y + m * r) * B := by
    have e : w * E - (w * s - r * x) * A - (w * t - r * y + m * r) * B = r * (x * A + y * B + w * D - m * B) := by linear_combination w * hE
    rw [e]; exact mul_pos r0 (sub_pos.2 row)
  by_cases c : (1 - r) * (m - y) ≤ w * t
  · have k := add_pos (mul_pos w0 S1) (mul_pos k0 S2)
    have e : w * (s * A + t * B - (1 - r) * E) + (1 - r) * (w * E - (w * s - r * x) * A - (w * t - r * y + m * r) * B)
        = r * (w * s + (1 - r) * x) * A + r * (w * t - (1 - r) * (m - y)) * B := by ring
    rw [e] at k
    have h1 : 0 ≤ r * (w * s + (1 - r) * x) := mul_nonneg r0.le (add_nonneg (mul_nonneg w0.le s0.le) (mul_nonneg k0.le x0.le))
    have h2 : 0 ≤ r * (w * t - (1 - r) * (m - y)) := mul_nonneg r0.le (sub_nonneg.2 c)
    linarith only [k, mul_nonpos_of_nonneg_of_nonpos h1 A0, mul_nonpos_of_nonneg_of_nonpos h2 B0]
  · have c' : 0 < (1 - r) * (m - y) - w * t := sub_pos.2 (not_le.1 c)
    have g0 : 0 < w * t + r * (m - y) := add_pos (mul_pos w0 t0) (mul_pos r0 my)
    have k := add_pos (mul_pos t0 S2) (mul_pos g0 S1)
    have e : t * (w * E - (w * s - r * x) * A - (w * t - r * y + m * r) * B) + (w * t + r * (m - y)) * (s * A + t * B - (1 - r) * E)
        = r * ((w * t + (m - y) * (s + r - 1) + t * x) * A + ((1 - r) * (m - y) - w * t) * (A - E)) := by ring
    rw [e] at k
    have h1 : 0 ≤ w * t + (m - y) * (s + r - 1) + t * x :=
      add_nonneg (add_nonneg (mul_nonneg w0.le t0.le) (mul_nonneg my.le (by linarith))) (mul_nonneg t0.le x0.le)
    have h2 := mul_nonpos_of_nonneg_of_nonpos c'.le (sub_nonpos.2 AE)
    have h3 := mul_nonpos_of_nonneg_of_nonpos h1 A0
    exact (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos r0.le (add_nonpos h3 h2))) k

/-- **The tip and `x (3 + a)` are not both peaks.** -/
theorem no_peak_tip_capa {x y w s t r A B D : ℝ} (x0 : 0 < x) (y0 : 0 < y) (w0 : 0 < w) (s0 : 0 < s) (t0 : 0 < t) (r0 : 0 < r) (r1 : r < 1) (y1 : y < 1)
    (yw : 1 < y + w) (R : 0 < x * (1 - r - t) + s * (y + w - 1)) (dE : D < s * A + t * B + r * D) (A0 : A ≤ 0) (B0 : B ≤ 0)
    (EC : s * A + t * B + r * D ≤ x * A + y * B + w * D) (BC : B ≤ x * A + y * B + w * D) : False := by
  obtain ⟨E, hE⟩ : ∃ E, E = s * A + t * B + r * D := ⟨_, rfl⟩
  rw [← hE] at dE EC
  have k0 : 0 < 1 - r := sub_pos.2 r1
  have S1 : 0 < s * A + t * B - (1 - r) * E := by
    have e : s * A + t * B - (1 - r) * E = r * (E - D) := by linear_combination -hE
    rw [e]; exact mul_pos r0 (sub_pos.2 dE)
  have F : 0 ≤ r * (x * A + y * B + w * D - E) := mul_nonneg r0.le (sub_nonneg.2 EC)
  have G : 0 ≤ r * (x * A + y * B + w * D - B) := mul_nonneg r0.le (sub_nonneg.2 BC)
  by_cases c : (1 - r) * (1 - y) ≤ t * w
  · have k := add_pos_of_nonneg_of_pos (mul_nonneg k0.le G) (mul_pos w0 S1)
    have e : (1 - r) * (r * (x * A + y * B + w * D - B)) + w * (s * A + t * B - (1 - r) * E)
        = r * (w * s + (1 - r) * x) * A + r * (t * w - (1 - r) * (1 - y)) * B := by
      linear_combination (-(w * (1 - r))) * hE
    rw [e] at k
    have hs : 0 ≤ w * s + (1 - r) * x := add_nonneg (mul_nonneg w0.le s0.le) (mul_nonneg k0.le x0.le)
    have h1 : 0 ≤ r * (w * s + (1 - r) * x) := mul_nonneg r0.le hs
    have h2 : 0 ≤ r * (t * w - (1 - r) * (1 - y)) := mul_nonneg r0.le (sub_nonneg.2 c)
    linarith only [k, mul_nonpos_of_nonneg_of_nonpos h1 A0, mul_nonpos_of_nonneg_of_nonpos h2 B0]
  · have c' : 0 < (1 - r) * (1 - y) - t * w := sub_pos.2 (not_le.1 c)
    have tk : t < 1 - r := by
      by_contra! h
      have h1 := mul_le_mul_of_nonneg_right h (sub_pos.2 y1).le
      have h2 := mul_le_mul_of_nonneg_left (show 1 - y ≤ w by linarith) t0.le
      linarith only [c', h1, h2]
    have Ft : 0 < y * (1 - r) - t * (1 - w) := by
      have h1 := mul_le_mul_of_nonneg_left (show 1 - w ≤ y by linarith) t0.le
      have h2 := mul_lt_mul_of_pos_right tk y0
      linarith only [h1, h2]
    have z0 : 0 < w * (1 - t) - r * (1 - y) := by
      have h1 := mul_lt_mul_of_pos_left (show 1 - y < w by linarith) r0
      have h2 := mul_le_mul_of_nonneg_left (show r ≤ 1 - t by linarith) w0.le
      linarith only [h1, h2]
    have k := add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg c'.le F) (mul_nonneg Ft.le G)) (mul_pos z0 S1)
    have e : ((1 - r) * (1 - y) - t * w) * (r * (x * A + y * B + w * D - E)) + (y * (1 - r) - t * (1 - w)) * (r * (x * A + y * B + w * D - B))
        + (w * (1 - t) - r * (1 - y)) * (s * A + t * B - (1 - r) * E) = r * (x * (1 - r - t) + s * (y + w - 1)) * A := by
      rw [hE]; ring
    rw [e] at k
    exact (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg r0.le R.le) A0)) k

/-- **The vertices `x a` and `x (3 + a)` are not both peaks.** -/
theorem no_peak_base_capa {x y w s t r A B D m : ℝ} (x0 : 0 < x) (w0 : 0 < w) (s0 : 0 < s) (t0 : 0 < t) (r1 : r < 1) (y1 : y < 1)
    (sr : 1 < s + r) (m1 : 1 ≤ m) (al : 0 ≤ (m - 1) * (w * s - x * r)) (P : t * (w + x - 1) - y * (s + r - 1) < 0)
    (R : 0 < x * (1 - r - t) + s * (y + w - 1)) (Q : m * (w * (1 - s) - r * (1 - x)) ≤ w * t - y * r)
    (dE : D < s * A + t * B + r * D) (row : m * B < x * A + y * B + w * D) (AE : s * A + t * B + r * D ≤ A)
    (EC : s * A + t * B + r * D ≤ x * A + y * B + w * D) (BC : B ≤ x * A + y * B + w * D) : False := by
  obtain ⟨E, hE⟩ : ∃ E, E = s * A + t * B + r * D := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = x * A + y * B + w * D := ⟨_, rfl⟩
  rw [← hE] at dE AE EC
  rw [← hC] at row EC BC
  have my : 0 < m - y := by linarith
  have row' := sub_pos.2 row
  have dE' := sub_pos.2 dE
  by_cases c : 0 ≤ s * y - x * t - m * (s * (1 - w) - x * (1 - r))
  · have D0 : 0 < m * (s + r - 1) + t + (t * (w + x - 1) - y * (s + r - 1)) := by
      have h1 := mul_pos my (show 0 < s + r - 1 by linarith)
      have h2 := mul_pos t0 (add_pos w0 x0)
      linarith only [h1, h2]
    have k1 := mul_nonneg (show 0 ≤ w * t - y * r - m * (w * (1 - s) - r * (1 - x)) by linarith only [Q]) dE'.le
    have k2 := mul_pos (neg_pos.2 P) row'
    have k3 := mul_nonneg D0.le (sub_nonneg.2 EC)
    have k4 := mul_nonneg c (sub_nonneg.2 AE)
    have e : (w * t - y * r - m * (w * (1 - s) - r * (1 - x))) * (E - D) + -(t * (w + x - 1) - y * (s + r - 1)) * (C - m * B)
        + (m * (s + r - 1) + t + (t * (w + x - 1) - y * (s + r - 1))) * (C - E) + (s * y - x * t - m * (s * (1 - w) - x * (1 - r))) * (A - E) = 0 := by
      rw [hC, hE]; ring
    linarith only [e, k1, k2, k3, k4]
  · have k1 := mul_nonneg al dE'.le
    have k2 := mul_pos R row'
    have k3 := mul_nonneg (mul_nonneg (sub_nonneg.2 m1) (add_nonneg (mul_nonneg w0.le s0.le) (mul_nonneg (sub_pos.2 r1).le x0.le))) (sub_nonneg.2 EC)
    have k4 := mul_nonneg (neg_nonneg.2 (not_le.1 c).le) (sub_nonneg.2 BC)
    have e : (m - 1) * (w * s - x * r) * (E - D) + (x * (1 - r - t) + s * (y + w - 1)) * (C - m * B)
        + (m - 1) * (w * s + (1 - r) * x) * (C - E) + -(s * y - x * t - m * (s * (1 - w) - x * (1 - r))) * (C - B) = 0 := by
      rw [hC, hE]; ring
    linarith only [e, k1, k2, k3, k4]

/-- **The theorem for `a = 0`, `b = 1`, `d = 2`.** -/
theorem row_solid {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³} (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {h : ℝ³}
    (hh : IsOuterNormal x {3, 4, 5} h) (y1 : q 0 1 < 1) (r1 : q 1 2 < 1) {V : ℝ³} (hV : V = x 4 - x 2) (GV : 0 ≤ ⟪g 1, V⟫) {m : ℝ} (m1 : 1 ≤ m)
    (al : 0 ≤ (m - 1) * (q 0 2 * q 1 0 - q 0 0 * q 1 2)) (Q : m * (q 0 2 * (1 - q 1 0) - q 1 2 * (1 - q 0 0)) ≤ q 0 2 * q 1 1 - q 0 1 * q 1 2) :
    0 ≤ ⟪V, m • (x 1 - x 6) - (x 3 - x 6)⟫ := by
  by_contra! neg
  have yw : 1 < q 0 1 + q 0 2 := Cap.one H.toCap hN
  have sr : 1 < q 1 0 + q 1 2 := by
    have : 1 < q 1 2 + q 1 0 := Cap.one (H.perm (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)).toCap (by rwa [image_perm (by decide) (by decide) (by decide)])
    linarith only [this]
  have es := (ShearInThePentagon.excess_signs H.toCap).1
  obtain ⟨⟨x0, y0, w0⟩, ⟨s0, t0, r0⟩, -⟩ := H.pos
  have X0 : x 3 - x 6 = q 0 0 • (x 0 - x 6) + q 0 1 • (x 1 - x 6) + q 0 2 • (x 2 - x 6) := H.a0
  have Y0 : x 4 - x 6 = q 1 0 • (x 0 - x 6) + q 1 1 • (x 1 - x 6) + q 1 2 • (x 2 - x 6) := H.a1
  -- the face `x 2`, `x 3`, `x 4`
  have on {s : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal x s n) {i j : Fin 7} (hi : i ∈ s) (hj : j ∈ s) (one : ⟪n, x i - x 6⟫ = 1) : ⟪n, x j - x 6⟫ = 1 := (same h hi hj).trans one
  have k0 := on H.g2 (i := 2) (j := 3) (by decide) (by decide) H.ng2
  have k1 := on H.g2 (i := 2) (j := 4) (by decide) (by decide) H.ng2
  have f0 := (less H.g2 (i := 2) (j := 0) (by decide) (by decide)).trans_eq H.ng2
  have f1 := (less H.g2 (i := 2) (j := 1) (by decide) (by decide)).trans_eq H.ng2
  rw [X0, comb, H.ng2, mul_one] at k0
  rw [Y0, comb, H.ng2, mul_one] at k1
  have P : q 1 1 * (q 0 2 + q 0 0 - 1) - q 0 1 * (q 1 0 + q 1 2 - 1) < 0 := by
    have e : q 1 1 * (q 0 2 + q 0 0 - 1) - q 0 1 * (q 1 0 + q 1 2 - 1) = (⟪g 2, x 0 - x 6⟫ - 1) * (q 1 0 * q 0 1 - q 0 0 * q 1 1) := by
      linear_combination (-(q 0 1)) * k1 + q 1 1 * k0
    rw [e]; exact mul_neg_of_neg_of_pos (sub_neg.2 f0) (by linarith only [es])
  have R : 0 < q 0 0 * (1 - q 1 2 - q 1 1) + q 1 0 * (q 0 1 + q 0 2 - 1) := by
    have e : q 0 0 * (1 - q 1 2 - q 1 1) + q 1 0 * (q 0 1 + q 0 2 - 1) = (1 - ⟪g 2, x 1 - x 6⟫) * (q 1 0 * q 0 1 - q 0 0 * q 1 1) := by
      linear_combination q 1 0 * k0 - q 0 0 * k1
    rw [e]; exact mul_pos (sub_pos.2 f1) (by linarith only [es])
  -- the signs of the normals in the direction `V`
  have V0 : V = q 1 0 • (x 0 - x 6) + q 1 1 • (x 1 - x 6) + (q 1 2 - 1) • (x 2 - x 6) := by
    rw [hV, ← sub_sub_sub_cancel_right (x 4) (x 2) (x 6), Y0]; module
  obtain ⟨⟨u1, u2⟩, ⟨u3, u4⟩, u5, u6⟩ := H.toCap.tip
  have hw : x 1 - x 2 = (x 1 - x 6) - (x 2 - x 6) := (sub_sub_sub_cancel_right _ _ _).symm
  have ev : V = (x 4 - x 6) - (x 2 - x 6) := by rw [hV, sub_sub_sub_cancel_right]
  have val : ∀ n : ℝ³, ⟪n, V⟫ = ⟪n, x 4 - x 6⟫ - ⟪n, x 2 - x 6⟫ := fun n => by rw [ev, inner_sub_right]
  have wal : ∀ n : ℝ³, ⟪n, x 1 - x 2⟫ = ⟪n, x 1 - x 6⟫ - ⟪n, x 2 - x 6⟫ := fun n => by rw [hw, inner_sub_right]
  have T2 : 0 < ⟪t 2, V⟫ := by
    rw [V0, comb, u5, u6, H.nt2]; linarith only [r1]
  have T1 : ⟪t 1, V⟫ < 0 := by
    rw [V0, comb, u3, u4, H.nt1]; linarith only [t0]
  have T0 : ⟪t 0, V⟫ < 0 := by
    rw [V0, comb, u1, u2, H.nt0]; linarith only [s0]
  have F1 : ⟪f 1, V⟫ = 0 := by rw [val, same H.f1 (i := 2) (j := 4) (by decide) (by decide), sub_self]
  have F0 : ⟪f 0, V⟫ < 0 := by rw [val]; exact sub_neg.2 (less H.f0 (by decide) (by decide))
  have G0 : 0 < ⟪g 0, V⟫ := by rw [val]; exact sub_pos.2 (less H.g0 (by decide) (by decide))
  have G2 : ⟪g 2, V⟫ = 0 := by rw [val, same H.g2 (i := 2) (j := 4) (by decide) (by decide), sub_self]
  have Hh : 0 < ⟪h, V⟫ := by rw [val]; exact sub_pos.2 (less hh (by decide) (by decide))
  have F1w : ⟪f 1, x 1 - x 2⟫ < 0 := by rw [wal]; exact sub_neg.2 (less H.f1 (by decide) (by decide))
  have G2w : ⟪g 2, x 1 - x 2⟫ < 0 := by rw [wal]; exact sub_neg.2 (less H.g2 (by decide) (by decide))
  have G1w : 0 < ⟪g 1, x 1 - x 2⟫ := by rw [wal]; exact sub_pos.2 (less H.g1 (by decide) (by decide))
  -- the two strict height inequalities
  have dE : ⟪x 2 - x 6, V⟫ < ⟪x 4 - x 6, V⟫ := by
    rw [← sub_pos, ← inner_sub_left, ← ev]
    refine real_inner_self_pos.2 ?_
    rw [hV]; exact sub_ne_zero.2 (H.injective.ne (by decide))
  have row : ⟪m • (x 1 - x 6), V⟫ < ⟪x 3 - x 6, V⟫ := by
    rw [inner_sub_right] at neg
    rw [real_inner_comm V, real_inner_comm V (x 3 - x 6)]; exact sub_neg.1 neg
  have E := (((LargeCoordinates.pos_near (v := x 1 - x 2) (.inl T2)).and ((LargeCoordinates.pos_near (N := -t 1) (v := x 1 - x 2) (.inl (by rw [inner_neg_left]; exact neg_pos.2 T1))).and
      (LargeCoordinates.pos_near (N := -t 0) (v := x 1 - x 2) (.inl (by rw [inner_neg_left]; exact neg_pos.2 T0))))).and
    ((LargeCoordinates.pos_near (N := -f 1) (u := V) (v := x 1 - x 2)
      (.inr ⟨by rw [inner_neg_left, F1, neg_zero], by rw [inner_neg_left]; exact neg_pos.2 F1w⟩)).and ((LargeCoordinates.pos_near (N := -f 0) (v := x 1 - x 2) (.inl (by rw [inner_neg_left]; exact neg_pos.2 F0))).and (LargeCoordinates.pos_near (v := x 1 - x 2) (.inl G0))))).and
    (((LargeCoordinates.pos_near (N := -g 2) (u := V) (v := x 1 - x 2)
      (.inr ⟨by rw [inner_neg_left, G2, neg_zero], by rw [inner_neg_left]; exact neg_pos.2 G2w⟩)).and ((LargeCoordinates.pos_near (GV.lt_or_eq.imp id fun e => ⟨e.symm, G1w⟩)).and (LargeCoordinates.pos_near (v := x 1 - x 2) (.inl Hh)))).and
      ((FullLargeRow.near_lt (v := x 1 - x 2) (.inl dE)).and (FullLargeRow.near_lt (v := x 1 - x 2) (.inl row))))
  obtain ⟨e, ⟨⟨p2, p1, p0⟩, q1, q0, g0⟩, ⟨g2, g1, hp⟩, dE', row'⟩ := E.exists
  obtain ⟨u, hu⟩ : ∃ u, u = V + e • (x 1 - x 2) := ⟨_, rfl⟩
  rw [← hu] at p2 p1 p0 q1 q0 g0 g2 g1 hp dE' row'
  rw [inner_neg_left, neg_pos] at p1 p0 q0
  rw [inner_neg_left, neg_pos] at q1 g2
  have u0 : u ≠ 0 := fun z => by rw [z, inner_zero_right] at p2; exact p2.false
  have O : HasOutline x u ![6, 0, 4, 3, 1] := by
    refine ⟨u0, fun i => ?_⟩
    fin_cases i
    · exact Minimality.TricappedViews.side H.t2 H.t1 p2 p1 6 0
    · exact Minimality.TricappedViews.side H.g0 H.f1 g0 q1 0 4
    · exact Minimality.TricappedViews.side hh H.g2 hp g2 4 3
    · exact Minimality.TricappedViews.side H.g1 H.f0 g1 q0 3 1
    · exact Minimality.TricappedViews.side H.t2 H.t0 p2 p0 1 6
  -- the heights over the tip
  have ht : ∀ n, ⟪x n, u⟫ = ⟪x n - x 6, u⟫ + ⟪x 6, u⟫ := fun n => by rw [inner_sub_left, sub_add_cancel]
  obtain ⟨A, hA⟩ : ∃ A, A = ⟪x 0 - x 6, u⟫ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ⟪x 1 - x 6, u⟫ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ⟪x 2 - x 6, u⟫ := ⟨_, rfl⟩
  have hC : ⟪x 3 - x 6, u⟫ = q 0 0 * A + q 0 1 * B + q 0 2 * D := by rw [X0, comb', hA, hB, hD]
  have hE : ⟪x 4 - x 6, u⟫ = q 1 0 * A + q 1 1 * B + q 1 2 * D := by rw [Y0, comb', hA, hB, hD]
  rw [hE, ← hD] at dE'
  rw [hC, real_inner_smul_left, ← hB] at row'
  have h0 : ⟪x 0, u⟫ = A + ⟪x 6, u⟫ := by rw [hA, ← ht]
  have h1 : ⟪x 1, u⟫ = B + ⟪x 6, u⟫ := by rw [hB, ← ht]
  have h3 : ⟪x 3, u⟫ = q 0 0 * A + q 0 1 * B + q 0 2 * D + ⟪x 6, u⟫ := by rw [← hC, ← ht]
  have h4 : ⟪x 4, u⟫ = q 1 0 * A + q 1 1 * B + q 1 2 * D + ⟪x 6, u⟫ := by rw [← hE, ← ht]
  obtain ⟨C, eC⟩ : ∃ C, C = q 0 0 * A + q 0 1 * B + q 0 2 * D := ⟨_, rfl⟩
  obtain ⟨E', eE⟩ : ∃ E', E' = q 1 0 * A + q 1 1 * B + q 1 2 * D := ⟨_, rfl⟩
  rw [← eC] at h3 row'
  rw [← eE] at h4 dE'
  obtain ⟨T, hT⟩ : ∃ T, T = ⟪x 6, u⟫ := ⟨_, rfl⟩
  rw [← hT] at h0 h1 h3 h4
  have nB : B < C ∨ B < 0 := by
    by_contra! k
    have := le_mul_of_one_le_left k.2 m1
    linarith only [k.1, this, row']
  have rup := fun p hp => hN (LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) O p hp)
  have corner : ∀ {a c : ℝ}, a < c → a + T < c + T := fun h => by linarith only [h]
  have hgt : ∀ {a : ℝ}, 0 < a → T < a + T := fun h => by linarith only [h]
  have hlt : ∀ {a : ℝ}, a < 0 → a + T < T := fun h => by linarith only [h]
  have VT : ∀ i : Fin 5, ⟪x (![6, 0, 4, 3, 1] i), u⟫ = ![T, A + T, E' + T, C + T, B + T] i := fun i => by
    fin_cases i
    exacts [hT.symm, h0, h4, h3, h1]
  have pk : ∀ p : Fin 5, (∀ i, i ≠ p → i ≠ p + 1 → ![T, A + T, E' + T, C + T, B + T] i < ![T, A + T, E' + T, C + T, B + T] (i - 1) ∨
      ![T, A + T, E' + T, C + T, B + T] i < ![T, A + T, E' + T, C + T, B + T] (i + 1)) → False := fun p k =>
    rup p fun i i1 i2 => by rw [VT, VT, VT]; exact k i i1 i2
  have pB : B + T < C + T ∨ B + T < T := nB.imp corner hlt
  by_cases cT : A ≤ 0 ∧ B ≤ 0
  · have pE : E' + T < A + T ∨ E' + T < C + T := by
      by_cases k : E' < A
      · exact .inl (corner k)
      refine .inr (corner (not_le.1 fun c => ?_))
      exact no_peak_tip_capb x0 w0 s0 t0 r0 r1 y1 sr m1 (eE ▸ dE') (eC ▸ row') cT.1 cT.2 (eE ▸ not_lt.1 k)
    have pC : C + T < E' + T ∨ C + T < B + T := by
      by_cases k : C < E'
      · exact .inl (corner k)
      refine .inr (corner (not_le.1 fun c => ?_))
      exact no_peak_tip_capa x0 y0 w0 s0 t0 r0 r1 y1 yw R (eE ▸ dE') cT.1 cT.2 (eE ▸ eC ▸ not_lt.1 k) (eC ▸ c)
    exact pk 0 (LeverPentagon.fin5 (fun k => absurd rfl k) (fun _ k => absurd rfl k) (fun _ _ => pE) (fun _ _ => pC) (fun _ _ => pB))
  have pT : T < B + T ∨ T < A + T := by
    by_cases k : A ≤ 0
    · exact .inl (hgt (not_le.1 fun c => cT ⟨k, c⟩))
    · exact .inr (hgt (not_le.1 k))
  by_cases cA : 0 ≤ A ∧ E' ≤ A
  · have pC : C + T < E' + T ∨ C + T < B + T := by
      by_cases k : C < E'
      · exact .inl (corner k)
      refine .inr (corner (not_le.1 fun c => ?_))
      exact no_peak_base_capa x0 w0 s0 t0 r1 y1 sr m1 al P R Q (eE ▸ dE') (eC ▸ row') (eE ▸ cA.2) (eE ▸ eC ▸ not_lt.1 k) (eC ▸ c)
    exact pk 1 (LeverPentagon.fin5 (fun _ _ => pT) (fun k => absurd rfl k) (fun _ k => absurd rfl k) (fun _ _ => pC) (fun _ _ => pB))
  have pA : A + T < T ∨ A + T < E' + T := by
    by_cases k : A < 0
    · exact .inl (hlt k)
    · exact .inr (corner (not_le.1 fun c => cA ⟨not_lt.1 k, c⟩))
  exact pk 2 (LeverPentagon.fin5 (fun _ _ => pT) (fun _ _ => pA) (fun k => absurd rfl k) (fun _ k => absurd rfl k) (fun _ _ => pB))

theorem _root_.MinimalityExtra.pentagonFromABaseVertexToACapVertex : PentagonFromABaseVertexToACapVertex := by
  intro x q faces hq a b d hab hbd had y1 r1 G hG V hV GV m m1 al Q
  refine or_iff_not_imp_right.2 fun hN => ?_
  obtain ⟨K, hK⟩ : ∃ K, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] a) K := by
    fin_cases a
    exacts [faces {0, 4, 5} (by decide), faces {1, 3, 5} (by decide), faces {2, 3, 4} (by decide)]
  obtain ⟨h, hh⟩ := faces {3, 4, 5} (by decide)
  obtain ⟨t, f, g, H, ⟨c, c0, eG⟩, -⟩ := ShearInThePentagon.solid_with (nine_of_ten faces) hq b hG a hK hab.symm
  have GV' : 0 ≤ ⟪g b, V⟫ := by rw [eG, real_inner_smul_left]; exact mul_nonneg c0.le GV
  exact row_solid (H.perm hab hbd had) (not_perm hab hbd had hN) (top_perm hh a b d hab hbd had) y1 r1 hV GV' m1 al Q

theorem _root_.MinimalityExtra.pentagonFromABaseVertexToACapVertexWithoutFactor : PentagonFromABaseVertexToACapVertexWithoutFactor := by
  intro x q faces hq a b d hab hbd had y1 r1 G hG V hV GV Q
  have := pentagonFromABaseVertexToACapVertex x q faces hq a b d hab hbd had y1 r1 G hG V hV GV 1 le_rfl (by rw [sub_self, zero_mul])
    (by linear_combination Q)
  rwa [one_smul] at this

/-! ## The example -/

/-- The solid of the example. -/
noncomputable def exampleSolid : Fin 7 → ℝ³ := ![!₂[20, 0, 0], !₂[0, 20, 0], !₂[0, 0, 10], !₂[10, 10, 7], !₂[14, 6, 9], !₂[18, 12, 1], !₂[0, 0, 0]]

/-- Its coordinates `q`. -/
noncomputable def exampleq : Fin 3 → Fin 3 → ℝ := ![![1/2, 1/2, 7/10], ![7/10, 3/10, 9/10], ![9/10, 3/5, 1/10]]

theorem example_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
    : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal exampleSolid t m := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  have key : ∀ (s : Finset (Fin 7)) (n : ℝ³), (∀ i ∈ s, ∀ j, (j ∈ s → ⟪n, exampleSolid j⟫ = ⟪n, exampleSolid i⟫) ∧ (j ∉ s → ⟪n, exampleSolid j⟫ < ⟪n, exampleSolid i⟫))
      → ∃ m, IsOuterNormal exampleSolid s m :=
    fun _ n h => ⟨n, h⟩
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ !₂[-1, 0, 0] fun i hi j => ?_
  on_goal 2 => refine key _ !₂[0, -1, 0] fun i hi j => ?_
  on_goal 3 => refine key _ !₂[0, 0, -1] fun i hi j => ?_
  on_goal 4 => refine key _ !₂[-2, 5, 10] fun i hi j => ?_
  on_goal 5 => refine key _ !₂[1, -2, 2] fun i hi j => ?_
  on_goal 6 => refine key _ !₂[1, 1, -10] fun i hi j => ?_
  on_goal 7 => refine key _ !₂[17, 2, 10] fun i hi j => ?_
  on_goal 8 => refine key _ !₂[23, 58, 50] fun i hi j => ?_
  on_goal 9 => refine key _ !₂[-1, 4, 10] fun i hi j => ?_
  on_goal 10 => refine key _ !₂[1, 2, 2] fun i hi j => ?_
  all_goals
    fin_cases hi <;> fin_cases j <;> simp [exampleSolid, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem example_coordinates (i : Fin 3) : ![exampleSolid 3, exampleSolid 4, exampleSolid 5] i - exampleSolid 6
    = ∑ j, exampleq i j • (![exampleSolid 0, exampleSolid 1, exampleSolid 2] j - exampleSolid 6) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [exampleSolid, exampleq, Fin.sum_univ_three] <;> norm_num

/-- All hypotheses of `PentagonFromABaseVertexToACapVertex` hold, with `a = 0`, `b = 1`, `d = 2` and `m = 21 / 20`, and the inequality fails. -/
example : IsLocallyRupert (Finset.univ.image exampleSolid) := by
  have hG : IsOuterNormal exampleSolid {1, 3, 5} !₂[23, 58, 50] := by
    intro i hi j
    fin_cases hi <;> fin_cases j <;> simp [exampleSolid, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  refine (pentagonFromABaseVertexToACapVertex exampleSolid exampleq example_faces example_coordinates 0 1 2 (by decide) (by decide) (by decide)
    (by norm_num [exampleq]) (by norm_num [exampleq]) _ hG _ rfl ?_ (21/20) (by norm_num) (by norm_num [exampleq]) (by norm_num [exampleq])).resolve_left
    (not_le.2 ?_)
  all_goals simp [exampleSolid, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

end PentagonFromABaseVertexToACapVertex

end MinimalityExtra
