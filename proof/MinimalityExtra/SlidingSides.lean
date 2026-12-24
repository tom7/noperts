module

public import MinimalityExtra
public import MinimalityExtra.SidePlanes

/-!
# A shadow with five sides that opens

Proof of `FiveSidedShadowWithSlidingSidesIsFree` and of its two versions for views next to a given view.

The motion is a turn about the view, plus a velocity that is linear in the height, for which the lines `ab` and `de` slide
along themselves (`exists_sliding`). Its velocity at any point is known from its components across these two lines, and
these are the heights above the two planes at `ab` and `de` (`heightAboveSide`). So the conditions for the ends of the other
three sides are inequalities between these heights. Two of them are not assumed, and `row_cd_at_d` and `row_bc_at_c`
derive them, in coordinates on the screen along `ab` and across it.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.SlidingSides

/-- Prove a polynomial identity between inner products, cross products and determinants. -/
local macro "coords" : tactic => `(tactic| (
  simp only [heightAboveSide, det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring))

/-! ## The two rows that follow from the others

Coordinates on the screen: `b` is the origin, the first axis is along `ab` (length `E`), the second is across it,
and `N > 0` is the scale of the second. `g` is `e - d`, with height `k`. The heights of `a`, `c`, `b` above
`b`, `b`, `d` are `p`, `h`, `s`. -/

/-- The row of the side `cd` at `d`. -/
theorem row_cd_at_d {E N p k s gx gy dx dy : ℝ} (hE : 0 < E) (hN : 0 < N) (hp : 0 < p) (hk : 0 < k) (hs : 0 < s)
    (hgy : gy < 0) (hdy : 0 < dy)
    (h1 : 0 < (gx ^ 2 + N * gy ^ 2) * s + k * (gx * dx + N * gy * dy))
    (h2 : (gx ^ 2 + N * gy ^ 2) * (p + s) + k * (gx * (E + dx) + N * gy * dy) < 0) : p * dx < E * s := by
  have hG : 0 < gx ^ 2 + N * gy ^ 2 := by have := mul_pos hN (pow_pos (neg_pos.2 hgy) 2); nlinarith [sq_nonneg gx]
  have h3 : (gx ^ 2 + N * gy ^ 2) * p < k * E * -gx := by linarith
  have hgx : 0 < -gx := by
    by_contra h
    have := mul_nonneg (mul_pos hk hE).le (by linarith : (0:ℝ) ≤ gx)
    nlinarith [mul_pos hG hp]
  by_contra h
  rw [not_lt] at h
  have h4 : 0 < k * N * -gy * dy := by have := neg_pos.2 hgy; positivity
  have h5 : k * -gx * dx < (gx ^ 2 + N * gy ^ 2) * s := by linarith
  have h6 := mul_lt_mul_of_pos_right h5 hp
  have h7 := mul_lt_mul_of_pos_right h3 hs
  have h8 := mul_le_mul_of_nonneg_left h (mul_pos hk hgx).le
  linarith

/-- The row of the side `bc` at `c`. The numbers `P` and `R` are the heights of `c` above the two planes. -/
theorem row_bc_at_c {E N p k s h gx gy dx dy qx qy P R : ℝ} (hE : 0 < E) (hN : 0 < N) (hp : 0 < p) (hk : 0 < k)
    (hs : 0 < s) (hh : 0 < h) (hgy : gy < 0) (hqy : 0 < qy) (hgx : gx < 0)
    (h1 : 0 < (gx ^ 2 + N * gy ^ 2) * s + k * (gx * dx + N * gy * dy))
    (hP : P = E * h + p * qx)
    (hR : R = (gx ^ 2 + N * gy ^ 2) * (h + s) - k * (gx * (qx - dx) + N * gy * (qy - dy)))
    (hqf : 0 < qx * (dy - qy) - qy * (dx - qx)) (hfg : 0 < (dx - qx) * gy - (dy - qy) * gx)
    (hT : 0 < -((dx - qx) * gy - (dy - qy) * gx) * k * P + (dy - qy) * p * R) :
    0 < -(qx * gy - qy * gx) * k * P + qy * p * R := by
  have hG : 0 < gx ^ 2 + N * gy ^ 2 := by have := mul_pos hN (pow_pos (neg_pos.2 hgy) 2); nlinarith [sq_nonneg gx]
  have hgy' := neg_pos.2 hgy
  have hgx' := neg_pos.2 hgx
  -- If `P < 0` then `c` is to the left of `b`, and both terms are positive as soon as `R` is.
  have key : P < 0 → 0 < R → 0 < -(qx * gy - qy * gx) * k * P + qy * p * R := fun h1 h2 => by
    have hqx : 0 < -qx := by
      by_contra h3
      have := mul_nonneg hp.le (by linarith : (0:ℝ) ≤ qx)
      linarith [mul_pos hE hh]
    have h4 : 0 < qx * gy - qy * gx := by linarith [mul_pos hqx hgy', mul_pos hqy hgx']
    linarith [mul_pos (mul_pos h4 hk) (neg_pos.2 h1), mul_pos (mul_pos hqy hp) h2]
  -- If the sides `cd` and `de` make an acute turn, then `R > 0`.
  have hRpos : 0 < gx * (dx - qx) + N * gy * (dy - qy) → 0 < R := fun h1 => by
    rw [hR]; linarith [mul_pos hG (add_pos hh hs), mul_pos hk h1]
  rcases le_or_gt (dy - qy) 0 with hf | hf
  · have h1 : 0 ≤ (dy - qy) * gx := mul_nonneg_of_nonpos_of_nonpos hf hgx.le
    have h2 : dx - qx < 0 := by
      by_contra h
      linarith [mul_nonneg (not_lt.1 h) hgy'.le]
    have h3 : 0 < R := hRpos (by
      linarith [mul_pos hgx' (neg_pos.2 h2), mul_nonneg (mul_pos hN hgy').le (neg_nonneg.2 hf)])
    refine key ?_ h3
    by_contra h4
    linarith [mul_nonneg (mul_pos hfg hk).le (not_lt.1 h4), mul_nonneg (mul_nonneg (neg_nonneg.2 hf) hp.le) h3.le]
  · rcases lt_or_ge P 0 with h1 | h1
    · refine key h1 ?_
      by_contra h2
      have hqx : 0 < -qx := by
        by_contra h3
        have := mul_nonneg hp.le (by linarith : (0:ℝ) ≤ qx)
        linarith [mul_pos hE hh]
      have h4 : 0 < qx * gy - qy * gx := by linarith [mul_pos hqx hgy', mul_pos hqy hgx']
      have h5 : 0 < gx * qx + N * gy * qy := by
        refine pos_of_mul_pos_right (a := k) ?_ hk.le
        rw [hR] at h2
        linarith [mul_pos hG hh]
      refine h2 (hRpos (pos_of_mul_pos_right (a := qx * gy - qy * gx) ?_ h4.le))
      linarith [mul_pos hfg h5, mul_pos hqf hG]
    · refine pos_of_mul_pos_right (a := dy - qy) ?_ hf.le
      linarith [mul_pos hqy hT, mul_nonneg (mul_pos (mul_pos hgy' hqf) hk).le h1]

/-! ## The motion -/

/-- The inner product on the screen, up to the factor `⟪u, u⟫`. -/
noncomputable def scr (u x y : ℝ³) : ℝ := ⟪u, u⟫ * ⟪x, y⟫ - ⟪u, x⟫ * ⟪u, y⟫

theorem scr_eq (u x y : ℝ³) : scr u x y = ⟪cross u x, cross u y⟫ := by unfold scr; coords

theorem scr_self_pos {u m c : ℝ³} (h : det3 m c u ≠ 0) : 0 < scr u m m := by
  rw [scr_eq]
  refine real_inner_self_pos.2 fun h0 => h ?_
  have : det3 m c u = ⟪cross u m, c⟫ := by coords
  rw [this, h0, inner_zero_left]

/-- Coordinates on the screen, along `m` and across it: the determinant. -/
theorem planar (u m x y : ℝ³) : scr u m m * det3 x y u = scr u m x * det3 m y u - det3 m x u * scr u m y := by
  unfold scr; coords

/-- Coordinates on the screen, along `m` and across it: the inner product. -/
theorem scr_mul_scr (u m x y : ℝ³) :
    scr u m m * scr u x y = scr u m x * scr u m y + ⟪u, u⟫ * (det3 m x u * det3 m y u) := by
  -- Lagrange's identity for the vectors `u × m`, `u × x`, and their cross products, which are multiples of `u`.
  have h1 : ∀ p q r : ℝ³, ⟪p, p⟫ * ⟪q, r⟫ = ⟪p, q⟫ * ⟪p, r⟫ + ⟪cross p q, cross p r⟫ := fun p q r => by coords
  have h2 : ∀ x : ℝ³, cross (cross u m) (cross u x) = det3 m x u • u := fun x => by
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> coords
  rw [scr_eq, scr_eq, scr_eq, scr_eq, h1, h2, h2, real_inner_smul_left, real_inner_smul_right]; ring

theorem height_eq (p q u v : ℝ³) : ⟪u, u⟫ * heightAboveSide p q u v =
    ⟪u, v - p⟫ * scr u (q - p) (q - p) - ⟪u, q - p⟫ * scr u (q - p) (v - p) := by
  have : heightAboveSide p q u v = ⟪u, v - p⟫ * ⟪q - p, q - p⟫ - ⟪u, q - p⟫ * ⟪q - p, v - p⟫ := by coords
  rw [this]; unfold scr; ring

/-- The height above the plane at `pq`, measured from `q`. -/
theorem height_eq' (p q u v : ℝ³) : ⟪u, u⟫ * heightAboveSide p q u v =
    ⟪u, v - q⟫ * scr u (q - p) (q - p) - ⟪u, q - p⟫ * scr u (q - p) (v - q) := by
  have h : v - p = (v - q) + (q - p) := by abel
  rw [height_eq, h]; simp only [scr, inner_add_right]; ring

/-- There is a motion for which the lines `ab` and `de` slide along themselves: Its velocity across `ab` at the
point `v` is proportional to the height of `v` above the plane at `ab`, and the same for `de`. -/
theorem exists_sliding (a b d e u : ℝ³) (hK : det3 (e - d) (b - a) u ≠ 0) (h1 : ⟪u, b - a⟫ ≠ 0) (h2 : ⟪u, e - d⟫ ≠ 0) :
    ∃ ω τ : ℝ³, ∀ v : ℝ³,
      det3 (b - a) (cross ω v + τ) u = -(⟪u, u⟫ * heightAboveSide a b u v / ⟪u, b - a⟫) ∧
      det3 (e - d) (cross ω v + τ) u = -(⟪u, u⟫ * heightAboveSide d e u v / ⟪u, e - d⟫) := by
  -- The value of a row for the turn, the velocity `c` per unit of height, and the shift `τ`.
  have row : ∀ m c τ v : ℝ³, det3 m (cross (u + cross u c) v + τ) u =
      ⟪u, u⟫ * ⟪m, v⟫ - ⟪u, m⟫ * ⟪u, v⟫ + ⟪u, v⟫ * det3 m c u + det3 m τ u := fun m c τ v => by coords
  have height : ∀ p q v : ℝ³, heightAboveSide p q u v =
      ⟪u, v - p⟫ * ⟪q - p, q - p⟫ - ⟪u, q - p⟫ * ⟪q - p, v - p⟫ := fun p q v => by coords
  have lin : ∀ m y z : ℝ³, ∀ α β : ℝ, det3 m (α • y + β • z) u = α * det3 m y u + β * det3 m z u :=
    fun m y z α β => by coords
  have self : ∀ m : ℝ³, det3 m m u = 0 := fun m => by coords
  have anti : ∀ m n : ℝ³, det3 m n u = -det3 n m u := fun m n => by coords
  -- Every pair of values of the two rows is taken.
  have solve : ∀ α β : ℝ, ∃ y : ℝ³, det3 (b - a) y u = α ∧ det3 (e - d) y u = β := fun α β => by
    refine ⟨(β / det3 (e - d) (b - a) u) • (b - a) + (-α / det3 (e - d) (b - a) u) • (e - d), ?_, ?_⟩
    · rw [lin, self, anti (b - a) (e - d)]; field_simp; ring
    · rw [lin, self]; field_simp; ring
  obtain ⟨c, hc1, hc2⟩ := solve (⟪u, b - a⟫ - ⟪u, u⟫ * ⟪b - a, b - a⟫ / ⟪u, b - a⟫)
    (⟪u, e - d⟫ - ⟪u, u⟫ * ⟪e - d, e - d⟫ / ⟪u, e - d⟫)
  obtain ⟨τ, ht1, ht2⟩ := solve (⟪u, a⟫ * (⟪u, u⟫ * ⟪b - a, b - a⟫ / ⟪u, b - a⟫) - ⟪u, u⟫ * ⟪b - a, a⟫)
    (⟪u, d⟫ * (⟪u, u⟫ * ⟪e - d, e - d⟫ / ⟪u, e - d⟫) - ⟪u, u⟫ * ⟪e - d, d⟫)
  refine ⟨u + cross u c, τ, fun v => ⟨?_, ?_⟩⟩
  · rw [row, hc1, ht1, height, inner_sub_right u v a, inner_sub_right (b - a) v a]
    field_simp; ring
  · rw [row, hc2, ht2, height, inner_sub_right u v d, inner_sub_right (e - d) v d]
    field_simp; ring

/-- The six rows of the sides `bc`, `cd`, `ea` are positive, and the four rows of the sides `ab` and `de` are zero. Then a
small shift makes all rows positive. -/
theorem exists_motion {a b c d e u : ℝ³} {σ : ℝ} (h : HasSlidingSides a b c d e u σ)
    (hbc : 0 < det3 (b - a) (c - a) u) (hbd : 0 < det3 (b - a) (d - a) u) (hbe : 0 < det3 (b - a) (e - a) u)
    (hcd : 0 < det3 (c - b) (d - b) u) (hde : 0 < det3 (d - c) (e - c) u) (hda : 0 < det3 (e - d) (a - d) u) :
    ∃ ω τ : ℝ³,
      (0 < det3 (b - a) (cross ω a + τ) u ∧ 0 < det3 (b - a) (cross ω b + τ) u) ∧
      (0 < det3 (c - b) (cross ω b + τ) u ∧ 0 < det3 (c - b) (cross ω c + τ) u) ∧
      (0 < det3 (d - c) (cross ω c + τ) u ∧ 0 < det3 (d - c) (cross ω d + τ) u) ∧
      (0 < det3 (e - d) (cross ω d + τ) u ∧ 0 < det3 (e - d) (cross ω e + τ) u) ∧
      (0 < det3 (a - e) (cross ω e + τ) u ∧ 0 < det3 (a - e) (cross ω a + τ) u) := by
  obtain ⟨hK, ⟨hp, hh, hs, hk⟩, hT3, hKa, hKD, hT1⟩ := h
  have hσ : σ ≠ 0 := by rintro rfl; simp at hp
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hu : u ≠ 0 := by rintro rfl; simp at hp
  have hN : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  have hba : ⟪u, a - b⟫ = -⟪u, b - a⟫ := by rw [← inner_neg_right, neg_sub]
  have hz1 : ⟪u, b - a⟫ ≠ 0 := by intro h0; rw [hba, h0] at hp; simp at hp
  have hz2 : ⟪u, e - d⟫ ≠ 0 := by intro h0; rw [h0] at hk; simp at hk
  obtain ⟨ω, τ, hM⟩ := exists_sliding a b d e u hK.ne' hz1 hz2
  -- The product of the heights of `ab` and `de`, which is positive.
  have hZ : 0 < ⟪u, a - b⟫ * ⟪u, e - d⟫ :=
    pos_of_mul_pos_right (a := σ ^ 2) (by linarith [mul_pos hp hk]) hσ2.le
  -- A row in terms of the two heights.
  have plucker : ∀ w y : ℝ³, det3 (e - d) (b - a) u * det3 w y u =
      det3 w (b - a) u * det3 (e - d) y u - det3 w (e - d) u * det3 (b - a) y u := fun w y => by coords
  have rows : ∀ w v : ℝ³, 0 < det3 (b - a) w u * ⟪u, a - b⟫ * heightAboveSide d e u v -
      det3 w (e - d) u * ⟪u, e - d⟫ * heightAboveSide a b u v → 0 < det3 w (cross ω v + τ) u := fun w v hv => by
    refine pos_of_mul_pos_right (a := det3 (e - d) (b - a) u * (⟪u, a - b⟫ * ⟪u, e - d⟫)) ?_ (mul_pos hK hZ).le
    have e1 := (hM v).1
    have e2 := (hM v).2
    have e3 : det3 w (b - a) u = -det3 (b - a) w u := by coords
    have : det3 (e - d) (b - a) u * (⟪u, a - b⟫ * ⟪u, e - d⟫) * det3 w (cross ω v + τ) u = ⟪u, u⟫ *
        (det3 (b - a) w u * ⟪u, a - b⟫ * heightAboveSide d e u v -
          det3 w (e - d) u * ⟪u, e - d⟫ * heightAboveSide a b u v) := by
      rw [mul_right_comm, plucker, e1, e2, e3, hba]; field_simp; ring
    rw [this]; exact mul_pos hN hv
  -- The heights at the ends of the two sides are zero.
  have ha0 : heightAboveSide a b u a = 0 := by coords
  have hb0 : heightAboveSide a b u b = 0 := by coords
  have hd0 : heightAboveSide d e u d = 0 := by coords
  have he0 : heightAboveSide d e u e = 0 := by coords
  -- Multiply with `σ ^ 2`, to have all heights with the factor `σ`.
  have rows' : ∀ w v : ℝ³, 0 < det3 (b - a) w u * (σ * ⟪u, a - b⟫) * (σ * heightAboveSide d e u v) -
      det3 w (e - d) u * (σ * ⟪u, e - d⟫) * (σ * heightAboveSide a b u v) → 0 < det3 w (cross ω v + τ) u :=
    fun w v hv => rows w v (pos_of_mul_pos_right (a := σ ^ 2) (by linarith) hσ2.le)
  have s1 : det3 (b - a) (c - b) u = det3 (b - a) (c - a) u := by coords
  have s2 : det3 (b - a) (a - e) u = -det3 (b - a) (e - a) u := by coords
  have s3 : det3 (a - e) (e - d) u = -det3 (e - d) (a - d) u := by coords
  have s4 : det3 (d - c) (e - d) u = det3 (d - c) (e - c) u := by coords
  -- Coordinates on the screen, along `ab` and across it.
  set m := b - a with hm
  have hE : 0 < scr u m m := scr_self_pos (c := c - a) hbc.ne'
  have hAB : ∀ v : ℝ³, ⟪u, u⟫ * (σ * heightAboveSide a b u v) =
      scr u m m * (σ * ⟪u, v - b⟫) + σ * ⟪u, a - b⟫ * scr u m (v - b) := fun v => by
    rw [hba, mul_left_comm, height_eq', ← hm]; ring
  have hDE : ∀ v : ℝ³, scr u m m * (⟪u, u⟫ * (σ * heightAboveSide d e u v)) =
      (scr u m (e - d) ^ 2 + ⟪u, u⟫ * det3 m (e - d) u ^ 2) * (σ * ⟪u, v - b⟫ + σ * ⟪u, b - d⟫) -
        σ * ⟪u, e - d⟫ * (scr u m (e - d) * (scr u m (v - b) - scr u m (d - b)) +
          ⟪u, u⟫ * det3 m (e - d) u * (det3 m (v - b) u - det3 m (d - b) u)) := fun v => by
    have h1 := scr_mul_scr u m (e - d) (e - d)
    have h2 := scr_mul_scr u m (e - d) (v - d)
    have h3 : scr u m (v - d) = scr u m (v - b) - scr u m (d - b) := by simp only [scr, inner_sub_right]; ring
    have h4 : det3 m (v - d) u = det3 m (v - b) u - det3 m (d - b) u := by coords
    have h5 : ⟪u, v - d⟫ = ⟪u, v - b⟫ + ⟪u, b - d⟫ := by simp only [inner_sub_right]; ring
    have h6 := height_eq d e u v
    rw [h3, h4] at h2
    linear_combination σ * scr u m m * h6 + σ * ⟪u, v - d⟫ * h1 - σ * ⟪u, e - d⟫ * h2 +
      σ * (scr u m (e - d) ^ 2 + ⟪u, u⟫ * det3 m (e - d) u ^ 2) * h5
  have hsb : scr u m (b - b) = 0 := by rw [sub_self]; simp [scr]
  have hsa : scr u m (a - b) = -scr u m m := by rw [hm]; simp only [scr, inner_sub_right]; ring
  have hyb : det3 m (b - b) u = 0 := by coords
  have hya : det3 m (a - b) u = 0 := by rw [hm]; coords
  have hg : det3 m (e - d) u < 0 := by
    have : det3 m (e - d) u = -det3 (e - d) m u := by coords
    linarith
  have hyc : 0 < det3 m (c - b) u := by rw [s1]; exact hbc
  have hyd : 0 < det3 m (d - b) u := by
    have : det3 m (d - b) u = det3 m (d - a) u := by rw [hm]; coords
    rw [this]; exact hbd
  -- The conditions in these coordinates.
  have c1 := mul_pos hE (mul_pos hN hT3)
  rw [hDE, hsb, hyb, sub_self, inner_zero_right] at c1
  have c2 := mul_neg_of_pos_of_neg hE (mul_neg_of_pos_of_neg hN hKa)
  rw [hDE, hsa, hya] at c2
  have c1' : 0 < (scr u m (e - d) ^ 2 + ⟪u, u⟫ * det3 m (e - d) u ^ 2) * (σ * ⟪u, b - d⟫) + σ * ⟪u, e - d⟫ *
      (scr u m (e - d) * scr u m (d - b) + ⟪u, u⟫ * det3 m (e - d) u * det3 m (d - b) u) := by linarith
  have hgx : scr u m (e - d) < 0 := by
    by_contra h0
    have g1 : 0 ≤ (scr u m (e - d) ^ 2 + ⟪u, u⟫ * det3 m (e - d) u ^ 2) * (σ * ⟪u, a - b⟫) := by positivity
    have g2 := mul_nonneg (mul_pos hk hE).le (not_lt.1 h0)
    linarith
  have hcd' : 0 < det3 (d - c) (cross ω d + τ) u := by
    refine rows' _ _ ?_
    have r := row_cd_at_d hE hN hp hk hs hg hyd c1' (by linarith)
    have r1 : ⟪u, u⟫ * (σ * heightAboveSide a b u d) < 0 := by
      have : ⟪u, d - b⟫ = -⟪u, b - d⟫ := by rw [← inner_neg_right, neg_sub]
      rw [hAB, this]; linarith
    have r2 : σ * heightAboveSide a b u d < 0 := by
      by_contra h0
      linarith [mul_nonneg hN.le (not_lt.1 h0)]
    rw [hd0, mul_zero, mul_zero, zero_sub, s4]
    linarith [mul_pos (mul_pos hde hk) (neg_pos.2 r2)]
  have hdc : d - c = (d - b) - (c - b) := by abel
  have xdc : scr u m (d - c) = scr u m (d - b) - scr u m (c - b) := by rw [hdc]; simp only [scr, inner_sub_right]; ring
  have ydc : det3 m (d - c) u = det3 m (d - b) u - det3 m (c - b) u := by coords
  have hbc' : 0 < det3 (c - b) (cross ω c + τ) u := by
    refine rows' _ _ ?_
    have t : 0 < det3 m (d - c) u * (σ * ⟪u, a - b⟫) * (σ * heightAboveSide d e u c) -
        det3 (d - c) (e - d) u * (σ * ⟪u, e - d⟫) * (σ * heightAboveSide a b u c) := by
      linarith [mul_pos hσ2 (sub_pos.2 hT1)]
    have q1 := planar u m (c - b) (d - c)
    have q2 := planar u m (d - c) (e - d)
    have q3 := planar u m (c - b) (e - d)
    have q0 : det3 (c - b) (d - c) u = det3 (c - b) (d - b) u := by coords
    rw [xdc, ydc] at q1 q2
    rw [q0] at q1
    rw [ydc] at t
    have eP := hAB c
    have eR := hDE c
    have hEN := mul_pos hE hN
    have r := row_bc_at_c hE hN hp hk hs hh hg hyc hgx c1' eP eR (by linarith [mul_pos hE hcd])
      (by rw [← q2, s4]; exact mul_pos hE hde)
      (by rw [← q2]; linarith [mul_pos hEN t])
    rw [← q3] at r
    refine pos_of_mul_pos_right (a := scr u m m * ⟪u, u⟫) ?_ hEN.le
    linarith
  -- The six rows, and the shift.
  obtain ⟨L, hL⟩ := Minimality.Split.exists_large
    (![det3 (b - a) (cross ω a + τ) u, det3 (b - a) (cross ω b + τ) u, det3 (c - b) (cross ω b + τ) u,
      det3 (c - b) (cross ω c + τ) u, det3 (d - c) (cross ω c + τ) u, det3 (d - c) (cross ω d + τ) u,
      det3 (e - d) (cross ω d + τ) u, det3 (e - d) (cross ω e + τ) u, det3 (a - e) (cross ω e + τ) u,
      det3 (a - e) (cross ω a + τ) u] : Fin 10 → ℝ)
    (fun i => det3 ((![b - a, b - a, c - b, c - b, d - c, d - c, e - d, e - d, a - e, a - e] : Fin 10 → ℝ³) i)
      ((b - a) - (e - d)) u) (by
    have z1 : 0 < det3 (b - a) ((b - a) - (e - d)) u := by
      have : det3 (b - a) ((b - a) - (e - d)) u = det3 (e - d) (b - a) u := by coords
      rw [this]; exact hK
    have z2 : 0 < det3 (e - d) ((b - a) - (e - d)) u := by
      have : det3 (e - d) ((b - a) - (e - d)) u = det3 (e - d) (b - a) u := by coords
      rw [this]; exact hK
    have za := (hM a).1
    have zb := (hM b).1
    have zd := (hM d).2
    have ze := (hM e).2
    rw [ha0, mul_zero, zero_div, neg_zero] at za
    rw [hb0, mul_zero, zero_div, neg_zero] at zb
    rw [hd0, mul_zero, zero_div, neg_zero] at zd
    rw [he0, mul_zero, zero_div, neg_zero] at ze
    intro i
    fin_cases i
    · exact Or.inr ⟨za, z1⟩
    · exact Or.inr ⟨zb, z1⟩
    · refine Or.inl (rows' _ _ ?_)
      rw [hb0, mul_zero, mul_zero, sub_zero]
      exact mul_pos (mul_pos hyc hp) hT3
    · exact Or.inl hbc'
    · refine Or.inl (rows' _ _ ?_)
      linarith [mul_pos hσ2 (sub_pos.2 hT1)]
    · exact Or.inl hcd'
    · exact Or.inr ⟨zd, z2⟩
    · exact Or.inr ⟨ze, z2⟩
    · refine Or.inl (rows' _ _ ?_)
      rw [he0, mul_zero, mul_zero, zero_sub, s3]
      linarith [mul_pos (mul_pos hda hk) hKD]
    · refine Or.inl (rows' _ _ ?_)
      rw [ha0, mul_zero, mul_zero, sub_zero, s2]
      linarith [mul_pos (mul_pos hbe hp) (neg_pos.2 hKa)])
  have add : ∀ w v : ℝ³, det3 w (cross (L • ω) v + (L • τ + ((b - a) - (e - d)))) u =
      L * det3 w (cross ω v + τ) u + det3 w ((b - a) - (e - d)) u := fun w v => by coords
  exact ⟨L • ω, L • τ + ((b - a) - (e - d)), by simp only [add]; exact
    ⟨⟨hL 0, hL 1⟩, ⟨hL 2, hL 3⟩, ⟨hL 4, hL 5⟩, ⟨hL 6, hL 7⟩, hL 8, hL 9⟩⟩

/-! ## Points in a pentagon -/

/-- A point `x` that is strictly on the left of the five sides of a closed polygon is strictly inside a triangle of three of
the corners. -/
theorem exists_triangle {ι : Type*} (r : ι → ℝ³) (x u : ℝ³) (i₀ i₁ i₂ i₃ i₄ : ι)
    (h01 : 0 < det3 (r i₁ - r i₀) (x - r i₀) u) (h12 : 0 < det3 (r i₂ - r i₁) (x - r i₁) u)
    (h23 : 0 < det3 (r i₃ - r i₂) (x - r i₂) u) (h34 : 0 < det3 (r i₄ - r i₃) (x - r i₃) u)
    (h40 : 0 < det3 (r i₀ - r i₄) (x - r i₄) u) :
    ∃ i j k : ι, 0 < det3 (r j - r i) (r k - r i) u ∧ 0 < det3 (r j - r i) (x - r i) u ∧
      0 < det3 (r k - r j) (x - r j) u ∧ 0 < det3 (r i - r k) (x - r k) u := by
  set D : ι → ι → ℝ := fun i j => det3 (r j - r i) (x - r i) u with hD
  have anti : ∀ i j, D i j = -D j i := fun i j => by simp only [hD]; coords
  have pl : ∀ i j k l, D i j * D k l - D i k * D j l + D i l * D j k = 0 := fun i j k l => by simp only [hD]; coords
  have tri : ∀ i j k, 0 < D i j → 0 < D j k → 0 < D k i → ∃ i j k : ι, 0 < det3 (r j - r i) (r k - r i) u ∧
      0 < det3 (r j - r i) (x - r i) u ∧ 0 < det3 (r k - r j) (x - r j) u ∧
      0 < det3 (r i - r k) (x - r k) u := fun i j k h1 h2 h3 => by
    have : det3 (r j - r i) (r k - r i) u = D i j + D j k + D k i := by simp only [hD]; coords
    exact ⟨i, j, k, by rw [this]; positivity, h1, h2, h3⟩
  change 0 < D i₀ i₁ at h01
  change 0 < D i₁ i₂ at h12
  change 0 < D i₂ i₃ at h23
  change 0 < D i₃ i₄ at h34
  change 0 < D i₄ i₀ at h40
  have a04 := anti i₀ i₄
  have a02 := anti i₀ i₂
  have a03 := anti i₀ i₃
  have a14 := anti i₁ i₄
  have a13 := anti i₁ i₃
  have a24 := anti i₂ i₄
  rcases lt_trichotomy (D i₀ i₂) 0 with h | h | h
  · exact tri i₀ i₁ i₂ h01 h12 (by linarith)
  · -- `x` is on the diagonal `02`.
    have h30 : 0 < D i₃ i₀ := by
      refine pos_of_mul_pos_right (a := D i₁ i₂) ?_ h12.le
      have := pl i₀ i₁ i₂ i₃
      rw [h, a03] at this; linarith [mul_pos h01 h23]
    rcases lt_or_ge 0 (D i₁ i₃) with h13 | h13
    · exact tri i₀ i₁ i₃ h01 h13 h30
    · refine tri i₁ i₂ i₄ h12 ?_ ?_
      · refine pos_of_mul_pos_right (a := D i₀ i₁) ?_ h01.le
        have := pl i₀ i₁ i₂ i₄
        rw [h, a04] at this; linarith [mul_pos h40 h12]
      · refine pos_of_mul_pos_right (a := D i₃ i₀) ?_ h30.le
        have := pl i₀ i₁ i₃ i₄
        rw [a03, a04, a14] at this
        linarith [mul_pos h01 h34, mul_nonneg h40.le (neg_nonneg.2 h13)]
  · rcases lt_trichotomy (D i₀ i₃) 0 with h' | h' | h'
    · exact tri i₀ i₂ i₃ h h23 (by linarith)
    · -- `x` is on the diagonal `03`.
      rcases lt_or_ge 0 (D i₂ i₄) with h24 | h24
      · exact tri i₀ i₂ i₄ h h24 h40
      · refine tri i₁ i₃ i₄ ?_ h34 ?_
        · refine pos_of_mul_pos_right (a := D i₄ i₀) ?_ h40.le
          have := pl i₀ i₁ i₃ i₄
          rw [h', a04] at this; linarith [mul_pos h01 h34]
        · refine pos_of_mul_pos_right (a := D i₀ i₂) ?_ h.le
          have := pl i₀ i₁ i₂ i₄
          rw [a04, a14] at this
          linarith [mul_pos h40 h12, mul_nonneg h01.le (neg_nonneg.2 h24)]
    · exact tri i₀ i₃ i₄ h' h34 h40

/-! ## The theorems -/

theorem _root_.MinimalityExtra.fiveSidedShadowWithSlidingSidesIsFree : FiveSidedShadowWithSlidingSidesIsFree := by
  intro V a b c d e u σ ha hb hc hd he h1 h2 h3 h4 h5 h
  have hu : u ≠ 0 := by rintro rfl; simpa using h.2.1.1
  suffices hf : FreeAt V u from ⟨hf, SidePlanes.isLocallyRupert_of_freeAt hu hf⟩
  obtain ⟨hK, ⟨hp, hh, hs, hk⟩, hT3, hKa, hKD, hT1⟩ := id h
  -- The conditions imply that the five corners are different.
  have hab : a ≠ b := by rintro rfl; simp at hp
  have hbc : b ≠ c := by rintro rfl; simp at hh
  have hbd : b ≠ d := by rintro rfl; simp at hs
  have hde : d ≠ e := by rintro rfl; simp at hk
  have hbe : b ≠ e := by
    rintro rfl
    have : heightAboveSide d b u b = 0 := by coords
    rw [this, mul_zero] at hT3; exact hT3.false
  have hae : a ≠ e := by
    rintro rfl
    have : heightAboveSide a b u a = 0 := by coords
    rw [this, mul_zero] at hKD; exact hKD.false
  have inner_split : ∀ x y z : ℝ³, σ * ⟪u, x - z⟫ = σ * ⟪u, x - y⟫ + σ * ⟪u, y - z⟫ := fun x y z => by
    simp only [inner_sub_right]; ring
  have had : a ≠ d := by
    rintro rfl
    have := inner_split a b a
    rw [sub_self, inner_zero_right, mul_zero] at this; linarith
  have hcd : c ≠ d := by
    rintro rfl
    have := inner_split c b c
    rw [sub_self, inner_zero_right, mul_zero] at this; linarith
  have hce : c ≠ e := by
    rintro rfl
    have e1 : heightAboveSide d c u c = 0 := by coords
    have e2 : det3 (d - c) (c - d) u = 0 := by coords
    rw [e1, e2] at hT1; simp at hT1
  have hac : a ≠ c := by
    rintro rfl
    have e1 : heightAboveSide a b u a = 0 := by coords
    rw [e1, mul_zero] at hT1
    have e2 := h1 d hd had.symm hbd.symm
    have hσ : σ ≠ 0 := by rintro rfl; simp at hp
    have e3 := mul_pos (by positivity : 0 < σ ^ 2) hT1
    linarith [mul_pos (mul_pos e2 hp) (neg_pos.2 hKa)]
  obtain ⟨ω, τ, ⟨a1, b0⟩, ⟨b1, c0⟩, ⟨c1, d0⟩, ⟨d1, e0⟩, e1, a0⟩ := exists_motion h (h1 c hc hac.symm hbc.symm)
    (h1 d hd had.symm hbd.symm) (h1 e he hae.symm hbe.symm) (h2 d hd hbd.symm hcd.symm) (h3 e he hce.symm hde.symm)
    (h4 a ha had hae)
  have turn : ∀ x y z : ℝ³, det3 (z - y) (x - y) u = det3 (y - x) (z - x) u := fun x y z => by coords
  refine ⟨ω, τ, fun x hx => ?_⟩
  by_cases xa : x = a
  · subst xa
    exact Or.inl ⟨e, he, b, hb, h1 e he hae.symm hbe.symm, a1, a0⟩
  by_cases xb : x = b
  · subst xb
    exact Or.inl ⟨a, ha, c, hc, h2 a ha hab hac, b1, b0⟩
  by_cases xc : x = c
  · subst xc
    exact Or.inl ⟨b, hb, d, hd, h3 b hb hbc hbd, c1, c0⟩
  by_cases xd : x = d
  · subst xd
    exact Or.inl ⟨c, hc, e, he, h4 c hc hcd hce, d1, d0⟩
  by_cases xe : x = e
  · subst xe
    exact Or.inl ⟨d, hd, a, ha, h5 d hd hde had.symm, e1, e0⟩
  obtain ⟨i, j, k, t⟩ := exists_triangle (fun v : V => (v : ℝ³)) x u ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨e, he⟩
    (h1 x hx xa xb) (h2 x hx xb xc) (h3 x hx xc xd) (h4 x hx xd xe) (h5 x hx xe xa)
  exact Or.inr ⟨i, i.2, j, j.2, k, k.2, t⟩

/-- The conditions hold at all views next to a view where they hold. -/
theorem eventually_hasSlidingSides {a b c d e u : ℝ³} {σ : ℝ} (h : HasSlidingSides a b c d e u σ) (w : ℝ³) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, HasSlidingSides a b c d e (u + t • w) σ := by
  have cd : ∀ x y : ℝ³, Continuous fun t : ℝ => det3 x y (u + t • w) := fun x y => by
    have : ∀ t : ℝ, det3 x y (u + t • w) = det3 x y u + t * det3 x y w := fun t => by coords
    simp only [this]; fun_prop
  have ci : ∀ x : ℝ³, Continuous fun t : ℝ => ⟪u + t • w, x⟫ := fun x => by fun_prop
  have ch : ∀ x y z : ℝ³, Continuous fun t : ℝ => heightAboveSide x y (u + t • w) z := fun x y z => by
    have : ∀ t : ℝ, heightAboveSide x y (u + t • w) z = heightAboveSide x y u z + t * heightAboveSide x y w z :=
      fun t => by coords
    simp only [this]; fun_prop
  have key : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → f 0 < g 0 → ∀ᶠ t : ℝ in 𝓝[>] 0, f t < g t :=
    fun f g hf hg h0 => nhdsWithin_le_nhds (hf.continuousAt.eventually_lt hg.continuousAt h0)
  have h0 : HasSlidingSides a b c d e (u + (0 : ℝ) • w) σ := by rwa [zero_smul, add_zero]
  obtain ⟨hK, ⟨hp, hh, hs, hk⟩, hT3, hKa, hKD, hT1⟩ := h0
  have z : Continuous fun _ : ℝ => (0 : ℝ) := continuous_const
  have m := fun {f : ℝ → ℝ} (hf : Continuous f) => (continuous_const (y := σ)).mul hf
  filter_upwards [key _ _ z (cd _ _) hK, key _ _ z (m (ci _)) hp, key _ _ z (m (ci _)) hh, key _ _ z (m (ci _)) hs,
    key _ _ z (m (ci _)) hk, key _ _ z (m (ch _ _ _)) hT3, key _ _ (m (ch _ _ _)) z hKa, key _ _ z (m (ch _ _ _)) hKD,
    key _ _ (((cd _ _).mul (ci _)).mul (ch _ _ _)) (((cd _ _).mul (ci _)).mul (ch _ _ _)) hT1]
    with t t1 t2 t3 t4 t5 t6 t7 t8 t9
  exact ⟨t1, ⟨t2, t3, t4, t5⟩, t6, t7, t8, t9⟩

theorem _root_.MinimalityExtra.slidingSidesNextToAViewIsLocallyRupert : SlidingSidesNextToAViewIsLocallyRupert := by
  intro V a b c d e u w σ ha hb hc hd he hside h
  have side : ∀ s ∈ [(a, b), (b, c), (c, d), (d, e), (e, a)], ∀ᶠ t : ℝ in 𝓝[>] 0, IsStrictSide V s.1 s.2 (u + t • w) :=
    fun s hs => by
    refine (Finset.eventually_all V).2 fun v hv => ?_
    by_cases h1 : v = s.1
    · exact Eventually.of_forall fun _ h => absurd h1 h
    by_cases h2 : v = s.2
    · exact Eventually.of_forall fun _ _ h => absurd h2 h
    have e : ∀ t : ℝ, det3 (s.2 - s.1) (v - s.1) (u + t • w) =
        det3 (s.2 - s.1) (v - s.1) u + t * det3 (s.2 - s.1) (v - s.1) w := fun t => by coords
    rcases hside s hs v hv h1 h2 with h3 | ⟨h3, h4⟩
    · have hcont : Continuous fun t : ℝ =>
          det3 (s.2 - s.1) (v - s.1) u + t * det3 (s.2 - s.1) (v - s.1) w := by fun_prop
      have := (hcont.continuousAt (x := 0)).eventually_const_lt (by simpa using h3)
      filter_upwards [nhdsWithin_le_nhds this] with t ht _ _
      rw [e]; exact ht
    · filter_upwards [self_mem_nhdsWithin] with t ht _ _
      rw [e, h3, zero_add]; exact mul_pos ht h4
  simp only [List.forall_mem_cons] at side
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := side
  obtain ⟨t, t1, t2, t3, t4, t5, t6⟩ :=
    (s1.and (s2.and (s3.and (s4.and (s5.and (eventually_hasSlidingSides h w)))))).exists
  exact (fiveSidedShadowWithSlidingSidesIsFree V a b c d e _ σ ha hb hc hd he t1 t2 t3 t4 t5 t6).2

theorem _root_.MinimalityExtra.slidingSideWithVerticesOverItIsLocallyRupert :
    SlidingSideWithVerticesOverItIsLocallyRupert := by
  intro V a b c d e u σ τ ha hb hc hd he h1 h2 h3 h4 h5 h
  refine slidingSidesNextToAViewIsLocallyRupert V a b c d e u (-τ • cross (b - a) u) σ ha hb hc hd he ?_ h
  simp only [List.forall_mem_cons]
  refine ⟨fun v hv va vb => ?_, fun v hv x y => Or.inl (h2 v hv x y), fun v hv x y => Or.inl (h3 v hv x y),
    fun v hv x y => Or.inl (h4 v hv x y), fun v hv x y => Or.inl (h5 v hv x y), by simp⟩
  rcases h1 v hv va vb with h6 | ⟨t, ht, α, β, -, -, hαβ, hv'⟩
  · exact Or.inl h6
  · have hv2 : v - a = β • (b - a) - t • u := by
      have : v = α • a + β • b - t • u := by rw [hv']; abel
      rw [this, show α = 1 - β by linarith]; module
    refine Or.inr ⟨by simp only [hv2]; coords, ?_⟩
    have e1 : det3 (b - a) (v - a) (-τ • cross (b - a) u) = τ * t * ⟪cross (b - a) u, cross (b - a) u⟫ := by
      rw [hv2]; coords
    refine lt_of_lt_of_eq (mul_pos ht (real_inner_self_pos.2 fun h0 => h.1.ne' ?_)) e1.symm
    have : det3 (e - d) (b - a) u = ⟪cross (b - a) u, e - d⟫ := by coords
    rw [this, h0, inner_zero_left]

end MinimalityExtra.SlidingSides
