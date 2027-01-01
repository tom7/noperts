module

public import MinimalityExtra.ShearInThePentagon
public import MinimalityExtra.CappedOctahedron.Statements3

/-!
# A pivot motion in a quadrilateral

The solid has seven vertices, `x 6` is the tip and `p l = x l - x 6`. Let `x (3 + l) - x 6 = ∑ m, q l m • p m`. For independent `p i`, `p j`, `p k` and `t > 0`, the view is `t • p i + p j + e • p k` with a small `e > 0`.
On the screen with the axes `p i`, `p k` the vertices `x i`, `x k`, `x (3 + i)`, `x j` are the corners of a convex quadrilateral, and the tip, `x (3 + j)` and `x (3 + k)` are inside.

- `inside_quadrilateral`: a point strictly inside the quadrilateral is strictly inside one of five triangles.
- `gram`: the velocities at the corners at `e = 0`, computed from the Gram matrix.
- `margins`: all eight margins at the corners are positive for a small shift `d`.
- `pivot_screen`: the motion, for points named in the order corner, corner, corner, corner, tip, hidden, hidden.
- `pivotInAQuadrilateral`: the theorem of `MinimalityExtra`.
- `pivot_example`: a solid with rational coordinates satisfying all hypotheses.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Filter

namespace MinimalityExtra.PivotInTheQuadrilateral

open MinimalityExtra.ShearInThePentagon

/-- A point strictly inside the quadrilateral with the corners `S 0 = (1, 0)`, `S 1 = (0, 1)`, `S 2`, `S 3` is strictly inside a triangle of corners, or, if it is on both diagonals, inside the triangle of
the tip `S 4 = (0, 0)`, `S 1`, `S 2`. -/
theorem inside_quadrilateral (S : Fin 7 → ℝ × ℝ) (h0 : S 0 = (1, 0)) (h1 : S 1 = (0, 1)) (h4 : S 4 = (0, 0)) (z : Fin 7)
    (X2 : 0 < (S 2).2) (Q1 : (S 3).1 < 0)
    (e1 : 0 < cr (S 1 - S 0) (S z - S 0)) (e2 : 0 < cr (S 2 - S 1) (S z - S 1)) (e3 : 0 < cr (S 3 - S 2) (S z - S 2)) (e4 : 0 < cr (S 0 - S 3) (S z - S 3))
    (k1 : 0 < cr (S 2 - S 1) (S 0 - S 1)) (k3 : 0 < cr (S 1 - S 0) (S 3 - S 0)) :
    ∃ a b c, 0 < cr (S b - S a) (S z - S a) ∧ 0 < cr (S c - S b) (S z - S b) ∧ 0 < cr (S a - S c) (S z - S c) := by
  have fl : ∀ a b : Fin 7, cr (S a - S b) (S z - S b) = -cr (S b - S a) (S z - S a) := fun a b => by
    simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
  rcases lt_trichotomy (cr (S 2 - S 0) (S z - S 0)) 0 with h | h | h
  · exact ⟨0, 1, 2, e1, e2, by rw [fl]; linarith⟩
  swap
  · exact ⟨0, 2, 3, h, e3, e4⟩
  rcases lt_trichotomy (cr (S 3 - S 1) (S z - S 1)) 0 with k | k | k
  · exact ⟨1, 2, 3, e2, e3, by rw [fl]; linarith⟩
  swap
  · exact ⟨0, 1, 3, e1, k, e4⟩
  rw [h0] at e1 h k1 k3
  rw [h1] at e1 e2 k k1 k3
  simp only [cr, Prod.fst_sub, Prod.snd_sub] at e1 e2 h k k1 k3
  obtain ⟨v, hv⟩ : ∃ v, v = (S z).2 / (S 2).2 := ⟨_, rfl⟩
  have z2 : (S z).2 = v * (S 2).2 := by rw [hv, div_mul_cancel₀ _ X2.ne']
  have z1 : (S z).1 = 1 + v * ((S 2).1 - 1) := by
    refine mul_right_cancel₀ X2.ne' ?_
    rw [z2] at h; linear_combination -h
  have v1 : v < 1 := by
    have : 0 < (1 - v) * (((S 2).1 - 0) * (0 - 1) - ((S 2).2 - 1) * (1 - 0)) := by rw [z1, z2] at e2; linear_combination e2
    linarith [pos_of_mul_pos_left this k1.le]
  obtain ⟨w, hw⟩ : ∃ w, w = (S z).1 / (S 3).1 := ⟨_, rfl⟩
  have y1 : (S z).1 = w * (S 3).1 := by rw [hw, div_mul_cancel₀ _ Q1.ne]
  have y2 : (S z).2 = 1 + w * ((S 3).2 - 1) := by
    refine mul_right_cancel₀ Q1.ne ?_
    rw [y1] at k; linear_combination k
  have w0 : 0 < w := by
    have : 0 < w * ((0 - 1) * ((S 3).2 - 0) - (1 - 0) * ((S 3).1 - 1)) := by rw [y1, y2] at e1; linear_combination e1
    exact pos_of_mul_pos_left this k3.le
  have zneg : (S z).1 < 0 := by rw [y1]; exact mul_neg_of_pos_of_neg w0 Q1
  refine ⟨4, 1, 2, ?_, ?_, ?_⟩
  · rw [h4, h1]; simp [cr]; linarith
  · rw [h1]; simp only [cr, Prod.fst_sub, Prod.snd_sub]; linarith
  · have e : cr (S 4 - S 2) (S z - S 2) = (1 - v) * (S 2).2 := by
      rw [h4]; simp only [cr, Prod.fst_sub, Prod.snd_sub]; rw [z1, z2]; ring
    rw [e]; exact mul_pos (sub_pos.2 v1) X2

/-- **The velocities at the corners at the limit view**, from the Gram matrix `pp, …, rr` of `p i`, `p j`, `p k`. The corner `x (3 + i)` is `a • p i + b • p j + c • p k`. -/
theorem gram (pp pq pr qq qr rr t a b c dP dQ dR dX AA AB BB AC BC CU m n L M w h b2 a2 b1 a1 pX qX rX : ℝ)
    (hP : dP = t * pp + pq) (hQ : dQ = t * pq + qq) (hR : dR = t * pr + qr) (hX : dX = a * dP + b * dQ + c * dR)
    (hpX : pX = a * pp + b * pq + c * pr) (hqX : qX = a * pq + b * qq + c * qr)
    (hAA : AA = pp - 2 * pq + qq) (hBB : BB = pp - 2 * pr + rr) (hAB : AB = pp - pr - pq + qr)
    (hAC : AC = pp - pX - pq + qX) (hBC : BC = pp - pX - pr + rX) (hCU : CU = dP - dX) (hm : m = dP - dQ) (hn : n = dP - dR)
    (m0 : m ≠ 0) (n0 : n ≠ 0) (t1 : 1 + t ≠ 0)
    (hL : L = (AA * CU / m - AC) / (1 + t)) (hM : M = BC - BB * CU / n) (hw : w = -(AA * n / m - AB) / (1 + t)) (hh : h = AB - BB * m / n)
    (hb2 : b2 = (pp - pq) / m) (ha2 : a2 = pp - b2 * dP) (hb1 : b1 = (rr + (a2 + b2 * dR - pr) - pr) / n) (ha1 : a1 = -pr - b1 * dP) :
    (a2 + b2 * dP - pp = 0 ∧ a2 + b2 * dQ - pq = 0 ∧ a2 + b2 * dR - pr = w ∧ a2 + b2 * dX - pX = -L) ∧
      (a1 + b1 * dP + pr = 0 ∧ a1 + b1 * dR + rr = -w ∧ a1 + b1 * dQ + qr = h ∧ a1 + b1 * dX + rX = M + L) := by
  have em : dQ = dP - m := by rw [hm]; ring
  have en : dR = dP - n := by rw [hn]; ring
  have e2 : b2 * m = pp - pq := by rw [hb2, div_mul_cancel₀ _ m0]
  have v2P : a2 + b2 * dP - pp = 0 := by rw [ha2]; ring
  have v2Q : a2 + b2 * dQ - pq = 0 := by rw [ha2, em]; linear_combination -e2
  have PB : (1 + t) * (pp - pr) = AB + n := by rw [hAB, hn, hP, hR]; ring
  have PA : (1 + t) * (pp - pq) = AA + m := by rw [hAA, hm, hP, hQ]; ring
  have eb2 : b2 = (AA + m) / ((1 + t) * m) := by
    rw [eq_div_iff (mul_ne_zero t1 m0)]; linear_combination (1 + t) * e2 + PA
  have v2R : a2 + b2 * dR - pr = w := by
    have : a2 + b2 * dR - pr = pp - pr - b2 * n := by rw [ha2, en]; ring
    rw [this, hw, eb2]
    have k : pp - pr = (AB + n) / (1 + t) := by
      rw [eq_div_iff t1]; linear_combination PB
    rw [k]; field_simp; ring
  have eb1 : b1 + b2 = BB / n := by
    rw [hb1, v2R, eq_div_iff n0, add_mul, div_mul_cancel₀ _ n0]
    have : w = pp - pr - b2 * n := by rw [← v2R, ha2, en]; ring
    rw [this, hBB]; ring
  have eb1' : b1 = BB / n - b2 := by rw [← eb1]; ring
  have v1P : a1 + b1 * dP + pr = 0 := by rw [ha1]; ring
  have v1R : a1 + b1 * dR + rr = -w := by
    have e : b1 * n = rr + w - pr := by rw [hb1, v2R, div_mul_cancel₀ _ n0]
    rw [ha1, en]; linear_combination -e
  have PC : (1 + t) * (pp - pX) = AC + CU := by rw [hAC, hCU, hX, hpX, hqX, hP, hQ, hR]; ring
  have v2X : a2 + b2 * dX - pX = -L := by
    have : a2 + b2 * dX - pX = (pp - pX) - b2 * CU := by rw [ha2, hCU]; ring
    have k : pp - pX = (AC + CU) / (1 + t) := by rw [eq_div_iff t1]; linear_combination PC
    rw [this, k, hL, eb2]; field_simp; ring
  have v1Q : a1 + b1 * dQ + qr = h := by
    have e : b1 * m = BB / n * m - (pp - pq) := by rw [eb1']; linear_combination -e2
    rw [ha1, em, hh, hAB, mul_div_right_comm]; linear_combination -e
  have v1X : a1 + b1 * dX + rX = M + L := by
    have : a1 + b1 * dX + rX = (rX - pr) - b1 * CU := by rw [ha1, hCU]; ring
    have k : rX - pr = BC - (pp - pX) := by rw [hBC]; ring
    have k' : pp - pX = -L + b2 * CU := by
      have : a2 + b2 * dX - pX = (pp - pX) - b2 * CU := by rw [ha2, hCU]; ring
      linear_combination v2X - this
    rw [this, k, k', hM, eb1']; ring
  exact ⟨⟨v2P, v2Q, v2R, v2X⟩, v1P, v1R, v1Q, v1X⟩

/-- **The eight margins** at the corners, for the velocities shifted by `d`. -/
theorem margins {t a b c w h L M : ℝ} (t0 : 0 < t) (c0 : 0 < c) (c1 : c < 1) (conv : a < t * (b + c - 1)) (w0 : w < 0) (h0 : 0 < h)
    (hal : 0 < M + (1 + (a + t * (1 - b)) / c) * L) (hbe : 0 < M + (1 + (t * b - a) / (1 - c)) * L) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ vP vR vX vQ : ℝ × ℝ, vP = (-2 * d, d) → vR = (-w - 2 * d, w + d) → vX = (M + L - 2 * d, -L + d) → vQ = (h - 2 * d, d) →
      (0 < cr (-1, 1) vP ∧ 0 < cr (1 + t, 0) vP) ∧ (0 < cr (a - t * b, c - 1) vR ∧ 0 < cr (-1, 1) vR) ∧
        (0 < cr (-t - (a - t * b), -c) vX ∧ 0 < cr (a - t * b, c - 1) vX) ∧ (0 < cr (1 + t, 0) vQ ∧ 0 < cr (-t - (a - t * b), -c) vQ) := by
  have ev : ∀ f : ℝ → ℝ, Continuous f → 0 < f 0 → ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < f d := fun f hf h =>
    (hf.continuousAt.eventually_const_lt h).filter_mono nhdsWithin_le_nhds
  have c1' : 0 < 1 - c := sub_pos.2 c1
  have E1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < (a - t * b) * (w + d) - (c - 1) * (-w - 2 * d) := by
    refine ev _ (by fun_prop) ?_
    have : 0 < (-w) * (t * b - a + (1 - c)) := mul_pos (neg_pos.2 w0) (by linarith [mul_pos t0 c1'])
    linear_combination this
  have E2 : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < (-t - (a - t * b)) * (-L + d) - (-c) * (M + L - 2 * d) := by
    refine ev _ (by fun_prop) ?_
    have : 0 < c * (M + (1 + (a + t * (1 - b)) / c) * L) := mul_pos c0 hal
    have e : c * (M + (1 + (a + t * (1 - b)) / c) * L) = c * M + (c + (a + t * (1 - b))) * L := by field_simp
    linear_combination this + e
  have E3 : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < (a - t * b) * (-L + d) - (c - 1) * (M + L - 2 * d) := by
    refine ev _ (by fun_prop) ?_
    have : 0 < (1 - c) * (M + (1 + (t * b - a) / (1 - c)) * L) := mul_pos c1' hbe
    have e : (1 - c) * (M + (1 + (t * b - a) / (1 - c)) * L) = (1 - c) * M + ((1 - c) + (t * b - a)) * L := by
      have := c1'.ne'
      field_simp
    linear_combination this + e
  have E4 : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < (-t - (a - t * b)) * d - (-c) * (h - 2 * d) := by
    refine ev _ (by fun_prop) ?_
    have := mul_pos c0 h0
    linear_combination this
  have E5 : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < -(w + d) - (-w - 2 * d) + (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
    linarith
  filter_upwards [E1, E2, E3, E4, E5, self_mem_nhdsWithin] with d h1 h2 h3 h4 h5 (hd : 0 < d)
  intro vP vR vX vQ eP eR eX eQ
  have t1 : 0 < (1 + t) * d := mul_pos (by linarith) hd
  rw [eP, eR, eX, eQ]
  simp only [cr]
  refine ⟨⟨by linarith, by linear_combination t1⟩, ⟨h1, by linarith⟩, ⟨h2, h3⟩, by linear_combination t1, h4⟩

theorem det_base (P Q R : ℝ³) (t e : ℝ) : Minimality.det3 P R (t • P + Q + e • R) = -Minimality.det3 P Q R := by
  simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **The motion.** The points `y 0`, `y 1`, `y 2`, `y 3` are the corners, `y 4` is the tip, and `y 5`, `y 6` are hidden. `P`, `Q`, `R` are the edges from the tip to `y 0`, `y 3`, `y 1`. -/
theorem pivot_screen (y : Fin 7 → ℝ³) (P Q R : ℝ³) (t a b c r d e l s f : ℝ)
    (h0 : y 0 - y 4 = P) (h1 : y 1 - y 4 = R) (h3 : y 3 - y 4 = Q) (h2 : y 2 - y 4 = a • P + b • Q + c • R)
    (h5 : y 5 - y 4 = r • P + d • Q + e • R) (h6 : y 6 - y 4 = l • P + s • Q + f • R) (hD : Minimality.det3 P Q R ≠ 0)
    (t0 : 0 < t) (c0 : 0 < c) (c1 : c < 1) (conv : a < t * (b + c - 1))
    (hY : 0 < e ∧ (r - t * d) + e < 1 ∧ (t * b - a) * (e - 1) < (r - t * d) * (1 - c) ∧ (a + t * (1 - b)) * e < (r - t * d + t) * c)
    (hZ : 0 < f ∧ (l - t * s) + f < 1 ∧ (t * b - a) * (f - 1) < (l - t * s) * (1 - c) ∧ (a + t * (1 - b)) * f < (l - t * s + t) * c)
    (U A B C : ℝ³) (hU : U = t • P + Q) (hA : A = P - Q) (hB : B = P - R) (hC : C = P - (a • P + b • Q + c • R))
    (m0 : 0 < ⟪A, U⟫) (n0 : 0 < ⟪B, U⟫) (row : ⟪B, B⟫ * ⟪A, U⟫ / ⟪B, U⟫ < ⟪A, B⟫)
    (L M : ℝ) (hL : L = (⟪A, A⟫ * ⟪C, U⟫ / ⟪A, U⟫ - ⟪A, C⟫) / (1 + t)) (hM : M = ⟪B, C⟫ - ⟪B, B⟫ * ⟪C, U⟫ / ⟪B, U⟫)
    (hal : 0 < M + (1 + (a + t * (1 - b)) / c) * L) (hbe : 0 < M + (1 + (t * b - a) / (1 - c)) * L) :
    IsLocallyRupert (Finset.univ.image y) := by
  have t1 : 0 < 1 + t := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = -(⟪A, A⟫ * ⟪B, U⟫ / ⟪A, U⟫ - ⟪A, B⟫) / (1 + t) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = ⟪A, B⟫ - ⟪B, B⟫ * ⟪A, U⟫ / ⟪B, U⟫ := ⟨_, rfl⟩
  have h0' : 0 < h := by rw [hh]; exact sub_pos.2 row
  have w0 : w < 0 := by
    have AA : 0 < ⟪A, A⟫ := real_inner_self_pos.2 fun k => by rw [k, inner_zero_left] at m0; exact lt_irrefl _ m0
    have BB : 0 ≤ ⟪B, B⟫ := real_inner_self_nonneg
    have AB : 0 < ⟪A, B⟫ := (div_nonneg (mul_nonneg BB m0.le) n0.le).trans_lt row
    have k : ⟪B, B⟫ * ⟪A, U⟫ < ⟪A, B⟫ * ⟪B, U⟫ := (div_lt_iff₀ n0).1 row
    have cs : ⟪A, B⟫ * ⟪A, B⟫ ≤ ⟪A, A⟫ * ⟪B, B⟫ := real_inner_mul_inner_self_le A B
    have : ⟪A, B⟫ * (⟪A, B⟫ * ⟪A, U⟫) < ⟪A, B⟫ * (⟪A, A⟫ * ⟪B, U⟫) := by
      have a1 := mul_le_mul_of_nonneg_right cs m0.le
      have a2 := mul_lt_mul_of_pos_left k AA
      linear_combination a1 + a2
    have : ⟪A, B⟫ < ⟪A, A⟫ * ⟪B, U⟫ / ⟪A, U⟫ := (lt_div_iff₀ m0).2 (lt_of_mul_lt_mul_left this AB.le)
    rw [hw]; exact div_neg_of_neg_of_pos (by linarith) t1
  obtain ⟨b2, hb2⟩ : ∃ z, z = (⟪P, P⟫ - ⟪P, Q⟫) / ⟪A, U⟫ := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ z, z = ⟪P, P⟫ - b2 * ⟪P, U⟫ := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ z, z = (⟪R, R⟫ + (a2 + b2 * ⟪R, U⟫ - ⟪P, R⟫) - ⟪P, R⟫) / ⟪B, U⟫ := ⟨_, rfl⟩
  obtain ⟨a1, ha1⟩ : ∃ z, z = -⟪P, R⟫ - b1 * ⟪P, U⟫ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = a • P + b • Q + c • R := ⟨_, rfl⟩
  have PU : ⟪P, U⟫ = t * ⟪P, P⟫ + ⟪P, Q⟫ := by rw [hU, inner_add_right, real_inner_smul_right]
  have QU : ⟪Q, U⟫ = t * ⟪P, Q⟫ + ⟪Q, Q⟫ := by rw [hU, inner_add_right, real_inner_smul_right, real_inner_comm P Q]
  have RU : ⟪R, U⟫ = t * ⟪P, R⟫ + ⟪Q, R⟫ := by
    rw [hU, inner_add_right, real_inner_smul_right, real_inner_comm P R, real_inner_comm Q R]
  have XU : ⟪X, U⟫ = a * ⟪P, U⟫ + b * ⟪Q, U⟫ + c * ⟪R, U⟫ := by
    simp only [hX, inner_add_left, real_inner_smul_left]
  have PX : ⟪P, X⟫ = a * ⟪P, P⟫ + b * ⟪P, Q⟫ + c * ⟪P, R⟫ := by
    simp only [hX, inner_add_right, real_inner_smul_right]
  have QX : ⟪Q, X⟫ = a * ⟪P, Q⟫ + b * ⟪Q, Q⟫ + c * ⟪Q, R⟫ := by
    simp only [hX, inner_add_right, real_inner_smul_right, real_inner_comm P Q]
  rw [← hX] at hC h2
  have G := gram ⟪P, P⟫ ⟪P, Q⟫ ⟪P, R⟫ ⟪Q, Q⟫ ⟪Q, R⟫ ⟪R, R⟫ t a b c ⟪P, U⟫ ⟪Q, U⟫ ⟪R, U⟫ ⟪X, U⟫ ⟪A, A⟫ ⟪A, B⟫ ⟪B, B⟫ ⟪A, C⟫ ⟪B, C⟫ ⟪C, U⟫ ⟪A, U⟫ ⟪B, U⟫
    L M w h b2 a2 b1 a1 ⟪P, X⟫ ⟪Q, X⟫ ⟪R, X⟫ PU QU RU XU PX QX
    (by simp only [hA, inner_sub_left, inner_sub_right, real_inner_comm P Q]; ring)
    (by simp only [hB, inner_sub_left, inner_sub_right, real_inner_comm P R]; ring)
    (by simp only [hA, hB, inner_sub_left, inner_sub_right, real_inner_comm P Q]; ring)
    (by simp only [hA, hC, inner_sub_left, inner_sub_right, real_inner_comm P Q]; ring)
    (by simp only [hB, hC, inner_sub_left, inner_sub_right, real_inner_comm P R]; ring)
    (by rw [hC, inner_sub_left]) (by rw [hA, inner_sub_left]) (by rw [hB, inner_sub_left])
    m0.ne' n0.ne' t1.ne' hL hM hw hh hb2 ha2 hb1 ha1
  obtain ⟨⟨g1, g2, g3, g4⟩, g5, g6, g7, g8⟩ := G
  have E := (margins t0 c0 c1 conv w0 h0' hal hbe).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))
  obtain ⟨δ, mg, -⟩ := E.exists
  obtain ⟨V, hV⟩ : ∃ V : ℝ → ℝ³ → ℝ × ℝ, V = fun ε B => (a1 - 2 * δ + b1 * ⟪B, U + ε • R⟫ + ⟪R, B⟫, a2 + δ + b2 * ⟪B, U + ε • R⟫ - ⟪P, B⟫) := ⟨_, rfl⟩
  have at0 : ∀ B : ℝ³, V 0 B = (a1 + b1 * ⟪B, U⟫ + ⟪R, B⟫ - 2 * δ, a2 + b2 * ⟪B, U⟫ - ⟪P, B⟫ + δ) := fun B => by
    simp only [hV, zero_smul, add_zero]; congr 1 <;> ring
  have vP : V 0 P = (-2 * δ, δ) := by rw [at0, real_inner_comm P R, g5, g1]; congr 1 <;> ring
  have vR : V 0 R = (-w - 2 * δ, w + δ) := by
    rw [at0, g6, g3]
  have vX : V 0 X = (M + L - 2 * δ, -L + δ) := by rw [at0, g8, g4]
  have vQ : V 0 Q = (h - 2 * δ, δ) := by rw [at0, real_inner_comm Q R, g7, g2, zero_add]
  have M0 := mg _ _ _ _ vP vR vX vQ
  obtain ⟨S, hS⟩ : ∃ S : ℝ → Fin 7 → ℝ × ℝ, S = fun ε =>
      ![(1, 0), (0, 1), (a - t * b, c - ε * b), (-t, -ε), (0, 0), (r - t * d, e - ε * d), (l - t * s, f - ε * s)] := ⟨_, rfl⟩
  have S0 : ∀ ε, S ε 0 = (1, 0) := fun ε => by rw [hS]; rfl
  have S1 : ∀ ε, S ε 1 = (0, 1) := fun ε => by rw [hS]; rfl
  have S2 : ∀ ε, S ε 2 = (a - t * b, c - ε * b) := fun ε => by rw [hS]; rfl
  have S3 : ∀ ε, S ε 3 = (-t, -ε) := fun ε => by rw [hS]; rfl
  have S4 : ∀ ε, S ε 4 = (0, 0) := fun ε => by rw [hS]; rfl
  have S5 : ∀ ε, S ε 5 = (r - t * d, e - ε * d) := fun ε => by rw [hS]; rfl
  have S6 : ∀ ε, S ε 6 = (l - t * s, f - ε * s) := fun ε => by rw [hS]; rfl
  have ev : ∀ g : ℝ → ℝ, Continuous g → 0 < g 0 → ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < g ε := fun g hg h => hg.continuousAt.eventually_const_lt h
  have cV : ∀ B : ℝ³, Continuous fun ε => V ε B := fun B => by rw [hV]; fun_prop
  have cS : ∀ m, Continuous fun ε => S ε m := fun m => by
    rw [hS]; fin_cases m <;> exact Continuous.prodMk (by fun_prop) (by fun_prop)
  have cc : ∀ g g' : ℝ → ℝ × ℝ, Continuous g → Continuous g' → Continuous fun ε => cr (g ε) (g' ε) := fun g g' hg hg' => by
    unfold cr; fun_prop
  have edge : ∀ i j k : Fin 7, 0 < cr (S 0 j - S 0 i) (S 0 k - S 0 i) → ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < cr (S ε j - S ε i) (S ε k - S ε i) := fun i j k h =>
    ev _ (cc _ _ ((cS j).sub (cS i)) ((cS k).sub (cS i))) h
  have vel : ∀ (i j : Fin 7) (B : ℝ³), 0 < cr (S 0 j - S 0 i) (V 0 B) → ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < cr (S ε j - S ε i) (V ε B) := fun i j B h =>
    ev _ (cc _ _ ((cS j).sub (cS i)) (cV B)) h
  have d10 : S 0 1 - S 0 0 = (-1, 1) := by rw [S1, S0]; ext <;> simp
  have d21 : S 0 2 - S 0 1 = (a - t * b, c - 1) := by rw [S2, S1]; ext <;> simp
  have d32 : S 0 3 - S 0 2 = (-t - (a - t * b), -c) := by rw [S3, S2]; ext <;> simp
  have d03 : S 0 0 - S 0 3 = (1 + t, 0) := by rw [S0, S3]; ext <;> simp
  obtain ⟨⟨P1, P2⟩, ⟨R1, R2⟩, ⟨X1, X2⟩, Q1, Q2⟩ := M0
  have hidden : ∀ (z : Fin 7) (xi et : ℝ), S 0 z = (xi, et) → 0 < et ∧ xi + et < 1 ∧ (t * b - a) * (et - 1) < xi * (1 - c) ∧ (a + t * (1 - b)) * et < (xi + t) * c →
      ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < cr (S ε 1 - S ε 0) (S ε z - S ε 0) ∧ 0 < cr (S ε 2 - S ε 1) (S ε z - S ε 1) ∧
        0 < cr (S ε 3 - S ε 2) (S ε z - S ε 2) ∧ 0 < cr (S ε 0 - S ε 3) (S ε z - S ε 3) := by
    intro z xi et hz ⟨k1, k2, k3, k4⟩
    refine (edge 0 1 z ?_).and ((edge 1 2 z ?_).and ((edge 2 3 z ?_).and (edge 3 0 z ?_)))
    · rw [d10, hz, S0]; simp only [cr, Prod.fst_sub, Prod.snd_sub]; linarith
    · rw [d21, hz, S1]; simp only [cr, Prod.fst_sub, Prod.snd_sub]; linear_combination k3
    · rw [d32, hz, S2]; simp only [cr, Prod.fst_sub, Prod.snd_sub, zero_mul, sub_zero]; linear_combination k4
    · rw [d03, hz, S3]; simp only [cr, Prod.fst_sub, Prod.snd_sub, neg_zero, sub_zero]
      have := mul_pos t1 k1; linear_combination this
  have HY := hidden 5 _ _ (by rw [S5, zero_mul, sub_zero]) hY
  have HZ := hidden 6 _ _ (by rw [S6, zero_mul, sub_zero]) hZ
  have K1 := edge 1 2 0 (by
    rw [d21, S0, S1]; simp only [cr, Prod.fst_sub, Prod.snd_sub]; linarith [mul_pos t0 (sub_pos.2 c1)])
  have K2 := edge 2 3 1 (by
    rw [d32, S1, S2]; simp only [cr, Prod.fst_sub, Prod.snd_sub, zero_mul, sub_zero]; linear_combination conv)
  have K3 := edge 0 1 3 (by
    rw [d10, S3, S0]; simp only [cr, Prod.fst_sub, Prod.snd_sub, neg_zero, sub_zero]; linarith)
  have K4 := edge 3 0 2 (by
    rw [d03, S2, S3]; simp only [cr, Prod.fst_sub, Prod.snd_sub, zero_mul, sub_zero, neg_zero]
    have := mul_pos t1 c0; linear_combination this)
  have W1 := vel 0 1 P (by rw [d10, vP]; rw [vP] at P1; exact P1)
  have W2 := vel 3 0 P (by rw [d03, vP]; rw [vP] at P2; exact P2)
  have W3 := vel 1 2 R (by rw [d21, vR]; rw [vR] at R1; exact R1)
  have W4 := vel 0 1 R (by rw [d10, vR]; rw [vR] at R2; exact R2)
  have W5 := vel 2 3 X (by rw [d32, vX]; rw [vX] at X1; exact X1)
  have W6 := vel 1 2 X (by rw [d21, vX]; rw [vX] at X2; exact X2)
  have W7 := vel 3 0 Q (by rw [d03, vQ]; rw [vQ] at Q1; exact Q1)
  have W8 := vel 2 3 Q (by rw [d32, vQ]; rw [vQ] at Q2; exact Q2)
  have Xup : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < c - ε * b := ev _ (by fun_prop) (by simpa using c0)
  have All := HY.and (HZ.and (K1.and (K2.and (K3.and (K4.and (W1.and (W2.and (W3.and (W4.and (W5.and (W6.and (W7.and (W8.and Xup)))))))))))))
  obtain ⟨ε, ⟨⟨y1, y2, y3, y4⟩, ⟨z1, z2, z3, z4⟩, k1, k2, k3, k4, w1, w2, w3, w4, w5, w6, w7, w8, xup⟩, (ε0 : 0 < ε)⟩ :=
    ((All.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  obtain ⟨u, hu⟩ : ∃ u, u = U + ε • R := ⟨_, rfl⟩
  have hDu : Minimality.det3 P R u ≠ 0 := by
    rw [hu, hU, det_base]; exact neg_ne_zero.2 hD
  have chart : ∀ m, y m - y 4 = (S ε m).1 • P + (S ε m).2 • R + (![0, 0, b, 1, 0, d, s] m) • u := fun m => by
    have eQ : Q = u - t • P - ε • R := by rw [hu, hU]; module
    fin_cases m
    · change y 0 - y 4 = (S ε 0).1 • P + (S ε 0).2 • R + (0 : ℝ) • u; rw [h0, S0]; simp
    · change y 1 - y 4 = (S ε 1).1 • P + (S ε 1).2 • R + (0 : ℝ) • u; rw [h1, S1]; simp
    · change y 2 - y 4 = (S ε 2).1 • P + (S ε 2).2 • R + b • u; rw [h2, hX, S2, eQ]; module
    · change y 3 - y 4 = (S ε 3).1 • P + (S ε 3).2 • R + (1 : ℝ) • u; rw [h3, S3, eQ]; module
    · change y 4 - y 4 = (S ε 4).1 • P + (S ε 4).2 • R + (0 : ℝ) • u; rw [sub_self, S4]; simp
    · change y 5 - y 4 = (S ε 5).1 • P + (S ε 5).2 • R + d • u; rw [h5, S5, eQ]; module
    · change y 6 - y 4 = (S ε 6).1 • P + (S ε 6).2 • R + s • u; rw [h6, S6, eQ]; module
  refine hasMotionForScreen y 4 P R u hDu (S ε) (fun m => V ε (y m - y 4)) _ chart (a1 - 2 * δ) b2 (-1) (-b1) (a2 + δ)
    (fun m => by simp only [hV, hu]; ring) (fun m => by simp only [hV, hu]; ring) fun m => ?_
  have corner : ∀ (m m0 m1 : Fin 7) (B : ℝ³), y m - y 4 = B → 0 < cr (S ε m1 - S ε m) (S ε m0 - S ε m) → 0 < cr (S ε m1 - S ε m) (V ε B) → 0 < cr (S ε m - S ε m0) (V ε B) →
      (∃ m0 m1, 0 < cr (S ε m1 - S ε m) (S ε m0 - S ε m) ∧ 0 < cr (S ε m1 - S ε m) (V ε (y m - y 4)) ∧ 0 < cr (S ε m - S ε m0) (V ε (y m - y 4))) ∨
        (∃ a b c, 0 < cr (S ε b - S ε a) (S ε m - S ε a) ∧ 0 < cr (S ε c - S ε b) (S ε m - S ε b) ∧ 0 < cr (S ε a - S ε c) (S ε m - S ε c)) :=
    fun m m0 m1 B e q1 q2 q3 => .inl ⟨m0, m1, q1, by rw [e]; exact q2, by rw [e]; exact q3⟩
  have X2' : 0 < (S ε 2).2 := by rw [S2]; exact xup
  have Q1' : (S ε 3).1 < 0 := by rw [S3]; exact neg_neg_of_pos t0
  fin_cases m
  · exact corner 0 3 1 P h0 k3 w1 w2
  · exact corner 1 0 2 R h1 k1 w3 w4
  · exact corner 2 1 3 X (h2.trans rfl) k2 w5 w6
  · exact corner 3 2 0 Q h3 k4 w7 w8
  · refine .inr ⟨0, 1, 3, ?_, ?_, ?_⟩ <;> change 0 < cr _ (S ε 4 - _)
    · rw [S0, S1, S4]; simp only [cr, Prod.fst_sub, Prod.snd_sub]; linarith
    · rw [S1, S3, S4]; simp only [cr, Prod.fst_sub, Prod.snd_sub]; linarith
    · rw [S0, S3, S4]; simp only [cr, Prod.fst_sub, Prod.snd_sub]
      have := mul_pos t1 ε0; linear_combination ε0
  · exact .inr (inside_quadrilateral (S ε) (S0 ε) (S1 ε) (S4 ε) 5 X2' Q1' y1 y2 y3 y4 k1 k3)
  · exact .inr (inside_quadrilateral (S ε) (S0 ε) (S1 ε) (S4 ε) 6 X2' Q1' z1 z2 z3 z4 k1 k3)

theorem _root_.MinimalityExtra.pivotInAQuadrilateral : PivotInAQuadrilateral := by
  intro x q hq i j k hD t t0 c0 c1 conv hid U A B C hU hA hB hC m0 n0 row L M hL hM hal hbe
  have D : Minimality.det3 (![x 0, x 1, x 2] i - x 6) (![x 0, x 1, x 2] j - x 6) (![x 0, x 1, x 2] k - x 6) ≠ 0 := by
    intro e; refine hD (Eq.trans ?_ e)
    simp only [MinimalityExtra.det3, Minimality.det3, Minimality.cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hij : i ≠ j := fun h => D (by rw [h]; simp [Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]; ring)
  have hjk : j ≠ k := fun h => D (by rw [h]; simp [Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]; ring)
  have hik : i ≠ k := fun h => D (by rw [h]; simp [Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]; ring)
  have coord : ∀ l, ![x 3, x 4, x 5] l - x 6 = q l i • (![x 0, x 1, x 2] i - x 6) + q l j • (![x 0, x 1, x 2] j - x 6) + q l k • (![x 0, x 1, x 2] k - x 6) := fun l => by
    have u : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → (Finset.univ : Finset (Fin 3)) = {i, j, k} := by decide
    rw [hq l, u i j k hij hjk hik, Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]), Finset.sum_singleton, add_assoc]
  obtain ⟨y, hy⟩ : ∃ y : Fin 7 → ℝ³, y = ![![x 0, x 1, x 2] i, ![x 0, x 1, x 2] k, ![x 3, x 4, x 5] i, ![x 0, x 1, x 2] j, x 6, ![x 3, x 4, x 5] j, ![x 3, x 4, x 5] k] := ⟨_, rfl⟩
  have im : Finset.univ.image y = Finset.univ.image x := by
    obtain ⟨σ, hσ⟩ : ∃ σ : Fin 7 → Fin 7, σ = ![i.castLE (by omega), k.castLE (by omega), Fin.castLE (by omega) (Fin.natAdd 3 i), j.castLE (by omega), 6,
        Fin.castLE (by omega) (Fin.natAdd 3 j), Fin.castLE (by omega) (Fin.natAdd 3 k)] := ⟨_, rfl⟩
    have l0 : ∀ i : Fin 3, ![x 0, x 1, x 2] i = x (i.castLE (by omega)) := fun i => by fin_cases i <;> rfl
    have l3 : ∀ i : Fin 3, ![x 3, x 4, x 5] i = x (Fin.castLE (by omega) (Fin.natAdd 3 i)) := fun i => by fin_cases i <;> rfl
    have yx : y = x ∘ σ := by
      funext m
      rw [hy, hσ, Function.comp]
      fin_cases m
      exacts [l0 i, l0 k, l3 i, l0 j, rfl, l3 j, l3 k]
    have surj : Function.Surjective σ := by
      have u : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ∀ m : Fin 7, ∃ n : Fin 7, ![i.castLE (by omega), k.castLE (by omega), Fin.castLE (by omega) (Fin.natAdd 3 i), j.castLE (by omega), 6,
          Fin.castLE (by omega) (Fin.natAdd 3 j), Fin.castLE (by omega) (Fin.natAdd 3 k)] n = (m : Fin 7) := by decide
      rw [hσ]; exact u i j k hij hjk hik
    rw [yx, ← Finset.image_image, Finset.image_univ_of_surjective surj]
  rw [← im]
  refine pivot_screen y (![x 0, x 1, x 2] i - x 6) (![x 0, x 1, x 2] j - x 6) (![x 0, x 1, x 2] k - x 6) t (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k)
    (by rw [hy]; rfl) (by rw [hy]; rfl) (by rw [hy]; rfl) (by rw [hy]; exact coord i) (by rw [hy]; exact coord j) (by rw [hy]; exact coord k)
    D t0 c0 c1 conv (hid j (.inl rfl)) (hid k (.inr rfl)) U A B C hU
    (by rw [hA, sub_sub_sub_cancel_right]) (by rw [hB, sub_sub_sub_cancel_right]) (by rw [hC, ← coord i, sub_sub_sub_cancel_right]) m0 n0 row L M hL hM hal hbe

/-- The vertices of the example: the tip at `0`, and `q = ((7, 8, 9), (9, 2, 8), (10, 9, 1)) / 10`. -/
noncomputable def example7 : Fin 7 → ℝ³ :=
  ![!₂[8, 0, 0], !₂[-1, 10, 0], !₂[-1, 0, 11], !₂[39/10, 8, 99/10], !₂[31/5, 2, 44/5], !₂[7, 9, 11/10], !₂[0, 0, 0]]

/-- **The hypotheses are satisfiable**: `i = 1`, `j = 0`, `k = 2` and `t = 101 / 100`. -/
theorem pivot_example : IsLocallyRupert (Finset.univ.image example7) := by
  have ip : ∀ a b c d e f : ℝ, ⟪(!₂[a, b, c] : ℝ³), !₂[d, e, f]⟫ = a * d + b * e + c * f := fun a b c d e f => by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  refine MinimalityExtra.pivotInAQuadrilateral example7 ![![7/10, 8/10, 9/10], ![9/10, 2/10, 8/10], ![1, 9/10, 1/10]] ?_ 1 0 2 ?_
    (101/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    !₂[-101/100 + 8, 101/10, 0] !₂[-9, 10, 0] !₂[0, 10, -11] !₂[-1 - 31/5, 8, -44/5] ?_ ?_ ?_ ?_ ?_ ?_ ?_ _ _ rfl rfl ?_ ?_
  · intro l
    ext n
    fin_cases l <;> fin_cases n <;> simp [example7, Fin.sum_univ_three] <;> norm_num
  · simp [example7, MinimalityExtra.det3]
  · rintro l (rfl | rfl) <;> norm_num
  iterate 4 (ext n; fin_cases n <;> simp [example7] <;> norm_num)
  all_goals simp only [ip]; norm_num

end MinimalityExtra.PivotInTheQuadrilateral
