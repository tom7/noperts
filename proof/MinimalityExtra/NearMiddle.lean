module

public import MinimalityExtra.NearGeometry
import Mathlib.Data.List.GetD

/-!
# The row of a point over the middle of a side

Two vertices `a`, `b` of a polytope span a line that supports the outer shadow, and a third vertex `w` lies over the middle of the side `a b`: seen along
the side, `w` is behind the line or on it. Then `w` is not extreme, so a fit does not give a row for `w` directly. `middle_row` shows that the row holds
nevertheless if the rotation is small: a small rotation cannot bring `w` closer to the line without making the width of the
inner shadow between `a b` and the opposite vertex `c` too large. The rotation has no effect of first order on this width, and `scalar_tilt` compares the
terms of second order.

`rowsMidOk` is the test of the rows of a table with such points. The certificates and their test (`MinimalityExtra.NearPack`) do not change.
-/

@[expose] public section

namespace MinimalityExtra.NearCover

open Noperts Matrix

/-- **The tilt of a wall.** `C`, `S`, `0` are the products of a direction `m` with three orthogonal vectors `N`, `D`, `f`, and `N'`, `S'`, `F` those of the
turned direction. The factors `ν`, `δ`, `φ` are the inverse squares of the lengths, so `sq` says that both directions have the same length. If the
turned segment (`h1`) and the turned point (`h2`) do not leave the strip of width `C`, then the tilt `S` does not increase. -/
theorem scalar_tilt {ν δ φ e C S N' S' F : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ) (heN : 0 ≤ e * N')
    (sq : ν * N' ^ 2 + δ * S' ^ 2 + φ * F ^ 2 = ν * C ^ 2 + δ * S ^ 2) (h1 : N' + |F| ≤ C) (h2 : N' + e * N' + S' ≤ C)
    (small : φ * |F| + δ * max S' 0 < ν * (C + N')) : S' ≤ S := by
  by_contra hlt
  rw [not_le] at hlt
  have hF := abs_nonneg F
  have hF2 : F ^ 2 = |F| * |F| := by rw [← sq_abs]; ring
  have hNC : N' ≤ C := by linarith
  have key : (C - N') * (ν * (C + N')) = δ * (S' ^ 2 - S ^ 2) + φ * (|F| * |F|) := by rw [← hF2]; linarith
  have g1 : φ * (|F| * |F|) ≤ φ * |F| * (C - N') := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hF) hφ
  rcases le_or_gt S' 0 with h0 | h0
  · rw [max_eq_right h0, mul_zero, add_zero] at small
    have g2 : 0 < δ * (S ^ 2 - S' ^ 2) := mul_pos hδ (by nlinarith only [hlt, h0])
    rcases (sub_nonneg.mpr hNC).eq_or_lt with h | h
    · have hF0 : |F| = 0 := le_antisymm (by linarith) hF
      rw [← h, hF0] at key
      linarith
    · linarith only [key, g1, g2, mul_lt_mul_of_pos_left small h]
  · rw [max_eq_left h0.le] at small
    have h : 0 < C - N' := by linarith
    have g2 : δ * (S' ^ 2 - S ^ 2) ≤ δ * S' * (C - N') := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith only [heN, h2, h0, sq_nonneg S]) hδ.le
    linarith only [key, g1, g2, mul_lt_mul_of_pos_left small h]

/-- The length of a vector in terms of its products with three orthogonal vectors. -/
theorem sq_eq_of_orthogonal {N D f : Fin 3 → ℝ} (hND : N ⬝ᵥ D = 0) (hNf : N ⬝ᵥ f = 0) (hDf : D ⬝ᵥ f = 0) (hN : 0 < N ⬝ᵥ N) (hD : 0 < D ⬝ᵥ D)
    (hf : 0 < f ⬝ᵥ f) (m : Fin 3 → ℝ) :
    m ⬝ᵥ m = (N ⬝ᵥ N)⁻¹ * (m ⬝ᵥ N) ^ 2 + (D ⬝ᵥ D)⁻¹ * (m ⬝ᵥ D) ^ 2 + (f ⬝ᵥ f)⁻¹ * (m ⬝ᵥ f) ^ 2 := by
  have h : (Matrix.of ![(N ⬝ᵥ N)⁻¹ • N, (D ⬝ᵥ D)⁻¹ • D, (f ⬝ᵥ f)⁻¹ • f]) * (Matrix.of ![N, D, f])ᵀ = 1 := by
    ext i j
    have e : ((Matrix.of ![(N ⬝ᵥ N)⁻¹ • N, (D ⬝ᵥ D)⁻¹ • D, (f ⬝ᵥ f)⁻¹ • f]) * (Matrix.of ![N, D, f])ᵀ) i j =
        ![(N ⬝ᵥ N)⁻¹ • N, (D ⬝ᵥ D)⁻¹ • D, (f ⬝ᵥ f)⁻¹ • f] i ⬝ᵥ ![N, D, f] j := rfl
    rw [e]
    fin_cases i <;> fin_cases j <;>
      simp [hND, hNf, hDf, dotProduct_comm D N, dotProduct_comm f N, dotProduct_comm f D, hN.ne', hD.ne', hf.ne']
  have h' := mul_eq_one_comm.mp h
  have k : m ⬝ᵥ m = m ⬝ᵥ (((Matrix.of ![N, D, f])ᵀ * Matrix.of ![(N ⬝ᵥ N)⁻¹ • N, (D ⬝ᵥ D)⁻¹ • D, (f ⬝ᵥ f)⁻¹ • f]) *ᵥ m) := by rw [h', one_mulVec]
  rw [k]
  simp only [dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val, Pi.smul_apply,
    smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
/-- **The row of a point over the middle of a side.** `m` is a direction of the screen, `a` and `b` have the same level in this direction (`hmf`),
and `2 w = a + b + D + e N` with `N = a + b - 2 c`, `e ≥ 0`, where `N`, `D` and `a - b` are orthogonal. The copy turned by
`A` and shifted by `T` stays below the level of `a`, `b` and above the level of `c`. If `A` is close to the identity (`small`), then `w` does not
move outwards. -/
theorem middle_row {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ orthogonalGroup (Fin 3) ℝ) {a b c w N D f m T : Fin 3 → ℝ} {e : ℝ}
    (eN : N = a + b - (2 : ℝ) • c) (ef : f = a - b) (ew : (2 : ℝ) • w = a + b + D + e • N) (he : 0 ≤ e)
    (hND : N ⬝ᵥ D = 0) (hNf : N ⬝ᵥ f = 0) (hDf : D ⬝ᵥ f = 0) (hN : 0 < N ⬝ᵥ N) (hD : 0 < D ⬝ᵥ D) (hf : 0 < f ⬝ᵥ f)
    (hmf : m ⬝ᵥ a = m ⬝ᵥ b) (ha' : m ⬝ᵥ (A *ᵥ a + T) ≤ m ⬝ᵥ a) (hb' : m ⬝ᵥ (A *ᵥ b + T) ≤ m ⬝ᵥ a)
    (hw' : m ⬝ᵥ (A *ᵥ w + T) ≤ m ⬝ᵥ a) (hc' : m ⬝ᵥ c ≤ m ⬝ᵥ (A *ᵥ c + T)) (heN : 0 ≤ e * (m ⬝ᵥ (A *ᵥ N)))
    (small : (f ⬝ᵥ f)⁻¹ * |m ⬝ᵥ (A *ᵥ f)| + (D ⬝ᵥ D)⁻¹ * max (m ⬝ᵥ (A *ᵥ D)) 0 < (N ⬝ᵥ N)⁻¹ * (m ⬝ᵥ N + m ⬝ᵥ (A *ᵥ N))) :
    m ⬝ᵥ (A *ᵥ w + T) ≤ m ⬝ᵥ w := by
  have hO : A * Aᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp hA
  have t : ∀ y, (Aᵀ *ᵥ m) ⬝ᵥ y = m ⬝ᵥ (A *ᵥ y) := fun y => by rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]
  have hl : (Aᵀ *ᵥ m) ⬝ᵥ (Aᵀ *ᵥ m) = m ⬝ᵥ m := by rw [t, mulVec_mulVec, hO, one_mulVec]
  have q1 := sq_eq_of_orthogonal hND hNf hDf hN hD hf m
  have q2 := sq_eq_of_orthogonal hND hNf hDf hN hD hf (Aᵀ *ᵥ m)
  rw [hl, t, t, t] at q2
  have mf : m ⬝ᵥ f = 0 := by rw [ef, dotProduct_sub, hmf, sub_self]
  have mN : m ⬝ᵥ N = m ⬝ᵥ a + m ⬝ᵥ b - 2 * (m ⬝ᵥ c) := by rw [eN]; simp [dotProduct_sub, dotProduct_add]
  have mw : 2 * (m ⬝ᵥ w) = m ⬝ᵥ a + m ⬝ᵥ b + m ⬝ᵥ D + e * (m ⬝ᵥ N) := by
    simpa [dotProduct_add] using congrArg (m ⬝ᵥ ·) ew
  have aN : m ⬝ᵥ (A *ᵥ N) = m ⬝ᵥ (A *ᵥ a) + m ⬝ᵥ (A *ᵥ b) - 2 * (m ⬝ᵥ (A *ᵥ c)) := by
    rw [eN]; simp [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add]
  have af : m ⬝ᵥ (A *ᵥ f) = m ⬝ᵥ (A *ᵥ a) - m ⬝ᵥ (A *ᵥ b) := by rw [ef]; simp [mulVec_sub, dotProduct_sub]
  have aw : 2 * (m ⬝ᵥ (A *ᵥ w)) = m ⬝ᵥ (A *ᵥ a) + m ⬝ᵥ (A *ᵥ b) + m ⬝ᵥ (A *ᵥ D) + e * (m ⬝ᵥ (A *ᵥ N)) := by
    simpa [mulVec_add, mulVec_smul, dotProduct_add] using congrArg (fun y => m ⬝ᵥ (A *ᵥ y)) ew
  rw [dotProduct_add] at ha' hb' hw' hc' ⊢
  have k1 : m ⬝ᵥ (A *ᵥ N) + |m ⬝ᵥ (A *ᵥ f)| ≤ m ⬝ᵥ N := by
    have : |m ⬝ᵥ (A *ᵥ f)| ≤ m ⬝ᵥ N - m ⬝ᵥ (A *ᵥ N) := abs_le.mpr ⟨by linarith only [hmf, hb', hc', mN, aN, af],
      by linarith only [hmf, ha', hc', mN, aN, af]⟩
    linarith only [this]
  have k := scalar_tilt (S := m ⬝ᵥ D) (inv_pos.mpr hD)
    (inv_pos.mpr hf).le heN (by rw [mf] at q1; linarith only [q1, q2]) k1 (by linarith) small
  have k2 : e * (m ⬝ᵥ (A *ᵥ N)) ≤ e * (m ⬝ᵥ N) := mul_le_mul_of_nonneg_left (by linarith only [hmf, ha', hb', hc', mN, aN]) he
  linarith only [hmf, ha', hb', mw, aw, k, k2]

/-- The sum of the absolute values of the coordinates. -/
def n1 (a : V3) : ℤ := |a.1| + |a.2.1| + |a.2.2|
def sub3 (a b : V3) : V3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
def add3 (a b : V3) : V3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def rv (a : V3) : Fin 3 → ℝ := ![a.1, a.2.1, a.2.2]

theorem rv_dot (a b : V3) : rv a ⬝ᵥ rv b = (dot a b : ℤ) := by simp [rv, dot, dotProduct, Fin.sum_univ_three]

theorem abs_comb3 {t x y z : ℝ} (hx : |x| ≤ t) (hy : |y| ≤ t) (hz : |z| ≤ t) (A B C : ℝ) : |x * A + y * B + z * C| ≤ t * (|A| + |B| + |C|) := by
  have a := mul_le_mul_of_nonneg_right hx (abs_nonneg A)
  have b := mul_le_mul_of_nonneg_right hy (abs_nonneg B)
  have c := mul_le_mul_of_nonneg_right hz (abs_nonneg C)
  rw [← abs_mul] at a b c
  linarith [abs_add_three (x * A) (y * B) (z * C)]

/-- A turned vector moves by at most `4 / R` times the product of the lengths (in the sum norm). -/
theorem cayley_move {R x y z : ℝ} (hR : 2 ≤ R) (hx : R ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ 1) (m V : Fin 3 → ℝ) :
    |m ⬝ᵥ (cayleyMatrix x y z *ᵥ V) - m ⬝ᵥ V| ≤ 4 / R * ((|m 0| + |m 1| + |m 2|) * (|V 0| + |V 1| + |V 2|)) := by
  have hR0 : 0 < R := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / R := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht2 : t ≤ 1 / 2 := by rw [ht]; exact one_div_le_one_div_of_le two_pos hR
  have hs : x ^ 2 + y ^ 2 + z ^ 2 ≤ t ^ 2 := by rw [ht, div_pow, one_pow, le_div_iff₀ (by positivity)]; linarith only [hx]
  have hx' : |x| ≤ t := abs_le_of_sq_le_sq (by linarith only [hs, sq_nonneg y, sq_nonneg z]) ht0.le
  have hy' : |y| ≤ t := abs_le_of_sq_le_sq (by linarith only [hs, sq_nonneg x, sq_nonneg z]) ht0.le
  have hz' : |z| ≤ t := abs_le_of_sq_le_sq (by linarith only [hs, sq_nonneg x, sq_nonneg y]) ht0.le
  have hc := cayley_mulVec x y z V
  generalize cayleyMatrix x y z *ᵥ V = A at hc ⊢
  have c0 := congrFun hc 0
  have c1 := congrFun hc 1
  have c2 := congrFun hc 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] at c0 c1 c2
  obtain ⟨M, hM⟩ : ∃ M, M = |m 0| + |m 1| + |m 2| := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = |V 0| + |V 1| + |V 2| := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  rw [← hM, ← hW]
  have hd : 1 ≤ 1 + x ^ 2 + y ^ 2 + z ^ 2 := by linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  -- three products
  have p1 : |x * (m 2 * V 1 - m 1 * V 2) + y * (m 0 * V 2 - m 2 * V 0) + z * (m 1 * V 0 - m 0 * V 1)| ≤ t * (M * W) := by
    have q1 : |m 2 * V 1 - m 1 * V 2| ≤ |m 2| * |V 1| + |m 1| * |V 2| := by rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    have q2 : |m 0 * V 2 - m 2 * V 0| ≤ |m 0| * |V 2| + |m 2| * |V 0| := by rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    have q3 : |m 1 * V 0 - m 0 * V 1| ≤ |m 1| * |V 0| + |m 0| * |V 1| := by rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    refine (abs_comb3 hx' hy' hz' _ _ _).trans (mul_le_mul_of_nonneg_left ?_ ht0.le)
    have : M * W = (|m 2| * |V 1| + |m 1| * |V 2|) + (|m 0| * |V 2| + |m 2| * |V 0|) + (|m 1| * |V 0| + |m 0| * |V 1|) +
        (|m 0| * |V 0| + |m 1| * |V 1| + |m 2| * |V 2|) := by rw [hM, hW]; ring
    have : 0 ≤ |m 0| * |V 0| + |m 1| * |V 1| + |m 2| * |V 2| := by positivity
    linarith
  have p2 : |x * V 0 + y * V 1 + z * V 2| ≤ t * W := by
    rw [hW]; exact abs_comb3 hx' hy' hz' _ _ _
  have p3 : |x * m 0 + y * m 1 + z * m 2| ≤ t * M := by
    rw [hM]; exact abs_comb3 hx' hy' hz' _ _ _
  have p4 : |m 0 * V 0 + m 1 * V 1 + m 2 * V 2| ≤ M * W := by
    have a := abs_add_three (m 0 * V 0) (m 1 * V 1) (m 2 * V 2)
    simp only [abs_mul] at a
    have : M * W = (|m 0| * |V 0| + |m 1| * |V 1| + |m 2| * |V 2|) + (|m 0| * (|V 1| + |V 2|) + |m 1| * (|V 0| + |V 2|) + |m 2| * (|V 0| + |V 1|)) := by
      rw [hM, hW]; ring
    have : 0 ≤ |m 0| * (|V 1| + |V 2|) + |m 1| * (|V 0| + |V 2|) + |m 2| * (|V 0| + |V 1|) := by positivity
    linarith
  have e : (1 + x ^ 2 + y ^ 2 + z ^ 2) * (m ⬝ᵥ A - m ⬝ᵥ V) =
      2 * ((x * (m 2 * V 1 - m 1 * V 2) + y * (m 0 * V 2 - m 2 * V 0) + z * (m 1 * V 0 - m 0 * V 1)) +
        ((x * V 0 + y * V 1 + z * V 2) * (x * m 0 + y * m 1 + z * m 2) - (x ^ 2 + y ^ 2 + z ^ 2) * (m 0 * V 0 + m 1 * V 1 + m 2 * V 2))) := by
    simp only [dotProduct, Fin.sum_univ_three]
    linear_combination m 0 * c0 + m 1 * c1 + m 2 * c2
  have hMW : 0 ≤ M * W := by positivity
  have p5 : |(x * V 0 + y * V 1 + z * V 2) * (x * m 0 + y * m 1 + z * m 2)| ≤ t ^ 2 * (M * W) := by
    rw [abs_mul]
    calc _ ≤ (t * W) * (t * M) := mul_le_mul p2 p3 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have p6 : |(x ^ 2 + y ^ 2 + z ^ 2) * (m 0 * V 0 + m 1 * V 1 + m 2 * V 2)| ≤ t ^ 2 * (M * W) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul hs p4 (abs_nonneg _) (by positivity)
  have p7 : |(1 + x ^ 2 + y ^ 2 + z ^ 2) * (m ⬝ᵥ A - m ⬝ᵥ V)| ≤ 2 * (t * (M * W) + (t ^ 2 * (M * W) + t ^ 2 * (M * W))) := by
    rw [e, abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add p1 ((abs_sub _ _).trans (add_le_add p5 p6)))) two_pos.le
  rw [abs_mul, abs_of_pos (by linarith)] at p7
  have p8 : |m ⬝ᵥ A - m ⬝ᵥ V| ≤ (1 + x ^ 2 + y ^ 2 + z ^ 2) * |m ⬝ᵥ A - m ⬝ᵥ V| := le_mul_of_one_le_left (abs_nonneg _) hd
  have p9 : t ^ 2 * (M * W) ≤ t / 2 * (M * W) := mul_le_mul_of_nonneg_right (by nlinarith only [ht0, ht2]) hMW
  rw [show 4 / R = 4 * t by rw [ht]; ring]
  linarith only [p7, p8, p9]

/-- The direction `c × u` of a rim edge is a nonnegative combination of the two normals. -/
theorem dirv_comb {n₁ n₂ c : V3} {u : Fin 3 → ℝ} (h0 : crs (crs n₁ n₂) c = (0, 0, 0)) (hpos : 0 < dot (crs n₁ n₂) c)
    (h₁ : 0 ≤ rdot n₁ (u 0, u 1, u 2)) (h₂ : rdot n₂ (u 0, u 1, u 2) ≤ 0) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ dirv c u = α • rv n₁ + β • rv n₂ := by
  have hpos' : (0 : ℝ) < (dot (crs n₁ n₂) c : ℤ) := by exact_mod_cast hpos
  have cc : (0 : ℝ) ≤ (c.1 : ℝ) ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2 := by positivity
  refine ⟨((c.1 : ℝ) ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2) / (dot (crs n₁ n₂) c : ℤ) * -rdot n₂ (u 0, u 1, u 2),
    ((c.1 : ℝ) ^ 2 + c.2.1 ^ 2 + c.2.2 ^ 2) / (dot (crs n₁ n₂) c : ℤ) * rdot n₁ (u 0, u 1, u 2),
    mul_nonneg (by positivity) (by linarith), mul_nonneg (by positivity) h₁, ?_⟩
  have y1 : ((crs n₁ n₂).2.1 : ℝ) * c.2.2 - (crs n₁ n₂).2.2 * c.2.1 = 0 := by exact_mod_cast congrArg Prod.fst h0
  have y2 : ((crs n₁ n₂).2.2 : ℝ) * c.1 - (crs n₁ n₂).1 * c.2.2 = 0 := by exact_mod_cast congrArg (fun p => p.2.1) h0
  have y3 : ((crs n₁ n₂).1 : ℝ) * c.2.1 - (crs n₁ n₂).2.1 * c.1 = 0 := by exact_mod_cast congrArg (fun p => p.2.2) h0
  simp only [crs, dot] at y1 y2 y3 hpos' ⊢
  push_cast at y1 y2 y3 hpos' ⊢
  have key : ∀ {P k x a b n l : ℝ}, 0 < P → P * x = k * (a * n + b * l) → x = k / P * a * n + k / P * b * l := by
    intro P k x a b n l hP h
    refine mul_left_cancel₀ hP.ne' (h.trans ?_)
    field_simp
  ext i
  fin_cases i <;>
    simp only [dirv, rv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    refine key hpos' ?_ <;> simp only [rdot]
  · linear_combination u 2 * (c.1 * y3 - c.2.2 * y1) - u 1 * (c.2.1 * y1 - c.1 * y2)
  · linear_combination u 0 * (c.2.1 * y1 - c.1 * y2) - u 2 * (c.2.2 * y2 - c.2.1 * y3)
  · linear_combination u 1 * (c.2.2 * y2 - c.2.1 * y3) - u 0 * (c.1 * y3 - c.2.2 * y1)

/-- The test that the row `r` belongs to a point `r.P` over the middle of the side `a b`, with the opposite vertex `c`. All conditions on the
direction `c × u` are linear, so they are tested at the two normals. The last one says that rotations with `|x| ≤ 1 / R` are small enough. -/
def midOk (R : ℕ) (vs : List V3) (r : Rw) (a b c : V3) : Bool :=
  let N := sub3 (add3 a b) (add3 c c)
  let D := sub3 (add3 r.P r.P) (add3 a b)
  let f := sub3 a b
  decide (2 ≤ R) && vs.contains a && vs.contains b && vs.contains c && vs.contains r.P &&
  decide (dot N D = 0) && decide (dot N f = 0) && decide (dot D f = 0) && decide (0 < dot N N) && decide (0 < dot D D) && decide (0 < dot f f) &&
  decide (crs (crs r.n₁ r.n₂) r.c = (0, 0, 0)) && decide (0 < dot (crs r.n₁ r.n₂) r.c) &&
  [r.n₁, r.n₂].all fun n => vs.all (fun q => decide (dot n q ≤ dot n a) && decide (dot n c ≤ dot n q)) && decide (dot n a = dot n b) &&
    decide (2 * n1 n * (n1 f * (dot D D * dot N N) + n1 D * (dot f f * dot N N) + n1 N * (dot f f * dot D D)) <
      R * dot n N * (dot f f * dot D D))

/-- The test of a table: each row is an ordinary one or belongs to a point over the middle of one of the sides `(a, b, c)` in `sides`. -/
def rowsMidOk (R : ℕ) (tab : List Rw) (vs : List V3) (sides : List (V3 × V3 × V3)) : Bool :=
  tab.all fun r => rowsOk [r] vs || sides.any fun s => midOk R vs r s.1 s.2.1 s.2.2

theorem rv_add3 (a b : V3) : rv (add3 a b) = rv a + rv b := by
  ext i; fin_cases i <;> simp [rv, add3]
theorem rv_sub3 (a b : V3) : rv (sub3 a b) = rv a - rv b := by
  ext i; fin_cases i <;> simp [rv, sub3]

theorem small_of_test {R μ F S M Q ff dd nn sf sd sn : ℝ} (hR : 0 < R) (hf : 0 < ff) (hd : 0 < dd) (hn : 0 < nn) (h0 : 0 ≤ μ) (hsd : 0 ≤ sd)
    (hF : |F| ≤ 4 / R * (μ * sf)) (hS : S ≤ 4 / R * (μ * sd)) (hQ : M - 4 / R * (μ * sn) ≤ Q)
    (h : 2 * μ * (sf * (dd * nn) + sd * (ff * nn) + sn * (ff * dd)) < R * M * (ff * dd)) :
    ff⁻¹ * |F| + dd⁻¹ * max S 0 < nn⁻¹ * (M + Q) := by
  have a := mul_le_mul_of_nonneg_left hF (inv_pos.mpr hf).le
  have b := mul_le_mul_of_nonneg_left (max_le hS (by positivity)) (inv_pos.mpr hd).le
  have c := mul_le_mul_of_nonneg_left (add_le_add_right hQ M) (inv_pos.mpr hn).le
  refine lt_of_le_of_lt (add_le_add a b) (lt_of_lt_of_le ?_ c)
  rw [← sub_pos] at h ⊢
  have e : nn⁻¹ * (M + (M - 4 / R * (μ * sn))) - (ff⁻¹ * (4 / R * (μ * sf)) + dd⁻¹ * (4 / R * (μ * sd))) =
      2 / (R * (ff * dd * nn)) * (R * M * (ff * dd) - 2 * μ * (sf * (dd * nn) + sd * (ff * nn) + sn * (ff * dd))) := by
    field_simp
    ring
  rw [e]
  exact mul_pos (by positivity) h

variable {n : ℕ} {v : Fin n → ℝ³}

/-- **The row of a point over the middle of a side** follows from a fit. -/
theorem row_of_middle {R L : ℕ} {vs : List V3} (hv : Scaled v L vs) {r : Rw} {a b c : V3} (hk : midOk R vs r a b c = true) {x y z : ℝ}
    (hx : (R : ℝ) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ 1) {w T : Fin 3 → ℝ} (hfit : FitShift v (cayleyMatrix x y z) w T)
    (h₁ : 0 ≤ rdot r.n₁ (w 0, w 1, w 2)) (h₂ : rdot r.n₂ (w 0, w 1, w 2) ≤ 0) :
    ∃ i : Fin n, ((r.P.1 : ℝ) = L * v i 0 ∧ (r.P.2.1 : ℝ) = L * v i 1 ∧ (r.P.2.2 : ℝ) = L * v i 2) ∧
      dirv r.c w ⬝ᵥ (cayleyMatrix x y z *ᵥ (v i).ofLp + T) ≤ dirv r.c w ⬝ᵥ (v i).ofLp := by
  obtain ⟨hL, hlen, hv⟩ := hv
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  simp only [midOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, ia⟩, ib⟩, ic⟩, iP⟩, hND⟩, hNf⟩, hDf⟩, hN⟩, hD⟩, hf⟩, h0⟩, hpos⟩, ⟨⟨a1, a2⟩, a3⟩, ⟨b1, b2⟩, b3⟩ := hk
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have pt : ∀ q ∈ vs, ∃ i : Fin n, ((q.1 : ℝ) = L * v i 0 ∧ (q.2.1 : ℝ) = L * v i 1 ∧ (q.2.2 : ℝ) = L * v i 2) ∧ rv q = (L : ℝ) • (v i).ofLp := by
    intro q hq
    obtain ⟨i, hi, hPi⟩ := List.mem_iff_getElem.mp hq
    have hp := hv ⟨i, hlen ▸ hi⟩
    rw [List.getD_eq_getElem _ _ hi, hPi] at hp
    refine ⟨⟨i, hlen ▸ hi⟩, hp, ?_⟩
    ext k
    fin_cases k
    exacts [hp.1, hp.2.1, hp.2.2]
  have hv' : ∀ j : Fin n, ∃ q ∈ vs, rv q = (L : ℝ) • (v j).ofLp := by
    intro j
    have hp := hv j
    rw [List.getD_eq_getElem _ _ (hlen ▸ j.2)] at hp
    refine ⟨vs[j.1]'(hlen ▸ j.2), List.getElem_mem _, ?_⟩
    ext k
    fin_cases k
    exacts [hp.1, hp.2.1, hp.2.2]
  obtain ⟨iw, hw1, hw2⟩ := pt _ iP
  refine ⟨iw, hw1, ?_⟩
  obtain ⟨α, β, hα, hβ, hm⟩ := dirv_comb h0 hpos h₁ h₂
  have hmw := dirv_dot_self r.c w
  generalize dirv r.c w = m at hm hmw ⊢
  rcases (add_nonneg hα hβ).eq_or_lt with hαβ | hαβ
  · have ha0 : α = 0 := by linarith only [hα, hβ, hαβ]
    have hb0 : β = 0 := by linarith only [hα, hβ, hαβ]
    subst ha0 hb0
    simp [hm]
  have mv : ∀ q : V3, m ⬝ᵥ rv q = α * (dot r.n₁ q : ℤ) + β * (dot r.n₂ q : ℤ) := fun q => by
    rw [hm, add_dotProduct, smul_dotProduct, smul_dotProduct, rv_dot, rv_dot]; rfl
  have comb : ∀ {p q p' q' : ℤ}, p ≤ q → p' ≤ q' → α * (p : ℝ) + β * p' ≤ α * q + β * q' := fun h h' =>
    add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hα) (mul_le_mul_of_nonneg_left (by exact_mod_cast h') hβ)
  have up : ∀ q ∈ vs, m ⬝ᵥ rv q ≤ m ⬝ᵥ rv a := fun q hq => by rw [mv, mv]; exact comb (a1 q hq).1 (b1 q hq).1
  have lo : ∀ q ∈ vs, m ⬝ᵥ rv c ≤ m ⬝ᵥ rv q := fun q hq => by rw [mv, mv]; exact comb (a1 q hq).2 (b1 q hq).2
  have hab : m ⬝ᵥ rv a = m ⬝ᵥ rv b := by rw [mv, mv, a2, b2]
  -- the fit, for the integer points
  have up' : ∀ q ∈ vs, m ⬝ᵥ (cayleyMatrix x y z *ᵥ rv q + (L : ℝ) • T) ≤ m ⬝ᵥ rv a := by
    intro q hq
    obtain ⟨i, -, hi⟩ := pt q hq
    have h := hfit m hmw i (m ⬝ᵥ rv a / L) fun j => by
      obtain ⟨p, hp, e⟩ := hv' j
      have := up p hp
      rw [e, dotProduct_smul, smul_eq_mul] at this
      rw [le_div_iff₀ hL']; linarith
    rw [le_div_iff₀ hL'] at h
    rw [hi, mulVec_smul, ← smul_add, dotProduct_smul, smul_eq_mul]; linarith
  have lo' : m ⬝ᵥ rv c ≤ m ⬝ᵥ (cayleyMatrix x y z *ᵥ rv c + (L : ℝ) • T) := by
    obtain ⟨i, -, hi⟩ := pt c ic
    have h := hfit (-m) (by rw [neg_dotProduct, hmw, neg_zero]) i (-(m ⬝ᵥ rv c / L)) fun j => by
      obtain ⟨p, hp, e⟩ := hv' j
      have := lo p hp
      rw [e, dotProduct_smul, smul_eq_mul] at this
      rw [neg_dotProduct, neg_le_neg_iff, div_le_iff₀ hL']; linarith
    rw [neg_dotProduct, neg_le_neg_iff, div_le_iff₀ hL'] at h
    have e : m ⬝ᵥ (cayleyMatrix x y z *ᵥ rv c + (L : ℝ) • T) = L * (m ⬝ᵥ (cayleyMatrix x y z *ᵥ (v i).ofLp + T)) := by
      rw [hi, mulVec_smul, ← smul_add, dotProduct_smul, smul_eq_mul]
    rw [e]; linarith
  have main : m ⬝ᵥ (cayleyMatrix x y z *ᵥ rv r.P + (L : ℝ) • T) ≤ m ⬝ᵥ rv r.P := by
    set N := sub3 (add3 a b) (add3 c c) with eN
    set D := sub3 (add3 r.P r.P) (add3 a b) with eD
    set f := sub3 a b with ef
    have cs : ∀ {p q : V3}, dot p q = 0 → rv p ⬝ᵥ rv q = 0 := fun h => by rw [rv_dot, h, Int.cast_zero]
    have ps : ∀ {p : V3}, 0 < dot p p → 0 < rv p ⬝ᵥ rv p := fun h => by rw [rv_dot]; exact_mod_cast h
    have mf : m ⬝ᵥ rv f = 0 := by rw [ef, rv_sub3, dotProduct_sub, hab, sub_self]
    have mD : m ⬝ᵥ rv D ≤ 0 := by
      rw [eD, rv_sub3, rv_add3, rv_add3, dotProduct_sub, dotProduct_add, dotProduct_add]; linarith [up _ iP]
    have s1 : ∀ q : V3, |rv q 0| + |rv q 1| + |rv q 2| = (n1 q : ℤ) := fun q => by simp [rv, n1]
    have hμ : |m 0| + |m 1| + |m 2| ≤ α * (n1 r.n₁ : ℤ) + β * (n1 r.n₂ : ℤ) := by
      have t : ∀ i, |m i| ≤ α * |rv r.n₁ i| + β * |rv r.n₂ i| := fun i => by
        rw [hm, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
      rw [← s1, ← s1]; linarith only [t 0, t 1, t 2]
    have mv' : ∀ q : V3, |m ⬝ᵥ (cayleyMatrix x y z *ᵥ rv q) - m ⬝ᵥ rv q| ≤ 4 / R * ((α * (n1 r.n₁ : ℤ) + β * (n1 r.n₂ : ℤ)) * (n1 q : ℤ)) := by
      intro q
      refine (cayley_move hR' hx m (rv q)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [s1]
      exact mul_le_mul_of_nonneg_right hμ (by rw [← s1]; positivity)
    refine middle_row (e := 0) (N := rv N) (D := rv D) (f := rv f) (cayleyMatrix_mem_SO3 x y z).1 ?_ (rv_sub3 a b) ?_ le_rfl (cs hND) (cs hNf) (cs hDf) (ps hN) (ps hD)
      (ps hf) hab (up' _ ia) (up' _ ib) (up' _ iP) lo' (by simp) ?_
    · rw [eN, rv_sub3, rv_add3, rv_add3, two_smul]
    · rw [eD, rv_sub3, rv_add3, rv_add3, two_smul, zero_smul]; abel
    · rw [rv_dot, rv_dot, rv_dot]
      have mF := mv' f
      rw [mf, sub_zero] at mF
      refine small_of_test (R := R) (by linarith only [hR']) (by exact_mod_cast hf) (by exact_mod_cast hD) (by exact_mod_cast hN)
        ((by positivity : (0 : ℝ) ≤ |m 0| + |m 1| + |m 2|).trans hμ) (sd := (n1 D : ℤ)) (by rw [← s1]; positivity) mF ?_ ?_ ?_ (sn := (n1 N : ℤ))
      · linarith [(abs_le.mp (mv' D)).2]
      · linarith [(abs_le.mp (mv' N)).1]
      · have A3 := (Int.cast_lt (R := ℝ)).mpr a3
        have B3 := (Int.cast_lt (R := ℝ)).mpr b3
        push_cast at A3 B3
        rw [mv]
        rcases hα.eq_or_lt with h | h
        · have hβ' : 0 < β := by linarith only [hαβ, h]
          rw [← h]
          linarith only [mul_lt_mul_of_pos_left B3 hβ']
        · linarith only [mul_lt_mul_of_pos_left A3 h, mul_le_mul_of_nonneg_left B3.le hβ]
  rw [hw2, mulVec_smul, ← smul_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at main
  exact le_of_mul_le_mul_left main hL'

/-- All rows of a table that passes the test follow from a fit. -/
theorem rows_of_fitShift {R L : ℕ} {tab : List Rw} {vs : List V3} {sides : List (V3 × V3 × V3)} (hv : Scaled v L vs) (hrows : rowsMidOk R tab vs sides = true) {x y z : ℝ}
    (hx : (R : ℝ) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ 1) {w T : Fin 3 → ℝ} (hfit : FitShift v (cayleyMatrix x y z) w T) :
    ∀ r ∈ tab, 0 ≤ rdot r.n₁ (w 0, w 1, w 2) → rdot r.n₂ (w 0, w 1, w 2) ≤ 0 →
      ∃ i : Fin n, ((r.P.1 : ℝ) = L * v i 0 ∧ (r.P.2.1 : ℝ) = L * v i 1 ∧ (r.P.2.2 : ℝ) = L * v i 2) ∧
        dirv r.c w ⬝ᵥ (cayleyMatrix x y z *ᵥ (v i).ofLp + T) ≤ dirv r.c w ⬝ᵥ (v i).ofLp := by
  intro r hr h₁ h₂
  have hk := List.all_eq_true.mp hrows r hr
  rw [Bool.or_eq_true, List.any_eq_true] at hk
  rcases hk with hk | ⟨s, -, hk⟩
  · exact row_of_extreme hv hk hfit h₁ h₂
  · exact row_of_middle hv hk hx hfit h₁ h₂

/-- **No fit near the trivial poses, for one view**, for tables with rows of points over the middles of sides. -/
theorem cayley_eq_zero_of_noFit_mid {D : Dat} {L : ℕ} {vs : List V3} {sides : List (V3 × V3 × V3)} (hv : Scaled v L vs)
    (hrows : rowsMidOk D.R D.tab vs sides = true)
    {Ro : Matrix (Fin 3) (Fin 3) ℝ} (hRo : Ro ∈ specialOrthogonalGroup (Fin 3) ℝ) {w : Fin 3 → ℝ} (hw : w = Ro 2 ∨ w = -Ro 2)
    (hg : NoFit D (w 0, w 1, w 2)) {x y z : ℝ} (hx : (D.R : ℝ) ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) ≤ 1) {o : EuclideanSpace ℝ (Fin 2)}
    (h : ShadowFits v (Ro * cayleyMatrix x y z) o Ro) : x = 0 ∧ y = 0 ∧ z = 0 :=
  cayley_eq_zero_of_rows hv.1 hRo hw hg hx h fun _ hfit => rows_of_fitShift hv hrows hx hfit

end MinimalityExtra.NearCover
