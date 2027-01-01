module

public import MinimalityExtra.TipPairRows

/-!
# Six vertices and a tip: a low tip, and a test with two opposing rows

The notation is that of `MinimalityExtra/TipPairRows.lean`. Two large coefficients are in one row.

* `sameRow_low_tip`: if the tip is low against the shape of the rest, the solid is locally Rupert, with no condition for the ratios of `c₁`, `c₂`,
  `c₃`.
* `twoLarge_test`: the test with the two rows at the tip, those of the mirror image, and four rows at the views `K - w J`, `J - r K`, `K`, `J`.
* `sameRow_test_one`, `sameRow_test_two`: the same test at the explicit views (`TipViews`).
* At the end, the low tip and the test on one side are stated for the points: `I, J, K = P 0, P 1, P 2`, linearly independent, `X = a J + u K`,
  `Y = b I + v K`, `Z = p I + q J` and the tip `T = c₁ I + c₂ J + c₃ K`, with `a, u ≥ 1` and `b, v, p, q < 1`. Examples show that the hypotheses
  can be satisfied; the last one has three large coefficients.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TwoRowStar

open MinimalityExtra.TiePair

variable {N : Nums} {P : Fin 3 → ℝ³} {A : ℝ³ ≃ₗ[ℝ] ℝ³}

/-! ## The inner products -/

/-- The inequalities for the inner products `j = J · J`, `k = K · K`, `al = I · J`, `be = I · K`, `h = J · K` that hold for every tip. -/
structure Short (N : Nums) (al be j k h : ℝ) : Prop where
  j0 : 0 < j
  k0 : 0 < k
  ja : j ≤ al
  kb : k ≤ be
  ha : N.v * h ≤ (1 - N.b) * al
  hb : N.q * h ≤ (1 - N.p) * be
  jk : -(2 * h) ≤ j + k

theorem short_of_not (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (hL : ¬ IsLocallyRupert (univ.image fun i => A (pt N P i))) (S : TwoLarge N) :
    Short N ⟪A (P 0), A (P 1)⟫ ⟪A (P 0), A (P 2)⟫ ⟪A (P 1), A (P 1)⟫ ⟪A (P 2), A (P 2)⟫ ⟪A (P 1), A (P 2)⟫ := by
  obtain ⟨hD', hL'⟩ := mirror_same hD hL
  have nJ : A (P 1) ≠ 0 := A.map_eq_zero_iff.not.2 fun h => hD (by simp [det3, h])
  have nK : A (P 2) ≠ 0 := A.map_eq_zero_iff.not.2 fun h => hD (by simp [det3, h])
  have hK := row_K' hD hL S
  have hJ := row_K' hD' hL' S.mirrored
  have sum := real_inner_self_nonneg (x := A (P 1) + A (P 2))
  rw [real_inner_add_add_self] at sum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mirror, real_inner_comm (A (P 1)) (A (P 2))] at hJ
  exact ⟨real_inner_self_pos.2 nJ, real_inner_self_pos.2 nK, hJ.1, hK.1, hJ.2, hK.2, by linarith⟩

/-! ## A low tip -/

/-- The two views for a low tip: `I - σ J` and `I - σ J - r (1 - σ) K`, with `σ = (1 - q) / p` and `r = c₃ / (1 - c₁ - c₂)`. -/
theorem low_pair (S : SameRow N) (h1 : 3 * (N.c₁ + N.c₂ + N.c₃) * N.p ≤ 1 - N.q) (h2 : 3 * (N.c₁ + N.c₂ + N.c₃) * N.b ≤ 1 - N.v)
    (h3 : 3 * (N.c₁ + N.c₂ + N.c₃) * (N.u * N.q) ≤ N.q - N.a * (1 - N.p)) :
    ∃ σ r lam, σ < 1 ∧ 0 < r ∧ r ≤ 3 / 2 * N.c₃ ∧ 2 * (N.c₁ + N.c₂ + N.c₃) ≤ lam ∧ TipPair N σ σ (r * (1 - σ)) lam := by
  obtain ⟨e, he⟩ : ∃ e, e = N.c₁ + N.c₂ + N.c₃ := ⟨_, rfl⟩
  rw [← he] at h1 h2 h3 ⊢
  have c1 := S.c₁
  have c2 := S.c₂
  have c3 := S.c₃
  have p' := sub_pos.2 S.p1
  have q' := sub_pos.2 S.q1
  have a' := sub_nonneg.2 S.a1
  have u' := sub_nonneg.2 S.u1
  have e0 : 0 < e := by linarith
  have e3 : 3 * e < 1 := by
    have : 3 * e * N.p < 1 * N.p := by linarith [S.pq]
    exact lt_of_mul_lt_mul_right this S.p.le
  have d12 : 2 / 3 ≤ 1 - N.c₁ - N.c₂ := by linarith
  have d13 : 2 / 3 ≤ 1 - N.c₁ - N.c₃ := by linarith
  have d12' : 0 < 1 - N.c₁ - N.c₂ := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ, N.p * σ = 1 - N.q := ⟨(1 - N.q) / N.p, mul_div_cancel₀ _ S.p.ne'⟩
  obtain ⟨r, hr⟩ : ∃ r, (1 - N.c₁ - N.c₂) * r = N.c₃ := ⟨N.c₃ / (1 - N.c₁ - N.c₂), mul_div_cancel₀ _ d12'.ne'⟩
  obtain ⟨m, hm⟩ : ∃ m, N.u * (1 - N.p) * m = (N.q - N.a * (1 - N.p)) * (1 - N.c₃) - N.q * N.u * N.c₁ :=
    ⟨_, mul_div_cancel₀ _ (mul_pos S.u p').ne'⟩
  have σ0 : 0 < σ := pos_of_mul_pos_right (hσ ▸ q') S.p.le
  have σ1 : σ < 1 := by
    have : N.p * σ < N.p * 1 := by linarith [S.pq]
    exact lt_of_mul_lt_mul_left this S.p.le
  have σ' := sub_pos.2 σ1
  have σe : 3 * e ≤ σ := by
    have : N.p * (3 * e) ≤ N.p * σ := by linarith
    exact le_of_mul_le_mul_left this S.p
  have r0 : 0 < r := pos_of_mul_pos_right (hr ▸ c3) d12'.le
  have r1 : r ≤ 3 / 2 * N.c₃ := by
    have := mul_le_mul_of_nonneg_right d12 r0.le
    linarith
  have z0 : 0 < r * (1 - σ) := mul_pos r0 σ'
  have zr : r * (1 - σ) ≤ r := by linarith [mul_pos r0 σ0]
  have m0 : 2 * e + N.c₂ ≤ m := by
    have k1 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1 - N.c₃ by linarith)
    have k2 := mul_nonneg (mul_nonneg (mul_pos S.u S.q).le c3.le) (show 0 ≤ 1 - 3 * e by linarith)
    have k3 := mul_nonneg (mul_nonneg S.u.le (show 0 ≤ N.q - (1 - N.p) by linarith [S.pq])) (show 0 ≤ 2 * e + N.c₂ by linarith)
    have : N.u * (1 - N.p) * (2 * e + N.c₂) ≤ N.u * (1 - N.p) * m := by
      rw [hm]
      have k4 : N.u * N.q * (3 * e - 2 * e - N.c₂ - N.c₁ - N.c₃) = 0 := by rw [he]; ring
      linarith
    exact le_of_mul_le_mul_left this (mul_pos S.u p')
  have lam0 : 0 ≤ m - N.c₂ := by linarith
  have yw : N.c₂ ≤ (1 - N.c₁ - N.c₃) * σ := by
    have k1 := mul_le_mul_of_nonneg_right d13 σ0.le
    linarith
  have top : N.u * (1 - N.p) * (N.c₂ + (m - N.c₂)) + N.q * N.u * N.c₁ ≤ (N.q - N.a * (1 - N.p)) * (1 - N.c₃) := by linarith
  refine ⟨σ, r, m - N.c₂, σ1, r0, r1, by linarith, lam0, σ0, le_rfl, σ1, z0, ?_, hσ.ge, yw, ?_, ?_, ?_, ?_, ?_, top, ?_⟩
  · have := mul_pos (show 0 < 1 - r by linarith) σ'
    linarith
  · have k1 := mul_nonneg (mul_nonneg S.p.le a') z0.le
    have k2 := congrArg (N.u * ·) hσ
    linarith
  · have k1 := mul_nonneg (mul_nonneg S.b.le u') σ0.le
    have k2 : N.b * (r * (1 - σ)) < 1 - N.v := by
      have k3 := mul_lt_mul_of_pos_left (show r * (1 - σ) < 3 * e by linarith) S.b
      linarith
    have k4 := mul_lt_mul_of_pos_left k2 S.a
    linarith
  · have k1 := congrArg (· * (1 - σ)) hr
    linarith
  · linarith [mul_pos c2 z0]
  · have k1 := S.twoLarge.JXZ
    have k2 := congrArg (· * (N.b * N.u - N.p * N.u + N.p * N.v)) hσ
    have : N.p * (σ * (N.b * N.u - N.p * N.u + N.p * N.v)) < N.p * (N.a * N.v + N.q * N.u - N.q * N.v) := by linarith
    exact lt_of_mul_lt_mul_left this S.p.le
  · exact cone_of_le S.twoLarge (S.q1.le.trans S.a1) lam0 top

/-- The two rows of `low_pair`, and the two inequalities for `J · J` and `K · K`. -/
theorem low_row (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (hL : ¬ IsLocallyRupert (univ.image fun i => A (pt N P i))) (S : SameRow N)
    (h1 : 3 * (N.c₁ + N.c₂ + N.c₃) * N.p ≤ 1 - N.q) (h2 : 3 * (N.c₁ + N.c₂ + N.c₃) * N.b ≤ 1 - N.v)
    (h3 : 3 * (N.c₁ + N.c₂ + N.c₃) * (N.u * N.q) ≤ N.q - N.a * (1 - N.p)) :
    ∃ r, 0 < r ∧ r ≤ 3 / 2 * N.c₃ ∧ 2 * (N.c₁ + N.c₂ + N.c₃) * ⟪A (P 1), A (P 1)⟫ ≤
      r * ((1 - N.c₁ - N.c₃) * ⟪A (P 2), A (P 2)⟫ - N.c₂ * ⟪A (P 1), A (P 2)⟫) := by
  obtain ⟨σ, r, lam, σ1, r0, r1, hlam, H⟩ := low_pair S h1 h2 h3
  have R := tip_rows hD hL S.twoLarge H
  have G := short_of_not hD hL S.twoLarge
  refine ⟨r, r0, r1, ?_⟩
  have k1 := mul_le_mul_of_nonneg_left G.ja H.lam0
  have k2 := mul_le_mul_of_nonneg_left G.kb (mul_pos H.z0 S.c₁).le
  have k3 := mul_le_mul_of_nonneg_right hlam G.j0.le
  have : 0 ≤ (1 - σ) * (r * ((1 - N.c₁ - N.c₃) * ⟪A (P 2), A (P 2)⟫ - N.c₂ * ⟪A (P 1), A (P 2)⟫) - lam * ⟪A (P 1), A (P 1)⟫) := by
    linarith
  linarith [nonneg_of_mul_nonneg_right this (sub_pos.2 σ1)]

/-- **A low tip.** If `3 (c₁ + c₂ + c₃)` is at most `(1 - q) / p`, `(1 - v) / b`, `(1 - a (1 - p) / q) / u` and `(1 - u (1 - b) / v) / a`, then the
  solid is
locally Rupert, and so is every linear image of it. -/
theorem sameRow_low_tip (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : SameRow N) (h1 : 3 * (N.c₁ + N.c₂ + N.c₃) * N.p ≤ 1 - N.q)
    (h2 : 3 * (N.c₁ + N.c₂ + N.c₃) * N.b ≤ 1 - N.v) (h3 : 3 * (N.c₁ + N.c₂ + N.c₃) * (N.u * N.q) ≤ N.q - N.a * (1 - N.p))
    (h4 : 3 * (N.c₁ + N.c₂ + N.c₃) * (N.a * N.v) ≤ N.v - N.u * (1 - N.b))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  by_contra hL
  obtain ⟨hD', hL'⟩ := mirror_same hD hL
  have G := short_of_not hD hL S.twoLarge
  obtain ⟨r, r0, r1, R⟩ := low_row hD hL S h1 h2 h3
  have e : N.c₁ + N.c₃ + N.c₂ = N.c₁ + N.c₂ + N.c₃ := by ring
  obtain ⟨w, w0, w1, W⟩ := low_row hD' hL' S.mirrored (by simpa only [mirror, e] using h2) (by simpa only [mirror, e] using h1)
    (by simpa only [mirror, e] using h4)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mirror, real_inner_comm (A (P 1)) (A (P 2)), e] at W w1
  have e3 : 3 * (N.c₁ + N.c₂ + N.c₃) < 1 := by
    have : 3 * (N.c₁ + N.c₂ + N.c₃) * N.p < 1 * N.p := by linarith [S.pq]
    exact lt_of_mul_lt_mul_right this S.p.le
  have c1 := S.c₁
  have c2 := S.c₂
  have c3 := S.c₃
  have j0 := G.j0
  have k0 := G.k0
  have jk := G.jk
  generalize ⟪A (P 1), A (P 1)⟫ = j at *
  generalize ⟪A (P 2), A (P 2)⟫ = k at *
  generalize ⟪A (P 1), A (P 2)⟫ = h at *
  have rc : r * N.c₂ ≤ 1 / 2 * N.c₃ := by
    have i1 := mul_le_mul_of_nonneg_right r1 c2.le
    have i2 := mul_le_mul_of_nonneg_left (show N.c₂ ≤ 1 / 3 by linarith) c3.le
    linarith
  have rc' : r * N.c₂ ≤ 1 / 2 * N.c₂ := by
    have i1 := mul_le_mul_of_nonneg_right (show r ≤ 1 / 2 by linarith) c2.le
    linarith
  have wc : w * N.c₃ ≤ 1 / 2 * N.c₂ := by
    have i1 := mul_le_mul_of_nonneg_right w1 c3.le
    have i2 := mul_le_mul_of_nonneg_left (show N.c₃ ≤ 1 / 3 by linarith) c2.le
    linarith
  have wc' : w * N.c₃ ≤ 1 / 2 * N.c₃ := by
    have i1 := mul_le_mul_of_nonneg_right (show w ≤ 1 / 2 by linarith) c3.le
    linarith
  have s0 : 0 ≤ r * N.c₂ + w * N.c₃ := (add_pos (mul_pos r0 c2) (mul_pos w0 c3)).le
  have t1 := mul_le_mul_of_nonneg_left jk s0
  have rk : r * (1 - N.c₁ - N.c₃) ≤ 3 / 2 * N.c₃ := by linarith [mul_pos r0 c1, mul_pos r0 c3]
  have wj : w * (1 - N.c₁ - N.c₂) ≤ 3 / 2 * N.c₂ := by linarith [mul_pos w0 c1, mul_pos w0 c2]
  have t2 := mul_le_mul_of_nonneg_right rk k0.le
  have t3 := mul_le_mul_of_nonneg_right wj j0.le
  have t4 := mul_le_mul_of_nonneg_right (show r * N.c₂ + w * N.c₃ ≤ N.c₂ by linarith) j0.le
  have t5 := mul_le_mul_of_nonneg_right (show r * N.c₂ + w * N.c₃ ≤ N.c₃ by linarith) k0.le
  have t6 := mul_pos c1 j0
  have t7 := mul_pos c1 k0
  have t8 := mul_pos c3 j0
  have t9 := mul_pos c2 k0
  linarith

/-! ## The test -/

/-- The factor of `-I · J` in the sum of the two rows at the tip, `λ y + (y - x) c₂` times the row `(J - r K) · (I - J)` and `z (1 - c₃)` times the
  row
`(K - w J) · (I - K)`. -/
def coefP (N : Nums) (w x y z lam : ℝ) : ℝ := lam * (1 - y) - (y - x) * (N.c₁ + N.c₂) + w * (z * (1 - N.c₃))

/-- The factor of `-I · K` in the same sum. -/
def coefQ (N : Nums) (r x y z lam : ℝ) : ℝ := r * (lam * y + (y - x) * N.c₂) - z * (1 - N.c₁ - N.c₃)

/-- The factor of `J · K` in the same sum. -/
def coefH (N : Nums) (r w x y z lam : ℝ) : ℝ :=
  r * (lam * y + (y - x) * N.c₂) + w * (z * (1 - N.c₃)) - z * N.c₂ - (y - x) * (1 - N.c₃)

/-- The conditions for the views `K - w J` and `J - r K`: they are not beyond the tip, and beyond the planes `I Y Z` and `X Y Z`. -/
structure Tilt (N : Nums) (r w : ℝ) : Prop where
  r0 : 0 ≤ r
  w0 : 0 ≤ w
  tij : r * (1 - N.c₁ - N.c₂) ≤ N.c₃
  tik : w * (1 - N.c₁ - N.c₃) ≤ N.c₂
  iyz : w * (N.v * (1 - N.p)) < N.q * (1 - N.b)
  iyz' : r * (N.q * (1 - N.b)) < N.v * (1 - N.p)
  xyz : w * (N.b * N.u - N.p * N.u + N.p * N.v) < N.a * N.p + N.b * N.q - N.a * N.b
  xyz' : r * (N.p * N.a - N.b * N.a + N.b * N.q) < N.u * N.b + N.p * N.v - N.u * N.p

theorem Tilt.mirrored {r w : ℝ} (R : Tilt N r w) : Tilt (mirror N) w r :=
  ⟨R.w0, R.r0, R.tik, R.tij, R.iyz', R.iyz, R.xyz', R.xyz⟩

/-- **The sum of four rows.** -/
theorem tip_and_tilt_rows (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (hL : ¬ IsLocallyRupert (univ.image fun i => A (pt N P i))) (S : TwoLarge N)
    {r w x y z lam : ℝ} (R : Tilt N r w) (H : TipPair N x y z lam) :
    0 ≤ -coefP N w x y z lam * ⟪A (P 0), A (P 1)⟫ - coefQ N r x y z lam * ⟪A (P 0), A (P 2)⟫ +
      coefH N r w x y z lam * ⟪A (P 1), A (P 2)⟫ := by
  obtain ⟨hD', hL'⟩ := mirror_same hD hL
  have T := tip_rows hD hL S H
  have K := row_K hD hL S R.w0 R.tik R.iyz R.xyz
  have J := row_K hD' hL' S.mirrored R.r0 R.tij R.iyz' R.xyz'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, real_inner_comm (A (P 1)) (A (P 2))] at J
  have U0 : 0 ≤ lam * y + (y - x) * N.c₂ :=
    add_nonneg (mul_nonneg H.lam0 (H.x0.le.trans H.xy)) (mul_nonneg (sub_nonneg.2 H.xy) S.c₂.le)
  have W0 : 0 ≤ z * (1 - N.c₃) := mul_nonneg H.z0.le (by linarith [S.sum, S.c₁, S.c₂])
  have k1 := mul_nonneg U0 J
  have k2 := mul_nonneg W0 K
  unfold coefP coefQ coefH
  linarith

/-- The end of the test. -/
theorem end_of_test (S : TwoLarge N) {al be j k h p₀ q₀ h₀ : ℝ} (G : Short N al be j k h) (R : 0 ≤ -p₀ * al - q₀ * be + h₀ * h)
    (P0 : 0 < p₀) (Q0 : 0 < q₀) (H0 : 0 ≤ h₀)
    (last : h₀ * ((1 - N.b) * (1 - N.p)) < p₀ * (N.v * (1 - N.p)) + q₀ * (N.q * (1 - N.b))) : False := by
  have al0 := G.j0.trans_le G.ja
  have be0 := G.k0.trans_le G.kb
  have b' := sub_pos.2 S.b1
  have p' := sub_pos.2 S.p1
  have i1 := mul_pos P0 al0
  have i2 := mul_pos Q0 be0
  rcases le_or_gt h 0 with h1 | h1
  · linarith [mul_nonpos_of_nonneg_of_nonpos H0 h1]
  · have k1 := mul_le_mul_of_nonneg_left G.ha (mul_pos P0 p').le
    have k2 := mul_le_mul_of_nonneg_left G.hb (mul_pos Q0 b').le
    have k3 := mul_lt_mul_of_pos_right last h1
    have k4 := mul_nonneg (mul_pos b' p').le R
    linarith

/-- **The test, with weights.** Take the two rows at the tip with the weight `g`, and those of the mirror image with the weight `g'`; a weight `0`
  needs no
views. Suppose that the total factors `P₀` and `Q₀` are positive and `0 ≤ H₀ < P₀ v / (1 - b) + Q₀ q / (1 - p)`. Then the solid is locally Rupert, and
so is every linear image of it. There is no upper bound for `v` and `q`. -/
theorem twoLarge_test (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : TwoLarge N) {r w x y z lam x' y' z' lam' g g' : ℝ} (R : Tilt N r w)
    (g0 : 0 ≤ g) (g0' : 0 ≤ g') (H : g ≠ 0 → TipPair N x y z lam) (H' : g' ≠ 0 → TipPair (mirror N) x' y' z' lam') {p₀ q₀ h₀ : ℝ}
    (hp : p₀ = g * coefP N w x y z lam + g' * coefQ (mirror N) w x' y' z' lam')
    (hq : q₀ = g * coefQ N r x y z lam + g' * coefP (mirror N) r x' y' z' lam')
    (hh : h₀ = g * coefH N r w x y z lam + g' * coefH (mirror N) w r x' y' z' lam')
    (P0 : 0 < p₀) (Q0 : 0 < q₀) (H0 : 0 ≤ h₀)
    (last : h₀ * ((1 - N.b) * (1 - N.p)) < p₀ * (N.v * (1 - N.p)) + q₀ * (N.q * (1 - N.b)))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  by_contra hL
  obtain ⟨hD', hL'⟩ := mirror_same hD hL
  refine end_of_test S (short_of_not hD hL S) ?_ P0 Q0 H0 last
  have k1 : 0 ≤ g * (-coefP N w x y z lam * ⟪A (P 0), A (P 1)⟫ - coefQ N r x y z lam * ⟪A (P 0), A (P 2)⟫ +
      coefH N r w x y z lam * ⟪A (P 1), A (P 2)⟫) := by
    rcases eq_or_ne g 0 with e | e
    · rw [e, zero_mul]
    · exact mul_nonneg g0 (tip_and_tilt_rows hD hL S R (H e))
  have k2 : 0 ≤ g' * (-coefP (mirror N) r x' y' z' lam' * ⟪A (P 0), A (P 2)⟫ - coefQ (mirror N) w x' y' z' lam' * ⟪A (P 0), A (P 1)⟫ +
      coefH (mirror N) w r x' y' z' lam' * ⟪A (P 1), A (P 2)⟫) := by
    rcases eq_or_ne g' 0 with e | e
    · rw [e, zero_mul]
    · have := tip_and_tilt_rows hD' hL' S.mirrored R.mirrored (H' e)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, real_inner_comm (A (P 1)) (A (P 2))] at this
      exact mul_nonneg g0' this
  rw [hp, hq, hh]
  linarith

/-! ## The explicit views -/

/-- **The explicit views.** `r = c₃ / (1 - c₁ - c₂)`, `w = c₂ / (1 - c₁ - c₃)`, `σ = (1 - q) / p`, `L = (a - 1) / u`; `z` is the larger one of
`r (1 - σ) / (1 + L r)` and `(w - σ) / (w + L)`; `x = σ + L z`, `y = max w x`; and `λ` has its largest value. -/
structure TipViews (N : Nums) (r w x y z lam : ℝ) : Prop where
  hr : r = N.c₃ / (1 - N.c₁ - N.c₂)
  hw : w = N.c₂ / (1 - N.c₁ - N.c₃)
  hz : z = max (r * (1 - (1 - N.q) / N.p) / (1 + (N.a - 1) / N.u * r)) ((w - (1 - N.q) / N.p) / (w + (N.a - 1) / N.u))
  hx : x = (1 - N.q) / N.p + (N.a - 1) / N.u * z
  hy : y = max w x
  hlam : lam = ((N.q - N.a * (1 - N.p)) * (1 - N.c₃) - N.q * N.u * N.c₁) / (N.u * (1 - N.p)) - N.c₂

/-- The explicit views satisfy the conditions of the two rows if `λ ≥ 0`, `x > 0`, `z < ρ + M x`, `w` is as in `Tilt`, and `cone` holds. The condition
`x > 0` holds for `q < 1`. -/
theorem TipViews.tipPair (S : TwoLarge N) {r w x y z lam : ℝ} (C : TipViews N r w x y z lam) (lam0 : 0 ≤ lam) (x0 : 0 < x)
    (zr : N.a * N.b * z < N.a * (1 - N.v) + N.b * (N.u - 1) * x)
    (xyz : w * (N.b * N.u - N.p * N.u + N.p * N.v) < N.a * N.p + N.b * N.q - N.a * N.b)
    (cone : N.c₁ * (N.a + N.q * (N.u - 1)) ≤ N.p * (N.a * (1 - N.c₃) + (N.u - 1) * (N.c₂ + lam))) : TipPair N x y z lam := by
  have s0 := S.rest
  have c2 := S.c₂
  have c3 := S.c₃
  have d12 : 0 < 1 - N.c₁ - N.c₂ := by linarith
  have d13 : 0 < 1 - N.c₁ - N.c₃ := by linarith
  have p' := sub_pos.2 S.p1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (1 - N.q) / N.p := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (N.a - 1) / N.u := ⟨_, rfl⟩
  have hr : (1 - N.c₁ - N.c₂) * r = N.c₃ := by rw [C.hr]; exact mul_div_cancel₀ _ d12.ne'
  have hw : (1 - N.c₁ - N.c₃) * w = N.c₂ := by rw [C.hw]; exact mul_div_cancel₀ _ d13.ne'
  have hlam : N.u * (1 - N.p) * (N.c₂ + lam) = (N.q - N.a * (1 - N.p)) * (1 - N.c₃) - N.q * N.u * N.c₁ := by
    rw [C.hlam, add_sub_cancel]
    exact mul_div_cancel₀ _ (mul_pos S.u p').ne'
  have Cz := C.hz
  have Cx := C.hx
  rw [← hσ, ← hL] at Cz Cx
  have pσ : N.p * σ = 1 - N.q := by rw [hσ]; exact mul_div_cancel₀ _ S.p.ne'
  have uL : N.u * L = N.a - 1 := by rw [hL]; exact mul_div_cancel₀ _ S.u.ne'
  have L0 : 0 ≤ L := hL ▸ div_nonneg (sub_nonneg.2 S.a1) S.u.le
  have r0 : 0 < r := pos_of_mul_pos_right (hr ▸ c3) d12.le
  have w0 : 0 < w := pos_of_mul_pos_right (hw ▸ c2) d13.le
  have r1 : r < 1 := by
    have : (1 - N.c₁ - N.c₂) * r < (1 - N.c₁ - N.c₂) * 1 := by linarith
    exact lt_of_mul_lt_mul_left this d12.le
  have w1 : w < 1 := by
    have : (1 - N.c₁ - N.c₃) * w < (1 - N.c₁ - N.c₃) * 1 := by linarith
    exact lt_of_mul_lt_mul_left this d13.le
  have σ' : 0 < 1 - σ := by
    have : N.p * σ < N.p * 1 := by linarith [S.pq]
    linarith [lt_of_mul_lt_mul_left this S.p.le]
  have e1 : 0 < 1 + L * r := add_pos_of_pos_of_nonneg one_pos (mul_nonneg L0 r0.le)
  have e2 : 0 < w + L := add_pos_of_pos_of_nonneg w0 L0
  have z1 : r * (1 - σ) ≤ z * (1 + L * r) := (div_le_iff₀ e1).1 (Cz ▸ le_max_left _ _)
  have z2 : w - σ ≤ z * (w + L) := (div_le_iff₀ e2).1 (Cz ▸ le_max_right _ _)
  have z0 : 0 < z := (div_pos (mul_pos r0 σ') e1).trans_le (Cz ▸ le_max_left _ _)
  have e3 : 0 < 1 + L := by linarith
  have Ls : 0 < L + σ := by
    rcases max_choice (r * (1 - σ) / (1 + L * r)) ((w - σ) / (w + L)) with h | h
    · have k1 : z * (1 + L * r) = r * (1 - σ) := by rw [Cz, h]; exact div_mul_cancel₀ _ e1.ne'
      have k2 : 0 < x * (1 + L * r) := mul_pos x0 e1
      have k3 := congrArg (L * ·) k1
      have k4 := mul_nonneg L0 (sub_pos.2 r1).le
      rw [Cx] at k2
      linarith
    · have k1 : z * (w + L) = w - σ := by rw [Cz, h]; exact div_mul_cancel₀ _ e2.ne'
      have k2 : 0 < x * (w + L) := mul_pos x0 e2
      have k3 := congrArg (L * ·) k1
      rw [Cx] at k2
      have k4 : 0 < w * (L + σ) := by linarith
      exact pos_of_mul_pos_right k4 w0.le
  have z3 : z < (1 - σ) / (1 + L) := by
    rw [Cz]
    refine max_lt ?_ ?_
    · rw [div_lt_div_iff₀ e1 e3]
      linarith [mul_pos σ' (sub_pos.2 r1)]
    · rw [div_lt_div_iff₀ e2 e3]
      linarith [mul_pos (sub_pos.2 w1) Ls]
  rw [lt_div_iff₀ e3] at z3
  have xz : x + z < 1 := by linarith
  have tik : w * (1 - z) ≤ x := by linarith
  have z4 : z < 1 := by linarith
  have xs : N.p * N.u * x = N.u * (1 - N.q) + N.p * (N.a - 1) * z := by
    rw [Cx, ← pσ, ← uL]; ring
  have front : 0 < N.a * N.v + N.q * N.u - N.q * N.v - (N.b * N.u - N.p * N.u + N.p * N.v) * x - (N.a * N.p + N.b * N.q - N.a * N.b) * z := by
    have k0 : 0 < N.u - N.p * z := by
      have := mul_lt_mul_of_pos_right S.p1 z0
      linarith [S.u1]
    have k1 := mul_pos S.JXZ k0
    have k2 := congrArg (· * (N.b * N.u - N.p * N.u + N.p * N.v)) xs
    have : 0 < N.p * N.u * (N.a * N.v + N.q * N.u - N.q * N.v - (N.b * N.u - N.p * N.u + N.p * N.v) * x -
        (N.a * N.p + N.b * N.q - N.a * N.b) * z) := by linarith
    exact pos_of_mul_pos_right this (mul_pos S.p S.u).le
  have B0 := S.planeJ
  have Dz : w * (N.b * N.u - N.p * N.u + N.p * N.v) * z < (N.a * N.p + N.b * N.q - N.a * N.b) * z := mul_lt_mul_of_pos_right xyz z0
  refine ⟨lam0, x0, C.hy ▸ le_max_right _ _, C.hy ▸ max_lt w1 (by linarith), z0, xz, ?_, ?_, xs.le, zr, ?_, ?_, ?_, by linarith, cone⟩
  · have k1 := mul_nonneg L0 z0.le
    have k2 := mul_le_mul_of_nonneg_left (show σ ≤ y by rw [C.hy]; exact le_max_of_le_right (by linarith)) S.p.le
    linarith
  · have k1 := mul_le_mul_of_nonneg_left (show w ≤ y by rw [C.hy]; exact le_max_left _ _) d13.le
    linarith
  · have k1 := mul_le_mul_of_nonneg_left (show r ≤ r * x + z by rw [Cx]; linarith) d12.le
    have k2 := congrArg (· * x) hr
    linarith
  · have k1 := mul_le_mul_of_nonneg_left tik d13.le
    have k2 := congrArg (· * (1 - z)) hw
    linarith
  · rw [C.hy]
    rcases max_choice w x with h | h <;> rw [h]
    · have k1 := mul_le_mul_of_nonneg_left tik B0.le
      linarith
    · have D0 : 0 < N.a * N.p + N.b * N.q - N.a * N.b := (mul_pos w0 B0).trans xyz
      linarith [mul_pos D0 z0]

/-- If the first piece (`sameRow_one`) does not apply, then the view `K - w J` is beyond the planes `I Y Z` and `X Y Z`. -/
theorem tilt_half (S : TwoLarge N) {w : ℝ} (hw : w = N.c₂ / (1 - N.c₁ - N.c₃))
    (h : N.c₂ * (N.v - N.u * (1 - N.b)) ≤ N.a * (1 - N.b) * (1 - N.c₁ - N.c₃)) :
    0 ≤ w ∧ w * (1 - N.c₁ - N.c₃) ≤ N.c₂ ∧ w * (N.v * (1 - N.p)) < N.q * (1 - N.b) ∧
      w * (N.b * N.u - N.p * N.u + N.p * N.v) < N.a * N.p + N.b * N.q - N.a * N.b := by
  have d13 : 0 < 1 - N.c₁ - N.c₃ := by linarith [S.rest, S.c₂]
  have b' := sub_pos.2 S.b1
  have V : 0 < N.v - N.u * (1 - N.b) := S.mirrored.qa
  have e : w * (1 - N.c₁ - N.c₃) = N.c₂ := by rw [hw]; exact div_mul_cancel₀ _ d13.ne'
  have k : w * (N.v - N.u * (1 - N.b)) ≤ N.a * (1 - N.b) := by
    have : (1 - N.c₁ - N.c₃) * (w * (N.v - N.u * (1 - N.b))) ≤ (1 - N.c₁ - N.c₃) * (N.a * (1 - N.b)) := by
      have := congrArg (· * (N.v - N.u * (1 - N.b))) e
      linarith
    exact le_of_mul_le_mul_left this d13
  have I := sub_pos.2 S.IYZ
  refine ⟨hw ▸ (div_pos S.c₂ d13).le, e.le, ?_, ?_⟩
  · have k1 := mul_le_mul_of_nonneg_right k (mul_pos S.v (sub_pos.2 S.p1)).le
    have k2 := mul_pos b' I
    have : (N.v - N.u * (1 - N.b)) * (w * (N.v * (1 - N.p))) < (N.v - N.u * (1 - N.b)) * (N.q * (1 - N.b)) := by linarith
    exact lt_of_mul_lt_mul_left this V.le
  · have k1 := mul_le_mul_of_nonneg_right k S.planeJ.le
    have k2 := mul_pos S.b I
    have : (N.v - N.u * (1 - N.b)) * (w * (N.b * N.u - N.p * N.u + N.p * N.v)) <
        (N.v - N.u * (1 - N.b)) * (N.a * N.p + N.b * N.q - N.a * N.b) := by linarith
    exact lt_of_mul_lt_mul_left this V.le

/-- The explicit views for two large coefficients in one row. Only `λ ≥ 0` and `z < ρ + M x` are left as conditions. -/
theorem TipViews.tipPair_sameRow (S : SameRow N) {r w x y z lam : ℝ} (C : TipViews N r w x y z lam) (R : Tilt N r w) (lam0 : 0 ≤ lam)
    (zr : N.a * N.b * z < N.a * (1 - N.v) + N.b * (N.u - 1) * x) : TipPair N x y z lam := by
  have p' := sub_pos.2 S.p1
  have L0 : 0 ≤ (N.a - 1) / N.u := div_nonneg (sub_nonneg.2 S.a1) S.u.le
  have σ0 : 0 < (1 - N.q) / N.p := div_pos (sub_pos.2 S.q1) S.p
  have σ1 : 0 < 1 - (1 - N.q) / N.p := by
    have : (1 - N.q) / N.p < 1 := (div_lt_one S.p).2 (by linarith [S.pq])
    linarith
  have z0 : 0 ≤ z := by
    rw [C.hz]
    exact le_max_of_le_left (div_nonneg (mul_nonneg R.r0 σ1.le) (add_nonneg zero_le_one (mul_nonneg L0 R.r0)))
  have x0 : 0 < x := by rw [C.hx]; exact add_pos_of_pos_of_nonneg σ0 (mul_nonneg L0 z0)
  refine C.tipPair S.twoLarge lam0 x0 zr R.xyz (cone_of_le S.twoLarge (S.q1.le.trans S.a1) lam0 (le_of_eq ?_))
  rw [C.hlam, add_sub_cancel, mul_div_cancel₀ _ (mul_pos S.u p').ne']
  exact sub_add_cancel _ _

/-- Two large coefficients in one row: the solid is locally Rupert, or the views `K - w J` and `J - r K` are as in `Tilt`. -/
theorem tilt_or (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : SameRow N) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => A (pt N P i)) ∨ Tilt N (N.c₃ / (1 - N.c₁ - N.c₂)) (N.c₂ / (1 - N.c₁ - N.c₃)) := by
  rcases lt_or_ge (N.a * (1 - N.b) * (1 - N.c₁ - N.c₃)) (N.c₂ * (N.v - N.u * (1 - N.b))) with h | h
  · exact Or.inl (sameRow_one hD S h A)
  rcases lt_or_ge (N.u * (1 - N.p) * (1 - N.c₁ - N.c₂)) (N.c₃ * (N.q - N.a * (1 - N.p))) with h' | h'
  · exact Or.inl (sameRow_one' hD S h' A)
  obtain ⟨w0, w1, w2, w3⟩ := tilt_half S.twoLarge rfl h
  obtain ⟨r0, r1, r2, r3⟩ := tilt_half S.twoLarge.mirrored rfl h'
  exact Or.inr ⟨r0, w0, r1, w1, w2, r2, w3, r3⟩

/-- **The test with the explicit views on both sides.** `f ≥ 0` is the weight of the mirror image. -/
theorem sameRow_test_two (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : SameRow N) {r w x y z lam x' y' z' lam' f p₀ q₀ h₀ : ℝ}
    (C : TipViews N r w x y z lam) (C' : TipViews (mirror N) w r x' y' z' lam') (lam0 : 0 ≤ lam) (lam0' : 0 ≤ lam')
    (zr : N.a * N.b * z < N.a * (1 - N.v) + N.b * (N.u - 1) * x) (zr' : N.u * N.p * z' < N.u * (1 - N.q) + N.p * (N.a - 1) * x')
    (f0 : 0 ≤ f) (hp : p₀ = coefP N w x y z lam + f * coefQ (mirror N) w x' y' z' lam')
    (hq : q₀ = coefQ N r x y z lam + f * coefP (mirror N) r x' y' z' lam')
    (hh : h₀ = coefH N r w x y z lam + f * coefH (mirror N) w r x' y' z' lam') (P0 : 0 < p₀) (Q0 : 0 < q₀) (H0 : 0 ≤ h₀)
    (last : h₀ * ((1 - N.b) * (1 - N.p)) < p₀ * (N.v * (1 - N.p)) + q₀ * (N.q * (1 - N.b)))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  rcases tilt_or hD S A with h | R
  · exact h
  rw [← C.hr, ← C.hw] at R
  exact twoLarge_test hD S.twoLarge R zero_le_one f0 (fun _ => C.tipPair_sameRow S R lam0 zr)
    (fun _ => C'.tipPair_sameRow S.mirrored R.mirrored lam0' zr') (by rw [hp, one_mul]) (by rw [hq, one_mul]) (by rw [hh, one_mul])
    P0 Q0 H0 last A

/-- **The test with the explicit views on one side.** -/
theorem sameRow_test_one (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : SameRow N) {r w x y z lam : ℝ}
    (C : TipViews N r w x y z lam) (lam0 : 0 ≤ lam) (zr : N.a * N.b * z < N.a * (1 - N.v) + N.b * (N.u - 1) * x)
    (P0 : 0 < coefP N w x y z lam) (Q0 : 0 < coefQ N r x y z lam) (H0 : 0 ≤ coefH N r w x y z lam)
    (last : coefH N r w x y z lam * ((1 - N.b) * (1 - N.p)) <
      coefP N w x y z lam * (N.v * (1 - N.p)) + coefQ N r x y z lam * (N.q * (1 - N.b)))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  rcases tilt_or hD S A with h | R
  · exact h
  rw [← C.hr, ← C.hw] at R
  exact twoLarge_test hD S.twoLarge R zero_le_one le_rfl (x' := 0) (y' := 0) (z' := 0) (lam' := 0)
    (fun _ => C.tipPair_sameRow S R lam0 zr) (fun h => absurd rfl h)
    (by rw [one_mul, zero_mul, add_zero]) (by rw [one_mul, zero_mul, add_zero]) (by rw [one_mul, zero_mul, add_zero]) P0 Q0 H0 last A

end MinimalityExtra.TwoRowStar

/-! ## The theorems about the points -/

namespace MinimalityExtra

open MinimalityExtra.TiePair MinimalityExtra.TwoRowStar

/-- The seven points of the statements are the points `pt` of the numbers. -/
theorem sevenPoints_eq_pt (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ) :
    ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2] =
      fun i => (LinearEquiv.refl ℝ ℝ³) (pt ⟨a, b, u, v, p, q, c₁, c₂, c₃⟩ P i) := by
  funext i
  fin_cases i <;> simp [pt, vec, Nums.e]

/-- The hypotheses of the statements for the points give `SameRow`. -/
theorem sameRow_of_numbers {a u b v p q c₁ c₂ c₃ : ℝ} (a1 : 1 ≤ a) (u1 : 1 ≤ u) (b1 : b < 1) (v1 : v < 1) (p1 : p < 1) (q1 : q < 1)
    (bv : 1 < b + v) (pq : 1 < p + q) (IYZ : a * v * (1 - p) + u * q * (1 - b) < v * q) (c10 : 0 < c₁) (c20 : 0 < c₂) (c30 : 0 < c₃)
    (csum : c₁ + c₂ + c₃ < 1) : SameRow ⟨a, b, u, v, p, q, c₁, c₂, c₃⟩ :=
  ⟨⟨zero_lt_one.trans_le a1, zero_lt_one.trans_le u1, show 0 < b by linarith, show 0 < v by linarith, show 0 < p by linarith,
    show 0 < q by linarith, c10, c20, c30, csum, pq, show 1 < a + u by linarith, bv⟩, a1, u1, b1, v1, p1, q1, IYZ⟩

/-- **A low tip, two large coefficients in one row.** If `c₁ + c₂ + c₃` is at most a third of each of `(1 - q) / p`, `(1 - v) / b`,
`(1 - a (1 - p) / q) / u` and `(1 - u (1 - b) / v) / a`, then the solid is locally Rupert, for all lengths and angles. There is no condition for the
ratios of `c₁`, `c₂`, `c₃`, and `a = u = 1` is allowed.

Why: The row of `I - σ J` against `K - T - λ J` and the row of `I - σ J - z K` against `T - K` add up to a bound of `J · J` by a small multiple of
  `K · K` and
`J · K`. The mirror image bounds `K · K` in the same way. -/
theorem sixVerticesAndALowTipWithTwoLargeInARowAreLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → b < 1 → v < 1 → p < 1 → q < 1 → 1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ →
    c₁ + c₂ + c₃ ≤ min (min ((1 - q) / p) ((1 - v) / b)) (min ((1 - a * ((1 - p) / q)) / u) ((1 - u * ((1 - b) / v)) / a)) / 3 →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 h
  have p0 : 0 < p := by linarith
  have q0 : 0 < q := by linarith
  have b0 : 0 < b := by linarith
  have v0 : 0 < v := by linarith
  have a0 := zero_lt_one.trans_le a1
  have u0 := zero_lt_one.trans_le u1
  have h' : 3 * (c₁ + c₂ + c₃) ≤
      min (min ((1 - q) / p) ((1 - v) / b)) (min ((1 - a * ((1 - p) / q)) / u) ((1 - u * ((1 - b) / v)) / a)) := by linarith
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (le_min_iff.1 h').imp le_min_iff.1 le_min_iff.1
  rw [le_div_iff₀ p0] at h1
  rw [le_div_iff₀ b0] at h2
  rw [le_div_iff₀ u0] at h3
  rw [le_div_iff₀ a0] at h4
  have h5 : 3 * (c₁ + c₂ + c₃) * (u * q) ≤ q - a * (1 - p) := by
    have k := mul_le_mul_of_nonneg_right h3 q0.le
    have e : (1 - a * ((1 - p) / q)) * q = q - a * (1 - p) := by field_simp
    linarith
  have h6 : 3 * (c₁ + c₂ + c₃) * (a * v) ≤ v - u * (1 - b) := by
    have k := mul_le_mul_of_nonneg_right h4 v0.le
    have e : (1 - u * ((1 - b) / v)) * v = v - u * (1 - b) := by field_simp
    linarith
  have csum : c₁ + c₂ + c₃ < 1 := by
    have : 3 * (c₁ + c₂ + c₃) * p < 1 * p := by linarith
    have := lt_of_mul_lt_mul_right this p0.le
    linarith
  rw [sevenPoints_eq_pt]
  exact sameRow_low_tip (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (sameRow_of_numbers a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum) h1 h2 h5 h6 _

/-- **One pair of opposing rows at the tip, two large coefficients in one row.** Put `s = (1 - p) / q`, `t = (1 - b) / v`, `σ = (1 - q) / p`,
`L = (a - 1) / u`, `r = c₃ / (1 - c₁ - c₂)`, `w = c₂ / (1 - c₁ - c₃)`, and define `z`, `x`, `y`, `λ`, `U`, `W` as in the statement. Suppose `λ ≥ 0`
  and
`z < (1 - v) / b + (u - 1) x / a`, so that the two views `I - y J` and `I - x J - z K` exist. If `P₀, Q₀ > 0` and
`0 ≤ H₀ < P₀ / t + Q₀ / s`, then the solid is locally Rupert, for all lengths and angles. -/
theorem sixVerticesAndATipWithTwoLargeInARowOpposingRowsPieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ s t σ L r w x y z lam U W P₀ Q₀ H₀ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → b < 1 → v < 1 → p < 1 → q < 1 → 1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    s = (1 - p) / q → t = (1 - b) / v → σ = (1 - q) / p → L = (a - 1) / u → r = c₃ / (1 - c₁ - c₂) → w = c₂ / (1 - c₁ - c₃) →
    z = max (r * (1 - σ) / (1 + L * r)) ((w - σ) / (w + L)) → x = σ + L * z → y = max w x →
    lam = ((1 - a * s) / u * (1 - c₃) - c₁) / s - c₂ →
    U = lam * y + (y - x) * c₂ → W = z * (1 - c₃) →
    P₀ = lam * (1 - y) - (y - x) * (c₁ + c₂) + w * W → Q₀ = r * U - z * (1 - c₁ - c₃) →
    H₀ = r * U + w * W - z * c₂ - (y - x) * (1 - c₃) →
    0 ≤ lam → z < (1 - v) / b + (u - 1) / a * x → 0 < P₀ → 0 < Q₀ → 0 ≤ H₀ → H₀ < P₀ / t + Q₀ / s →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ s t σ L r w x y z lam U W P₀ Q₀ H₀ hP a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum hs ht hσ hL hr hw hz hx hy
    hlam hU hW hP₀ hQ₀ hH₀ lam0 zr P0 Q0 H0 last
  have b0 : 0 < b := by linarith
  have v0 : 0 < v := by linarith
  have q0 : 0 < q := by linarith
  have a0 := zero_lt_one.trans_le a1
  have u0 := zero_lt_one.trans_le u1
  have b' := sub_pos.2 b1
  have p' := sub_pos.2 p1
  have zr' : a * b * z < a * (1 - v) + b * (u - 1) * x := by
    have k := mul_lt_mul_of_pos_left zr (mul_pos a0 b0)
    have e : a * b * ((1 - v) / b + (u - 1) / a * x) = a * (1 - v) + b * (u - 1) * x := by field_simp
    linarith
  have last' : H₀ * ((1 - b) * (1 - p)) < P₀ * (v * (1 - p)) + Q₀ * (q * (1 - b)) := by
    have k := mul_lt_mul_of_pos_right last (mul_pos b' p')
    have e : (P₀ / t + Q₀ / s) * ((1 - b) * (1 - p)) = P₀ * (v * (1 - p)) + Q₀ * (q * (1 - b)) := by
      rw [hs, ht]
      have := b'.ne'
      have := p'.ne'
      field_simp
    linarith
  have hlam' : lam = ((q - a * (1 - p)) * (1 - c₃) - q * u * c₁) / (u * (1 - p)) - c₂ := by
    rw [hlam, hs]
    have := p'.ne'
    field_simp
  subst hσ hL hU hW hP₀ hQ₀ hH₀
  rw [sevenPoints_eq_pt]
  exact sameRow_test_one (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (sameRow_of_numbers a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum) ⟨hr, hw, hz, hx, hy, hlam'⟩ lam0 zr' P0 Q0 H0 last' _

/-! ## Examples -/

variable {P : Fin 3 → ℝ³}

/-- The hypotheses of `sameRow_low_tip` hold here, with `a = u = 1` and `c₂`, `c₃` much smaller than `c₁`. -/
example (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => A (pt ⟨1, 2 / 3, 1, 3 / 4, 2 / 3, 3 / 4, 1 / 10, 1 / 1000, 1 / 2000⟩ P i)) := by
  refine sameRow_low_tip hD (sameRow_of_numbers ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ A <;> norm_num

/-- The hypotheses of `sameRow_test_one` hold here. -/
example (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => A (pt ⟨1, 3 / 4, 39 / 20, 3 / 4, 19 / 20, 2 / 5, 1 / 4, 1 / 5, 1 / 20⟩ P i)) := by
  refine sameRow_test_one hD (sameRow_of_numbers ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (r := 1 / 11) (w := 2 / 7) (x := 12 / 19) (y := 12 / 19)
    (z := 7 / 209) (lam := 236 / 195) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ A <;> norm_num [coefP, coefQ, coefH]

/-- The hypotheses of `sameRow_test_two` hold here, with the weight `1`. The last inequality has the margin `1 / 44544` in the form `P + Q - s H`. -/
example (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => A (pt ⟨1, 2 / 3, 1, 3 / 4, 2 / 3, 3 / 4, 149 / 435, 26 / 145, 26 / 145⟩ P i)) := by
  refine sameRow_test_two hD (sameRow_of_numbers ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (r := 3 / 8) (w := 3 / 8) (x := 3 / 8) (y := 3 / 8)
    (z := 15 / 64) (lam := 11 / 145) (x' := 3 / 8) (y' := 3 / 8) (z' := 15 / 64) (lam' := 11 / 145) (f := 1)
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ rfl rfl rfl ?_ ?_ ?_ ?_ A <;>
  norm_num [coefP, coefQ, coefH, mirror]

/-- The hypotheses of `twoLarge_test` hold here, with three large coefficients `a`, `u`, `v` and the weight `0` of the mirror image. -/
example (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => A (pt ⟨1, 1 / 2, 7 / 5, 11 / 10, 9 / 10, 3 / 10, 1 / 10, 1 / 5, 1 / 10⟩ P i)) := by
  refine twoLarge_test hD (r := 1 / 7) (w := 1 / 4) (x := 7 / 9) (y := 7 / 9) (z := 2 / 63) (lam := 11 / 14) (x' := 0) (y' := 0) (z' := 0)
    (lam' := 0) (g := 1) (g' := 0) ?_ ?_ zero_le_one le_rfl (fun _ => ?_) (fun h => absurd rfl h) rfl rfl rfl ?_ ?_ ?_ ?_ A
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  · constructor <;> norm_num
  · constructor <;> norm_num
  all_goals norm_num [coefP, coefQ, coefH, mirror]

end MinimalityExtra
