module

public import MinimalityExtra.CoefficientEqualOne
public import MinimalityExtra.SmallDiagonal
public import MinimalityExtra.LargeDiagonalNumbers
public import MinimalityExtra.CappedOctahedron.Statements2
public import MinimalityExtra.CappedOctahedron.Statements3

/-!
# One coefficient larger than one, and a large diagonal coefficient

The solid is `tipAndTwoTriangles p q` with right angles at the tip. The letters are those of `MinimalityExtra.OneLargeCoefficient`: `(d, x, y) = q i`, `(p, e, z) = q j`, `(r, s, h) = q k`. Here `(r - 1) * (x + y - 1) < d * (s + h)`.

- `pierce_both`: the view through two piercing points, with both comparisons of heights.
- `foot_lt`: for two coefficients that are at most one, `A j` is higher than the tip in the direction `p i - p j`. There is no condition on the other coefficients.
- `quad_high`: the view from `p i` to `A k`, with the outline `p j`, `p k`, `A j`, `A k`.
- `large`: from the solid to the numbers of `MinimalityExtra.LargeDiagonalNumbers`.
- `diagonal_lt`: the diagonal coefficient `q i i` is smaller than the large coefficient. `short_edge`: the result, for both cases.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.OneLargeCoefficient

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry

section Solid

variable {q n : Fin 3 → Fin 3 → ℝ} {p : Fin 3 → ℝ³} {c h : Fin 3 → ℝ} {i j k : Fin 3} {w t : ℝ}

/-- The view through two piercing points, for right angles, with both comparisons. The coefficients may be larger than one. -/
theorem pierce_both (hp : LinearIndependent ℝ p) (S : Shape q n c) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (g1 : q j i - 1 < c i * (∑ m, q j m - 1)) (g2 : q i j - 1 < c j * (∑ m, q i m - 1)) :
    c i * ⟪p i, p i⟫ ≤ (1 - c i - c j) * ⟪p k, p k⟫ ∧ c j * ⟪p j, p j⟫ ≤ (1 - c i - c j) * ⟪p k, p k⟫ := by
  have di := S.diag i
  have dj := S.diag j
  have si : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have sj : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
  have k := (pierce_row hp S hij hjk hik (fun h => hN h.self) (u := c i • p i + c j • p j + (1 - c i - c j) • p k) (by linarith) (by linarith) rfl).1
  obtain ⟨h1, h2, h3⟩ := right_three hr hij hjk hik (c i) (c j) (1 - c i - c j)
  rwa [h1, h2, h3] at k

/-- **Two coefficients that are at most one.** In the direction `p i - p j`, the vertex `A j` is higher than the tip. The large coefficients can be anywhere else. -/
theorem foot_lt (hp : LinearIndependent ℝ p) (S : Shape q n c) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (z1 : q j k ≤ 1) (s1 : q k j ≤ 1) :
    q j j * ⟪p j, p j⟫ < q j i * ⟪p i, p i⟫ := by
  have Wi : 0 < ⟪p i, p i⟫ := real_inner_self_pos.2 (hp.ne_zero i)
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  have cj := S.c_pos j
  have ck := S.c_pos k
  have P := (pierce_both hp S hr hN hjk hik.symm hij.symm (by linarith [mul_pos cj (Shape.R_pos S k)]) (by linarith [mul_pos ck (Shape.R_pos S j)])).1
  have f0 : 0 < 1 - c j - c k := pos_of_mul_pos_left ((mul_pos cj Wj).trans_le P) Wi.le
  have dj := S.diag j
  rw [sum_three hij hjk hik fun m => q j m] at dj
  have p0 := S.pos j i
  refine lt_of_mul_lt_mul_left (a := 1 - c j) ?_ (by linarith)
  have k1 : (1 - c j) * (q j j * ⟪p j, p j⟫) = (q j i + q j k - 1) * (c j * ⟪p j, p j⟫) := by linear_combination (-⟪p j, p j⟫) * dj
  have k2 := mul_le_mul_of_nonneg_right (by linarith : q j i + q j k - 1 ≤ q j i) (mul_pos cj Wj).le
  have k3 := mul_le_mul_of_nonneg_left P p0.le
  have k4 := mul_pos (mul_pos p0 ck) Wi
  rw [k1]; linarith

/-- **The view from `p i` to `A k`**, for right angles. The outline is `p j`, `p k`, `A j`, `A k`. The condition `low` says which diagonal is the higher one. -/
theorem quad_high (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (r1 : 1 < q k i) (high : (q k i - 1) * (q i j + q i k - 1) ≤ q i i * (q k j + q k k)) (N : 0 ≤ (q k i - 1) * n k i + q k j * n k j + q k k) (low : q k k * ⟪p k, p k⟫ < q k j * ⟪p j, p j⟫) :
    q k i * (q k i - 1) * ⟪p i, p i⟫ + q k j * q k j * ⟪p j, p j⟫ + q k k * q k k * ⟪p k, p k⟫ ≤ q k j * ⟪p j, p j⟫ ∧
      q k i * (q k i - 1) * ⟪p i, p i⟫ + q k j * q k j * ⟪p j, p j⟫ + q k k * q k k * ⟪p k, p k⟫ ≤ q j i * (q k i - 1) * ⟪p i, p i⟫ + q j j * q k j * ⟪p j, p j⟫ + q j k * q k k * ⟪p k, p k⟫ := by
  have hs := sum_le hp S hij hjk hik fun h => hN h.self
  have Ri := Shape.R_pos S i
  have R := Shape.R_pos S k
  have di := S.diag i
  have d := S.diag k
  have si : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have sk : ∑ m, q k m = q k i + q k j + q k k := sum_three hij hjk hik _
  have e0 := (S.face i k hik).2
  have e1 := (S.face j k hjk).2
  have e2 := (hh k).2
  rw [sum_three hij hjk hik fun m => n i m * q k m, S.one] at e0
  rw [sum_three hij hjk hik fun m => n j m * q k m, S.one] at e1
  rw [sum_three hij hjk hik fun m => h m * q k m] at e2
  have R0 := sub_pos.2 r1
  have a2 : q k i - 1 ≤ c i * (∑ m, q k m - 1) := by
    refine le_of_mul_le_mul_right ?_ Ri
    have : c i * (∑ m, q k m - 1) * (∑ m, q i m - 1) = q i i * (∑ m, q k m - 1) := by rw [← di]; ring
    rw [this, si, sk]; linarith
  obtain ⟨r, ri, rj, rk⟩ := exists_three hij hjk hik (q k i - 1) (q k j) (q k k)
  have er : ∑ l, r l = ∑ m, q k m - 1 := by rw [sum_three hij hjk hik r, ri, rj, rk, sk]; ring
  have eF : ∀ F : Fin 3 → ℝ, ∑ l, F l * r l = F i * (q k i - 1) + F j * q k j + F k * q k k := fun F => by rw [sum_three hij hjk hik fun l => F l * r l, ri, rj, rk]
  have V : View n c h i j k r := by
    refine ⟨by rw [ri]; exact R0.le, by rw [ri, er]; exact a2, ?_, by rw [rk, er, d], ?_, ?_, ?_, ?_⟩
    · rw [rj, er]; linarith [mul_nonneg (sub_nonneg.2 hs) R.le]
    · rw [eF, S.one]; linarith
    · rw [eF, S.one]; linarith [(S.face j i hij.symm).1]
    · rw [eF, S.one]; linarith
    · rw [eF]; linarith [(hh i).1]
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ l, r l • p l := ⟨_, rfl⟩
  have eu : u = (q k i - 1) • p i + q k j • p j + q k k • p k := by rw [hu, sum_vec hij hjk hik fun l => r l • p l, ri, rj, rk]
  obtain ⟨-, h2, h3⟩ := right_three hr hij hjk hik (q k i - 1) (q k j) (q k k)
  rw [← eu] at h2 h3
  have A : ∀ l, ⟪∑ m, q l m • p m, u⟫ = q l i * (q k i - 1) * ⟪p i, p i⟫ + q l j * q k j * ⟪p j, p j⟫ + q l k * q k k * ⟪p k, p k⟫ := fun l => by
    rw [sum_vec hij hjk hik fun m => q l m • p m, eu, value hr hij hjk hik]
  obtain ⟨k1, k2⟩ := view_row hp S hh hij hjk hik (fun h => hN h.self) V (by rw [ri]; exact R0) hu
  rcases le_total (q k i * (q j k + q j j - 1)) (q j i * (q k k + q k j - 1)) with D | D
  · have := (k1 D).1.1
    rw [h2, h3] at this
    exact absurd low this.not_gt
  · obtain ⟨⟨-, a⟩, -, b⟩ := k2 D
    rw [A, h2] at a
    rw [A, A] at b
    exact ⟨a, b⟩

/-- **From the solid to the numbers.** -/
theorem large (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (r1 : 1 < q k i) (B : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) (alt : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → 1 ≤ q l l + q l m) (high : (q k i - 1) * (q i j + q i k - 1) < q i i * (q k j + q k k))
    (hw : ⟪p i, p i⟫ = w * ⟪p j, p j⟫) (ht : ⟪p k, p k⟫ = t * ⟪p j, p j⟫) :
    Large (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) w t (c i) (c j) (c k) := by
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  have xij := B i j hij (.inl hik)
  have xik := B i k hik (.inl hik)
  have xji := B j i hij.symm (.inl hjk)
  have xjk := B j k hjk (.inl hjk)
  have xkj := B k j hjk.symm (.inr hij.symm)
  have hs := sum_le hp S hij hjk hik fun h => hN h.self
  have ci := S.c_pos i
  have cj := S.c_pos j
  have ck := S.c_pos k
  have Ri := Shape.R_pos S i
  have Rj := Shape.R_pos S j
  have Rk := Shape.R_pos S k
  have di := S.diag i
  have dj := S.diag j
  have dk := S.diag k
  have off := S.off j k hjk
  have si : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have sj : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
  have sk : ∑ m, q k m = q k i + q k j + q k k := sum_three hij hjk hik _
  have gi : q k i - 1 < c i * (∑ m, q k m - 1) := by
    refine lt_of_mul_lt_mul_right (a := ∑ m, q i m - 1) ?_ Ri.le
    have : c i * (∑ m, q k m - 1) * (∑ m, q i m - 1) = q i i * (∑ m, q k m - 1) := by rw [← di]; ring
    rw [this, si, sk]; linarith
  have P1 := pierce_both hp S hr hN hjk hik.symm hij.symm (by linarith [mul_pos cj Rk]) (by linarith [mul_pos ck Rj])
  have P2 := pierce_both hp S hr hN hij hjk hik (by linarith [mul_pos ci Rj]) (by linarith [mul_pos cj Ri])
  have P0 := pierce_both hp S hr hN hik hjk.symm hij gi (by linarith [mul_pos ck Ri])
  have alt' : ∀ l m, l ≠ m → 1 ≤ q l l + q l m := fun l m hlm => by
    by_cases e : l = k ∧ m = i
    · rw [e.1, e.2]; linarith [S.pos k k]
    · exact alt l m hlm (not_and_or.1 e)
  have N := visible hp S hh hr hN hij hjk hik r1.le B (alt' i j hij) (alt' j k hjk) (alt' k j hjk.symm)
  obtain ⟨U, D⟩ := heights hp S hh hr hN hij hjk hik r1.le B alt' (guard hp S hh hr hN hij hjk hik r1.le B alt')
  rw [si] at di Ri
  rw [sj] at dj Rj
  rw [sk] at dk off Rk
  have X0 : 0 < q i j + q i k - 1 := by linarith [mul_lt_mul_of_pos_right (by linarith : c i < 1) Ri]
  have P21 : t * c k ≤ 1 - c i - c k := le_of_mul_le_mul_right (by linarith [ht ▸ P0.2]) Wj
  have low := th_lt (S.pos i i) X0 (by linarith) (by linarith) (by linarith) high P21
  obtain ⟨a, b⟩ := quad_high hp S hh hr hN hij hjk hik r1 high.le N.le (by rw [ht]; linarith [mul_lt_mul_of_pos_right low Wj])
  rw [hw, ht] at P1 P2 a b U D
  rw [hw] at P0
  exact {
    d0 := S.pos i i, p0 := S.pos j i, e0 := S.pos j j, s0 := S.pos k j, h0 := S.pos k k, w0 := pos_of_mul_pos_left (hw ▸ real_inner_self_pos.2 (hp.ne_zero i)) Wj.le, t0 := pos_of_mul_pos_left (ht ▸ real_inner_self_pos.2 (hp.ne_zero k)) Wj.le,
    r1 := r1, x1 := xij, y1 := xik, p1 := xji, z1 := xjk, s1 := xkj,
    da := by linarith [alt' i j hij], db := by linarith [alt' i k hik], ep := by linarith [alt' j i hij.symm], ez := by linarith [alt' j k hjk], hv := by linarith [alt' k j hjk.symm],
    X0 := X0, Y0 := by linarith [mul_lt_mul_of_pos_right (by linarith : c j < 1) Rj], m01 := minor S hij, m12 := minor S hjk, skj := by linarith,
    G0 := ci, k0 := cj, Q0 := ck, eG := by linarith, ek := by linarith, eQ := by linarith, sum := hs, high := high,
    P10 := le_of_mul_le_mul_right (by linarith [P1.1]) Wj, P20 := le_of_mul_le_mul_right (by linarith [P1.2]) Wj, P12 := le_of_mul_le_mul_right (by linarith [P2.2]) Wj, P02 := le_of_mul_le_mul_right (by linarith [P2.1]) Wj,
    P01 := le_of_mul_le_mul_right (by linarith [P0.1]) Wj, P21 := P21,
    up := lt_of_mul_lt_mul_right (by linarith) Wj.le, view := le_of_mul_le_mul_right (by linarith) Wj,
    kj := le_of_mul_le_mul_right (by linarith) Wj, kB := le_of_mul_le_mul_right (by linarith) Wj }

/-- If the solid is not locally Rupert, then the large coefficient is larger than one, and the diagonal coefficient `q i i` is not small. -/
theorem large_diagonal (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (r1 : 1 ≤ q k i) (B : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) (alt : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → 1 ≤ q l l + q l m) : 1 < q k i ∧ (q k i - 1) * (q i j + q i k - 1) < q i i * (q k j + q k k) := by
  constructor
  · refine r1.lt_of_ne fun e => hN (CoefficientEqualOne.isLocallyRupert hp S hh hr hij hjk hik e.symm B fun l m hlm => ?_)
    by_cases g : l = k ∧ m = i
    · rw [g.1, g.2]; linarith [S.pos k k]
    · exact alt l m hlm (not_and_or.1 g)
  · by_contra! low
    exact hN (smallDiagonal hp S hh hr hij hjk hik B alt low)

/-- **The diagonal coefficient `q i i` is smaller than the large coefficient `q k i`.** -/
theorem diagonal_lt (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (r1 : 1 ≤ q k i) (B : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) (alt : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → 1 ≤ q l l + q l m) : q i i < q k i := by
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  obtain ⟨r1, high⟩ := large_diagonal hp S hh hr hN hij hjk hik r1 B alt
  exact (large hp S hh hr hN hij hjk hik r1 B alt high (div_mul_cancel₀ _ Wj.ne').symm (div_mul_cancel₀ _ Wj.ne').symm).d_lt_r

/-- **The edge from the tip to `p i` is not short**: In the direction `p i - p j`, the vertex `A k` is higher than the tip. -/
theorem short_edge (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (r1 : 1 ≤ q k i) (B : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → q l m < 1) (alt : ∀ l m, l ≠ m → l ≠ k ∨ m ≠ i → 1 ≤ q l l + q l m) : q k j * ⟪p j, p j⟫ < q k i * ⟪p i, p i⟫ := by
  have Wj : 0 < ⟪p j, p j⟫ := real_inner_self_pos.2 (hp.ne_zero j)
  obtain ⟨r1, high⟩ := large_diagonal hp S hh hr hN hij hjk hik r1 B alt
  obtain ⟨w, hw⟩ : ∃ w, ⟪p i, p i⟫ = w * ⟪p j, p j⟫ := ⟨_, (div_mul_cancel₀ _ Wj.ne').symm⟩
  obtain ⟨t, ht⟩ : ∃ t, ⟪p k, p k⟫ = t * ⟪p j, p j⟫ := ⟨_, (div_mul_cancel₀ _ Wj.ne').symm⟩
  have F := large hp S hh hr hN hij hjk hik r1 B alt high hw ht
  have fe : ∀ b, j ≠ b → n j i * q b i + q b j + n j k * q b k = 1 := fun b hb => by
    have := (S.face j b hb).2
    rwa [sum_three hij hjk hik fun m => n j m * q b m, S.one, one_mul] at this
  have L := lengths hp S hh hr hN hij hjk hik r1.le F.x1 F.y1 F.p1 F.z1 F.s1 hw ht
  rw [hw]
  linarith [mul_lt_mul_of_pos_right (F.wr (n := n j i) (m := n j k) (by linarith [fe i hij.symm]) (by linarith [fe k hjk]) L.vj) Wj]

end Solid

/-! ## The statement -/

section Statement

theorem _root_.MinimalityExtra.largeCoefficientOnShortEdgeLocally : LargeCoefficientOnShortEdgeLocally := by
  intro p q b c H i j k hp S hH hr hij hjk hik r1 B alt short
  by_contra hN
  exact (short_edge hp (shape_of S) hH hr hN hij hjk hik r1 B alt).not_ge short

/-- One coefficient is `5 / 4`, and the piercing number of the row `1` is `1 / 9`. -/
noncomputable def flat : Fin 3 → Fin 3 → ℝ := ![![1 / 4, 3 / 4, 3 / 4], ![9 / 10, 1 / 10, 9 / 10], ![5 / 4, 3 / 4, 1 / 4]]

theorem flat_faces : HasFacesAroundTheTip flat ![![1, -(5 / 13), 2 / 13], ![1 / 7, 1, 2 / 7], ![1 / 13, 4 / 13, 1]] ![1 / 3, 1 / 9, 1 / 5] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> first
  | (intro l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [flat, Fin.sum_univ_three])
  | (intro l; fin_cases i <;> fin_cases l <;> norm_num [flat])
  | (fin_cases i <;> norm_num [flat, Fin.sum_univ_three])

/-- An example for `largeCoefficientOnShortEdgeLocally`: three perpendicular edges, where the first two have the lengths `3` and `4`, and the third one has any length. -/
theorem flat_isLocallyRupert {p : Fin 3 → ℝ³} (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (h0 : ⟪p 0, p 0⟫ = 3 ^ 2) (h1 : ⟪p 1, p 1⟫ = 4 ^ 2) : IsLocallyRupert (tipAndTwoTriangles p flat) := by
  have hH : ∀ l, (![13 / 37, 19 / 37, 26 / 37] : Fin 3 → ℝ) l < 1 ∧ ∑ m, (![13 / 37, 19 / 37, 26 / 37] : Fin 3 → ℝ) m * flat l m = 1 := fun l => by
    fin_cases l <;> norm_num [flat, Fin.sum_univ_three]
  refine largeCoefficientOnShortEdgeLocally p flat _ _ _ 0 1 2 hp flat_faces hH hr (by decide) (by decide) (by decide) (by norm_num [flat]) ?_ ?_ (by rw [h0, h1]; norm_num [flat])
  · intro l m h h'; fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | (norm_num [flat]; done) | (norm_num at h')
  · intro l m h _; fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | norm_num [flat]

/-- An instance of `Large`. Here also `w * r ≤ s`, so this is an instance for the lemmas about a short edge. -/
example : Large (61 / 134) (133 / 134) (37 / 67) (133 / 134) (29 / 67) (133 / 134) (75 / 67) (101 / 134) (18 / 67) (45 / 67) (87 / 67) (61 / 134) (29 / 95) (4 / 17) ∧ (45 / 67 : ℝ) * (75 / 67) ≤ 101 / 134 :=
  ⟨by constructor <;> norm_num, by norm_num⟩

end Statement

end MinimalityExtra.OneLargeCoefficient
