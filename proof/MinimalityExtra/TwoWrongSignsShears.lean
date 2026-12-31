module

public import MinimalityExtra.OneWrongSignCapSplit
public import MinimalityExtra.DirectedCorners
public import MinimalityExtra.ShearInThePentagon
public import MinimalityExtra.BelowRightAngles

/-!
# Two wrong signs for the type of the Septopert

The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`. Let `p l = x l - x 6` and `x (3 + i) - x 6 = ∑ m, q i m • p m`. Let `G i` be the outer
normal of the face `x i`, `x (3 + j)`, `x (3 + k)` with `⟪G i, p i⟫ = 1`. Write `I, J, K = p i, p j, p k` and `X, Y, Z = x (3 + i), x (3 + j), x (3 + k)`, all relative to the tip.

- `one_of_two_shear_guards`: `G i` has a positive product with `X - J`, or `G j` has a positive product with `Y - I`.
- `first_shear_case`: `⟪K - X, X - J⟫ ≤ 0` and `⟪Y - K, X - J⟫ ≤ 0` contradict the angles at the tip and one view through two piercing points.
- `second_corners`: `⟪X - Y, X - K⟫ + ⟪Y - X, Y - K⟫ = ‖X - Y‖²`.

The end of the file proves the three statements `OneOfTwoFacesIsSeenAlongItsChord`, `LocallyRupertForThreeHeightsAlongAChord` and
`LocallyRupertForTwoWrongSignsAndTwoRisingChords`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.TwoShears

open TipPiercing Below AcuteBase OneWrongSign

/-! ## The guards of the two shears -/

/-- The identity behind `one_of_two_shear_guards`. The rows are `x`, `y`, `z`, and `(1, u, v)` and `(s, 1, t)` are the two normals. -/
private theorem guard_identity {xi xj xk yi yj yk zi zj zk u v s t : ℝ} (ey : yi + yj * u + yk * v = 1) (ez : zi + zj * u + zk * v = 1) (fx : xi * s + xj + xk * t = 1)
    (fz : zi * s + zj + zk * t = 1) :
    zi * (yk * zj - yj * zk) * (xi + xj * u + xk * v - u) + (1 - zi) * (xk * zi - xi * zk) * (yi * s + yj + yk * t - s)
      = (zi + zj - 1) * ((1 - yi) * xk + xi * yk) - zk * (xi * yj - (1 - xj) * (1 - yi)) := by
  have U : (yk * zj - yj * zk) * u = (1 - zi) * yk - (1 - yi) * zk := by linear_combination yk * ez - zk * ey
  have V : (yk * zj - yj * zk) * v = (1 - yi) * zj - (1 - zi) * yj := by linear_combination zj * ey - yj * ez
  have S : (xk * zi - xi * zk) * s = xk * (1 - zj) - zk * (1 - xj) := by linear_combination xk * fz - zk * fx
  have T : (xk * zi - xi * zk) * t = zi * (1 - xj) - xi * (1 - zj) := by linear_combination zi * fx - xi * fz
  linear_combination zi * (xj - 1) * U + zi * xk * V + (1 - zi) * (yi - 1) * S + (1 - zi) * yk * T

/-- `q kk q jj < q jk q kj` from the two piercing numbers. -/
private theorem det_pos {a d e f R S : ℝ} (R0 : 0 < R) (S0 : 0 < S) (a0 : 0 ≤ a) (d0 : 0 ≤ d) (h1 : a * S < e * R) (h2 : d * R < f * S) : a * d < e * f := by
  have h := mul_lt_mul'' h1 h2 (mul_nonneg a0 S0.le) (mul_nonneg d0 R0.le)
  have : (a * d) * (R * S) < (e * f) * (R * S) := by linear_combination h
  exact lt_of_mul_lt_mul_right this (mul_pos R0 S0).le

variable {q b : Fin 3 → Fin 3 → ℝ} {i j k : Fin 3}

private theorem sum_three'' {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (F : Fin 3 → ℝ) : ∑ l, F l = F i + F j + F k := sum_three' F hij hjk hik

/-- The determinant of the two rows and the two columns `a`, `d` is positive. -/
private theorem minor_pos (N : Nums q b) {a d : Fin 3} (h : a ≠ d) : q a a * q d d < q a d * q d a :=
  (det_pos (N.height a) (N.height d) (N.pos a a).le (N.pos d d).le (N.pierce a d h) (N.pierce d a h.symm)).trans_eq (mul_comm _ _)

/-- **At least one of the two shears has its guard.** Only the pair `c j + c k < 1` of the piercing numbers is used. -/
private theorem one_of_two_shear_guards (N : Nums q b) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (sum : q j j / (∑ m, q j m - 1) + q k k / (∑ m, q k m - 1) < 1) (xj : q i j ≤ 1) (yi : q j i ≤ 1) (zi : q k i ≤ 1) :
    0 < ∑ m, q i m * b i m - b i j ∨ 0 < ∑ m, q j m * b j m - b j i := by
  have ey := N.face i j hij
  have ez := N.face i k hik
  have fx := N.face j i hij.symm
  have fz := N.face j k hjk
  have p1 := N.pierce k j hjk.symm
  have m1 := minor_pos N hjk
  have m2 := minor_pos N hik
  have Rj := N.height j
  have Rk := N.height k
  have eRk : ∑ m, q k m - 1 = q k i + q k j + q k k - 1 := by rw [sum_three' _ hij hjk hik]
  rw [div_add_div _ _ Rj.ne' Rk.ne', div_lt_one (mul_pos Rj Rk)] at sum
  rw [sum_three'' hij hjk hik (fun m => q j m * b i m), N.diag] at ey
  rw [sum_three'' hij hjk hik (fun m => q k m * b i m), N.diag] at ez
  rw [sum_three'' hij hjk hik (fun m => q i m * b j m), N.diag] at fx
  rw [sum_three'' hij hjk hik (fun m => q k m * b j m), N.diag] at fz
  rw [sum_three'' hij hjk hik (fun m => q i m * b i m), sum_three'' hij hjk hik (fun m => q j m * b j m), N.diag, N.diag]
  have I := guard_identity (xi := q i i) (xj := q i j) (xk := q i k) (yi := q j i) (yj := q j j) (yk := q j k) (zi := q k i) (zj := q k j) (zk := q k k)
    (u := b i j) (v := b i k) (s := b j i) (t := b j k) (by linear_combination ey) (by linear_combination ez) (by linear_combination fx) (by linear_combination fz)
  have s1 : 0 < q k i + q k j - 1 := by
    by_contra! s1
    nlinarith only [sum, s1, eRk, Rj, Rk, mul_nonneg (N.pos j j).le Rk.le, mul_nonneg Rj.le (neg_nonneg.2 s1)]
  have key : q k k * q j j < (q k i + q k j - 1) * q j k := by
    have h1 : q j j * (∑ m, q k m - 1) < (q k i + q k j - 1) * (∑ m, q j m - 1) := by
      have e : ∑ m, q k m - 1 - q k k = q k i + q k j - 1 := by rw [eRk]; ring
      rw [← e]; linear_combination sum
    have h2 := mul_lt_mul'' h1 p1 (mul_nonneg (N.pos j j).le Rk.le) (mul_nonneg (N.pos k k).le Rj.le)
    have h3 : (q k k * q j j) * ((∑ m, q j m - 1) * (∑ m, q k m - 1)) < ((q k i + q k j - 1) * q j k) * ((∑ m, q j m - 1) * (∑ m, q k m - 1)) := by
      linear_combination h2
    exact lt_of_mul_lt_mul_right h3 (mul_pos Rj Rk).le
  have rhs : 0 < (q k i + q k j - 1) * ((1 - q j i) * q i k + q i i * q j k) - q k k * (q i i * q j j - (1 - q i j) * (1 - q j i)) := by
    have a := mul_pos (N.pos i i) (sub_pos.2 key)
    have b' := mul_nonneg s1.le (mul_nonneg (sub_nonneg.2 yi) (N.pos i k).le)
    have c' := mul_nonneg (N.pos k k).le (mul_nonneg (sub_nonneg.2 xj) (sub_nonneg.2 yi))
    linear_combination a + b' + c'
  rw [← I] at rhs
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  have d1 : 0 ≤ q j k * q k j - q j j * q k k := by nlinarith only [m1]
  have d2 : 0 ≤ q i k * q k i - q i i * q k k := by nlinarith only [m2]
  have t1 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (N.pos k i).le d1) h1
  have t2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.2 zi) d2) h2
  linarith only [rhs, t1, t2]

/-! ## The first case of the shear and the first corner -/

/-- **The first shear case.** The multipliers are `y i`, `x i` and `R i * B`. -/
private theorem first_shear_inequality (I J K : ℝ³) (xi xj xk yi yj yk ci cj R A B : ℝ) (eR : R = xi + xj + xk - 1) (ei : ci * R = xi)
    (eA : A = xj * yi - xi * yj) (eB : B = yi * (1 - xk) - xi * (1 - yk)) (A0 : 0 < A) (B0 : 0 ≤ B) (AB : B ≤ A) (R0 : 0 ≤ R) (cj0 : 0 ≤ cj) (xi0 : 0 ≤ xi)
    (xk0 : 0 ≤ xk) (yi0 : 0 ≤ yi) (xj1 : xj < 1) (J0 : J ≠ 0) (IJ : ⟪I, J⟫ ≤ 0) (JK : ⟪J, K⟫ ≤ 0) (X Y : ℝ³) (hX : X = xi • I + xj • J + xk • K)
    (hY : Y = yi • I + yj • J + yk • K) (S : ⟪K - X, X - J⟫ ≤ 0) (C : ⟪Y - K, X - J⟫ ≤ 0) (P : 0 ≤ ⟪K - J, cj • J + ci • I + (1 - cj - ci) • K⟫) :
    False := by
  have sum1 : yi * ⟪K - X, X - J⟫ + xi * ⟪Y - K, X - J⟫ ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos yi0 S) (mul_nonpos_of_nonneg_of_nonpos xi0 C)
  have sum2 : 0 ≤ R * B * ⟪K - J, cj • J + ci • I + (1 - cj - ci) • K⟫ := mul_nonneg (mul_nonneg R0 B0) P
  have key : yi * ⟪K - X, X - J⟫ + xi * ⟪Y - K, X - J⟫ - R * B * ⟪K - J, cj • J + ci • I + (1 - cj - ci) • K⟫
      = ((1 - xj) * A + cj * R * B) * ⟪J, J⟫ + (1 - xj + cj * R) * B * ⟪K, K⟫ - xi * (A - B) * ⟪I, J⟫
        - (xk * (A - B) + 2 * (1 - xj + cj * R) * B) * ⟪J, K⟫ := by
    subst hX hY eA eB
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm I J, real_inner_comm I K, real_inner_comm J K]
    linear_combination (-(yi * (1 - xk) - xi * (1 - yk)) * (⟪I, K⟫ - ⟪K, K⟫ - ⟪I, J⟫ + ⟪J, K⟫)) * ei
      + (yi * (1 - xk) - xi * (1 - yk)) * (⟪J, K⟫ - ⟪K, K⟫) * eR
  have JJ : 0 < ⟪J, J⟫ := real_inner_self_pos.2 J0
  have KK : 0 ≤ ⟪K, K⟫ := real_inner_self_nonneg
  have w : 0 ≤ 1 - xj + cj * R := add_nonneg (sub_nonneg.2 xj1.le) (mul_nonneg cj0 R0)
  have t1 : 0 < ((1 - xj) * A + cj * R * B) * ⟪J, J⟫ :=
    mul_pos (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 xj1) A0) (mul_nonneg (mul_nonneg cj0 R0) B0)) JJ
  have t2 := mul_nonneg (mul_nonneg w B0) KK
  have t3 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg xi0 (sub_nonneg.2 AB)) IJ
  have t4 := mul_nonpos_of_nonneg_of_nonpos (add_nonneg (mul_nonneg xk0 (sub_nonneg.2 AB)) (mul_nonneg (mul_nonneg zero_le_two w) B0)) JK
  linarith only [sum1, sum2, key, t1, t2, t3, t4]

/-! ## The solid -/

variable {x : Fin 7 → ℝ³}

/-- The ten faces. -/
private def Faces (x : Fin 7 → ℝ³) : Prop :=
  ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m

/-- The edge from the tip to `x i`. -/
private noncomputable def P (x : Fin 7 → ℝ³) (i : Fin 3) : ℝ³ := ![x 0, x 1, x 2] i - x 6

/-- The vertex `x (3 + i)` from the tip. -/
private noncomputable def Q (x : Fin 7 → ℝ³) (i : Fin 3) : ℝ³ := ![x 3, x 4, x 5] i - x 6

/-- The solid and the normals of the faces `x i`, `x (3 + j)`, `x (3 + k)`. -/
private structure Normals (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (G : Fin 3 → ℝ³) : Prop where
  faces : Faces x
  coord : ∀ i, Q x i = ∑ j, q i j • P x j
  below : ∀ i l, i ≠ l → q i l < 1
  normal : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)
  one : ∀ l, ⟪G l, P x l⟫ = 1

variable {G : Fin 3 → ℝ³}

private theorem Normals.nums (S : Normals x q G) : Nums q (fun i l => ⟪G i, P x l⟫) := by
  obtain ⟨t, f, H⟩ := solid_of S.faces S.coord S.normal S.one
  exact H.nums

private theorem Normals.cap (S : Normals x q G) : ∃ t f, Cap x q t f := by
  obtain ⟨t, f, H⟩ := solid_of S.faces S.coord S.normal S.one
  exact ⟨t, f, H.toCap⟩

private theorem Q_expand (S : Normals x q G) (a : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : Q x a = q a i • P x i + q a j • P x j + q a k • P x k := by
  rw [S.coord, sum_three' _ hij hjk hik]

/-- **The first case of the shear at `j k` contradicts the first corner at `j k`.** The product of the face at `x k` with the edge to `x j` is not negative. -/
private theorem first_shear_case (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (kj : 0 ≤ ⟪G k, P x j⟫) (s : ⟪P x k - Q x i, Q x i - P x j⟫ ≤ 0) (C : ⟪Q x j - P x k, Q x i - P x j⟫ ≤ 0) : False := by
  have N := S.nums
  obtain ⟨t, f, H⟩ := S.cap
  have acute : ∀ a d : Fin 3, a ≠ d → ⟪P x a, P x d⟫ ≤ 0 := by
    intro a d h
    obtain ⟨m, hm⟩ := S.faces {3, 4, 5} (by decide)
    obtain ⟨t', f', g', H'⟩ := exists_solid (nine_of_ten S.faces) S.coord
    obtain ⟨h1, h2, h3⟩ := H'.no_acute hm S.below hN
    unfold P
    fin_cases a <;> fin_cases d <;> first
    | exact absurd rfl h
    | exact h1
    | exact h2
    | exact h3
    | exact (real_inner_comm _ _).trans_le h1
    | exact (real_inner_comm _ _).trans_le h2
    | exact (real_inner_comm _ _).trans_le h3
  have view := viewThroughTwoPiercingPointsForCoordinatesBelowOne x q (fun i => ∑ j, q i j - 1) (fun i => q i i / (∑ j, q i j - 1)) (nine_of_ten S.faces) S.coord
    (fun _ => rfl) (fun _ => rfl) S.below hN j i k hij.symm hik hjk _ rfl
  have eR : ∀ a, ∑ m, q a m - 1 = q a i + q a j + q a k - 1 := fun a => by rw [sum_three' _ hij hjk hik]
  have Ri := N.height i
  have Rj := N.height j
  have J0 : P x j ≠ 0 := fun h => by
    have := S.one j
    rw [h, inner_zero_right] at this
    exact zero_ne_one this
  have A0 : 0 < q i j * q j i - q i i * q j j := sub_pos.2 (minor_pos N hij)
  have w := N.face k i hik.symm
  have w' := N.face k j hjk.symm
  have d := N.diag k
  rw [sum_three' _ hij hjk hik] at w w'
  rw [d] at w w'
  have B0 : 0 ≤ q j i * (1 - q i k) - q i i * (1 - q j k) := by
    have e : q j i * (1 - q i k) - q i i * (1 - q j k) = (q i j * q j i - q i i * q j j) * ⟪G k, P x j⟫ := by
      linear_combination (-q j i) * w + q i i * w'
    rw [e]; exact mul_nonneg A0.le kj
  have AB : q j i * (1 - q i k) - q i i * (1 - q j k) ≤ q i j * q j i - q i i * q j j := by
    have h := N.pierce i j hij
    rw [eR, eR] at h
    linear_combination h
  refine first_shear_inequality (P x i) (P x j) (P x k) (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q i i / (∑ m, q i m - 1)) (q j j / (∑ m, q j m - 1))
    (∑ m, q i m - 1) _ _ (eR i) (div_mul_cancel₀ _ Ri.ne') rfl rfl A0 B0 AB Ri.le
    (div_nonneg (N.pos j j).le Rj.le) (N.pos i i).le (N.pos i k).le (N.pos j i).le (S.below i j hij) J0 (acute i j hij) (acute j k hjk) _ _
    (Q_expand S i hij hjk hik) (Q_expand S j hij hjk hik) s C ?_
  rw [inner_sub_left, sub_nonneg]
  exact view

/-! ## The second corners -/

/-- The two second corners add up to a square. -/
private theorem second_corners {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (X Y K : E) : ⟪X - Y, X - K⟫ + ⟪Y - X, Y - K⟫ = ‖X - Y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← neg_sub X Y, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right, sub_sub_sub_cancel_right]

/-! ## A corner at a wrong sign -/

/-- A corner at a wrong sign gives one of two inequalities. -/
private theorem corner (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {a o r : Fin 3} (hao : a ≠ o) (har : a ≠ r) (hor : o ≠ r) (n : ⟪G a, P x o⟫ ≤ 0) :
    ⟪Q x r - P x a, Q x a - P x o⟫ ≤ 0 ∨ ⟪Q x a - Q x r, Q x a - P x o⟫ ≤ 0 := by
  have guard := DirectedCorners.guard_of_signs x q S.faces S.coord a o r hao har hor (S.below a o hao) (S.below r a har.symm) (G a) (S.normal a) (.inl n)
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  rw [inner_sub_left, sub_pos] at h1 h2
  unfold P Q at h1 h2
  rw [sub_sub_sub_cancel_right] at h1 h2
  exact hN (locallyRupertForAViewAtADirectedCorner x q S.faces S.coord S.below a o r hao har hor (G a) (S.normal a) _ rfl guard h1 h2)

/-! ## The statements -/

/-- The product of the normal of a face with one vertex next to the tip with the edge to that vertex is positive. -/
private theorem product_pos (l : Fin 3) {g : ℝ³} (h : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) g) : 0 < ⟪g, P x l⟫ := by
  unfold P
  rw [inner_sub_right, sub_pos]
  fin_cases l
  · exact (h 0 (by decide) 6).2 (by decide)
  · exact (h 1 (by decide) 6).2 (by decide)
  · exact (h 2 (by decide) 6).2 (by decide)

private theorem scaled {s : Finset (Fin 7)} {g : ℝ³} (h : IsOuterNormal x s g) {c : ℝ} (c0 : 0 < c) : IsOuterNormal x s (c • g) := by
  intro i hi j
  obtain ⟨on, off⟩ := h i hi j
  simp only [real_inner_smul_left]
  exact ⟨fun hj => by rw [on hj], fun hj => mul_lt_mul_of_pos_left (off hj) c0⟩

/-- Normals of the three faces, scaled to the product one with the edge at the tip, among them two given ones. -/
private theorem exists_normals (hF : Faces x) (hq : ∀ i, Q x i = ∑ j, q i j • P x j) (below : ∀ i l, i ≠ l → q i l < 1) (a c : Fin 3) (ac : a ≠ c) {g h : ℝ³}
    (hg : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] a) g) (hh : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] c) h) :
    ∃ G : Fin 3 → ℝ³, Normals x q G ∧ G a = (⟪g, P x a⟫)⁻¹ • g ∧ G c = (⟪h, P x c⟫)⁻¹ • h := by
  have ex : ∀ l : Fin 3, ∃ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) m := fun l => by
    fin_cases l <;> exact hF _ (by decide)
  choose m hm using ex
  set n : Fin 3 → ℝ³ := Function.update (Function.update m a g) c h with hn
  have nn : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (n l) := fun l => by
    by_cases lc : l = c
    · subst lc; rwa [hn, Function.update_self]
    · by_cases la : l = a
      · subst la; rwa [hn, Function.update_of_ne lc, Function.update_self]
      · rw [hn, Function.update_of_ne lc, Function.update_of_ne la]; exact hm l
  have pos := fun l => product_pos l (nn l)
  refine ⟨fun l => (⟪n l, P x l⟫)⁻¹ • n l, ⟨hF, hq, below, fun l => scaled (nn l) (inv_pos.2 (pos l)), fun l => ?_⟩, ?_, ?_⟩
  · rw [real_inner_smul_left, inv_mul_cancel₀ (pos l).ne']
  · have : n a = g := by rw [hn, Function.update_of_ne ac, Function.update_self]
    simp only [this]
  · have : n c = h := by rw [hn, Function.update_self]
    simp only [this]

end MinimalityExtra.TwoShears

namespace MinimalityExtra

open TwoShears OneWrongSign

theorem oneOfTwoFacesIsSeenAlongItsChord : OneOfTwoFacesIsSeenAlongItsChord := by
  intro x q hF hq below i j k hij hjk hik sum g h hg hh
  obtain ⟨G, S, e1, e2⟩ := exists_normals hF hq below i j hij hg hh
  have N := S.nums
  have e : ∀ a d : Fin 3, ⟪G a, Q x a - P x d⟫ = ∑ m, q a m * ⟪G a, P x m⟫ - ⟪G a, P x d⟫ := fun a d => by
    rw [inner_sub_right, S.coord, inner_sum]; simp only [real_inner_smul_right]
  have pos : ∀ (a d : Fin 3) (g : ℝ³), 0 < ⟪g, P x a⟫ → G a = (⟪g, P x a⟫)⁻¹ • g → 0 < ⟪G a, Q x a - P x d⟫ → 0 < ⟪g, Q x a - P x d⟫ := by
    intro a d g p eg c
    rw [eg, real_inner_smul_left] at c
    exact pos_of_mul_pos_right c (inv_nonneg.2 p.le)
  have d1 : Q x i - P x j = ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j := by unfold Q P; exact sub_sub_sub_cancel_right _ _ _
  have d2 : Q x j - P x i = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i := by unfold Q P; exact sub_sub_sub_cancel_right _ _ _
  rcases one_of_two_shear_guards N hij hjk hik sum (S.below i j hij).le (S.below j i hij.symm).le (S.below k i hik.symm).le with gd | gd
  · rw [← e] at gd
    exact .inl (d1 ▸ pos i j g (product_pos i hg) e1 gd)
  · rw [← e] at gd
    exact .inr (d2 ▸ pos j i h (product_pos j hh) e2 gd)

theorem locallyRupertForThreeHeightsAlongAChord : LocallyRupertForThreeHeightsAlongAChord := by
  intro x q hF hq below i j k hij hjk hik K hK kj V hV s C
  by_contra hN
  have ex : ∃ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m := by
    fin_cases i <;> exact hF _ (by decide)
  obtain ⟨g, hg⟩ := ex
  obtain ⟨G, S, -, ek⟩ := exists_normals hF hq below i k hik hg hK
  have kj' : 0 ≤ ⟪G k, P x j⟫ := by
    rw [ek, real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.2 (product_pos k hK).le) kj
  have d1 : Q x i - P x j = V := by rw [hV]; unfold Q P; exact sub_sub_sub_cancel_right _ _ _
  have d2 : P x k - Q x i = ![x 0, x 1, x 2] k - ![x 3, x 4, x 5] i := by unfold Q P; exact sub_sub_sub_cancel_right _ _ _
  have d3 : Q x j - P x k = ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k := by unfold Q P; exact sub_sub_sub_cancel_right _ _ _
  exact first_shear_case S hN hij hjk hik kj' (by rw [d1, d2]; exact s) (by rw [d1, d3]; exact C)

theorem locallyRupertForTwoWrongSignsAndTwoRisingChords : LocallyRupertForTwoWrongSignsAndTwoRisingChords := by
  intro x q hF hq below i j k hij hjk hik g h hg hh gk hk r1 r2
  by_contra hN
  obtain ⟨G, S, e1, e2⟩ := exists_normals hF hq below i j hij hg hh
  have ik : ⟪G i, P x k⟫ ≤ 0 := by
    rw [e1, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (product_pos i hg).le) gk
  have jk : ⟪G j, P x k⟫ ≤ 0 := by
    rw [e2, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (product_pos j hh).le) hk
  have d : ∀ a c : Fin 3, Q x a - P x c = ![x 3, x 4, x 5] a - ![x 0, x 1, x 2] c := fun a c => by unfold Q P; exact sub_sub_sub_cancel_right _ _ _
  have d' : ∀ a c : Fin 3, Q x a - Q x c = ![x 3, x 4, x 5] a - ![x 3, x 4, x 5] c := fun a c => by unfold Q; exact sub_sub_sub_cancel_right _ _ _
  have Ci := (corner S hN hik hij hjk.symm ik).resolve_left (by rw [d, d, inner_sub_left, sub_nonpos]; exact r1.not_ge)
  have Cj := (corner S hN hjk hij.symm hik.symm jk).resolve_left (by rw [d, d, inner_sub_left, sub_nonpos]; exact r2.not_ge)
  have N := S.nums
  have ne : Q x i - Q x j ≠ 0 := fun h0 => by
    have a : ⟪G i, Q x i⟫ < 1 := by
      rw [S.coord, inner_sum]; simp only [real_inner_smul_right]; exact N.opposite i
    have b : ⟪G i, Q x j⟫ = 1 := by
      rw [S.coord, inner_sum]; simp only [real_inner_smul_right]; exact N.face i j hij
    rw [sub_eq_zero.1 h0, b] at a
    exact lt_irrefl _ a
  have pos : 0 < ‖Q x i - Q x j‖ ^ 2 := pow_pos (norm_pos_iff.2 ne) 2
  rw [← second_corners _ _ (P x k)] at pos
  linarith only [pos, Ci, Cj]

end MinimalityExtra
