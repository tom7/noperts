module

public import MinimalityExtra.SimpleShapeConditions
public import MinimalityExtra.TwoCutsFromAnAltitude
public import MinimalityExtra.BelowRightAngles
public import MinimalityExtra.CappedOctahedron.Statements17

/-!
# Very short conditions for locally Rupert, for a capped octahedron

The proofs of the statements in `CappedOctahedron/Statements17.lean`. The conditions on the shape use only
`LocallyForTwoCoordinatesWithSumBelowOne`, and the others use the first inequality of `TwoCutsFromAltitudeBelowOne`.
-/

@[expose] public section

open scoped RealInnerProductSpace


namespace MinimalityExtra.ShortConditions

open TipPiercing Below AcuteBase SimpleShape Finset

/-! ## Facts about real numbers -/

/-- One product of the normal: `x`, `y` are the two products, `c` the piercing number, `a`, `b`, `k` the coordinates of a far vertex on the face. -/
theorem one_product {x y c qa qb qk : ℝ} (face : qa + qb * x + qk * y = 1) (ha : qa < 1) (low : 1 ≤ qk + qa) (pn : c * (qa + qb + qk - 1) = qk)
    (hy : y < 1) (hb : 0 < qb) (hc : 0 < c) (c1 : c < 1) : (1 - c) * x ≤ c * (1 - y) := by
  rcases le_or_gt x 0 with x0 | x0
  · have c1 : c < 1 := by
      by_contra h
      nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 h) (show 0 ≤ qa + qb + qk - 1 by linarith)]
    nlinarith [mul_nonneg (sub_pos.2 c1).le (neg_nonneg.2 x0), mul_pos hc (sub_pos.2 hy)]
  have h1 : qb * x ≤ qk * (1 - y) := by linarith
  have h2 : (1 - c) * qk ≤ c * qb := by nlinarith [mul_lt_mul_of_pos_left ha hc]
  refine le_of_mul_le_mul_left ?_ hb
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_pos.2 c1).le, mul_le_mul_of_nonneg_right h2 (sub_pos.2 hy).le]

/-- Two linear inequalities bound the product. -/
theorem product_le {x y b c : ℝ} (h1 : (1 - c) * x ≤ c * (1 - y)) (h2 : (1 - b) * y ≤ b * (1 - x)) (x0 : 0 < x) (y0 : 0 < y) (b0 : 0 < b) (c0 : 0 < c)
    (s : b + c < 1) : x * y ≤ b * c := by
  rcases le_or_gt 1 (4 * b * (1 - c)) with e | e
  · refine le_of_mul_le_mul_left ?_ (show 0 < 1 - c by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h1 y0.le, mul_nonneg c0.le (sq_nonneg (2 * y - 1)), mul_le_mul_of_nonneg_left e c0.le]
  rcases le_or_gt 1 (4 * c * (1 - b)) with f | f
  · refine le_of_mul_le_mul_left ?_ (show 0 < 1 - b by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h2 x0.le, mul_nonneg b0.le (sq_nonneg (2 * x - 1)), mul_le_mul_of_nonneg_left f b0.le]
  have bh : b < 1 / 2 := by
    by_contra h
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ b by linarith) (show 0 ≤ 1 - c by linarith)]
  have ch : c < 1 / 2 := by
    by_contra h
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ c by linarith) (show 0 ≤ 1 - b by linarith)]
  have pos : ∀ u v : ℝ, 0 < u → 0 < v → u < 1 / 2 → v < 1 / 2 → 4 * u * (1 - v) < 1 → 4 * v * (1 - u) < 1 → 0 < 1 - u - 3 * v + 4 * u * v := by
    intro u v u0 v0 uh vh e f
    rcases le_or_gt u v with h | h
    · by_contra n
      linarith
    · nlinarith [mul_lt_mul_of_pos_left h (show 0 < 1 - 2 * u by linarith)]
  have l0 : 0 < b * (1 - b - 3 * c + 4 * b * c) := mul_pos b0 (pos b c b0 c0 bh ch e f)
  have m0 : 0 < c * (1 - c - 3 * b + 4 * c * b) := mul_pos c0 (pos c b c0 b0 ch bh f e)
  have comb : (1 - b - c) * (b * (1 - 2 * c) * x + c * (1 - 2 * b) * y) ≤ 2 * (b * c) * ((1 - 2 * b) * (1 - 2 * c)) := by
    linear_combination mul_le_mul_of_nonneg_left h1 l0.le + mul_le_mul_of_nonneg_left h2 m0.le
  have P : 0 < (1 - 2 * b) * (1 - 2 * c) := mul_pos (by linarith) (by linarith)
  have PD : (1 - 2 * b) * (1 - 2 * c) ≤ (1 - b - c) ^ 2 := by nlinarith [sq_nonneg (b - c)]
  have bc : 0 < b * c := mul_pos b0 c0
  have left0 : 0 ≤ (1 - b - c) * (b * (1 - 2 * c) * x + c * (1 - 2 * b) * y) :=
    mul_nonneg (by linarith) (add_nonneg (mul_nonneg (mul_nonneg b0.le (by linarith)) x0.le) (mul_nonneg (mul_nonneg c0.le (by linarith)) y0.le))
  have sq := pow_le_pow_left₀ left0 comb 2
  have am : 4 * (1 - b - c) ^ 2 * (b * c) * ((1 - 2 * b) * (1 - 2 * c)) * (x * y) ≤ ((1 - b - c) * (b * (1 - 2 * c) * x + c * (1 - 2 * b) * y)) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (1 - b - c)) (sq_nonneg (b * (1 - 2 * c) * x - c * (1 - 2 * b) * y))]
  have D2 : 0 < (1 - b - c) ^ 2 := pow_pos (by linarith) 2
  have k : (1 - b - c) ^ 2 * (x * y) ≤ (b * c) * ((1 - 2 * b) * (1 - 2 * c)) := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 4 * ((b * c) * ((1 - 2 * b) * (1 - 2 * c))) by positivity)
    linear_combination am.trans sq
  exact le_of_mul_le_mul_left (k.trans (by rw [mul_comm ((1 - b - c) ^ 2)]; exact mul_le_mul_of_nonneg_left PD bc.le)) D2

example : ∃ x y c qa qb qk : ℝ, qa + qb * x + qk * y = 1 ∧ qa < 1 ∧ 1 ≤ qk + qa ∧ c * (qa + qb + qk - 1) = qk ∧ y < 1 ∧ 0 < qb ∧ 0 < c ∧ c < 1 :=
  ⟨0, 1 / 2, 1 / 2, 3 / 4, 3 / 4, 1 / 2, by norm_num⟩

example : ∃ x y b c : ℝ, (1 - c) * x ≤ c * (1 - y) ∧ (1 - b) * y ≤ b * (1 - x) ∧ 0 < x ∧ 0 < y ∧ 0 < b ∧ 0 < c ∧ b + c < 1 :=
  ⟨1 / 5, 1 / 5, 1 / 4, 1 / 4, by norm_num⟩

example : ∃ x y b c α β l m : ℝ, x + (α + l) * y = l ∧ (β + m) * x + y = m ∧ b * α = 1 - b ∧ c * β = 1 - c ∧ 0 < l ∧ l ≤ 1 ∧ 0 < m ∧ m ≤ 1 ∧
    0 < b ∧ 0 < c ∧ b + c < 1 :=
  ⟨1 / 5, 1 / 5, 1 / 4, 1 / 4, 3, 3, 1, 1, by norm_num⟩

/-- The two equations of a face, solved: the sum of the two products of the normal is below the sum of the two piercing numbers. -/
theorem sum_lt {x y b c α β l m : ℝ} (e1 : x + (α + l) * y = l) (e2 : (β + m) * x + y = m) (eα : b * α = 1 - b) (eβ : c * β = 1 - c)
    (l0 : 0 < l) (l1 : l ≤ 1) (m0 : 0 < m) (m1 : m ≤ 1) (b0 : 0 < b) (c0 : 0 < c) (s : b + c < 1) : x + y < b + c := by
  have bc : 0 < b * c := mul_pos b0 c0
  have α0 : 0 < α := pos_of_mul_pos_right (a := b) (by linarith) b0.le
  have β0 : 0 < β := pos_of_mul_pos_right (a := c) (by linarith) c0.le
  have ab : 1 < α * β := by
    have e : (b * c) * (α * β - 1) = 1 - b - c := by linear_combination (c * β) * eα + (1 - b) * eβ
    have := pos_of_mul_pos_right (a := b * c) (b := α * β - 1) (by rw [e]; linarith) bc.le
    linarith
  have d0 : 0 < (α + l) * (β + m) - 1 := by nlinarith [mul_pos l0 β0, mul_pos m0 α0, mul_pos l0 m0]
  have g00 : 0 < (b + c) * (α * β - 1) := mul_pos (by linarith) (by linarith)
  have g10 : 0 < (b + c) * ((α + 1) * β - 1) - (β - 1) := by
    have e : (b * c) * ((b + c) * ((α + 1) * β - 1) - (β - 1)) = c * (1 - c + b * (1 - b - c)) := by
      linear_combination ((b + c) * (c * β)) * eα + ((b + c) - b) * eβ
    refine pos_of_mul_pos_right (a := b * c) ?_ bc.le
    rw [e]
    exact mul_pos c0 (by nlinarith [mul_pos b0 (show 0 < 1 - b - c by linarith)])
  have g01 : 0 < (b + c) * (α * (β + 1) - 1) - (α - 1) := by
    have e : (b * c) * ((b + c) * (α * (β + 1) - 1) - (α - 1)) = b * (1 - b + c * (1 - b - c)) := by
      linear_combination ((b + c) * (b * α)) * eβ + ((b + c) - c) * eα
    refine pos_of_mul_pos_right (a := b * c) ?_ bc.le
    rw [e]
    exact mul_pos b0 (by nlinarith [mul_pos c0 (show 0 < 1 - b - c by linarith)])
  have g11 : 0 < (b + c) * ((α + 1) * (β + 1) - 1) - α - β := by
    have e : (b * c) * ((b + c) * ((α + 1) * (β + 1) - 1) - α - β) = (b * c) * (2 - (b + c)) := by
      linear_combination ((b + c) * (c * β + c) - c) * eα + ((b + c) - b) * eβ
    refine pos_of_mul_pos_right (a := b * c) ?_ bc.le
    rw [e]
    exact mul_pos bc (by linarith)
  have key : 0 < (b + c) * ((α + l) * (β + m) - 1) - (m * (α + l - 1) + l * (β + m - 1)) := by
    have e : (b + c) * ((α + l) * (β + m) - 1) - (m * (α + l - 1) + l * (β + m - 1)) =
        (1 - l) * (1 - m) * ((b + c) * (α * β - 1)) + l * (1 - m) * ((b + c) * ((α + 1) * β - 1) - (β - 1))
        + (1 - l) * m * ((b + c) * (α * (β + 1) - 1) - (α - 1)) + l * m * ((b + c) * ((α + 1) * (β + 1) - 1) - α - β) := by ring
    rw [e]
    have a := mul_nonneg (mul_nonneg (sub_nonneg.2 l1) (sub_nonneg.2 m1)) g00.le
    have b' := mul_nonneg (mul_nonneg l0.le (sub_nonneg.2 m1)) g10.le
    have c' := mul_nonneg (mul_nonneg (sub_nonneg.2 l1) m0.le) g01.le
    have d := mul_pos (mul_pos l0 m0) g11
    linarith
  have eq : ((α + l) * (β + m) - 1) * (x + y) = m * (α + l - 1) + l * (β + m - 1) := by
    linear_combination (β + m - 1) * e1 + (α + l - 1) * e2
  rw [← eq, mul_comm (b + c), ← mul_sub] at key
  have := pos_of_mul_pos_right key d0.le
  linarith

/-! ## Facts about a solid that is not locally Rupert -/

/-- The edges at the tip. -/
abbrev tipEdge (x : Fin 7 → ℝ³) (l : Fin 3) : ℝ³ := ![x 0, x 1, x 2] l - x 6

/-- A solid that is not locally Rupert, with the three normalized normals `g` and the piercing numbers `c`. -/
structure Facts (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (g : Fin 3 → ℝ³) : Prop where
  faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m
  coords : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)
  low : ∀ i l, i ≠ l → q i l < 1
  still : ¬ IsLocallyRupert (Finset.univ.image x)
  normal : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (g l)
  diag : ∀ l, ⟪g l, tipEdge x l⟫ = 1
  below : ∀ l m, l ≠ m → ⟪g l, tipEdge x m⟫ < 1
  face : ∀ l m, l ≠ m → ∑ n, q m n * ⟪g l, tipEdge x n⟫ = 1
  pos : ∀ i l, 0 < q i l
  height : ∀ i, 0 < ∑ l, q i l - 1
  pn : ∀ i, c i * (∑ l, q i l - 1) = q i i
  cpos : ∀ i, 0 < c i
  csum : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → c i + c j + c k ≤ 1

/-- The facts, with normals such that `g a` is a positive multiple of the given normal `m`. -/
theorem facts_with {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ}
    (h : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (B : ∀ i l, i ≠ l → q i l < 1)
    (hc : ∀ i, c i = q i i / (∑ l, q i l - 1)) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (a : Fin 3) {m : ℝ³}
    (hm : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] a) m) :
    ∃ g, Facts x q c g ∧ 0 < ⟪m, tipEdge x a⟫ ∧ ∀ v : ℝ³, ⟪m, v⟫ = ⟪m, tipEdge x a⟫ * ⟪g a, v⟫ := by
  obtain ⟨w0, t, f, g, H, hg⟩ := exists_solid_with (nine_of_ten h) hq a hm
  have N := H.nums
  have P := piercing H (not_opens hN) hc
  refine ⟨g, ⟨h, hq, B, hN, fun l => ?_, fun l => N.diag l, fun l m h => N.below l m h, fun l m h => N.face l m h, N.pos, N.height,
    fun i => by rw [hc]; exact div_mul_cancel₀ _ (N.height i).ne', P.1, P.2⟩, w0, fun v => ?_⟩
  · fin_cases l
    exacts [H.g0, H.g1, H.g2]
  · rw [hg, real_inner_smul_left]
    exact (mul_inv_cancel_left₀ w0.ne' _).symm

/-- The facts. -/
theorem facts {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ}
    (h : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (B : ∀ i l, i ≠ l → q i l < 1)
    (hc : ∀ i, c i = q i i / (∑ l, q i l - 1)) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : ∃ g, Facts x q c g := by
  obtain ⟨m, hm⟩ := h {0, 4, 5} (by decide)
  obtain ⟨g, F, -⟩ := facts_with h hq B hc hN 0 (m := m) hm
  exact ⟨g, F⟩

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} {g : Fin 3 → ℝ³} {i j k a b : Fin 3}

/-- In one row of products at most one is not positive. -/
theorem one_sign (F : Facts x q c g) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : 0 < ⟪g j, tipEdge x i⟫ ∨ 0 < ⟪g j, tipEdge x k⟫ := by
  by_contra! h
  have f := F.face j i hij.symm
  rw [sum3 _ hij hjk hik, F.diag j] at f
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (F.pos i i).le h.1, mul_nonpos_of_nonneg_of_nonpos (F.pos i k).le h.2, F.low i j hij]

theorem c_lt_one (F : Facts x q c g) (i : Fin 3) : c i < 1 := by
  obtain ⟨j, hj⟩ := exists_ne i
  have hij : i ≠ j := hj.symm
  obtain ⟨k, hik, hjk⟩ := SimpleShape.third hij
  linarith [F.csum i j k hij hjk hik, F.cpos j, F.cpos k]

theorem tip_angle (F : Facts x q c g) (hij : i ≠ j) : ⟪tipEdge x i, tipEdge x j⟫ ≤ 0 := by
  obtain ⟨k, hik, hjk⟩ := SimpleShape.third hij
  obtain ⟨t, f, g', H⟩ := exists_solid (nine_of_ten F.faces) F.coords
  obtain ⟨n, hn⟩ := F.faces {3, 4, 5} (by decide)
  exact no_acute_perm hij hjk hik H hn F.still F.low

/-- `LocallyForTwoCoordinatesWithSumBelowOne`, read backwards. -/
theorem pair_ge (F : Facts x q c g) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (s : 0 ≤ ⟪g j, tipEdge x i⟫ ∨ 0 < (1 - c j) * ⟪g j, tipEdge x i⟫ + c j) : 1 ≤ q i i + q i j := by
  by_contra! h
  refine F.still (locallyForTwoCoordinatesWithSumBelowOne x q F.faces F.coords F.low i j k hij hjk hik h (g j) (F.normal j) ?_)
  refine s.imp id fun s => ?_
  change 0 < ⟪g j, (q j i + q j k - 1) • tipEdge x i + q j j • tipEdge x j⟫
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, F.diag j]
  have R := mul_pos (F.height j) s
  have e := F.pn j
  rw [sum3 _ hij.symm hik hjk] at R e
  have e' : q j i + q j k - 1 = (q j j + q j i + q j k - 1) * (1 - c j) := by linear_combination e
  rw [e']
  linear_combination R + e

/-- The first inequality of `TwoCutsFromAltitudeBelowOne`. -/
theorem row (F : Facts x q c g) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {Γ A : ℝ}
    (hΓ : (0 ≤ ⟪g j, tipEdge x i⟫ ∧ q i i + q i j - 1 ≤ Γ * q i k) ∨ (0 ≤ ⟪g i, tipEdge x j⟫ ∧ q j j + q j i - 1 ≤ Γ * q j k)) (hA : A * (1 - c i) ≤ c i) :
    -⟪tipEdge x j, tipEdge x k⟫ + A * (-⟪tipEdge x i, tipEdge x k⟫ + Γ * -⟪tipEdge x i, tipEdge x j⟫) ≤ Γ * ‖tipEdge x j‖ ^ 2 := by
  have cj := F.cpos j
  have e : ∀ l, c l = q l l / (∑ m, q l m - 1) := fun l => by rw [← F.pn l, mul_div_cancel_right₀ _ (F.height l).ne']
  have B : 1 - c j ≤ (1 - c j) / c j * c j := (div_mul_cancel₀ _ cj.ne').ge
  have := (twoCutsFromAltitudeBelowOne x q F.faces F.coords F.low F.still i j k hij hjk hik (tipEdge x) (fun _ => rfl) c e (g i) (g j)
    (F.normal i) (F.normal j) Γ hΓ A _ (.inl hA) (div_nonneg (sub_nonneg.2 (c_lt_one F j).le) cj.le) (.inl B)).1
  rwa [real_inner_self_eq_norm_sq] at this

/-- The angle of the base at `x j`, in the edges at the tip. -/
theorem base_product (u v w : EuclideanSpace ℝ (Fin 3)) : ⟪u - v, w - v⟫ = ‖v‖ ^ 2 + ⟪u, w⟫ - ⟪u, v⟫ - ⟪v, w⟫ := by
  simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
  ring

/-! ## The conditions on the edges at the tip -/

/-- With `n j i ≥ 0`: the quadratic inequality in `c i / (1 - c i)`. -/
theorem two_points (F : Facts x q c g) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (s : 0 ≤ ⟪g j, tipEdge x i⟫) :
    0 ≤ ⟪(1 - c i) • tipEdge x j + c i • tipEdge x i, c i • tipEdge x j + (1 - c i) • tipEdge x k⟫ := by
  have c1 : 0 < 1 - c i := sub_pos.2 (c_lt_one F i)
  obtain ⟨G, hG⟩ : ∃ G, G = c i / (1 - c i) := ⟨_, rfl⟩
  have eG : G * (1 - c i) = c i := by rw [hG]; exact div_mul_cancel₀ _ c1.ne'
  have adm : q i i + q i j - 1 ≤ G * q i k := by
    refine le_of_mul_le_mul_right ?_ c1
    have e := F.pn i
    rw [sum3 _ hij hjk hik] at e
    have h : (1 - c i) * (q i i + q i j - 1) ≤ c i * q i k := by nlinarith [F.low i j hij]
    calc (q i i + q i j - 1) * (1 - c i) ≤ c i * q i k := by rw [mul_comm]; exact h
      _ = G * q i k * (1 - c i) := by linear_combination (-q i k) * eG
  have R := row F hij hjk hik (.inl ⟨s, adm⟩) eG.le
  have m := mul_le_mul_of_nonneg_left R c1.le
  have e1 : (1 - c i) * (-⟪tipEdge x j, tipEdge x k⟫ + G * (-⟪tipEdge x i, tipEdge x k⟫ + G * -⟪tipEdge x i, tipEdge x j⟫)) =
      -((1 - c i) * ⟪tipEdge x j, tipEdge x k⟫) - c i * ⟪tipEdge x i, tipEdge x k⟫ - c i * G * ⟪tipEdge x i, tipEdge x j⟫ := by
    linear_combination (-⟪tipEdge x i, tipEdge x k⟫ - G * ⟪tipEdge x i, tipEdge x j⟫) * eG
  have e2 : (1 - c i) * (G * ‖tipEdge x j‖ ^ 2) = c i * ‖tipEdge x j‖ ^ 2 := by linear_combination ‖tipEdge x j‖ ^ 2 * eG
  rw [e1, e2] at m
  have m' := mul_le_mul_of_nonneg_left m c1.le
  have e3 : (1 - c i) * (c i * G * ⟪tipEdge x i, tipEdge x j⟫) = c i ^ 2 * ⟪tipEdge x i, tipEdge x j⟫ := by
    linear_combination c i * ⟪tipEdge x i, tipEdge x j⟫ * eG
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linear_combination m' + e3

/-- The mean inequality for the edges at the tip. -/
theorem square (F : Facts x q c g) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    0 ≤ ‖tipEdge x j‖ ^ 2 + ⟪tipEdge x i, tipEdge x k⟫ ∧ 4 * ⟪tipEdge x i, tipEdge x j⟫ * ⟪tipEdge x j, tipEdge x k⟫ ≤ (‖tipEdge x j‖ ^ 2 + ⟪tipEdge x i, tipEdge x k⟫) ^ 2 := by
  have key : ∀ i k : Fin 3, i ≠ j → j ≠ k → i ≠ k → 0 ≤ ⟪g j, tipEdge x i⟫ →
      0 ≤ ‖tipEdge x j‖ ^ 2 + ⟪tipEdge x i, tipEdge x k⟫ ∧ 4 * ⟪tipEdge x i, tipEdge x j⟫ * ⟪tipEdge x j, tipEdge x k⟫ ≤ (‖tipEdge x j‖ ^ 2 + ⟪tipEdge x i, tipEdge x k⟫) ^ 2 := by
    intro i k hij hjk hik s
    have h := two_points F hij hjk hik s
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
    have t := c_lt_one F i
    have t0 := F.cpos i
    have u := tip_angle F hij
    have v := tip_angle F hjk
    generalize ‖tipEdge x j‖ ^ 2 = W at *
    generalize ⟪tipEdge x i, tipEdge x j⟫ = U at *
    generalize ⟪tipEdge x j, tipEdge x k⟫ = V at *
    generalize ⟪tipEdge x i, tipEdge x k⟫ = Z at *
    generalize c i = t' at *
    have t1 : 0 < 1 - t' := sub_pos.2 t
    have p : 0 < t' * (1 - t') := mul_pos t0 t1
    have h' : -((1 - t') ^ 2 * V) - t' ^ 2 * U ≤ t' * (1 - t') * (W + Z) := by linear_combination h
    have nn : 0 ≤ W + Z := by
      refine nonneg_of_mul_nonneg_right (le_trans ?_ h') p
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1 - t')) v, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t') u]
    refine ⟨nn, ?_⟩
    have l0 : 0 ≤ -((1 - t') ^ 2 * V) - t' ^ 2 * U := by
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1 - t')) v, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t') u]
    have sq := pow_le_pow_left₀ l0 h' 2
    have am : 4 * (t' * (1 - t')) ^ 2 * (U * V) ≤ (-((1 - t') ^ 2 * V) - t' ^ 2 * U) ^ 2 := by
      nlinarith [sq_nonneg ((1 - t') ^ 2 * V - t' ^ 2 * U)]
    refine le_of_mul_le_mul_left ?_ (pow_pos p 2)
    linear_combination am.trans sq
  rcases one_sign F hij hjk hik with s | s
  · exact key i k hij hjk hik s.le
  · have := key k i hjk.symm hij.symm hik.symm s.le
    rw [real_inner_comm (tipEdge x i) (tipEdge x k), real_inner_comm (tipEdge x j) (tipEdge x k), real_inner_comm (tipEdge x i) (tipEdge x j)] at this
    refine ⟨this.1, le_trans (le_of_eq ?_) this.2⟩
    ring

theorem square_below : LocallyForSquareTipEdgeBelowTipProduct := by
  intro x q h hq B p i j k hij hjk hik hs
  by_contra hN
  obtain ⟨g, F⟩ := facts h hq B (fun _ => rfl) hN
  exact absurd hs (not_lt.2 (square F hij hjk hik).1)

theorem products_above_square : LocallyForTipProductsAboveSquare := by
  intro x q h hq B p i j k hij hjk hik hs
  by_contra hN
  obtain ⟨g, F⟩ := facts h hq B (fun _ => rfl) hN
  exact absurd hs (not_lt.2 (square F hij hjk hik).2)

theorem products_above_base : LocallyForTipProductsAboveBaseProduct := by
  intro x q h hq B p i j k hij hjk hik hs
  by_contra hN
  obtain ⟨g, F⟩ := facts h hq B (fun _ => rfl) hN
  have S := square F hij hjk hik
  have u := tip_angle F hij
  have v := tip_angle F hjk
  have e := base_product (tipEdge x i) (tipEdge x j) (tipEdge x k)
  have hs' : ⟪tipEdge x i - tipEdge x j, tipEdge x k - tipEdge x j⟫ ^ 2 < 16 * ⟪tipEdge x i, tipEdge x j⟫ * ⟪tipEdge x j, tipEdge x k⟫ := hs
  rw [e] at hs'
  generalize ‖tipEdge x j‖ ^ 2 + ⟪tipEdge x i, tipEdge x k⟫ = W at *
  generalize ⟪tipEdge x i, tipEdge x j⟫ = U at *
  generalize ⟪tipEdge x j, tipEdge x k⟫ = V at *
  have m : 4 * (U * V) ≤ W ^ 2 := by linear_combination S.2
  have uv : 0 ≤ U * V := mul_nonneg_of_nonpos_of_nonpos u v
  have n : 0 ≤ W * -(U + V) := mul_nonneg S.1 (by linarith)
  nlinarith [sq_nonneg (U - V), sq_nonneg (W + U + V), mul_nonneg S.1 (sq_nonneg (U - V))]

/-! ## The conditions with one sign -/

theorem two_side_points : LocallyForObtuseBetweenTwoPointsOfBaseSides := by
  intro x q c h hq B hc p i j k hij hjk hik m hm s hs
  by_contra hN
  obtain ⟨g, F, w, v⟩ := facts_with h hq B hc hN j hm
  have s' : 0 ≤ ⟪g j, tipEdge x i⟫ := nonneg_of_mul_nonneg_right ((v (tipEdge x i)) ▸ s) w
  exact absurd hs (not_lt.2 (two_points F hij hjk hik s'))

theorem tip_above_square : LocallyForTipProductAboveSquare := by
  intro x q c h hq B hc p i j k hij hjk hik m hm s hs
  by_contra hN
  obtain ⟨g, F, w, v⟩ := facts_with h hq B hc hN j hm
  have s' : 0 ≤ ⟪g j, tipEdge x i⟫ := nonneg_of_mul_nonneg_right ((v (tipEdge x i)) ▸ s) w
  have c1 : 0 < 1 - c i := sub_pos.2 (c_lt_one F i)
  have t := two_points F hij hjk hik s'
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at t
  have u := tip_angle F hij
  have z := tip_angle F hik
  have hs' : c i * ‖tipEdge x j‖ ^ 2 < (1 - c i) * -⟪tipEdge x j, tipEdge x k⟫ := hs
  have m1 := mul_lt_mul_of_pos_left hs' c1
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (c i)) u, mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (F.cpos i).le c1.le) z]

theorem tip_above_base : LocallyForTipProductAboveBaseProduct := by
  intro x q c h hq B hc p i j k hij hjk hik m hm s hs
  by_contra hN
  obtain ⟨g, F, w, v⟩ := facts_with h hq B hc hN j hm
  have s' : 0 ≤ ⟪g j, tipEdge x i⟫ := nonneg_of_mul_nonneg_right ((v (tipEdge x i)) ▸ s) w
  have c0 := F.cpos i
  have c1 : 0 < 1 - c i := sub_pos.2 (c_lt_one F i)
  have t := two_points F hij hjk hik s'
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at t
  have u := tip_angle F hij
  have v' := tip_angle F hjk
  have d := base_product (tipEdge x i) (tipEdge x j) (tipEdge x k)
  have hs' : c i * ⟪tipEdge x i - tipEdge x j, tipEdge x k - tipEdge x j⟫ < -⟪tipEdge x j, tipEdge x k⟫ := hs
  rw [d] at hs'
  have m1 := mul_lt_mul_of_pos_left hs' c1
  nlinarith [mul_nonpos_of_nonneg_of_nonpos c0.le u, mul_nonpos_of_nonneg_of_nonpos c1.le u]

theorem tip_above_coordinates : LocallyForTipProductAboveSquareByCoordinates := by
  intro x q c h hq B hc p i j k hij hjk hik m hm s hs
  by_contra hN
  obtain ⟨g, F, w, v⟩ := facts_with h hq B hc hN j hm
  have s' : 0 ≤ ⟪g j, tipEdge x i⟫ := nonneg_of_mul_nonneg_right ((v (tipEdge x i)) ▸ s) w
  have hs' : (q i i + q i j - 1) * ‖tipEdge x j‖ ^ 2 < q i k * -⟪tipEdge x j, tipEdge x k⟫ := hs
  have v' := tip_angle F hjk
  have qk := F.pos i k
  rcases lt_or_ge (q i i + q i j) 1 with low | low
  · exact absurd (pair_ge F hij hjk hik (.inl s')) (not_le.2 low)
  have c1 : 0 < 1 - c i := sub_pos.2 (c_lt_one F i)
  obtain ⟨G, hG⟩ : ∃ G, G = (q i i + q i j - 1) / q i k := ⟨_, rfl⟩
  have eG : G * q i k = q i i + q i j - 1 := by rw [hG]; exact div_mul_cancel₀ _ qk.ne'
  have G0 : 0 ≤ G := by rw [hG]; exact div_nonneg (by linarith) qk.le
  obtain ⟨A, hA⟩ : ∃ A, A = c i / (1 - c i) := ⟨_, rfl⟩
  have eA : A * (1 - c i) = c i := by rw [hA]; exact div_mul_cancel₀ _ c1.ne'
  have A0 : 0 ≤ A := by rw [hA]; exact div_nonneg (F.cpos i).le c1.le
  have R := row F hij hjk hik (.inl ⟨s', eG.ge⟩) eA.le
  have n : 0 ≤ A * (-⟪tipEdge x i, tipEdge x k⟫ + G * -⟪tipEdge x i, tipEdge x j⟫) :=
    mul_nonneg A0 (add_nonneg (neg_nonneg.2 (tip_angle F hik)) (mul_nonneg G0 (neg_nonneg.2 (tip_angle F hij))))
  have R' : -⟪tipEdge x j, tipEdge x k⟫ ≤ G * ‖tipEdge x j‖ ^ 2 := by linarith
  have m1 := mul_le_mul_of_nonneg_left R' qk.le
  have e : q i k * (G * ‖tipEdge x j‖ ^ 2) = (q i i + q i j - 1) * ‖tipEdge x j‖ ^ 2 := by rw [← eG]; ring
  linarith

theorem midpoints : LocallyForObtuseBetweenTwoBaseMidpoints := by
  intro x q c h hq B hc p i j k hij hjk hik m hm si sk gi gk hs
  by_contra hN
  have sum : -⟪tipEdge x j, tipEdge x k⟫ - ⟪tipEdge x i, tipEdge x k⟫ - ⟪tipEdge x i, tipEdge x j⟫ ≤ ‖tipEdge x j‖ ^ 2 := by
    have eG : ∀ l, c l / (1 - c l) * (1 - c l) = c l := fun l => by
      obtain ⟨g, F⟩ := facts h hq B hc hN
      exact div_mul_cancel₀ _ (sub_pos.2 (c_lt_one F l)).ne'
    -- one of the two piercing numbers is above one half
    have big : ∀ i k : Fin 3, i ≠ j → j ≠ k → i ≠ k → (∃ m', IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m' ∧ 0 ≤ ⟪m', tipEdge x j⟫) → 1 / 2 < c i →
        -⟪tipEdge x j, tipEdge x k⟫ - ⟪tipEdge x i, tipEdge x k⟫ - ⟪tipEdge x i, tipEdge x j⟫ ≤ ‖tipEdge x j‖ ^ 2 := by
      rintro i k hij hjk hik ⟨m', hm', s'⟩ half
      obtain ⟨g, F, w, v⟩ := facts_with h hq B hc hN i hm'
      have s'' : 0 ≤ ⟪g i, tipEdge x j⟫ := nonneg_of_mul_nonneg_right ((v (tipEdge x j)) ▸ s') w
      have ci := c_lt_one F i
      have cj : c j < 1 / 2 := by linarith [F.csum i j k hij hjk hik, F.cpos k]
      have ci1 : 0 < 1 - c i := by linarith
      have cj1 : 0 < 1 - c j := by linarith
      obtain ⟨G, hG⟩ : ∃ G, G = c j / (1 - c j) := ⟨_, rfl⟩
      obtain ⟨A, hA⟩ : ∃ A, A = c i / (1 - c i) := ⟨_, rfl⟩
      have eG' : G * (1 - c j) = c j := by rw [hG]; exact div_mul_cancel₀ _ cj1.ne'
      have G0 : 0 < G := by rw [hG]; exact div_pos (F.cpos j) cj1
      have G1 : G ≤ 1 := by rw [hG, div_le_one cj1]; linarith
      have A1 : 1 ≤ A := by rw [hA, le_div_iff₀ ci1]; linarith
      have adm : q j j + q j i - 1 ≤ G * q j k := by
        refine le_of_mul_le_mul_right ?_ cj1
        have e := F.pn j
        rw [sum3 _ hij.symm hik hjk] at e
        have h1 : (1 - c j) * (q j j + q j i - 1) ≤ c j * q j k := by nlinarith [F.low j i hij.symm]
        calc (q j j + q j i - 1) * (1 - c j) ≤ c j * q j k := by rw [mul_comm]; exact h1
          _ = G * q j k * (1 - c j) := by linear_combination (-q j k) * eG'
      have R := row F hij hjk hik (.inr ⟨s'', adm⟩) (show A * (1 - c i) ≤ c i by rw [hA]; exact (div_mul_cancel₀ _ ci1.ne').le)
      have u := neg_nonneg.2 (tip_angle F hij)
      have v' := neg_nonneg.2 (tip_angle F hjk)
      have z := neg_nonneg.2 (tip_angle F hik)
      refine le_of_mul_le_mul_left ?_ G0
      refine le_trans ?_ R
      nlinarith [mul_le_mul_of_nonneg_right G1 v', mul_le_mul_of_nonneg_right (G1.trans A1) z, mul_le_mul_of_nonneg_right A1 (mul_nonneg G0.le u)]
    rcases le_or_gt (c i) (1 / 2) with hi | hi
    swap
    · exact big i k hij hjk hik (gi.resolve_left (not_le.2 hi)) hi
    rcases le_or_gt (c k) (1 / 2) with hk | hk
    swap
    · have := big k i hjk.symm hij.symm hik.symm (gk.resolve_left (not_le.2 hk)) hk
      rw [real_inner_comm (tipEdge x i) (tipEdge x k), real_inner_comm (tipEdge x j) (tipEdge x k), real_inner_comm (tipEdge x i) (tipEdge x j)] at this
      linarith
    obtain ⟨g, F, w, v⟩ := facts_with h hq B hc hN j hm
    have si' : 0 ≤ ⟪g j, tipEdge x i⟫ := nonneg_of_mul_nonneg_right ((v (tipEdge x i)) ▸ si) w
    have sk' : 0 ≤ ⟪g j, tipEdge x k⟫ := nonneg_of_mul_nonneg_right ((v (tipEdge x k)) ▸ sk) w
    have t1 := two_points F hij hjk hik si'
    have t2 := two_points F hjk.symm hij.symm hik.symm sk'
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (tipEdge x i) (tipEdge x j), real_inner_comm (tipEdge x j) (tipEdge x k), real_inner_comm (tipEdge x i) (tipEdge x k)] at t1 t2
    have u := neg_nonneg.2 (tip_angle F hij)
    have v' := neg_nonneg.2 (tip_angle F hjk)
    have a0 := F.cpos i
    have b0 := F.cpos k
    generalize c i = a at *
    generalize c k = b at *
    generalize ‖tipEdge x j‖ ^ 2 = W at *
    generalize ⟪tipEdge x i, tipEdge x j⟫ = U at *
    generalize ⟪tipEdge x j, tipEdge x k⟫ = V at *
    generalize ⟪tipEdge x i, tipEdge x k⟫ = Z at *
    have a1 : 0 < 1 - a := by linarith
    have b1 : 0 < 1 - b := by linarith
    have pa : 0 < a * (1 - a) := mul_pos a0 a1
    have pb : 0 < b * (1 - b) := mul_pos b0 b1
    have r1 : (1 - a) ^ 2 * -V + a ^ 2 * -U ≤ a * (1 - a) * (W + Z) := by linear_combination t1
    have r2 : (1 - b) ^ 2 * -U + b ^ 2 * -V ≤ b * (1 - b) * (W + Z) := by linear_combination t2
    -- a positive combination of the two rows
    have key : ∀ y z : ℝ, 0 ≤ y → 0 ≤ z → 0 < y * (a * (1 - a)) + z * (b * (1 - b)) →
        y * (a * (1 - a)) + z * (b * (1 - b)) ≤ y * (1 - a) ^ 2 + z * b ^ 2 → y * (a * (1 - a)) + z * (b * (1 - b)) ≤ y * a ^ 2 + z * (1 - b) ^ 2 →
        -V - U ≤ W + Z := by
      intro y z y0 z0 d0 hv hu
      refine le_of_mul_le_mul_left ?_ d0
      nlinarith [mul_le_mul_of_nonneg_left r1 y0, mul_le_mul_of_nonneg_left r2 z0, mul_le_mul_of_nonneg_right hv v', mul_le_mul_of_nonneg_right hu u]
    have main : -V - U ≤ W + Z := by
      have x1 : 0 ≤ 1 - 2 * a := by linarith
      have x2 : 0 ≤ 1 - 2 * b := by linarith
      rcases eq_or_lt_of_le hi with e | e
      · refine key 1 0 zero_le_one le_rfl (by linarith) ?_ ?_ <;> rw [e] <;> norm_num
      -- weights `y = b (1 - 2 b)`, `z = a (1 - 2 a)`
      rcases eq_or_lt_of_le hk with f | f
      · refine key 0 1 le_rfl zero_le_one (by linarith) ?_ ?_ <;> rw [f] <;> norm_num
      have y0 : 0 < b * (1 - 2 * b) := mul_pos b0 (by linarith)
      have z0 : 0 < a * (1 - 2 * a) := mul_pos a0 (by linarith)
      have s1 : 0 ≤ a * b * (1 - 2 * a) * (1 - 2 * b) := mul_nonneg (mul_nonneg (mul_nonneg a0.le b0.le) x1) x2
      refine key _ _ y0.le z0.le (add_pos (mul_pos y0 pa) (mul_pos z0 pb)) ?_ ?_
      · nlinarith [mul_nonneg (mul_nonneg b0.le x2) (mul_nonneg a1.le x1), mul_nonneg (mul_nonneg a0.le x1) (mul_nonneg b0.le x2)]
      · nlinarith [mul_nonneg (mul_nonneg a0.le x1) (mul_nonneg b1.le x2), mul_nonneg (mul_nonneg b0.le x2) (mul_nonneg a0.le x1)]
    linarith
  have e : ⟪p j + p i, p j + p k⟫ = ‖tipEdge x j‖ ^ 2 + ⟪tipEdge x j, tipEdge x k⟫ + ⟪tipEdge x i, tipEdge x j⟫ + ⟪tipEdge x i, tipEdge x k⟫ := by
    change ⟪tipEdge x j + tipEdge x i, tipEdge x j + tipEdge x k⟫ = _
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq]
    ring
  rw [e] at hs
  linarith

/-! ## The conditions on the shape -/

/-- `one_product` for a solid. -/
theorem normal_one (F : Facts x q c g) (hab : a ≠ b) (hbk : b ≠ k) (hak : a ≠ k) (s : 0 ≤ ⟪g a, tipEdge x k⟫) :
    (1 - c k) * ⟪g a, tipEdge x b⟫ ≤ c k * (1 - ⟪g a, tipEdge x k⟫) := by
  have low := pair_ge F hak.symm hab hbk.symm (.inl s)
  have f := F.face a k hak
  rw [sum3 _ hab hbk hak, F.diag a, mul_one] at f
  have e := F.pn k
  rw [sum3 _ hab hbk hak] at e
  exact one_product f (F.low k a hak.symm) low e (F.below a k hak) (F.pos k b) (F.cpos k) (c_lt_one F k)

theorem leaning : LocallyForBaseNormalLeaningByPiercingNumber := by
  intro x q c h hq B hc p a b k hab hbk hak m hm s hs
  by_contra hN
  obtain ⟨g, F, w, v⟩ := facts_with h hq B hc hN a hm
  have s' : 0 ≤ ⟪g a, tipEdge x k⟫ := nonneg_of_mul_nonneg_right ((v (tipEdge x k)) ▸ s) w
  have t := mul_le_mul_of_nonneg_left (normal_one F hab hbk hak s') w.le
  have hs' : c k * (⟪m, tipEdge x a⟫ - ⟪m, tipEdge x k⟫) < (1 - c k) * ⟪m, tipEdge x b⟫ := hs
  rw [v (tipEdge x b), v (tipEdge x k)] at hs'
  exact absurd hs' (not_lt.2 (by linear_combination t))

theorem product : LocallyForBaseNormalProductAbovePiercingProduct := by
  intro x q c h hq B hc p a b k hab hbk hak m hm hs
  by_contra hN
  obtain ⟨g, F, w, v⟩ := facts_with h hq B hc hN a hm
  have hs' : c b * c k * ⟪m, tipEdge x a⟫ ^ 2 < ⟪m, tipEdge x b⟫ * ⟪m, tipEdge x k⟫ := hs
  rw [v (tipEdge x b), v (tipEdge x k)] at hs'
  have t : c b * c k < ⟪g a, tipEdge x b⟫ * ⟪g a, tipEdge x k⟫ := by
    refine lt_of_mul_lt_mul_left ?_ (sq_nonneg ⟪m, tipEdge x a⟫)
    linear_combination hs'
  have one := one_sign F hab.symm hak hbk
  have p0 : 0 < ⟪g a, tipEdge x b⟫ * ⟪g a, tipEdge x k⟫ := (mul_pos (F.cpos b) (F.cpos k)).trans t
  have both : 0 < ⟪g a, tipEdge x b⟫ ∧ 0 < ⟪g a, tipEdge x k⟫ := by
    rcases one with o | o
    · exact ⟨o, pos_of_mul_pos_right p0 o.le⟩
    · exact ⟨pos_of_mul_pos_left p0 o.le, o⟩
  have h1 := normal_one F hab hbk hak both.2.le
  have h2 := normal_one F hak hbk.symm hab both.1.le
  have s : c b + c k < 1 := by linarith [F.csum a b k hab hbk hak, F.cpos a]
  exact absurd t (not_lt.2 (product_le h1 h2 both.1 both.2 (F.cpos b) (F.cpos k) s))

/-- `sum_lt` for a solid. -/
theorem normal_sum_lt (F : Facts x q c g) (hab : a ≠ b) (hbk : b ≠ k) (hak : a ≠ k) (sb : 0 < (1 - c a) * ⟪g a, tipEdge x b⟫ + c a)
    (sk : 0 < (1 - c a) * ⟪g a, tipEdge x k⟫ + c a) : ⟪g a, tipEdge x b⟫ + ⟪g a, tipEdge x k⟫ < c b + c k := by
  have low_b := pair_ge F hab.symm hak hbk (.inr sb)
  have low_k := pair_ge F hak.symm hab hbk.symm (.inr sk)
  have fb := F.face a b hab
  have fk := F.face a k hak
  have eb := F.pn b
  have ek := F.pn k
  rw [sum3 _ hab hbk hak, F.diag a, mul_one] at fb fk
  rw [sum3 _ hab hbk hak] at eb ek
  have Bp := F.pos b b
  have Kp := F.pos k k
  have qba := F.low b a hab.symm
  have qka := F.low k a hak.symm
  have cb := F.cpos b
  have ck := F.cpos k
  have s : c b + c k < 1 := by linarith [F.csum a b k hab hbk hak, F.cpos a]
  refine sum_lt (α := (1 - c b) / c b) (β := (1 - c k) / c k) (l := (1 - q b a) / q b b) (m := (1 - q k a) / q k k) ?_ ?_
    (mul_div_cancel₀ _ cb.ne') (mul_div_cancel₀ _ ck.ne') (div_pos (by linarith) Bp) ((div_le_one Bp).2 (by linarith))
    (div_pos (by linarith) Kp) ((div_le_one Kp).2 (by linarith)) cb ck s
  · have e : (1 - c b) / c b + (1 - q b a) / q b b = q b k / q b b := by
      rw [div_add_div _ _ cb.ne' Bp.ne', div_eq_div_iff (mul_ne_zero cb.ne' Bp.ne') Bp.ne']
      linear_combination (-q b b) * eb
    rw [e, div_mul_eq_mul_div, eq_div_iff Bp.ne', add_mul, div_mul_cancel₀ _ Bp.ne']
    linear_combination fb
  · have e : (1 - c k) / c k + (1 - q k a) / q k k = q k b / q k k := by
      rw [div_add_div _ _ ck.ne' Kp.ne', div_eq_div_iff (mul_ne_zero ck.ne' Kp.ne') Kp.ne']
      linear_combination (-q k k) * ek
    rw [e, div_mul_eq_mul_div, eq_div_iff Kp.ne', add_mul, div_mul_cancel₀ _ Kp.ne']
    linear_combination fk

theorem piercing_sum : LocallyForBaseNormalSumAbovePiercingSum := by
  intro x q c h hq B hc p a b k hab hbk hak m hm sb sk hs
  by_contra hN
  obtain ⟨g, F, w, v⟩ := facts_with h hq B hc hN a hm
  have sign : ∀ l, 0 < (1 - c a) * ⟪m, tipEdge x l⟫ + c a * ⟪m, tipEdge x a⟫ → 0 < (1 - c a) * ⟪g a, tipEdge x l⟫ + c a := fun l t => by
    rw [v (tipEdge x l)] at t
    refine pos_of_mul_pos_right (a := ⟪m, tipEdge x a⟫) ?_ w.le
    linear_combination t
  have t := mul_lt_mul_of_pos_left (normal_sum_lt F hab hbk hak (sign b sb) (sign k sk)) w
  have hs' : (c b + c k) * ⟪m, tipEdge x a⟫ ≤ ⟪m, tipEdge x b⟫ + ⟪m, tipEdge x k⟫ := hs
  rw [v (tipEdge x b), v (tipEdge x k)] at hs'
  exact absurd hs' (not_le.2 (by linear_combination t))

theorem piercing_complement : LocallyForBaseNormalSumAbovePiercingComplement := by
  intro x q c h hq B hc p a b k hab hbk hak m hm hs
  by_contra hN
  obtain ⟨g, F, w, v⟩ := facts_with h hq B hc hN a hm
  have hs' : (1 - c a) * ⟪m, tipEdge x a⟫ < ⟪m, tipEdge x b⟫ + ⟪m, tipEdge x k⟫ := hs
  rw [v (tipEdge x b), v (tipEdge x k)] at hs'
  have t : 1 - c a < ⟪g a, tipEdge x b⟫ + ⟪g a, tipEdge x k⟫ := by
    refine lt_of_mul_lt_mul_left ?_ w.le
    linear_combination hs'
  have b1 := F.below a b hab
  have k1 := F.below a k hak
  have a0 := F.cpos a
  have a1 := c_lt_one F a
  have sign : ∀ y : ℝ, -c a < y → 0 < (1 - c a) * y + c a := fun y hy => by
    nlinarith [mul_lt_mul_of_pos_left hy (sub_pos.2 a1), mul_pos a0 a0]
  have u := normal_sum_lt F hab hbk hak (sign _ (by linarith)) (sign _ (by linarith))
  have s : c a + c b + c k ≤ 1 := F.csum a b k hab hbk hak
  linarith

end MinimalityExtra.ShortConditions

namespace MinimalityExtra

theorem locallyForSquareTipEdgeBelowTipProduct : LocallyForSquareTipEdgeBelowTipProduct := ShortConditions.square_below
theorem locallyForTipProductsAboveSquare : LocallyForTipProductsAboveSquare := ShortConditions.products_above_square
theorem locallyForTipProductsAboveBaseProduct : LocallyForTipProductsAboveBaseProduct := ShortConditions.products_above_base
theorem locallyForObtuseBetweenTwoPointsOfBaseSides : LocallyForObtuseBetweenTwoPointsOfBaseSides := ShortConditions.two_side_points
theorem locallyForTipProductAboveBaseProduct : LocallyForTipProductAboveBaseProduct := ShortConditions.tip_above_base
theorem locallyForTipProductAboveSquare : LocallyForTipProductAboveSquare := ShortConditions.tip_above_square
theorem locallyForTipProductAboveSquareByCoordinates : LocallyForTipProductAboveSquareByCoordinates := ShortConditions.tip_above_coordinates
theorem locallyForObtuseBetweenTwoBaseMidpoints : LocallyForObtuseBetweenTwoBaseMidpoints := ShortConditions.midpoints
theorem locallyForBaseNormalLeaningByPiercingNumber : LocallyForBaseNormalLeaningByPiercingNumber := ShortConditions.leaning
theorem locallyForBaseNormalProductAbovePiercingProduct : LocallyForBaseNormalProductAbovePiercingProduct := ShortConditions.product
theorem locallyForBaseNormalSumAbovePiercingSum : LocallyForBaseNormalSumAbovePiercingSum := ShortConditions.piercing_sum
theorem locallyForBaseNormalSumAbovePiercingComplement : LocallyForBaseNormalSumAbovePiercingComplement := ShortConditions.piercing_complement

/-- `LocallyForBaseNormalSumAboveOne` follows from `LocallyForBaseNormalSumAbovePiercingComplement`: its condition on `q` is not needed. -/
example : LocallyForBaseNormalSumAboveOne := by
  intro x q h hq B p a b k hab hbk hak _ m hm hs
  by_contra hN
  obtain ⟨g, F, w, -⟩ := ShortConditions.facts_with (c := fun i => q i i / (∑ l, q i l - 1)) h hq B (fun _ => rfl) hN a hm
  refine hN (locallyForBaseNormalSumAbovePiercingComplement x q _ h hq B (fun _ => rfl) a b k hab hbk hak m hm (lt_of_le_of_lt ?_ hs))
  exact mul_le_of_le_one_left w.le (sub_le_self _ (F.cpos a).le)

end MinimalityExtra
