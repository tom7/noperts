module

public import MinimalityExtra.PiercingSumCertificates

/-!
# Six products at a right-angled tip: the inequalities

Three points `A i` over a right-angled tip with the edges `e 0`, `e 1`, `e 2` have the coordinates `q i l`. Let `R i = ∑ l, q i l - 1`, `c i = q i i / R i`, `al i j = (1 - q i j) / R i`, and `W l = ‖e l‖ ^ 2`. In these numbers, up to a positive factor,

- `guard c W al i j k` is the product of `A i - A j` and `A i - e k`,
- `view c W al i j k` is minus the product of `A j - e i` and `A i - e k`.

For a solid that is not locally Rupert, a positive guard gives `0 ≤ view`. Here we show, from the inequalities in `Rows` alone, that all six guards are positive if `2 / 5 ≤ ∑ c ≤ 3 / 4`.

- `Rows.first`: `view k i j` and `view i k j` together give the guard `i j k`.
- `Rows.second_aux`: the guards `i j k` and `i k j` cannot both fail.
- `Rows.third_aux`: the guards `i j k`, `j k i`, `k i j` cannot all fail. We can suppose that `W j` is the largest.
- `Rows.guard_pos`, `Rows.view_nonneg`: the result.
-/

@[expose] public section

namespace MinimalityExtra.PiercingSum

open BoxCertificate Term

/-! ## The certificates, for real numbers -/

/-- The meaning of the rows of the first lemma, for both charts. -/
theorem rowsOne_nonneg {X Y s : Term} {ζ : ℕ → ℝ} {W : Fin 3 → ℝ} {x y z z' a b n : ℝ} (hx : x = ζ 0 * X.val ζ) (hy : y = ζ 0 * Y.val ζ) (hz : z = x * ζ 3) (hz' : z' = y * ζ 5) (ha : a = 1 - x + z) (hb : b = 1 - y + z') (hn : n = ζ 4 * a - z * ζ 1)
    (hW : ∀ l, 0 ≤ W l) (hX : 0 ≤ X.val ζ) (hp : ζ 1 ≤ 1)
    (G : 0 ≤ s.val ζ * a * (W 0 * (x * (1 - ζ 1 + ζ 4)) - W 1 * ((1 - ζ 1 + ζ 4) * a - (1 + z) * ζ 1 + ζ 1 * z' * a)) + W 2 * (z * (ζ 4 - z * (1 - ζ 1))))
    (f : 0 ≤ W 1 * (Y.val ζ * a) + W 2 * z - W 0 * X.val ζ) (g : 0 ≤ W 1 * (X.val ζ * b) + W 0 * (X.val ζ * z') - W 2)
    (P10 : 0 ≤ W 0 * (1 - ζ 1 - y) - W 1 * ζ 1) (P12 : 0 ≤ W 2 * (1 - ζ 1 - x) - W 1 * (ζ 1 * s.val ζ)) (P20 : 0 ≤ W 0 * (1 - y - ζ 1) - W 2 * ζ 0) (P21 : 0 ≤ W 1 * (1 - y - x) - W 2 * ζ 0)
    (N : 0 ≤ n) (S : x + ζ 1 + y ≤ 3 / 4) (S' : 2 / 5 ≤ x + ζ 1 + y) (e : ζ 4 ≤ ζ 1) : ∀ r ∈ rowsOne X Y s, 0 ≤ r.val ζ W := by
  have C := add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 hp) (add_nonneg f g)) (mul_nonneg hX P10)) P12
  have S1 : 0 ≤ 3 - 4 * (x + ζ 1 + y) := by linarith
  have S2 : 0 ≤ 5 * (x + ζ 1 + y) - 2 := by linarith
  have e1 := sub_nonneg.2 e
  simp only [rowsOne, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  subst hn; subst ha; subst hb; subst hz; subst hz'; subst hx; subst hy
  refine ⟨G.trans_eq ?_, f.trans_eq ?_, g.trans_eq ?_, P10.trans_eq ?_, P12.trans_eq ?_, C.trans_eq ?_, P20.trans_eq ?_, P21.trans_eq ?_, (mul_nonneg (hW 0) N).trans_eq ?_, (mul_nonneg (hW 1) N).trans_eq ?_, (mul_nonneg (hW 2) N).trans_eq ?_,
    (mul_nonneg (hW 0) S1).trans_eq ?_, (mul_nonneg (hW 1) S1).trans_eq ?_, (mul_nonneg (hW 2) S1).trans_eq ?_, (mul_nonneg (hW 0) S2).trans_eq ?_, (mul_nonneg (hW 1) S2).trans_eq ?_, (mul_nonneg (hW 2) S2).trans_eq ?_,
    (mul_nonneg (hW 0) e1).trans_eq ?_, (mul_nonneg (hW 1) e1).trans_eq ?_, (mul_nonneg (hW 2) e1).trans_eq ?_, ?_⟩
  all_goals simp [Row.val]
  all_goals ring

theorem of_mul {x a : ℝ} (hx : 0 < x) (h : 0 ≤ x * a) : 0 ≤ a := (mul_nonneg_iff_of_pos_left hx).1 h

/-- The first lemma, for real numbers: `x`, `p`, `y` are the three `c`, and `z`, `e`, `z'` are `al i k`, `al j k`, `al k i`. -/
theorem first_core {x p y z e z' W₀ W₁ W₂ : ℝ} (hx : 0 < x) (hp : 0 < p) (hy : 0 < y) (h2 : p < 1 / 2) (z0 : 0 ≤ z) (zx : z ≤ x) (e0 : 0 ≤ e) (ep : e ≤ p) (z0' : 0 ≤ z') (zy : z' ≤ y) (w0 : 0 < W₀) (w1 : 0 < W₁) (w2 : 0 < W₂)
    (G : 0 ≤ (1 - x + z) * (W₀ * (x * (1 - p + e)) - W₁ * ((1 - p + e) * (1 - x + z) - (1 + z) * p + p * z' * (1 - x + z))) + W₂ * (z * (e - z * (1 - p))))
    (f : 0 ≤ W₁ * (y * (1 - x + z)) + W₂ * (y * z) - W₀ * x) (g : 0 ≤ W₁ * (x * (1 - y + z')) + W₀ * (x * z') - W₂ * y)
    (P10 : 0 ≤ W₀ * (1 - p - y) - W₁ * p) (P12 : 0 ≤ W₂ * (1 - p - x) - W₁ * p) (P20 : 0 ≤ W₀ * (1 - y - p) - W₂ * y) (P21 : 0 ≤ W₁ * (1 - y - x) - W₂ * y)
    (N : 0 ≤ e * (1 - x + z) - z * p) (S : x + p + y ≤ 3 / 4) (S' : 2 / 5 ≤ x + p + y) : False := by
  obtain ⟨u, rfl⟩ : ∃ u, z = x * u := ⟨z / x, by field_simp⟩
  obtain ⟨v, rfl⟩ : ∃ v, z' = y * v := ⟨z' / y, by field_simp⟩
  have u0 := of_mul hx z0
  have v0 := of_mul hy z0'
  have u1 : u ≤ 1 := by by_contra! h; nlinarith
  have v1 : v ≤ 1 := by by_contra! h; nlinarith
  rcases le_total y x with h | h
  · obtain ⟨t, rfl⟩ : ∃ t, y = x * t := ⟨y / x, by field_simp⟩
    have t0 : 0 < t := pos_of_mul_pos_right hy hx.le
    have t1 : t ≤ 1 := by by_contra! h; nlinarith
    have W : ∀ l, 0 ≤ (![W₀, W₁, t * W₂] : Fin 3 → ℝ) l := fun l => by fin_cases l; exacts [w0.le, w1.le, (mul_pos t0 w2).le]
    have key := coverOne.sound (D := 256) (z := [x, p, t, u, e, v]) (by norm_num) W checkOne
      (by simp only [InBox]; push_cast; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> constructor <;> linarith)
      (rowsOne_nonneg (x := x) (y := x * t) (z := x * u) (z' := x * t * v) (by simp) (by simp) (by simp) (by simp) rfl rfl rfl W (by simp) (by simp; linarith)
        ((mul_nonneg t0.le G).trans_eq (by simp; ring)) (of_mul hx (f.trans_eq (by simp; ring))) (of_mul hx (g.trans_eq (by simp; ring))) (P10.trans_eq (by simp))
        ((mul_nonneg t0.le P12).trans_eq (by simp; ring)) (P20.trans_eq (by simp; ring)) (P21.trans_eq (by simp; ring)) (N.trans_eq (by simp)) S S' ep)
    simp [Row.val] at key
    have k : 0 < x + 1 - 2 * p := by linarith
    linarith [mul_pos w0 k, mul_pos w1 (mul_pos t0 k), mul_pos (mul_pos t0 w2) k]
  · obtain ⟨t, rfl⟩ : ∃ t, x = y * t := ⟨x / y, by field_simp⟩
    have t0 : 0 < t := pos_of_mul_pos_right hx hy.le
    have t1 : t ≤ 1 := by by_contra! h; nlinarith
    have W : ∀ l, 0 ≤ (![W₀, W₁, W₂] : Fin 3 → ℝ) l := fun l => by fin_cases l; exacts [w0.le, w1.le, w2.le]
    have key := coverOne'.sound (D := 256) (z := [y, p, t, u, e, v]) (by norm_num) W checkOne'
      (by simp only [InBox]; push_cast; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> constructor <;> linarith)
      (rowsOne_nonneg (x := y * t) (y := y) (z := y * t * u) (z' := y * v) (by simp) (by simp) (by simp) (by simp) rfl rfl rfl W (by simpa using t0.le) (by simp; linarith)
        (G.trans_eq (by simp)) (of_mul hy (f.trans_eq (by simp; ring))) (of_mul hy (g.trans_eq (by simp; ring))) (P10.trans_eq (by simp))
        (P12.trans_eq (by simp)) (P20.trans_eq (by simp)) (P21.trans_eq (by simp)) (N.trans_eq (by simp)) S S' ep)
    simp [Row.val] at key
    have k : 0 < y + 1 - 2 * p := by linarith
    linarith [mul_pos w0 (mul_pos t0 k), mul_pos w1 k, mul_pos w2 k]

/-- The second lemma, for real numbers: `z`, `e`, `z'`, `e'` are `al i k`, `al j k`, `al i j`, `al k j`, and `X = W i * c i`. -/
theorem second_core {x p y z e z' e' X W₁ W₂ : ℝ} (hx : 0 < x) (hp : 0 ≤ p) (hy : 0 ≤ y) (z0 : 0 ≤ z) (zx : z ≤ x) (e0 : 0 ≤ e) (ep : e ≤ p) (z0' : 0 ≤ z') (zx' : z' ≤ x) (e0' : 0 ≤ e') (ey : e' ≤ y) (w0 : 0 < X) (w1 : 0 < W₁) (w2 : 0 < W₂)
    (G : 0 ≤ (1 - x + z) * (X * (1 - p + e) - W₁ * ((1 - p + e) * (1 - x + z) - (1 + z) * p)) + W₂ * (z * (e - z * (1 - p))))
    (G' : 0 ≤ (1 - x + z') * (X * (1 - y + e') - W₂ * ((1 - y + e') * (1 - x + z') - (1 + z') * y)) + W₁ * (z' * (e' - z' * (1 - y))))
    (f : 0 ≤ W₁ * (e' * (1 - x + z)) + W₂ * (y * z) - X * (1 - y + e')) (g : 0 ≤ X * (y * (1 - p + e)) + x * (W₂ * (y * e) - W₁ * p))
    (P01 : 0 ≤ W₁ * (1 - x - y) - X) (P02 : 0 ≤ W₂ * (1 - x - p) - X) (P21 : 0 ≤ W₁ * (1 - x - y) - W₂ * y) (P12 : 0 ≤ W₂ * (1 - x - p) - W₁ * p) (S : x + p + y ≤ 3 / 4) : False := by
  obtain ⟨u, rfl⟩ : ∃ u, z = x * u := ⟨z / x, by field_simp⟩
  obtain ⟨v, rfl⟩ : ∃ v, z' = x * v := ⟨z' / x, by field_simp⟩
  have u0 := of_mul hx z0
  have v0 := of_mul hx z0'
  have u1 : u ≤ 1 := by by_contra! h; nlinarith
  have v1 : v ≤ 1 := by by_contra! h; nlinarith
  have S1 : 0 ≤ 3 - 4 * (x + p + y) := by linarith
  have e1 := sub_nonneg.2 ep
  have e2 := sub_nonneg.2 ey
  have key := coverTwo.sound (D := 16) (W := ![X, W₁, W₂]) (z := [x, p, y, u, e, v, e']) (by norm_num) (fun l => by fin_cases l; exacts [w0.le, w1.le, w2.le]) checkTwo
    (by simp only [InBox]; push_cast; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> constructor <;> linarith) (by
      simp only [rowsTwo, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨G.trans_eq ?_, G'.trans_eq ?_, f.trans_eq ?_, g.trans_eq ?_, P01.trans_eq ?_, P02.trans_eq ?_, P21.trans_eq ?_, P12.trans_eq ?_, (mul_nonneg w0.le S1).trans_eq ?_, (mul_nonneg w1.le S1).trans_eq ?_, (mul_nonneg w2.le S1).trans_eq ?_,
        (mul_nonneg w0.le e1).trans_eq ?_, (mul_nonneg w1.le e1).trans_eq ?_, (mul_nonneg w2.le e1).trans_eq ?_, (mul_nonneg w0.le e2).trans_eq ?_, (mul_nonneg w1.le e2).trans_eq ?_, (mul_nonneg w2.le e2).trans_eq ?_⟩
      all_goals simp [Row.val]
      all_goals ring)
  simp [Row.val] at key
  linarith

/-- The third lemma, for real numbers: `z`, `e` are `al k j`, `al i j`. -/
theorem third_core {x p y z e W₀ W₁ W₂ : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hy : 0 ≤ y) (z0 : 0 ≤ z) (zy : z ≤ y) (e0 : 0 ≤ e) (ex : e ≤ x) (w0 : 0 < W₀) (w1 : 0 < W₁) (w2 : 0 < W₂)
    (M : 0 ≤ W₀ * (x * (1 - p)) - W₁ * ((1 - p) * (1 - x) - p)) (G : 0 ≤ (1 - y + z) * (W₂ * (y * (1 - x + e)) - W₀ * ((1 - x + e) * (1 - y + z) - (1 + z) * x)) + W₁ * (z * (e - z * (1 - x))))
    (L0 : W₀ ≤ W₁) (L2 : W₂ ≤ W₁) (P01 : 0 ≤ W₁ * (1 - x - y) - W₀ * x) (P02 : 0 ≤ W₂ * (1 - x - p) - W₀ * x) (P10 : 0 ≤ W₀ * (1 - p - y) - W₁ * p) (P12 : 0 ≤ W₂ * (1 - p - x) - W₁ * p)
    (P20 : 0 ≤ W₀ * (1 - y - p) - W₂ * y) (P21 : 0 ≤ W₁ * (1 - y - x) - W₂ * y) (f : 0 ≤ W₂ * p + W₁ * (p * x) - W₀ * x) (g : 0 ≤ W₀ * y + W₂ * (y * p) - W₁ * p) (h : 0 ≤ W₁ * x + W₀ * (x * y) - W₂ * y)
    (S : x + p + y ≤ 3 / 4) : False := by
  have S1 : 0 ≤ 3 - 4 * (x + p + y) := by linarith
  have key := coverThree.sound (D := 16) (W := ![W₀, W₁, W₂]) (z := [x, p, y, z, e]) (by norm_num) (fun l => by fin_cases l; exacts [w0.le, w1.le, w2.le]) checkThree
    (by simp only [InBox]; push_cast; refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;> constructor <;> linarith) (by
      simp only [rowsThree, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨M.trans_eq ?_, G.trans_eq ?_, (sub_nonneg.2 L0).trans_eq ?_, (sub_nonneg.2 L2).trans_eq ?_, P01.trans_eq ?_, P02.trans_eq ?_, P10.trans_eq ?_, P12.trans_eq ?_, P20.trans_eq ?_, P21.trans_eq ?_, f.trans_eq ?_, g.trans_eq ?_, h.trans_eq ?_,
        (mul_nonneg w0.le S1).trans_eq ?_, (mul_nonneg w1.le S1).trans_eq ?_, (mul_nonneg w2.le S1).trans_eq ?_⟩
      all_goals simp [Row.val]
      all_goals ring)
  simp [Row.val] at key
  linarith

/-! ## The inequalities -/

/-- The inequalities between the numbers of a solid that is not locally Rupert, for `2 / 5 ≤ ∑ c ≤ 3 / 4`. The numbers `al i i` do not occur.
- `alt_pos`, `alt_le`: `q i j < 1`, and the altitudes `1 ≤ q i i + q i j`.
- `pierce`: the view through two piercing points.
- `normal`: the outer normal of the face with only one vertex `e k` next to the tip has a positive product with `e i`. -/
structure Rows (c W : Fin 3 → ℝ) (al : Fin 3 → Fin 3 → ℝ) : Prop where
  length_pos : ∀ l, 0 < W l
  alt_pos : ∀ i j, i ≠ j → 0 < al i j
  alt_le : ∀ i j, i ≠ j → al i j ≤ c i
  pierce : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → W i * c i ≤ W k * (1 - c i - c j)
  normal : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → al i k * c j < al j k * (1 - c i + al i k)
  le_sum : 2 / 5 ≤ c 0 + c 1 + c 2
  sum_le : c 0 + c 1 + c 2 ≤ 3 / 4

/-- The product of `A i - A j` and `A i - e k`, divided by `R i ^ 2 * R j`. -/
def guard (c W : Fin 3 → ℝ) (al : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) : ℝ :=
  W i * c i * ((1 - c j + al j k + al j i) * c i - (1 - c i + al i k + al i j) * (1 - c j + al j k)) + W j * (1 - c i + al i k) * ((1 - c j + al j k + al j i) * (1 - c i + al i k) - (1 - c i + al i k + al i j) * c j) -
    W k * al i k * ((1 - c i + al i j) * al j k - al i k * (1 - c j + al j i))

/-- Minus the product of `A j - e i` and `A i - e k`, divided by `R i * R j`. -/
def view (c W : Fin 3 → ℝ) (al : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) : ℝ := W k * al i k * (1 - c j + al j i) + W i * c i * al j i - W j * c j * (1 - c i + al i k)

/-- The two inequalities `view` with `al` replaced by `c` bound the third piercing number. -/
theorem half {x p y W₀ W₁ W₂ : ℝ} (hx : 0 < x) (hp : 0 < p) (hy : 0 < y) (w0 : 0 < W₀) (w1 : 0 < W₁) (w2 : 0 < W₂) (E20 : W₀ * x ≤ y * (W₁ + x * W₂)) (E02 : W₂ * y ≤ x * (W₁ + y * W₀)) (P12 : W₁ * p ≤ W₂ * (1 - p - x)) (P10 : W₁ * p ≤ W₀ * (1 - p - y)) :
    p < 1 / 2 := by
  by_contra! h
  have x1 : 0 < 1 - p - x := pos_of_mul_pos_right ((mul_pos w1 hp).trans_le P12) w2.le
  have y1 : 0 < 1 - p - y := pos_of_mul_pos_right ((mul_pos w1 hp).trans_le P10) w0.le
  have a : W₁ + x * W₂ ≤ W₂ * (1 - x) := by
    refine le_of_mul_le_mul_left ?_ hp
    linarith [mul_nonneg (mul_nonneg w2.le (by linarith : 0 ≤ 1 - x)) (by linarith : 0 ≤ 2 * p - 1)]
  have b : W₁ + y * W₀ ≤ W₀ * (1 - y) := by
    refine le_of_mul_le_mul_left ?_ hp
    linarith [mul_nonneg (mul_nonneg w0.le (by linarith : 0 ≤ 1 - y)) (by linarith : 0 ≤ 2 * p - 1)]
  linarith [mul_le_mul_of_nonneg_left a hy.le, mul_le_mul_of_nonneg_left b hx.le, mul_pos (mul_pos hy w2) hx, mul_pos (mul_pos hx w0) hy]

/-- If the guard `i j k` fails and `W k ≤ W j`, then the same inequality holds without the term with `al`. -/
theorem middle {x p z e W₀ W₁ W₂ : ℝ} (hx : 0 < x) (hp : 0 < p) (z0 : 0 ≤ z) (zx : z ≤ x) (e0 : 0 ≤ e) (ep : e ≤ p) (w0 : 0 < W₀) (w1 : 0 < W₁) (w2 : 0 < W₂) (h : W₂ ≤ W₁) (S : x + p ≤ 3 / 4)
    (G : 0 ≤ (1 - x + z) * (W₀ * (x * (1 - p + e)) - W₁ * ((1 - p + e) * (1 - x + z) - (1 + z) * p)) + W₂ * (z * (e - z * (1 - p)))) : 0 ≤ W₀ * (x * (1 - p)) - W₁ * ((1 - p) * (1 - x) - p) := by
  have q : 0 < 1 - p := by linarith
  rcases le_total (1 / 2) p with p2 | p2
  · have := mul_nonneg w1.le (by nlinarith [mul_pos hx q] : 0 ≤ p - (1 - p) * (1 - x))
    linarith [mul_pos w0 (mul_pos hx q)]
  have a : 0 < 1 - x + z := by linarith
  have z1 := mul_nonneg q.le z0
  have A : 0 ≤ (1 - x + z) * ((1 - p) * z * (1 - 2 * p + e) + e * p) := mul_nonneg a.le (add_nonneg (mul_nonneg z1 (by linarith)) (mul_nonneg e0 hp.le))
  have H : (1 - p) * z * (e - (1 - p) * z) ≤ (1 - x + z) * ((1 - p) * z * (1 - 2 * p + e) + e * p) := by
    have H0 : 0 ≤ (1 - x + z) * ((1 - p) * z * (1 - 2 * p)) + ((1 - p) * z) ^ 2 := add_nonneg (mul_nonneg a.le (mul_nonneg z1 (by linarith))) (sq_nonneg _)
    have H1 : 0 ≤ (1 - x + z) * p ^ 2 + (1 - p) * z * (1 - 2 * p - (1 - p) * (x - z) + (1 - p) * z) := by
      rcases le_total p (3 / 8) with p3 | p3
      · have : 0 ≤ 1 - 2 * p - (1 - p) * (x - z) := by nlinarith [mul_nonneg q.le (by linarith : 0 ≤ 3 / 4 - p - (x - z))]
        exact add_nonneg (mul_nonneg a.le (sq_nonneg p)) (mul_nonneg z1 (by linarith))
      · have d1 : (1 - p) * (x - z) ≤ 5 / 8 * (3 / 8) := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
        have d0 : 0 ≤ (1 - p) * (x - z) := mul_nonneg q.le (by linarith)
        have k1 : 5 / 8 * (3 / 8) ^ 2 ≤ (1 - x + z) * p ^ 2 := mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) p3 2) (by positivity) a.le
        have k2 := mul_nonneg z1 (by linarith : 0 ≤ 1 - 2 * p)
        have k3 : ((1 - p) * (x - z)) ^ 2 ≤ (5 / 8 * (3 / 8)) ^ 2 := pow_le_pow_left₀ d0 d1 2
        nlinarith [sq_nonneg ((1 - p) * z - (1 - p) * (x - z) / 2)]
    refine sub_nonneg.1 (of_mul hp ?_)
    linarith [mul_nonneg (sub_nonneg.2 ep) H0, mul_nonneg e0 H1]
  have K : 0 ≤ (1 - x + z) * W₁ * ((1 - p) * z * (1 - 2 * p + e) + e * p) - (1 - p) * W₂ * z * (e - (1 - p) * z) := by
    rcases le_total e ((1 - p) * z) with k | k
    · linarith [mul_nonneg w1.le A, mul_nonneg (mul_nonneg w2.le z1) (sub_nonneg.2 k)]
    · linarith [mul_le_mul_of_nonneg_left H w1.le, mul_nonneg (sub_nonneg.2 h) (mul_nonneg z1 (sub_nonneg.2 k))]
  refine of_mul (mul_pos a (by linarith : 0 < 1 - p + e)) ?_
  linarith [mul_nonneg q.le G]

theorem sum_order (f : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : f i + f j + f k = f 0 + f 1 + f 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik | (simp; done) | (simp; ring)

section Order

variable {c W : Fin 3 → ℝ} {al : Fin 3 → Fin 3 → ℝ} (R : Rows c W al) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
include R hij hjk hik

omit hjk hik in
theorem Rows.pos : 0 < c i := (R.alt_pos i j hij).trans_le (R.alt_le i j hij)

theorem Rows.sum : c i + c j + c k ≤ 3 / 4 ∧ 2 / 5 ≤ c i + c j + c k := by
  rw [sum_order c hij hjk hik]; exact ⟨R.sum_le, R.le_sum⟩

/-- If the guard fails, then it also fails for the largest value of `al i j` and the smallest value of `al j i`. -/
theorem Rows.guard_row (h : guard c W al i j k ≤ 0) : 0 ≤ (1 - c i + al i k) * (W i * (c i * (1 - c j + al j k)) - W j * ((1 - c j + al j k) * (1 - c i + al i k) - (1 + al i k) * c j + c j * al k i * (1 - c i + al i k))) +
    W k * (al i k * (al j k - al i k * (1 - c j))) := by
  have x0 := R.pos hij
  have p0 := R.pos hjk
  have y0 := R.pos hik.symm
  have S := (R.sum hij hjk hik).1
  have z0 := R.alt_pos i k hik
  have e0 := R.alt_pos j k hjk
  have w0 := R.alt_pos j i hij.symm
  have a0 : 0 < 1 - c i + al i k := by linarith
  have w : 0 ≤ al j i - c j * al k i := by nlinarith [R.normal k j i hjk.symm hij.symm hik.symm, R.alt_le k i hik.symm]
  have k1 := mul_nonneg (sub_nonneg.2 (R.alt_le i j hij)) (add_nonneg (add_nonneg (mul_nonneg (mul_pos (R.length_pos i) x0).le (by linarith : 0 ≤ 1 - c j + al j k)) (mul_pos (mul_pos (R.length_pos j) a0) p0).le) (mul_pos (mul_pos (R.length_pos k) z0) e0).le)
  have k2 := mul_nonneg w0.le (add_nonneg (mul_nonneg (R.length_pos i).le (sq_nonneg (c i))) (mul_nonneg (R.length_pos k).le (sq_nonneg (al i k))))
  have k3 := mul_nonneg w (mul_nonneg (R.length_pos j).le (sq_nonneg (1 - c i + al i k)))
  rw [guard] at h
  linarith

theorem Rows.guard_row' (h : guard c W al i j k ≤ 0) : 0 ≤ (1 - c i + al i k) * (W i * (c i * (1 - c j + al j k)) - W j * ((1 - c j + al j k) * (1 - c i + al i k) - (1 + al i k) * c j)) + W k * (al i k * (al j k - al i k * (1 - c j))) := by
  have := mul_nonneg (mul_nonneg (R.length_pos j).le (sq_nonneg (1 - c i + al i k))) (mul_pos (R.pos hjk) (R.alt_pos k i hik.symm)).le
  linarith [R.guard_row hij hjk hik h]

/-- One guard of each pair holds. -/
theorem Rows.guard_symm (h : guard c W al i j k ≤ 0) : 0 < guard c W al j i k := by
  by_contra! h'
  have x0 := R.pos hij
  have p0 := R.pos hjk
  have y0 := R.pos hik.symm
  have S := (R.sum hij hjk hik).1
  have z0 := R.alt_pos i k hik
  have e0 := R.alt_pos j k hjk
  have ri : 0 < 1 - c i + al i k + al i j := by linarith [R.alt_pos i j hij]
  have rj : 0 < 1 - c j + al j k + al j i := by linarith [R.alt_pos j i hij.symm]
  obtain ⟨d1, e1⟩ : ∃ d, d = c i * (1 - c j + al j k + al j i) - (1 - c j + al j k) * (1 - c i + al i k + al i j) := ⟨_, rfl⟩
  obtain ⟨d2, e2⟩ : ∃ d, d = (1 - c i + al i k) * (1 - c j + al j k + al j i) - c j * (1 - c i + al i k + al i j) := ⟨_, rfl⟩
  obtain ⟨d3, e3⟩ : ∃ d, d = al j k * (1 - c i + al i k + al i j) - al i k * (1 - c j + al j k + al j i) := ⟨_, rfl⟩
  have key : (1 - c j + al j k + al j i) * guard c W al i j k + (1 - c i + al i k + al i j) * guard c W al j i k = W i * d1 ^ 2 + W j * d2 ^ 2 + W k * d3 ^ 2 := by
    rw [e1, e2, e3, guard, guard]; ring
  have k1 := mul_nonneg (R.length_pos i).le (sq_nonneg d1)
  have k2 := mul_nonneg (R.length_pos j).le (sq_nonneg d2)
  have k3 := mul_nonneg (R.length_pos k).le (sq_nonneg d3)
  have m1 := mul_nonpos_of_nonneg_of_nonpos rj.le h
  have m2 := mul_nonpos_of_nonneg_of_nonpos ri.le h'
  have z1 : d1 = 0 := by simpa [(R.length_pos i).ne'] using le_antisymm (by linarith : W i * d1 ^ 2 ≤ 0) k1
  have z2 : d2 = 0 := by simpa [(R.length_pos j).ne'] using le_antisymm (by linarith : W j * d2 ^ 2 ≤ 0) k2
  have : (1 - c i + al i k + al i j) * (1 - c j + al j k + al j i) * ((1 - c j + al j k) * (1 - c i + al i k) - c i * c j) = 0 := by
    rw [z1] at e1; rw [z2] at e2
    linear_combination c j * (1 - c i + al i k + al i j) * e1 - (1 - c j + al j k) * (1 - c i + al i k + al i j) * e2
  have l := (mul_eq_zero.1 this).resolve_left (mul_pos ri rj).ne'
  nlinarith [mul_pos z0 e0, mul_pos z0 (by linarith : 0 < 1 - c j), mul_pos e0 (by linarith : 0 < 1 - c i)]

/-- The inequality `view` with `al` replaced by `c`. -/
theorem Rows.view_le (h : 0 ≤ view c W al i j k) : W j * c j ≤ c i * (W k + c j * W i) := by
  have y0 := R.pos hik.symm
  have S := (R.sum hij hjk hik).1
  have a := mul_nonneg (sub_nonneg.2 (R.alt_le i k hik)) (by nlinarith [R.pierce j i k hij.symm hik hjk, mul_pos (R.length_pos k) (R.pos hij), mul_pos (R.length_pos k) (R.alt_pos j i hij.symm)] : 0 ≤ W k * (1 - c j + al j i) - W j * c j)
  have b := mul_nonneg (sub_nonneg.2 (R.alt_le j i hij.symm)) (mul_pos (add_pos (R.length_pos k) (R.length_pos i)) (R.pos hij)).le
  rw [view] at h
  linarith

/-- **First lemma.** The views `k i j` and `i k j` give the guard `i j k`. -/
theorem Rows.first (h1 : 0 ≤ view c W al k i j) (h2 : 0 ≤ view c W al i k j) : 0 < guard c W al i j k := by
  by_contra! h
  have x0 := R.pos hij
  have p0 := R.pos hjk
  have y0 := R.pos hik.symm
  have S := R.sum hij hjk hik
  have P10 := R.pierce j k i hjk hik.symm hij.symm
  have P12 := R.pierce j i k hij.symm hik hjk
  have P20 := R.pierce k j i hjk.symm hij.symm hik.symm
  have P21 := R.pierce k i j hik.symm hij hjk.symm
  have P01 := R.pierce i k j hik hjk.symm hij
  have wi := R.length_pos i
  have wj := R.length_pos j
  have wk := R.length_pos k
  have z0 := R.alt_pos i k hik
  have z0' := R.alt_pos k i hik.symm
  refine first_core x0 p0 y0 (half x0 p0 y0 wi wj wk ((R.view_le hik.symm hij hjk.symm h1).trans_eq rfl) ((R.view_le hik hjk.symm hij h2).trans_eq rfl) P12 P10) z0.le (R.alt_le i k hik) (R.alt_pos j k hjk).le (R.alt_le j k hjk) z0'.le (R.alt_le k i hik.symm)
    wi wj wk (R.guard_row hij hjk hik h) ?_ ?_ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith [R.normal i j k hij hjk hik]) S.1 S.2
  · have := mul_nonneg (sub_nonneg.2 (R.alt_le k j hjk.symm)) (by linarith [mul_pos wj z0, mul_pos wj y0] : 0 ≤ W j * (1 - c i + al i k) - W i * c i)
    rw [view] at h1; linarith
  · have := mul_nonneg (sub_nonneg.2 (R.alt_le i j hij)) (by linarith [mul_pos wj z0', mul_pos wj x0] : 0 ≤ W j * (1 - c k + al k i) - W k * c k)
    rw [view] at h2; linarith

/-- **Second lemma**, in one of two symmetric cases. -/
theorem Rows.second_aux (h : guard c W al i j k ≤ 0) (h' : guard c W al i k j ≤ 0) (h1 : 0 ≤ view c W al k i j) (h2 : 0 ≤ view c W al k j i) : False := by
  have x0 := R.pos hij
  have p0 := R.pos hjk
  have y0 := R.pos hik.symm
  have S := R.sum hij hjk hik
  have P10 := R.pierce j k i hjk hik.symm hij.symm
  have P12 := R.pierce j i k hij.symm hik hjk
  have P21 := R.pierce k i j hik.symm hij hjk.symm
  have P01 := R.pierce i k j hik hjk.symm hij
  have P02 := R.pierce i j k hij hjk hik
  have wi := R.length_pos i
  have e0 := R.alt_pos j k hjk
  rw [view] at h1 h2
  refine second_core x0 p0.le y0.le (R.alt_pos i k hik).le (R.alt_le i k hik) e0.le (R.alt_le j k hjk) (R.alt_pos i j hij).le (R.alt_le i j hij) (R.alt_pos k j hjk.symm).le (R.alt_le k j hjk.symm) (mul_pos wi x0) (R.length_pos j) (R.length_pos k)
    ((R.guard_row' hij hjk hik h).trans_eq (by ring)) ((R.guard_row' hik hjk.symm hij h').trans_eq (by ring)) (by linarith) ?_ (by linarith) (by linarith) (by linarith) (by linarith) S.1
  have := mul_nonneg (sub_nonneg.2 (R.alt_le k i hik.symm)) (by linarith [mul_pos wi e0, mul_pos wi y0] : 0 ≤ W i * (1 - c j + al j k) - W j * c j)
  linarith [mul_nonneg x0.le (by linarith : 0 ≤ W i * (c k * (1 - c j + al j k)) + W k * (c k * al j k) - W j * c j)]

/-- **Third lemma**, if `W j` is the largest. -/
theorem Rows.third_aux (l1 : W i ≤ W j) (l2 : W k ≤ W j) (h : guard c W al i j k ≤ 0) (h' : guard c W al k i j ≤ 0) (h1 : 0 ≤ view c W al j i k) (h2 : 0 ≤ view c W al k j i) (h3 : 0 ≤ view c W al i k j) : False := by
  have x0 := R.pos hij
  have p0 := R.pos hjk
  have y0 := R.pos hik.symm
  have S := R.sum hij hjk hik
  refine third_core x0.le p0.le y0.le (R.alt_pos k j hjk.symm).le (R.alt_le k j hjk.symm) (R.alt_pos i j hij).le (R.alt_le i j hij) (R.length_pos i) (R.length_pos j) (R.length_pos k)
    (middle x0 p0 (R.alt_pos i k hik).le (R.alt_le i k hik) (R.alt_pos j k hjk).le (R.alt_le j k hjk) (R.length_pos i) (R.length_pos j) (R.length_pos k) l2 (by linarith) (R.guard_row' hij hjk hik h)) (R.guard_row' hik.symm hij hjk.symm h') l1 l2
    (by linarith [R.pierce i k j hik hjk.symm hij]) (by linarith [R.pierce i j k hij hjk hik]) (by linarith [R.pierce j k i hjk hik.symm hij.symm]) (by linarith [R.pierce j i k hij.symm hik hjk])
    (by linarith [R.pierce k j i hjk.symm hij.symm hik.symm]) (by linarith [R.pierce k i j hik.symm hij hjk.symm])
    (by linarith [R.view_le hij.symm hik hjk h1]) (by linarith [R.view_le hjk.symm hij.symm hik.symm h2]) (by linarith [R.view_le hik hjk.symm hij h3]) S.1

end Order

/-- **The six guards.** If each positive guard gives its inequality `view`, then all guards are positive. -/
theorem Rows.guard_pos {c W : Fin 3 → ℝ} {al : Fin 3 → Fin 3 → ℝ} (R : Rows c W al) (V : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < guard c W al i j k → 0 ≤ view c W al i j k) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : 0 < guard c W al i j k := by
  have second : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → guard c W al i j k ≤ 0 → 0 < guard c W al i k j := fun {i j k} hij hjk hik h => by
    by_contra! h'
    have a := V _ _ _ hik.symm hij hjk.symm (R.guard_symm hik hjk.symm hij h')
    have b := V _ _ _ hij.symm hik hjk (R.guard_symm hij hjk hik h)
    rcases le_or_gt (guard c W al k j i) 0 with q | q
    · exact R.second_aux hik hjk.symm hij h' h b (V _ _ _ hjk hik.symm hij.symm (R.guard_symm hjk.symm hij.symm hik.symm q))
    · exact R.second_aux hij hjk hik h h' a (V _ _ _ hjk.symm hij.symm hik.symm q)
  have next : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → guard c W al i j k ≤ 0 → guard c W al k i j ≤ 0 := fun {i j k} hij hjk hik h => by
    by_contra! h'
    exact (R.first hij hjk hik (V _ _ _ hik.symm hij hjk.symm h') (V _ _ _ hik hjk.symm hij (second hij hjk hik h))).not_ge h
  by_contra! h
  have h' := next hij hjk hik h
  have h'' := next hik.symm hij hjk.symm h'
  have a := V _ _ _ hij.symm hik hjk (R.guard_symm hij hjk hik h)
  have b := V _ _ _ hik hjk.symm hij (R.guard_symm hik.symm hij hjk.symm h')
  have d := V _ _ _ hjk.symm hij.symm hik.symm (R.guard_symm hjk hik.symm hij.symm h'')
  rcases le_total (W i) (W j) with l | l <;> rcases le_total (W j) (W k) with m | m <;> rcases le_total (W i) (W k) with n | n
  all_goals first
    | exact R.third_aux hij hjk hik l m h h' a d b
    | exact R.third_aux hjk hik.symm hij.symm m n h'' h d b a
    | exact R.third_aux hik.symm hij hjk.symm n l h' h'' b a d
    | exact R.third_aux hjk hik.symm hij.symm m (l.trans m) h'' h d b a
    | exact R.third_aux hik.symm hij hjk.symm (m.trans l) l h' h'' b a d

theorem Rows.view_nonneg {c W : Fin 3 → ℝ} {al : Fin 3 → Fin 3 → ℝ} (R : Rows c W al) (V : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < guard c W al i j k → 0 ≤ view c W al i j k) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : 0 ≤ view c W al i j k :=
  V i j k hij hjk hik (R.guard_pos V hij hjk hik)

/-- All hypotheses of `Rows.guard_pos` can be satisfied. -/
example : ∃ (c W : Fin 3 → ℝ) (al : Fin 3 → Fin 3 → ℝ), Rows c W al ∧ ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < guard c W al i j k → 0 ≤ view c W al i j k :=
  ⟨fun _ => 1 / 4, fun _ => 1, fun _ _ => 1 / 4, by constructor <;> intros <;> norm_num, fun _ _ _ _ _ _ _ => by norm_num [view]⟩

end MinimalityExtra.PiercingSum
