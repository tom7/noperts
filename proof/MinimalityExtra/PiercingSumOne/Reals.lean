module

public import MinimalityExtra.PiercingSumOne.EndpointProducts
public import MinimalityExtra.PiercingSumOne.ProductsAngle

/-!
# The numbers of a capped octahedron whose piercing numbers have the sum one

Inequalities between real numbers that are used for the translation from the solid. Here `i`, `j`, `k` are the three indices, `c` are the piercing
numbers, `X i j = q i j / R i - c j`, and `D` are the products of the sides at the corners of the base, divided by the square of the height of the tip.

- `Numbers`: all conditions.
- `Numbers.false_of_caps`: the conditions contradict each other if all six caps hold and there is a wrong sign.
-/

@[expose] public section

namespace MinimalityExtra.CappedNumbers

open EndpointProducts ProductsAngle

/-- What is known about the numbers of a capped octahedron that is not locally Rupert, if its piercing numbers `c` have the sum one and the coordinates outside
the diagonal are below one. The indices `i`, `j`, `k` are in any order. -/
structure Numbers (c r D : Fin 3 → ℝ) (X : Fin 3 → Fin 3 → ℝ) : Prop where
  sum : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → c i + c j + c k = 1
  c_pos : ∀ i, 0 < c i
  r_pos : ∀ i, 0 < r i
  D_pos : ∀ i, 0 < D i
  /-- The rows. -/
  row : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → X i j * r j + X i k * r k = 1
  /-- The coordinates are below one. -/
  entry : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → c k < X i j
  /-- The angles at the tip are not acute. -/
  pair : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k →
    0 ≤ (1 - c j) * (c j * D j) + (1 - c k) * (c k * D k) - 1 - c i * (c i * D i)
  /-- The normals of two faces that are next to each other. The number `1 - 1 / (X k j + c j + c k * X k j / X j k)` is the product of the normal of the face
  with only the corner `i` of the base and the edge from the tip to the corner `j`. -/
  angle : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → 1 - 1 / (X k j + c j + c k * X k j / X j k) ≤ 0 ∨
    (1 - 1 / (X k j + c j + c k * X k j / X j k)) * ((1 - c i) * (c i * D i) + (1 - c k) * (c k * D k) - 1 - c j * (c j * D j))
      ≤ (1 - c j) * (c j * D j) + (1 - c k) * (c k * D k) - 1 - c i * (c i * D i)
  /-- The six segments of views. -/
  segment : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → SegNoView (X i j) (X i k) (X j i) (X j k) (X k j) (r j) (r k) (D j) (D k)
  /-- The edges of the base. -/
  edge : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → X j i < X i j ∨ r j < r i ∨ c i * X k j ≤ c j * X k i
  /-- The cap, or the guard of the view with three vertices at one height. -/
  cap : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → c j * X i j * (D i * D j + D j * D k + D k * D i) ≤ D i + D k ∨
    X j i * (X i j * (D i * D j + D j * D k + D k * D i) + (D i + D k) / X i j) ≤ D k

/-- All six caps hold. -/
def Caps (c D : Fin 3 → ℝ) (X : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → c j * X i j * (D i * D j + D j * D k + D k * D i) ≤ D i + D k

namespace Numbers

variable {c r D : Fin 3 → ℝ} {X : Fin 3 → Fin 3 → ℝ} {i j k : Fin 3}

theorem X_pos (N : Numbers c r D X) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : 0 < X i j :=
  (N.c_pos k).trans (N.entry i j k hij hjk hik)

/-- Each segment fails for one of four reasons, where the last one is for one of the two ends. -/
theorem seg (N : Numbers c r D X) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Seg (X i j) (X i k) (X j i) (X j k) (X k j) (r j) (r k) (D j) (D k) := by
  refine (N.segment i j k hij hjk hik).seg (N.X_pos hij hjk hik) (N.X_pos hij.symm hik hjk) (N.X_pos hjk hik.symm hij.symm)
    (N.X_pos hjk.symm hij.symm hik.symm) (N.r_pos k) ?_
  linarith [N.row i j k hij hjk hik, mul_pos (N.X_pos hik hjk.symm hij) (N.r_pos k)]

theorem capSys (N : Numbers c r D X) (C : Caps c D X) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    CapSys (c i) (c j) (c k) (X i j) (X i k) (X j i) (X j k) (X k i) (X k j) (r i) (r j) (r k) (D i) (D j) (D k) where
  hp := N.c_pos i
  hq := N.c_pos j
  hz := N.c_pos k
  sum := N.sum i j k hij hjk hik
  hra := N.r_pos i
  hrb := N.r_pos j
  hrk := N.r_pos k
  hA := N.D_pos i
  hB := N.D_pos j
  hK := N.D_pos k
  row_a := N.row i j k hij hjk hik
  row_b := N.row j i k hij.symm hik hjk
  row_k := N.row k i j hik.symm hij hjk.symm
  hx := N.entry i j k hij hjk hik
  hw := N.entry i k j hik hjk.symm hij
  hl := N.entry j i k hij.symm hik hjk
  hv := N.entry j k i hjk hik.symm hij.symm
  hj := N.entry k i j hik.symm hij hjk.symm
  hy := N.entry k j i hjk.symm hij.symm hik.symm
  cap_x := C i j k hij hjk hik
  cap_y := by linarith [C k j i hjk.symm hij.symm hik.symm]
  cap_w := by linarith [C i k j hik hjk.symm hij]
  cap_v := by linarith [C j k i hjk hik.symm hij.symm]
  cap_l := by linarith [C j i k hij.symm hik hjk]
  cap_j := by linarith [C k i j hik.symm hij hjk.symm]
  Ga := by linarith [N.pair i j k hij hjk hik]
  Gb := by linarith [N.pair j i k hij.symm hik hjk]
  Gk := by linarith [N.pair k i j hik.symm hij hjk.symm]

/-- **All caps and a wrong sign.** -/
theorem false_of_caps (N : Numbers c r D X) (C : Caps c D X) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (wrong : 1 - 1 / (X k j + c j + c k * X k j / X j k) ≤ 0) : False := by
  have S := N.capSys C hik hjk.symm hij
  obtain ⟨P1, -, P3, P4, P5, -⟩ := six_products_of_segNoView S (N.segment i k j hik hjk.symm hij) (N.segment j i k hij.symm hik hjk)
    (N.segment k j i hjk.symm hij.symm hik.symm) (N.segment i j k hij hjk hik) (N.segment k i j hik.symm hij hjk.symm) (N.segment j k i hjk hik.symm hij.symm)
  exact four_products_angle_false' S.hp S.hq S.hz S.sum S.hA S.hB S.hK (N.X_pos hij hjk hik) (N.X_pos hjk.symm hij.symm hik.symm) (N.X_pos hjk hik.symm hij.symm)
    S.cap_x S.cap_y S.cap_l S.cap_j S.cap_w P1 P3 P4 P5 (by linarith [S.Ga]) (by linarith [S.Gk]) wrong (N.angle i k j hik hjk.symm hij)

end Numbers

/-! ## The translation -/

section Real

theorem entry_sum {R ci cj ck qi qj qk : ℝ} (R0 : 0 < R) (e : ci * R = qi) (s : qi + qj + qk = R + 1) (hc : ci + cj + ck = 1) :
    R * ((qj / R - cj) + (qk / R - ck)) = 1 := by
  have a : R * (qj / R) = qj := mul_div_cancel₀ _ R0.ne'
  have b : R * (qk / R) = qk := mul_div_cancel₀ _ R0.ne'
  linear_combination a + b + s - R * hc + e

/-- A linear function that is one at a vertex of the cap. -/
theorem functional {R ci cj ck qi qj qk a b d H : ℝ} (R0 : 0 < R) (e : ci * R = qi) (s : qi + qj + qk = R + 1) (hc : ci + cj + ck = 1)
    (hH : H = ci * a + cj * b + ck * d) (h : qi * a + qj * b + qk * d = 1) : (qj / R - cj) * (1 - b) + (qk / R - ck) * (1 - d) = H := by
  have h1 : R * (qj / R) = qj := mul_div_cancel₀ _ R0.ne'
  have h2 : R * (qk / R) = qk := mul_div_cancel₀ _ R0.ne'
  refine mul_left_cancel₀ R0.ne' ?_
  rw [hH]
  linear_combination (1 - b) * h1 + (1 - d) * h2 + s - h - R * hc + e - a * e

/-- The product of a normal with an edge at the tip. -/
theorem sign_eq {n m g x y ci cj ck : ℝ} (x0 : 0 < x) (y0 : 0 < y) (cj0 : 0 < cj) (ck0 : 0 < ck) (hc : ci + cj + ck = 1) (hg : g = ci + cj * n + ck * m)
    (h1 : x * (1 - n) = g) (h2 : y * (1 - m) = g) : (1 - n) * (x + cj + ck * x / y) = 1 ∧ n = 1 - 1 / (x + cj + ck * x / y) := by
  have k : (1 - n) * (x + cj + ck * x / y) = 1 := by
    have e : ck * x / y * (1 - n) = ck * (1 - m) := by
      rw [div_mul_eq_mul_div, div_eq_iff y0.ne']; linear_combination ck * h1 - ck * h2
    linear_combination h1 + e + hg + hc
  refine ⟨k, ?_⟩
  have := eq_div_of_mul_eq (by positivity : x + cj + ck * x / y ≠ 0) k
  linarith

/-- If all views of a segment fail, then one of the conditions holds. -/
theorem segNoView_of {x w l v y rb rk B K : ℝ} (x0 : 0 < x) (y0 : 0 < y) (v0 : 0 < v) (rk0 : 0 < rk) (hr : x * rb < 1) (T0 : 0 < v * K)
    (h : ∀ s, 0 < s → s * x ≤ 1 → v * K < s → rb - rk < s → 1 / y - 1 / v < s → segM x w l v B K s ≤ 0) : SegNoView x w l v y rb rk B K := by
  by_cases hP : 1 ≤ x * v * K
  · exact .inl hP
  by_cases hG : y * v ≤ x * (v - y)
  · exact .inr (.inl hG)
  push Not at hP hG
  have ex : 1 / x * x = 1 := one_div_mul_cancel x0.ne'
  have hT : v * K < 1 / x := by rw [lt_div_iff₀ x0]; linarith
  have hE1 : rb - rk < 1 / x := by rw [lt_div_iff₀ x0]; linarith [mul_pos rk0 x0]
  have hE2 : 1 / y - 1 / v < 1 / x := by
    rw [div_sub_div _ _ y0.ne' v0.ne', div_lt_div_iff₀ (by positivity) x0]; linarith
  have key : ∀ s, v * K ≤ s → rb - rk ≤ s → 1 / y - 1 / v ≤ s → s < 1 / x → segM x w l v B K s ≤ 0 := by
    intro s h1 h2 h3 h4
    by_contra hs
    push Not at hs
    have hE : segM x w l v B K (1 / x) ≤ 0 := h _ (by positivity) ex.le hT hE1 hE2
    obtain ⟨M, hM⟩ : ∃ M, M = segM x w l v B K s := ⟨_, rfl⟩
    obtain ⟨M', hM'⟩ : ∃ M', M' = segM x w l v B K (1 / x) := ⟨_, rfl⟩
    rw [← hM] at hs
    rw [← hM'] at hE
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = M / (2 * (M - M')) := ⟨_, rfl⟩
    have d0 : 0 < 2 * (M - M') := by linarith
    have θ0 : 0 < θ := by rw [hθ]; positivity
    have θ1 : θ < 1 := by rw [hθ, div_lt_one d0]; linarith
    have θe : θ * (2 * (M - M')) = M := by rw [hθ]; exact div_mul_cancel₀ _ d0.ne'
    have up : 0 < θ * (1 / x - s) := mul_pos θ0 (sub_pos.2 h4)
    have dn : 0 < (1 - θ) * (1 / x - s) := mul_pos (sub_pos.2 θ1) (sub_pos.2 h4)
    have st : s + θ * (1 / x - s) ≤ 1 / x := by linarith
    have a := h (s + θ * (1 / x - s)) (by linarith) ((mul_le_mul_of_nonneg_right st x0.le).trans ex.le) (by linarith) (by linarith) (by linarith)
    have e : segM x w l v B K (s + θ * (1 / x - s)) = M + θ * (M' - M) := by rw [hM, hM']; unfold segM; ring
    rw [e] at a
    linarith
  refine .inr (.inr ⟨h _ (by positivity) ex.le hT hE1 hE2, ?_⟩)
  rcases le_total (v * K) (rb - rk) with a | a
  · rcases le_total (rb - rk) (1 / y - 1 / v) with b | b
    · exact .inr (.inr (key _ (a.trans b) b le_rfl hE2))
    · exact .inr (.inl (key _ a le_rfl b hE1))
  · rcases le_total (v * K) (1 / y - 1 / v) with b | b
    · exact .inr (.inr (key _ b (a.trans b) le_rfl hE2))
    · exact .inl (key _ le_rfl a b hT)

/-- The heights in the view `s • F + p b - p k`. Here `α`, `β`, `γ` are the products of `p b - p k` with the three edges at the tip. -/
theorem view_heights {ca cb ck qaa qab qak qba qbb qbk x w l v Ra Rb α β γ B D s K : ℝ} (sum : ca + cb + ck = 1) (z : ca * α + cb * β + ck * γ = 0)
    (ea : Ra * (x + w) = 1) (eb : Rb * (l + v) = 1) (haa : qaa = ca * Ra) (hab : qab = Ra * (x + cb)) (hak : qak = Ra * (w + ck)) (hba : qba = Rb * (l + ca))
    (hbb : qbb = cb * Rb) (hbk : qbk = Rb * (v + ck)) (hD : K * D = α - γ) (hB : K * B = β - α) :
    qba * (s * K + α) + qbb * (s * K + β) + qbk * (s * K + γ) - (s * K + α) = Rb * K * (s - v * D) ∧
    (x + w) * (l + v) * ((qaa * (s * K + α) + qab * (s * K + β) + qak * (s * K + γ)) - (qba * (s * K + α) + qbb * (s * K + β) + qbk * (s * K + γ))) =
      K * segM x w l v B D s := by
  have hb : qba * (s * K + α) + qbb * (s * K + β) + qbk * (s * K + γ) = Rb * (s * K) + s * K + γ + Rb * l * (K * D) := by
    subst hba hbb hbk; rw [hD]; linear_combination Rb * (s * K) * sum + Rb * z + (s * K + γ) * eb
  have ha : qaa * (s * K + α) + qab * (s * K + β) + qak * (s * K + γ) = Ra * (s * K) + s * K + γ + Ra * x * (K * B + K * D) := by
    subst haa hab hak; rw [hD, hB]; linear_combination Ra * (s * K) * sum + Ra * z + (s * K + γ) * ea
  constructor
  · rw [hb]; linear_combination K * D * eb + hD
  · rw [ha, hb]; unfold segM
    linear_combination (l + v) * (s * K + x * (K * B + K * D)) * ea - (x + w) * (s * K + l * (K * D)) * eb

/-- The view along an altitude: the cap. The letters are as in `LongSide.row`. -/
theorem altitude_cap {ci cj ck K Gii Gjj Gij Gik Gjk Di Dj Dk R qi qj qk x : ℝ} (R0 : 0 < R) (K0 : 0 < K) (sum : ci + cj + ck = 1)
    (gij : Gij = K + ck * (K * Dk) - (ci * (1 - ci) * (K * Di) + cj * (1 - cj) * (K * Dj) + ck * (1 - ck) * (K * Dk)))
    (gik : Gik = K + cj * (K * Dj) - (ci * (1 - ci) * (K * Di) + cj * (1 - cj) * (K * Dj) + ck * (1 - ck) * (K * Dk)))
    (gjk : Gjk = K + ci * (K * Di) - (ci * (1 - ci) * (K * Di) + cj * (1 - cj) * (K * Dj) + ck * (1 - ck) * (K * Dk)))
    (gii : Gii = K + cj * (K * Di + K * Dj) + ck * (K * Di + K * Dk) - (ci * (1 - ci) * (K * Di) + cj * (1 - cj) * (K * Dj) + ck * (1 - ck) * (K * Dk)))
    (gjj : Gjj = K + ci * (K * Di + K * Dj) + ck * (K * Dj + K * Dk) - (ci * (1 - ci) * (K * Di) + cj * (1 - cj) * (K * Dj) + ck * (1 - ck) * (K * Dk)))
    (hqi : qi = ci * R) (hs : qi + qj + qk = R + 1) (hqk : qk = R * (x + ck))
    (A : 0 ≤ (qi + qj - 1) * (Gii * Gjj - Gij ^ 2) + qk * ((Gjj - Gij) * Gik + (Gii - Gij) * Gjk)) :
    ck * x * (Di * Dk + Dk * Dj + Dj * Di) ≤ Di + Dj := by
  obtain rfl : cj = 1 - ci - ck := by linarith
  obtain rfl : qj = R + 1 - qi - qk := by linarith
  have e : (qi + (R + 1 - qi - qk) - 1) * (Gii * Gjj - Gij ^ 2) + qk * ((Gjj - Gij) * Gik + (Gii - Gij) * Gjk) =
      R * K ^ 2 * ((Di + Dj) - ck * x * (Di * Dk + Dk * Dj + Dj * Di)) := by
    subst gij gik gjk gii gjj hqi hqk; ring
  rw [e] at A
  have := nonneg_of_mul_nonneg_right A (by positivity)
  linarith

/-- If the condition of the view along an altitude fails. -/
theorem guard_fails {ci cj ck K Gii Gjj Gij Di Dj Dk n x l : ℝ} (K0 : 0 < K) (x0 : 0 < x) (l0 : 0 < l) (ci0 : 0 < ci) (ck0 : 0 < ck) (sum : ci + cj + ck = 1)
    (gij : Gij = K + ck * (K * Dk) - (ci * (1 - ci) * (K * Di) + cj * (1 - cj) * (K * Dj) + ck * (1 - ck) * (K * Dk)))
    (gii : Gii = K + cj * (K * Di + K * Dj) + ck * (K * Di + K * Dk) - (ci * (1 - ci) * (K * Di) + cj * (1 - cj) * (K * Dj) + ck * (1 - ck) * (K * Dk)))
    (gjj : Gjj = K + ci * (K * Di + K * Dj) + ck * (K * Dj + K * Dk) - (ci * (1 - ci) * (K * Di) + cj * (1 - cj) * (K * Dj) + ck * (1 - ck) * (K * Dk)))
    (hn : (1 - n) * (l + ci + ck * l / x) = 1) (h : (Gjj - Gij) * n + (Gii - Gij) ≤ 0) : l * (x + ck) * (Di + Dj) ≤ ck * Dj * x := by
  have e : (Gjj - Gij) * n + (Gii - Gij) = K * ((Di + Dj) - (1 - n) * (ci * (Di + Dj) + ck * Dj)) := by
    obtain rfl : cj = 1 - ci - ck := by linarith
    subst gij gii gjj; ring
  rw [e] at h
  have h1 : (Di + Dj) - (1 - n) * (ci * (Di + Dj) + ck * Dj) ≤ 0 := by
    by_contra k
    push Not at k
    linarith [mul_pos K0 k]
  have P : 0 < l + ci + ck * l / x := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 P.le
  have h3 : (Di + Dj) * (l + ci + ck * l / x) - (ci * (Di + Dj) + ck * Dj) ≤ 0 := by
    linear_combination h2 + (ci * (Di + Dj) + ck * Dj) * hn
  have h4 := mul_le_mul_of_nonneg_right h3 x0.le
  have e2 : ck * l / x * x = ck * l := div_mul_cancel₀ _ x0.ne'
  linear_combination h4 - (Di + Dj) * e2

/-- The second condition of the view with three vertices at one height always holds, if the cap fails. -/
theorem second_guard {q x w l v j y ra rb rk A K Q : ℝ} (q0 : 0 < q) (x0 : 0 < x) (l0 : 0 < l) (v0 : 0 < v) (y0 : 0 < y)
    (ra0 : 0 < ra) (rb0 : 0 < rb) (rk0 : 0 < rk) (A0 : 0 < A) (K0 : 0 < K)
    (row_a : x * rb + w * rk = 1) (row_b : l * ra + v * rk = 1) (row_k : j * ra + y * rb = 1) (hw : q < w) (hj : q < j)
    (fails : A + K < q * x * Q) (alt : l * (x + q) * (A + K) ≤ q * K * x) (third : x * Q + (A + K) * (1 / y) ≤ A * (1 / v)) : False := by
  have h1 : l * (A + K) < q * K := by
    refine lt_of_mul_lt_mul_right ?_ x0.le
    have : 0 < l * q * (A + K) := by positivity
    linarith
  have h2 : v * (A + K) < q * A := by
    have a : 0 < (A + K) * (1 / y) := by positivity
    have b := mul_lt_mul_of_pos_left (show x * Q < A * (1 / v) by linarith) (mul_pos q0 v0)
    have d : q * v * (A * (1 / v)) = q * A := by field_simp
    have e := mul_lt_mul_of_pos_left fails v0
    linarith
  have h3 : l + v < q := lt_of_mul_lt_mul_right (by linarith) (add_pos A0 K0).le
  have h4 : q * ra < 1 := by linarith [mul_lt_mul_of_pos_right hj ra0, mul_pos y0 rb0]
  have h5 : q * rk < 1 := by linarith [mul_lt_mul_of_pos_right hw rk0, mul_pos x0 rb0]
  have h6 := mul_lt_mul_of_pos_left h4 l0
  have h7 := mul_lt_mul_of_pos_left h5 v0
  have h8 : q * (l * ra + v * rk) = q := by rw [row_b, mul_one]
  linarith

end Real

end MinimalityExtra.CappedNumbers
