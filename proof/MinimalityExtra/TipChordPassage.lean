module

public import MinimalityExtra.DistortedTriangle

/-!
# The passage with contacts at `c` and at the vertex opposite `c`, for a tip and two triangles

The solid is `DistortedTriangle.points p q`: the tip `0`, a triangle `a`, `b`, `c`, and three more points. The chord goes from `a` to `b`. The other two corners on the screen are `c` and the
vertex `x a + y b + z c`.

- `isRupert_of_chord_screen`: `ContactMirror.isRupert_of_chord` in the coordinates of `a`, `b`, `c`. Any lengths, angles and coefficients.
- `isRupert_of_slope`: simple inequalities for the coefficients.
- `equal_of_not_isRupert`: the products are equal, and the coefficients are weighted by the lengths.
- `isRupert_of_nearly_weighted`: the products and the weighted coefficients have small errors.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.TipChordPassage

open ContactPassage ContactMirror DistortedTriangle

variable {V : Finset ℝ³} {a b c : ℝ³}

local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;>
  ring))

/-! ## The passage in coordinates -/

/-- The chord from `a` to `b`, and the vertices `c` and `A = x a + y b + z c`. The view is `u = r F + A - (a + b) / 2`. -/
theorem isRupert_of_chord_screen (hdet : det3 a b c ≠ 0) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) {x y z r : ℝ} (hA : x • a + y • b + z • c ∈ V)
    (hR : x + y + z - 1 ≠ 0) (hr : 0 < r) {F H u : ℝ³} (hF : F = c - (1 / 2 : ℝ) • (a + b)) (hH : H = x • a + y • b + z • c - c)
    (hu : u = r • F + (x • a + y • b + z • c - (1 / 2 : ℝ) • (a + b))) (hPQ : ⟪a - b, F⟫ ≠ 0 ∨ ⟪a - b, H⟫ ≠ 0)
    (hprop : ⟪u, F⟫ * ⟪a - b, H⟫ = ⟪u, H⟫ * ⟪a - b, F⟫)
    (h : ∀ v ∈ V, v = a ∨ v = b ∨ v = c ∨ v = x • a + y • b + z • c ∨ ∃ X Y Z m, v = X • a + Y • b + Z • c ∧ m * (x + y + z - 1) = X + Y + Z - 1 ∧
      -r * (1 - |X - Y - m * (x - y)|) < Z - m * (z + r) ∧ Z - m * (z + r) < 1 - |X - Y - m * (x - y)|) : IsRupert V := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ³, M = (1 / 2 : ℝ) • (a + b) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ³, C = (1 / 2 : ℝ) • (a - b) := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A : ℝ³, A = x • a + y • b + z • c - M := ⟨_, rfl⟩
  have huA : u = r • F + A := by rw [hu, hAd, hM]
  have hAF : A = F + H := by rw [hAd, hF, hH, hM]; abel
  have dA : det3 C F A = -((x + y + z - 1) / 2) * det3 a b c := by rw [hAd, hF, hC, hM]; coords
  have dA0 : det3 C F A ≠ 0 := by rw [dA]; exact mul_ne_zero (neg_ne_zero.2 (div_ne_zero hR two_ne_zero)) hdet
  have hli : LinearIndependent ℝ ![C, F, A] := ParallelTriangles.linearIndependent_of_det3 dA0
  have hu0 : ¬ (⟪u, F⟫ = 0 ∧ ⟪u, H⟫ = 0) := fun ⟨h1, h2⟩ => by
    have h3 : ⟪u, u⟫ = 0 := by
      nth_rewrite 2 [huA]
      rw [hAF, inner_add_right, inner_add_right, real_inner_smul_right, h1, h2]; ring
    have h4 : det3 C F u = det3 C F A := by rw [huA]; coords
    rw [inner_self_eq_zero.1 h3] at h4
    exact dA0 (by rw [← h4]; simp [det3])
  obtain ⟨d, d1, d2⟩ : ∃ d, ⟪C, F⟫ = d * ⟪u, F⟫ ∧ ⟪C, H⟫ = d * ⟪u, H⟫ := by
    rw [hC, real_inner_smul_left, real_inner_smul_left]
    by_cases h1 : ⟪u, F⟫ = 0
    · have h2 : ⟪u, H⟫ ≠ 0 := fun h2 => hu0 ⟨h1, h2⟩
      have h3 : ⟪a - b, F⟫ = 0 := by
        rw [h1, zero_mul] at hprop
        exact (mul_eq_zero.1 hprop.symm).resolve_left h2
      exact ⟨1 / 2 * ⟪a - b, H⟫ / ⟪u, H⟫, by rw [h1, h3]; ring, by field_simp⟩
    · refine ⟨1 / 2 * ⟪a - b, F⟫ / ⟪u, F⟫, by field_simp, ?_⟩
      field_simp
      linarith only [hprop]
  have hd : d ≠ 0 := fun h0 => by
    rw [h0, zero_mul, hC, real_inner_smul_left] at d1 d2
    rcases hPQ with h1 | h1
    · exact h1 (by linarith only [d1])
    · exact h1 (by linarith only [d2])
  have n1 : ⟪C - d • u, F⟫ = 0 := by rw [inner_sub_left, real_inner_smul_left, d1, sub_self]
  have n2 : ⟪C - d • u, H⟫ = 0 := by rw [inner_sub_left, real_inner_smul_left, d2, sub_self]
  have e1 : M + F = c := by rw [hF, hM]; abel
  have e2 : M + A = x • a + y • b + z • c := by rw [hAd]; abel
  have e3 : M + C = a := by rw [hM, hC]; module
  have e4 : M - C = b := by rw [hM, hC]; module
  refine ContactMirror.isRupert_of_chord (M := M) hli hr hd (by rwa [← huA]) (by rw [← huA, hAF, inner_add_right, n1, n2, add_zero])
    (by rwa [e1]) (by rwa [e2]) (by rwa [e3]) (by rwa [e4]) fun v hv => ?_
  rw [e1, e2, e3, e4, ← huA]
  rcases h v hv with h | h | h | h | ⟨X, Y, Z, m, h1, h2, h3, h4⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr (.inr (.inr ⟨Z - m * (z + r), m, X - Y - m * (x - y), ?_, h3, h4⟩)))
    rw [h1, hu, hF, hC, hM]
    match_scalars
    · linear_combination (-1 / 2 : ℝ) * h2
    · linear_combination (-1 / 2 : ℝ) * h2
    · ring

/-! ## Simple inequalities for the coefficients -/

/-- A vertex of the second triangle. Here `R` belongs to the vertex opposite `c`, and `R'` to this vertex. The number `e` is its smallest coefficient. -/
theorem row_inside {x y S σ τ r m R R' e o k J : ℝ} (hr : 0 < r) (hR : 0 < R) (hR' : 0 < R') (hm : m * R = R') (hs : R' = e + o + k - 1) (h1 : e < o)
    (hσ : (1 - σ) * R' ≤ 2 * e) (hτ : τ * R' ≤ k) (s1 : σ * R + |x - y| < S) (s2 : S + |x - y| < τ * R)
    (hJ : J = e - o - m * (x - y) ∨ J = o - e - m * (x - y)) : -r * (1 - |J|) < k - m * S ∧ k - m * S < 1 - |J| := by
  have hm0 : 0 < m := by
    by_contra h
    linarith only [hR', hm, mul_nonneg (sub_nonneg.2 (not_lt.1 h)) hR.le]
  have a1 : |m * (x - y)| = m * |x - y| := by rw [abs_mul, abs_of_pos hm0]
  have a2 : |J| ≤ o - e + m * |x - y| := by
    rw [← a1]
    have b1 := le_abs_self (m * (x - y))
    have b2 := neg_abs_le (m * (x - y))
    rw [abs_le]
    rcases hJ with rfl | rfl <;> constructor <;> linarith
  have a3 : m * (σ * R + |x - y|) < m * S := mul_lt_mul_of_pos_left s1 hm0
  have a4 : m * (S + |x - y|) < m * (τ * R) := mul_lt_mul_of_pos_left s2 hm0
  have a5 : m * (σ * R) = σ * R' := by rw [← hm]; ring
  have a6 : m * (τ * R) = τ * R' := by rw [← hm]; ring
  have a7 : 0 ≤ m * |x - y| := mul_nonneg hm0.le (abs_nonneg _)
  have k1 : 0 < k - m * S := by linarith
  have k2 : k - m * S < 1 - |J| := by linarith only [hs, hσ, a2, a3, a5]
  have k3 : 0 < r * (1 - |J|) := mul_pos hr (by linarith)
  exact ⟨by linarith, k2⟩

section Points

variable {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {i j k : Fin 3}

/-- The general passage for `points p q`. -/
theorem isRupert_of_tip_chord (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hli : LinearIndependent ℝ p) {r : ℝ} (hr : 0 < r) (hR : ∑ m, q k m ≠ 1) {F H u : ℝ³}
    (hF : F = p k - (1 / 2 : ℝ) • (p i + p j)) (hH : H = ∑ m, q k m • p m - p k) (hu : u = r • F + (∑ m, q k m • p m - (1 / 2 : ℝ) • (p i + p j)))
    (hPQ : ⟪p i - p j, F⟫ ≠ 0 ∨ ⟪p i - p j, H⟫ ≠ 0) (hprop : ⟪u, F⟫ * ⟪p i - p j, H⟫ = ⟪u, H⟫ * ⟪p i - p j, F⟫)
    (h : ∀ X : Fin 3 → ℝ, X = 0 ∨ X = q i ∨ X = q j → ∃ m, m * (∑ l, q k l - 1) = ∑ l, X l - 1 ∧
      -r * (1 - |X i - X j - m * (q k i - q k j)|) < X k - m * (q k k + r) ∧ X k - m * (q k k + r) < 1 - |X i - X j - m * (q k i - q k j)|) : IsRupert (points p q) := by
  rw [sum_distinct hij hjk hik] at hR hH hu
  simp only [sum_distinct hij hjk hik] at h
  refine isRupert_of_chord_screen (det3_ne_zero_of_distinct hli hij hjk hik) (first_mem i) (first_mem j) (first_mem k) (second_mem hij hjk hik k) (sub_ne_zero.2 hR) hr hF hH hu hPQ hprop fun v hv => ?_
  rcases cases_of_mem hij hjk hik hv with h' | h' | h' | h' | ⟨l, h'⟩
  · obtain ⟨m, h1, h2, h3⟩ := h 0 (.inl rfl)
    exact .inr (.inr (.inr (.inr ⟨0, 0, 0, m, by simp [h'], h1, h2, h3⟩)))
  · exact .inl h'
  · exact .inr (.inl h')
  · exact .inr (.inr (.inl h'))
  · rcases eq_or_of_distinct hij hjk hik l with rfl | rfl | rfl
    · obtain ⟨m, h1, h2, h3⟩ := h _ (.inr (.inl rfl))
      exact .inr (.inr (.inr (.inr ⟨_, _, _, m, h', h1, h2, h3⟩)))
    · obtain ⟨m, h1, h2, h3⟩ := h _ (.inr (.inr rfl))
      exact .inr (.inr (.inr (.inr ⟨_, _, _, m, h', h1, h2, h3⟩)))
    · exact .inr (.inr (.inr (.inl h')))

/-- The view is `U a + V b + S c`, with `U + V + S = R` and `U - V = q k i - q k j`. The number `S` is between two bounds. -/
theorem isRupert_of_slope (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hli : LinearIndependent ℝ p) {R : Fin 3 → ℝ} {σ τ S : ℝ} (hR : ∀ l, R l = ∑ m, q l m - 1) (hR0 : ∀ l, 0 < R l)
    (hτ1 : τ ≤ 1) (hd : ∀ l m, l ≠ m → q l l < q l m) (hσ : ∀ l, (1 - σ) * R l ≤ 2 * q l l) (hσ' : q k k ≤ σ * R k) (hτ : ∀ l m, l ≠ m → τ * R l ≤ q l m)
    (s0 : 0 < S) (s1 : σ * R k + |q k i - q k j| < S) (s2 : S + |q k i - q k j| < τ * R k) {F H u : ℝ³}
    (hF : F = (-1 / 2 : ℝ) • p i + (-1 / 2 : ℝ) • p j + (1 : ℝ) • p k) (hH : H = q k i • p i + q k j • p j + (q k k - 1) • p k)
    (hu : u = ((R k - S + q k i - q k j) / 2) • p i + ((R k - S - q k i + q k j) / 2) • p j + S • p k)
    (hPQ : ⟪p i - p j, F⟫ ≠ 0 ∨ ⟪p i - p j, H⟫ ≠ 0) (hprop : ⟪u, F⟫ * ⟪p i - p j, H⟫ = ⟪u, H⟫ * ⟪p i - p j, F⟫) : IsRupert (points p q) := by
  have hR' := fun l => (hR l).trans (by rw [sum_distinct hij hjk hik])
  have k0 := abs_nonneg (q k i - q k j)
  have hr : 0 < S - q k k := by linarith only [hσ', s1, k0]
  refine isRupert_of_tip_chord hij hjk hik hli hr (fun h0 => by linarith only [h0, hR k, hR0 k]) (F := F) (H := H) (u :=
    u) ?_ ?_ ?_ hPQ hprop fun X hX => ?_
  · rw [hF]; module
  · rw [hH, sum_distinct hij hjk hik]; module
  · rw [hu, hF, sum_distinct hij hjk hik, hR' k]; module
  · rw [← hR k, show q k k + (S - q k k) = S by ring]
    rcases hX with rfl | rfl | rfl
    · refine ⟨-1 / R k, by have := (hR0 k).ne'; simp; field_simp, ?_⟩
      have a1 : |(0 : Fin 3 → ℝ) i - (0 : Fin 3 → ℝ) j - -1 / R k * (q k i - q k j)| = |q k i - q k j| / R k := by
        rw [show (0 : Fin 3 → ℝ) i - (0 : Fin 3 → ℝ) j - -1 / R k * (q k i - q k j) = (q k i - q k j) / R k by simp; ring, abs_div, abs_of_pos (hR0 k)]
      have a2 : (0 : Fin 3 → ℝ) k - -1 / R k * S = S / R k := by simp; ring
      rw [a1, a2]
      have a3 : S / R k + |q k i - q k j| / R k < 1 := by
        rw [← add_div, div_lt_one (hR0 k)]
        linarith only [s2, mul_le_mul_of_nonneg_right hτ1 (hR0 k).le]
      have a4 : 0 < S / R k := div_pos s0 (hR0 k)
      have a5 := mul_pos hr (show 0 < 1 - |q k i - q k j| / R k by linarith only [a3, a4])
      exact ⟨by linarith only [a4, a5], by linarith only [a3]⟩
    · have hm : R i / R k * R k = R i := div_mul_cancel₀ _ (hR0 k).ne'
      refine ⟨R i / R k, by rw [hm, hR i], row_inside hr (hR0 k) (hR0 i) hm (hR' i) (hd i j hij) (hσ i) (hτ i k hik) s1 s2 (.inl rfl)⟩
    · have hm : R j / R k * R k = R j := div_mul_cancel₀ _ (hR0 k).ne'
      refine ⟨R j / R k, by rw [hm, hR j], row_inside hr (hR0 k) (hR0 j) hm (by rw [hR' j]; ring) (hd j i hij.symm) (hσ j) (hτ j k hjk) s1 s2 (.inr rfl)⟩

end Points

/-! ## Products in the basis -/

/-- The product of two vectors, if the matrix of the products is `diag (A, B, C) - t` with the errors `e₁`, `e₂`, `e₃`. -/
theorem gram {A B C t e₁ e₂ e₃ : ℝ} (h1 : A = ‖a‖ ^ 2 + t) (h2 : B = ‖b‖ ^ 2 + t) (h3 : C = ‖c‖ ^ 2 + t) (h4 : ⟪a, b⟫ = e₁ - t) (h5 : ⟪a, c⟫ = e₂ - t) (h6 : ⟪b, c⟫ = e₃ - t)
    (x y z x' y' z' : ℝ) : ⟪x • a + y • b + z • c, x' • a + y' • b + z' • c⟫ =
      x * x' * A + y * y' * B + z * z' * C + e₁ * (x * y' + y * x') + e₂ * (x * z' + z * x') + e₃ * (y * z' + z * y') - t * ((x + y + z) * (x' + y' + z')) := by
  have h4' : ⟪b, a⟫ = e₁ - t := by rw [real_inner_comm, h4]
  have h5' : ⟪c, a⟫ = e₂ - t := by rw [real_inner_comm, h5]
  have h6' : ⟪c, b⟫ = e₃ - t := by rw [real_inner_comm, h6]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h4, h5, h6, h4', h5', h6', real_inner_self_eq_norm_sq, h1, h2, h3]
  ring

theorem sub_eq_basis (a b c : ℝ³) : a - b = (1 : ℝ) • a + (-1 : ℝ) • b + (0 : ℝ) • c := by module

/-- Equal products: The sum of two of the weights is the square of a distance. -/
theorem weight_pos {A B t x y : ℝ} (hab : a ≠ b) (h1 : A = ‖a‖ ^ 2 + t) (h2 : B = ‖b‖ ^ 2 + t) (h4 : ⟪a, b⟫ = -t) (hx : 0 < x) (hy : 0 < y) (h : x * A = y * B) : 0 < A := by
  have h5 : 0 < A + B := by
    have h6 := norm_sub_sq_real a b
    have h7 : 0 < ‖a - b‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hab)) 2
    rw [h4] at h6; linarith
  by_contra h0
  have h8 : y * B ≤ 0 := by rw [← h]; exact mul_nonpos_of_nonneg_of_nonpos hx.le (not_lt.1 h0)
  have h9 : B ≤ 0 := by
    by_contra h9
    linarith [mul_pos hy (not_le.1 h9)]
  linarith [not_lt.1 h0]

/-! ## Equal products and weighted coefficients -/

section Weighted

variable {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {W R : Fin 3 → ℝ} {t σ τ : ℝ} {i j k : Fin 3}

/-- The passage for two vectors `p i`, `p j` of different lengths. -/
theorem isRupert_of_weighted_chord (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hli : LinearIndependent ℝ p) (ht : ∀ i j, i ≠ j → ⟪p i, p j⟫ = -t) (hW : ∀ l, W l = ‖p l‖ ^ 2 + t)
    (hq : q k i * W i = q k j * W j) (hWi : 0 < W i) (hWk : 0 < W k) (hne : W i ≠ W j) (hR : ∀ l, R l = ∑ m, q l m - 1) (hR0 : ∀ l, 0 < R l)
    (hτ1 : τ ≤ 1) (h0 : ∀ l, 0 < q l l) (hd : ∀ l m, l ≠ m → q l l < q l m) (h1 : q k k < 1) (hσ : ∀ l, (1 - σ) * R l ≤ 2 * q l l) (hσ' : q k k ≤ σ * R k)
    (hτ : ∀ l m, l ≠ m → τ * R l ≤ q l m)
    (s1 : (σ * R k + |q k i - q k j|) * (q k i * W i + (1 - q k k) * W k) < R k * (q k i * W i - t * R k))
    (s2 : R k * (q k i * W i - t * R k) < (τ * R k - |q k i - q k j|) * (q k i * W i + (1 - q k k) * W k)) : IsRupert (points p q) := by
  obtain ⟨D, hD⟩ : ∃ D, D = q k i * W i + (1 - q k k) * W k := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    exact add_pos (mul_pos ((h0 k).trans (hd k i hik.symm)) hWi) (mul_pos (by linarith) hWk)
  obtain ⟨S, hS⟩ : ∃ S, S * D = R k * (q k i * W i - t * R k) := ⟨_, div_mul_cancel₀ _ hD0.ne'⟩
  rw [← hD, ← hS] at s1 s2
  have s1' := lt_of_mul_lt_mul_right s1 hD0.le
  have s2' := lt_of_mul_lt_mul_right s2 hD0.le
  have k0 := abs_nonneg (q k i - q k j)
  have hRk := (hR k).trans (by rw [sum_distinct hij hjk hik])
  have g := gram (hW i) (hW j) (hW k) (e₁ := 0) (e₂ := 0) (e₃ := 0) (by rw [ht i j hij]; ring) (by rw [ht i k hik]; ring) (by rw [ht j k hjk]; ring)
  have g1 : ⟪p i - p j, q k i • p i + q k j • p j + (q k k - 1) • p k⟫ = 0 := by
    rw [sub_eq_basis _ _ (p k), g]; linear_combination hq
  have g2 : ⟪((R k - S + q k i - q k j) / 2) • p i + ((R k - S - q k i + q k j) / 2) • p j + S • p k, q k i • p i + q k j • p j + (q k k - 1) • p k⟫ = 0 := by
    rw [g]
    rw [hD] at hS
    have e1 : q k i + q k j + (q k k - 1) = R k := by rw [hRk]; ring
    rw [e1]
    linear_combination (-1 : ℝ) * hS - (R k - S - q k i + q k j) / 2 * hq
  refine isRupert_of_slope hij hjk hik hli hR hR0 hτ1 hd hσ hσ' hτ (by linarith [h0 k]) s1' (by linarith) rfl rfl rfl (.inl ?_) (by rw [g1, g2]; ring)
  rw [sub_eq_basis _ _ (p k), g]
  intro h
  exact hne (by linarith only [h])

/-- Three numbers are equal if no arrangement has the largest one first, and a smaller one at the second place. -/
theorem eq_of_arrangements {f : Fin 3 → ℝ} (h : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → f k ≤ f i → f i ≤ f j) (i j : Fin 3) : f i = f j := by
  have a1 := h 0 1 2 (by decide) (by decide) (by decide)
  have a2 := h 0 2 1 (by decide) (by decide) (by decide)
  have a3 := h 1 0 2 (by decide) (by decide) (by decide)
  have a4 := h 1 2 0 (by decide) (by decide) (by decide)
  have a5 := h 2 0 1 (by decide) (by decide) (by decide)
  have a6 := h 2 1 0 (by decide) (by decide) (by decide)
  have k1 : f 0 = f 1 ∧ f 1 = f 2 := by
    rcases le_total (f 0) (f 1) with b1 | b1 <;> rcases le_total (f 1) (f 2) with b2 | b2 <;> rcases le_total (f 0) (f 2) with b3 | b3 <;>
      constructor <;> apply le_antisymm <;> first | assumption | linarith [a1 b3] | linarith [a2 b1] | linarith [a3 b2] | linarith [a4 b1] | linarith [a5 b2] | linarith [a6 b3]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith [k1.1, k1.2]

theorem exists_third {i j : Fin 3} (hij : i ≠ j) : ∃ k, j ≠ k ∧ i ≠ k := by
  revert i j; decide

/-- **Equal products and weighted coefficients.** If the solid is not Rupert, then the three vectors have the same length, and the six coefficients outside the diagonal are equal. -/
theorem equal_of_not_isRupert (hli : LinearIndependent ℝ p) (ht : ∀ i j, i ≠ j → ⟪p i, p j⟫ = -t) (hW : ∀ l, W l = ‖p l‖ ^ 2 + t)
    (hq : ∀ i j l, i ≠ l → j ≠ l → q l i * W i = q l j * W j) (hR : ∀ l, R l = ∑ m, q l m - 1) (hR0 : ∀ l, 0 < R l)
    (hτ1 : τ ≤ 1) (h0 : ∀ l, 0 < q l l) (hd : ∀ l m, l ≠ m → q l l < q l m ∧ q m m < q l m ∧ q l m < 1) (hσ : ∀ l, (1 - σ) * R l ≤ 2 * q l l ∧ q l l ≤ σ * R l)
    (hτ : ∀ l m, l ≠ m → τ * R l ≤ q l m)
    (hs : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → W i ≠ W j → (σ * R k + |q k i - q k j|) * (q k i * W i + (1 - q k k) * W k) < R k * (q k i * W i - t * R k) ∧
      R k * (q k i * W i - t * R k) < (τ * R k - |q k i - q k j|) * (q k i * W i + (1 - q k k) * W k))
    (hN : ¬ IsRupert (points p q)) : (∀ i j, ‖p i‖ = ‖p j‖) ∧ ∃ x, ∀ i j, i ≠ j → q i j = x := by
  have hoff : ∀ l m, l ≠ m → 0 < q l m := fun l m h => (h0 l).trans (hd l m h).1
  have hWpos : ∀ l, 0 < W l := fun l => by
    obtain ⟨m, hm⟩ : ∃ m, l ≠ m := by revert l; decide
    obtain ⟨n, h1, h2⟩ := exists_third hm
    exact weight_pos (hli.injective.ne hm) (hW l) (hW m) (ht l m hm) (hoff n l h2.symm) (hoff n m h1.symm) (hq l m n h2 h1)
  have hWe : ∀ i j, W i = W j := fun i j => by
    by_contra hne
    have hij : i ≠ j := fun h => hne (by rw [h])
    obtain ⟨k, hjk, hik⟩ := exists_third hij
    obtain ⟨s1, s2⟩ := hs i j k hij hjk hik hne
    exact hN (isRupert_of_weighted_chord hij hjk hik hli ht hW (hq i j k hik hjk) (hWpos i) (hWpos k) hne hR hR0 hτ1 h0 (fun l m h => (hd l m h).1)
      ((hd k i hik.symm).1.trans (hd k i hik.symm).2.2) (fun l => (hσ l).1) (hσ k).2 hτ s1 s2)
  have hn : ∀ i j, ‖p i‖ = ‖p j‖ := fun i j => by
    have h1 := hWe i j
    rw [hW, hW] at h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith only [h1])
  have hrow : ∀ i j l, i ≠ l → j ≠ l → q l i = q l j := fun i j l h1 h2 => by
    have h3 := hq i j l h1 h2
    rw [hWe i j] at h3
    exact mul_right_cancel₀ (hWpos j).ne' h3
  have hrow' : ∀ l m, l ≠ m → q l m = q l (l + 1) := fun l m h => hrow m (l + 1) l h.symm (by clear h; revert l; decide)
  have key : ∀ i j, q i (i + 1) = q j (j + 1) := by
    refine eq_of_arrangements (f := fun l => q l (l + 1)) fun i j k hij hjk hik hki => ?_
    by_contra hlt
    simp only [← hrow' k i hik.symm, ← hrow' i j hij, not_le] at hki hlt
    rw [← hrow' j i hij.symm] at hlt
    refine hN (isRupert_of_edge_reflection hij hjk hik hli (hn i j) (by rw [ht i k hik, ht j k hjk]) (hoff i j hij) fun l => ?_)
    have e1 : q i k = q i j := hrow k j i hik.symm hij.symm
    have e2 : q j k = q j i := hrow k i j hjk.symm hij
    have b0 := hoff i j hij
    have b1 := (hd i j hij).2.2
    rcases eq_or_of_distinct hij hjk hik l with rfl | rfl | rfl
    · have b2 := (hd l j hij).1
      rw [e1]
      exact ⟨h0 l, b0, mul_lt_mul_of_pos_left (by linarith only [b2]) b0, mul_lt_mul_of_pos_right b2 (by linarith)⟩
    · have b2 := hoff l i hij.symm
      rw [e1, e2]
      exact ⟨b2, b2, mul_lt_mul'' hlt (by linarith) b2.le (by linarith), mul_lt_mul'' hlt (by linarith) b2.le (by linarith)⟩
    · have b2 := (hd i l hik).2.1
      have b3 := hoff l i hik.symm
      rw [e1] at b2 ⊢
      have b4 := (hd l i hik.symm).1
      exact ⟨b3, h0 l, (mul_lt_mul_of_pos_right b2 (by linarith)).trans_le (mul_le_mul_of_nonneg_left (by linarith) b0.le),
        (mul_le_mul_of_nonneg_right hki (by linarith)).trans_lt (mul_lt_mul_of_pos_left (by linarith only [b2]) b0)⟩
  exact ⟨hn, q 0 (0 + 1), fun i j h => (hrow' i j h).trans (key i 0)⟩

/-- The two inequalities for the direction of the view in the box, for `y`, `B`, where `B` is the smaller weight. -/
theorem slope_box {x y z A B C t R : ℝ} (hx : 77 / 100 ≤ x) (hxy : x ≤ y) (hy : y ≤ 81 / 100) (hz : 1 / 4 ≤ z) (hz' : z ≤ 31 / 100) (hR : R = x + y + z - 1)
    (hB : 0 < B) (hAB : x * A = y * B) (c1 : 77 * C ≤ 81 * B) (c2 : 77 * A ≤ 81 * C) (ht : |t| ≤ B / 20) :
    (3 / 7 * R + (y - x)) * (y * B + (1 - z) * C) < R * (y * B - t * R) ∧ R * (y * B - t * R) < (4 / 5 * R - (y - x)) * (y * B + (1 - z) * C) := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have hR1 : 79 / 100 ≤ R := by linarith only [hx, hxy, hz, hR]
  have hR2 : R ≤ 93 / 100 := by linarith only [hxy, hy, hz', hR]
  have hBA : B ≤ A := by
    by_contra h
    linarith only [hAB, mul_lt_mul_of_pos_left (not_le.1 h) (show 0 < x by linarith only [hx]), mul_le_mul_of_nonneg_right hxy hB.le]
  constructor
  · have u1 : (1 - z) * C ≤ (1 - z) * (81 / 77 * B) := mul_le_mul_of_nonneg_left (by linarith only [c1]) (by linarith only [hz'])
    have u2 : t * R ≤ B / 20 * R := mul_le_mul_of_nonneg_right t2 (by linarith only [hx, hxy, hz, hR])
    have u3 : (3 / 7 * R + (y - x)) * (y + (1 - z) * (81 / 77)) < R * (y - R / 20) := by
      subst hR
      nlinarith only [hx, hxy, hy, hz, mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hz), mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hxy),
        mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hxy)]
    calc _ ≤ (3 / 7 * R + (y - x)) * (y * B + (1 - z) * (81 / 77 * B)) := mul_le_mul_of_nonneg_left (by linarith only [u1]) (by linarith)
      _ = ((3 / 7 * R + (y - x)) * (y + (1 - z) * (81 / 77))) * B := by ring
      _ < (R * (y - R / 20)) * B := mul_lt_mul_of_pos_right u3 hB
      _ = R * (y * B - B / 20 * R) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [u2]) (by linarith only [hx, hxy, hz, hR])
  · have u1 : (1 - z) * (77 / 81 * B) ≤ (1 - z) * C := mul_le_mul_of_nonneg_left (by linarith only [c2, hBA]) (by linarith only [hz'])
    have u2 : -(B / 20) * R ≤ t * R := mul_le_mul_of_nonneg_right t1 (by linarith only [hx, hxy, hz, hR])
    have u3 : R * (y + R / 20) < (4 / 5 * R - (y - x)) * (y + (1 - z) * (77 / 81)) := by
      have v1 : (71 / 50 : ℝ) ≤ y + (1 - z) * (77 / 81) := by linarith only [hx, hxy, hz']
      have v2 : R * (y + R / 20) ≤ R * (857 / 1000) := mul_le_mul_of_nonneg_left (by linarith only [hxy, hy, hz', hR])
        (by linarith only [hx, hxy, hz, hR])
      linarith only [hx, hy, hz, hR, v2, mul_le_mul_of_nonneg_left v1 (show 0 ≤ 4 / 5 * R - (y - x) by linarith only [hx, hy, hz, hR])]
    calc _ ≤ R * (y * B + B / 20 * R) := mul_le_mul_of_nonneg_left (by linarith only [u2]) (by linarith only [hx, hxy, hz, hR])
      _ = (R * (y + R / 20)) * B := by ring
      _ < ((4 / 5 * R - (y - x)) * (y + (1 - z) * (77 / 81))) * B := mul_lt_mul_of_pos_right u3 hB
      _ = (4 / 5 * R - (y - x)) * (y * B + (1 - z) * (77 / 81 * B)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [u1]) (by linarith only [hx, hy, hz, hR])

/-- **A box around the family of the Septopert.** -/
theorem equal_of_not_isRupert_of_box (hli : LinearIndependent ℝ p) (ht : ∀ i j, i ≠ j → ⟪p i, p j⟫ = -t) (hW : ∀ l, W l = ‖p l‖ ^ 2 + t)
    (hq : ∀ i j l, i ≠ l → j ≠ l → q l i * W i = q l j * W j) (hd : ∀ l, 1 / 4 ≤ q l l ∧ q l l ≤ 31 / 100) (ho : ∀ l m, l ≠ m → 77 / 100 ≤ q l m ∧ q l m ≤ 81 / 100)
    (htW : ∀ l, |t| ≤ W l / 20) (hN : ¬ IsRupert (points p q)) : (∀ i j, ‖p i‖ = ‖p j‖) ∧ ∃ x, ∀ i j, i ≠ j → q i j = x := by
  have hrow : ∀ l, ∃ o₁ o₂, ∑ m, q l m = q l l + o₁ + o₂ ∧ 77 / 100 ≤ o₁ ∧ o₁ ≤ 81 / 100 ∧ 77 / 100 ≤ o₂ ∧ o₂ ≤ 81 / 100 := fun l => by
    obtain ⟨m, hm⟩ : ∃ m, l ≠ m := by revert l; decide
    obtain ⟨n, h1, h2⟩ := exists_third hm
    exact ⟨_, _, sum_distinct hm h1 h2 _, (ho l m hm).1, (ho l m hm).2, (ho l n h2).1, (ho l n h2).2⟩
  have hW0 : ∀ l, 0 ≤ W l := fun l => by linarith only [abs_nonneg t, htW l]
  have hWpos : ∀ l, 0 < W l := fun l => by
    obtain ⟨m, hm⟩ : ∃ m, l ≠ m := by revert l; decide
    obtain ⟨n, h1, h2⟩ := exists_third hm
    exact weight_pos (hli.injective.ne hm) (hW l) (hW m) (ht l m hm) (by linarith only [(ho n l h2.symm).1])
      (by linarith [(ho n m h1.symm).1]) (hq l m n h2 h1)
  have hrat : ∀ l m, l ≠ m → 77 * W l ≤ 81 * W m := fun l m hm => by
    obtain ⟨n, h1, h2⟩ := exists_third hm
    have h3 := hq l m n h2 h1
    linarith only [h3, mul_le_mul_of_nonneg_right (ho n l h2.symm).1 (hW0 l), mul_le_mul_of_nonneg_right (ho n m h1.symm).2 (hW0 m)]
  refine equal_of_not_isRupert (R := fun l => ∑ m, q l m - 1) (σ := 3 / 7) (τ := 4 / 5) hli ht hW hq (fun _ => rfl) (fun l => ?_)
    (by norm_num) (fun l => by linarith only [(hd l).1])
    (fun l m h => ⟨by linarith [(hd l).2, (ho l m h).1], by linarith [(hd m).2, (ho l m h).1], by linarith [(ho l m h).2]⟩) (fun l => ?_) (fun l m h => ?_) (fun i j k hij hjk hik _ => ?_) hN
  · obtain ⟨o₁, o₂, e, h1, h2, h3, h4⟩ := hrow l
    linarith only [e, h1, h3, (hd l).1]
  · obtain ⟨o₁, o₂, e, h1, h2, h3, h4⟩ := hrow l
    simp only [e]
    constructor <;> linarith [(hd l).1, (hd l).2]
  · obtain ⟨o₁, o₂, e, h1, h2, h3, h4⟩ := hrow l
    simp only [e]
    linarith [(hd l).2, (ho l m h).1]
  · have hR := sum_distinct hij hjk hik (q k)
    have e1 := hq i j k hik hjk
    simp only [hR]
    rcases le_total (q k i) (q k j) with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), e1]
      exact slope_box (ho k i hik.symm).1 h (ho k j hjk.symm).2 (hd k).1 (hd k).2 rfl (hWpos j) e1 (hrat k j hjk.symm) (hrat i k hik) (htW j)
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact slope_box (ho k j hjk.symm).1 h (ho k i hik.symm).2 (hd k).1 (hd k).2 (by ring) (hWpos i) e1.symm (hrat k i hik.symm) (hrat j k hjk) (htW i)

/-- The case of parallel planes: The solid is symmetric. -/
theorem symmetric_of_equal (hs : ∀ i j, ∑ m, q i m = ∑ m, q j m) (h : ∃ x, ∀ i j, i ≠ j → q i j = x) : ∃ x z, ∀ i j, q i j = if i = j then z else x := by
  obtain ⟨x, hx⟩ := h
  have h1 := hs 0 1
  have h2 := hs 0 2
  simp only [Fin.sum_univ_three, hx 0 1 (by decide), hx 0 2 (by decide), hx 1 0 (by decide), hx 1 2 (by decide), hx 2 0 (by decide), hx 2 1 (by decide)] at h1 h2
  refine ⟨x, q 0 0, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  · rw [ite_eq_right hij, hx i j hij]

end Weighted

/-! ## Small errors -/

theorem abs_mul_le_of {e c δ K : ℝ} (he : |e| ≤ δ) (hc : |c| ≤ K) : |e * c| ≤ δ * K := by
  rw [abs_mul]; exact mul_le_mul he hc (abs_nonneg _) ((abs_nonneg _).trans he)

/-- Bounds for a product. -/
theorem prod_bounds {u v K L : ℝ} (h1 : 0 ≤ u) (h2 : u ≤ K) (h3 : 0 ≤ v) (h4 : v ≤ L) : 0 ≤ u * v ∧ u * v ≤ K * L :=
  ⟨mul_nonneg h1 h3, mul_le_mul h2 h4 h3 (h1.trans h2)⟩

/-- A linear function with different signs at the ends. -/
theorem exists_root {α β s₀ s₁ : ℝ} (h01 : s₀ < s₁) (h : 0 < α + β * s₀ ∧ α + β * s₁ < 0 ∨ α + β * s₀ < 0 ∧ 0 < α + β * s₁) : ∃ s, s₀ < s ∧ s < s₁ ∧ α + β * s = 0 := by
  have hβ : β ≠ 0 := by rintro rfl; rcases h with h | h <;> linarith
  have hs : α + β * (-α / β) = 0 := by field_simp; ring
  refine ⟨-α / β, ?_, ?_, hs⟩ <;> by_contra h' <;> rw [not_lt] at h' <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · nlinarith only [h01, hs, h', h1, h2]
  · nlinarith only [h01, hs, h', h1, h2]
  · nlinarith only [h01, hs, h', h1, h2]
  · nlinarith only [h01, hs, h', h1, h2]

/-- The part of the products of the view with `H` and `F` that comes from the errors. -/
theorem error_bounds {x y z e₁ e₂ e₃ U V S : ℝ} (hx : 31 / 40 ≤ x ∧ x ≤ 4 / 5) (hy : 31 / 40 ≤ y ∧ y ≤ 4 / 5) (hz : 53 / 200 ≤ z ∧ z ≤ 3 / 10)
    (h1 : |e₁| ≤ 1 / 10000) (h2 : |e₂| ≤ 1 / 10000) (h3 : |e₃| ≤ 1 / 10000) (hU : 0 ≤ U ∧ U ≤ 13 / 50) (hV : 0 ≤ V ∧ V ≤ 13 / 50) (hS : 0 ≤ S ∧ S ≤ 27 / 50) :
    |e₁ * (U * y + V * x) + e₂ * (U * (z - 1) + S * x) + e₃ * (V * (z - 1) + S * y)| ≤ 3 / 20000 ∧
      |e₁ * (U * (-1 / 2) + V * (-1 / 2)) + e₂ * (U * 1 + S * (-1 / 2)) + e₃ * (V * 1 + S * (-1 / 2))| ≤ 3 / 20000 := by
  obtain ⟨U1, U2⟩ := hU
  obtain ⟨V1, V2⟩ := hV
  obtain ⟨S1, S2⟩ := hS
  have m1 := prod_bounds U1 U2 (by linarith only [hy] : 0 ≤ y) hy.2
  have m2 := prod_bounds V1 V2 (by linarith only [hx] : 0 ≤ x) hx.2
  have m3 := prod_bounds U1 U2 (by linarith only [hz] : 0 ≤ 1 - z) (by linarith only [hz] : 1 - z ≤ 147 / 200)
  have m4 := prod_bounds V1 V2 (by linarith only [hz] : 0 ≤ 1 - z) (by linarith only [hz] : 1 - z ≤ 147 / 200)
  have m5 := prod_bounds S1 S2 (by linarith only [hx] : 0 ≤ x) hx.2
  have m6 := prod_bounds S1 S2 (by linarith only [hy] : 0 ≤ y) hy.2
  have a1 := abs_le.1 (abs_mul_le_of (c := U * y + V * x) (K := 1 / 2) h1 (abs_le.2 ⟨by linarith only [m1.1, m2.1],
    by linarith only [m1.2, m2.2]⟩))
  have a2 := abs_le.1 (abs_mul_le_of (c := U * (z - 1) + S * x) (K := 1 / 2) h2 (abs_le.2 ⟨by linarith only [m3.2, m5.1],
    by linarith only [m3.1, m5.2]⟩))
  have a3 := abs_le.1 (abs_mul_le_of (c := V * (z - 1) + S * y) (K := 1 / 2) h3 (abs_le.2 ⟨by linarith only [m4.2, m6.1],
    by linarith only [m4.1, m6.2]⟩))
  have b1 := abs_le.1 (abs_mul_le_of (c := U * (-1 / 2) + V * (-1 / 2)) (K := 1 / 2) h1 (abs_le.2 ⟨by linarith only [U2, V2],
    by linarith only [U1, V1]⟩))
  have b2 := abs_le.1 (abs_mul_le_of (c := U * 1 + S * (-1 / 2)) (K := 1 / 2) h2 (abs_le.2 ⟨by linarith only [U1, S2],
    by linarith only [U2, S1]⟩))
  have b3 := abs_le.1 (abs_mul_le_of (c := V * 1 + S * (-1 / 2)) (K := 1 / 2) h3 (abs_le.2 ⟨by linarith only [V1, S2],
    by linarith only [V2, S1]⟩))
  exact ⟨abs_le.2 ⟨by linarith only [a1, a2, a3], by linarith only [a1, a2, a3]⟩, abs_le.2 ⟨by linarith only [b1, b2, b3],
    by linarith only [b1, b2, b3]⟩⟩

/-- A product between two multiples of the first factor. -/
theorem mul_between {u c K L : ℝ} (hu : 0 ≤ u) (h1 : K ≤ c) (h2 : c ≤ L) : u * K ≤ u * c ∧ u * c ≤ u * L :=
  ⟨mul_le_mul_of_nonneg_left h1 hu, mul_le_mul_of_nonneg_left h2 hu⟩

/-- Bounds for the products of the view with `H` and `F`, without the errors. -/
theorem main_bounds {x y z A B C t R U V S : ℝ} (hx : 31 / 40 ≤ x ∧ x ≤ 4 / 5) (hy : 31 / 40 ≤ y ∧ y ≤ 4 / 5) (hz : 53 / 200 ≤ z ∧ z ≤ 3 / 10) (hR : 0 ≤ R ∧ R ≤ 9 / 10)
    (hA : 99 / 100 ≤ A ∧ A ≤ 101 / 100) (hB : 99 / 100 ≤ B ∧ B ≤ 101 / 100) (hC : 99 / 100 ≤ C ∧ C ≤ 101 / 100) (ht : 0 ≤ t ∧ t ≤ 7 / 200) (hU : 0 ≤ U) (hV : 0 ≤ V) (hS : 0 ≤ S) :
    (76725 / 100000 * (U + V) - 74235 / 100000 * S - 63 / 2000 * R ≤ U * x * A + V * y * B + S * (z - 1) * C - t * (R * R) ∧
      U * x * A + V * y * B + S * (z - 1) * C - t * (R * R) ≤ 808 / 1000 * (U + V) - 693 / 1000 * S) ∧
    99 / 100 * S - 101 / 200 * (U + V) ≤ U * (-1 / 2) * A + V * (-1 / 2) * B + S * 1 * C ∧ U * (-1 / 2) * A + V * (-1 / 2) * B + S * 1 * C ≤ 101 / 100 * S - 99 / 200 * (U + V) := by
  have xA1 : 76725 / 100000 ≤ x * A := by linarith only [mul_le_mul hx.1 hA.1 (by norm_num) (by linarith only [hx] : 0 ≤ x)]
  have xA2 : x * A ≤ 808 / 1000 := by linarith only [mul_le_mul hx.2 hA.2 (by linarith only [hA]) (by norm_num)]
  have yB1 : 76725 / 100000 ≤ y * B := by linarith only [mul_le_mul hy.1 hB.1 (by norm_num) (by linarith only [hy] : 0 ≤ y)]
  have yB2 : y * B ≤ 808 / 1000 := by linarith only [mul_le_mul hy.2 hB.2 (by linarith only [hB]) (by norm_num)]
  have zC1 : 693 / 1000 ≤ (1 - z) * C := by
    linarith only [mul_le_mul (by linarith only [hz] : 7 / 10 ≤ 1 - z) hC.1 (by norm_num) (by linarith only [hz])]
  have zC2 : (1 - z) * C ≤ 74235 / 100000 := by
    linarith [mul_le_mul (by linarith only [hz] : 1 - z ≤ 147 / 200) hC.2 (by linarith only [hC]) (by norm_num)]
  have tR1 : 0 ≤ t * (R * R) := mul_nonneg ht.1 (mul_self_nonneg R)
  have tR2 : t * (R * R) ≤ 7 / 200 * (R * (9 / 10)) := mul_le_mul ht.2 (mul_le_mul_of_nonneg_left hR.2 hR.1) (mul_self_nonneg R) (by norm_num)
  have c1 := mul_between hU xA1 xA2
  have c2 := mul_between hV yB1 yB2
  have c3 := mul_between hS zC1 zC2
  have d1 := mul_between hU hA.1 hA.2
  have d2 := mul_between hV hB.1 hB.2
  have d3 := mul_between hS hC.1 hC.2
  have e1 : U * x * A = U * (x * A) := by ring
  have e2 : V * y * B = V * (y * B) := by ring
  have e3 : S * (z - 1) * C = -(S * ((1 - z) * C)) := by ring
  have e4 : U * (-1 / 2) * A = -(U * A) / 2 := by ring
  have e5 : V * (-1 / 2) * B = -(V * B) / 2 := by ring
  rw [e1, e2, e3, e4, e5, mul_one]
  refine ⟨⟨by linarith only [tR2, c1, c2, c3], by linarith only [tR1, c1, c2, c3]⟩, by linarith only [d1, d2, d3],
    by linarith only [d1, d2, d3]⟩

/-- Bounds for the products of the view with `H` and `F`, for the view with `S = s R`, where `s` is `23 / 50` or `3 / 5`. -/
theorem end_bounds {x y z A B C t R e₁ e₂ e₃ U V S : ℝ} (hx : 31 / 40 ≤ x ∧ x ≤ 4 / 5) (hy : 31 / 40 ≤ y ∧ y ≤ 4 / 5) (hz : 53 / 200 ≤ z ∧ z ≤ 3 / 10) (hR : R = x + y + z - 1)
    (hA : 99 / 100 ≤ A ∧ A ≤ 101 / 100) (hB : 99 / 100 ≤ B ∧ B ≤ 101 / 100) (hC : 99 / 100 ≤ C ∧ C ≤ 101 / 100) (ht : 0 ≤ t ∧ t ≤ 7 / 200)
    (h1 : |e₁| ≤ 1 / 10000) (h2 : |e₂| ≤ 1 / 10000) (h3 : |e₃| ≤ 1 / 10000) (hU : U = (R - S + x - y) / 2) (hV : V = (R - S - x + y) / 2) :
    (S = 23 / 50 * R → 1 / 32 * R < U * x * A + V * y * B + S * (z - 1) * C + e₁ * (U * y + V * x) + e₂ * (U * (z - 1) + S * x) + e₃ * (V * (z - 1) + S * y) - t * (R * R) ∧
      |U * (-1 / 2) * A + V * (-1 / 2) * B + S * 1 * C + e₁ * (U * (-1 / 2) + V * (-1 / 2)) + e₂ * (U * 1 + S * (-1 / 2)) + e₃ * (V * 1 + S * (-1 / 2)) - t * (R * 0)| ≤ 1 / 5 * R) ∧
    (S = 3 / 5 * R → U * x * A + V * y * B + S * (z - 1) * C + e₁ * (U * y + V * x) + e₂ * (U * (z - 1) + S * x) + e₃ * (V * (z - 1) + S * y) - t * (R * R) < -(1 / 12) * R ∧
      |U * (-1 / 2) * A + V * (-1 / 2) * B + S * 1 * C + e₁ * (U * (-1 / 2) + V * (-1 / 2)) + e₂ * (U * 1 + S * (-1 / 2)) + e₃ * (V * 1 + S * (-1 / 2)) - t * (R * 0)| ≤ 41 / 100 * R) := by
  have R1 : 163 / 200 ≤ R := by linarith only [hx, hy, hz, hR]
  have R2 : R ≤ 9 / 10 := by linarith only [hx, hy, hz, hR]
  constructor <;> intro hS
  · have hUV : U + V = 27 / 50 * R := by linarith only [hU, hV, hS]
    have U1 : 0 ≤ U ∧ U ≤ 13 / 50 := ⟨by linarith only [hx, hy, hz, hR, hU, hS], by linarith only [hx, hy, hz, hR, hU, hS]⟩
    have V1 : 0 ≤ V ∧ V ≤ 13 / 50 := ⟨by linarith only [hx, hy, hz, hR, hV, hS], by linarith only [hx, hy, hz, hR, hV, hS]⟩
    have S1 : 0 ≤ S ∧ S ≤ 27 / 50 := ⟨by linarith only [hx, hy, hz, hR, hS], by linarith only [hx, hy, hz, hR, hS]⟩
    obtain ⟨E1, E2⟩ := error_bounds hx hy hz h1 h2 h3 U1 V1 S1
    obtain ⟨⟨M1, M2⟩, M3, M4⟩ := main_bounds hx hy hz ⟨by linarith only [hx, hy, hz, hR], R2⟩ hA hB hC ht U1.1 V1.1 S1.1
    have E1' := abs_le.1 E1
    have E2' := abs_le.1 E2
    rw [hUV] at M1 M2 M3 M4
    exact ⟨by linarith only [hx, hy, hz, hR, hS, M1, E1'], abs_le.2 ⟨by linarith only [hx, hy, hz, hR, hS, M3, E2'],
      by linarith only [hx, hy, hz, hR, hS, M4, E2']⟩⟩
  · have hUV : U + V = 2 / 5 * R := by linarith only [hU, hV, hS]
    have U1 : 0 ≤ U ∧ U ≤ 13 / 50 := ⟨by linarith only [hx, hy, hz, hR, hU, hS], by linarith only [hx, hy, hz, hR, hU, hS]⟩
    have V1 : 0 ≤ V ∧ V ≤ 13 / 50 := ⟨by linarith only [hx, hy, hz, hR, hV, hS], by linarith only [hx, hy, hz, hR, hV, hS]⟩
    have S1 : 0 ≤ S ∧ S ≤ 27 / 50 := ⟨by linarith only [hx, hy, hz, hR, hS], by linarith only [hx, hy, hz, hR, hS]⟩
    obtain ⟨E1, E2⟩ := error_bounds hx hy hz h1 h2 h3 U1 V1 S1
    obtain ⟨⟨M1, M2⟩, M3, M4⟩ := main_bounds hx hy hz ⟨by linarith only [hx, hy, hz, hR], R2⟩ hA hB hC ht U1.1 V1.1 S1.1
    have E1' := abs_le.1 E1
    have E2' := abs_le.1 E2
    rw [hUV] at M1 M2 M3 M4
    exact ⟨by linarith only [hx, hy, hz, hR, hS, M2, E1'], abs_le.2 ⟨by linarith only [hx, hy, hz, hR, hS, M3, E2'],
      by linarith only [hx, hy, hz, hR, hS, M4, E2']⟩⟩

/-- The sign of `h P - f Q` is the sign of `h P`, if `Q` is small. -/
theorem sign_of_bounds {h f P Q R α β : ℝ} (hR : 0 < R) (hf : |f| ≤ β * R) (hQ : |Q| ≤ |P| / 10) (hαβ : β / 10 ≤ α) (hP : P ≠ 0) :
    (α * R < h → 0 < P * (h * P - f * Q)) ∧ (h < -α * R → P * (h * P - f * Q) < 0) := by
  have hP2 : 0 < P * P := mul_self_pos.2 hP
  have e1 : |f * Q| ≤ β * R * (|P| / 10) := abs_mul_le_of hf hQ
  have e2 : |P * (f * Q)| ≤ α * R * (P * P) := by
    rw [abs_mul, ← abs_mul_abs_self P]
    have := mul_le_mul_of_nonneg_left e1 (abs_nonneg P)
    have h4 := mul_le_mul_of_nonneg_right hαβ (mul_nonneg hR.le (mul_self_nonneg |P|))
    linarith only [this, h4]
  obtain ⟨e3, e4⟩ := abs_le.1 e2
  constructor
  · intro h1
    have := mul_lt_mul_of_pos_right h1 hP2
    linarith only [e4, this]
  · intro h1
    have := mul_lt_mul_of_pos_right h1 hP2
    linarith only [e3, this]

section Near

variable {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {W : Fin 3 → ℝ} {t : ℝ} {i j k : Fin 3}

/-- **The passage with small errors.** The chord from `p i` to `p j` is not perpendicular to `F`, and nearly perpendicular to `H`. -/
theorem isRupert_of_nearly_weighted (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hli : LinearIndependent ℝ p) (hW : ∀ l, W l = ‖p l‖ ^ 2 + t) (hW1 : ∀ l, 99 / 100 ≤ W l ∧ W l ≤ 101 / 100)
    (ht : 0 ≤ t ∧ t ≤ 7 / 200) (hE : ∀ l m, l ≠ m → |⟪p l, p m⟫ + t| ≤ 1 / 10000) (hd : ∀ l, 53 / 200 ≤ q l l ∧ q l l ≤ 3 / 10) (ho : ∀ l m, l ≠ m → 31 / 40 ≤ q l m ∧ q l m ≤ 4 / 5)
    {F H : ℝ³} (hF : F = p k - (1 / 2 : ℝ) • (p i + p j)) (hH : H = ∑ m, q k m • p m - p k) (hP : ⟪p i - p j, F⟫ ≠ 0) (hQ : |⟪p i - p j, H⟫| ≤ |⟪p i - p j, F⟫| / 10) :
    IsRupert (points p q) := by
  have hF' : F = (-1 / 2 : ℝ) • p i + (-1 / 2 : ℝ) • p j + (1 : ℝ) • p k := by rw [hF]; module
  have hH' : H = q k i • p i + q k j • p j + (q k k - 1) • p k := by rw [hH, sum_distinct hij hjk hik]; module
  obtain ⟨R, hR⟩ : ∃ R : Fin 3 → ℝ, ∀ l, R l = ∑ m, q l m - 1 := ⟨_, fun _ => rfl⟩
  have hrow : ∀ l, ∃ o₁ o₂, R l = q l l + o₁ + o₂ - 1 ∧ 31 / 40 ≤ o₁ ∧ o₁ ≤ 4 / 5 ∧ 31 / 40 ≤ o₂ ∧ o₂ ≤ 4 / 5 := fun l => by
    obtain ⟨m, hm⟩ : ∃ m, l ≠ m := by revert l; decide
    obtain ⟨n, h1, h2⟩ := exists_third hm
    exact ⟨_, _, by rw [hR, sum_distinct hm h1 h2], (ho l m hm).1, (ho l m hm).2, (ho l n h2).1, (ho l n h2).2⟩
  have hRk : R k = q k i + q k j + q k k - 1 := by rw [hR, sum_distinct hij hjk hik]
  have R1 : 163 / 200 ≤ R k := by linarith only [hRk, (ho k i hik.symm).1, (ho k j hjk.symm).1, (hd k).1]
  let u : ℝ → ℝ³ := fun S => ((R k - S + q k i - q k j) / 2) • p i + ((R k - S - q k i + q k j) / 2) • p j + S • p k
  have g := gram (hW i) (hW j) (hW k) (e₁ := ⟪p i, p j⟫ + t) (e₂ := ⟪p i, p k⟫ + t) (e₃ := ⟪p j, p k⟫ + t) (by ring) (by ring) (by ring)
  have B := fun S => end_bounds (ho k i hik.symm) (ho k j hjk.symm) (hd k) hRk (hW1 i) (hW1 j) (hW1 k) ht (hE i j hij) (hE i k hik) (hE j k hjk) (S := S) rfl rfl
  have gH : ∀ S, ⟪u S, H⟫ =
      (R k - S + q k i - q k j) / 2 * q k i * W i + (R k - S - q k i + q k j) / 2 * q k j * W j + S * (q k k - 1) * W k +
      (⟪p i, p j⟫ + t) * ((R k - S + q k i - q k j) / 2 * q k j + (R k - S - q k i + q k j) / 2 * q k i) + (⟪p i, p k⟫ + t) * ((R k - S + q k i - q k j) / 2 * (q k k - 1) + S * q k i) +
      (⟪p j, p k⟫ + t) * ((R k - S - q k i + q k j) / 2 * (q k k - 1) + S * q k j) - t * (R k * R k) := fun S => by
    rw [hH']; refine (g _ _ _ _ _ _).trans ?_; rw [show q k i + q k j + (q k k - 1) = R k by rw [hRk]; ring]; ring
  have gF : ∀ S, ⟪u S, F⟫ =
      (R k - S + q k i - q k j) / 2 * (-1 / 2) * W i + (R k - S - q k i + q k j) / 2 * (-1 / 2) * W j + S * 1 * W k +
      (⟪p i, p j⟫ + t) * ((R k - S + q k i - q k j) / 2 * (-1 / 2) + (R k - S - q k i + q k j) / 2 * (-1 / 2)) + (⟪p i, p k⟫ + t) * ((R k - S + q k i - q k j) / 2 * 1 + S * (-1 / 2)) +
      (⟪p j, p k⟫ + t) * ((R k - S - q k i + q k j) / 2 * 1 + S * (-1 / 2)) - t * (R k * 0) := fun S => by
    rw [hF']; refine (g _ _ _ _ _ _).trans ?_; ring
  obtain ⟨b1, b2⟩ := (B (23 / 50 * R k)).1 rfl
  obtain ⟨b3, b4⟩ := (B (3 / 5 * R k)).2 rfl
  rw [← gH] at b1 b3
  rw [← gF] at b2 b4
  set P := ⟪p i - p j, F⟫ with hPd
  set Q := ⟪p i - p j, H⟫ with hQd
  have s1 := (sign_of_bounds (α := 1 / 32) (by linarith only [R1]) b2 hQ (by norm_num) hP).1 b1
  have s2 := (sign_of_bounds (α := 1 / 12) (by linarith only [R1]) b4 hQ (by norm_num) hP).2 b3
  -- the condition is linear in `S`
  obtain ⟨α, β, hαβ⟩ : ∃ α β, ∀ S, P * (⟪u S, H⟫ * P - ⟪u S, F⟫ * Q) = α + β * S := by
    let v : ℝ³ := (-1 / 2 : ℝ) • p i + (-1 / 2 : ℝ) • p j + (1 : ℝ) • p k
    have hv : ∀ S, u S = u 0 + S • v := fun S => by simp only [u, v]; module
    have hl : ∀ S X, ⟪u S, X⟫ = ⟪u 0, X⟫ + S * ⟪v, X⟫ := fun S X => by rw [hv S, inner_add_left, real_inner_smul_left]
    refine ⟨P * (⟪u 0, H⟫ * P - ⟪u 0, F⟫ * Q), P * (⟪v, H⟫ * P - ⟪v, F⟫ * Q), fun S => ?_⟩
    rw [hl S H, hl S F]; ring
  rw [hαβ] at s1 s2
  obtain ⟨S, S1, S2, hS⟩ := exists_root (by linarith only [R1]) (.inl ⟨s1, s2⟩)
  rw [← hαβ] at hS
  have hS' := (mul_eq_zero.1 hS).resolve_left hP
  have hxy : |q k i - q k j| ≤ 1 / 40 := abs_le.2 ⟨by linarith only [(ho k i hik.symm).1, (ho k j hjk.symm).2],
    by linarith only [(ho k i hik.symm).2, (ho k j hjk.symm).1]⟩
  refine isRupert_of_slope hij hjk hik hli hR (fun l => ?_) (σ := 21 / 50) (τ := 4 / 5) (by norm_num)
    (fun l m h => by linarith only [(hd l).2, (ho l m h).1]) (fun l => ?_) ?_ (fun l m h => ?_)
    (by linarith only [S1, S2]) (by linarith only [R1, S1, S2, hxy]) (by linarith only [R1, S1, S2, hxy]) hF' hH' (S := S) rfl (.inl hP)
      (by linarith only [hS'])
  · obtain ⟨o₁, o₂, e, h1, h2, h3, h4⟩ := hrow l
    linarith only [e, h1, h3, (hd l).1]
  · obtain ⟨o₁, o₂, e, h1, h2, h3, h4⟩ := hrow l
    linarith only [e, h2, h4, (hd l).1]
  · linarith only [R1, S1, S2, (hd k).2]
  · obtain ⟨o₁, o₂, e, h1, h2, h3, h4⟩ := hrow l
    linarith only [e, h2, h4, (hd l).2, (ho l m h).1]

/-- **Different lengths and small errors.** All errors are at most `e / 10000`, and two of the weights differ by at least `e / 125`. -/
theorem isRupert_of_different_weights (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hli : LinearIndependent ℝ p) (hW : ∀ l, W l = ‖p l‖ ^ 2 + t) (hW1 : ∀ l, 99 / 100 ≤ W l ∧ W l ≤ 101 / 100)
    (ht : 0 ≤ t ∧ t ≤ 7 / 200) (hd : ∀ l, 53 / 200 ≤ q l l ∧ q l l ≤ 3 / 10) (ho : ∀ l m, l ≠ m → 31 / 40 ≤ q l m ∧ q l m ≤ 4 / 5) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hE : ∀ l m, l ≠ m → |⟪p l, p m⟫ + t| ≤ e / 10000) (hq : |q k i * W i - q k j * W j| ≤ e / 10000) (hne : e / 125 ≤ |W i - W j|) : IsRupert (points p q) := by
  have g := gram (hW i) (hW j) (hW k) (e₁ := ⟪p i, p j⟫ + t) (e₂ := ⟪p i, p k⟫ + t) (e₃ := ⟪p j, p k⟫ + t) (by ring) (by ring) (by ring)
  have g1 : ⟪p i - p j, p k - (1 / 2 : ℝ) • (p i + p j)⟫ = -(W i - W j) / 2 + (⟪p i, p k⟫ + t) - (⟪p j, p k⟫ + t) := by
    rw [sub_eq_basis _ _ (p k), show p k - (1 / 2 : ℝ) • (p i + p j) = (-1 / 2 : ℝ) • p i + (-1 / 2 : ℝ) • p j + (1 : ℝ) • p k by module, g]; ring
  have g2 : ⟪p i - p j, ∑ m, q k m • p m - p k⟫ = q k i * W i - q k j * W j + (⟪p i, p j⟫ + t) * (q k j - q k i) + ((⟪p i, p k⟫ + t) - (⟪p j, p k⟫ + t)) * (q k k - 1) := by
    rw [sub_eq_basis _ _ (p k), sum_distinct hij hjk hik, show q k i • p i + q k j • p j + q k k • p k - p k = q k i • p i + q k j • p j + (q k k - 1) • p k by module, g]; ring
  have a1 := abs_le.1 (hE i k hik)
  have a2 := abs_le.1 (hE j k hjk)
  have a3 : |(⟪p i, p k⟫ + t) - (⟪p j, p k⟫ + t)| ≤ e / 5000 := abs_le.2 ⟨by linarith only [a1, a2], by linarith only [a1, a2]⟩
  have a4 := abs_le.1 (abs_mul_le_of (c := q k j - q k i) (K := 1) (hE i j hij)
    (abs_le.2 ⟨by linarith only [(ho k j hjk.symm).1, (ho k i hik.symm).2], by linarith only [(ho k j hjk.symm).2, (ho k i hik.symm).1]⟩))
  have a5 := abs_le.1 (abs_mul_le_of (c := q k k - 1) (K := 3 / 4) a3 (abs_le.2 ⟨by linarith only [(hd k).1],
    by linarith only [(hd k).2]⟩))
  have a6 := abs_le.1 hq
  have b1 : e * (19 / 5000) ≤ |⟪p i - p j, p k - (1 / 2 : ℝ) • (p i + p j)⟫| := by
    rw [g1]
    rcases le_abs.1 hne with h | h
    · exact le_abs.2 (.inr (by linarith only [a1, a2, h]))
    · exact le_abs.2 (.inl (by linarith only [a1, a2, h]))
  refine isRupert_of_nearly_weighted hij hjk hik hli hW hW1 ht (fun l m h => (hE l m h).trans (by linarith only [he1])) hd ho rfl rfl ?_ ?_
  · exact abs_pos.1 (lt_of_lt_of_le (by positivity) b1)
  · refine le_trans ?_ (div_le_div_of_nonneg_right b1 (by norm_num))
    rw [g2]
    exact abs_le.2 ⟨by linarith only [he, a4, a5, a6], by linarith only [he, a4, a5, a6]⟩

end Near

/-! ## Examples with all hypotheses -/

theorem example_linearIndependent' {s : Fin 3 → ℝ} (hs : ∀ i, s i ≠ 0) : LinearIndependent ℝ fun i : Fin 3 => s i • (EuclideanSpace.single i 1 : ℝ³) := by
  exact DistortedTriangle.example_linearIndependent.units_smul fun i => Units.mk0 (s i) (hs i)

/-- The three vectors are perpendicular and have the lengths `1`, `101/100`, `1`. The planes of the two triangles are not parallel. -/
theorem example_weighted : IsRupert (points (fun i => (![1, 101 / 100, 1] : Fin 3 → ℝ) i • EuclideanSpace.single i 1) ![![3 / 10, 8000 / 10201, 8 / 10], ![8 / 10, 28 / 100, 8 / 10], ![8 / 10, 8000 / 10201, 29 / 100]]) := by
  by_contra hN
  have := (equal_of_not_isRupert_of_box (t := 0) (W := ![1, 10201 / 10000, 1]) (example_linearIndependent' ?_) ?_ ?_ ?_ ?_ ?_ ?_ hN).1 0 1
  · norm_num [norm_smul] at this
  · intro i; fin_cases i <;> norm_num
  · intro i j h; simp [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left, h]
  · intro l; fin_cases l <;> norm_num [norm_smul]
  · intro i j l h1 h2; fin_cases i <;> fin_cases j <;> fin_cases l <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num
  · intro l; fin_cases l <;> norm_num
  · intro l m h; fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | norm_num
  · intro l; fin_cases l <;> norm_num

/-- The three vectors are perpendicular and have the lengths `1`, `251/250`, `1`. The coefficients are not weighted, except for the last vertex, and there with an error. -/
theorem example_small_errors : IsRupert (points (fun i => (![1, 251 / 250, 1] : Fin 3 → ℝ) i • EuclideanSpace.single i 1) ![![3 / 10, 78 / 100, 8 / 10], ![79 / 100, 28 / 100, 78 / 100], ![79 / 100, 78373 / 100000, 29 / 100]]) := by
  refine isRupert_of_different_weights (i := 0) (j := 1) (k := 2) (t := 0) (W := ![1, 63001 / 62500, 1]) (e := 1 / 2) (by decide) (by decide) (by decide) (example_linearIndependent' ?_)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num
  · intro l; fin_cases l <;> norm_num [norm_smul]
  · intro l; fin_cases l <;> norm_num
  · norm_num
  · intro l; fin_cases l <;> norm_num
  · intro l m h; fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | norm_num
  · norm_num
  · norm_num
  · intro l m h; norm_num [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left, h]
  · norm_num [abs_le]
  · norm_num [le_abs]

end MinimalityExtra.TipChordPassage

end
