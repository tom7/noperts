module

public import MinimalityExtra.HalfTurn

/-!
# Every pentagonal bipyramid with a half-turn is locally Rupert

The diagonals of the pentagon are not edges (`not_edge_of_N`). A symmetry `s` maps edges to edges, so it maps diagonals to
diagonals. Each vertex of the pentagon is on two diagonals, and `5` is joined to all vertices of the pentagon, so `s` maps `5` and `6`
to each other (`apex`). A half-turn fixes at most two vertices, those on its axis. So it swaps `5` and `6` and fixes
exactly one vertex of the pentagon (`table`).
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality MinimalityExtra.SymmetricTricapped

namespace MinimalityExtra.HalfTurn

/-- The faces of a bipyramid over the pentagon `01234`. -/
def bfs : List (Finset (Fin 7)) := [{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6},
  {2, 3, 6}, {3, 4, 6}, {0, 4, 6}]

/-- The diagonals of the pentagon. -/
def Diag (i j : Fin 7) : Prop :=
  (i, j) ∈ ([(0, 2), (2, 4), (4, 1), (1, 3), (3, 0), (2, 0), (4, 2), (1, 4), (3, 1), (0, 3)] : List (Fin 7 × Fin 7))

instance : DecidableRel Diag := fun i j => by unfold Diag; infer_instance

variable {x : Fin 7 → ℝ³}

theorem edge_of_not_diag (H : ∀ f ∈ bfs, Face x f) {i j : Fin 7} (h : ¬ Diag i j) (h' : ¬ (i = 5 ∧ j = 6))
    (h'' : ¬ (i = 6 ∧ j = 5)) : Edge x i j := by
  have key : ∀ i j : Fin 7, ¬ Diag i j → ¬ (i = 5 ∧ j = 6) → ¬ (i = 6 ∧ j = 5) →
      ∃ f ∈ bfs, i ∈ f ∧ j ∈ f ∧ ∃ k, k ∉ f := by decide
  obtain ⟨f, hf, hi, hj, k, hk⟩ := key i j h h' h''
  obtain ⟨φ, hφ⟩ := H f hf
  refine ⟨φ, fun l => ?_, (hφ i).1 hi, (hφ j).1 hj, k, (hφ k).2 hk⟩
  by_cases hl : l ∈ f
  exacts [((hφ l).1 hl).le, ((hφ l).2 hl).le]

/-- The signs behind `not_edge_of_diag`. The numbers `A, P, Q, B` are the values of a supporting function at the neighbors of a
vertex, and it is zero at the vertex and at the end of the diagonal. -/
theorem diag_signs {r s t r' s' t' A P Q p1 q1 a3 q3 a4 p4 : ℝ} (hA : A ≤ 0) (hP : P ≤ 0) (hQ : Q ≤ 0)
    (hB : r' * A + s' * P + t' * Q ≤ 0) (hK : r * A + s * P + t * Q = 0)
    (hq1 : q1 < 0) (f1 : t * q1 < 0) (hp1 : p1 < 0) (f2 : s * p1 < 0)
    (f1' : t' * q1 < 0) (ha3 : a3 < 0) (hq3 : q3 < 0) (f3 : r' * a3 + t' * q3 = 0) (g3 : r * a3 + t * q3 < 0)
    (hp4 : p4 < 0) (f4 : r' * a4 + s' * p4 = 0) (g4 : r * a4 + s * p4 < 0) :
    A = 0 ∧ P = 0 ∧ Q = 0 := by
  have ht : 0 < t := by by_contra h; nlinarith only [hq1, f1, h]
  have hs : 0 < s := by by_contra h; nlinarith only [hp1, f2, h]
  have ht' : 0 < t' := by by_contra h; nlinarith only [hq1, f1', h]
  have hr' : r' < 0 := by by_contra h; nlinarith only [ha3, f3, h, mul_pos ht' (neg_pos.2 hq3)]
  rcases le_or_gt 0 r with hr | hr
  · have e1 := mul_nonneg hr (neg_nonneg.2 hA)
    have e2 := mul_nonneg hs.le (neg_nonneg.2 hP)
    have e3 := mul_nonneg ht.le (neg_nonneg.2 hQ)
    have zP : P = 0 := (mul_eq_zero.1 (by linarith : s * P = 0)).resolve_left hs.ne'
    have zQ : Q = 0 := (mul_eq_zero.1 (by linarith : t * Q = 0)).resolve_left ht.ne'
    rw [zP, zQ] at hB
    exact ⟨by by_contra h; nlinarith only [hB, hr', lt_of_le_of_ne hA h], zP, zQ⟩
  · have u1 : 0 < (r' * s - r * s') * p4 := by
      have : (r' * s - r * s') * p4 = r' * (r * a4 + s * p4) := by linear_combination -r * f4
      rw [this]; exact mul_pos_of_neg_of_neg hr' g4
    have u2 : 0 < (r' * t - r * t') * q3 := by
      have : (r' * t - r * t') * q3 = r' * (r * a3 + t * q3) := by linear_combination -r * f3
      rw [this]; exact mul_pos_of_neg_of_neg hr' g3
    have v1 : r' * s - r * s' < 0 := by by_contra h; nlinarith only [hp4, u1, h]
    have v2 : r' * t - r * t' < 0 := by by_contra h; nlinarith only [hq3, u2, h]
    have w0 : (r' * s - r * s') * P + (r' * t - r * t') * Q = -r * (r' * A + s' * P + t' * Q) := by
      linear_combination r' * hK
    have w1 := mul_nonneg_of_nonpos_of_nonpos v1.le hP
    have w2 := mul_nonneg_of_nonpos_of_nonpos v2.le hQ
    have w3 := mul_nonneg_of_nonpos_of_nonpos hr.le hB
    have zP : P = 0 := (mul_eq_zero.1 (by linarith : (r' * s - r * s') * P = 0)).resolve_left v1.ne
    have zQ : Q = 0 := (mul_eq_zero.1 (by linarith : (r' * t - r * t') * Q = 0)).resolve_left v2.ne
    rw [zP, zQ] at hK
    exact ⟨(mul_eq_zero.1 (by linarith : r * A = 0)).resolve_left hr.ne, zP, zQ⟩

theorem exists_coord {A P Q : ℝ³} (h : Minimality.det3 A P Q ≠ 0) (D : ℝ³) :
    ∃ r s t : ℝ, D = r • A + s • P + t • Q := by
  refine ⟨Minimality.det3 D P Q / Minimality.det3 A P Q, Minimality.det3 A D Q / Minimality.det3 A P Q,
    Minimality.det3 A P D / Minimality.det3 A P Q, ?_⟩
  have cr : Minimality.det3 A P Q • D = Minimality.det3 D P Q • A + Minimality.det3 A D Q • P +
      Minimality.det3 A P D • Q := by
    ext i
    fin_cases i <;> simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> ring
  rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add, ← cr,
    smul_smul, inv_mul_cancel₀ h, one_smul]

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
/-- A diagonal of the pentagon is not an edge of the solid. -/
theorem not_edge_of_diag (H : ∀ f ∈ bfs, Face x f) {i k : Fin 7} (h : Diag i k) : ¬ Edge x i k := by
  have key : ∀ i k : Fin 7, Diag i k → ∃ a b : Fin 7, ({i, a, 5} ∈ bfs ∧ {i, a, 6} ∈ bfs ∧ {i, b, 5} ∈ bfs ∧
      {i, b, 6} ∈ bfs) ∧ (b ∉ ({i, a, 5} : Finset (Fin 7)) ∧ k ∉ ({i, a, 5} : Finset (Fin 7)) ∧
      6 ∉ ({i, a, 5} : Finset (Fin 7))) ∧ (k ∉ ({i, a, 6} : Finset (Fin 7)) ∧ 5 ∉ ({i, a, 6} : Finset (Fin 7))) ∧
      (a ∉ ({i, b, 5} : Finset (Fin 7)) ∧ k ∉ ({i, b, 5} : Finset (Fin 7)) ∧ 6 ∉ ({i, b, 5} : Finset (Fin 7))) ∧
      (k ∉ ({i, b, 6} : Finset (Fin 7)) ∧ 5 ∉ ({i, b, 6} : Finset (Fin 7))) := by decide
  obtain ⟨a, b, ⟨F1, F2, F3, F4⟩, ⟨n1, n2, n3⟩, ⟨n4, n5⟩, ⟨n6, n7, n8⟩, n9, n10⟩ := key i k h
  obtain ⟨φ₁, h1⟩ := H _ F1
  obtain ⟨φ₂, h2⟩ := H _ F2
  obtain ⟨φ₃, h3⟩ := H _ F3
  obtain ⟨φ₄, h4⟩ := H _ F4
  rintro ⟨ψ, hψ, zi, zk, l, hl⟩
  have ex : ∀ (φ : ℝ³ →ᵃ[ℝ] ℝ), φ (x i) = 0 → ∀ j, φ.linear (x j - x i) = φ (x j) := fun φ h0 j => by
    have := φ.linear_apply_vsub (x j) (x i)
    rw [vsub_eq_sub, vsub_eq_sub] at this
    rw [this, h0, sub_zero]
  have e1 := ex φ₁ ((h1 i).1 (by simp))
  have e2 := ex φ₂ ((h2 i).1 (by simp))
  have e3 := ex φ₃ ((h3 i).1 (by simp))
  have e4 := ex φ₄ ((h4 i).1 (by simp))
  have e0 := ex ψ zi
  have a1 := (h1 a).1 (by simp)
  have a2 := (h1 5).1 (by simp)
  have a3 := (h1 6).2 n3
  have b1 := (h2 a).1 (by simp)
  have b2 := (h2 6).1 (by simp)
  have b3 := (h2 5).2 n5
  have c1 := (h3 b).1 (by simp)
  have c2 := (h3 5).1 (by simp)
  have c3 := (h3 a).2 n6
  have c4 := (h3 6).2 n8
  have d1 := (h4 b).1 (by simp)
  have d2 := (h4 6).1 (by simp)
  have d3 := (h4 5).2 n10
  have hdet : Minimality.det3 (x a - x i) (x 5 - x i) (x 6 - x i) ≠ 0 := by
    apply Minimality.EdgeShadow.det3_ne_zero_of_linearIndependent
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    have g1 := congrArg φ₁.linear hc
    have g2 := congrArg φ₂.linear hc
    have g3 := congrArg φ₃.linear hc
    simp only [map_add, map_smul, smul_eq_mul, map_zero, e1, e2, e3, a1, a2, b1, b2, c2, mul_zero, zero_add,
      add_zero] at g1 g2 g3
    have i2 := (mul_eq_zero.1 g1).resolve_right a3.ne
    have i1 := (mul_eq_zero.1 g2).resolve_right b3.ne
    rw [i2, zero_mul, add_zero] at g3
    have i0 := (mul_eq_zero.1 g3).resolve_right c3.ne
    intro j; fin_cases j
    exacts [i0, i1, i2]
  obtain ⟨r, s, t, hk⟩ := exists_coord hdet (x k - x i)
  obtain ⟨r', s', t', hb⟩ := exists_coord hdet (x b - x i)
  have val : ∀ (φ : ℝ³ →ᵃ[ℝ] ℝ), φ (x i) = 0 → ∀ (j : Fin 7) (r s t : ℝ),
      x j - x i = r • (x a - x i) + s • (x 5 - x i) + t • (x 6 - x i) →
      φ (x j) = r * φ (x a) + s * φ (x 5) + t * φ (x 6) := fun φ h0 j r s t h => by
    have := congrArg φ.linear h
    simpa only [map_add, map_smul, smul_eq_mul, ex φ h0] using this
  have k1 := (h1 k).2 n2
  have k2 := (h2 k).2 n4
  have k3 := (h3 k).2 n7
  have k4 := (h4 k).2 n9
  have k5 := (h1 b).2 n1
  rw [val φ₁ ((h1 i).1 (by simp)) k r s t hk, a1, a2] at k1
  rw [val φ₂ ((h2 i).1 (by simp)) k r s t hk, b1, b2] at k2
  rw [val φ₃ ((h3 i).1 (by simp)) k r s t hk, c2] at k3
  rw [val φ₄ ((h4 i).1 (by simp)) k r s t hk, d2] at k4
  rw [val φ₁ ((h1 i).1 (by simp)) b r' s' t' hb, a1, a2] at k5
  rw [val φ₃ ((h3 i).1 (by simp)) b r' s' t' hb, c2] at c1
  rw [val φ₄ ((h4 i).1 (by simp)) b r' s' t' hb, d2] at d1
  have hb' := hψ b
  rw [val ψ zi b r' s' t' hb] at hb'
  rw [val ψ zi k r s t hk] at zk
  obtain ⟨y1, y2, y3⟩ := diag_signs (a4 := φ₄ (x a)) (hψ a) (hψ 5) (hψ 6) hb' zk a3 (by linarith) b3 (by linarith) (by linarith) c3 c4
    (by linarith only [c1]) (by linarith) d3 (by linarith only [d1]) (by linarith)
  obtain ⟨r'', s'', t'', hl'⟩ := exists_coord hdet (x l - x i)
  rw [val ψ zi l r'' s'' t'' hl', y1, y2, y3] at hl
  simp at hl

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
/-- A symmetry of order two of the pentagonal bipyramid that swaps the apexes or fixes both of them. -/
theorem table : ∀ p q : Fin 7, (p = 5 ∧ q = 6 ∨ p = 6 ∧ q = 5) → ∀ a c : Fin 7, Diag a c → ∀ e : Fin 7, Diag c e → e ≠ a →
    ∀ b : Fin 7, Diag e b → b ≠ c → ∀ d : Fin 7, Diag b d → d ≠ e →
    (∀ i, ![a, b, c, d, e, p, q] (![a, b, c, d, e, p, q] i) = i) →
    (∃ i j k : Fin 7, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ![a, b, c, d, e, p, q] i = i ∧ ![a, b, c, d, e, p, q] j = j ∧
      ![a, b, c, d, e, p, q] k = k) ∨
    p = 6 ∧ ((a = 0 ∧ b = 4 ∧ c = 3) ∨ (b = 1 ∧ c = 0 ∧ d = 4) ∨ (c = 2 ∧ d = 1 ∧ e = 0) ∨
      (d = 3 ∧ e = 2 ∧ a = 1) ∨ (e = 4 ∧ a = 3 ∧ b = 2)) := by
  decide

theorem supp_of_face {f : Finset (Fin 7)} (h : Face x f) (s r : List (Fin 7)) (hs : ∀ i ∈ s, i ∈ f)
    (hr : ∀ i ∈ r, i ∉ f) : Supp (s.map x) (r.map x) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ, fun z hz => ?_, fun z hz => ?_⟩ <;> obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hz
  exacts [(hφ i).1 (hs i hi), (hφ i).2 (hr i hi)]

/-- **A pentagonal bipyramid with a half-turn** about the line through `c` in the direction `n` is locally Rupert. -/
theorem isLocallyRupert_of_halfTurn (V : Finset ℝ³) (c n : ℝ³) (hB : IsPentagonalBipyramid V) (hn : ‖n‖ = 1)
    (hσ : ∀ v ∈ V, (2 : ℝ) • (c + ⟪n, v - c⟫ • n) - v ∈ V) : IsLocallyRupert V := by
  classical
  obtain ⟨x, hinj, rfl, H⟩ := hB
  have H : ∀ f ∈ bfs, Face x f := H
  have hn' : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  -- the half-turn, as an affine map
  obtain ⟨σ, hσa⟩ : ∃ σ : ℝ³ →ᵃ[ℝ] ℝ³, ∀ v, σ v = (2 : ℝ) • (c + ⟪n, v - c⟫ • n) - v := by
    refine ⟨((2 : ℝ) • (innerSL ℝ n).toLinearMap.smulRight n - LinearMap.id).toAffineMap +
      AffineMap.const ℝ ℝ³ ((2 : ℝ) • (c - ⟪n, c⟫ • n)), fun v => ?_⟩
    have : ((2 : ℝ) • (innerSL ℝ n).toLinearMap.smulRight n - LinearMap.id).toAffineMap v +
        (2 : ℝ) • (c - ⟪n, c⟫ • n) = (2 : ℝ) • (c + ⟪n, v - c⟫ • n) - v := by
      simp only [LinearMap.coe_toAffineMap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.id_apply, inner_sub_right]
      module
    exact this
  have σσ : ∀ v, σ (σ v) = v := by
    intro v
    rw [hσa, hσa]
    have : ⟪n, (2 : ℝ) • (c + ⟪n, v - c⟫ • n) - v - c⟫ = ⟪n, v - c⟫ := by
      simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hn']; ring
    rw [this]; module
  have hs : ∀ i, ∃ j, σ (x i) = x j := fun i => by
    obtain ⟨j, -, hj⟩ := mem_image.1 (hσ _ (mem_image_of_mem x (mem_univ i)))
    exact ⟨j, by rw [hσa, hj]⟩
  choose s hs using hs
  have ss : ∀ i, s (s i) = i := fun i => hinj (by rw [← hs, ← hs, σσ])
  have sinj : Function.Injective s := fun i j h => by rw [← ss i, h, ss]
  have sE : ∀ {i j}, Edge x (s i) (s j) → Edge x i j := by
    rintro i j ⟨φ, h, h1, h2, k, h3⟩
    refine ⟨φ.comp σ, fun l => ?_, ?_, ?_, s k, ?_⟩ <;> simp only [AffineMap.coe_comp, Function.comp_apply, hs]
    exacts [h _, h1, h2, by rwa [ss]]
  have sD : ∀ {i j}, Diag i j → Diag (s i) (s j) ∨ (s i = 5 ∧ s j = 6) ∨ (s i = 6 ∧ s j = 5) := by
    intro i j h
    by_contra hc
    simp only [not_or] at hc
    exact not_edge_of_diag H h (sE (edge_of_not_diag H hc.1 hc.2.1 hc.2.2))
  -- the apexes
  have two : ∀ k : Fin 7, k ≠ 5 → k ≠ 6 → ∃ i j, i ≠ j ∧ Diag i k ∧ Diag j k := by decide
  have d5 : ∀ i : Fin 7, ¬ Diag i 5 ∧ ¬ Diag i 6 := by decide
  have apex : ∀ k : Fin 7, k = 5 ∨ k = 6 → s k = 5 ∨ s k = 6 := by
    intro k hk
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨i, j, hij, hi, hj⟩ := two (s k) hc.1 hc.2
    have hi := sD hi
    have hj := sD hj
    rw [ss] at hi hj
    rcases hk with rfl | rfl
    · have e1 : s i = 6 := by
        rcases hi with h | h | h
        exacts [absurd h (d5 _).1, absurd h.2 (by decide), h.1]
      have e2 : s j = 6 := by
        rcases hj with h | h | h
        exacts [absurd h (d5 _).1, absurd h.2 (by decide), h.1]
      exact hij (sinj (e1.trans e2.symm))
    · have e1 : s i = 5 := by
        rcases hi with h | h | h
        exacts [absurd h (d5 _).2, h.1, absurd h.2 (by decide)]
      have e2 : s j = 5 := by
        rcases hj with h | h | h
        exacts [absurd h (d5 _).2, h.1, absurd h.2 (by decide)]
      exact hij (sinj (e1.trans e2.symm))
  have h56 : s 5 = 5 ∧ s 6 = 6 ∨ s 5 = 6 ∧ s 6 = 5 := by
    have h := sinj.ne (show (5 : Fin 7) ≠ 6 by decide)
    rcases apex 5 (Or.inl rfl) with h1 | h1 <;> rcases apex 6 (Or.inr rfl) with h2 | h2
    · exact absurd (h1.trans h2.symm) h
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) h
  have low : ∀ i : Fin 7, i ≠ 5 → i ≠ 6 → s i ≠ 5 ∧ s i ≠ 6 := by
    intro i h5 h6
    constructor <;> intro h <;> have := ss i <;> rw [h] at this
    · rcases apex 5 (Or.inl rfl) with h | h <;> rw [h] at this <;> [exact h5 this.symm; exact h6 this.symm]
    · rcases apex 6 (Or.inr rfl) with h | h <;> rw [h] at this <;> [exact h5 this.symm; exact h6 this.symm]
  have sD' : ∀ {i j}, Diag i j → Diag (s i) (s j) := by
    intro i j h
    have hi : i ≠ 5 ∧ i ≠ 6 := by
      have : ∀ i j : Fin 7, Diag i j → i ≠ 5 ∧ i ≠ 6 := by decide
      exact this i j h
    rcases sD h with h | h | h
    exacts [h, absurd h.1 (low i hi.1 hi.2).1, absurd h.1 (low i hi.1 hi.2).2]
  -- all points are vertices
  have hvert : ∀ i, ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, φ (x i) = 0 ∧ ∀ j, j ≠ i → φ (x j) < 0 := by
    have V := fun f₁ f₂ f₃ (h₁ : f₁ ∈ bfs) (h₂ : f₂ ∈ bfs) (h₃ : f₃ ∈ bfs) (i : Fin 7) =>
      (H f₁ h₁).vertex (H f₂ h₂) (H f₃ h₃) (i := i)
    intro i
    fin_cases i
    · exact V {0, 1, 5} {0, 1, 6} {0, 4, 5} (by decide) (by decide) (by decide) 0 (by decide) (by decide)
    · exact V {1, 2, 5} {1, 2, 6} {0, 1, 5} (by decide) (by decide) (by decide) 1 (by decide) (by decide)
    · exact V {2, 3, 5} {2, 3, 6} {1, 2, 5} (by decide) (by decide) (by decide) 2 (by decide) (by decide)
    · exact V {3, 4, 5} {3, 4, 6} {2, 3, 5} (by decide) (by decide) (by decide) 3 (by decide) (by decide)
    · exact V {0, 4, 5} {0, 4, 6} {3, 4, 5} (by decide) (by decide) (by decide) 4 (by decide) (by decide)
    · exact V {0, 1, 5} {1, 2, 5} {2, 3, 5} (by decide) (by decide) (by decide) 5 (by decide) (by decide)
    · exact V {0, 1, 6} {1, 2, 6} {2, 3, 6} (by decide) (by decide) (by decide) 6 (by decide) (by decide)
  have hall : AllVertices (univ.image x) := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := mem_image.1 hz
    obtain ⟨φ, h0, h1⟩ := hvert i
    refine ⟨φ, h0, fun w hw hne => ?_⟩
    obtain ⟨j, -, rfl⟩ := mem_image.1 hw
    exact h1 j fun e => hne (congrArg x e)
  -- three vertices are not on the axis
  have three : ¬ ∃ i j k : Fin 7, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ s i = i ∧ s j = j ∧ s k = k := by
    rintro ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩
    have ax : ∀ i, s i = i → x i = c + ⟪n, x i - c⟫ • n := fun i hi => by
      have h1 := hs i
      rw [hi, hσa] at h1
      have h2 : (2 : ℝ) • (x i - (c + ⟪n, x i - c⟫ • n)) = 0 := by
        have := sub_eq_zero.2 h1
        rw [← neg_eq_zero, ← this]; module
      exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
    have val : ∀ (φ : ℝ³ →ᵃ[ℝ] ℝ) i j, s i = i → s j = j → φ (x i) = 0 →
        φ (x j) = (⟪n, x j - c⟫ - ⟪n, x i - c⟫) * φ.linear n := fun φ i j hi hj h0 => by
      have h1 := φ.linear_apply_vsub (x j) (x i)
      rw [vsub_eq_sub, vsub_eq_sub, h0, sub_zero] at h1
      rw [← h1, show x j - x i = (⟪n, x j - c⟫ - ⟪n, x i - c⟫) • n by
        conv_lhs => rw [ax i hi, ax j hj]
        module, map_smul, smul_eq_mul]
    have side : ∀ i j k, i ≠ j → i ≠ k → s i = i → s j = j → s k = k →
        0 < (⟪n, x j - c⟫ - ⟪n, x i - c⟫) * (⟪n, x k - c⟫ - ⟪n, x i - c⟫) := by
      intro i j k hij hik hi hj hk
      obtain ⟨φ, h0, h1⟩ := hvert i
      have g1 := h1 j hij.symm
      have g2 := h1 k hik.symm
      rw [val φ i j hi hj h0] at g1
      rw [val φ i k hi hk h0] at g2
      have := mul_pos_of_neg_of_neg g1 g2
      refine pos_of_mul_pos_left (b := φ.linear n ^ 2) ?_ (sq_nonneg _)
      linarith
    have s1 := side i j k hij hik hi hj hk
    have s2 := side j i k hij.symm hjk hj hi hk
    have s3 := side k i j hik.symm hjk.symm hk hi hj
    nlinarith only [s2, mul_pos s1 s3, sq_nonneg (⟪n, x k - c⟫ - ⟪n, x i - c⟫)]
  -- the five cases
  have main : ∀ v a a' p p' d d' : Fin 7, s v = v → s a = a' → s p = p' → s d = d' → d ≠ d' →
      (univ : Finset (Fin 7)) = {v, a, a', p, p', d, d'} →
      ({v, a, p} ∈ bfs ∧ {v, a, p'} ∈ bfs ∧ {d, d', p} ∈ bfs) →
      ((∀ i ∈ [a', p', d, d'], i ∉ ({v, a, p} : Finset (Fin 7))) ∧ (∀ i ∈ [d, d'], i ∉ ({v, a, p'} : Finset (Fin 7))) ∧
        ∀ i ∈ [v, a, a', p'], i ∉ ({d, d', p} : Finset (Fin 7))) → IsLocallyRupert (univ.image x) := by
    intro v a a' p p' d d' h1 h2 h3 h4 hne hu ⟨f1, f2, f3⟩ ⟨g1, g2, g3⟩
    have e : univ.image x = {x v, x a, x a', x p, x p', x d, x d'} := by
      rw [hu]; simp only [image_insert, image_singleton]
    rw [e] at hall ⊢
    have hs' : ∀ i j, s i = j → (2 : ℝ) • (c + ⟪n, x i - c⟫ • n) - x i = x j := fun i j h => by
      rw [← hσa, hs, h]
    exact isLocallyRupert_of_faces hn' (hs' _ _ h1) (hs' _ _ h2) (hs' _ _ h3) (hs' _ _ h4) (hinj.ne hne)
      (supp_of_face (H _ f1) [v, a, p] [a', p', d, d'] (by simp) g1)
      (supp_of_face (H _ f2) [v, a, p'] [d, d'] (by simp) g2)
      (supp_of_face (H _ f3) [d, d', p] [v, a, a', p'] (by simp) g3) hall
  have hvec : (![s 0, s 1, s 2, s 3, s 4, s 5, s 6] : Fin 7 → Fin 7) = s := by
    funext i; fin_cases i <;> rfl
  have ne : ∀ i j : Fin 7, i ≠ j → s i ≠ s j := fun i j h => sinj.ne h
  have T := table (s 5) (s 6) h56 (s 0) (s 2) (sD' (by decide)) (s 4) (sD' (by decide)) (ne _ _ (by decide)) (s 1)
    (sD' (by decide)) (ne _ _ (by decide)) (s 3) (sD' (by decide)) (ne _ _ (by decide)) (by rw [hvec]; exact ss)
  rw [hvec] at T
  obtain ⟨s5, T⟩ := T.resolve_left three
  rcases T with ⟨t1, t2, t3⟩ | ⟨t1, t2, t3⟩ | ⟨t1, t2, t3⟩ | ⟨t1, t2, t3⟩ | ⟨t1, t2, t3⟩
  · exact main 0 1 4 5 6 2 3 t1 t2 s5 t3 (by decide) (by decide) (by decide) (by decide)
  · exact main 1 2 0 5 6 3 4 t1 t2 s5 t3 (by decide) (by decide) (by decide) (by decide)
  · exact main 2 3 1 5 6 4 0 t1 t2 s5 t3 (by decide) (by decide) (by decide) (by decide)
  · exact main 3 4 2 5 6 0 1 t1 t2 s5 t3 (by decide) (by decide) (by decide) (by decide)
  · exact main 4 0 3 5 6 1 2 t1 t2 s5 t3 (by decide) (by decide) (by decide) (by decide)

theorem _root_.MinimalityExtra.bipyramidWithHalfTurnIsLocallyRupert :
    MinimalityExtra.BipyramidWithHalfTurnIsLocallyRupert := isLocallyRupert_of_halfTurn

end MinimalityExtra.HalfTurn
