module

public import Minimality.Type29SingleLex
public import Minimality.Type29StageGOpen

@[expose] public section

/-!
# Type 29: exact depth ties in the K1a edge-view cells

`b = x u - x v` an edge with facets `t1` (third rim vertex `p`) and `t2` (third rim vertex `q`), `m` the opposite rim
vertex.
* `tie44` / `tie45` (any facet family): if the rims through `u` and through `v` both exist at the edge view and
  no lexicographic leaf applies, then `Stratum x u v p q m`: `p, q, m` have EQUAL depth along `b` and four inner products
  are `≤ 0`.  So one triple tie is the only one that matters, and only on a cone of metrics.
* `e01_stratum`, ..., `e15a_stratum`: the eight K1a cells with the "different depths" hypotheses removed.
* `e15a3_closed`, `cellW_closed`: for `E15a3` the stratum is empty under `OB6`.
* `not_*_*`: two strata exclude each other (14 pairs); `live_pairs`: so no residual shape has two such cells.
* `slab_h0`, `slab_h0_h2`: the slab `1 < h0`.
The strata themselves are NOT empty for the other seven cells.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.SVC Minimality.LexCell

namespace Minimality.EdgeTie

/-- The stratum left by an edge view `x u - x v`: the triple tie of `p, q, m`, strictly between `u` and `v`, and the
cone of metrics. -/
def Stratum {n : ℕ} (x : Fin n → ℝ³) (u v p q m : Fin n) : Prop :=
  ⟪x p - x m, x u - x v⟫ = 0 ∧ ⟪x q - x m, x u - x v⟫ = 0 ∧
    ⟪x p - x m, x p - x v⟫ ≤ 0 ∧ ⟪x p - x m, x q - x v⟫ ≤ 0 ∧
    ⟪x q - x m, x p - x v⟫ ≤ 0 ∧ ⟪x q - x m, x q - x v⟫ ≤ 0 ∧
    0 < ⟪x u - x m, x u - x v⟫ ∧ ⟪x v - x m, x u - x v⟫ < 0

/-! ### Weighted relations -/

theorem five_hi {A B C D E p q u m v k : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hE : 0 < E) (hs : A + B = C + D + E) (h : A * p + B * q = C * u + D * m + E * v)
    (h1 : k ≤ p) (h2 : k ≤ q) (h3 : u ≤ k) (h4 : m ≤ k) (hvu : v < u) : False := by
  have e1 := mul_nonneg hA.le (sub_nonneg.2 h1)
  have e2 := mul_nonneg hB.le (sub_nonneg.2 h2)
  have e3 := mul_nonneg hC.le (sub_nonneg.2 h3)
  have e4 := mul_nonneg hD.le (sub_nonneg.2 h4)
  have e5 := mul_pos hE (sub_pos.2 (hvu.trans_le h3))
  have e6 : (A + B) * k = (C + D + E) * k := by rw [hs]
  linarith

theorem five_lo {A B C D E p q u m v k : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hE : 0 < E) (hs : A + B = C + D + E) (h : A * p + B * q = C * u + D * m + E * v)
    (h1 : p ≤ k) (h2 : q ≤ k) (h3 : k ≤ v) (h4 : k ≤ m) (hvu : v < u) : False := by
  have e1 := mul_nonneg hA.le (sub_nonneg.2 h1)
  have e2 := mul_nonneg hB.le (sub_nonneg.2 h2)
  have e3 := mul_nonneg hE.le (sub_nonneg.2 h3)
  have e4 := mul_nonneg hD.le (sub_nonneg.2 h4)
  have e5 := mul_pos hC (sub_pos.2 (h3.trans_lt hvu))
  have e6 : (A + B) * k = (C + D + E) * k := by rw [hs]
  linarith

theorem four_sep {a b c d u q w v k : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a + b = c + d) (h : a * u + b * q = c * w + d * v)
    (h1 : k ≤ u) (h2 : k ≤ q) (h3 : w ≤ k) (h4 : v ≤ k) (hvu : v < u) : False := by
  have e1 := mul_nonneg ha.le (sub_nonneg.2 h1)
  have e2 := mul_nonneg hb.le (sub_nonneg.2 h2)
  have e3 := mul_nonneg hc.le (sub_nonneg.2 h3)
  have e4 := mul_nonneg hd.le (sub_nonneg.2 h4)
  have e6 : (a + b) * k = (c + d) * k := by rw [hs]
  rcases lt_or_eq_of_le h4 with hk | hk
  · have e5 := mul_pos hd (sub_pos.2 hk)
    linarith
  · have e5 := mul_pos ha (sub_pos.2 (hk ▸ hvu))
    linarith

/-! ### Keys -/

theorem key_base {y z b e d : ℝ³} (h : lexKey y b e d ≤ lexKey z b e d) : ⟪y, b⟫ ≤ ⟪z, b⟫ := by
  unfold lexKey at h
  rw [Prod.Lex.toLex_le_toLex] at h
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem key_tilt {y z b e d : ℝ³} (h : lexKey y b e d ≤ lexKey z b e d) (h0 : ⟪y, b⟫ = ⟪z, b⟫) :
    ⟪y, e⟫ ≤ ⟪z, e⟫ := by
  unfold lexKey at h
  rw [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨-, h | h⟩
  · exact absurd h (by rw [h0]; exact lt_irrefl _)
  · exact h.le
  · exact h.1.le

theorem key_of_not_clause {y1 y2 z1 z2 b e d : ℝ³}
    (h : ¬ Minimality.GenQuad.LexClause y1 y2 z1 z2 b e d) :
    lexKey y1 b e d ≤ lexKey z1 b e d ∧ lexKey y1 b e d ≤ lexKey z2 b e d ∧
      lexKey y2 b e d ≤ lexKey z1 b e d ∧ lexKey y2 b e d ≤ lexKey z2 b e d := by
  unfold Minimality.GenQuad.LexClause at h
  simp only [not_or] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨not_lt.1 fun k => h1 (lexLt3_of_lexKey_lt k), not_lt.1 fun k => h2 (lexLt3_of_lexKey_lt k),
    not_lt.1 fun k => h3 (lexLt3_of_lexKey_lt k), not_lt.1 fun k => h4 (lexLt3_of_lexKey_lt k)⟩

variable {m' n : ℕ} {S : Fin m' → Finset (Fin n)} {x : Fin n → ℝ³}

/-- If no lex leaf applies, a rim present at `(b, e, d)` has an alternating quadruple with a weak double peak. -/
theorem exists_sep (F : S0xFac m' S x) (hn : ¬ Gen.LexAny F) {k : ℕ} [NeZero k] (hk : 4 ≤ k)
    {c : ZMod k → Fin n} (hc : Function.Injective c) {U Dn : Finset (Fin m')} (hcyc : S0xCycUD S c U Dn)
    (b e d : ℝ³) (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, b⟫ ⟪F.N t, e⟫ ⟪F.N t, d⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, e⟫) (-⟪F.N t, d⟫)) :
    ∃ i j l r : ℕ, i < j ∧ j < l ∧ l < r ∧ r < k ∧
      (¬ Minimality.GenQuad.LexClause (x (c j)) (x (c r)) (x (c i)) (x (c l)) b e d ∨
        ¬ Minimality.GenQuad.LexClause (x (c i)) (x (c l)) (x (c j)) (x (c r)) b e d) := by
  by_contra hno
  push Not at hno
  refine hn (Minimality.GenQuad.lexAny_of_clauses F hk hc hcyc b e d hU hD ?_)
  apply Minimality.GenQuad.clauses_of_sorted (p := fun i => x (c i))
  · exact Minimality.GenQuad.sorted_cases _ fun a b' c' d' h1 h2 h3 h4 => (hno a b' c' d' h1 h2 h3 h4).1
  · exact Minimality.GenQuad.sorted_cases _ fun a b' c' d' h1 h2 h3 h4 => (hno a b' c' d' h1 h2 h3 h4).2

/-! ### The two rims -/

theorem le_zero_of_eps {a c : ℝ} (h : ∀ ε : ℝ, 0 < ε → a + ε * c ≤ 0) : a ≤ 0 := by
  by_contra ha
  push Not at ha
  have hc : 0 < |c| + 1 := by positivity
  have h1 := h (a / (2 * (|c| + 1))) (by positivity)
  have h2 : a / (2 * (|c| + 1)) * c ≥ -(a / 2) := by
    have h3 : a / (2 * (|c| + 1)) * (|c| + 1) = a / 2 := by field_simp
    have h4 : 0 < a / (2 * (|c| + 1)) := by positivity
    nlinarith [neg_abs_le c]
  linarith

/-- A weighted relation of points, evaluated on a depth. -/
theorem rel5 {A B C D E : ℝ} {p q u m v : ℝ³}
    (h : A • p + B • q = C • u + D • m + E • v) (b : ℝ³) :
    A * ⟪p, b⟫ + B * ⟪q, b⟫ = C * ⟪u, b⟫ + D * ⟪m, b⟫ + E * ⟪v, b⟫ := by
  have := congrArg (fun z => ⟪z, b⟫) h
  simpa only [inner_add_left, real_inner_smul_left] using this

theorem rel4 {A B C D : ℝ} {p q u m : ℝ³}
    (h : A • p + B • q = C • u + D • m) (b : ℝ³) :
    A * ⟪p, b⟫ + B * ⟪q, b⟫ = C * ⟪u, b⟫ + D * ⟪m, b⟫ := by
  have := congrArg (fun z => ⟪z, b⟫) h
  simpa only [inner_add_left, real_inner_smul_left] using this

/-- `{p, q}` against `{u, m, v}`: the circuit of the edge cell. -/
def Circ5 (x : Fin n → ℝ³) (p q u m v : Fin n) : Prop :=
  ∃ A B C D E : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧ 0 < E ∧ A + B = C + D + E ∧
    A • x p + B • x q = C • x u + D • x m + E • x v

/-- `{u, q}` against `{w, v}`. -/
def Circ4 (x : Fin n → ℝ³) (u q w v : Fin n) : Prop :=
  ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a + b = c + d ∧
    a • x u + b • x q = c • x w + d • x v

/-- The rim through `v`, tilt `-e`: the opposite vertex is weakly below `p` and `q`. -/
theorem rim_v (F : S0xFac m' S x) (hn : ¬ Gen.LexAny F) {u v p q m : Fin n} {t1 t2 : Fin m'}
    (huv : x u ≠ x v) (hC1 : Circ5 x p q u m v)
    {U Dn : Finset (Fin m')} (hc : Function.Injective (![p, v, q, m] : ZMod 4 → Fin n))
    (hcyc : S0xCycUD (k := 4) S (![p, v, q, m] : ZMod 4 → Fin n) U Dn)
    (h01 : ⟪F.N t1, x u - x v⟫ = 0) (h02 : ⟪F.N t2, x u - x v⟫ = 0)
    (hU : ∀ t ∈ U, t = t1 ∨ t = t2 ∨ 0 < ⟪F.N t, x u - x v⟫) (hD : ∀ t ∈ Dn, ⟪F.N t, x u - x v⟫ < 0)
    {e : ℝ³} (h1 : ⟪F.N t1, e⟫ < 0) (h2 : ⟪F.N t2, e⟫ < 0) :
    ⟪x m, x u - x v⟫ ≤ ⟪x p, x u - x v⟫ ∧ ⟪x m, x u - x v⟫ ≤ ⟪x q, x u - x v⟫ ∧
      ⟪x v, x u - x v⟫ ≤ ⟪x p, x u - x v⟫ ∧ ⟪x v, x u - x v⟫ ≤ ⟪x q, x u - x v⟫ := by
  obtain ⟨A, B, C, D, E, hA, hB, hC, hD', hE, hs, hr⟩ := hC1
  have hr' := rel5 hr (x u - x v)
  have hlt := SVCC.forced_edge huv
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr4, h⟩ := exists_sep F hn (le_refl 4) hc hcyc (x u - x v) (-e) 0
    (fun t ht => by
      rcases hU t ht with rfl | rfl | h
      · exact Or.inr ⟨h01, Or.inl (by rw [inner_neg_right]; linarith)⟩
      · exact Or.inr ⟨h02, Or.inl (by rw [inner_neg_right]; linarith)⟩
      · exact Or.inl h)
    (fun t ht => Or.inl (neg_pos.2 (hD t ht)))
  obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3 := by omega
  rcases h with h | h
  · obtain ⟨k1, k2, k3, k4⟩ := key_of_not_clause h
    exact ⟨key_base k3, key_base k4, key_base k1, key_base k2⟩
  · obtain ⟨k1, k2, k3, k4⟩ := key_of_not_clause h
    have k1 := key_base k1
    have k2 := key_base k2
    have k3 := key_base k3
    have k4 := key_base k4
    exact (five_lo hA hB hC hD' hE hs hr' (le_max_left _ _) (le_max_right _ _) (max_le k1 k3)
      (max_le k2 k4) hlt).elim

/-- The 4-rim through `u`, tilt `e`. -/
theorem rim_u4 (F : S0xFac m' S x) (hn : ¬ Gen.LexAny F) {u v p q m : Fin n} {t1 t2 : Fin m'}
    (huv : x u ≠ x v) (hC1 : Circ5 x p q u m v)
    {U Dn : Finset (Fin m')} (hc : Function.Injective (![p, u, q, m] : ZMod 4 → Fin n))
    (hcyc : S0xCycUD (k := 4) S (![p, u, q, m] : ZMod 4 → Fin n) U Dn)
    (h01 : ⟪F.N t1, x u - x v⟫ = 0) (h02 : ⟪F.N t2, x u - x v⟫ = 0)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, x u - x v⟫) (hD : ∀ t ∈ Dn, t = t1 ∨ t = t2 ∨ ⟪F.N t, x u - x v⟫ < 0)
    {e : ℝ³} (h1 : ⟪F.N t1, e⟫ < 0) (h2 : ⟪F.N t2, e⟫ < 0) :
    lexKey (x p) (x u - x v) e 0 ≤ lexKey (x m) (x u - x v) e 0 ∧
      lexKey (x q) (x u - x v) e 0 ≤ lexKey (x m) (x u - x v) e 0 := by
  obtain ⟨A, B, C, D, E, hA, hB, hC, hD', hE, hs, hr⟩ := hC1
  have hr' := rel5 hr (x u - x v)
  have hlt := SVCC.forced_edge huv
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr4, h⟩ := exists_sep F hn (le_refl 4) hc hcyc (x u - x v) e 0
    (fun t ht => Or.inl (hU t ht))
    (fun t ht => by
      rcases hD t ht with rfl | rfl | h
      · exact Or.inr ⟨by rw [h01, neg_zero], Or.inl (neg_pos.2 h1)⟩
      · exact Or.inr ⟨by rw [h02, neg_zero], Or.inl (neg_pos.2 h2)⟩
      · exact Or.inl (neg_pos.2 h))
  obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3 := by omega
  rcases h with h | h
  · obtain ⟨k1, k2, k3, k4⟩ := key_of_not_clause h
    have k1 := key_base k1
    have k2 := key_base k2
    have k3 := key_base k3
    have k4 := key_base k4
    exact (five_hi hA hB hC hD' hE hs hr' (min_le_left _ _) (min_le_right _ _) (le_min k1 k2)
      (le_min k3 k4) hlt).elim
  · obtain ⟨k1, k2, k3, k4⟩ := key_of_not_clause h
    exact ⟨k2, k4⟩

/-- The 5-rim through `u` and a further vertex `w` of the (quadrilateral) facet `u, w, q, v`, tilt `e`.
The four weak inequalities are the output of `rim_v`. -/
theorem rim_u5 (F : S0xFac m' S x) (hn : ¬ Gen.LexAny F) {u v p q m w : Fin n} {t1 t2 : Fin m'}
    (huv : x u ≠ x v) (hC1 : Circ5 x p q u m v) (hC3 : Circ5 x p w u m v) (hC2 : Circ4 x u q w v)
    {U Dn : Finset (Fin m')} (hc : Function.Injective (![p, u, w, q, m] : ZMod 5 → Fin n))
    (hcyc : S0xCycUD (k := 5) S (![p, u, w, q, m] : ZMod 5 → Fin n) U Dn)
    (h01 : ⟪F.N t1, x u - x v⟫ = 0) (h02 : ⟪F.N t2, x u - x v⟫ = 0)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, x u - x v⟫) (hD : ∀ t ∈ Dn, t = t1 ∨ t = t2 ∨ ⟪F.N t, x u - x v⟫ < 0)
    {e : ℝ³} (h1 : ⟪F.N t1, e⟫ < 0) (h2 : ⟪F.N t2, e⟫ < 0)
    (hv : ⟪x m, x u - x v⟫ ≤ ⟪x p, x u - x v⟫ ∧ ⟪x m, x u - x v⟫ ≤ ⟪x q, x u - x v⟫ ∧
      ⟪x v, x u - x v⟫ ≤ ⟪x p, x u - x v⟫ ∧ ⟪x v, x u - x v⟫ ≤ ⟪x q, x u - x v⟫) :
    lexKey (x p) (x u - x v) e 0 ≤ lexKey (x m) (x u - x v) e 0 ∧
      lexKey (x q) (x u - x v) e 0 ≤ lexKey (x m) (x u - x v) e 0 := by
  obtain ⟨A, B, C, D, E, hA, hB, hC, hD', hE, hs, hr⟩ := hC1
  have r1 := rel5 hr (x u - x v)
  obtain ⟨A3, B3, C3, D3, E3, hA3, hB3, hC3, hD3, hE3, hs3, hr3⟩ := hC3
  have r3 := rel5 hr3 (x u - x v)
  obtain ⟨a, b', c, d, ha, hb, hc', hd, hs2, hr2⟩ := hC2
  have r2 := rel4 hr2 (x u - x v)
  have hlt := SVCC.forced_edge huv
  obtain ⟨vmp, vmq, vvp, vvq⟩ := hv
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, h⟩ := exists_sep F hn (by norm_num) hc hcyc (x u - x v) e 0
    (fun t ht => Or.inl (hU t ht))
    (fun t ht => by
      rcases hD t ht with rfl | rfl | h
      · exact Or.inr ⟨by rw [h01, neg_zero], Or.inl (neg_pos.2 h1)⟩
      · exact Or.inr ⟨by rw [h02, neg_zero], Or.inl (neg_pos.2 h2)⟩
      · exact Or.inl (neg_pos.2 h))
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · rcases h with h | h
    · -- u, q ≤ p, w
      obtain ⟨k1, k2, k3, k4⟩ := key_of_not_clause h
      have k1 := key_base k1
      have k2 := key_base k2
      have k3 := key_base k3
      have k4 := key_base k4
      exact (five_hi hA3 hB3 hC3 hD3 hE3 hs3 r3 (min_le_left _ _) (min_le_right _ _) (le_min k1 k2)
        (le_min vmp (vmq.trans k4)) hlt).elim
    · -- p, w ≤ u, q
      obtain ⟨k1, k2, k3, k4⟩ := key_of_not_clause h
      have k3 := key_base k3
      have k4 := key_base k4
      exact (four_sep ha hb hc' hd hs2 r2 (min_le_left _ _) (min_le_right _ _) (le_min k3 k4)
        (le_min hlt.le vvq) hlt).elim
  · rcases h with h | h
    · -- u, m ≤ p, w
      obtain ⟨k1, k2, k3, k4⟩ := key_of_not_clause h
      have k1 := key_base k1
      have k2 := key_base k2
      have k3 := key_base k3
      have k4 := key_base k4
      exact (five_hi hA3 hB3 hC3 hD3 hE3 hs3 r3 (min_le_left _ _) (min_le_right _ _) (le_min k1 k2)
        (le_min k3 k4) hlt).elim
    · -- p, w ≤ u, m
      obtain ⟨k1, k2, k3, k4⟩ := key_of_not_clause h
      have k3 := key_base k3
      have k4 := key_base k4
      exact (four_sep ha hb hc' hd hs2 r2 (min_le_left _ _) (min_le_right _ _)
        (le_min k3 (k4.trans vmq)) (le_min hlt.le vvq) hlt).elim
  · rcases h with h | h
    · -- u, m ≤ p, q
      obtain ⟨k1, k2, k3, k4⟩ := key_of_not_clause h
      have k1 := key_base k1
      have k2 := key_base k2
      exact (five_hi hA hB hC hD' hE hs r1 (min_le_left _ _) (min_le_right _ _) (le_min k1 k2)
        (le_min vmp vmq) hlt).elim
    · obtain ⟨k1, k2, k3, k4⟩ := key_of_not_clause h
      exact ⟨k2, k4⟩
  · rcases h with h | h
    · -- w, m ≤ p, q
      obtain ⟨k1, k2, k3, k4⟩ := key_of_not_clause h
      have k1 := key_base k1
      have k2 := key_base k2
      have hk1 : min ⟪x p, x u - x v⟫ ⟪x q, x u - x v⟫ ≤ ⟪x u, x u - x v⟫ := by
        by_contra hlt'
        push Not at hlt'
        exact five_hi hA hB hC hD' hE hs r1 (min_le_left _ _) (min_le_right _ _) hlt'.le
          (le_min vmp vmq) hlt
      exact (four_sep ha hb hc' hd hs2 r2 hk1 (min_le_right _ _) (le_min k1 k2) (le_min vvp vvq) hlt).elim
    · obtain ⟨k1, k2, k3, k4⟩ := key_of_not_clause h
      exact ⟨k2, k4⟩
  · rcases h with h | h
    · -- w, m ≤ u, q
      obtain ⟨k1, k2, k3, k4⟩ := key_of_not_clause h
      have k1 := key_base k1
      have k2 := key_base k2
      exact (four_sep ha hb hc' hd hs2 r2 (min_le_left _ _) (min_le_right _ _) (le_min k1 k2)
        (le_min hlt.le vvq) hlt).elim
    · -- u, q ≤ w, m
      obtain ⟨k1, k2, k3, k4⟩ := key_of_not_clause h
      have k2 := key_base k2
      exact (five_hi hA hB hC hD' hE hs r1 vmp vmq k2 le_rfl hlt).elim

/-- A triple tie lies strictly between the two ends of the edge. -/
theorem between {u v p q m : Fin n} (huv : x u ≠ x v) (hC1 : Circ5 x p q u m v)
    (h1 : ⟪x p, x u - x v⟫ = ⟪x m, x u - x v⟫) (h2 : ⟪x q, x u - x v⟫ = ⟪x m, x u - x v⟫) :
    0 < ⟪x u - x m, x u - x v⟫ ∧ ⟪x v - x m, x u - x v⟫ < 0 := by
  obtain ⟨A, B, C, D, E, hA, hB, hC, hD', hE, hs, hr⟩ := hC1
  have hr' := rel5 hr (x u - x v)
  have hlt := SVCC.forced_edge huv
  rw [h1, h2] at hr'
  rw [inner_sub_left, inner_sub_left, sub_pos, sub_neg]
  refine ⟨?_, ?_⟩ <;> by_contra hh <;> push Not at hh
  · exact five_hi hA hB hC hD' hE hs hr' le_rfl le_rfl hh le_rfl hlt
  · exact five_lo hA hB hC hD' hE hs hr' le_rfl le_rfl hh le_rfl hlt

/-- From the pointwise statement over the open tilt cone to the closed inner-product form. -/
theorem stratum_of_tilts (F : S0xFac m' S x) {u v p q m : Fin n} {t1 t2 : Fin m'}
    (huv : x u ≠ x v) (hC1 : Circ5 x p q u m v)
    (hp1 : p ∈ S t1) (hv1 : v ∈ S t1) (hq1 : q ∉ S t1) (hq2 : q ∈ S t2) (hv2 : v ∈ S t2) (hp2 : p ∉ S t2)
    (h : ∀ e : ℝ³, ⟪F.N t1, e⟫ < 0 → ⟪F.N t2, e⟫ < 0 →
      ⟪x p, x u - x v⟫ = ⟪x m, x u - x v⟫ ∧ ⟪x q, x u - x v⟫ = ⟪x m, x u - x v⟫ ∧
        ⟪x p, e⟫ ≤ ⟪x m, e⟫ ∧ ⟪x q, e⟫ ≤ ⟪x m, e⟫) : Stratum x u v p q m := by
  have n1 := SVCC.edge_zero F t1 hp1 hv1
  have n2 := SVCC.edge_neg F t1 hq1 hv1
  have n3 := SVCC.edge_zero F t2 hq2 hv2
  have n4 := SVCC.edge_neg F t2 hp2 hv2
  have hP : ∀ ε : ℝ, 0 < ε → _ := fun ε hε => h ((x p - x v) + ε • (x q - x v))
    (by rw [inner_add_right, real_inner_smul_right, n1]; nlinarith)
    (by rw [inner_add_right, real_inner_smul_right, n3]; linarith)
  have hQ : ∀ ε : ℝ, 0 < ε → _ := fun ε hε => h ((x q - x v) + ε • (x p - x v))
    (by rw [inner_add_right, real_inner_smul_right, n1]; linarith)
    (by rw [inner_add_right, real_inner_smul_right, n3]; nlinarith)
  obtain ⟨e1, e2, -, -⟩ := hP 1 one_pos
  refine ⟨by rw [inner_sub_left, e1, sub_self], by rw [inner_sub_left, e2, sub_self], ?_, ?_, ?_, ?_,
    between huv hC1 e1 e2⟩
  · refine le_zero_of_eps (c := ⟪x p - x m, x q - x v⟫) fun ε hε => ?_
    have := (hP ε hε).2.2.1
    simp only [inner_add_right, real_inner_smul_right] at this
    simp only [inner_sub_left (x p) (x m)]
    linarith
  · refine le_zero_of_eps (c := ⟪x p - x m, x p - x v⟫) fun ε hε => ?_
    have := (hQ ε hε).2.2.1
    simp only [inner_add_right, real_inner_smul_right] at this
    simp only [inner_sub_left (x p) (x m)]
    linarith
  · refine le_zero_of_eps (c := ⟪x q - x m, x q - x v⟫) fun ε hε => ?_
    have := (hP ε hε).2.2.2
    simp only [inner_add_right, real_inner_smul_right] at this
    simp only [inner_sub_left (x q) (x m)]
    linarith
  · refine le_zero_of_eps (c := ⟪x q - x m, x p - x v⟫) fun ε hε => ?_
    have := (hQ ε hε).2.2.2
    simp only [inner_add_right, real_inner_smul_right] at this
    simp only [inner_sub_left (x q) (x m)]
    linarith

/-- **Edge view, two 4-rims.** -/
theorem tie44 (F : S0xFac m' S x) (hn : ¬ Gen.LexAny F) {u v p q m : Fin n} (t1 t2 : Fin m')
    (hS : u ∈ S t1 ∧ v ∈ S t1 ∧ p ∈ S t1 ∧ q ∉ S t1 ∧ u ∈ S t2 ∧ v ∈ S t2 ∧ q ∈ S t2 ∧ p ∉ S t2)
    (huv : x u ≠ x v) (hC1 : Circ5 x p q u m v) (U1 Dn1 U2 Dn2 : Finset (Fin m'))
    (hc1 : Function.Injective (![p, u, q, m] : ZMod 4 → Fin n) ∧
      S0xCycUD (k := 4) S (![p, u, q, m] : ZMod 4 → Fin n) U1 Dn1)
    (hc2 : Function.Injective (![p, v, q, m] : ZMod 4 → Fin n) ∧
      S0xCycUD (k := 4) S (![p, v, q, m] : ZMod 4 → Fin n) U2 Dn2)
    (hU1 : ∀ t ∈ U1, 0 < ⟪F.N t, x u - x v⟫) (hD1 : ∀ t ∈ Dn1, t = t1 ∨ t = t2 ∨ ⟪F.N t, x u - x v⟫ < 0)
    (hU2 : ∀ t ∈ U2, t = t1 ∨ t = t2 ∨ 0 < ⟪F.N t, x u - x v⟫) (hD2 : ∀ t ∈ Dn2, ⟪F.N t, x u - x v⟫ < 0) :
    Stratum x u v p q m := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hS
  have h01 := SVCC.edge_zero F t1 a1 a2
  have h02 := SVCC.edge_zero F t2 a5 a6
  refine stratum_of_tilts F huv hC1 a3 a2 a4 a7 a6 a8 fun e h1 h2 => ?_
  obtain ⟨b1, b2, -, -⟩ := rim_v F hn huv hC1 hc2.1 hc2.2 h01 h02 hU2 hD2 h1 h2
  obtain ⟨k1, k2⟩ := rim_u4 F hn huv hC1 hc1.1 hc1.2 h01 h02 hU1 hD1 h1 h2
  have e1 := le_antisymm (key_base k1) b1
  have e2 := le_antisymm (key_base k2) b2
  exact ⟨e1, e2, key_tilt k1 e1, key_tilt k2 e2⟩

/-- **Edge view of a quadrilateral facet `u, w, q, v`**: a 5-rim through `u, w` and a 4-rim through `v`. -/
theorem tie45 (F : S0xFac m' S x) (hn : ¬ Gen.LexAny F) {u v p q m w : Fin n} (t1 t2 : Fin m')
    (hS : u ∈ S t1 ∧ v ∈ S t1 ∧ p ∈ S t1 ∧ q ∉ S t1 ∧ u ∈ S t2 ∧ v ∈ S t2 ∧ q ∈ S t2 ∧ p ∉ S t2)
    (huv : x u ≠ x v) (hC1 : Circ5 x p q u m v) (hC3 : Circ5 x p w u m v) (hC2 : Circ4 x u q w v)
    (U1 Dn1 U2 Dn2 : Finset (Fin m'))
    (hc1 : Function.Injective (![p, u, w, q, m] : ZMod 5 → Fin n) ∧
      S0xCycUD (k := 5) S (![p, u, w, q, m] : ZMod 5 → Fin n) U1 Dn1)
    (hc2 : Function.Injective (![p, v, q, m] : ZMod 4 → Fin n) ∧
      S0xCycUD (k := 4) S (![p, v, q, m] : ZMod 4 → Fin n) U2 Dn2)
    (hU1 : ∀ t ∈ U1, 0 < ⟪F.N t, x u - x v⟫) (hD1 : ∀ t ∈ Dn1, t = t1 ∨ t = t2 ∨ ⟪F.N t, x u - x v⟫ < 0)
    (hU2 : ∀ t ∈ U2, t = t1 ∨ t = t2 ∨ 0 < ⟪F.N t, x u - x v⟫) (hD2 : ∀ t ∈ Dn2, ⟪F.N t, x u - x v⟫ < 0) :
    Stratum x u v p q m := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hS
  have h01 := SVCC.edge_zero F t1 a1 a2
  have h02 := SVCC.edge_zero F t2 a5 a6
  refine stratum_of_tilts F huv hC1 a3 a2 a4 a7 a6 a8 fun e h1 h2 => ?_
  have hv := rim_v F hn huv hC1 hc2.1 hc2.2 h01 h02 hU2 hD2 h1 h2
  obtain ⟨k1, k2⟩ := rim_u5 F hn huv hC1 hC3 hC2 hc1.1 hc1.2 h01 h02 hU1 hD1 h1 h2 hv
  have e1 := le_antisymm (key_base k1) hv.1
  have e2 := le_antisymm (key_base k2) hv.2.1
  exact ⟨e1, e2, key_tilt k1 e1, key_tilt k2 e2⟩

open Minimality.SVCC Minimality.H29 Minimality.H29K1 Minimality.H29S Minimality.H29.StageG

/-! ### Circuits -/

/-- Read off a `Circ5` from a signed affine dependency (`decide`-checked signs, `c` the overall sign). -/
theorem circ5_of_dep {n k : ℕ} {x : Fin n → ℝ³} {P : Fin k → Fin n} {s : Fin k → SignType}
    (h : ∃ mu : Fin k → ℝ, ∑ i, mu i = 0 ∧ ∑ i, mu i • x (P i) = 0 ∧ ∀ i, SignType.sign (mu i) = s i)
    (c : SignType) (hc : c ≠ 0) (p q u m v : Fin k)
    (hs : s p = c ∧ s q = c ∧ s u = -c ∧ s m = -c ∧ s v = -c)
    (hd : p ≠ q ∧ p ≠ u ∧ p ≠ m ∧ p ≠ v ∧ q ≠ u ∧ q ≠ m ∧ q ≠ v ∧ u ≠ m ∧ u ≠ v ∧ m ≠ v)
    (hz : ∀ i, i = p ∨ i = q ∨ i = u ∨ i = m ∨ i = v ∨ s i = 0) :
    Circ5 x (P p) (P q) (P u) (P m) (P v) := by
  obtain ⟨mu, hsum, hdep, hsg⟩ := h
  obtain ⟨sp, sq, su, sm, sv⟩ := hs
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := hd
  have hz' : ∀ i, i ∉ ({p, q, u, m, v} : Finset (Fin k)) → mu i = 0 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rcases hz i with h | h | h | h | h | h
    exacts [absurd h hi.1, absurd h hi.2.1, absurd h hi.2.2.1, absurd h hi.2.2.2.1,
      absurd h hi.2.2.2.2, sign_eq_zero_iff.1 ((hsg i).trans h)]
  have e1 : mu p + (mu q + (mu u + (mu m + mu v))) = 0 := by
    rw [← hsum, ← Finset.sum_subset (Finset.subset_univ {p, q, u, m, v}) fun i _ hi => hz' i hi]
    rw [Finset.sum_insert (by simp [d1, d2, d3, d4]), Finset.sum_insert (by simp [d5, d6, d7]),
      Finset.sum_insert (by simp [d8, d9]), Finset.sum_insert (by simp [d10]), Finset.sum_singleton]
  have e2 : mu p • x (P p) + (mu q • x (P q) + (mu u • x (P u) + (mu m • x (P m) + mu v • x (P v)))) = 0 := by
    rw [← hdep, ← Finset.sum_subset (Finset.subset_univ {p, q, u, m, v})
      fun i _ hi => by rw [hz' i hi, zero_smul]]
    rw [Finset.sum_insert (by simp [d1, d2, d3, d4]), Finset.sum_insert (by simp [d5, d6, d7]),
      Finset.sum_insert (by simp [d8, d9]), Finset.sum_insert (by simp [d10]), Finset.sum_singleton]
  have hp := (hsg p).trans sp
  have hq := (hsg q).trans sq
  have hu := (hsg u).trans su
  have hm := (hsg m).trans sm
  have hv := (hsg v).trans sv
  cases c with
  | zero => exact absurd rfl hc
  | pos =>
    refine ⟨mu p, mu q, -mu u, -mu m, -mu v, sign_eq_one_iff.1 hp, sign_eq_one_iff.1 hq,
      neg_pos.2 (sign_eq_neg_one_iff.1 hu), neg_pos.2 (sign_eq_neg_one_iff.1 hm),
      neg_pos.2 (sign_eq_neg_one_iff.1 hv), by linarith, ?_⟩
    rw [← sub_eq_zero, ← e2]; module
  | neg =>
    refine ⟨-mu p, -mu q, mu u, mu m, mu v, neg_pos.2 (sign_eq_neg_one_iff.1 hp),
      neg_pos.2 (sign_eq_neg_one_iff.1 hq), sign_eq_one_iff.1 hu, sign_eq_one_iff.1 hm,
      sign_eq_one_iff.1 hv, by linarith, ?_⟩
    rw [← sub_eq_zero, ← neg_eq_zero, ← e2]; module

variable {x : Fin 7 → ℝ³}

/-- `{0, 6}` against `{1, 3, 5}` (every type-29 shape with `0 < b0`). -/
theorem circ_06_135 (N : NF29 x) (hb0 : 0 < N.b0) : Circ5 x 0 6 1 3 5 := by
  have ha := N.ha0
  have hs := N.hs
  have ht := N.ht
  refine ⟨N.s, -N.a0, -((N.b0 - 1 + N.h0) * N.s - N.a0 * N.t + N.a0), N.s * N.h0, N.s * N.b0 - N.a0 * N.t,
    hs, by linarith, N.d035, mul_pos hs N.hh0, by nlinarith [mul_pos hs hb0], by ring, ?_⟩
  rw [N.x0, N.x6, N.x1, N.x3, N.x5]; simp only [nfP]; module

/-- The diagonals of the quadrilateral facet `1456`. -/
theorem circ_16_45 (N : NF29 x) : Circ4 x 1 6 4 5 := by
  refine ⟨N.s + N.t - 1, 1, N.s, N.t, by linarith [N.hst], one_pos, N.hs, N.ht, by ring, ?_⟩
  rw [N.x1, N.x6, N.x4, N.x5]; simp only [nfP]; module

theorem Circ5.swap {n : ℕ} {x : Fin n → ℝ³} {p q u m v : Fin n} (h : Circ5 x p q u m v) :
    Circ5 x p q v m u := by
  obtain ⟨A, B, C, D, E, hA, hB, hC, hD, hE, hs, hr⟩ := h
  exact ⟨A, B, E, D, C, hA, hB, hE, hD, hC, by linarith, by rw [hr]; module⟩

theorem circ_54_61 (N : NF29 x) : Circ4 x 5 4 6 1 := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hs, hr⟩ := circ_16_45 N
  exact ⟨d, c, b, a, hd, hc, hb, ha, by linarith, by rw [add_comm, ← hr]; module⟩

/-! ### The cells

`face` proves the facing side conditions from edge facts and the named facings in context. -/

local macro "face" F:term : tactic =>
  `(tactic| (intro t ht; fin_cases t <;> first
    | exact absurd ht (by decide)
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact edge_pos $F _ (by decide) (by decide)
    | exact edge_neg $F _ (by decide) (by decide)
    | exact Or.inr (Or.inr (edge_pos $F _ (by decide) (by decide)))
    | exact Or.inr (Or.inr (edge_neg $F _ (by decide) (by decide)))
    | assumption
    | exact Or.inr (Or.inr (by assumption))))

/-- **E03a with ties**: the facings of `E03aHyp` leave only the triple tie of `2, 5, 1` at `x 0 - x 3`. -/
theorem e03a_stratum (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (ha2 : N.a2 < 0)
    (h4 : ⟪(s0x_fac29 N.facets).N 4, x 0 - x 3⟫ < 0) (h5 : ⟪(s0x_fac29 N.facets).N 5, x 0 - x 3⟫ < 0) :
    Stratum x 0 3 2 5 1 := by
  refine tie44 (s0x_fac29 N.facets) hn 2 3 (by decide) (N.inj.ne (by decide))
    (circ5_of_dep (PL29.e03a_dep0 (s0x_fac29 N.facets) (PL29.ps23501_neg N ha2)) (-1) (by decide) 2 4 0 1 3
      (by decide) (by decide) (by decide))
    {0, 1} {2, 3, 4, 5} {0, 1, 2, 3} {4, 5, 6, 8}
    ⟨by decide, by unfold S0xCycUD; decide⟩ ⟨by decide, by unfold S0xCycUD; decide⟩ ?_ ?_ ?_ ?_
  all_goals face (s0x_fac29 N.facets)

/-- **E01 with ties.** -/
theorem e01_stratum (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (ha2 : N.a2 < 0)
    (h6 : ⟪(s0x_fac29 N.facets).N 6, x 0 - x 1⟫ < 0) (h8 : ⟪(s0x_fac29 N.facets).N 8, x 0 - x 1⟫ < 0) :
    Stratum x 0 1 2 5 3 := by
  refine tie44 (s0x_fac29 N.facets) hn 0 1 (by decide) (N.inj.ne (by decide))
    (circ5_of_dep (PL29.depA (s0x_fac29 N.facets) (PL29.sep123_05_of_nf N ha2)) (-1) (by decide) 2 4 0 3 1
      (by decide) (by decide) (by decide))
    {2, 3} {0, 1, 6, 8} {0, 1, 2, 3} {4, 5, 6, 8}
    ⟨by decide, by unfold S0xCycUD; decide⟩ ⟨by decide, by unfold S0xCycUD; decide⟩ ?_ ?_ ?_ ?_
  all_goals face (s0x_fac29 N.facets)

/-- **E24 with ties.** -/
theorem e24_stratum (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (hb0 : 0 < N.b0)
    (h1 : ⟪(s0x_fac29 N.facets).N 1, x 2 - x 4⟫ < 0) (h3 : ⟪(s0x_fac29 N.facets).N 3, x 2 - x 4⟫ < 0) :
    Stratum x 2 4 1 3 0 := by
  refine tie44 (s0x_fac29 N.facets) hn 4 6 (by decide) (N.inj.ne (by decide))
    (circ5_of_dep (PL29.depB (s0x_fac29 N.facets) (PL29.sep013_24_of_nf N hb0)) (-1) (by decide) 1 3 2 0 4
      (by decide) (by decide) (by decide))
    {0, 2} {1, 3, 4, 6} {0, 2, 4, 6} {1, 3, 5, 7}
    ⟨by decide, by unfold S0xCycUD; decide⟩ ⟨by decide, by unfold S0xCycUD; decide⟩ ?_ ?_ ?_ ?_
  all_goals face (s0x_fac29 N.facets)

/-- **E02a with ties.** -/
theorem e02a_stratum (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (hb0 : 0 < N.b0)
    (h5 : 0 < ⟪(s0x_fac29 N.facets).N 5, x 0 - x 2⟫) (h7 : 0 < ⟪(s0x_fac29 N.facets).N 7, x 0 - x 2⟫) :
    Stratum x 0 2 1 3 4 := by
  refine tie44 (s0x_fac29 N.facets) hn 0 2 (by decide) (N.inj.ne (by decide))
    (circ5_of_dep (PL29.e02a_dep0 (s0x_fac29 N.facets) (PL29.ps13402_neg N hb0)) (-1) (by decide) 1 3 0 4 2
      (by decide) (by decide) (by decide))
    {1, 3, 5, 7} {0, 2, 4, 6} {0, 2, 5, 7} {4, 6}
    ⟨by decide, by unfold S0xCycUD; decide⟩ ⟨by decide, by unfold S0xCycUD; decide⟩ ?_ ?_ ?_ ?_
  all_goals face (s0x_fac29 N.facets)

/-- **E24a2 with ties.** -/
theorem e24a2_stratum (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (ha2 : N.a2 < 0)
    (h1 : 0 < ⟪(s0x_fac29 N.facets).N 1, x 2 - x 4⟫) (h3 : 0 < ⟪(s0x_fac29 N.facets).N 3, x 2 - x 4⟫)
    (h8 : ⟪(s0x_fac29 N.facets).N 8, x 2 - x 4⟫ < 0) :
    Stratum x 2 4 1 3 5 := by
  refine tie44 (s0x_fac29 N.facets) hn 4 6 (by decide) (N.inj.ne (by decide))
    (circ5_of_dep (PL29.e24a2_dep0 (s0x_fac29 N.facets) (PL29.ps23514_pos N ha2)) 1 (by decide) 0 2 1 4 3
      (by decide) (by decide) (by decide))
    {0, 1, 2, 3} {4, 5, 6, 8} {1, 3, 4, 6} {5, 7, 8}
    ⟨by decide, by unfold S0xCycUD; decide⟩ ⟨by decide, by unfold S0xCycUD; decide⟩ ?_ ?_ ?_ ?_
  all_goals face (s0x_fac29 N.facets)

/-- **E15a2 with ties.** -/
theorem e15a2_stratum (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (hb0 : 0 < N.b0)
    (h2 : 0 < ⟪(s0x_fac29 N.facets).N 2, x 1 - x 5⟫) (h7 : 0 < ⟪(s0x_fac29 N.facets).N 7, x 1 - x 5⟫) :
    Stratum x 1 5 0 6 3 := by
  refine tie45 (w := 4) (s0x_fac29 N.facets) hn 1 5 (by decide) (N.inj.ne (by decide)) (circ_06_135 N hb0)
    (circ5_of_dep (PL29.e15a2_dep0 (s0x_fac29 N.facets) (PL29.ps13405_pos N hb0)) 1 (by decide) 0 3 1 2 4
      (by decide) (by decide) (by decide)) (circ_16_45 N)
    {0, 2, 4, 7} {1, 3, 5, 8} {1, 2, 5, 7} {3, 8}
    ⟨by decide, by unfold S0xCycUD; decide⟩ ⟨by decide, by unfold S0xCycUD; decide⟩ ?_ ?_ ?_ ?_
  all_goals face (s0x_fac29 N.facets)

theorem facing_rev {t : Fin 9} {F : S0xFac 9 s0x_S29 x} {i j : Fin 7} :
    ⟪F.N t, x j - x i⟫ = -⟪F.N t, x i - x j⟫ := by rw [← inner_neg_right, neg_sub]

/-- **E15a3 with ties.** -/
theorem e15a3_stratum (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (hb0 : 0 < N.b0)
    (h2 : 0 < ⟪(s0x_fac29 N.facets).N 2, x 1 - x 5⟫) (h6 : 0 < ⟪(s0x_fac29 N.facets).N 6, x 1 - x 5⟫)
    (h7 : ⟪(s0x_fac29 N.facets).N 7, x 1 - x 5⟫ < 0) : Stratum x 5 1 0 4 3 := by
  have h2' : ⟪(s0x_fac29 N.facets).N 2, x 5 - x 1⟫ < 0 := by rw [facing_rev]; linarith
  have h6' : ⟪(s0x_fac29 N.facets).N 6, x 5 - x 1⟫ < 0 := by rw [facing_rev]; linarith
  have h7' : 0 < ⟪(s0x_fac29 N.facets).N 7, x 5 - x 1⟫ := by rw [facing_rev]; linarith
  refine tie45 (w := 6) (s0x_fac29 N.facets) hn 1 5 (by decide) (N.inj.ne (by decide))
    (circ5_of_dep (PL29.e15a2_dep0 (s0x_fac29 N.facets) (PL29.ps13405_pos N hb0)) 1 (by decide) 0 3 4 2 1
      (by decide) (by decide) (by decide)) (circ_06_135 N hb0).swap (circ_54_61 N)
    {3, 7, 8} {1, 2, 5, 6} {1, 3, 5, 7} {0, 2, 4, 6}
    ⟨by decide, by unfold S0xCycUD; decide⟩ ⟨by decide, by unfold S0xCycUD; decide⟩ ?_ ?_ ?_ ?_
  all_goals face (s0x_fac29 N.facets)

/-- **E15a with ties.** -/
theorem e15a_stratum (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (hV : N.V < 0)
    (h2 : ⟪(s0x_fac29 N.facets).N 2, x 1 - x 5⟫ < 0) (h6 : ⟪(s0x_fac29 N.facets).N 6, x 1 - x 5⟫ < 0)
    (h7 : ⟪(s0x_fac29 N.facets).N 7, x 1 - x 5⟫ < 0) (hS : 0 < PL29.PlaneSide x 2 5 6 0 1) :
    Stratum x 5 1 0 4 2 := by
  have h2' : 0 < ⟪(s0x_fac29 N.facets).N 2, x 5 - x 1⟫ := by rw [facing_rev]; linarith
  have h6' : 0 < ⟪(s0x_fac29 N.facets).N 6, x 5 - x 1⟫ := by rw [facing_rev]; linarith
  have h7' : 0 < ⟪(s0x_fac29 N.facets).N 7, x 5 - x 1⟫ := by rw [facing_rev]; linarith
  refine tie45 (w := 6) (s0x_fac29 N.facets) hn 1 5 (by decide) (N.inj.ne (by decide))
    (circ5_of_dep (PL29.e15a_dep0 (s0x_fac29 N.facets) (PL29.ps24501_pos N hV)) 1 (by decide) 0 3 4 2 1
      (by decide) (by decide) (by decide))
    (circ5_of_dep (PL29.e15a_dep1 (s0x_fac29 N.facets) hS) 1 (by decide) 0 5 4 2 1
      (by decide) (by decide) (by decide)) (circ_54_61 N)
    {2, 3, 6, 7, 8} {0, 1, 4, 5} {1, 2, 5, 6} {0, 4}
    ⟨by decide, by unfold S0xCycUD; decide⟩ ⟨by decide, by unfold S0xCycUD; decide⟩ ?_ ?_ ?_ ?_
  all_goals face (s0x_fac29 N.facets)

/-! ### Facings as polynomials, the `E15a3` closure, the `1 < h0` slab -/

theorem facing_eq (N : NF29 x) (t : Fin 9) (i j : Fin 7) :
    ⟪(s0x_fac29 N.facets).N t, x i - x j⟫ = N.D ^ 2 * (slk N t j - slk N t i) := by
  rw [← (s0x_fac29 N.facets).hN, stageG_fval, stageG_fval]; ring

/-- The triple tie of `E15a3` forces `1 < s`, against its facing of 346: **no tie survives**. -/
theorem e15a3_closed (N : NF29 x) (hOB : OB6 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (hb0 : 0 < N.b0)
    (h2 : 0 < ⟪(s0x_fac29 N.facets).N 2, x 1 - x 5⟫) (h6 : 0 < ⟪(s0x_fac29 N.facets).N 6, x 1 - x 5⟫)
    (h7 : ⟪(s0x_fac29 N.facets).N 7, x 1 - x 5⟫ < 0) : False := by
  obtain ⟨-, e2, -, -, -, e4, -, -⟩ := e15a3_stratum N hn hb0 h2 h6 h7
  have hs : N.s < 1 := by
    rw [facing_eq] at h7
    have h := slk15_7 N
    have hD := stageG_D2pos N
    by_contra hh
    push Not at hh
    have : 0 ≤ N.D ^ 2 * (slk N 7 5 - slk N 7 1) := mul_nonneg hD.le (by rw [h]; linarith)
    linarith
  have hx : x 6 - x 1 = N.s • (x 4 - x 1) + N.t • (x 5 - x 1) := by
    rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
  have hx' : x 6 - x 4 = (N.s - 1) • (x 4 - x 1) + N.t • (x 5 - x 1) := by
    rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, hx]; module
  have k1 : ⟪x 4 - x 3, x 6 - x 4⟫ = (N.s - 1) * ⟪x 4 - x 3, x 4 - x 1⟫ := by
    rw [hx', inner_add_right, real_inner_smul_right, real_inner_smul_right, e2]; ring
  have k2 : 0 ≤ ⟪x 4 - x 3, x 6 - x 4⟫ := by rw [k1]; nlinarith
  have k3 : ⟪x 3 - x 6, x 4 - x 6⟫ = ⟪x 4 - x 3, x 6 - x 4⟫ + ⟪x 6 - x 4, x 6 - x 4⟫ := by
    rw [show x 3 - x 6 = -((x 4 - x 3) + (x 6 - x 4)) by abel, show x 4 - x 6 = -(x 6 - x 4) by abel,
      inner_neg_neg, inner_add_left]
  have k4 : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  linarith [hOB.1]

/-- For `1 < h0` both facings of `E03aHyp` hold, so a residual shape lies on the `E03a` stratum. -/
theorem e03a_stratum_of_h0 (N : NF29 x) (hD : StageGDomain N) (h0 : 1 < N.h0)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) : Stratum x 0 3 2 5 1 := by
  have hD2 := stageG_D2pos N
  refine e03a_stratum N hn hD.ha2 ?_ ?_
  · rw [facing_eq, slk_124, slk_124]
    simp only [Matrix.cons_val_zero, Matrix.cons_val, Fin.isValue]
    nlinarith [mul_pos hD.hb0 N.hh2, mul_pos (sub_pos.2 h0) (neg_pos.2 N.hb2),
      mul_pos hD2 (add_pos (mul_pos hD.hb0 N.hh2) (mul_pos (sub_pos.2 h0) (neg_pos.2 N.hb2)))]
  · rw [facing_eq, slk_1456, slk_1456]
    simp only [Matrix.cons_val_zero, Matrix.cons_val, Fin.isValue]
    nlinarith [mul_pos hD2 (sub_pos.2 h0)]

/-! ### Two strata exclude each other (no shape or OB6 hypothesis) -/

local macro "strata" h:ident h':ident : tactic =>
  `(tactic| (unfold Stratum at $h:ident $h':ident
             simp only [inner_sub_left, inner_sub_right, real_inner_comm (x 0) (x 1), real_inner_comm (x 0) (x 2), real_inner_comm (x 0) (x 3),
      real_inner_comm (x 0) (x 4), real_inner_comm (x 0) (x 5), real_inner_comm (x 0) (x 6),
      real_inner_comm (x 1) (x 2), real_inner_comm (x 1) (x 3), real_inner_comm (x 1) (x 4),
      real_inner_comm (x 1) (x 5), real_inner_comm (x 1) (x 6),
      real_inner_comm (x 2) (x 3), real_inner_comm (x 2) (x 4), real_inner_comm (x 2) (x 5), real_inner_comm (x 2) (x 6),
      real_inner_comm (x 3) (x 4), real_inner_comm (x 3) (x 5), real_inner_comm (x 3) (x 6),
      real_inner_comm (x 4) (x 5), real_inner_comm (x 4) (x 6),
      real_inner_comm (x 5) (x 6)] at $h:ident $h':ident
             obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := $h:ident
             obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := $h':ident
             linarith))

theorem not_e01_e24 (h : Stratum x 0 1 2 5 3) (h' : Stratum x 2 4 1 3 0) : False := by
  strata h h'

theorem not_e01_e15a2 (h : Stratum x 0 1 2 5 3) (h' : Stratum x 1 5 0 6 3) : False := by
  strata h h'

theorem not_e01_e02a (h : Stratum x 0 1 2 5 3) (h' : Stratum x 0 2 1 3 4) : False := by
  strata h h'

theorem not_e01_e15a (h : Stratum x 0 1 2 5 3) (h' : Stratum x 5 1 0 4 2) : False := by
  strata h h'

theorem not_e03a_e24 (h : Stratum x 0 3 2 5 1) (h' : Stratum x 2 4 1 3 0) : False := by
  strata h h'

theorem not_e03a_e15a2 (h : Stratum x 0 3 2 5 1) (h' : Stratum x 1 5 0 6 3) : False := by
  strata h h'

theorem not_e03a_e02a (h : Stratum x 0 3 2 5 1) (h' : Stratum x 0 2 1 3 4) : False := by
  strata h h'

theorem not_e03a_e15a (h : Stratum x 0 3 2 5 1) (h' : Stratum x 5 1 0 4 2) : False := by
  strata h h'

theorem not_e24_e15a (h : Stratum x 2 4 1 3 0) (h' : Stratum x 5 1 0 4 2) : False := by
  strata h h'

theorem not_e02a_e15a (h : Stratum x 0 2 1 3 4) (h' : Stratum x 5 1 0 4 2) : False := by
  strata h h'

theorem not_e24a2_e15a (h : Stratum x 2 4 1 3 5) (h' : Stratum x 5 1 0 4 2) : False := by
  strata h h'

/-- `E24` against `E15a2`: here the shape is used (`h2 ≥ 1 + c` from the metric, against the facing `g5 > 0`). -/
theorem not_e24_e15a2 (N : NF29 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (h : Stratum x 2 4 1 3 0)
    (h' : Stratum x 1 5 0 6 3) (h2 : 0 < ⟪(s0x_fac29 N.facets).N 2, x 1 - x 5⟫) : False := by
  have hg : 0 < N.a2 * (1 - N.h0) - N.a0 * (1 - N.h2) := by
    rw [facing_eq, slk_023, slk_023] at h2
    simp only [Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h2
    have := (mul_pos_iff_of_pos_left (stageG_D2pos N)).1 h2
    linarith
  -- w = x 3 - x 0
  have r2 : x 2 - x 1 = N.a2 • (x 4 - x 1) + N.b2 • (x 5 - x 1) + N.h2 • (x 3 - x 1) := by
    rw [N.x2, N.x1, N.x4, N.x5, N.x3]; simp only [nfP]; module
  have r2' := congrArg (fun z => ⟪z, x 3 - x 0⟫) r2
  simp only [inner_add_left, real_inner_smul_left] at r2'
  have hw : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have w5 : ⟪x 5 - x 1, x 3 - x 0⟫ = 0 ∧ ⟪x 2 - x 1, x 3 - x 0⟫ = ⟪x 4 - x 1, x 3 - x 0⟫ ∧
      ⟪x 3 - x 1, x 3 - x 0⟫ ≤ ⟪x 4 - x 1, x 3 - x 0⟫ ∧ 0 < ⟪x 3 - x 1, x 3 - x 0⟫ := by
    unfold Stratum at h h'
    simp only [inner_sub_left, inner_sub_right, real_inner_comm (x 0) (x 1), real_inner_comm (x 0) (x 2), real_inner_comm (x 0) (x 3),
      real_inner_comm (x 0) (x 4), real_inner_comm (x 0) (x 5), real_inner_comm (x 0) (x 6),
      real_inner_comm (x 1) (x 2), real_inner_comm (x 1) (x 3), real_inner_comm (x 1) (x 4),
      real_inner_comm (x 1) (x 5), real_inner_comm (x 1) (x 6),
      real_inner_comm (x 2) (x 3), real_inner_comm (x 2) (x 4), real_inner_comm (x 2) (x 5), real_inner_comm (x 2) (x 6),
      real_inner_comm (x 3) (x 4), real_inner_comm (x 3) (x 5), real_inner_comm (x 3) (x 6),
      real_inner_comm (x 4) (x 5), real_inner_comm (x 4) (x 6),
      real_inner_comm (x 5) (x 6)] at h h' hw ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h'
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨w5, w2, w3, w0⟩ := w5
  rw [w2, w5] at r2'
  have hh2 : 1 - N.a2 ≤ N.h2 := by
    by_contra hh
    push Not at hh
    nlinarith [mul_pos (sub_pos.2 hh) w0, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - N.a2) (sub_nonneg.2 w3)]
  have k1 : N.a0 * N.a2 ≤ -N.a0 * (N.h2 - 1) := by nlinarith [N.ha0]
  have k2 : 0 < N.a2 * (1 - N.h0 - N.a0) := by nlinarith
  have k3 : 1 - N.h0 - N.a0 < 0 := by
    by_contra hh
    push Not at hh
    nlinarith [mul_nonneg_of_nonpos_of_nonpos ha2.le (neg_nonpos.2 hh)]
  linarith [N.t345_0]

/-- `E03a` against `E24a2`, using `1 ≤ h0` (a facing of `E03a`). -/
theorem not_e03a_e24a2 (N : NF29 x) (hb0 : 0 < N.b0) (h0 : 1 ≤ N.h0) (h : Stratum x 0 3 2 5 1)
    (h' : Stratum x 2 4 1 3 5) : False := by
  have r0 : x 0 - x 1 = N.a0 • (x 4 - x 1) + N.b0 • (x 5 - x 1) + N.h0 • (x 3 - x 1) := by
    rw [N.x0, N.x1, N.x4, N.x5, N.x3]; simp only [nfP]; module
  have r0' := congrArg (fun z => ⟪z, x 5 - x 1⟫) r0
  simp only [inner_add_left, real_inner_smul_left] at r0'
  have hp : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have key : ⟪x 0 - x 1, x 5 - x 1⟫ = ⟪x 3 - x 1, x 5 - x 1⟫ ∧ ⟪x 4 - x 1, x 5 - x 1⟫ ≤ 0 ∧
      ⟪x 5 - x 1, x 5 - x 1⟫ ≤ ⟪x 3 - x 1, x 5 - x 1⟫ := by
    unfold Stratum at h h'
    simp only [inner_sub_left, inner_sub_right, real_inner_comm (x 0) (x 1), real_inner_comm (x 0) (x 2), real_inner_comm (x 0) (x 3),
      real_inner_comm (x 0) (x 4), real_inner_comm (x 0) (x 5), real_inner_comm (x 0) (x 6),
      real_inner_comm (x 1) (x 2), real_inner_comm (x 1) (x 3), real_inner_comm (x 1) (x 4),
      real_inner_comm (x 1) (x 5), real_inner_comm (x 1) (x 6),
      real_inner_comm (x 2) (x 3), real_inner_comm (x 2) (x 4), real_inner_comm (x 2) (x 5), real_inner_comm (x 2) (x 6),
      real_inner_comm (x 3) (x 4), real_inner_comm (x 3) (x 5), real_inner_comm (x 3) (x 6),
      real_inner_comm (x 4) (x 5), real_inner_comm (x 4) (x 6),
      real_inner_comm (x 5) (x 6)] at h h' ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h'
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨k1, k2, k3⟩ := key
  rw [k1] at r0'
  nlinarith [mul_nonneg_of_nonpos_of_nonpos N.ha0.le k2, mul_pos hb0 hp,
    mul_nonneg (sub_nonneg.2 h0) (hp.le.trans k3)]

/-- `E01` against `E24a2`, using the facing of 015 at `x 2 - x 4`. -/
theorem not_e01_e24a2 (N : NF29 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (h : Stratum x 0 1 2 5 3)
    (h' : Stratum x 2 4 1 3 5) (h1 : 0 < ⟪(s0x_fac29 N.facets).N 1, x 2 - x 4⟫) : False := by
  have hg : 0 < N.h0 + N.a0 * N.h2 - N.a2 * N.h0 := by
    rw [facing_eq, slk_015, slk_015] at h1
    simp only [Matrix.cons_val, Fin.isValue] at h1
    have := (mul_pos_iff_of_pos_left (stageG_D2pos N)).1 h1
    linarith
  have r0 : x 0 - x 1 = N.a0 • (x 4 - x 1) + N.b0 • (x 5 - x 1) + N.h0 • (x 3 - x 1) := by
    rw [N.x0, N.x1, N.x4, N.x5, N.x3]; simp only [nfP]; module
  have r2 : x 2 - x 1 = N.a2 • (x 4 - x 1) + N.b2 • (x 5 - x 1) + N.h2 • (x 3 - x 1) := by
    rw [N.x2, N.x1, N.x4, N.x5, N.x3]; simp only [nfP]; module
  have r0' := congrArg (fun z => ⟪z, x 3 - x 5⟫) r0
  have r2' := congrArg (fun z => ⟪z, x 3 - x 5⟫) r2
  simp only [inner_add_left, real_inner_smul_left] at r0' r2'
  have hw : 0 < ⟪x 3 - x 5, x 3 - x 5⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have key : ⟪x 0 - x 1, x 3 - x 5⟫ = 0 ∧ ⟪x 2 - x 1, x 3 - x 5⟫ = ⟪x 4 - x 1, x 3 - x 5⟫ ∧
      0 ≤ ⟪x 5 - x 1, x 3 - x 5⟫ ∧ 0 < ⟪x 3 - x 1, x 3 - x 5⟫ := by
    unfold Stratum at h h'
    simp only [inner_sub_left, inner_sub_right, real_inner_comm (x 0) (x 1), real_inner_comm (x 0) (x 2), real_inner_comm (x 0) (x 3),
      real_inner_comm (x 0) (x 4), real_inner_comm (x 0) (x 5), real_inner_comm (x 0) (x 6),
      real_inner_comm (x 1) (x 2), real_inner_comm (x 1) (x 3), real_inner_comm (x 1) (x 4),
      real_inner_comm (x 1) (x 5), real_inner_comm (x 1) (x 6),
      real_inner_comm (x 2) (x 3), real_inner_comm (x 2) (x 4), real_inner_comm (x 2) (x 5), real_inner_comm (x 2) (x 6),
      real_inner_comm (x 3) (x 4), real_inner_comm (x 3) (x 5), real_inner_comm (x 3) (x 6),
      real_inner_comm (x 4) (x 5), real_inner_comm (x 4) (x 6),
      real_inner_comm (x 5) (x 6)] at h h' hw ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h'
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨k1, k2, k3, k4⟩ := key
  rw [k1] at r0'
  rw [k2] at r2'
  have e : ⟪x 3 - x 1, x 3 - x 5⟫ * (N.h0 + N.a0 * N.h2 - N.a2 * N.h0) +
      ⟪x 5 - x 1, x 3 - x 5⟫ * (N.a0 * N.b2 + (1 - N.a2) * N.b0) = 0 := by
    linear_combination -(1 - N.a2) * r0' - N.a0 * r2'
  have e1 := mul_pos k4 hg
  have e2 : 0 ≤ ⟪x 5 - x 1, x 3 - x 5⟫ * (N.a0 * N.b2 + (1 - N.a2) * N.b0) :=
    mul_nonneg k3 (by nlinarith [mul_pos_of_neg_of_neg N.ha0 N.hb2, mul_pos (by linarith : 0 < 1 - N.a2) hb0])
  linarith

/-! ### The slab `1 < h0` -/

/-- At `s = 1` (facet 346 edge-on too) the 5-rim `0 1 4 6 3` closes the `E03a` stratum when `g5 > 0`. -/
theorem e03a_s_one (N : NF29 x) (hb0 : 0 < N.b0) (hs : N.s = 1) (hg : 0 < g5 N)
    (h : Stratum x 0 3 2 5 1) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  have hD := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  have z1 : ⟪F.N 1, x 1 - x 5⟫ = 0 := edge_zero F 1 (by decide) (by decide)
  have z5 : ⟪F.N 5, x 1 - x 5⟫ = 0 := edge_zero F 5 (by decide) (by decide)
  have z7 : ⟪F.N 7, x 1 - x 5⟫ = 0 := by rw [hF, facing_eq, slk15_7, hs]; ring
  have p2 : 0 < ⟪F.N 2, x 1 - x 5⟫ := by rw [hF, facing_eq, slk15_2]; exact mul_pos hD hg
  obtain ⟨ε, hε, he⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < 1 - ε * (-N.a0 - N.h0) := by
    refine ⟨1 / (|-N.a0 - N.h0| + 1), by positivity, ?_⟩
    have h1 : 0 < |-N.a0 - N.h0| + 1 := by positivity
    rw [sub_pos, div_mul_eq_mul_div, one_mul, div_lt_one h1]
    linarith [le_abs_self (-N.a0 - N.h0)]
  have e1 : ⟪F.N 1, (x 4 - x 1) + ε • (x 0 - x 1)⟫ < 0 := by
    rw [inner_add_right, real_inner_smul_right, edge_zero F 1 (i := 0) (j := 1) (by decide) (by decide)]
    linarith [edge_neg F 1 (i := 4) (j := 1) (by decide) (by decide)]
  have e5 : ⟪F.N 5, (x 4 - x 1) + ε • (x 0 - x 1)⟫ < 0 := by
    rw [inner_add_right, real_inner_smul_right, edge_zero F 5 (i := 4) (j := 1) (by decide) (by decide)]
    nlinarith [edge_neg F 5 (i := 0) (j := 1) (by decide) (by decide)]
  have e7 : 0 < ⟪F.N 7, (x 4 - x 1) + ε • (x 0 - x 1)⟫ := by
    rw [inner_add_right, real_inner_smul_right, hF, facing_eq, facing_eq, slk_346, slk_346, slk_346]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, hs]
    have := mul_pos hD (mul_pos N.ht he)
    linarith
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![0, 1, 4, 6, 3] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![0, 1, 4, 6, 3] : Fin 5 → Fin 7) := by decide
        exact h) (U := {0, 2, 4, 7}) (Dn := {1, 3, 5, 8})
    (by unfold S0xCycUD; decide) (x 1 - x 5) ((x 4 - x 1) + ε • (x 0 - x 1)) 0
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl (edge_pos F _ (by decide) (by decide))
        | exact Or.inl p2
        | exact Or.inr ⟨z7, Or.inl e7⟩)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl (neg_pos.2 (edge_neg F _ (by decide) (by decide)))
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z1, Or.inl (neg_pos.2 e1)⟩
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z5, Or.inl (neg_pos.2 e5)⟩)
  -- depths along `x 1 - x 5`
  have hlt : ⟪x 5, x 1 - x 5⟫ < ⟪x 1, x 1 - x 5⟫ := forced_edge (N.inj.ne (by decide))
  have key : ⟪x 0, x 1 - x 5⟫ = ⟪x 3, x 1 - x 5⟫ ∧ ⟪x 3, x 1 - x 5⟫ ≤ ⟪x 5, x 1 - x 5⟫ := by
    unfold Stratum at h
    simp only [inner_sub_left, inner_sub_right, real_inner_comm (x 0) (x 1), real_inner_comm (x 0) (x 2), real_inner_comm (x 0) (x 3),
      real_inner_comm (x 0) (x 4), real_inner_comm (x 0) (x 5), real_inner_comm (x 0) (x 6),
      real_inner_comm (x 1) (x 2), real_inner_comm (x 1) (x 3), real_inner_comm (x 1) (x 4),
      real_inner_comm (x 1) (x 5), real_inner_comm (x 1) (x 6),
      real_inner_comm (x 2) (x 3), real_inner_comm (x 2) (x 4), real_inner_comm (x 2) (x 5), real_inner_comm (x 2) (x 6),
      real_inner_comm (x 3) (x 4), real_inner_comm (x 3) (x 5), real_inner_comm (x 3) (x 6),
      real_inner_comm (x 4) (x 5), real_inner_comm (x 4) (x 6),
      real_inner_comm (x 5) (x 6)] at h ⊢
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
    constructor <;> linarith
  obtain ⟨k0, k3⟩ := key
  have k4 : ⟪x 3, x 1 - x 5⟫ < ⟪x 4, x 1 - x 5⟫ := by
    obtain ⟨A, B, C, D, E, hA, hB, hC, hD', hE, hsum, hr⟩ :=
      circ5_of_dep (PL29.e15a2_dep0 F (PL29.ps13405_pos N hb0)) 1 (by decide) 0 3 1 2 4
        (by decide) (by decide) (by decide)
    by_contra hh
    push Not at hh
    exact five_lo hA hB hC hD' hE hsum (rel5 hr (x 1 - x 5)) k0.le hh k3 le_rfl hlt
  have k6 : ⟪x 3, x 1 - x 5⟫ < ⟪x 6, x 1 - x 5⟫ := by
    obtain ⟨A, B, C, D, E, hA, hB, hC, hD', hE, hsum, hr⟩ := circ_06_135 N hb0
    by_contra hh
    push Not at hh
    exact five_lo hA hB hC hD' hE hsum (rel5 hr (x 1 - x 5)) k0.le hh k3 le_rfl hlt
  have k46 : ⟪x 6, x 1 - x 5⟫ < ⟪x 4, x 1 - x 5⟫ := by
    have r6 : x 6 = x 4 - N.t • (x 1 - x 5) := by
      rw [N.x6, N.x1, N.x4, N.x5, hs]; simp only [nfP]; module
    have hp : 0 < ⟪x 1 - x 5, x 1 - x 5⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
    rw [r6, inner_sub_left, real_inner_smul_left]
    linarith [mul_pos N.ht hp]
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have m1 : ⟪x _, x 1 - x 5⟫ ≤ ⟪x _, x 1 - x 5⟫ := key_base m1
      have m2 : ⟪x _, x 1 - x 5⟫ ≤ ⟪x _, x 1 - x 5⟫ := key_base m2
      have m3 : ⟪x _, x 1 - x 5⟫ ≤ ⟪x _, x 1 - x 5⟫ := key_base m3
      have m4 : ⟪x _, x 1 - x 5⟫ ≤ ⟪x _, x 1 - x 5⟫ := key_base m4
      simp at m1 m2 m3 m4
      linarith

/-- **Slab `1 < h0`.**  On the Stage G domain with no lex leaf, the shape is on the `E03a` stratum and either `g5 ≤ 0`
or (`s < 1` and `1 - a2 ≤ h2`).  (`live_pairs` with `liveE03a_iff` excludes five more facing patterns.) -/
theorem slab_h0 (N : NF29 x) (hD : StageGDomain N) (h0 : 1 < N.h0)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    Stratum x 0 3 2 5 1 ∧ (g5 N ≤ 0 ∨ (N.s < 1 ∧ 1 - N.a2 ≤ N.h2)) := by
  have h := e03a_stratum_of_h0 N hD h0 hn
  refine ⟨h, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨hg, hc⟩ := hc
  have hD2 := stageG_D2pos N
  have f2 : 0 < ⟪(s0x_fac29 N.facets).N 2, x 1 - x 5⟫ := by
    rw [facing_eq, slk15_2]; exact mul_pos hD2 hg
  rcases lt_trichotomy N.s 1 with hs | hs | hs
  · refine e15a3_closed N hD.hOB hn hD.hb0 f2 ?_ ?_
    · rw [facing_eq, slk15_6]
      refine mul_pos hD2 ?_
      have := hc hs
      unfold StageGL5.gH; linarith
    · rw [facing_eq, slk15_7]; nlinarith
  · exact hn (e03a_s_one N hD.hb0 hs hg h)
  · exact not_e03a_e15a2 h (e15a2_stratum N hn hD.hb0 f2
      (by rw [facing_eq, slk15_7]; exact mul_pos hD2 (sub_pos.2 hs)))

/-- **The slab `1 < h0`, `h2 ≤ 1` is closed.** -/
theorem slab_h0_h2 (N : NF29 x) (hD : StageGDomain N) (h0 : 1 < N.h0) (h2 : N.h2 ≤ 1)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) : False := by
  rcases (slab_h0 N hD h0 hn).2 with h | ⟨-, h⟩
  · unfold g5 at h
    nlinarith [mul_pos (neg_pos.2 hD.ha2) (sub_pos.2 h0), mul_nonneg (neg_pos.2 N.ha0).le (sub_nonneg.2 h2)]
  · linarith [hD.ha2]

/-- **Cell W** (`g5 > 0`, `1 - a2 - h2 > 0`, `s < 1`): contains `CellT1` and `CellV`, without `h0 ≤ 1` / `t < 1`. -/
theorem cellW_closed (N : NF29 x) (hOB : OB6 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (hb0 : 0 < N.b0)
    (hg : 0 < g5 N) (hH : N.a2 + N.h2 < 1) (hs : N.s < 1) : False := by
  have hD2 := stageG_D2pos N
  refine e15a3_closed N hOB hn hb0 ?_ ?_ ?_
  · rw [facing_eq, slk15_2]; exact mul_pos hD2 hg
  · rw [facing_eq, slk15_6]; exact mul_pos hD2 (by unfold StageGL5.gH; linarith)
  · rw [facing_eq, slk15_7]; nlinarith

/-! ### At most one live cell -/

/-- The facings of the cells, without any depth condition (shape only). -/
def LiveE01 (N : NF29 x) : Prop :=
  ⟪(s0x_fac29 N.facets).N 6, x 0 - x 1⟫ < 0 ∧ ⟪(s0x_fac29 N.facets).N 8, x 0 - x 1⟫ < 0
/-- See `LiveE01`; for a type-29 shape with `0 < b0` this is `1 < h0`. -/
def LiveE03a (N : NF29 x) : Prop :=
  ⟪(s0x_fac29 N.facets).N 4, x 0 - x 3⟫ < 0 ∧ ⟪(s0x_fac29 N.facets).N 5, x 0 - x 3⟫ < 0
/-- See `LiveE01`. -/
def LiveE24 (N : NF29 x) : Prop :=
  ⟪(s0x_fac29 N.facets).N 1, x 2 - x 4⟫ < 0 ∧ ⟪(s0x_fac29 N.facets).N 3, x 2 - x 4⟫ < 0
/-- See `LiveE01`; this is `0 < g5` and `1 < s`. -/
def LiveE15a2 (N : NF29 x) : Prop :=
  0 < ⟪(s0x_fac29 N.facets).N 2, x 1 - x 5⟫ ∧ 0 < ⟪(s0x_fac29 N.facets).N 7, x 1 - x 5⟫
/-- See `LiveE01`. -/
def LiveE02a (N : NF29 x) : Prop :=
  0 < ⟪(s0x_fac29 N.facets).N 5, x 0 - x 2⟫ ∧ 0 < ⟪(s0x_fac29 N.facets).N 7, x 0 - x 2⟫
/-- See `LiveE01`. -/
def LiveE24a2 (N : NF29 x) : Prop :=
  0 < ⟪(s0x_fac29 N.facets).N 1, x 2 - x 4⟫ ∧ 0 < ⟪(s0x_fac29 N.facets).N 3, x 2 - x 4⟫ ∧
    ⟪(s0x_fac29 N.facets).N 8, x 2 - x 4⟫ < 0
/-- See `LiveE01`. -/
def LiveE15a (N : NF29 x) : Prop :=
  ⟪(s0x_fac29 N.facets).N 2, x 1 - x 5⟫ < 0 ∧ ⟪(s0x_fac29 N.facets).N 6, x 1 - x 5⟫ < 0 ∧
    ⟪(s0x_fac29 N.facets).N 7, x 1 - x 5⟫ < 0 ∧ 0 < PL29.PlaneSide x 2 5 6 0 1

/-- The facings of `E03a` hold exactly for `1 < h0`. -/
theorem liveE03a_iff (N : NF29 x) (hb0 : 0 < N.b0) : LiveE03a N ↔ 1 < N.h0 := by
  have hD := stageG_D2pos N
  unfold LiveE03a
  rw [facing_eq, facing_eq, slk_124, slk_124, slk_1456, slk_1456]
  simp only [Matrix.cons_val_zero, Matrix.cons_val, Fin.isValue]
  constructor
  · rintro ⟨-, h⟩
    by_contra hh
    push Not at hh
    nlinarith [mul_nonneg hD.le (sub_nonneg.2 hh)]
  · intro h
    refine ⟨?_, by nlinarith [mul_pos hD (sub_pos.2 h)]⟩
    nlinarith [mul_pos hD (add_pos (mul_pos hb0 N.hh2) (mul_pos (sub_pos.2 h) (neg_pos.2 N.hb2)))]

/-- The facings of `E15a2` are `0 < g5` and `1 < s`. -/
theorem liveE15a2_iff (N : NF29 x) : LiveE15a2 N ↔ 0 < g5 N ∧ 1 < N.s := by
  have hD := stageG_D2pos N
  unfold LiveE15a2
  rw [facing_eq, facing_eq, slk15_2, slk15_7, mul_pos_iff_of_pos_left hD, mul_pos_iff_of_pos_left hD, sub_pos]

/-- **Two live cells close the shape** (14 of the pairs; NOT covered: `E01`+`E03a`, `E02a`+`E24`, `E02a`+`E24a2`,
`E15a2`+`E24a2`). -/
theorem live_pairs (N : NF29 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hV : N.V < 0)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    (LiveE01 N → ¬ LiveE24 N ∧ ¬ LiveE15a2 N ∧ ¬ LiveE02a N ∧ ¬ LiveE15a N ∧ ¬ LiveE24a2 N) ∧
    (LiveE03a N → ¬ LiveE24 N ∧ ¬ LiveE15a2 N ∧ ¬ LiveE02a N ∧ ¬ LiveE15a N ∧ ¬ LiveE24a2 N) ∧
    (LiveE24 N → ¬ LiveE15a2 N ∧ ¬ LiveE15a N) ∧
    (LiveE15a N → ¬ LiveE02a N ∧ ¬ LiveE24a2 N) := by
  have s01 : LiveE01 N → Stratum x 0 1 2 5 3 := fun h => e01_stratum N hn ha2 h.1 h.2
  have s03 : LiveE03a N → Stratum x 0 3 2 5 1 := fun h => e03a_stratum N hn ha2 h.1 h.2
  have s24 : LiveE24 N → Stratum x 2 4 1 3 0 := fun h => e24_stratum N hn hb0 h.1 h.2
  have s15 : LiveE15a2 N → Stratum x 1 5 0 6 3 := fun h => e15a2_stratum N hn hb0 h.1 h.2
  have s02 : LiveE02a N → Stratum x 0 2 1 3 4 := fun h => e02a_stratum N hn hb0 h.1 h.2
  have s42 : LiveE24a2 N → Stratum x 2 4 1 3 5 := fun h => e24a2_stratum N hn ha2 h.1 h.2.1 h.2.2
  have s5a : LiveE15a N → Stratum x 5 1 0 4 2 := fun h => e15a_stratum N hn hV h.1 h.2.1 h.2.2.1 h.2.2.2
  have h03 : LiveE03a N → 1 ≤ N.h0 := fun h => ((liveE03a_iff N hb0).1 h).le
  refine ⟨fun h => ⟨?_, ?_, ?_, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_, ?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;>
    intro h'
  exacts [not_e01_e24 (s01 h) (s24 h'), not_e01_e15a2 (s01 h) (s15 h'), not_e01_e02a (s01 h) (s02 h'),
    not_e01_e15a (s01 h) (s5a h'), not_e01_e24a2 N ha2 hb0 (s01 h) (s42 h') h'.1,
    not_e03a_e24 (s03 h) (s24 h'), not_e03a_e15a2 (s03 h) (s15 h'), not_e03a_e02a (s03 h) (s02 h'),
    not_e03a_e15a (s03 h) (s5a h'), not_e03a_e24a2 N hb0 (h03 h) (s03 h) (s42 h'),
    not_e24_e15a2 N ha2 hb0 (s24 h) (s15 h') h'.1, not_e24_e15a (s24 h) (s5a h'),
    not_e02a_e15a (s02 h') (s5a h), not_e24a2_e15a (s42 h') (s5a h)]

end Minimality.EdgeTie
