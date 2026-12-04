module

public import Minimality.Type24QuadCell
public import Minimality.Type24ViewGen
public import Minimality.GenQuadCross
public import Minimality.RimFromSigns

/-!
# Type24OB1Quad603

Metric-free lex letter for type 24, OB1 side: the edge view along (x6 - x4, x4 - x0, x4 - x3) has the quadrilateral facet 0345 as its only down facet when facets 012, 025, 235 rise along x6 - x4 (lexAny_of_quad603), with the general form q603_lexAny (any basis depth map whose only lex-down facet is 3). Rim = quad 0 4 3 5 by crossing diagonals.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Z0 Minimality.LexCell
open scoped RealInnerProductSpace

namespace Minimality.T24

private theorem q603_inner3 (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

private theorem q603_sq0 (u v w : ℝ) (h : u ^ 2 + v ^ 2 + w ^ 2 = 0) : u = 0 ∧ v = 0 ∧ w = 0 :=
  ⟨by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w], by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w],
    by nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg w]⟩

/-- `b` is not in the plane spanned by `n, m` when `N ⊥ n, m`, `N·b ≠ 0`, and `n, m` independent
(witnessed by `M ⊥ n`, `M·m ≠ 0`, `n ≠ 0`). -/
theorem q603_det_ne (b n m N M : ℝ³) (hn : ⟪N, n⟫ = 0) (hm : ⟪N, m⟫ = 0) (hb : ⟪N, b⟫ ≠ 0)
    (hMn : ⟪M, n⟫ = 0) (hMm : ⟪M, m⟫ ≠ 0) (hn0 : n ≠ 0) : Split.det3 b n m ≠ 0 := by
  intro hd
  simp only [q603_inner3] at hn hm hb hMn hMm
  have hn0' : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 ≠ 0 := by
    intro h
    obtain ⟨h0, h1, h2⟩ := q603_sq0 _ _ _ h
    apply hn0
    ext i; fin_cases i <;> simp [h0, h1, h2]
  have hNN : N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2 ≠ 0 := by
    intro h
    obtain ⟨h0, h1, h2⟩ := q603_sq0 _ _ _ h
    apply hb; rw [h0, h1, h2]; ring
  have key : Split.det3 n m N * (N 0 * b 0 + N 1 * b 1 + N 2 * b 2) =
      Split.det3 n m b * (N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2) := by
    simp only [Split.det3]
    linear_combination (((b 1 * m 2 - b 2 * m 1) * N 0 + (b 2 * m 0 - b 0 * m 2) * N 1 +
      (b 0 * m 1 - b 1 * m 0) * N 2)) * hn +
      (((n 1 * b 2 - n 2 * b 1) * N 0 + (n 2 * b 0 - n 0 * b 2) * N 1 +
      (n 0 * b 1 - n 1 * b 0) * N 2)) * hm
  have hD : Split.det3 n m N = 0 := by
    have e : Split.det3 n m b = 0 := by rw [← hd]; simp only [Split.det3]; ring
    rw [e, zero_mul] at key
    rcases mul_eq_zero.1 key with h | h
    · exact h
    · exact absurd h hb
  have gram : Split.det3 n m N ^ 2 =
      (N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2) * ((n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2) -
        (n 0 * m 0 + n 1 * m 1 + n 2 * m 2) ^ 2) := by
    simp only [Split.det3]
    linear_combination (2 * (n 0 * m 0 + n 1 * m 1 + n 2 * m 2) * (N 0 * m 0 + N 1 * m 1 + N 2 * m 2) -
        (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2) * (N 0 * n 0 + N 1 * n 1 + N 2 * n 2)) * hn +
      (-(n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * (N 0 * m 0 + N 1 * m 1 + N 2 * m 2)) * hm
  rw [hD, show (0 : ℝ) ^ 2 = 0 by norm_num] at gram
  have hG : (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * (m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2) -
      (n 0 * m 0 + n 1 * m 1 + n 2 * m 2) ^ 2 = 0 := by
    rcases mul_eq_zero.1 gram.symm with h | h
    · exact absurd h hNN
    · exact h
  set mm := m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 with hmm
  set nm := n 0 * m 0 + n 1 * m 1 + n 2 * m 2 with hnm
  have hw : (mm * n 0 - nm * m 0) ^ 2 + (mm * n 1 - nm * m 1) ^ 2 + (mm * n 2 - nm * m 2) ^ 2 = 0 := by
    have : (mm * n 0 - nm * m 0) ^ 2 + (mm * n 1 - nm * m 1) ^ 2 + (mm * n 2 - nm * m 2) ^ 2 =
        mm * ((n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * mm - nm ^ 2) := by
      simp only [hmm, hnm]; ring
    rw [this, hG, mul_zero]
  obtain ⟨w0, w1, w2⟩ := q603_sq0 _ _ _ hw
  have hMw : nm * (M 0 * m 0 + M 1 * m 1 + M 2 * m 2) = 0 := by
    linear_combination (-1 : ℝ) * (M 0 * w0 + M 1 * w1 + M 2 * w2) + mm * hMn
  have hnm0 : nm = 0 := by
    rcases mul_eq_zero.1 hMw with h | h
    · exact h
    · exact absurd h hMm
  rw [hnm0] at hG
  have : mm = 0 := by
    have h2 : (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * mm = 0 := by linear_combination hG
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hn0'
    · exact h
  obtain ⟨m0, m1, m2⟩ := q603_sq0 _ _ _ this
  apply hMm; rw [m0, m1, m2]; ring

/-! ### Crossing of the quad diagonals -/

private theorem q603_swap1 {p q r s : ℝ³} (h : GenQuad.CrossOf p q r s) : GenQuad.CrossOf q p r s := by
  obtain ⟨l, m, a, b, c, d, e⟩ := h
  refine ⟨1 - l, m, by linarith, by linarith, c, d, ?_⟩
  rw [← e]; simp only [sub_smul, one_smul, sub_sub_cancel]; abel

private theorem q603_swap2 {p q r s : ℝ³} (h : GenQuad.CrossOf p q r s) : GenQuad.CrossOf p q s r :=
  GenQuad.crossOf_symm (q603_swap1 (GenQuad.crossOf_symm h))

theorem q603_cross {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : GenQuad.CrossOf (x 0) (x 3) (x 5) (x 4) := by
  obtain ⟨s, t, hs, ht, hst, hq⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hst0 : 0 < s + t := by linarith
  refine ⟨1 - 1 / (s + t), t / (s + t), ?_, ?_, ?_, ?_, ?_⟩
  · have : 1 / (s + t) < 1 := (div_lt_one hst0).2 hst
    linarith
  · have : 0 < 1 / (s + t) := by positivity
    linarith
  · positivity
  · rw [div_lt_one hst0]; linarith
  · have hx3 : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by
      calc x 3 = x 0 + (x 3 - x 0) := by abel
        _ = _ := by rw [hq]; abel
    ext i
    have hi := congrArg (fun v => v i) hx3
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hi ⊢
    rw [hi]
    field_simp
    ring

/-- The rim cycle `0 4 3 5` (the quadrilateral facet `0345`). -/
def q603C : ZMod 4 → Fin 7 := ![0, 4, 3, 5]

theorem q603C_inj : Function.Injective q603C := by decide

/-- Rim of the quadrilateral `0345` at any depth map that separates `x 0` from `x 4`... : all four
alternating quadruples hold by the crossing diagonals `03`, `54`; needs `b, d1, d2` a basis. -/
theorem q603_rim {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {b d1 d2 : ℝ³}
    (hdet : Split.det3 b d1 d2 ≠ 0) :
    RobUniLex fun i => (⟪x (q603C i), b⟫, ⟪x (q603C i), d1⟫, ⟪x (q603C i), d2⟫) := by
  have hX := q603_cross F
  have hinj := Minimality.H24.SAT.inj_of_fac F
  apply GenQuad.robUniLex_of_clauses (p := fun i => x (q603C i))
  intro B b' c' d' h1 h2 h3 h4
  have e1 : b' = 1 := by omega
  have e2 : c' = 2 := by omega
  have e3 : d' = 3 := by omega
  subst e1 e2 e3
  have ne : ∀ i j : Fin 7, i ≠ j → x i ≠ x j := fun i j h hh => h (hinj hh)
  fin_cases B
  · exact (GenQuad.lexClause_of_crossOf (q603_swap1 (GenQuad.crossOf_symm hX)) hdet (ne 4 0 (by decide))).1
  · exact (GenQuad.lexClause_of_crossOf (q603_swap1 (q603_swap2 hX)) hdet (ne 3 4 (by decide))).1
  · exact (GenQuad.lexClause_of_crossOf (q603_swap2 (GenQuad.crossOf_symm hX)) hdet (ne 5 3 (by decide))).1
  · exact (GenQuad.lexClause_of_crossOf hX hdet (ne 0 5 (by decide))).1

theorem q603C_cyc : S0xCycUD s0x_S24 q603C {0, 1, 2, 4, 5, 6, 7, 8} {3} := by decide

/-- **General quad-cell lex view**: any depth map `(b, d1, d2)` that is a basis and for which facet `3`
(the quadrilateral `0345`) is the only lex-down facet gives `LexAny`; the rim is the quad `0 4 3 5`. -/
theorem q603_lexAny {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {b d1 d2 : ℝ³}
    (hdet : Split.det3 b d1 d2 ≠ 0)
    (hU : ∀ t ∈ ({0, 1, 2, 4, 5, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d1⟫ ⟪F.N t, d2⟫)
    (hD : LexPos3 (-⟪F.N 3, b⟫) (-⟪F.N 3, d1⟫) (-⟪F.N 3, d2⟫)) : Gen.LexAny F :=
  ⟨4, inferInstance, q603C, {0, 1, 2, 4, 5, 6, 7, 8}, {3}, b, d1, d2, le_rfl, q603C_inj, q603C_cyc, hU,
    fun t ht => by rw [Finset.mem_singleton.1 ht]; exact hD, q603_rim F hdet⟩

/-- The depth map `(x6 - x4, x4 - x0, x4 - x3)` is a basis (6 is off the facet `0345`). -/
theorem q603_det {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Split.det3 (x 6 - x 4) (x 4 - x 0) (x 4 - x 3) ≠ 0 := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  refine q603_det_ne _ _ _ (F.N 3) (F.N 4) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide), sub_self]
  · rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 3 (by decide), sub_self]
  · rw [F.inner_sub, F.zero 3 4 (by decide)]; have := F.neg 3 6 (by decide); intro h; linarith
  · rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 0 (by decide), sub_self]
  · rw [F.inner_sub, F.zero 4 4 (by decide)]; have := F.neg 4 3 (by decide); intro h; linarith
  · exact sub_ne_zero.2 fun h => absurd (hinj h) (by decide)

/-- **B3 >= 1 edge view `4:603:+--`**: if the facets `012`, `025`, `235` rise along `x6 - x4`, the lex view
along `(x6 - x4, x4 - x0, x4 - x3)` has the quad `0345` as its only down facet, hence `LexAny`. -/
theorem lexAny_of_quad603 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < ⟪F.N 0, x 6 - x 4⟫) (h2 : 0 < ⟪F.N 2, x 6 - x 4⟫) (h6 : 0 < ⟪F.N 6, x 6 - x 4⟫) :
    Gen.LexAny F := by
  have hR : RobUniLex fun i => ViewGen.lexZ F ![.pair 6 4, .pair 4 0, .pair 4 3] (fun _ => 0) (q603C i) := by
    have := q603_rim F (q603_det F)
    exact this
  exact ViewGen.lexAny_of_view_R F ![.pair 6 4, .pair 4 0, .pair 4 3] (fun _ => 0) q603C
    {0, 1, 2, 4, 5, 6, 7, 8} {3} [(0, 0, .pos), (2, 0, .pos), (6, 0, .pos)] ⟨h0, h2, h6⟩ [] trivial
    (by decide) hR

end Minimality.T24
