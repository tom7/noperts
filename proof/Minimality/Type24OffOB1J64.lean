module

public import Minimality.Type24OffOB1K0

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the obtuse `64` tie by two face-on views (job OSPEC29)

nopert229 notes/OPENSPECIAL-STRATEGY.md section 2q.  On the adjacent S2 tie `64` (`x 6 - x 4 ⊥ e4, e5`, so
`x 6 - x 4 ∥ N3`) every level-1 sign of a face-on view `(N3, ., .)` is a vertex difference:

  `P ⟪N t, N3⟫ = Q (f_t(x 4) - f_t(x 6))` with `P, Q > 0` (`j64_lvl1`, Gram identities along `e4, e5`),

so the facets through `6` but not `4` (`016 126 236`) are down, `046 346` edge-on, and the three free signs are
`Δt = f_t(x 4) - f_t(x 6)` for `012 025 235`.  A vertex-fan identity at `0` (no tie needed, `j64_phi`):

  `c2 Δ025 - c0 Δ012 = c1 f016(x 4) - c3 f0345(x 6) < 0` (`c0, c2, c3 < 0 < c1` products of facet values),

so `012` up forces `025` up (the front facets at `0` are contiguous).  With the angle `0 4 3` obtuse:

* `Δ235 > 0` (or `= 0` with the angle `4 3 5` acute): the face-on view `(N3, bB2, x 0 - x 4)` of `J64ViewOK` is a lex
  cell, every facet sign and the rim derived (`j64ViewOK_of_tie`);
* `Δ235 < 0` (or `= 0` with `025` up): the face-on view `(N3, x 3 - x 4, x 0 - x 4)` along the edge `4 3` is a lex
  cell (`lexAny_of_j64V2`, rims `0 4 3 5 2`, `0 4 3 5 2 1`, `0 4 3 5`, `0 1 2 3 4`, `0 2 3 4`): in it `046` is down at
  level 2 (`f046(x 3) < 0`), `346` at level 3 (`f346(x 0) < 0`), and the face vertices are ordered `0 < 4 < 3`.

Residue: `J64Lt` (on the obtuse `64` tie: `Δ235 = 0`, angle `4 3 5` not acute, `Δ025 ≤ 0`; a special position) and
its mirror, `Q45ResWR5` (= `Q45ResWR3` and both letters), **`OpenSpecialR5`** (`openSpecialR5_iff_R3`) and its chains.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section J64Two
open Minimality.LexCell Minimality.GenRev

/-! ### Level 1 on the `64` tie and the fan identity at `0` -/

/-- **Level 1 of a face-on view on the `64` tie is a vertex difference**: `P ⟪N t, N3⟫ = Q (f_t(x 4) - f_t(x 6))`
with `P, Q > 0` (Gram identities along `u = e4`, `v = e5`: `G ⟪N, N3⟫ = det(u,v,N3) det(u,v,N)`,
`G ⟪N, d⟫ = det(u,v,d) det(u,v,N)`, `d = x 6 - x 4`, and `det(u,v,d) det(u,v,N3) = G f3(x 6) < 0`). -/
theorem j64_lvl1 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) :
    ∃ P Q : ℝ, 0 < P ∧ 0 < Q ∧ ∀ t : Fin 9, P * ⟪F.N t, F.N 3⟫ = Q * (F.f t (x 4) - F.f t (x 6)) := by
  set u := x 4 - x 0
  set v := x 5 - x 0
  set d := x 6 - x 4
  have h3u : ⟪F.N 3, u⟫ = 0 := by rw [F.inner_sub 3 4 0, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have h3v : ⟪F.N 3, v⟫ = 0 := by rw [F.inner_sub 3 5 0, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have hu : u ≠ 0 := by
    intro h0
    have e := F.inner_sub 8 4 0
    rw [show x 4 - x 0 = u from rfl, h0, inner_zero_right, F.zero 8 4 (by decide)] at e
    linarith [F.neg 8 0 (by decide)]
  have h4u : ⟪F.N 4, u⟫ = 0 := by rw [F.inner_sub 4 4 0, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have h4v : ⟪F.N 4, v⟫ ≠ 0 := by
    rw [F.inner_sub 4 5 0, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
  have hG := Q45.gram_pos u v (F.N 4) hu h4u h4v
  set G := ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2
  have h3d : ⟪F.N 3, d⟫ = F.f 3 (x 6) := by rw [F.inner_sub 3 6 4, F.zero 3 4 (by decide)]; ring
  have h36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  -- the two Gram identities, for every N
  have gN3 : ∀ N : ℝ³, G * ⟪N, F.N 3⟫ = det3 u v (F.N 3) * det3 u v N := by
    intro N
    have g := Q45.gram_decomp u v (F.N 3) N
    rw [h3u, h3v] at g
    linarith [g]
  have gd : ∀ N : ℝ³, G * ⟪N, d⟫ = det3 u v d * det3 u v N := by
    intro N
    have g := Q45.gram_decomp u v d N
    rw [h4, h5] at g
    linarith [g]
  set A := det3 u v (F.N 3)
  set B := det3 u v d
  have hAB : A * B < 0 := by
    have e := gd (F.N 3)
    rw [h3d] at e
    have : G * F.f 3 (x 6) < 0 := mul_neg_of_pos_of_neg hG h36
    linarith
  have hA2 : 0 < A * A := by
    have hA : A ≠ 0 := by intro h0; rw [h0, zero_mul] at hAB; exact lt_irrefl _ hAB
    exact mul_self_pos.mpr hA
  refine ⟨-(A * B), A * A, by linarith, hA2, fun t => ?_⟩
  have e1 := gN3 (F.N t)
  have e2 := gd (F.N t)
  have hd : ⟪F.N t, d⟫ = F.f t (x 6) - F.f t (x 4) := by rw [F.inner_sub t 6 4]
  rw [hd] at e2
  -- G (B ⟪N,N3⟫ - A ⟪N,d⟫) = 0
  have key : G * (B * ⟪F.N t, F.N 3⟫ - A * (F.f t (x 6) - F.f t (x 4))) = 0 := by
    linear_combination B * e1 - A * e2
  have k2 := (mul_eq_zero.mp key).resolve_left hG.ne'
  linear_combination (-A) * k2

/-- Level-1 signs on the tie from `j64_lvl1`. -/
theorem j64_sign_neg (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    {t : Fin 9} (h : F.f t (x 4) - F.f t (x 6) < 0) : ⟪F.N t, F.N 3⟫ < 0 := by
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := j64_lvl1 F h4 h5
  have e := hPQ t
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hP.le hc, mul_neg_of_pos_of_neg hQ h]

theorem j64_sign_pos (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    {t : Fin 9} (h : 0 < F.f t (x 4) - F.f t (x 6)) : 0 < ⟪F.N t, F.N 3⟫ := by
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := j64_lvl1 F h4 h5
  have e := hPQ t
  by_contra hc; push Not at hc
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hP.le hc, mul_pos hQ h]

theorem j64_sign_zero (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) {t : Fin 9} (h : F.f t (x 4) - F.f t (x 6) = 0) : ⟪F.N t, F.N 3⟫ = 0 := by
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := j64_lvl1 F h4 h5
  have e := hPQ t
  rw [h, mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left hP.ne'

theorem j64_sign_nn (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    {t : Fin 9} (h : 0 ≤ ⟪F.N t, F.N 3⟫) : 0 ≤ F.f t (x 4) - F.f t (x 6) := by
  by_contra hc; push Not at hc
  linarith [j64_sign_neg F h4 h5 hc]

/-- **The fan identity at vertex `0`** (any `S0xFac`, no tie): with `Δt = f_t(x 4) - f_t(x 6)`,
`c2 Δ025 - c0 Δ012 = c1 f016(x 4) - c3 f0345(x 6)` for `c2 = f3(x1) f1(x2) f0(x5)`, `c0 = f2(x1) f3(x2) f1(x5)`,
`c1 = -f2(x1) f3(x2) f0(x5)`, `c3 = f2(x1) f1(x2) f0(x5)`: the affine function `Φ = c2 f2 - c0 f0 - c1 f1 - c3 f3`
vanishes at `x 0, x 1, x 2, x 5`, hence everywhere (`fac_eval`, `c5 > 0`); its values at `x 4`, `x 6` give the
identity.  So `012` up (`Δ012 ≥ 0`) forces `025` strictly up (`Δ025 > 0`). -/
theorem j64_phi (F : S0xFac 9 s0x_S24 x) (h0 : 0 ≤ F.f 0 (x 4) - F.f 0 (x 6)) :
    0 < F.f 2 (x 4) - F.f 2 (x 6) := by
  have T := M4.type24OfFac F
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have e05 := M4.fac_eval F 0 5
  have e15 := M4.fac_eval F 1 5
  have e25 := M4.fac_eval F 2 5
  have e35 := M4.fac_eval F 3 5
  have e04 := M4.fac_eval F 0 4
  have e14 := M4.fac_eval F 1 4
  have e24 := M4.fac_eval F 2 4
  have e34 := M4.fac_eval F 3 4
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e05 e04
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e15 e14
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e25 e24
  rw [F.zero 2 5 (by decide)] at e25
  rw [F.zero 3 0 (by decide)] at e35 e34
  rw [F.zero 3 5 (by decide)] at e35
  rw [F.zero 3 4 (by decide)] at e34
  set a1 := F.f 0 (x 5); set a2 := F.f 1 (x 5); set a3 := F.f 2 (x 1); set a4 := F.f 3 (x 2)
  set a5 := F.f 1 (x 2); set a6 := F.f 3 (x 1)
  have p1 : a1 < 0 := F.neg 0 5 (by decide)
  have p2 : a2 < 0 := F.neg 1 5 (by decide)
  have p3 : a3 < 0 := F.neg 2 1 (by decide)
  have p4 : a4 < 0 := F.neg 3 2 (by decide)
  have p5 : a5 < 0 := F.neg 1 2 (by decide)
  have p6 : a6 < 0 := F.neg 3 1 (by decide)
  have q14 : F.f 1 (x 4) < 0 := F.neg 1 4 (by decide)
  have q36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  -- Φ(x 6) = 0 from Φ(x 5) = c5 Φ(x 6)
  have h6 : oblX6 x 5 * (a6 * a5 * a1 * F.f 2 (x 6) - a3 * a4 * a2 * F.f 0 (x 6) -
      a3 * a5 * a1 * F.f 3 (x 6)) = 0 := by
    linear_combination -(a6 * a5 * a1) * e25 + (a3 * a4 * a2) * e05 - (a3 * a4 * a1) * e15 + (a3 * a5 * a1) * e35
  have h6' := (mul_eq_zero.mp h6).resolve_left hc5.ne'
  -- Φ(x 4) = c4 Φ(x 6) = 0
  have h4 : a6 * a5 * a1 * F.f 2 (x 4) - a3 * a4 * a2 * F.f 0 (x 4) + a3 * a4 * a1 * F.f 1 (x 4) = 0 := by
    linear_combination (a6 * a5 * a1) * e24 - (a3 * a4 * a2) * e04 + (a3 * a4 * a1) * e14 - (a3 * a5 * a1) * e34 +
      oblX6 x 4 * h6'
  -- c2 Δ2 - c0 Δ0 = c1 f1(x4) - c3 f3(x6) < 0
  have hc2 : a6 * a5 * a1 < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg p6 p5) p1
  have hc0 : a3 * a4 * a2 < 0 := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg p3 p4) p2
  have hc1 : 0 < a3 * a4 * a1 * F.f 1 (x 4) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg p3 p4) p1) q14
  have hc3 : 0 < a3 * a5 * a1 * F.f 3 (x 6) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg p3 p5) p1) q36
  have key : (a6 * a5 * a1) * (F.f 2 (x 4) - F.f 2 (x 6)) - (a3 * a4 * a2) * (F.f 0 (x 4) - F.f 0 (x 6)) =
      -(a3 * a4 * a1 * F.f 1 (x 4)) - a3 * a5 * a1 * F.f 3 (x 6) := by
    linear_combination h4 - h6'
  by_contra hc; push Not at hc
  have : (a6 * a5 * a1) * (F.f 2 (x 4) - F.f 2 (x 6)) ≥ 0 := mul_nonneg_of_nonpos_of_nonpos hc2.le hc
  have : (a3 * a4 * a2) * (F.f 0 (x 4) - F.f 0 (x 6)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0.le h0
  linarith

/-- Lexicographic trichotomy with a positive last level. -/
theorem lexPos3_or_neg {a b c : ℝ} (hc : 0 < c) : LexPos3 a b c ∨ LexPos3 (-a) (-b) (-c) := by
  rcases lt_trichotomy a 0 with h | h | h
  · right; left; linarith
  · rcases lt_trichotomy b 0 with h' | h' | h'
    · right; right; exact ⟨by linarith, Or.inl (by linarith)⟩
    · left; right; exact ⟨h, Or.inr ⟨h', hc⟩⟩
    · left; right; exact ⟨h, Or.inl h'⟩
  · left; left; exact h

theorem lexPos3_fst_nn {a b c : ℝ} (h : LexPos3 a b c) : 0 ≤ a := by
  rcases h with h | ⟨h, -⟩ <;> linarith

/-! ### Rim certificates: one peak (or two adjacent peaks), every other vertex below a neighbour -/

/-- **A cycle is `RobUniLex` if every vertex outside `Mx` is strictly below a neighbour**, where no two elements of
`Mx` are separated on both sides (`halt`: `Mx` a single vertex or two adjacent ones). -/
theorem robUniLex_of_mx {k : ℕ} [NeZero k] (z : ZMod k → ℝ × ℝ × ℝ) (Mx : Finset (ZMod k))
    (halt : ∀ B : ZMod k, ∀ c : Fin k, 2 ≤ c.val → c.val + 2 ≤ k → ¬ (B ∈ Mx ∧ B + (c.val : ZMod k) ∈ Mx))
    (hMx : ∀ v ∉ Mx, LexLt3 (z v) (z (v - 1)) ∨ LexLt3 (z v) (z (v + 1))) : RobUniLex z := by
  rw [robUniLex_iff_O]
  refine robUniO_of_noAlt Finset.univ Mx (fun v hv => absurd (Finset.mem_univ v) hv)
    (fun v hv => (hMx v hv).imp lexLt3_toLex_dw lexLt3_toLex_dw) ?_
  rintro B b c d hb hbc hcd hd ⟨hB, -, hc, -⟩
  exact halt B ⟨c, by omega⟩ (by simp only; omega) (by simp only; omega) ⟨hB, hc⟩

theorem zmod4_all (v : ZMod 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by revert v; decide
theorem zmod5_all (v : ZMod 5) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by revert v; decide
theorem zmod6_all (v : ZMod 6) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by revert v; decide

/-- 5-cycle, peak `0`: `1 < 0`, `2 < 3`, `3 < 4`, `4 < 0`. -/
theorem robUniLex_five_p0 (z : ZMod 5 → ℝ × ℝ × ℝ) (h1 : LexLt3 (z 1) (z 0)) (h2 : LexLt3 (z 2) (z 3))
    (h3 : LexLt3 (z 3) (z 4)) (h4 : LexLt3 (z 4) (z 0)) : RobUniLex z :=
  robUniLex_of_mx z {0} (by decide) (by
    intro v hv
    rcases zmod5_all v with rfl | rfl | rfl | rfl | rfl
    · exact absurd (by decide) hv
    · exact Or.inl h1
    · exact Or.inr h2
    · exact Or.inr h3
    · exact Or.inr h4)

/-- 4-cycle, peak `0`: `1 < 2`, `2 < 3`, `3 < 0`. -/
theorem robUniLex_four_p0 (z : ZMod 4 → ℝ × ℝ × ℝ) (h1 : LexLt3 (z 1) (z 2)) (h2 : LexLt3 (z 2) (z 3))
    (h3 : LexLt3 (z 3) (z 0)) : RobUniLex z :=
  robUniLex_of_mx z {0} (by decide) (by
    intro v hv
    rcases zmod4_all v with rfl | rfl | rfl | rfl
    · exact absurd (by decide) hv
    · exact Or.inr h1
    · exact Or.inr h2
    · exact Or.inr h3)

/-- 5-cycle, peaks `4 0`: `1 < 0`, `2 < 1`, `3 < 2`. -/
theorem robUniLex_five_p40 (z : ZMod 5 → ℝ × ℝ × ℝ) (h1 : LexLt3 (z 1) (z 0)) (h2 : LexLt3 (z 2) (z 1))
    (h3 : LexLt3 (z 3) (z 2)) : RobUniLex z :=
  robUniLex_of_mx z {4, 0} (by decide) (by
    intro v hv
    rcases zmod5_all v with rfl | rfl | rfl | rfl | rfl
    · exact absurd (by decide) hv
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inl h3
    · exact absurd (by decide) hv)

/-- 4-cycle, peaks `3 0`: `1 < 0`, `2 < 1`. -/
theorem robUniLex_four_p30 (z : ZMod 4 → ℝ × ℝ × ℝ) (h1 : LexLt3 (z 1) (z 0)) (h2 : LexLt3 (z 2) (z 1)) :
    RobUniLex z :=
  robUniLex_of_mx z {3, 0} (by decide) (by
    intro v hv
    rcases zmod4_all v with rfl | rfl | rfl | rfl
    · exact absurd (by decide) hv
    · exact Or.inl h1
    · exact Or.inl h2
    · exact absurd (by decide) hv)

/-- 5-cycle, peaks `2 3`: `0 < 1`, `1 < 2`, `4 < 3`. -/
theorem robUniLex_five_p23 (z : ZMod 5 → ℝ × ℝ × ℝ) (h0 : LexLt3 (z 0) (z 1)) (h1 : LexLt3 (z 1) (z 2))
    (h4 : LexLt3 (z 4) (z 3)) : RobUniLex z :=
  robUniLex_of_mx z {2, 3} (by decide) (by
    intro v hv
    rcases zmod5_all v with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr h0
    · exact Or.inr h1
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
    · exact Or.inl h4)

/-- 6-cycle, peaks `2 3`: `0 < 1`, `1 < 2`, `4 < 3`, `5 < 0`. -/
theorem robUniLex_six_p23 (z : ZMod 6 → ℝ × ℝ × ℝ) (h0 : LexLt3 (z 0) (z 1)) (h1 : LexLt3 (z 1) (z 2))
    (h4 : LexLt3 (z 4) (z 3)) (h5 : LexLt3 (z 5) (z 0)) : RobUniLex z :=
  robUniLex_of_mx z {2, 3} (by decide) (by
    intro v hv
    rcases zmod6_all v with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr h0
    · exact Or.inr h1
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv
    · exact Or.inl h4
    · exact Or.inr h5)

/-- 4-cycle, peaks `2 3`: `0 < 1`, `1 < 2`. -/
theorem robUniLex_four_p23 (z : ZMod 4 → ℝ × ℝ × ℝ) (h0 : LexLt3 (z 0) (z 1)) (h1 : LexLt3 (z 1) (z 2)) :
    RobUniLex z :=
  robUniLex_of_mx z {2, 3} (by decide) (by
    intro v hv
    rcases zmod4_all v with rfl | rfl | rfl | rfl
    · exact Or.inr h0
    · exact Or.inr h1
    · exact absurd (by decide) hv
    · exact absurd (by decide) hv)

/-- 5-cycle, peak `3`: `0 < 4`, `1 < 0`, `2 < 3`, `4 < 3`. -/
theorem robUniLex_five_p3 (z : ZMod 5 → ℝ × ℝ × ℝ) (h0 : LexLt3 (z 0) (z 4)) (h1 : LexLt3 (z 1) (z 0))
    (h2 : LexLt3 (z 2) (z 3)) (h4 : LexLt3 (z 4) (z 3)) : RobUniLex z :=
  robUniLex_of_mx z {3} (by decide) (by
    intro v hv
    rcases zmod5_all v with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl h0
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd (by decide) hv
    · exact Or.inl h4)

/-- 4-cycle, peak `2`: `0 < 3`, `1 < 2`, `3 < 2`. -/
theorem robUniLex_four_p2 (z : ZMod 4 → ℝ × ℝ × ℝ) (h0 : LexLt3 (z 0) (z 3)) (h1 : LexLt3 (z 1) (z 2))
    (h3 : LexLt3 (z 3) (z 2)) : RobUniLex z :=
  robUniLex_of_mx z {2} (by decide) (by
    intro v hv
    rcases zmod4_all v with rfl | rfl | rfl | rfl
    · exact Or.inl h0
    · exact Or.inr h1
    · exact absurd (by decide) hv
    · exact Or.inl h3)

/-! ### Common facts of the face-on views on the obtuse `64` tie -/

theorem lexLt3_l1 {p q : ℝ × ℝ × ℝ} (h : p.1 < q.1) : LexLt3 p q := Or.inl (by linarith)
theorem lexLt3_l2 {p q : ℝ × ℝ × ℝ} (h1 : p.1 = q.1) (h2 : p.2.1 < q.2.1) : LexLt3 p q :=
  Or.inr ⟨by linarith, Or.inl (by linarith)⟩
theorem lexLt3_l3 {p q : ℝ × ℝ × ℝ} (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) (h3 : p.2.2 < q.2.2) : LexLt3 p q :=
  Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

/-- Level 1 of a face-on view: the vertices off `0345` lie below the face. -/
theorem fo_l1 (F : S0xFac 9 s0x_S24 x) {v w : Fin 7} (hv : v ∉ s0x_S24 3) (hw : w ∈ s0x_S24 3) :
    ⟪x v, F.N 3⟫ < ⟪x w, F.N 3⟫ := by
  have e := F.inner_sub 3 w v
  rw [real_inner_comm, inner_sub_left, F.zero 3 w hw] at e
  linarith [F.neg 3 v hv]

/-- Level 1 of a face-on view: the face vertices are tied. -/
theorem fo_eq (F : S0xFac 9 s0x_S24 x) {v w : Fin 7} (hv : v ∈ s0x_S24 3) (hw : w ∈ s0x_S24 3) :
    ⟪x v, F.N 3⟫ = ⟪x w, F.N 3⟫ := by
  have e := F.inner_sub 3 w v
  rw [real_inner_comm, inner_sub_left, F.zero 3 w hw, F.zero 3 v hv] at e
  linarith

/-- A facet through `0` but not `4` is positive at level 3 `x 0 - x 4`. -/
theorem fo_l3_pos (F : S0xFac 9 s0x_S24 x) {t : Fin 9} (h0 : (0 : Fin 7) ∈ s0x_S24 t) (h4 : (4 : Fin 7) ∉ s0x_S24 t) :
    0 < ⟪F.N t, x 0 - x 4⟫ := by
  rw [F.inner_sub t 0 4, F.zero t 0 h0]; linarith [F.neg t 4 h4]

/-- The three facets through `6` but not `4` are down at level 1 on the tie. -/
theorem j64_dn_of_6 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    {t : Fin 9} (h6 : (6 : Fin 7) ∈ s0x_S24 t) (h4' : (4 : Fin 7) ∉ s0x_S24 t) : ⟪F.N t, F.N 3⟫ < 0 :=
  j64_sign_neg F h4 h5 (by rw [F.zero t 6 h6]; linarith [F.neg t 4 h4'])

/-- `012` lex-up forces `025` up at level 1 (`j64_phi`). -/
theorem j64_025_of_012 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) {b c : ℝ} (h : LexPos3 ⟪F.N 0, F.N 3⟫ b c) : 0 < ⟪F.N 2, F.N 3⟫ :=
  j64_sign_pos F h4 h5 (j64_phi F (j64_sign_nn F h4 h5 (lexPos3_fst_nn h)))

/-! ### View 1: `(N3, bB2, x 0 - x 4)` for `235` up -/

/-- `235` is up at level 2 of `bB2` when it is perpendicular to the face (`Δ235 = 0`) and the face angle at `3` is
acute: `⟪N6, bB2⟫ = -|N3|² ⟪N6, N8⟫` and `G ⟪N6, N8⟫ = -⟪x5 - x3, x4 - x3⟫ f8(x5) f6(x4)` (`sign_side`). -/
theorem j64_n6_bB2 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (h63 : ⟪F.N 6, F.N 3⟫ = 0) (hac : 0 < ⟪x 4 - x 3, x 5 - x 3⟫) : 0 < ⟪F.N 6, bB2 F⟫ := by
  obtain ⟨-, p8⟩ := j64_perp F h4 h5
  set u := x 5 - x 3
  set v := x 4 - x 3
  have hNu : ⟪F.N 6, u⟫ = 0 := by rw [F.inner_sub 6 5 3, F.zero 6 5 (by decide), F.zero 6 3 (by decide)]; ring
  have hwv : ⟪F.N 8, v⟫ = 0 := by rw [F.inner_sub 8 4 3, F.zero 8 4 (by decide), F.zero 8 3 (by decide)]; ring
  have h8u : ⟪F.N 8, u⟫ = F.f 8 (x 5) := by rw [F.inner_sub 8 5 3, F.zero 8 3 (by decide)]; ring
  have h6v : ⟪F.N 6, v⟫ = F.f 6 (x 4) := by rw [F.inner_sub 6 4 3, F.zero 6 3 (by decide)]; ring
  have q8 : F.f 8 (x 5) < 0 := F.neg 8 5 (by decide)
  have q6 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have hu : u ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at h8u; linarith
  have hG := Q45.gram_pos u v (F.N 6) hu hNu (by rw [h6v]; exact q6.ne)
  have h3u : ⟪F.N 3, u⟫ = 0 := n3_perp_face F 5 3 (by decide) (by decide)
  have h3v : ⟪F.N 3, v⟫ = 0 := n3_perp_face F 4 3 (by decide) (by decide)
  -- N8 lies in the face plane: det(u, v, N8) = 0
  have hdet : det3 u v (F.N 8) = 0 := by
    have g1 := Q45.gram_decomp u v (F.N 3) (F.N 8)
    have g2 := Q45.gram_decomp u v (F.N 3) (F.N 3)
    rw [h3u, h3v, p8] at g1
    rw [h3u, h3v] at g2
    have hNN : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.mpr (n3_ne_zero F)
    have hA : det3 u v (F.N 3) ≠ 0 := by
      intro h0; rw [h0] at g2; nlinarith [mul_pos hG hNN]
    have : det3 u v (F.N 3) * det3 u v (F.N 8) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hA
  have key := Q45.sign_side u v (F.N 8) (F.N 6) hNu hwv hdet
  rw [h8u, h6v] at key
  have huv : 0 < ⟪u, v⟫ := by rw [real_inner_comm]; exact hac
  have h68 : ⟪F.N 6, F.N 8⟫ < 0 := by
    by_contra hc; push Not at hc
    have : 0 ≤ (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2) * ⟪F.N 6, F.N 8⟫ := mul_nonneg hG.le hc
    have : 0 < ⟪u, v⟫ * F.f 8 (x 5) * F.f 6 (x 4) := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg huv q8) q6
    linarith
  have hNN : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.mpr (n3_ne_zero F)
  simp only [bB2, inner_sub_right, real_inner_smul_right]
  rw [h63]; nlinarith

/-- **View 1 on the obtuse `64` tie** (`J64ViewOK`, every condition derived): `235` up at level 1
(`Δ235 > 0`) or perpendicular to the face with the angle `4 3 5` acute.  The pattern is `A`, `B` or `C` by the
lex signs of `012`, `025` (`012` up forces `025` up, `j64_phi`); the rims are certified by `0` as the peak
(`4 < 0` at level 2, `3 < 4` at level 3 from the obtuse angle, `1 2` below the face at level 1). -/
theorem j64ViewOK_of_tie (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hob : ⟪x 0 - x 4, x 3 - x 4⟫ < 0)
    (h6 : 0 < F.f 6 (x 4) - F.f 6 (x 6) ∨ (F.f 6 (x 4) - F.f 6 (x 6) = 0 ∧ 0 < ⟪x 4 - x 3, x 5 - x 3⟫)) :
    J64ViewOK F := by
  set w := x 0 - x 4
  have u6 : LexPos3 ⟪F.N 6, F.N 3⟫ ⟪F.N 6, bB2 F⟫ ⟪F.N 6, w⟫ := by
    rcases h6 with h | ⟨h, hac⟩
    · exact Or.inl (j64_sign_pos F h4 h5 h)
    · have z := j64_sign_zero F h4 h5 h
      exact Or.inr ⟨z, Or.inl (j64_n6_bB2 F h4 h5 z hac)⟩
  have dn : ∀ t : Fin 9, (6 : Fin 7) ∈ s0x_S24 t → (4 : Fin 7) ∉ s0x_S24 t →
      LexPos3 (-⟪F.N t, F.N 3⟫) (-⟪F.N t, bB2 F⟫) (-⟪F.N t, w⟫) :=
    fun t a b => Or.inl (by linarith [j64_dn_of_6 F h4 h5 a b])
  have t0 := lexPos3_or_neg (a := ⟪F.N 0, F.N 3⟫) (b := ⟪F.N 0, bB2 F⟫) (fo_l3_pos F (t := 0) (by decide) (by decide))
  have t2 := lexPos3_or_neg (a := ⟪F.N 2, F.N 3⟫) (b := ⟪F.N 2, bB2 F⟫) (fo_l3_pos F (t := 2) (by decide) (by decide))
  -- rim facts
  have hNN : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.mpr (n3_ne_zero F)
  have r40 : LexLt3 (⟪x 4, F.N 3⟫, ⟪x 4, bB2 F⟫, ⟪x 4, w⟫) (⟪x 0, F.N 3⟫, ⟪x 0, bB2 F⟫, ⟪x 0, w⟫) := by
    refine lexLt3_l2 (fo_eq F (by decide) (by decide)) ?_
    have e := inner_bB2_face F 0 4 (by decide) (by decide)
    rw [real_inner_comm, inner_sub_left, F.zero 8 4 (by decide)] at e
    have := F.neg 8 0 (by decide)
    show ⟪x 4, bB2 F⟫ < ⟪x 0, bB2 F⟫
    nlinarith
  have r34 : LexLt3 (⟪x 3, F.N 3⟫, ⟪x 3, bB2 F⟫, ⟪x 3, w⟫) (⟪x 4, F.N 3⟫, ⟪x 4, bB2 F⟫, ⟪x 4, w⟫) := by
    refine lexLt3_l3 (fo_eq F (by decide) (by decide)) ?_ ?_
    · have e := inner_bB2_face F 4 3 (by decide) (by decide)
      rw [real_inner_comm, inner_sub_left, F.zero 8 4 (by decide), F.zero 8 3 (by decide)] at e
      show ⟪x 3, bB2 F⟫ = ⟪x 4, bB2 F⟫
      linarith
    · show ⟪x 3, w⟫ < ⟪x 4, w⟫
      have : ⟪x 4 - x 3, w⟫ = -⟪w, x 3 - x 4⟫ := by
        rw [real_inner_comm, show x 4 - x 3 = -(x 3 - x 4) by abel, inner_neg_right]
      rw [inner_sub_left] at this; linarith
  have l1 : ∀ v w' : Fin 7, v ∉ s0x_S24 3 → w' ∈ s0x_S24 3 →
      LexLt3 (⟪x v, F.N 3⟫, ⟪x v, bB2 F⟫, ⟪x v, w⟫) (⟪x w', F.N 3⟫, ⟪x w', bB2 F⟫, ⟪x w', w⟫) :=
    fun v w' hv hw => lexLt3_l1 (fo_l1 F hv hw)
  rcases t0 with u0 | d0
  · -- pattern A: 012 025 0345 235 up
    have u2 := j64_025_of_012 F h4 h5 u0
    left
    refine faceOnCell_of_tie64 F h4 h5 hob ?_ ?_ ?_
    · intro t ht h3
      simp only [UFA, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact u0
      · exact Or.inl u2
      · exact absurd rfl h3
      · exact u6
    · intro t ht h4' h8
      simp only [DnFA, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact dn 1 (by decide) (by decide)
      · exact absurd rfl h4'
      · exact dn 5 (by decide) (by decide)
      · exact dn 7 (by decide) (by decide)
      · exact absurd rfl h8
    · exact robUniLex_five_p0 _ (l1 1 0 (by decide) (by decide)) (l1 2 3 (by decide) (by decide)) r34 r40
  · rcases t2 with u2 | d2
    · -- pattern B: 025 0345 235 up
      right; left
      refine faceOnCell_of_tie64 F h4 h5 hob ?_ ?_ ?_
      · intro t ht h3
        simp only [UFB, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact u2
        · exact absurd rfl h3
        · exact u6
      · intro t ht h4' h8
        simp only [DnFB, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
        · exact d0
        · exact dn 1 (by decide) (by decide)
        · exact absurd rfl h4'
        · exact dn 5 (by decide) (by decide)
        · exact dn 7 (by decide) (by decide)
        · exact absurd rfl h8
      · exact robUniLex_four_p0 _ (l1 2 3 (by decide) (by decide)) r34 r40
    · -- pattern C: 0345 235 up
      right; right; left
      refine faceOnCell_of_tie64 F h4 h5 hob ?_ ?_ ?_
      · intro t ht h3
        simp only [UFC, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact absurd rfl h3
        · exact u6
      · intro t ht h4' h8
        simp only [DnFC, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact d0
        · exact dn 1 (by decide) (by decide)
        · exact d2
        · exact absurd rfl h4'
        · exact dn 5 (by decide) (by decide)
        · exact dn 7 (by decide) (by decide)
        · exact absurd rfl h8
      · exact robUniLex_five_p40 _ r40 r34 (l1 2 3 (by decide) (by decide))

/-! ### View 2: `(N3, x 3 - x 4, x 0 - x 4)` for `235` down -/

/-- Rim `0 4 3 5 2` (`025 0345` up). -/
def rimFE : ZMod 5 → Fin 7 := ![0, 4, 3, 5, 2]
def UFE : Finset (Fin 9) := {2, 3}
def DnFE : Finset (Fin 9) := {0, 1, 4, 5, 6, 7, 8}
/-- Rim `0 4 3 5 2 1` (`012 025 0345` up). -/
def rimFF : ZMod 6 → Fin 7 := ![0, 4, 3, 5, 2, 1]
def UFF : Finset (Fin 9) := {0, 2, 3}
def DnFF : Finset (Fin 9) := {1, 4, 5, 6, 7, 8}

theorem rimFE_cyc : S0xCycUD s0x_S24 rimFE UFE DnFE := by decide
theorem rimFE_inj : Function.Injective rimFE := by decide
theorem rimFF_cyc : S0xCycUD s0x_S24 rimFF UFF DnFF := by decide
theorem rimFF_inj : Function.Injective rimFF := by decide

/-- The face-on lex view along the edge `4 3`, `(N3, x 3 - x 4, x 0 - x 4)`, with rim `c`. -/
def J64V2Cell {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {k : ℕ} (c : ZMod k → Fin 7) (U Dn : Finset (Fin 9)) :
    Prop :=
  (∀ t ∈ U, LexPos3 ⟪F.N t, F.N 3⟫ ⟪F.N t, x 3 - x 4⟫ ⟪F.N t, x 0 - x 4⟫) ∧
  (∀ t ∈ Dn, LexPos3 (-⟪F.N t, F.N 3⟫) (-⟪F.N t, x 3 - x 4⟫) (-⟪F.N t, x 0 - x 4⟫)) ∧
  RobUniLex (fun i => (⟪x (c i), F.N 3⟫, ⟪x (c i), x 3 - x 4⟫, ⟪x (c i), x 0 - x 4⟫))

theorem lexAny_of_j64V2Cell (F : S0xFac 9 s0x_S24 x) {k : ℕ} [NeZero k] (hk : 4 ≤ k) {c : ZMod k → Fin 7}
    (hc : Function.Injective c) {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (h : J64V2Cell F c U Dn) : Gen.LexAny F :=
  ⟨k, inferInstance, c, U, Dn, F.N 3, x 3 - x 4, x 0 - x 4, hk, hc, hcyc, h.1, h.2.1, h.2.2⟩

/-- **View 2 on the obtuse `64` tie is a lex cell** (every condition derived): `235` down at level 1 (`Δ235 < 0`,
patterns `0 4 3 5 2 1` / `0 4 3 5 2` / `0 4 3 5` by the lex signs of `012`, `025`), or perpendicular to the face
with `025` up at level 1 (`235` up at level 2 by `-f235(x 4) > 0`; patterns `0 1 2 3 4` / `0 2 3 4`).  `046` is down
at level 2 (`f046(x 3) < 0`), `346` at level 3 (`f346(x 0) < 0`); the face vertices are ordered `0 < 4 < 3` at level
2 (the obtuse angle and `|x 3 - x 4|² > 0`), so every rim has the edge `4 3` rising into its peak(s). -/
theorem lexAny_of_j64V2 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hob : ⟪x 0 - x 4, x 3 - x 4⟫ < 0)
    (h6 : F.f 6 (x 4) - F.f 6 (x 6) < 0 ∨
      (F.f 6 (x 4) - F.f 6 (x 6) = 0 ∧ 0 < F.f 2 (x 4) - F.f 2 (x 6))) :
    Gen.LexAny F := by
  set b := x 3 - x 4
  set w := x 0 - x 4
  obtain ⟨p4, p8⟩ := j64_perp F h4 h5
  have hNN : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.mpr (n3_ne_zero F)
  have u3 : LexPos3 ⟪F.N 3, F.N 3⟫ ⟪F.N 3, b⟫ ⟪F.N 3, w⟫ := Or.inl hNN
  have d4 : LexPos3 (-⟪F.N 4, F.N 3⟫) (-⟪F.N 4, b⟫) (-⟪F.N 4, w⟫) := by
    have e : ⟪F.N 4, b⟫ = F.f 4 (x 3) := by rw [F.inner_sub 4 3 4, F.zero 4 4 (by decide)]; ring
    refine Or.inr ⟨by rw [p4, neg_zero], Or.inl ?_⟩
    rw [e]; linarith [F.neg 4 3 (by decide)]
  have d8 : LexPos3 (-⟪F.N 8, F.N 3⟫) (-⟪F.N 8, b⟫) (-⟪F.N 8, w⟫) := by
    have e : ⟪F.N 8, b⟫ = 0 := by rw [F.inner_sub 8 3 4, F.zero 8 3 (by decide), F.zero 8 4 (by decide)]; ring
    have e' : ⟪F.N 8, w⟫ = F.f 8 (x 0) := by rw [F.inner_sub 8 0 4, F.zero 8 4 (by decide)]; ring
    refine Or.inr ⟨by rw [p8, neg_zero], Or.inr ⟨by rw [e, neg_zero], ?_⟩⟩
    rw [e']; linarith [F.neg 8 0 (by decide)]
  have dn : ∀ t : Fin 9, (6 : Fin 7) ∈ s0x_S24 t → (4 : Fin 7) ∉ s0x_S24 t →
      LexPos3 (-⟪F.N t, F.N 3⟫) (-⟪F.N t, b⟫) (-⟪F.N t, w⟫) :=
    fun t a c => Or.inl (by linarith [j64_dn_of_6 F h4 h5 a c])
  have t0 := lexPos3_or_neg (a := ⟪F.N 0, F.N 3⟫) (b := ⟪F.N 0, b⟫) (fo_l3_pos F (t := 0) (by decide) (by decide))
  have t2 := lexPos3_or_neg (a := ⟪F.N 2, F.N 3⟫) (b := ⟪F.N 2, b⟫) (fo_l3_pos F (t := 2) (by decide) (by decide))
  -- rim facts
  have r04 : LexLt3 (⟪x 0, F.N 3⟫, ⟪x 0, b⟫, ⟪x 0, w⟫) (⟪x 4, F.N 3⟫, ⟪x 4, b⟫, ⟪x 4, w⟫) := by
    refine lexLt3_l2 (fo_eq F (by decide) (by decide)) ?_
    show ⟪x 0, b⟫ < ⟪x 4, b⟫
    have : ⟪x 0 - x 4, b⟫ < 0 := hob
    rw [inner_sub_left] at this; linarith
  have r43 : LexLt3 (⟪x 4, F.N 3⟫, ⟪x 4, b⟫, ⟪x 4, w⟫) (⟪x 3, F.N 3⟫, ⟪x 3, b⟫, ⟪x 3, w⟫) := by
    refine lexLt3_l2 (fo_eq F (by decide) (by decide)) ?_
    show ⟪x 4, b⟫ < ⟪x 3, b⟫
    have hb : b ≠ 0 := by
      intro h0
      have e := F.inner_sub 6 3 4
      rw [show x 3 - x 4 = b from rfl, h0, inner_zero_right, F.zero 6 3 (by decide)] at e
      linarith [F.neg 6 4 (by decide)]
    have : 0 < ⟪b, b⟫ := real_inner_self_pos.mpr hb
    have e : ⟪b, b⟫ = ⟪x 3, b⟫ - ⟪x 4, b⟫ := inner_sub_left _ _ _
    linarith
  have l1 : ∀ v w' : Fin 7, v ∉ s0x_S24 3 → w' ∈ s0x_S24 3 →
      LexLt3 (⟪x v, F.N 3⟫, ⟪x v, b⟫, ⟪x v, w⟫) (⟪x w', F.N 3⟫, ⟪x w', b⟫, ⟪x w', w⟫) :=
    fun v w' hv hw => lexLt3_l1 (fo_l1 F hv hw)
  rcases h6 with h6 | ⟨h6, h2⟩
  · have d6 : LexPos3 (-⟪F.N 6, F.N 3⟫) (-⟪F.N 6, b⟫) (-⟪F.N 6, w⟫) :=
      Or.inl (by linarith [j64_sign_neg F h4 h5 h6])
    rcases t0 with u0 | d0
    · -- rim 0 4 3 5 2 1
      have u2 : LexPos3 ⟪F.N 2, F.N 3⟫ ⟪F.N 2, b⟫ ⟪F.N 2, w⟫ := Or.inl (j64_025_of_012 F h4 h5 u0)
      refine lexAny_of_j64V2Cell F (by norm_num) rimFF_inj rimFF_cyc ⟨?_, ?_, ?_⟩
      · intro t ht
        simp only [UFF, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact u0
        · exact u2
        · exact u3
      · intro t ht
        simp only [DnFF, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
        · exact dn 1 (by decide) (by decide)
        · exact d4
        · exact dn 5 (by decide) (by decide)
        · exact d6
        · exact dn 7 (by decide) (by decide)
        · exact d8
      · exact robUniLex_six_p23 _ r04 r43 (l1 2 5 (by decide) (by decide)) (l1 1 0 (by decide) (by decide))
    · rcases t2 with u2 | d2
      · -- rim 0 4 3 5 2
        refine lexAny_of_j64V2Cell F (by norm_num) rimFE_inj rimFE_cyc ⟨?_, ?_, ?_⟩
        · intro t ht
          simp only [UFE, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · exact u2
          · exact u3
        · intro t ht
          simp only [DnFE, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact d0
          · exact dn 1 (by decide) (by decide)
          · exact d4
          · exact dn 5 (by decide) (by decide)
          · exact d6
          · exact dn 7 (by decide) (by decide)
          · exact d8
        · exact robUniLex_five_p23 _ r04 r43 (l1 2 5 (by decide) (by decide))
      · -- rim 0 4 3 5
        refine lexAny_of_j64V2Cell F le_rfl rimFD_inj rimFD_cyc ⟨?_, ?_, ?_⟩
        · intro t ht
          simp only [UFD, Finset.mem_singleton] at ht
          subst ht; exact u3
        · intro t ht
          simp only [DnFD, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact d0
          · exact dn 1 (by decide) (by decide)
          · exact d2
          · exact d4
          · exact dn 5 (by decide) (by decide)
          · exact d6
          · exact dn 7 (by decide) (by decide)
          · exact d8
        · exact robUniLex_four_p23 _ r04 r43
  · have u6 : LexPos3 ⟪F.N 6, F.N 3⟫ ⟪F.N 6, b⟫ ⟪F.N 6, w⟫ := by
      have e : ⟪F.N 6, b⟫ = -F.f 6 (x 4) := by rw [F.inner_sub 6 3 4, F.zero 6 3 (by decide)]; ring
      refine Or.inr ⟨j64_sign_zero F h4 h5 h6, Or.inl ?_⟩
      rw [e]; linarith [F.neg 6 4 (by decide)]
    have u2 : LexPos3 ⟪F.N 2, F.N 3⟫ ⟪F.N 2, b⟫ ⟪F.N 2, w⟫ := Or.inl (j64_sign_pos F h4 h5 h2)
    rcases t0 with u0 | d0
    · -- rim 0 1 2 3 4
      refine lexAny_of_j64V2Cell F (by norm_num) rimFA_inj rimFA_cyc ⟨?_, ?_, ?_⟩
      · intro t ht
        simp only [UFA, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact u0
        · exact u2
        · exact u3
        · exact u6
      · intro t ht
        simp only [DnFA, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl
        · exact dn 1 (by decide) (by decide)
        · exact d4
        · exact dn 5 (by decide) (by decide)
        · exact dn 7 (by decide) (by decide)
        · exact d8
      · exact robUniLex_five_p3 _ r04 (l1 1 0 (by decide) (by decide)) (l1 2 3 (by decide) (by decide)) r43
    · -- rim 0 2 3 4
      refine lexAny_of_j64V2Cell F le_rfl rimFB_inj rimFB_cyc ⟨?_, ?_, ?_⟩
      · intro t ht
        simp only [UFB, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact u2
        · exact u3
        · exact u6
      · intro t ht
        simp only [DnFB, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
        · exact d0
        · exact dn 1 (by decide) (by decide)
        · exact d4
        · exact dn 5 (by decide) (by decide)
        · exact dn 7 (by decide) (by decide)
        · exact d8
      · exact robUniLex_four_p2 _ r04 (l1 2 3 (by decide) (by decide)) r43

end J64Two

end Minimality.T24.OSpec

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section J64Res
open Minimality.LexCell

/-! ### The residue: the `64` tie letters made explicit -/

/-- What a point without a lex cell satisfies on the `64` tie: at an obtuse angle `0 4 3` the special position
`Δ235 = 0` (`235 ⊥ 0345`) with the angle `4 3 5` not acute and `025` not up (`Δ025 ≤ 0`); at an acute angle with
`a4 > 1` (the K0 view, `k0ViewOK_of_tie64`) `t > 1` and `236` not down in the K0 view. -/
def J64Lt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 →
    (⟪x 0 - x 4, x 3 - x 4⟫ < 0 →
      F.f 6 (x 4) - F.f 6 (x 6) = 0 ∧ ⟪x 4 - x 3, x 5 - x 3⟫ ≤ 0 ∧ F.f 2 (x 4) - F.f 2 (x 6) ≤ 0) ∧
    (0 < ⟪x 0 - x 4, x 3 - x 4⟫ → 1 < oblX0 x 4 → ∀ s t : ℝ, 0 < s → 0 < t → 1 < s + t →
      x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) → 1 < t ∧ ¬ K0Dn F 7)

/-- **Without a lex cell the `64` tie letters hold** (`j64ViewOK_of_tie`, `lexAny_of_j64V2`, `k0ViewOK_of_tie64`). -/
theorem j64Lt_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) : J64Lt F := by
  intro h4 h5
  constructor
  · intro hob
    by_contra hc
    rcases lt_trichotomy (F.f 6 (x 4) - F.f 6 (x 6)) 0 with h6 | h6 | h6
    · exact hL (lexAny_of_j64V2 F h4 h5 hob (Or.inl h6))
    · by_cases hac : 0 < ⟪x 4 - x 3, x 5 - x 3⟫
      · exact hL (lexAny_of_j64View F (j64ViewOK_of_tie F h4 h5 hob (Or.inr ⟨h6, hac⟩)))
      · by_cases h2 : 0 < F.f 2 (x 4) - F.f 2 (x 6)
        · exact hL (lexAny_of_j64V2 F h4 h5 hob (Or.inr ⟨h6, h2⟩))
        · exact hc ⟨h6, not_lt.mp hac, not_lt.mp h2⟩
    · exact hL (lexAny_of_j64View F (j64ViewOK_of_tie F h4 h5 hob (Or.inl h6)))
  · intro hac ha4 s t hs ht hst hdec
    by_contra hc
    have h7 : t ≤ 1 ∨ K0Dn F 7 := by
      by_cases h : 1 < t
      · exact Or.inr (by by_contra h'; exact hc ⟨h, h'⟩)
      · exact Or.inl (not_lt.mp h)
    exact hL (lexAny_of_k0View F (k0ViewOK_of_tie64 F h4 h5 hac ha4 hs ht hst hdec h7))

/-- `Q45ResWR3` with the explicit `64` tie letters and their mirror (the `52` tie, `π24`). -/
def Q45ResWR5 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR3 F ∧ J64Lt F ∧ J64Lt (Sym.sym24 F)

/-- **On the hole, `Q45ResWR3 ⊆ Q45ResWR5`** (`LexAny` is excluded by `HoleFull`). -/
theorem q45ResWR5_of_R3 {F : S0xFac 9 s0x_S24 x} (hr : Q45ResWR3 F) (hF : HoleFull x F) : Q45ResWR5 F :=
  ⟨hr, j64Lt_of F hF.1.2.2.2.1, j64Lt_of (Sym.sym24 F) (fun h => hF.1.2.2.2.1 (Sym.lexAny_sym F h))⟩

/-- [OPEN] **The special piece with the `64` / `52` tie letters explicit, Rupert form**: `OpenSpecialR3` with
`Q45ResWR5` in place of `Q45ResWR3` (equivalent to it: `openSpecialR5_iff_R3`). -/
def OpenSpecialR5 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR5 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR5 ↔ OpenSpecialR3` (`q45ResWR5_of_R3`; the other direction is `Q45ResWR5 ⊆ Q45ResWR3`). -/
theorem openSpecialR5_iff_R3 : OpenSpecialR5 ↔ OpenSpecialR3 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR5_of_R3 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR5 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R5 (h : OpenSpecialR5) : OpenSpecialQU :=
  openSpecialQU_of_R3 (openSpecialR5_iff_R3.1 h)

/-- [PROVED] Generic + special (`64` / `52` tie letters explicit) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R5 (h1 : OpenOB1) (h2 : OpenSpecialR5) : Open24Rupert :=
  open24Rupert_of_split_R3 h1 (openSpecialR5_iff_R3.1 h2)

end J64Res

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR5` (OSPEC29). -/
theorem open24Rupert_of_cellCoverEmpty28_R5 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR5) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R3 hN (OSpec.openSpecialR5_iff_R3.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR5`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R5 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR5) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R3 hN (OSpec.openSpecialR5_iff_R3.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR5`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R5 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR5) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R3 hN (OSpec.openSpecialR5_iff_R3.1 hS)

end Minimality.T24.Cell
