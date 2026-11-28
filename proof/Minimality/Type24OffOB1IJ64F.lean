module

public import Minimality.Type24OffOB1IJ64E

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the `J64E5L` leftover of the right-angle `64` tie (job J64VALLEY)

nopert229 notes/RESMAP-OFFOB1.md section J64VALLEY.

* **Double wall** (`a4 = a5 = 1`): `e4, e5 ⊥ N126`, so the planes `126` and `0345` are parallel and every vector
  between bottom vertices `1 2 6` is a combination of `e4, e5` (`j64f_dec`, Gram).  The signs of the facets
  `012 016 046` on `x 1 - x 6`, `x 2 - x 6` give **`1` below `2` along `e5` once `6` is below `1`**
  (`j64f_12`, needs `c = ⟪e4, e5⟫ > 0`), and then the `e5` view `(e5, x 4 - x 5, -N3)` of `J64E5A`, with `126` up
  at level 3 (`j64_n5n3`), is a lex cell with rim `1 2 5 3 4 6` (**`J64E5D`**, `lexAny_of_j64E5D`).
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64F
open Minimality.LexCell Minimality.GenRev Minimality.T24.ViewGen

/-- On the double wall `e4, e5 ⊥ N126`. -/
theorem j64f_n5e (F : S0xFac 9 s0x_S24 x) {v : Fin 7} (hv : oblX0 x v = 1) : ⟪F.N 5, x v - x 0⟫ = 0 := by
  rw [F.inner_sub 5 v 0, j64e5_ev5 F v, hv]; ring

/-- **Plane decomposition on the double wall**: a vector `w ⊥ N126` is a combination of `e4, e5`; in Gram form
`G ⟪N, w⟫ = A ⟪N, e4⟫ + B ⟪N, e5⟫` for every `N`, `G = |e4|² |e5|² - c²` (`gram_decomp`). -/
theorem j64f_dec (F : S0xFac 9 s0x_S24 x) (ha4 : oblX0 x 4 = 1) (ha5 : oblX0 x 5 = 1) {w : ℝ³}
    (hw : ⟪F.N 5, w⟫ = 0) : ∃ A B : ℝ, ∀ N : ℝ³,
    (⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2) * ⟪N, w⟫ =
      A * ⟪N, x 4 - x 0⟫ + B * ⟪N, x 5 - x 0⟫ := by
  have hp := Minimality.T24.SAT.det_perp' (x 4 - x 0) (x 5 - x 0) w (F.N 5) (j64f_n5e F ha4) (j64f_n5e F ha5)
  rw [hw, mul_zero] at hp
  have hN : 0 < ⟪F.N 5, F.N 5⟫ := real_inner_self_pos.2 (N_ne_zero F 5)
  have hd : det3 (x 4 - x 0) (x 5 - x 0) w = 0 := by
    rcases mul_eq_zero.mp hp with h | h
    · exact h
    · linarith
  refine ⟨⟪x 5 - x 0, x 5 - x 0⟫ * ⟪w, x 4 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ * ⟪w, x 5 - x 0⟫,
    ⟪x 4 - x 0, x 4 - x 0⟫ * ⟪w, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ * ⟪w, x 4 - x 0⟫, fun N => ?_⟩
  rw [Q45.gram_decomp, hd, zero_mul, add_zero]

/-- The sign bookkeeping of `j64f_12` (`d1 = (A1, B1)`, `d2 = (A2, B2)` in the basis `e4, e5`; `(a0, b0)`,
`(a1, b1)` the values of `N012`, `N016` on `e4, e5`; `c`, `E` those of the height `⟪·, e5⟫`). -/
theorem j64f_alg {c E A1 B1 A2 B2 a0 b0 a1 b1 : ℝ} (hc : 0 < c) (ha0 : a0 < 0) (ha1 : a1 < 0)
    (hB1 : 0 < B1) (k1 : A1 * a1 + B1 * b1 = 0) (k2 : A2 * a1 + B2 * b1 < 0)
    (k0 : (A2 - A1) * a0 + (B2 - B1) * b0 = 0) (k0' : 0 < A1 * a0 + B1 * b0) (hH : 0 < A1 * c + B1 * E) :
    0 < (A2 - A1) * c + (B2 - B1) * E := by
  have hX : A1 * B2 - B1 * A2 < 0 := by
    have e : a1 * (A1 * B2 - B1 * A2) = B2 * (A1 * a1 + B1 * b1) - B1 * (A2 * a1 + B2 * b1) := by ring
    rw [k1, mul_zero, zero_sub] at e
    have : 0 < a1 * (A1 * B2 - B1 * A2) := by rw [e]; nlinarith
    by_contra hn; push Not at hn; nlinarith
  have hDB : 0 < B2 - B1 := by
    have e : a0 * (A1 * B2 - B1 * A2) = (B2 - B1) * (A1 * a0 + B1 * b0) - B1 * ((A2 - A1) * a0 + (B2 - B1) * b0) := by
      ring
    rw [k0, mul_zero, sub_zero] at e
    have : 0 < a0 * (A1 * B2 - B1 * A2) := mul_pos_of_neg_of_neg ha0 hX
    rw [e] at this
    by_contra hn; push Not at hn; nlinarith
  have hQ : E * a0 - c * b0 < 0 := by
    have e : B1 * (E * a0 - c * b0) = a0 * (A1 * c + B1 * E) - c * (A1 * a0 + B1 * b0) := by ring
    have : B1 * (E * a0 - c * b0) < 0 := by rw [e]; nlinarith [mul_pos hc k0', mul_neg_of_neg_of_pos ha0 hH]
    by_contra hn; push Not at hn; nlinarith
  have e : a0 * ((A2 - A1) * c + (B2 - B1) * E) = c * ((A2 - A1) * a0 + (B2 - B1) * b0) + (B2 - B1) * (E * a0 - c * b0) := by
    ring
  rw [k0, mul_zero, zero_add] at e
  have : a0 * ((A2 - A1) * c + (B2 - B1) * E) < 0 := by rw [e]; exact mul_neg_of_pos_of_neg hDB hQ
  by_contra hn; push Not at hn; nlinarith

/-- **`1` below `2` along `e5` on the double wall once `6` is below `1`** (`c > 0`): with `d1 = x 1 - x 6`,
`d2 = x 2 - x 6` in the plane `span (e4, e5)` (`j64f_dec`), `046` gives `B1 > 0`, `016` (through `1 6`) and `012`
(through `1 2`) order the directions `d1`, `d2 - d1`, and the height `⟪·, e5⟫` is positive on `d1`, hence on
`d2 - d1` (`j64f_alg`). -/
theorem j64f_12 (F : S0xFac 9 s0x_S24 x) (ha4 : oblX0 x 4 = 1) (ha5 : oblX0 x 5 = 1)
    (hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) (h61 : ⟪x 6, x 5 - x 0⟫ < ⟪x 1, x 5 - x 0⟫) :
    ⟪x 1, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫ := by
  have w1 : ⟪F.N 5, x 1 - x 6⟫ = 0 := by
    rw [F.inner_sub 5 1 6, F.zero 5 1 (by decide), F.zero 5 6 (by decide)]; ring
  have w2 : ⟪F.N 5, x 2 - x 6⟫ = 0 := by
    rw [F.inner_sub 5 2 6, F.zero 5 2 (by decide), F.zero 5 6 (by decide)]; ring
  obtain ⟨A1, B1, D⟩ := j64f_dec F ha4 ha5 w1
  obtain ⟨A2, B2, E⟩ := j64f_dec F ha4 ha5 w2
  have hu0 : x 4 - x 0 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have n4u : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub 4 4 0, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have n4v : ⟪F.N 4, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub 4 5 0, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
  have hG := Q45.gram_pos (x 4 - x 0) (x 5 - x 0) (F.N 4) hu0 n4u (ne_of_lt n4v)
  generalize (⟪x 4 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ^ 2) = G at D E hG
  have n4d1 : ⟪F.N 4, x 1 - x 6⟫ < 0 := by
    rw [F.inner_sub 4 1 6, F.zero 4 6 (by decide)]; linarith [F.neg 4 1 (by decide)]
  have n1u : ⟪F.N 1, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub 1 4 0, F.zero 1 0 (by decide)]; linarith [F.neg 1 4 (by decide)]
  have n1d1 : ⟪F.N 1, x 1 - x 6⟫ = 0 := by
    rw [F.inner_sub 1 1 6, F.zero 1 1 (by decide), F.zero 1 6 (by decide)]; ring
  have n1d2 : ⟪F.N 1, x 2 - x 6⟫ < 0 := by
    rw [F.inner_sub 1 2 6, F.zero 1 6 (by decide)]; linarith [F.neg 1 2 (by decide)]
  have n0u : ⟪F.N 0, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub 0 4 0, F.zero 0 0 (by decide)]; linarith [F.neg 0 4 (by decide)]
  have n0d1 : 0 < ⟪F.N 0, x 1 - x 6⟫ := by
    rw [F.inner_sub 0 1 6, F.zero 0 1 (by decide)]; linarith [F.neg 0 6 (by decide)]
  have n0dd : ⟪F.N 0, x 2 - x 6⟫ = ⟪F.N 0, x 1 - x 6⟫ := by
    rw [F.inner_sub 0 2 6, F.inner_sub 0 1 6, F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
  have h1 : 0 < ⟪x 5 - x 0, x 1 - x 6⟫ := by
    rw [inner_sub_right, real_inner_comm (x 1) (x 5 - x 0), real_inner_comm (x 6) (x 5 - x 0)]; linarith
  have d4 := D (F.N 4); have d1 := D (F.N 1); have e1 := E (F.N 1); have d0 := D (F.N 0)
  have e0 := E (F.N 0); have dh := D (x 5 - x 0); have eh := E (x 5 - x 0)
  rw [n4u, mul_zero, zero_add] at d4
  rw [n1d1, mul_zero] at d1
  rw [n0dd] at e0
  rw [real_inner_comm (x 4 - x 0) (x 5 - x 0)] at dh eh
  have hB1 : 0 < B1 := by
    have : G * ⟪F.N 4, x 1 - x 6⟫ < 0 := mul_neg_of_pos_of_neg hG n4d1
    rw [d4] at this; by_contra hn; push Not at hn; nlinarith
  have k2 : A2 * ⟪F.N 1, x 4 - x 0⟫ + B2 * ⟪F.N 1, x 5 - x 0⟫ < 0 := by
    rw [← e1]; exact mul_neg_of_pos_of_neg hG n1d2
  have k0 : (A2 - A1) * ⟪F.N 0, x 4 - x 0⟫ + (B2 - B1) * ⟪F.N 0, x 5 - x 0⟫ = 0 := by linarith
  have k0' : 0 < A1 * ⟪F.N 0, x 4 - x 0⟫ + B1 * ⟪F.N 0, x 5 - x 0⟫ := by rw [← d0]; exact mul_pos hG n0d1
  have hH : 0 < A1 * ⟪x 4 - x 0, x 5 - x 0⟫ + B1 * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [← dh]; exact mul_pos hG h1
  have key := j64f_alg hc n0u n1u hB1 d1.symm k2 k0 k0' hH
  have : 0 < G * (⟪x 5 - x 0, x 2 - x 6⟫ - ⟪x 5 - x 0, x 1 - x 6⟫) := by
    rw [mul_sub, dh, eh]; linarith
  have h21 := pos_of_mul_pos_right this hG.le
  rw [inner_sub_right, inner_sub_right, real_inner_comm (x 2) (x 5 - x 0), real_inner_comm (x 1) (x 5 - x 0)] at h21
  linarith

def rimE5D : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]
def UE5D : Finset (Fin 9) := {5, 6, 7, 8}
def DnE5D : Finset (Fin 9) := {0, 1, 2, 3, 4}

set_option maxHeartbeats 2000000 in
/-- **`J64E5D`: the `e5` view on the double wall**: on the tie with the right angle `0 4 3`, `c > 0`,
`a4 = a5 = 1`, `6` below `1` and `5` above `2` or `3` along `e5`, the view `(x 5 - x 0, x 4 - x 5, -N3)` is a lex
cell (up `126 235 236 346`, `126` edge-on at levels 1, 2 and up at level 3 by `j64_n5n3`; rim `1 2 5 3 4 6` with
`4 < 3`, `4 ~ 6` broken at level 3, `6 < 1 < 2` by `j64f_12`). -/
theorem lexAny_of_j64E5D (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) (ha4 : oblX0 x 4 = 1) (ha5 : oblX0 x 5 = 1)
    (h61 : ⟪x 6, x 5 - x 0⟫ < ⟪x 1, x 5 - x 0⟫)
    (hlet : ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∨ ⟪x 3, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫) : Gen.LexAny F := by
  obtain ⟨s, t, hs0, ht0, _hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hs1 := (j64e5_s F ht0 hdec hra).1 hc
  obtain ⟨k7, k8⟩ := j64e5_quad F hdec
  have q7 : 0 < ⟪F.N 7, x 5 - x 0⟫ := by
    have : 0 < t * ⟪F.N 7, x 5 - x 0⟫ := by
      rw [k7]; nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - s) (by linarith [F.neg 7 0 (by decide)] :
        (0 : ℝ) < -F.f 7 (x 0)), mul_pos hs0 (by linarith [F.neg 7 4 (by decide)] : (0 : ℝ) < -F.f 7 (x 4))]
    exact pos_of_mul_pos_right this ht0.le
  have q8 : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
    have : 0 < t * ⟪F.N 8, x 5 - x 0⟫ := by
      rw [k8]; nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - s) (by linarith [F.neg 8 0 (by decide)] :
        (0 : ℝ) < -F.f 8 (x 0))]
    exact pos_of_mul_pos_right this ht0.le
  have z50 : ⟪F.N 5, x 5 - x 0⟫ = 0 := j64f_n5e F ha5
  have z51 : ⟪F.N 5, x 4 - x 5⟫ = 0 := by
    rw [show x 4 - x 5 = (x 4 - x 0) - (x 5 - x 0) by abel, inner_sub_right, j64f_n5e F ha4, z50, sub_zero]
  have p52 : 0 < ⟪F.N 5, -F.N 3⟫ := by rw [inner_neg_right]; linarith [j64_n5n3 F h4 h5]
  have r46a : ⟪x 4, x 5 - x 0⟫ = ⟪x 6, x 5 - x 0⟫ := by
    have := h5; rw [inner_sub_left] at this; linarith
  have r46b : ⟪x 4, x 4 - x 5⟫ = ⟪x 6, x 4 - x 5⟫ := by
    have e : ⟪x 6 - x 4, x 4 - x 5⟫ = ⟪x 6 - x 4, x 4 - x 0⟫ - ⟪x 6 - x 4, x 5 - x 0⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    rw [h4, h5, sub_zero, inner_sub_left] at e; linarith
  exact lexAny_of_view F ![.pair 5 0, .pair 4 5, .nrm 3 false] 0 rimE5D UE5D DnE5D
    [(7, 0, .pos), (8, 0, .pos), (5, 0, .zero), (5, 1, .zero), (5, 2, .pos)] ⟨q7, q8, z50, z51, p52⟩
    [[(4, 6, 0, .zero)], [(4, 6, 1, .zero)], [(4, 3, 0, .neg)], [(6, 1, 0, .neg)], [(1, 2, 0, .neg)],
      [(2, 5, 0, .neg), (3, 5, 0, .neg)]]
    ⟨r46a, r46b, j64e5_43 F hra, h61, j64f_12 F ha4 ha5 hc h61, hlet⟩
    [] trivial [] trivial (by decide)

end IJ64F

end Minimality.T24.OSpec

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64FRes
open Minimality.LexCell

/-- What `J64E5D` leaves: on the tie with the right angle `0 4 3`, `c ≤ 0`, off the double wall, `1` at or below
`6` along `e5`, or the `5`-valley (`5` at or below both `2` and `3` along `e5`).  A condition on `x` alone;
`_F` only fixes the labelling (so that `J64E5DL (π24 F)` reads the mirror). -/
def J64E5DL {x : Fin 7 → ℝ³} (_F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
    ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∨ oblX0 x 4 ≠ 1 ∨ oblX0 x 5 ≠ 1 ∨ ⟪x 1, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫ ∨
      (⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫)

/-- **Without a lex cell the right-angle `64` tie satisfies `J64E5DL`** (`lexAny_of_j64E5D`). -/
theorem j64E5DL_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) : J64E5DL F := by
  intro h4 h5 hra
  by_contra hn
  simp only [not_or, not_le, not_and_or, not_not] at hn
  obtain ⟨hc, ha4, ha5, h61, hv⟩ := hn
  exact hL (lexAny_of_j64E5D F h4 h5 hra hc ha4 ha5 h61 hv)

/-- The double-wall narrowing on both sides: `J64E5DL F` (the `64` tie) and `J64E5DL (π24 F)` (the `52` tie with
the right angle `0 5 3`). -/
def J64RightF {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64E5DL F ∧ J64E5DL (Sym.sym24 F)

/-- **Without a lex cell, `J64RightF F`** (`j64E5DL_of` for `F` and `π24 F`). -/
theorem j64RightF_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) : J64RightF F :=
  ⟨j64E5DL_of F hL, j64E5DL_of (Sym.sym24 F) (fun h => hL (Sym.lexAny_sym F h))⟩

/-- `Q45ResWR31` with the double wall of the right-angle ties narrowed (`J64RightF`). -/
def Q45ResWR38 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR31 F ∧ J64RightF F

/-- **On the hole, `Q45ResWR31 ⊆ Q45ResWR38`** (`j64RightF_of`). -/
theorem q45ResWR38_of_R31 {F : S0xFac 9 s0x_S24 x} (hr : Q45ResWR31 F) (hF : HoleFull x F) : Q45ResWR38 F :=
  ⟨hr, j64RightF_of F hF.1.2.2.2.1⟩

/-- [OPEN] **The special piece with the double wall of the right-angle ties narrowed, Rupert form**:
`OpenSpecialR31` with `Q45ResWR38` in place of `Q45ResWR31` (equivalent to it: `openSpecialR38_iff_R31`). -/
def OpenSpecialR38 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR38 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR38 ↔ OpenSpecialR31` (`q45ResWR38_of_R31`; the other direction is
`Q45ResWR38 ⊆ Q45ResWR31`). -/
theorem openSpecialR38_iff_R31 : OpenSpecialR38 ↔ OpenSpecialR31 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR38_of_R31 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR38 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R38 (h : OpenSpecialR38) : OpenSpecialQU :=
  openSpecialQU_of_R31 (openSpecialR38_iff_R31.1 h)

/-- [PROVED] Generic + special (double wall of the right-angle ties narrowed) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R38 (h1 : OpenOB1) (h2 : OpenSpecialR38) : Open24Rupert :=
  open24Rupert_of_split_R31 h1 (openSpecialR38_iff_R31.1 h2)

end IJ64FRes

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR38` (J64VALLEY). -/
theorem open24Rupert_of_cellCoverEmpty28_R38 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR38) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R31 hN (OSpec.openSpecialR38_iff_R31.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR38`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R38 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR38) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R31 hN (OSpec.openSpecialR38_iff_R31.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR38`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R38 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR38) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R31 hN (OSpec.openSpecialR38_iff_R31.1 hS)

end Minimality.T24.Cell
