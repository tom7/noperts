module

public import Minimality.Type24OffOB1IE26D

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the whole `τ > 0` half of `E26M` by one derived view (job E26MSTRUCT)

nopert229 notes/RESMAP-OFFOB1.md section E26MSTRUCT.  Four earlier jobs (IMPE26 .. IMPE26D) closed parts of the
`τ > 0` half of `E26M` by views with NAMED letters, and each fresh adversary found new uncovered sides.  Here
`s = 1`, `TBs1`, `D = ⟪x 2 - x 6, x 4 - x 0⟫ ≥ 0`, `τ = ⟪x 0 - x 1, x 2 - x 6⟫ > 0` is closed by ONE view whose
letters are all derived (`B`, `Z` and the sign of `⟪e4, e5⟫` are not used): the edge view along `d = x 2 - x 6`
with level 2 `x 0 - x 2` and level 3 `x 4 - x 3` (`levE26P`), rim `0 1 2 3 4` (`rimEM`, `UEM` / `DnEM`).

* facets: every sign by membership in `{2, 6}` (level 1) and `{0, 2}` (level 2, the edge-on `126`, `236`), except
  `0345`, up by `⟪N3, d⟫ > 0` (`ie26_par` on `D = 0`; `e26q_dep` on `D ≥ 0`).
* `D = 0` (`lexAny_of_e26Vert`, "VERT26"): `d ⊥ e4, e5`, so `d ∥ N3` (`e26p_par`: `|d|² ⟪N3, z⟫ = ⟪z, d⟫ ⟪N3, d⟫`,
  four Gram decompositions).  `0 3 4` tie on top at level 1, `1` (`τ`) and `2` (`e26p_par` at `z = x 2 - x 0`)
  below; at level 2 `4` is not a valley of the path `3 4 0`: `⟪e4, y⟫ < 0 ∨ ⟪e5, y⟫ > 0`, `y = x 2 - x 0`
  (`e26p_lev2`).  Mechanism: `y = p e4 + q e5 + ρ d` with `p < 0` (facet `025`) and `q > 0` (facet `046`); if both
  letters failed, `|p e4 + q e5|² = p ⟪e4, y⟫ + q ⟪e5, y⟫ ≤ 0`.  In Lean `G p = E a - C b`, `G q = A b - C a`
  (`a = ⟪e4, y⟫`, `b = ⟪e5, y⟫`) and `A (a (G p) + b (G q)) = (G q)² + G a² > 0`.
* `D > 0` (`lexAny_of_e26VertQ`, "VERT26D"): `3`, `4` tie at height `D` above `0`, `1` and `2` below `0`; `2` below
  `0` and `⟪N3, d⟫ > 0` from the dependency `G' d = α' N3 + β' N025` in `e5^⊥` (`e26q_dep`: `β' ≤ 0` from `D ≥ 0`,
  `α' > 0` from `τ > 0`).  No level-2 letter (the tied pair `3 4` is adjacent on the rim).

`lexAny_of_e26Edge` (`D ≥ 0`, `τ > 0`).  Residue `E26M27Fail F = E26M23Fail F ∧ τ ≤ 0`,
`Q45ResWR27 = Q45ResWR23 ∧ E26M27Res`, **`OpenSpecialR27`** (equivalent to `OpenSpecialR23`), chains `..._R27`.
What is left of `E26M` is the `τ < 0` part with `⟪e4, e5⟫ = 0` or `K D > 0` (IMPE26).
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IE26E
open Minimality.LexCell

/-- The levels of the edge-`26` view with level 2 `x 0 - x 2`. -/
abbrev levE26P : Fin 3 → ViewGen.Lev := ![.pair 2 6, .pair 0 2, .pair 4 3]

/-- The rim facts of the edge-`26` view: `0 3 4` tie on top at level 1, `1` and `2` below, and at level 2 `4`
above `0` or above `3`. -/
abbrev rfE26P : List (List ViewGen.RimAtom) :=
  [[(3, 0, 0, .zero)], [(4, 0, 0, .zero)], [(4, 3, 0, .zero)], [(1, 0, 0, .neg)], [(1, 3, 0, .neg)],
    [(1, 4, 0, .neg)], [(2, 0, 0, .neg)], [(2, 3, 0, .neg)], [(2, 4, 0, .neg)], [(4, 0, 1, .pos), (4, 3, 1, .pos)]]

/-- The certificate: rim `0 1 2 3 4`, `0345` up at level 1 as a fact, every other facet sign by membership. -/
theorem e26P_ok : ViewGen.viewOK levE26P rimEM UEM DnEM [(3, 0, .pos)] rfE26P [] [] = true := by decide

/-- Negative control: without the level-2 clause the rim is not certified (`4` could be a valley). -/
example : ViewGen.viewOK levE26P rimEM UEM DnEM [(3, 0, .pos)]
    [[(3, 0, 0, .zero)], [(4, 0, 0, .zero)], [(4, 3, 0, .zero)], [(1, 0, 0, .neg)], [(1, 3, 0, .neg)],
      [(1, 4, 0, .neg)], [(2, 0, 0, .neg)], [(2, 3, 0, .neg)], [(2, 4, 0, .neg)]] [] [] = false := by decide

/-- Negative control: without `2` below the top the rim is not certified. -/
example : ViewGen.viewOK levE26P rimEM UEM DnEM [(3, 0, .pos)]
    [[(3, 0, 0, .zero)], [(4, 0, 0, .zero)], [(4, 3, 0, .zero)], [(1, 0, 0, .neg)], [(1, 3, 0, .neg)],
      [(1, 4, 0, .neg)], [(4, 0, 1, .pos), (4, 3, 1, .pos)]] [] [] = false := by decide

/-- **Two vectors orthogonal to `u, v` are parallel** (inner-product form, named lemma "E26Ppar"):
`|d|² ⟪N, z⟫ = ⟪z, d⟫ ⟪N, d⟫` for every `z`, when `d, N ⊥ u, v` and `u, v` are independent (Gram `G > 0`). -/
theorem e26p_par (u v d N z : ℝ³) (hdu : ⟪d, u⟫ = 0) (hdv : ⟪d, v⟫ = 0) (hNu : ⟪N, u⟫ = 0) (hNv : ⟪N, v⟫ = 0)
    (hG : 0 < ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2) : ⟪d, d⟫ * ⟪N, z⟫ = ⟪z, d⟫ * ⟪N, d⟫ := by
  have g1 := Q45.gram_decomp u v z N
  have g2 := Q45.gram_decomp u v z d
  have g3 := Q45.gram_decomp u v d N
  have g4 := Q45.gram_decomp u v d d
  simp only [hdu, hdv, hNu, hNv, mul_zero, sub_zero, zero_add, add_zero] at g1 g2 g3 g4
  set G := ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2
  have hzd : ⟪z, d⟫ = ⟪d, z⟫ := real_inner_comm _ _
  have key : G * G * (⟪d, d⟫ * ⟪N, z⟫ - ⟪z, d⟫ * ⟪N, d⟫) = 0 := by
    rw [hzd]
    linear_combination (G * ⟪N, z⟫) * g4 + (det3 u v d * det3 u v d) * g1 - (G * ⟪N, d⟫) * g2 -
      (det3 u v z * det3 u v d) * g3
  have hGG : G * G ≠ 0 := mul_ne_zero hG.ne' hG.ne'
  have := (mul_eq_zero.1 key).resolve_left hGG
  linarith

/-- **The level-2 letter of the edge-`26` view** (named lemma "E26Plev2"): on `TBs1`, `D = 0`, `τ > 0`,
`⟪e4, x 2 - x 0⟫ < 0` or `⟪e5, x 2 - x 0⟫ > 0`.  The plane coordinates `p < 0 < q` of `x 2 - x 0` come from the
facets `025` and `046` (signs of `det3` products via `ie26_par`), then `|p e4 + q e5|² > 0`. -/
theorem e26p_lev2 (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusBs1 x) (hD0 : ⟪x 2 - x 6, x 4 - x 0⟫ = 0)
    (htau : 0 < ⟪x 0 - x 1, x 2 - x 6⟫) : ⟪x 4 - x 0, x 2 - x 0⟫ < 0 ∨ 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by
  have h3d : 0 < ⟪F.N 3, x 2 - x 6⟫ := by
    rw [real_inner_comm]; exact (pos_iff_pos_of_mul_pos (ie26_par F hT hD0 htau.ne')).1 htau
  set u := x 4 - x 0
  set v := x 5 - x 0
  set d := x 2 - x 6
  set y := x 2 - x 0
  have hdu : ⟪d, u⟫ = 0 := hD0
  have hdv : ⟪d, v⟫ = 0 := by
    unfold Q45TieLocusBs1 at hT; simp only [d, v]; rw [inner_sub_left]; linarith
  have h3u : ⟪F.N 3, u⟫ = 0 := by rw [F.inner_sub 3 4 0, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have h3v : ⟪F.N 3, v⟫ = 0 := by rw [F.inner_sub 3 5 0, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have h3y : ⟪F.N 3, y⟫ < 0 := by
    rw [F.inner_sub 3 2 0, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)]
  have hMv : ⟪F.N 2, v⟫ = 0 := by rw [F.inner_sub 2 5 0, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
  have hMy : ⟪F.N 2, y⟫ = 0 := by rw [F.inner_sub 2 2 0, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  have hMu : ⟪F.N 2, u⟫ < 0 := by
    rw [F.inner_sub 2 4 0, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
  have hMd : 0 < ⟪F.N 2, d⟫ := by
    rw [F.inner_sub 2 2 6, F.zero 2 2 (by decide)]; linarith [F.neg 2 6 (by decide)]
  have hKu : ⟪F.N 4, u⟫ = 0 := by rw [F.inner_sub 4 4 0, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have hKv : ⟪F.N 4, v⟫ < 0 := by
    rw [F.inner_sub 4 5 0, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
  have hKy : ⟪F.N 4, y⟫ < 0 := by
    rw [F.inner_sub 4 2 0, F.zero 4 0 (by decide)]; linarith [F.neg 4 2 (by decide)]
  have hKd : ⟪F.N 4, d⟫ < 0 := by
    rw [F.inner_sub 4 2 6, F.zero 4 6 (by decide)]; linarith [F.neg 4 2 (by decide)]
  have hu : u ≠ 0 := by
    intro h0
    have e := F.inner_sub 8 4 0
    rw [show x 4 - x 0 = u from rfl, h0, inner_zero_right, F.zero 8 4 (by decide)] at e
    linarith [F.neg 8 0 (by decide)]
  have hG := Q45.gram_pos u v (F.N 4) hu hKu hKv.ne
  have hA : 0 < ⟪u, u⟫ := real_inner_self_pos.mpr hu
  have gy3 := Q45.gram_decomp u v y (F.N 3)
  have gd3 := Q45.gram_decomp u v d (F.N 3)
  have gdM := Q45.gram_decomp u v d (F.N 2)
  have gdK := Q45.gram_decomp u v d (F.N 4)
  have gyM := Q45.gram_decomp u v y (F.N 2)
  have gyK := Q45.gram_decomp u v y (F.N 4)
  simp only [h3u, h3v, hdu, hdv, mul_zero, sub_zero, zero_mul, zero_add, add_zero] at gy3 gd3 gdM
  simp only [hdu, hdv, hMv, hMy, hKu, mul_zero, sub_zero, zero_mul, zero_add, add_zero] at gdK gyM gyK
  set G := ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2
  set δy := det3 u v y
  set δd := det3 u v d
  have hd3 : 0 < G * ⟪F.N 3, d⟫ := mul_pos hG h3d
  -- `δy δM < 0` and `δy δK > 0` (sign transport through `δd δ3 = G ⟪N3, d⟫ > 0`)
  have eM : (δy * det3 u v (F.N 2)) * (G * ⟪F.N 3, d⟫) = (G * ⟪F.N 3, y⟫) * (G * ⟪F.N 2, d⟫) := by
    rw [gd3, gy3, gdM]; ring
  have eK : (δy * det3 u v (F.N 4)) * (G * ⟪F.N 3, d⟫) = (G * ⟪F.N 3, y⟫) * (G * ⟪F.N 4, d⟫) := by
    rw [gd3, gy3, gdK]; ring
  have sM : δy * det3 u v (F.N 2) < 0 := by
    by_contra hc
    push Not at hc
    have h1 := mul_nonneg hc hd3.le
    have h2 : (G * ⟪F.N 3, y⟫) * (G * ⟪F.N 2, d⟫) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hG h3y) (mul_pos hG hMd)
    linarith
  have sK : 0 < δy * det3 u v (F.N 4) := by
    by_contra hc
    push Not at hc
    have h1 := mul_nonpos_of_nonpos_of_nonneg hc hd3.le
    have h2 : 0 < (G * ⟪F.N 3, y⟫) * (G * ⟪F.N 4, d⟫) :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hG h3y) (mul_neg_of_pos_of_neg hG hKd)
    linarith
  -- plane coordinates: `G p = E a - C b < 0`, `G q = A b - C a > 0`
  set a := ⟪y, u⟫
  set b := ⟪y, v⟫
  have hp : ⟪v, v⟫ * a - ⟪u, v⟫ * b < 0 := by
    by_contra hc
    push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos hc hMu.le
    linarith
  have hq : 0 < ⟪u, u⟫ * b - ⟪u, v⟫ * a := by
    by_contra hc
    push Not at hc
    have := mul_nonneg_of_nonpos_of_nonpos hc hKv.le
    have h2 : G * ⟪F.N 4, y⟫ < 0 := mul_neg_of_pos_of_neg hG hKy
    linarith
  have hau : ⟪u, y⟫ = a := real_inner_comm _ _
  have hbv : ⟪v, y⟫ = b := real_inner_comm _ _
  rw [hau, hbv]
  by_contra hc
  push Not at hc
  obtain ⟨ha, hb⟩ := hc
  have k1 := mul_nonpos_of_nonneg_of_nonpos ha hp.le
  have k2 := mul_nonpos_of_nonpos_of_nonneg hb hq.le
  have key : ⟪u, u⟫ * (a * (⟪v, v⟫ * a - ⟪u, v⟫ * b) + b * (⟪u, u⟫ * b - ⟪u, v⟫ * a)) =
      (⟪u, u⟫ * b - ⟪u, v⟫ * a) ^ 2 + G * a ^ 2 := by simp only [G]; ring
  have k3 : ⟪u, u⟫ * (a * (⟪v, v⟫ * a - ⟪u, v⟫ * b) + b * (⟪u, u⟫ * b - ⟪u, v⟫ * a)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith)
  have k4 : 0 < (⟪u, u⟫ * b - ⟪u, v⟫ * a) ^ 2 + G * a ^ 2 := by positivity
  linarith

/-- **The edge-`26` view closes `D = 0`, `τ > 0` on `s = 1`** (named lemma "VERT26"): the view
`(x 2 - x 6, x 0 - x 2, x 4 - x 3)`, rim `0 1 2 3 4`, every letter derived (`e26p_par`, `e26p_lev2`, `ie26_par`). -/
theorem lexAny_of_e26Vert (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : 0 < t)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (hD0 : ⟪x 2 - x 6, x 4 - x 0⟫ = 0) (htau : 0 < ⟪x 0 - x 1, x 2 - x 6⟫) : Gen.LexAny F := by
  have h3d : 0 < ⟪F.N 3, x 2 - x 6⟫ := by
    rw [real_inner_comm]; exact (pos_iff_pos_of_mul_pos (ie26_par F hT hD0 htau.ne')).1 htau
  have hdu : ⟪x 2 - x 6, x 4 - x 0⟫ = 0 := hD0
  have hdv : ⟪x 2 - x 6, x 5 - x 0⟫ = 0 := by
    unfold Q45TieLocusBs1 at hT; rw [inner_sub_left]; linarith
  have h3u : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub 3 4 0, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have h3v : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub 3 5 0, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have hKu : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub 4 4 0, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have hKv : ⟪F.N 4, x 5 - x 0⟫ ≠ 0 := by
    rw [F.inner_sub 4 5 0, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
  have hu : x 4 - x 0 ≠ 0 := by
    intro h0
    have e := F.inner_sub 8 4 0
    rw [h0, inner_zero_right, F.zero 8 4 (by decide)] at e
    linarith [F.neg 8 0 (by decide)]
  have hG := Q45.gram_pos (x 4 - x 0) (x 5 - x 0) (F.N 4) hu hKu hKv
  -- level 1 along `d`: `0 3 4` tie, `1` and `2` below
  have d40 : ⟪x 4, x 2 - x 6⟫ = ⟪x 0, x 2 - x 6⟫ := by
    have := hdu; rw [real_inner_comm, inner_sub_left] at this; linarith
  have d30 : ⟪x 3, x 2 - x 6⟫ = ⟪x 0, x 2 - x 6⟫ := by
    have e : ⟪x 3 - x 0, x 2 - x 6⟫ = 0 := by
      rw [hdec, inner_add_left, inner_smul_left, inner_smul_left, real_inner_comm, hdu, real_inner_comm, hdv]
      simp
    rw [inner_sub_left] at e; linarith
  have d10 : ⟪x 1, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫ := by
    have := htau; rw [inner_sub_left] at this; linarith
  have d20 : ⟪x 2, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫ := by
    have hp := e26p_par (x 4 - x 0) (x 5 - x 0) (x 2 - x 6) (F.N 3) (x 2 - x 0) hdu hdv h3u h3v hG
    have h3y : ⟪F.N 3, x 2 - x 0⟫ < 0 := by
      rw [F.inner_sub 3 2 0, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)]
    have hdd : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := by
      have h26 : x 2 - x 6 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
      exact real_inner_self_pos.mpr h26
    have h1 : ⟪x 2 - x 0, x 2 - x 6⟫ * ⟪F.N 3, x 2 - x 6⟫ < 0 := by
      rw [← hp]; exact mul_neg_of_pos_of_neg hdd h3y
    have h2 : ⟪x 2 - x 0, x 2 - x 6⟫ < 0 := by
      by_contra hc; push Not at hc; have := mul_nonneg hc h3d.le; linarith
    rw [inner_sub_left] at h2; linarith
  -- level 2 along `x 0 - x 2`: `4` above `0` or above `3`
  have l2 : ⟪x 0, x 0 - x 2⟫ < ⟪x 4, x 0 - x 2⟫ ∨ ⟪x 3, x 0 - x 2⟫ < ⟪x 4, x 0 - x 2⟫ := by
    have h43 : x 4 - x 3 = (-t) • (x 5 - x 0) := by
      have : x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) := by abel
      rw [this, hdec, one_smul, neg_smul]; abel
    rcases e26p_lev2 F hT hD0 htau with h | h
    · left
      have e : ⟪x 4 - x 0, x 0 - x 2⟫ = -⟪x 4 - x 0, x 2 - x 0⟫ := by
        rw [← inner_neg_right, neg_sub]
      have : 0 < ⟪x 4 - x 0, x 0 - x 2⟫ := by rw [e]; linarith
      rw [inner_sub_left] at this; linarith
    · right
      have e : ⟪x 4 - x 3, x 0 - x 2⟫ = t * ⟪x 5 - x 0, x 2 - x 0⟫ := by
        rw [h43, inner_smul_left, ← neg_sub (x 2) (x 0), inner_neg_right]; simp
      have : 0 < ⟪x 4 - x 3, x 0 - x 2⟫ := by rw [e]; exact mul_pos ht h
      rw [inner_sub_left] at this; linarith
  exact ViewGen.lexAny_of_view F levE26P ![0, 0, 0] rimEM UEM DnEM [(3, 0, .pos)] h3d rfE26P
    ⟨d30, d40, d40.trans d30.symm, d10, d10.trans_eq d30.symm, d10.trans_eq d40.symm, d20,
      d20.trans_eq d30.symm, d20.trans_eq d40.symm, l2⟩ [] trivial [] trivial e26P_ok

/-! ### `D > 0`: the same view, `3 = 4` above `0` at level 1 -/

/-- The rim facts of the edge-`26` view on `D > 0`: `3 = 4` on top at level 1, `0` below them, `1` and `2` below
`0`. -/
abbrev rfE26Q : List (List ViewGen.RimAtom) :=
  [[(4, 3, 0, .zero)], [(0, 3, 0, .neg)], [(0, 4, 0, .neg)], [(1, 0, 0, .neg)], [(1, 3, 0, .neg)],
    [(1, 4, 0, .neg)], [(2, 0, 0, .neg)], [(2, 3, 0, .neg)], [(2, 4, 0, .neg)]]

/-- The certificate on `D > 0` (no level-2 rim letter: the tied top pair `3 4` is adjacent on the rim). -/
theorem e26Q_ok : ViewGen.viewOK levE26P rimEM UEM DnEM [(3, 0, .pos)] rfE26Q [] [] = true := by decide

/-- Negative control: without `2` below `0` the `D > 0` rim is not certified. -/
example : ViewGen.viewOK levE26P rimEM UEM DnEM [(3, 0, .pos)]
    [[(4, 3, 0, .zero)], [(0, 3, 0, .neg)], [(0, 4, 0, .neg)], [(1, 0, 0, .neg)], [(1, 3, 0, .neg)],
      [(1, 4, 0, .neg)]] [] [] = false := by decide

/-- **`0345` up and `2` below `0` along `d` on `D ≥ 0`, `τ > 0`** (named lemma "E26Qdep"): `d`, `N3` and `N025`
are orthogonal to `e5`, so `G' d = α' N3 + β' N025` (`G' > 0` the Gram determinant of `N3, N025`); `D ≥ 0` gives
`β' ≤ 0` (evaluate at `e4`), `τ > 0` gives `α' > 0` (at `x 1 - x 0`), then `⟪N3, d⟫ > 0` (at `d`) and
`⟪x 2 - x 0, d⟫ < 0` (at `x 2 - x 0`, where `N025` vanishes). -/
theorem e26q_dep (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusBs1 x) (hD : 0 ≤ ⟪x 2 - x 6, x 4 - x 0⟫)
    (htau : 0 < ⟪x 0 - x 1, x 2 - x 6⟫) :
    0 < ⟪F.N 3, x 2 - x 6⟫ ∧ ⟪x 2 - x 0, x 2 - x 6⟫ < 0 := by
  set d := x 2 - x 6
  set N := F.N 3
  set M := F.N 2
  have hdv : ⟪x 5 - x 0, d⟫ = 0 := by
    unfold Q45TieLocusBs1 at hT; simp only [d]; rw [real_inner_comm, inner_sub_left]; linarith
  have hNv : ⟪x 5 - x 0, N⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub 3 5 0, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have hMv : ⟪x 5 - x 0, M⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub 2 5 0, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
  have hNu : ⟪x 4 - x 0, N⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub 3 4 0, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have hMu : ⟪x 4 - x 0, M⟫ < 0 := by
    rw [real_inner_comm, F.inner_sub 2 4 0, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
  have hMy : ⟪x 2 - x 0, M⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub 2 2 0, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  have hNy : ⟪x 2 - x 0, N⟫ < 0 := by
    rw [real_inner_comm, F.inner_sub 3 2 0, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)]
  have hMd : 0 < ⟪d, M⟫ := by
    rw [real_inner_comm, F.inner_sub 2 2 6, F.zero 2 2 (by decide)]; linarith [F.neg 2 6 (by decide)]
  have hN1 : ⟪x 1 - x 0, N⟫ < 0 := by
    rw [real_inner_comm, F.inner_sub 3 1 0, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
  have hM1 : ⟪x 1 - x 0, M⟫ < 0 := by
    rw [real_inner_comm, F.inner_sub 2 1 0, F.zero 2 0 (by decide)]; linarith [F.neg 2 1 (by decide)]
  have hd4 : 0 ≤ ⟪x 4 - x 0, d⟫ := by rw [real_inner_comm]; exact hD
  have hd1 : ⟪x 1 - x 0, d⟫ < 0 := by
    have e : ⟪x 1 - x 0, d⟫ = -⟪x 0 - x 1, d⟫ := by rw [← inner_neg_left, neg_sub]
    rw [e]; linarith
  have hG : 0 < ⟪N, N⟫ * ⟪M, M⟫ - ⟪N, M⟫ ^ 2 :=
    Q45.gram_pos N M (x 4 - x 0) (ViewGen.N_ne_zero F 3) hNu hMu.ne
  set G := ⟪N, N⟫ * ⟪M, M⟫ - ⟪N, M⟫ ^ 2
  -- `det3 N M d = 0` (all three are orthogonal to `e5`, and `det3 N M e5 ≠ 0`)
  have gv := Q45.gram_decomp N M d (x 5 - x 0)
  have gvv := Q45.gram_decomp N M (x 5 - x 0) (x 5 - x 0)
  simp only [hNv, hMv, hdv, mul_zero, zero_add] at gv gvv
  have hv0 : x 5 - x 0 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have hvv : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.mpr hv0
  have hdet : det3 N M d = 0 := by
    have h1 : det3 N M d * det3 N M (x 5 - x 0) = 0 := by linarith
    have h2 : det3 N M (x 5 - x 0) * det3 N M (x 5 - x 0) ≠ 0 := by
      have : 0 < G * ⟪x 5 - x 0, x 5 - x 0⟫ := mul_pos hG hvv
      intro h; nlinarith
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd (by rw [h]; ring) h2
  -- the dependency, evaluated at `e4`, `x 1 - x 0`, `d`, `x 2 - x 0`
  have dep : ∀ z : ℝ³, G * ⟪z, d⟫ = (⟪M, M⟫ * ⟪d, N⟫ - ⟪N, M⟫ * ⟪d, M⟫) * ⟪z, N⟫ +
      (⟪N, N⟫ * ⟪d, M⟫ - ⟪N, M⟫ * ⟪d, N⟫) * ⟪z, M⟫ := by
    intro z
    have g := Q45.gram_decomp N M d z
    rw [hdet, zero_mul, add_zero] at g
    exact g
  set α := ⟪M, M⟫ * ⟪d, N⟫ - ⟪N, M⟫ * ⟪d, M⟫
  set β := ⟪N, N⟫ * ⟪d, M⟫ - ⟪N, M⟫ * ⟪d, N⟫
  have e4 := dep (x 4 - x 0)
  have e1 := dep (x 1 - x 0)
  have ed := dep d
  have ey := dep (x 2 - x 0)
  rw [hNu, mul_zero, zero_add] at e4
  rw [hMy, mul_zero, add_zero] at ey
  have hβ : β ≤ 0 := by
    by_contra hc
    push Not at hc
    have := mul_neg_of_pos_of_neg hc hMu
    have := mul_nonneg hG.le hd4
    linarith
  have hα : 0 < α := by
    by_contra hc
    push Not at hc
    have k1 := mul_nonneg_of_nonpos_of_nonpos hc hN1.le
    have k2 := mul_nonneg_of_nonpos_of_nonpos hβ hM1.le
    have k3 := mul_neg_of_pos_of_neg hG hd1
    linarith
  have hdd : 0 < ⟪d, d⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  constructor
  · have k1 := mul_nonpos_of_nonpos_of_nonneg hβ hMd.le
    have k2 := mul_pos hG hdd
    have k3 : 0 < α * ⟪d, N⟫ := by linarith
    have := (pos_iff_pos_of_mul_pos k3).1 hα
    rw [real_inner_comm]; exact this
  · have k1 := mul_neg_of_pos_of_neg hα hNy
    have k2 : G * ⟪x 2 - x 0, d⟫ < 0 := by linarith
    by_contra hc
    push Not at hc
    have := mul_nonneg hG.le hc
    linarith

/-- **The edge-`26` view closes `D > 0`, `τ > 0` on `s = 1`** (named lemma "VERT26D"): the view of
`lexAny_of_e26Vert`; at level 1 `3` and `4` tie at height `D` above `0` (`s = 1`, `TBs1`), `1` (`τ`) and `2`
(`e26q_dep`) below `0`; `0345` up by `e26q_dep`. -/
theorem lexAny_of_e26VertQ (F : S0xFac 9 s0x_S24 x) {t : ℝ}
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (hD : 0 < ⟪x 2 - x 6, x 4 - x 0⟫) (htau : 0 < ⟪x 0 - x 1, x 2 - x 6⟫) : Gen.LexAny F := by
  obtain ⟨h3d, h2d⟩ := e26q_dep F hT hD.le htau
  have hdv : ⟪x 2 - x 6, x 5 - x 0⟫ = 0 := by
    unfold Q45TieLocusBs1 at hT; rw [inner_sub_left]; linarith
  have d40 : ⟪x 0, x 2 - x 6⟫ < ⟪x 4, x 2 - x 6⟫ := by
    have := hD; rw [real_inner_comm, inner_sub_left] at this; linarith
  have d43 : ⟪x 4, x 2 - x 6⟫ = ⟪x 3, x 2 - x 6⟫ := by
    have e : ⟪x 3 - x 0, x 2 - x 6⟫ = ⟪x 4 - x 0, x 2 - x 6⟫ := by
      have hvd : ⟪x 5 - x 0, x 2 - x 6⟫ = 0 := by rw [real_inner_comm]; exact hdv
      rw [hdec, inner_add_left, inner_smul_left, inner_smul_left, hvd]
      simp
    rw [inner_sub_left, inner_sub_left] at e; linarith
  have d30 : ⟪x 0, x 2 - x 6⟫ < ⟪x 3, x 2 - x 6⟫ := d43 ▸ d40
  have d10 : ⟪x 1, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫ := by
    have := htau; rw [inner_sub_left] at this; linarith
  have d20 : ⟪x 2, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫ := by
    rw [inner_sub_left] at h2d; linarith
  exact ViewGen.lexAny_of_view F levE26P ![0, 0, 0] rimEM UEM DnEM [(3, 0, .pos)] h3d rfE26Q
    ⟨d43, d30, d40, d10, d10.trans d30, d10.trans d40, d20, d20.trans d30, d20.trans d40⟩ [] trivial [] trivial
    e26Q_ok

/-- **The edge-`26` view closes the whole `τ > 0` half of `E26M`** (`D = 0`: `lexAny_of_e26Vert`; `D > 0`:
`lexAny_of_e26VertQ`).  No `B`, `Z` or `⟪e4, e5⟫` hypothesis. -/
theorem lexAny_of_e26Edge (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : 0 < t)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (hD : 0 ≤ ⟪x 2 - x 6, x 4 - x 0⟫) (htau : 0 < ⟪x 0 - x 1, x 2 - x 6⟫) : Gen.LexAny F := by
  rcases hD.eq_or_lt with h | h
  · exact lexAny_of_e26Vert F ht hdec hT h.symm htau
  · exact lexAny_of_e26VertQ F hdec hT h htau

/-! ### The residue: the `τ > 0` half of `E26M` is closed -/

/-- `E26M23Fail` off `lexAny_of_e26Edge`: only `τ ≤ 0` is left (`E26MFail` has `D ≥ 0`). -/
def E26M27Fail (F : S0xFac 9 s0x_S24 x) : Prop :=
  E26M23Fail F ∧ ⟪x 0 - x 1, x 2 - x 6⟫ ≤ 0

/-- **Off every lex cell an `E26M23Fail` point on `s = 1` (`TBs1`) is in `E26M27Fail`.** -/
theorem e26M27Fail_of (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : 0 < t)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x) (hF : E26M23Fail F)
    (hL : ¬ Gen.LexAny F) : E26M27Fail F :=
  ⟨hF, not_lt.1 fun htau => hL (lexAny_of_e26Edge F ht hdec hT hF.1.1.1.1.1 htau)⟩

/-- The `s = 1` side of the narrowed residue. -/
def E26M27Res1 (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  s = 1 → Q45TieLocusBs1 x → 0 < ⟪x 3 - x 6, x 5 - x 0⟫ → E26M27Fail F

/-- Both sides: `s = 1` and its mirror `t = 1` (`Sym.sym24 F`). -/
def E26M27Res (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  E26M27Res1 F s ∧ E26M27Res1 (Sym.sym24 F) t

/-- **`E26M23Res` off every lex cell is in `E26M27Res`** (the decomposition of `x 3` gives `s = 1` / `t = 1`
in the form `lexAny_of_e26Edge` needs, on both sides). -/
theorem e26M27Res_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : E26M23Res F s t) (hL : ¬ Gen.LexAny F) :
    E26M27Res F s t := by
  refine ⟨fun hs1 hT hB => e26M27Fail_of F ht (by rw [hd, hs1]) hT (h.1 hs1 hT hB) hL,
    fun ht1 hT hB => e26M27Fail_of (Sym.sym24 F) hs ?_ hT (h.2 ht1 hT hB) (fun hc => hL (Sym.lexAny_sym F hc))⟩
  simp only [Function.comp, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
  rw [hd, ht1, add_comm]

/-- `Q45ResWR23` with the `τ > 0` half of `E26M` removed (`E26M27Res` at its decomposition). -/
def Q45ResWR27 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR23 F ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧
    E26M27Res F s t

/-- **`Q45ResWR23` off every lex cell is in `Q45ResWR27`.** -/
theorem q45ResWR27_of_R23 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWR23 F) (hL : ¬ Gen.LexAny F) : Q45ResWR27 F := by
  refine ⟨h, ?_⟩
  obtain ⟨s, t, hs, ht, hst, hd, hE⟩ := h.2
  exact ⟨s, t, hs, ht, hst, hd, e26M27Res_of F hs ht hd hE hL⟩

/-- [OPEN] **The special piece with the `τ > 0` half of `E26M` closed (E26MSTRUCT), Rupert form**:
`OpenSpecialR23` with `Q45ResWR27` in place of `Q45ResWR23` (equivalent: `openSpecialR27_iff_R23`). -/
def OpenSpecialR27 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR27 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR27 ↔ OpenSpecialR23` (a lex cell gives `IsRupert` directly). -/
theorem openSpecialR27_iff_R23 : OpenSpecialR27 ↔ OpenSpecialR23 := by
  constructor
  · intro h x F hO h4 h5 b1 b2 b3 b4 hr hF
    by_cases hL : Gen.LexAny F
    · exact EM.isRupert_of_lexAny F hL
    · exact h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR27_of_R23 hr hL) hF
  · exact fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF

/-- [PROVED] Generic + special (E26MSTRUCT) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R27 (h1 : OpenOB1) (h2 : OpenSpecialR27) : Open24Rupert :=
  open24Rupert_of_split_R23 h1 (openSpecialR27_iff_R23.1 h2)

end IE26E

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR27` (E26MSTRUCT). -/
theorem open24Rupert_of_cellCoverEmpty28_R27 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR27) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R23 hN (OSpec.openSpecialR27_iff_R23.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR27`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R27 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR27) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R23 hN (OSpec.openSpecialR27_iff_R23.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR27`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R27 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR27) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R23 hN (OSpec.openSpecialR27_iff_R23.1 hS)

end Minimality.T24.Cell
