module

public import Minimality.Type24OffOB1IE26E
public import Minimality.Type24OffOB1IB0

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the `τ < 0` twin of the edge-`26` view (job EDGE26GEN)

nopert229 notes/RESMAP-OFFOB1.md section EDGE26GEN.  `lexAny_of_e26Edge` (E26MSTRUCT) closes `s = 1`, `TBs1`,
`D = ⟪x 2 - x 6, x 4 - x 0⟫ ≥ 0`, `τ = ⟪x 0 - x 1, x 2 - x 6⟫ > 0`.  Here the other sign `τ < 0` (with `a5 ≥ 1`) is
closed by the edge view along the same edge, `(x 2 - x 6, x 2 - x 5, x 1 - x 0)`, rim `0 1 6 3 5`, every letter
derived ("EDGE26N", `lexAny_of_e26EdgeN`):

* `2` above `0` along `d` (`e26n_y`): `x 5 - x 1 = a5 (x 0 - x 1) + b5 (x 2 - x 1) + c5 (x 6 - x 1)` with
  `a5 ≥ 1`, `b5, c5 > 0`; along `d` (`TBs1`: `5` level with `0`) this is `(1 - a5) τ = b5 τ2 + c5 τ6`, so `τ < 0`
  forces `τ2 > 0` (the projection of `x 1` along `e5` lies in the triangle `0 2 6`).
* `0345` DOWN along `d` (`e26n_dep`): `G' d = α' N3 + β' N025` in `e5^⊥` (as `e26q_dep`); `D ≥ 0` gives `β' ≤ 0`,
  `2` above `0` gives `α' < 0`, evaluated at `d`: `⟪N3, d⟫ < 0`.
* `6` above `4` (= `3`) along `d` (`e26n_six`): `G'' d = α'' N3 + β'' N346`, also in `e5^⊥` (edge `34 ∥ e5`);
  `D ≥ 0` gives `β'' ≥ 0`, then `α''` has the sign of `⟪N3, d⟫ < 0`, evaluated at `x 6 - x 4`.
* `D = 0` only, the bottom tie `3 5 0` (`e26n_lev2`): `x 2 - x 5 = λ (x 0 - x 5) + μ (x 3 - x 5) + ν d` with
  `ν > 0` (`N3`), `λ > 0` (`N235`), `μ > 0` (`N025`); then `λ ⟪w, a⟫ + μ ⟪w, b⟫ = |λ a + μ b|² > 0`, so `5` is
  below `0` or below `3` along `x 2 - x 5` (in Lean via `gram_decomp`, the `e26p_lev2` pattern).

With `lexAny_of_e26Edge` this closes every `s = 1`, `TBs1`, `D ≥ 0`, `τ ≠ 0` side.  Residues:
* E26 lineage: `E26M27Fail` is empty under the corner (`e26M27Fail_false`); `E26M28Res` (on `s = 1`, `TBs1`:
  `B ≤ 0`), `Q45ResWR33`, **`OpenSpecialR33`** (equivalent to `OpenSpecialR27`).
* Bs1 lineage: `Bs1Res4` (`Bs1Res3` and, on its sides, `D < 0 ∨ τ = 0`), `Q45ResWR34`, **`OpenSpecialR34`**
  (equivalent to `OpenSpecialR14`).
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section Edge
open Minimality.LexCell

/-- The levels of the `τ < 0` edge-`26` view. -/
abbrev levE26N : Fin 3 → ViewGen.Lev := ![.pair 2 6, .pair 2 5, .pair 1 0]

/-- Rim `0 1 6 3 5`. -/
def rimEN : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
/-- Up: `012 025 126 235 236`. -/
def UEN : Finset (Fin 9) := {0, 2, 5, 6, 7}
/-- Down: `016 0345 046 346`. -/
def DnEN : Finset (Fin 9) := {1, 3, 4, 8}

/-- Rim facts on `D = 0`: `0 3 5` tie at level 1 under `1` and `6`; at level 2 `5` below `0` or below `3`. -/
abbrev rfE26N0 : List (List ViewGen.RimAtom) :=
  [[(3, 0, 0, .zero)], [(5, 0, 0, .zero)], [(5, 3, 0, .zero)], [(1, 0, 0, .pos)], [(1, 3, 0, .pos)],
    [(1, 5, 0, .pos)], [(6, 0, 0, .pos)], [(6, 3, 0, .pos)], [(6, 5, 0, .pos)], [(5, 0, 1, .neg), (5, 3, 1, .neg)]]

/-- Rim facts on `D > 0`: `0 = 5` at the bottom, `3` above them, `6` above `3`, `1` above `0`. -/
abbrev rfE26N1 : List (List ViewGen.RimAtom) :=
  [[(5, 0, 0, .zero)], [(3, 0, 0, .pos)], [(3, 5, 0, .pos)], [(1, 0, 0, .pos)], [(1, 5, 0, .pos)],
    [(6, 3, 0, .pos)], [(6, 0, 0, .pos)], [(6, 5, 0, .pos)]]

theorem e26N0_ok : ViewGen.viewOK levE26N rimEN UEN DnEN [(3, 0, .neg)] rfE26N0 [] [] = true := by decide
theorem e26N1_ok : ViewGen.viewOK levE26N rimEN UEN DnEN [(3, 0, .neg)] rfE26N1 [] [] = true := by decide

/-- Negative control: without the level-2 clause the `D = 0` rim is not certified. -/
example : ViewGen.viewOK levE26N rimEN UEN DnEN [(3, 0, .neg)] (rfE26N0.take 9) [] [] = false := by decide
/-- Negative control: without `0345` down the cell is not certified. -/
example : ViewGen.viewOK levE26N rimEN UEN DnEN [] rfE26N1 [] [] = false := by decide
/-- Negative control: without `6` above `3`, `0`, `5` the `D > 0` rim is not certified. -/
example : ViewGen.viewOK levE26N rimEN UEN DnEN [(3, 0, .neg)]
    [[(5, 0, 0, .zero)], [(3, 0, 0, .pos)], [(3, 5, 0, .pos)], [(1, 0, 0, .pos)], [(1, 5, 0, .pos)]] [] [] = false := by
  decide

/-- **`2` above `0` along `d` when `τ < 0`** (named lemma "E26Ny"): along `d` the oblique decomposition of `x 5`
reads `(1 - a5) τ = b5 τ2 + c5 (τ2 - |d|²)` (`TBs1`), with `a5 ≥ 1`, `b5, c5 > 0`. -/
theorem e26n_y (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusBs1 x) (h5 : 1 ≤ oblX0 x 5)
    (htau : ⟪x 0 - x 1, x 2 - x 6⟫ < 0) : 0 < ⟪x 2 - x 0, x 2 - x 6⟫ := by
  have T := M4.type24OfFac F
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  set d := x 2 - x 6
  have r := M4.inner_rep F 5 d
  have hdd : 0 < ⟪d, d⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have hv : ⟪x 2, x 5 - x 0⟫ = ⟪x 6, x 5 - x 0⟫ := hT
  have h50 : ⟪x 5, d⟫ = ⟪x 0, d⟫ := by
    have e : ⟪x 5 - x 0, d⟫ = 0 := by
      simp only [d]; rw [inner_sub_right, real_inner_comm, real_inner_comm (x 6)]; linarith
    rw [inner_sub_left] at e; linarith
  have edd : ⟪d, d⟫ = ⟪x 2, d⟫ - ⟪x 6, d⟫ := by simp only [d]; rw [inner_sub_left]
  simp only [inner_sub_left] at r htau ⊢
  have key : (oblX2 x 5 + oblX6 x 5) * (⟪x 2, d⟫ - ⟪x 1, d⟫) =
      (1 - oblX0 x 5) * (⟪x 0, d⟫ - ⟪x 1, d⟫) + oblX6 x 5 * ⟪d, d⟫ := by
    rw [edd]; linear_combination -r + h50
  have k1 : 0 ≤ (1 - oblX0 x 5) * (⟪x 0, d⟫ - ⟪x 1, d⟫) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) htau.le
  have k2 : 0 < (oblX2 x 5 + oblX6 x 5) * (⟪x 2, d⟫ - ⟪x 1, d⟫) := by
    rw [key]; have := mul_pos hc5 hdd; linarith
  have k3 : 0 < ⟪x 2, d⟫ - ⟪x 1, d⟫ := pos_of_mul_pos_right k2 (by linarith)
  linarith

/-- **`0345` down along `d` when `2` is above `0`** (named lemma "E26Ndep"): `G' d = α' N3 + β' N025` in
`e5^⊥`; `β' ≤ 0` (`D ≥ 0` at `e4`), `α' < 0` (at `x 2 - x 0`), then at `d`: `α' ⟪d, N3⟫ ≥ G' |d|² > 0`. -/
theorem e26n_dep (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusBs1 x) (hD : 0 ≤ ⟪x 2 - x 6, x 4 - x 0⟫)
    (hy : 0 < ⟪x 2 - x 0, x 2 - x 6⟫) : ⟪F.N 3, x 2 - x 6⟫ < 0 := by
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
  have hd4 : 0 ≤ ⟪x 4 - x 0, d⟫ := by rw [real_inner_comm]; exact hD
  have hG : 0 < ⟪N, N⟫ * ⟪M, M⟫ - ⟪N, M⟫ ^ 2 :=
    Q45.gram_pos N M (x 4 - x 0) (ViewGen.N_ne_zero F 3) hNu hMu.ne
  set G := ⟪N, N⟫ * ⟪M, M⟫ - ⟪N, M⟫ ^ 2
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
  have dep : ∀ z : ℝ³, G * ⟪z, d⟫ = (⟪M, M⟫ * ⟪d, N⟫ - ⟪N, M⟫ * ⟪d, M⟫) * ⟪z, N⟫ +
      (⟪N, N⟫ * ⟪d, M⟫ - ⟪N, M⟫ * ⟪d, N⟫) * ⟪z, M⟫ := by
    intro z
    have g := Q45.gram_decomp N M d z
    rw [hdet, zero_mul, add_zero] at g
    exact g
  set α := ⟪M, M⟫ * ⟪d, N⟫ - ⟪N, M⟫ * ⟪d, M⟫
  set β := ⟪N, N⟫ * ⟪d, M⟫ - ⟪N, M⟫ * ⟪d, N⟫
  have e4 := dep (x 4 - x 0)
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
  have hα : α < 0 := by
    by_contra hc
    push Not at hc
    have k1 := mul_nonpos_of_nonneg_of_nonpos hc hNy.le
    have k2 := mul_pos hG hy
    linarith
  have hdd : 0 < ⟪d, d⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have k1 := mul_nonpos_of_nonpos_of_nonneg hβ hMd.le
  have k2 := mul_pos hG hdd
  have k3 : 0 < α * ⟪d, N⟫ := by linarith
  rw [real_inner_comm]
  by_contra hc
  push Not at hc
  have := mul_nonpos_of_nonpos_of_nonneg hα.le hc
  linarith

/-- **`6` above `4` along `d` when `0345` is down** (named lemma "E26Nsix"): `G'' d = α'' N3 + β'' N346` in
`e5^⊥` (`x 3 - x 4 = t e5`); `β'' ≥ 0` (`D ≥ 0` at `e4`), `α''` has the sign of `⟪N3, d⟫` (at `d`), and at
`x 6 - x 4` only the `N3` term is left. -/
theorem e26n_six (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : 0 < t)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (hD : 0 ≤ ⟪x 2 - x 6, x 4 - x 0⟫) (h3 : ⟪F.N 3, x 2 - x 6⟫ < 0) :
    ⟪x 4, x 2 - x 6⟫ < ⟪x 6, x 2 - x 6⟫ := by
  set d := x 2 - x 6
  set N := F.N 3
  set M := F.N 8
  have h34 : x 3 - x 4 = t • (x 5 - x 0) := by
    have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
    rw [this, hdec, one_smul]; abel
  have hdv : ⟪x 5 - x 0, d⟫ = 0 := by
    unfold Q45TieLocusBs1 at hT; simp only [d]; rw [real_inner_comm, inner_sub_left]; linarith
  have hNv : ⟪x 5 - x 0, N⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub 3 5 0, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have hMv : ⟪x 5 - x 0, M⟫ = 0 := by
    have e : ⟪M, x 3 - x 4⟫ = 0 := by
      rw [F.inner_sub 8 3 4, F.zero 8 3 (by decide), F.zero 8 4 (by decide)]; ring
    rw [h34, real_inner_smul_right] at e
    rw [real_inner_comm]
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h ht.ne'
    · exact h
  have hNu : ⟪x 4 - x 0, N⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub 3 4 0, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have hMu : 0 < ⟪x 4 - x 0, M⟫ := by
    rw [real_inner_comm, F.inner_sub 8 4 0, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]
  have hM6 : ⟪x 6 - x 4, M⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub 8 6 4, F.zero 8 6 (by decide), F.zero 8 4 (by decide)]; ring
  have hN6 : ⟪x 6 - x 4, N⟫ < 0 := by
    rw [real_inner_comm, F.inner_sub 3 6 4, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have hMd : ⟪d, M⟫ < 0 := by
    rw [real_inner_comm, F.inner_sub 8 2 6, F.zero 8 6 (by decide)]; linarith [F.neg 8 2 (by decide)]
  have hd4 : 0 ≤ ⟪x 4 - x 0, d⟫ := by rw [real_inner_comm]; exact hD
  have hG : 0 < ⟪N, N⟫ * ⟪M, M⟫ - ⟪N, M⟫ ^ 2 :=
    Q45.gram_pos N M (x 4 - x 0) (ViewGen.N_ne_zero F 3) hNu hMu.ne'
  set G := ⟪N, N⟫ * ⟪M, M⟫ - ⟪N, M⟫ ^ 2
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
  have dep : ∀ z : ℝ³, G * ⟪z, d⟫ = (⟪M, M⟫ * ⟪d, N⟫ - ⟪N, M⟫ * ⟪d, M⟫) * ⟪z, N⟫ +
      (⟪N, N⟫ * ⟪d, M⟫ - ⟪N, M⟫ * ⟪d, N⟫) * ⟪z, M⟫ := by
    intro z
    have g := Q45.gram_decomp N M d z
    rw [hdet, zero_mul, add_zero] at g
    exact g
  set α := ⟪M, M⟫ * ⟪d, N⟫ - ⟪N, M⟫ * ⟪d, M⟫
  set β := ⟪N, N⟫ * ⟪d, M⟫ - ⟪N, M⟫ * ⟪d, N⟫
  have e4 := dep (x 4 - x 0)
  have ed := dep d
  have e6 := dep (x 6 - x 4)
  rw [hNu, mul_zero, zero_add] at e4
  rw [hM6, mul_zero, add_zero] at e6
  have hβ : 0 ≤ β := by
    by_contra hc
    push Not at hc
    have := mul_neg_of_neg_of_pos hc hMu
    have := mul_nonneg hG.le hd4
    linarith
  have hdd : 0 < ⟪d, d⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have hdN : ⟪d, N⟫ < 0 := by rw [real_inner_comm]; exact h3
  have hα : α < 0 := by
    by_contra hc
    push Not at hc
    have k1 := mul_nonpos_of_nonneg_of_nonpos hc hdN.le
    have k2 := mul_nonpos_of_nonneg_of_nonpos hβ hMd.le
    have k3 := mul_pos hG hdd
    linarith
  have k : 0 < G * ⟪x 6 - x 4, d⟫ := by rw [e6]; exact mul_pos_of_neg_of_neg hα hN6
  have k' : 0 < ⟪x 6 - x 4, d⟫ := pos_of_mul_pos_right k hG.le
  rw [inner_sub_left] at k'; linarith

/-- **The bottom tie `3 5 0` at `D = 0`** (named lemma "E26Nlev2"): along `w = x 2 - x 5`, `5` is below `0` or
below `3`.  `w = λ a + μ b + ν d` (`a = x 0 - x 5`, `b = x 3 - x 5`, `d ⊥ a, b`); `ν > 0` from `N3`, `λ > 0`
from `N235`, `μ > 0` from `N025`, and `λ ⟪w, a⟫ + μ ⟪w, b⟫ = |λ a + μ b|² > 0`. -/
theorem e26n_lev2 (F : S0xFac 9 s0x_S24 x) {t : ℝ}
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (hD0 : ⟪x 2 - x 6, x 4 - x 0⟫ = 0) (h3 : ⟪F.N 3, x 2 - x 6⟫ < 0) :
    0 < ⟪x 2 - x 5, x 0 - x 5⟫ ∨ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ := by
  set u := x 0 - x 5
  set v := x 3 - x 5
  set d := x 2 - x 6
  set w := x 2 - x 5
  have hdv5 : ⟪d, x 5 - x 0⟫ = 0 := by
    unfold Q45TieLocusBs1 at hT; simp only [d]; rw [inner_sub_left]; linarith
  have hdu : ⟪d, u⟫ = 0 := by
    have : u = -(x 5 - x 0) := by simp only [u]; abel
    rw [this, inner_neg_right, hdv5, neg_zero]
  have hdv : ⟪d, v⟫ = 0 := by
    have : v = (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
      have e : v = (x 3 - x 0) - (x 5 - x 0) := by simp only [v]; abel
      rw [e, hdec, one_smul, sub_smul, one_smul]; abel
    rw [this, inner_add_right, real_inner_smul_right, hD0, hdv5]; ring
  -- facet inner products (`N3 = F.N 3`, `N025 = F.N 2`, `N235 = F.N 6`)
  have h3u : ⟪F.N 3, u⟫ = 0 := by rw [F.inner_sub 3 0 5, F.zero 3 0 (by decide), F.zero 3 5 (by decide)]; ring
  have h3v : ⟪F.N 3, v⟫ = 0 := by rw [F.inner_sub 3 3 5, F.zero 3 3 (by decide), F.zero 3 5 (by decide)]; ring
  have h3w : ⟪F.N 3, w⟫ < 0 := by
    rw [F.inner_sub 3 2 5, F.zero 3 5 (by decide)]; linarith [F.neg 3 2 (by decide)]
  have hMu : ⟪F.N 2, u⟫ = 0 := by rw [F.inner_sub 2 0 5, F.zero 2 0 (by decide), F.zero 2 5 (by decide)]; ring
  have hMv : ⟪F.N 2, v⟫ < 0 := by
    rw [F.inner_sub 2 3 5, F.zero 2 5 (by decide)]; linarith [F.neg 2 3 (by decide)]
  have hMw : ⟪F.N 2, w⟫ = 0 := by rw [F.inner_sub 2 2 5, F.zero 2 2 (by decide), F.zero 2 5 (by decide)]; ring
  have hMd : 0 < ⟪F.N 2, d⟫ := by
    rw [F.inner_sub 2 2 6, F.zero 2 2 (by decide)]; linarith [F.neg 2 6 (by decide)]
  have hKu : ⟪F.N 6, u⟫ < 0 := by
    rw [F.inner_sub 6 0 5, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]
  have hKv : ⟪F.N 6, v⟫ = 0 := by rw [F.inner_sub 6 3 5, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
  have hKw : ⟪F.N 6, w⟫ = 0 := by rw [F.inner_sub 6 2 5, F.zero 6 2 (by decide), F.zero 6 5 (by decide)]; ring
  have hKd : 0 < ⟪F.N 6, d⟫ := by
    rw [F.inner_sub 6 2 6, F.zero 6 2 (by decide)]; linarith [F.neg 6 6 (by decide)]
  have hu : u ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have hG := Q45.gram_pos u v (F.N 2) hu hMu hMv.ne
  have hA : 0 < ⟪u, u⟫ := real_inner_self_pos.mpr hu
  set G := ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2
  have gd3 := Q45.gram_decomp u v d (F.N 3)
  have gw3 := Q45.gram_decomp u v w (F.N 3)
  have gdM := Q45.gram_decomp u v d (F.N 2)
  have gdK := Q45.gram_decomp u v d (F.N 6)
  have gwM := Q45.gram_decomp u v w (F.N 2)
  have gwK := Q45.gram_decomp u v w (F.N 6)
  simp only [h3u, h3v, hdu, hdv, hMu, hKv, hMw, hKw, mul_zero, sub_zero, zero_mul, zero_add, add_zero]
    at gd3 gw3 gdM gdK gwM gwK
  set δw := det3 u v w
  set δd := det3 u v d
  -- `δw δd > 0` through `N3`; then `δw δM > 0`, `δw δK > 0`
  have s3d : δd * det3 u v (F.N 3) < 0 := by rw [← gd3]; exact mul_neg_of_pos_of_neg hG h3
  have s3w : δw * det3 u v (F.N 3) < 0 := by rw [← gw3]; exact mul_neg_of_pos_of_neg hG h3w
  have swd : 0 < δw * δd := by
    have := mul_pos_of_neg_of_neg s3w s3d
    have e : (δw * det3 u v (F.N 3)) * (δd * det3 u v (F.N 3)) = (δw * δd) * det3 u v (F.N 3) ^ 2 := by ring
    rw [e] at this
    exact pos_of_mul_pos_left this (sq_nonneg _)
  have sdM : 0 < δd * det3 u v (F.N 2) := by rw [← gdM]; exact mul_pos hG hMd
  have sdK : 0 < δd * det3 u v (F.N 6) := by rw [← gdK]; exact mul_pos hG hKd
  have swM : 0 < δw * det3 u v (F.N 2) := by
    have h := mul_pos swd sdM
    have e : (δw * δd) * (δd * det3 u v (F.N 2)) = (δw * det3 u v (F.N 2)) * δd ^ 2 := by ring
    rw [e] at h
    exact pos_of_mul_pos_left h (sq_nonneg _)
  have swK : 0 < δw * det3 u v (F.N 6) := by
    have h := mul_pos swd sdK
    have e : (δw * δd) * (δd * det3 u v (F.N 6)) = (δw * det3 u v (F.N 6)) * δd ^ 2 := by ring
    rw [e] at h
    exact pos_of_mul_pos_left h (sq_nonneg _)
  -- plane coordinates `G λ = B a - C b > 0` (`N235`), `G μ = A b - C a > 0` (`N025`)
  set a := ⟪w, u⟫
  set b := ⟪w, v⟫
  have hl : 0 < ⟪v, v⟫ * a - ⟪u, v⟫ * b := by
    by_contra hc
    push Not at hc
    have := mul_nonneg_of_nonpos_of_nonpos hc hKu.le
    linarith
  have hm : 0 < ⟪u, u⟫ * b - ⟪u, v⟫ * a := by
    by_contra hc
    push Not at hc
    have := mul_nonneg_of_nonpos_of_nonpos hc hMv.le
    linarith
  by_contra hc
  push Not at hc
  obtain ⟨ha, hb⟩ := hc
  have k1 := mul_nonpos_of_nonpos_of_nonneg ha hl.le
  have k2 := mul_nonpos_of_nonpos_of_nonneg hb hm.le
  have key : ⟪u, u⟫ * (a * (⟪v, v⟫ * a - ⟪u, v⟫ * b) + b * (⟪u, u⟫ * b - ⟪u, v⟫ * a)) =
      (⟪u, u⟫ * b - ⟪u, v⟫ * a) ^ 2 + G * a ^ 2 := by simp only [G]; ring
  have k3 : ⟪u, u⟫ * (a * (⟪v, v⟫ * a - ⟪u, v⟫ * b) + b * (⟪u, u⟫ * b - ⟪u, v⟫ * a)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith)
  have k4 : 0 < (⟪u, u⟫ * b - ⟪u, v⟫ * a) ^ 2 + G * a ^ 2 := by positivity
  linarith

/-- **The `τ < 0` edge-`26` view** (named lemma "EDGE26N"): on `s = 1`, `TBs1`, `D ≥ 0`, `τ < 0`, `a5 ≥ 1` the
view `(x 2 - x 6, x 2 - x 5, x 1 - x 0)`, rim `0 1 6 3 5`, has a lex cell; every letter derived (`e26n_y`,
`e26n_dep`, `e26n_six`, `e26n_lev2`).  No hypothesis on `B`, `Z` or `⟪e4, e5⟫`. -/
theorem lexAny_of_e26EdgeN (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : 0 < t)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (h5 : 1 ≤ oblX0 x 5) (hD : 0 ≤ ⟪x 2 - x 6, x 4 - x 0⟫) (htau : ⟪x 0 - x 1, x 2 - x 6⟫ < 0) :
    Gen.LexAny F := by
  set d := x 2 - x 6
  have hy := e26n_y F hT h5 htau
  have h3d := e26n_dep F hT hD hy
  have h64 := e26n_six F ht hdec hT hD h3d
  have hdv : ⟪x 5 - x 0, d⟫ = 0 := by
    unfold Q45TieLocusBs1 at hT; simp only [d]; rw [real_inner_comm, inner_sub_left]; linarith
  have d50 : ⟪x 5, d⟫ = ⟪x 0, d⟫ := by rw [inner_sub_left] at hdv; linarith
  have d34 : ⟪x 3, d⟫ = ⟪x 4, d⟫ := by
    have e : ⟪x 3 - x 0, d⟫ = ⟪x 4 - x 0, d⟫ := by
      rw [hdec, inner_add_left, inner_smul_left, inner_smul_left, hdv]; simp
    simp only [inner_sub_left] at e; linarith
  have d40 : ⟪x 4, d⟫ = ⟪x 0, d⟫ + ⟪d, x 4 - x 0⟫ := by
    have e : ⟪x 4 - x 0, d⟫ = ⟪d, x 4 - x 0⟫ := real_inner_comm _ _
    rw [inner_sub_left] at e; linarith
  have d10 : ⟪x 0, d⟫ < ⟪x 1, d⟫ := by rw [inner_sub_left] at htau; linarith
  have d60 : ⟪x 0, d⟫ < ⟪x 6, d⟫ := by linarith
  rcases hD.eq_or_lt with h0 | hpos
  · have hD0 : ⟪d, x 4 - x 0⟫ = 0 := h0.symm
    have d30 : ⟪x 3, d⟫ = ⟪x 0, d⟫ := by linarith
    have l2 : ⟪x 5, x 2 - x 5⟫ < ⟪x 0, x 2 - x 5⟫ ∨ ⟪x 5, x 2 - x 5⟫ < ⟪x 3, x 2 - x 5⟫ := by
      rcases e26n_lev2 F hdec hT hD0 h3d with h | h
      · left; rw [real_inner_comm, inner_sub_left] at h; linarith
      · right; rw [real_inner_comm, inner_sub_left] at h; linarith
    exact ViewGen.lexAny_of_view F levE26N ![0, 0, 0] rimEN UEN DnEN [(3, 0, .neg)] h3d rfE26N0
      ⟨d30, d50, d50.trans d30.symm, d10, (by linarith : ⟪x 3, d⟫ < ⟪x 1, d⟫),
        (by linarith : ⟪x 5, d⟫ < ⟪x 1, d⟫), d60, (by linarith : ⟪x 3, d⟫ < ⟪x 6, d⟫),
        (by linarith : ⟪x 5, d⟫ < ⟪x 6, d⟫), l2⟩
      [] trivial [] trivial e26N0_ok
  · have d30 : ⟪x 0, d⟫ < ⟪x 3, d⟫ := by linarith
    exact ViewGen.lexAny_of_view F levE26N ![0, 0, 0] rimEN UEN DnEN [(3, 0, .neg)] h3d rfE26N1
      ⟨d50, d30, (by linarith : ⟪x 5, d⟫ < ⟪x 3, d⟫), d10, (by linarith : ⟪x 5, d⟫ < ⟪x 1, d⟫),
        (by linarith : ⟪x 3, d⟫ < ⟪x 6, d⟫), d60, (by linarith : ⟪x 5, d⟫ < ⟪x 6, d⟫)⟩ [] trivial [] trivial e26N1_ok

/-- **Both signs of `τ`**: on `s = 1`, `TBs1`, `a5 ≥ 1`, `D ≥ 0`, `τ ≠ 0` there is a lex cell
(`lexAny_of_e26Edge`, `lexAny_of_e26EdgeN`). -/
theorem lexAny_of_e26EdgeAll (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : 0 < t)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (h5 : 1 ≤ oblX0 x 5) (hD : 0 ≤ ⟪x 2 - x 6, x 4 - x 0⟫) (htau : ⟪x 0 - x 1, x 2 - x 6⟫ ≠ 0) :
    Gen.LexAny F := by
  rcases htau.lt_or_gt with h | h
  · exact lexAny_of_e26EdgeN F ht hdec hT h5 hD h
  · exact lexAny_of_e26Edge F ht hdec hT hD h

/-! ### E26 lineage: `E26M27Fail` is empty under the corner -/

/-- **`E26M27Fail` is empty off the lex cells** (`a5 ≥ 1`): it has `D ≥ 0`, `τ Z < 0` and `τ ≤ 0`, so `τ < 0`. -/
theorem e26M27Fail_false (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : 0 < t)
    (hdec : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) (hT : Q45TieLocusBs1 x)
    (h5 : 1 ≤ oblX0 x 5) (hF : E26M27Fail F) (hL : ¬ Gen.LexAny F) : False := by
  have hE := hF.1.1.1.1.1
  have hne : ⟪x 0 - x 1, x 2 - x 6⟫ ≠ 0 := fun h => by
    have := hE.2.1; rw [h, zero_mul] at this; exact lt_irrefl _ this
  exact hL (lexAny_of_e26EdgeAll F ht hdec hT h5 hE.1 hne)

/-- The narrowed `s = 1` side: on `TBs1`, `B ≤ 0` (the whole `E26M` piece is closed). -/
def E26M28Res1 (x : Fin 7 → ℝ³) (s : ℝ) : Prop :=
  s = 1 → Q45TieLocusBs1 x → ⟪x 3 - x 6, x 5 - x 0⟫ ≤ 0

/-- Both sides: `s = 1` and its mirror `t = 1` (`x ∘ π24`). -/
def E26M28Res (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  E26M28Res1 x s ∧ E26M28Res1 (x ∘ Sym.pi24) t

/-- **`E26M27Res` off every lex cell, under `a4, a5 ≥ 1`, is `E26M28Res`.** -/
theorem e26M28Res_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (h : E26M27Res F s t) (hL : ¬ Gen.LexAny F) : E26M28Res x s t := by
  refine ⟨fun hs1 hT => not_lt.1 fun hB => e26M27Fail_false F ht (by rw [hd, hs1]) hT h5 (h.1 hs1 hT hB) hL,
    fun ht1 hT => not_lt.1 fun hB => ?_⟩
  have hdec' : (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 0 =
      (1 : ℝ) • ((x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0) + s • ((x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0) := by
    simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    rw [hd, ht1, add_comm]
  have h5' : 1 ≤ oblX0 (x ∘ Sym.pi24) 5 := by rw [Sym.oblX0_comp_pi24, Sym.pi24_5]; exact h4
  exact e26M27Fail_false (Sym.sym24 F) hs hdec' hT h5' (h.2 ht1 hT hB) (fun hc => hL (Sym.lexAny_sym F hc))

/-- `Q45ResWR27` with the whole `E26M` piece removed. -/
def Q45ResWR33 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR27 F ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧
    E26M28Res x s t

/-- **`Q45ResWR27` off every lex cell, under `a4, a5 ≥ 1`, is in `Q45ResWR33`.** -/
theorem q45ResWR33_of_R27 {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (h : Q45ResWR27 F) (hL : ¬ Gen.LexAny F) : Q45ResWR33 F := by
  refine ⟨h, ?_⟩
  obtain ⟨s, t, hs, ht, hst, hd, hE⟩ := h.2
  exact ⟨s, t, hs, ht, hst, hd, e26M28Res_of F hs ht hd h4 h5 hE hL⟩

/-- [OPEN] **The special piece with all of `E26M` closed (EDGE26GEN), Rupert form**: `OpenSpecialR27` with
`Q45ResWR33` in place of `Q45ResWR27` (equivalent: `openSpecialR33_iff_R27`). -/
def OpenSpecialR33 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR33 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR33 ↔ OpenSpecialR27`. -/
theorem openSpecialR33_iff_R27 : OpenSpecialR33 ↔ OpenSpecialR27 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR33_of_R27 h4 h5 hr hF.1.2.2.2.1) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] Generic + special (EDGE26GEN, E26 lineage) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R33 (h1 : OpenOB1) (h2 : OpenSpecialR33) : Open24Rupert :=
  open24Rupert_of_split_R27 h1 (openSpecialR33_iff_R27.1 h2)

/-! ### Bs1 lineage: `Bs1Res3` off both edge-`26` views -/

/-- The `s = 1` side of `Bs1Res3` off `lexAny_of_e26EdgeAll`: `D < 0` or `τ = 0`. -/
def Bs1N1 (x : Fin 7 → ℝ³) (s : ℝ) : Prop :=
  s = 1 → Q45TieLocusBs1 x → (1 < oblX0 x 5 ∨ (oblX0 x 5 = 1 ∧ oblX0 x 4 = 1)) →
    ⟪x 2 - x 6, x 4 - x 0⟫ < 0 ∨ ⟪x 0 - x 1, x 2 - x 6⟫ = 0

/-- `Bs1Res3` and `Bs1N1` on both sides (mirror `x ∘ π24`, `t = 1`). -/
def Bs1Res4 (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  Bs1Res3 x s t ∧ Bs1N1 x s ∧ Bs1N1 (x ∘ Sym.pi24) t

theorem bs1N1_side (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hL : ¬ Gen.LexAny F) : Bs1N1 x s := by
  intro hs hT ha
  have h5 : 1 ≤ oblX0 x 5 := by
    rcases ha with h | h
    · exact h.le
    · exact h.1.ge
  by_contra hc
  push Not at hc
  exact hL (lexAny_of_e26EdgeAll F ht0 (by rw [hdec, hs]) hT h5 hc.1 hc.2)

/-- **Off the lex cells `Bs1Res4` holds.** -/
theorem bs1Res4_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hL : ¬ Gen.LexAny F) : Bs1Res4 x s t := by
  have hdec' : (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 0 =
      t • ((x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0) + s • ((x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0) := by
    simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    rw [hdec]; abel
  exact ⟨bs1Res3_of F hs0 ht0 hdec hL, bs1N1_side F ht0 hdec hL,
    bs1N1_side (Sym.sym24 F) hs0 hdec' (fun h => hL (Sym.lexAny_sym F h))⟩

/-- `Q45ResWR14` with `Bs1Res4`. -/
def Q45ResWR34 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR14 F ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧
    Bs1Res4 x s t

/-- **`Q45ResWR14` off every lex cell is in `Q45ResWR34`.** -/
theorem q45ResWR34_of_R14 {F : S0xFac 9 s0x_S24 x} (hL : ¬ Gen.LexAny F) (h : Q45ResWR14 F) :
    Q45ResWR34 F := by
  refine ⟨h, ?_⟩
  obtain ⟨s, t, hs, ht, hst, hd, -⟩ := h.2
  exact ⟨s, t, hs, ht, hst, hd, bs1Res4_of F hs ht hd hL⟩

/-- [OPEN] **The Bs1 lineage after EDGE26GEN, Rupert form**: `OpenSpecialR14` with `Q45ResWR34` in place of
`Q45ResWR14` (equivalent: `openSpecialR34_iff_R14`). -/
def OpenSpecialR34 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR34 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR34 ↔ OpenSpecialR14`. -/
theorem openSpecialR34_iff_R14 : OpenSpecialR34 ↔ OpenSpecialR14 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR34_of_R14 hF.1.2.2.2.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] Generic + special (EDGE26GEN, Bs1 lineage) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R34 (h1 : OpenOB1) (h2 : OpenSpecialR34) : Open24Rupert :=
  open24Rupert_of_split_R14 h1 (openSpecialR34_iff_R14.1 h2)

end Edge

end Minimality.T24.OSpec
