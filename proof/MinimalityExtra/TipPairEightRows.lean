module

public import MinimalityExtra.TipPairTests
public import MinimalityExtra.EdgeShadowRules
public import MinimalityExtra.ParallelTrianglesPassages

/-!
# Six vertices and a tip: a list of rows, and what they exclude

The notation is that of `MinimalityExtra/TipPairRows.lean`: the origin is the common point of the three planes `J K X`, `I K Y`, `I J Z`, where
`I, J, K = P 0, P 1, P 2` are a basis, `X = a J + u K`, `Y = b I + v K`, `Z = p I + q J`, and the tip is `T = c₁ I + c₂ J + c₃ K`. Here `a ≥ 1`,
`u ≥ 1`, `b < 1`, `p < 1` (`TwoLarge`).

* `one_low`: if `p (1 - c₂ - c₃) ≥ c₁ (a + u - q)`, then one of the two numbers `λ`, `λ'` of the tip rows is not negative.
* `row_edge`, `row_V'`, `row_H'`, `row_XZ`: rows of a solid that is not locally Rupert.
* `eight_rows`: if there are multipliers of these rows that give a sum without products of different points, with factors `≤ 0`, not all
  `0`, at `I · I`, `J · J`, `K · K`, then the solid is locally Rupert. That there are such multipliers is a hypothesis, which is not proved.
  `eight_rows_mirror` is the same for the mirror image.
* `tip_four_rows`: a case with explicit multipliers.
* `low_rule`: a case from `ShapeRulesForATipAndTwoTriangles`.

`sixVerticesWithATipAndFourRowsAreLocallyRupert` and `sixVerticesWithATipLowAgainstOneSideAreLocallyRupert` are `tip_four_rows` and `low_rule` for
the points.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TwoRowStar

open MinimalityExtra.TiePair

variable {N : Nums} {P : Fin 3 → ℝ³} {A : ℝ³ ≃ₗ[ℝ] ℝ³}

/-- The determinant of a side, as a polynomial. -/
local macro "sidecalc" : tactic => `(tactic| (simp only [cdet, Nums.e, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceAdd, Pi.zero_apply, zero_add]; ring))

/-- A point on the left of a side, with the given positive number. -/
local macro "left_of" h:term : tactic => `(tactic| (left; refine lt_of_lt_of_eq $h ?_; sidecalc))

/-- A point on the left of a side, or on it and on the left after the tilt, with the given numbers. -/
local macro "lex_of" h:term:max k:term:max : tactic => `(tactic| (
  rcases (show _ ≤ _ from $h).lt_or_eq with h1 | h1
  · left; refine lt_of_lt_of_eq h1 ?_; sidecalc
  · right; constructor
    · refine Eq.trans ?_ h1.symm; sidecalc
    · refine lt_of_lt_of_eq $k ?_; sidecalc))

/-- A turn that is equal to the given number. -/
local macro "turn_of" h:term : tactic => `(tactic| (refine le_of_le_of_eq $h ?_; sidecalc))

/-! ## One of the two numbers of the tip is not negative -/

/-- **One of the two tip rows has a number that is not negative.** Here `s = (1 - p) / q`, `t = (1 - b) / v`, `F = (1 - a s) / u` and
`F' = (1 - u t) / a`; `a s + u t < 1` is the face `I Y Z`. No sign of `c₁`, `c₂`, `c₃` except `c₂, c₃ ≥ 0` is used, and `b`, `v` occur only in
`t`. -/
theorem one_low {a u p q s t c₁ c₂ c₃ : ℝ} (a1 : 1 ≤ a) (u1 : 1 ≤ u) (qa : q < a) (qu : q < u) (hp : p = 1 - s * q)
    (face : a * s + u * t < 1) (c2 : 0 ≤ c₂) (c3 : 0 ≤ c₃) (c3' : c₃ < 1) (c23 : c₂ + c₃ ≤ 1)
    (h : c₁ * (a + u - q) ≤ p * (1 - c₂ - c₃)) (s0 : 0 ≤ s) (t0 : 0 ≤ t) :
    u * (c₁ + s * c₂) + (1 - a * s) * c₃ ≤ 1 - a * s ∨ a * (c₁ + t * c₃) + (1 - u * t) * c₂ ≤ 1 - u * t := by
  have D : 0 < a + u - q := by linarith
  have c3n : 0 < 1 - c₃ := by linarith
  rcases le_total s t with st | st
  · left
    by_contra! C
    have su : s * (a + u) < 1 := by linarith [mul_le_mul_of_nonneg_right st (zero_le_one.trans u1), mul_comm t u]
    have f0 : 0 < (1 - a * s - u * s) * (a - q) := mul_pos (by linarith) (sub_pos.2 qa)
    have f1 : 0 < (a + u - q) * (1 - s * (a + u)) := mul_pos D (by linarith)
    have k := mul_lt_mul_of_pos_right C D
    have k2 := mul_le_mul_of_nonneg_left h (zero_le_one.trans u1)
    rw [hp] at k2
    have i1 := mul_nonneg (sub_nonneg.2 (show c₂ ≤ 1 - c₃ by linarith)) f0.le
    have i2 := mul_nonneg c2 f1.le
    have i3 := mul_pos c3n f0
    have i4 := mul_pos c3n f1
    rcases c2.lt_or_eq with c | c
    · have := mul_pos c f1
      nlinarith
    · nlinarith
  · right
    by_contra! C
    have tu : t * (a + u) < 1 := by linarith [mul_le_mul_of_nonneg_right st (zero_le_one.trans a1), mul_comm s a]
    have sq : 0 < 1 - s * q := by
      have h1 : s * q ≤ s * a := mul_le_mul_of_nonneg_left qa.le s0
      have h2 := mul_nonneg (zero_le_one.trans u1) t0
      linarith [mul_comm s a]
    have f0 : 0 < (a + u - q) * (1 - u * t) - a * (1 - s * q) := by
      have h1 : 0 < (u - q) * (1 - a * s - u * t) := mul_pos (sub_pos.2 qu) (by linarith)
      have h2 : 0 ≤ u * a * (s - t) := mul_nonneg (mul_nonneg (zero_le_one.trans u1) (zero_le_one.trans a1)) (sub_nonneg.2 st)
      linarith
    have f1 : 0 < (a + u - q) * (1 - t * (a + u)) := mul_pos D (by linarith)
    have c2n : 0 ≤ 1 - c₂ := by linarith
    have k := mul_lt_mul_of_pos_right C D
    have k2 := mul_le_mul_of_nonneg_left h (zero_le_one.trans a1)
    rw [hp] at k2
    have i1 := mul_nonneg (sub_nonneg.2 (show c₃ ≤ 1 - c₂ by linarith)) f0.le
    have i2 := mul_nonneg c3 f1.le
    rcases c3.lt_or_eq with c | c
    · have := mul_pos c f1
      nlinarith
    · have c2' : 0 < 1 - c₂ ∨ 1 - c₂ = 0 := c2n.lt_or_eq.imp id Eq.symm
      rcases c2' with d | d
      · have := mul_pos d f0
        nlinarith
      · have e : c₂ = 1 := by linarith
        subst e c
        have : c₁ * (a + u - q) ≤ 0 := by linarith
        have c10 : c₁ ≤ 0 := nonpos_of_mul_nonpos_left this D
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans a1) c10]

/-! ## The rows -/

variable {x y z : ℝ}

/-- The conditions at the view `I - y J`: it is beyond the planes `I J Z`, `K X Y` and `X Y Z`. -/
structure AtY (N : Nums) (y : ℝ) : Prop where
  ys : 1 - N.q ≤ N.p * y
  y0 : 0 < y
  y1 : y ≤ 1
  kxy : 0 < N.a * (1 - N.v) + N.b * (N.u - 1) * y
  xyz : y * (N.b * N.u - N.p * N.u + N.p * N.v) < N.a * N.v + N.q * N.u - N.q * N.v

theorem sides_Y (S : TwoLarge N) (H : AtY N y) {δ : ℝ} (δ0 : 0 < δ) :
    Side N ![1, -y, 0] ![0, -δ, 1] 0 5 ∧ Side N ![1, -y, 0] ![0, -δ, 1] 5 3 ∧ Side N ![1, -y, 0] ![0, -δ, 1] 3 2 := by
  have au := sub_pos.2 S.au
  have pq := sub_pos.2 S.pq
  have a' := sub_nonneg.2 S.a1
  have IYZ : 0 < N.q * N.v - N.v * (1 - N.p) * y := by
    have h1 := mul_le_mul_of_nonneg_left H.y1 (mul_pos S.v (sub_pos.2 S.p1)).le
    have h2 := mul_pos S.v pq
    linarith
  have JXZ : 0 ≤ N.u * (N.p * y - (1 - N.q)) := mul_nonneg S.u.le (sub_nonneg.2 H.ys)
  have JXZ' : 0 < N.p * N.u * δ + N.p * (N.a - 1) := add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.p S.u) δ0) (mul_nonneg S.p.le a')
  have IJZ : 0 ≤ (0 : ℝ) := le_rfl
  refine ⟨?_, ?_, ?_⟩
  · refine side_of_faces (A := 4) (B := 1) (face_IZY S) (face_IJZ S).rot.rot (by decide) ?_ ?_
    · left_of IYZ
    · lex_of IJZ pq
  · refine side_of_faces (A := 4) (B := 1) (face_XYZ S).rot.rot (face_JXZ S).rot (by decide) ?_ ?_
    · left_of (sub_pos.2 H.xyz)
    · lex_of JXZ JXZ'
  · refine side_of_faces (A := 4) (B := 1) (face_KYX S).rot.rot (face_JKX S).rot (by decide) ?_ ?_
    · left_of H.kxy
    · left_of au

/-- The outline `I`, `Z`, `X`, `K`, `T` at the view `I - y J`. -/
theorem outline_Y_tip (S : TwoLarge N) (H : AtY N y) (y1 : y < 1) (tik : N.c₂ ≤ (1 - N.c₁ - N.c₃) * y) :
    ∀ i : Fin 5, Side N ![1, -y, 0] ![0, -1, 1] (![0, 5, 3, 2, 6] i) (![0, 5, 3, 2, 6] (i + 1)) := by
  have TIK : 0 ≤ (1 - N.c₁ - N.c₃) * y - N.c₂ := sub_nonneg.2 tik
  have TKJ : 0 < 1 - N.c₂ - N.c₃ - N.c₁ * y := by
    have h1 := mul_lt_mul_of_pos_left y1 S.c₁
    linarith [S.sum]
  have y' := sub_pos.2 y1
  obtain ⟨s05, s53, s32⟩ := sides_Y S H one_pos
  intro i
  fin_cases i
  · exact s05
  · exact s53
  · exact s32
  · refine side_of_faces (A := 0) (B := 1) (face_TIK S).rot.rot (face_TKJ S) (by decide) ?_ ?_
    · lex_of TIK S.rest
    · left_of TKJ
  · refine side_of_faces (A := 2) (B := 1) (face_TIK S) (face_TJI S).rot.rot (by decide) ?_ ?_
    · lex_of TIK S.rest
    · left_of (mul_pos S.c₃ y')

/-- The outline `I`, `Z`, `X`, `K` at the view `I - y J`. -/
theorem outline_Y (S : TwoLarge N) (H : AtY N y) (tik : y * (1 - N.c₁ - N.c₃) ≤ N.c₂) :
    ∀ i : Fin 4, Side N ![1, -y, 0] ![0, -N.c₂, 1] (![0, 5, 3, 2] i) (![0, 5, 3, 2] (i + 1)) := by
  have bv := sub_pos.2 S.bv
  have TIK : 0 ≤ N.c₂ - y * (1 - N.c₁ - N.c₃) := sub_nonneg.2 tik
  have IKY : 0 ≤ (N.b + N.v - 1) * y := mul_nonneg bv.le H.y0.le
  obtain ⟨s05, s53, s32⟩ := sides_Y S H S.c₂
  intro i
  fin_cases i
  · exact s05
  · exact s53
  · exact s32
  · refine side_of_faces (A := 4) (B := 6) (face_IYK S).rot.rot (face_TIK S).rot (by decide) ?_ ?_
    · left_of (mul_pos bv H.y0)
    · lex_of TIK (mul_pos S.c₂ (add_pos S.c₁ S.c₃))

/-- The outline `J`, `Z`, `X`, `K`, `T` at the view `I - J`. -/
theorem outline_edge (S : TwoLarge N) (kxy : 0 < N.a * (1 - N.v) + N.b * (N.u - 1))
    (xyz : N.b * N.u - N.p * N.u + N.p * N.v < N.a * N.v + N.q * N.u - N.q * N.v) :
    ∀ i : Fin 5, Side N ![1, -1, 0] ![0, 0, -1] (![1, 5, 3, 2, 6] i) (![1, 5, 3, 2, 6] (i + 1)) := by
  have au := sub_pos.2 S.au
  have pq := sub_pos.2 S.pq
  have a' := sub_nonneg.2 S.a1
  have IJZ : 0 ≤ (0 : ℝ) := le_rfl
  have JXZ : 0 < N.u * (N.p + N.q - 1) := mul_pos S.u pq
  have TIK : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := S.rest
  have TKJ : 0 < 1 - N.c₁ - N.c₂ := by linarith [S.sum, S.c₃]
  have TKJ' : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := S.rest
  intro i
  fin_cases i
  · refine side_of_faces (A := 0) (B := 3) (face_IJZ S).rot (face_JXZ S).rot.rot (by decide) ?_ ?_
    · lex_of IJZ pq
    · left_of JXZ
  · refine side_of_faces (A := 4) (B := 1) (face_XYZ S).rot.rot (face_JXZ S).rot (by decide) ?_ ?_
    · left_of (sub_pos.2 xyz)
    · left_of JXZ
  · refine side_of_faces (A := 4) (B := 1) (face_KYX S).rot.rot (face_JKX S).rot (by decide) ?_ ?_
    · left_of kxy
    · left_of au
  · refine side_of_faces (A := 0) (B := 1) (face_TIK S).rot.rot (face_TKJ S) (by decide) ?_ ?_
    · left_of TIK
    · left_of TKJ'
  · refine side_of_faces (A := 0) (B := 2) (face_TJI S) (face_TKJ S).rot.rot (by decide) ?_ ?_
    · lex_of IJZ TKJ
    · left_of TKJ'

/-- The outline `J`, `X`, `K`, `T` at the view `I - x J - z K`. -/
theorem outline_H' (S : TwoLarge N) (xs : N.p * N.u * x ≤ N.u * (1 - N.q) + N.p * (N.a - 1) * z)
    (zr : N.a * N.b * z < N.a * (1 - N.v) + N.b * (N.u - 1) * x) (tij : N.c₃ ≤ N.c₃ * x + (1 - N.c₁ - N.c₂) * z)
    (tik : N.c₂ ≤ (1 - N.c₁ - N.c₃) * x + N.c₂ * z) (xz : x + z < 1) :
    ∀ i : Fin 4, Side N ![1, -x, -z] ![0, N.c₂, -1] (![1, 3, 2, 6] i) (![1, 3, 2, 6] (i + 1)) := by
  have au := sub_pos.2 S.au
  have a' := sub_nonneg.2 S.a1
  have JXZ : 0 ≤ N.u * (1 - N.q) + N.p * (N.a - 1) * z - N.p * N.u * x := sub_nonneg.2 xs
  have JXZ' : 0 < N.p * N.u * N.c₂ + N.p * (N.a - 1) :=
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.p S.u) S.c₂) (mul_nonneg S.p.le a')
  have TIK : 0 ≤ (1 - N.c₁ - N.c₃) * x + N.c₂ * z - N.c₂ := sub_nonneg.2 tik
  have TIJ : 0 ≤ N.c₃ * x + (1 - N.c₁ - N.c₂) * z - N.c₃ := sub_nonneg.2 tij
  have TIJ' : 0 < 1 - N.c₁ - N.c₂ - N.c₃ * N.c₂ := by
    have h1 := mul_lt_mul_of_pos_left (show N.c₂ < 1 by linarith [S.sum, S.c₁, S.c₃]) S.c₃
    linarith [S.sum]
  have TKJ : 0 < 1 - N.c₂ - N.c₃ - N.c₁ * (x + z) := by
    have h1 := mul_lt_mul_of_pos_left xz S.c₁
    linarith [S.sum]
  intro i
  fin_cases i
  · refine side_of_faces (A := 5) (B := 2) (face_JXZ S) (face_JKX S).rot.rot (by decide) ?_ ?_
    · lex_of JXZ JXZ'
    · left_of au
  · refine side_of_faces (A := 4) (B := 1) (face_KYX S).rot.rot (face_JKX S).rot (by decide) ?_ ?_
    · left_of (sub_pos.2 zr)
    · left_of au
  · refine side_of_faces (A := 0) (B := 1) (face_TIK S).rot.rot (face_TKJ S) (by decide) ?_ ?_
    · lex_of TIK (mul_pos S.c₂ (add_pos S.c₁ S.c₃))
    · left_of TKJ
  · refine side_of_faces (A := 0) (B := 2) (face_TJI S) (face_TKJ S).rot.rot (by decide) ?_ ?_
    · lex_of TIJ TIJ'
    · left_of TKJ

/-! ## The turns -/

/-- The vector of the edge row, `c₁` times `(p (1 + M), 1 + M q - p t₁, -(1 + M q + M p t₁))`. -/
def vecE (N : Nums) (M : ℝ) : Fin 3 → ℝ :=
  ![N.c₁ * N.p * (1 + M), N.c₁ * (1 + M * N.q) - N.p * (1 - N.c₂ - N.c₃),
    -(N.c₁ * (1 + M * N.q) + M * N.p * (1 - N.c₂ - N.c₃))]

theorem turns_edge (S : TwoLarge N) (q1 : N.q ≤ 1) {M : ℝ} (hM : N.a * M = N.u - 1)
    (h : N.c₁ * (N.a + N.u - N.q) ≤ N.p * (1 - N.c₂ - N.c₃)) : ∀ i : Fin 5, 0 ≤ cdet (N.e (![1, 5, 3, 2, 6] i))
    (N.e (![1, 5, 3, 2, 6] (i + 1))) (N.e (![1, 5, 3, 2, 6] (i + 2))) (vecE N M) := by
  have M0 : 0 ≤ M := nonneg_of_mul_nonneg_right (hM ▸ sub_nonneg.2 S.u1) S.a
  have Mu : M ≤ N.u - 1 := hM ▸ le_mul_of_one_le_left M0 S.a1
  have c1 := S.c₁
  have c2 := S.c₂
  have c3 := S.c₃
  have p0 := S.p
  have hu : N.u = 1 + N.a * M := by linarith
  have g0 : 0 < 1 - N.c₂ - N.c₃ := by linarith [S.sum]
  have Mq : M * N.q ≤ M := mul_le_of_le_one_right M0 q1
  have R : 1 + M * N.q ≤ N.a + N.u - N.q := by linarith [S.a1]
  have k1 : N.c₁ * (1 + M * N.q) ≤ N.p * (1 - N.c₂ - N.c₃) := (mul_le_mul_of_nonneg_left R c1.le).trans h
  have k2 : N.c₁ * (2 + M - N.q) ≤ N.p * (1 - N.c₂ - N.c₃) :=
    (mul_le_mul_of_nonneg_left (by linarith [S.a1]) c1.le).trans h
  have Q : 0 ≤ N.c₁ * (1 + M * N.q) + M * N.p * (1 - N.c₂ - N.c₃) :=
    add_nonneg (mul_nonneg c1.le (add_nonneg zero_le_one (mul_nonneg M0 S.q.le))) (mul_nonneg (mul_nonneg M0 p0.le) g0.le)
  have t0 : 0 ≤ N.p * (1 + M) * (N.p * (1 - N.c₂ - N.c₃) - N.c₁ * (N.a + N.u - N.q)) :=
    mul_nonneg (mul_nonneg p0.le (by linarith)) (sub_nonneg.2 h)
  have t2 : 0 ≤ N.c₁ * N.a * (1 + M) * (N.p * (1 - N.c₃ + M * N.c₂) - N.c₁ * (1 + M * N.q)) := by
    refine mul_nonneg (mul_nonneg (mul_nonneg c1.le S.a.le) (by linarith)) (sub_nonneg.2 (k1.trans ?_))
    exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg M0 c2.le]) p0.le
  have W : 0 ≤ N.p * (1 - N.c₂) - N.c₁ * (1 - N.q) := by
    have h1 := mul_nonneg p0.le c3.le
    have h2 := mul_le_mul_of_nonneg_left (show 1 - N.q ≤ 2 + M - N.q by linarith) c1.le
    linarith
  have t4 : 0 ≤ N.c₃ * N.p * (N.p * (1 - N.c₂ - N.c₃) - N.c₁ * (2 + M - N.q)) +
      (N.p * (1 - N.c₂) - N.c₁ * (1 - N.q)) * (N.c₁ * (1 + M * N.q) + M * N.p * (1 - N.c₂ - N.c₃)) :=
    add_nonneg (mul_nonneg (mul_nonneg c3.le p0.le) (sub_nonneg.2 k2)) (mul_nonneg W Q)
  intro i
  fin_cases i <;> simp only [vecE, cdet, Nums.e, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceAdd, zero_add]
  · refine le_of_le_of_eq t0 ?_; rw [hu]; ring
  · refine le_of_eq ?_; rw [hu]; ring
  · refine le_of_le_of_eq t2 ?_; rw [hu]; ring
  · refine le_of_eq ?_; ring
  · refine le_of_le_of_eq t4 ?_; ring

/-- The vector of the row `V`. -/
def vecV (N : Nums) (s F M : ℝ) : Fin 3 → ℝ :=
  ![-N.c₁ * (s + F * M), N.c₁ - F * (1 - N.c₃ + M * N.c₂), M * N.c₁ + s * (1 - N.c₃ + M * N.c₂)]

theorem turns_V' (S : TwoLarge N) {s F M : ℝ} (hs : N.q * s = 1 - N.p) (hF : N.u * F = 1 - N.a * s) (hM : N.a * M = N.u - 1)
    (aq : N.q ≤ N.a) (low : N.c₁ + s * N.c₂ + F * N.c₃ ≤ F) : ∀ i : Fin 5, 0 ≤ cdet (N.e (![0, 5, 3, 2, 6] i))
    (N.e (![0, 5, 3, 2, 6] (i + 1))) (N.e (![0, 5, 3, 2, 6] (i + 2))) (vecV N s F M) := by
  have M0 : 0 ≤ M := nonneg_of_mul_nonneg_right (hM ▸ sub_nonneg.2 S.u1) S.a
  have c1 := S.c₁
  have c2 := S.c₂
  have c3 := S.c₃
  have c3' : 0 < 1 - N.c₃ := by linarith [S.sum]
  have s0 : 0 < s := pos_of_mul_pos_right (hs ▸ sub_pos.2 S.p1) S.q.le
  have as1 : N.a * s < 1 := by
    have : N.q * (N.a * s) < N.q * 1 := by
      have := congrArg (N.a * ·) hs
      linarith [S.qa]
    exact lt_of_mul_lt_mul_left this S.q.le
  have F0 : 0 < F := pos_of_mul_pos_right (hF ▸ sub_pos.2 as1) S.u.le
  have F1 : F < 1 := by
    have : N.u * F < N.u * 1 := by linarith [mul_pos S.a s0, S.u1]
    exact lt_of_mul_lt_mul_left this S.u.le
  have k0 : N.c₁ < 1 - N.c₃ + M * N.c₂ := by linarith [S.sum, mul_nonneg M0 c2.le]
  have sF : 0 ≤ s + F * M := add_nonneg s0.le (mul_nonneg F0.le M0)
  have key : N.c₁ * (1 + M * N.q) ≤ N.p * (1 - N.c₃ + M * N.c₂) := by
    have e : N.p * (1 - N.c₃ + M * N.c₂) - (1 + M * N.q) * (F * (1 - N.c₃) - s * N.c₂) =
        (1 - N.c₃) * ((N.a - N.q) * (M + s)) / N.u + N.c₂ * (M + s) := by
      have u0 := S.u.ne'
      have hp : N.p = 1 - N.q * s := by linarith
      have hF' : F = (1 - N.a * s) / N.u := by rw [← hF]; field_simp
      have hu : N.u = 1 + N.a * M := by linarith
      rw [hF', hp]
      field_simp
      rw [hu]
      ring
    have h1 : 0 ≤ (1 - N.c₃) * ((N.a - N.q) * (M + s)) / N.u :=
      div_nonneg (mul_nonneg c3'.le (mul_nonneg (sub_nonneg.2 aq) (add_nonneg M0 s0.le))) S.u.le
    have h2 := mul_nonneg c2.le (add_nonneg M0 s0.le)
    have h3 := mul_le_mul_of_nonneg_left (show N.c₁ ≤ F * (1 - N.c₃) - s * N.c₂ by linarith)
      (add_nonneg zero_le_one (mul_nonneg M0 S.q.le))
    linarith
  have t1 : 0 ≤ N.a * (s + F * M) * (N.p * (1 - N.c₃ + M * N.c₂) - N.c₁ * (1 + M * N.q)) :=
    mul_nonneg (mul_nonneg S.a.le sF) (sub_nonneg.2 key)
  have t3 : 0 ≤ (1 - N.c₃ + M * N.c₂ - N.c₁) * (F * (1 - N.c₃) - N.c₁ - s * N.c₂) :=
    mul_nonneg (sub_nonneg.2 k0.le) (by linarith)
  have t4 : 0 ≤ N.q * (M * N.c₁ + s * (1 - N.c₃ + M * N.c₂)) * (1 - N.c₁ - s * N.c₂ - F * N.c₃) :=
    mul_nonneg (mul_nonneg S.q.le (add_nonneg (mul_nonneg M0 c1.le) (mul_nonneg s0.le (c1.trans k0).le))) (by linarith)
  have hu : N.u = 1 + N.a * M := by linarith
  have hp : N.p = 1 - N.q * s := by linarith
  have Z : 1 - N.a * s - N.u * F = 0 := by linarith
  intro i
  fin_cases i <;> simp only [vecV, cdet, Nums.e, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceAdd, zero_add]
  · refine le_of_eq ?_
    rw [hp]
    linear_combination -(N.q * (M * N.c₁ + s * (1 - N.c₃ + M * N.c₂))) * Z
  · refine le_of_le_of_eq t1 ?_; rw [hu]; ring
  · refine le_of_eq ?_; rw [hu]; ring
  · refine le_of_le_of_eq t3 ?_; ring
  · refine le_of_le_of_eq t4 ?_; rw [hp]; ring

/-! ## The rows as inequalities -/

section Rows

variable (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (hL : ¬ IsLocallyRupert (univ.image fun i => A (pt N P i)))
include hD hL

/-- **The edge row** `(I - J) · E`, at the outline `J`, `T`, `K`, `X`, `Z`. -/
theorem row_edge (S : TwoLarge N) (q1 : N.q ≤ 1) (kxy : 0 < N.a * (1 - N.v) + N.b * (N.u - 1))
    (xyz : N.b * N.u - N.p * N.u + N.p * N.v < N.a * N.v + N.q * N.u - N.q * N.v) {M : ℝ} (hM : N.a * M = N.u - 1)
    (h : N.c₁ * (N.a + N.u - N.q) ≤ N.p * (1 - N.c₂ - N.c₃)) :
    0 ≤ ⟪A (vec P ![1, -1, 0]), A (vec P (vecE N M))⟫ :=
  inner_nonneg_of_outline hD hL ⟨0, by simp⟩ ![1, 5, 3, 2, 6] (by decide) (by decide) (outline_edge S kxy xyz)
    (turns_edge S q1 hM h)

/-- **The row `V`** `(I - y J) · E'`, at the outline `I`, `T`, `K`, `X`, `Z`. -/
theorem row_V' (S : TwoLarge N) (H : AtY N y) (y1 : y < 1) (tik : N.c₂ ≤ (1 - N.c₁ - N.c₃) * y) {s F M : ℝ}
    (hs : N.q * s = 1 - N.p) (hF : N.u * F = 1 - N.a * s) (hM : N.a * M = N.u - 1) (aq : N.q ≤ N.a)
    (low : N.c₁ + s * N.c₂ + F * N.c₃ ≤ F) : 0 ≤ ⟪A (vec P ![1, -y, 0]), A (vec P (vecV N s F M))⟫ :=
  inner_nonneg_of_outline hD hL ⟨0, by simp⟩ ![0, 5, 3, 2, 6] (by decide) (by decide) (outline_Y_tip S H y1 tik)
    (turns_V' S hs hF hM aq low)

/-- **The row** `(I - y J) · (X - Z)`, at the outline `I`, `K`, `X`, `Z`. -/
theorem row_XZ (S : TwoLarge N) (H : AtY N y) (tik : y * (1 - N.c₁ - N.c₃) ≤ N.c₂) :
    0 ≤ ⟪A (vec P ![1, -y, 0]), A (vec P ![-N.p, N.a - N.q, N.u])⟫ := by
  refine inner_nonneg_of_outline hD hL ⟨0, by simp⟩ ![0, 5, 3, 2] (by decide) (by decide) (outline_Y S H tik) ?_
  have h : 0 ≤ N.a * (1 - N.p) + N.q * (N.u - 1) :=
    add_nonneg (mul_nonneg S.a.le (sub_pos.2 S.p1).le) (mul_nonneg S.q.le (sub_nonneg.2 S.u1))
  intro i
  fin_cases i <;> simp only [cdet, Nums.e, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceAdd, zero_add]
  · refine le_of_eq ?_; ring
  · refine le_of_eq ?_; ring
  · refine le_of_le_of_eq h ?_; ring
  · refine le_of_le_of_eq h ?_; ring

/-- **The row `H`** `(I - x J - z K) · (T - K)`, at the outline `J`, `T`, `K`, `X`. -/
theorem row_H' (S : TwoLarge N) (xs : N.p * N.u * x ≤ N.u * (1 - N.q) + N.p * (N.a - 1) * z)
    (zr : N.a * N.b * z < N.a * (1 - N.v) + N.b * (N.u - 1) * x) (tij : N.c₃ ≤ N.c₃ * x + (1 - N.c₁ - N.c₂) * z)
    (tik : N.c₂ ≤ (1 - N.c₁ - N.c₃) * x + N.c₂ * z) (xz : x + z < 1) :
    0 ≤ ⟪A (vec P ![1, -x, -z]), A (vec P ![N.c₁, N.c₂, N.c₃ - 1])⟫ :=
  inner_nonneg_of_outline hD hL ⟨0, by simp⟩ ![1, 3, 2, 6] (by decide) (by decide) (outline_H' S xs zr tij tik xz)
    (turns_H S)

end Rows

/-! ## The certificate -/

/-- The factors of `I · I`, `J · J`, `K · K`, `I · J`, `I · K`, `J · K` in the product of the vectors `u` and `z`. -/
def rowCoef (u z : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![u 0 * z 0, u 1 * z 1, u 2 * z 2, u 0 * z 1 + u 1 * z 0, u 0 * z 2 + u 2 * z 0, u 1 * z 2 + u 2 * z 1]

theorem inner_rowCoef (A : ℝ³ ≃ₗ[ℝ] ℝ³) (P : Fin 3 → ℝ³) (u z : Fin 3 → ℝ) : ⟪A (vec P u), A (vec P z)⟫ =
    rowCoef u z 0 * ⟪A (P 0), A (P 0)⟫ + rowCoef u z 1 * ⟪A (P 1), A (P 1)⟫ + rowCoef u z 2 * ⟪A (P 2), A (P 2)⟫ +
      rowCoef u z 3 * ⟪A (P 0), A (P 1)⟫ + rowCoef u z 4 * ⟪A (P 0), A (P 2)⟫ + rowCoef u z 5 * ⟪A (P 1), A (P 2)⟫ := by
  have e : ∀ v : Fin 3 → ℝ, v = ![v 0, v 1, v 2] := fun v => by
    funext i; fin_cases i <;> rfl
  conv_lhs => rw [e u, e z, inner_vec]
  simp only [rowCoef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- **A sum of rows without products of different points.** -/
theorem no_rows (hD : det3 (P 0) (P 1) (P 2) ≠ 0) {n : ℕ} (m : Fin n → ℝ) (u z : Fin n → Fin 3 → ℝ) (m0 : ∀ i, 0 ≤ m i)
    (row : ∀ i, m i ≠ 0 → 0 ≤ ⟪A (vec P (u i)), A (vec P (z i))⟫)
    (cross : ∀ k : Fin 6, 3 ≤ k.val → ∑ i, m i * rowCoef (u i) (z i) k = 0)
    (diag : ∀ k : Fin 6, k.val < 3 → ∑ i, m i * rowCoef (u i) (z i) k ≤ 0)
    (some : ∃ k : Fin 6, k.val < 3 ∧ ∑ i, m i * rowCoef (u i) (z i) k < 0) : False := by
  have nI : A (P 0) ≠ 0 := A.map_eq_zero_iff.not.2 fun h => hD (by simp [det3, h])
  have nJ : A (P 1) ≠ 0 := A.map_eq_zero_iff.not.2 fun h => hD (by simp [det3, h])
  have nK : A (P 2) ≠ 0 := A.map_eq_zero_iff.not.2 fun h => hD (by simp [det3, h])
  have sum : 0 ≤ ∑ i, m i * ⟪A (vec P (u i)), A (vec P (z i))⟫ := sum_nonneg fun i _ => by
    rcases eq_or_ne (m i) 0 with e | e
    · rw [e, zero_mul]
    · exact mul_nonneg (m0 i) (row i e)
  have e : ∑ i, m i * ⟪A (vec P (u i)), A (vec P (z i))⟫ =
      (∑ i, m i * rowCoef (u i) (z i) 0) * ⟪A (P 0), A (P 0)⟫ + (∑ i, m i * rowCoef (u i) (z i) 1) * ⟪A (P 1), A (P 1)⟫ +
      (∑ i, m i * rowCoef (u i) (z i) 2) * ⟪A (P 2), A (P 2)⟫ + (∑ i, m i * rowCoef (u i) (z i) 3) * ⟪A (P 0), A (P 1)⟫ +
      (∑ i, m i * rowCoef (u i) (z i) 4) * ⟪A (P 0), A (P 2)⟫ + (∑ i, m i * rowCoef (u i) (z i) 5) * ⟪A (P 1), A (P 2)⟫ := by
    simp only [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [inner_rowCoef]; ring
  rw [e, cross 3 le_rfl, cross 4 (by decide), cross 5 (by decide)] at sum
  have i0 := real_inner_self_pos.2 nI
  have i1 := real_inner_self_pos.2 nJ
  have i2 := real_inner_self_pos.2 nK
  have t0 := mul_nonpos_of_nonpos_of_nonneg (diag 0 (by decide)) i0.le
  have t1 := mul_nonpos_of_nonpos_of_nonneg (diag 1 (by decide)) i1.le
  have t2 := mul_nonpos_of_nonpos_of_nonneg (diag 2 (by decide)) i2.le
  obtain ⟨k, k3, neg⟩ := some
  have : k = 0 ∨ k = 1 ∨ k = 2 := by
    revert k3; clear neg; revert k; decide
  rcases this with rfl | rfl | rfl
  · linarith [mul_neg_of_neg_of_pos neg i0]
  · linarith [mul_neg_of_neg_of_pos neg i1]
  · linarith [mul_neg_of_neg_of_pos neg i2]

/-! ## The list of rows -/

/-- `s = (1 - p) / q`, `F = (1 - a s) / u`, `M = (u - 1) / a`. -/
noncomputable def sOf (N : Nums) : ℝ := (1 - N.p) / N.q

noncomputable def fOf (N : Nums) : ℝ := (1 - N.a * sOf N) / N.u

noncomputable def mOf (N : Nums) : ℝ := (N.u - 1) / N.a

/-- The views and corners of the list of rows. -/
structure Views where
  (y w r x z x' z' f : ℝ)

/-- A point `I - x J - z K` of the views with the outline `J`, `T`, `K`, `X`. -/
structure HView (N : Nums) (x z : ℝ) : Prop where
  xs : N.p * N.u * x ≤ N.u * (1 - N.q) + N.p * (N.a - 1) * z
  zr : N.a * N.b * z < N.a * (1 - N.v) + N.b * (N.u - 1) * x
  tij : N.c₃ ≤ N.c₃ * x + (1 - N.c₁ - N.c₂) * z
  tik : N.c₂ ≤ (1 - N.c₁ - N.c₃) * x + N.c₂ * z
  xz : x + z < 1

/-- The views. -/
def rowU (V : Views) : Fin 9 → Fin 3 → ℝ :=
  ![![1, -1, 0], ![1, -V.y, 0], ![1, -V.x, -V.z], ![1, -V.x', -V.z'], ![0, -V.w, 1], ![0, 1, -V.r], ![0, 1, 0], ![1, -V.f, 0],
    ![0, 0, 1]]

/-- The vectors. -/
noncomputable def rowZ (N : Nums) : Fin 9 → Fin 3 → ℝ :=
  ![vecE N (mOf N), vecV N (sOf N) (fOf N) (mOf N), ![N.c₁, N.c₂, N.c₃ - 1], ![N.c₁, N.c₂, N.c₃ - 1], ![1, 0, -1], ![1, -1, 0],
    ![(1 - N.b) / N.v, 0, -1], ![-N.p, N.a - N.q, N.u], ![sOf N, -1, 0]]

/-- The conditions under which the row can be used. The rows are: `0` the edge row, `1` the row `V`, `2` and `3` two rows `H`, `4` the row `b`,
  `5` the
row `b'`, `6` the row `e`, `7` the row `(I - f J) · (X - Z)`, `8` the row `e'`. -/
def RowOK (N : Nums) (V : Views) : Fin 9 → Prop :=
  ![N.q ≤ 1 ∧ 0 < N.a * (1 - N.v) + N.b * (N.u - 1) ∧
      N.b * N.u - N.p * N.u + N.p * N.v < N.a * N.v + N.q * N.u - N.q * N.v ∧ N.c₁ * (N.a + N.u - N.q) ≤ N.p * (1 - N.c₂ - N.c₃),
    AtY N V.y ∧ V.y < 1 ∧ N.c₂ ≤ (1 - N.c₁ - N.c₃) * V.y ∧ N.q ≤ N.a ∧ N.c₁ + sOf N * N.c₂ + fOf N * N.c₃ ≤ fOf N,
    HView N V.x V.z,
    HView N V.x' V.z',
    0 ≤ V.w ∧ V.w * (1 - N.c₁ - N.c₃) ≤ N.c₂ ∧ V.w * (N.v * (1 - N.p)) < N.q * (1 - N.b) ∧
      V.w * (N.b * N.u - N.p * N.u + N.p * N.v) < N.a * N.p + N.b * N.q - N.a * N.b,
    0 ≤ V.r ∧ V.r * (1 - N.c₁ - N.c₂) ≤ N.c₃ ∧ V.r * (N.q * (1 - N.b)) < N.v * (1 - N.p) ∧
      V.r * (N.p * N.a - N.b * N.a + N.b * N.q) < N.u * N.b + N.p * N.v - N.u * N.p,
    True,
    AtY N V.f ∧ V.f * (1 - N.c₁ - N.c₃) ≤ N.c₂,
    True]

theorem rows_nonneg (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (hL : ¬ IsLocallyRupert (univ.image fun i => A (pt N P i))) (S : TwoLarge N)
    {V : Views} (i : Fin 9) (ok : RowOK N V i) : 0 ≤ ⟪A (vec P (rowU V i)), A (vec P (rowZ N i))⟫ := by
  have hs : N.q * sOf N = 1 - N.p := mul_div_cancel₀ _ S.q.ne'
  have hF : N.u * fOf N = 1 - N.a * sOf N := mul_div_cancel₀ _ S.u.ne'
  have hM : N.a * mOf N = N.u - 1 := mul_div_cancel₀ _ S.a.ne'
  obtain ⟨hD', hL'⟩ := mirror_same hD hL
  have G := short_of_not hD hL S
  fin_cases i
  · obtain ⟨q1, kxy, xyz, h⟩ := ok
    exact row_edge hD hL S q1 kxy xyz hM h
  · obtain ⟨H, y1, tik, aq, low⟩ := ok
    exact row_V' hD hL S H y1 tik hs hF hM aq low
  · have H : HView N V.x V.z := ok
    exact row_H' hD hL S H.xs H.zr H.tij H.tik H.xz
  · have H : HView N V.x' V.z' := ok
    exact row_H' hD hL S H.xs H.zr H.tij H.tik H.xz
  · obtain ⟨w0, tik, iyz, xyz⟩ := ok
    have h := row_K hD hL S w0 tik iyz xyz
    change 0 ≤ ⟪A (vec P ![0, -V.w, 1]), A (vec P ![1, 0, -1])⟫
    rw [inner_vec]
    linarith
  · obtain ⟨r0, tij, iyz, xyz⟩ := ok
    have h := row_K hD' hL' S.mirrored r0 tij iyz xyz
    change 0 ≤ ⟪A (vec P ![0, 1, -V.r]), A (vec P ![1, -1, 0])⟫
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, real_inner_comm (A (P 1)) (A (P 2))] at h
    rw [inner_vec]
    linarith
  · change 0 ≤ ⟪A (vec P ![0, 1, 0]), A (vec P ![(1 - N.b) / N.v, 0, -1])⟫
    rw [inner_vec]
    have e : N.v * ((1 - N.b) / N.v) = 1 - N.b := mul_div_cancel₀ _ S.v.ne'
    have : 0 ≤ N.v * ((1 - N.b) / N.v * ⟪A (P 0), A (P 1)⟫ - ⟪A (P 1), A (P 2)⟫) := by
      rw [mul_sub, ← mul_assoc, e]; linarith [G.ha]
    linarith [nonneg_of_mul_nonneg_right this S.v]
  · obtain ⟨H, tik⟩ := ok
    exact row_XZ hD hL S H tik
  · change 0 ≤ ⟪A (vec P ![0, 0, 1]), A (vec P ![sOf N, -1, 0])⟫
    rw [inner_vec]
    have : 0 ≤ N.q * (sOf N * ⟪A (P 0), A (P 2)⟫ - ⟪A (P 1), A (P 2)⟫) := by
      rw [mul_sub, ← mul_assoc, hs]; linarith [G.hb]
    linarith [nonneg_of_mul_nonneg_right this S.q]

/-- The factor of the sum of the rows at the `k`-th product. -/
noncomputable def total (N : Nums) (V : Views) (m : Fin 9 → ℝ) (k : Fin 6) : ℝ := ∑ i, m i * rowCoef (rowU V i) (rowZ N i) k

/-- The multipliers give a sum without products of different points, with factors `≤ 0`, not all `0`, at the three squares. -/
structure Excludes (N : Nums) (V : Views) (m : Fin 9 → ℝ) : Prop where
  m0 : ∀ i, 0 ≤ m i
  ok : ∀ i, m i ≠ 0 → RowOK N V i
  cross : ∀ k : Fin 6, 3 ≤ k.val → total N V m k = 0
  diag : ∀ k : Fin 6, k.val < 3 → total N V m k ≤ 0
  some : ∃ k : Fin 6, k.val < 3 ∧ total N V m k < 0

/-- **The list of rows.** If there are views `V` and multipliers `m` of the nine rows with `Excludes N V m`, then the solid is locally Rupert, for
all lengths and angles. The existence of such `V` and `m` is a hypothesis: nothing here proves that they exist for a given `N`. `tip_four_rows` gives
them explicitly in one case. -/
theorem eight_rows (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : TwoLarge N) {V : Views} {m : Fin 9 → ℝ} (E : Excludes N V m)
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  by_contra hL
  exact no_rows hD m (rowU V) (rowZ N) E.m0 (fun i h => rows_nonneg hD hL S i (E.ok i h)) E.cross E.diag E.some

/-- **The mirror image of the list of rows**, with `V` and `m` for the numbers `mirror N`. Their existence is a hypothesis, as in `eight_rows`. -/
theorem eight_rows_mirror (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : TwoLarge N) {V : Views} {m : Fin 9 → ℝ}
    (E : Excludes (mirror N) V m) (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  by_contra hL
  obtain ⟨hD', hL'⟩ := mirror_same hD hL
  exact hL' (eight_rows hD' S.mirrored E A)

end MinimalityExtra.TwoRowStar

namespace MinimalityExtra.TwoRowStar

open MinimalityExtra.TiePair

variable {N : Nums} {P : Fin 3 → ℝ³}

/-! ## Four rows with explicit multipliers -/

/-- `σ = (1 - q) / p`, `s = (1 - p) / q`, `M = (u - 1) / a`, `r = c₃ / (1 - c₁ - c₂)`, `P = p (1 + M)`, `R = 1 + M q - p t₁`,
`V = 1 + M q + M p t₁` with `t₁ = 1 + (1 - c₁ - c₂ - c₃) / c₁`, and the multipliers `α`, `β`, `γ` of the rows `(I - σ J) · (X - Z)`,
`(J - r K) · (I - J)`, `K · (s I - J)`, if the edge row has the multiplier `1`. -/
structure FourData (N : Nums) (σ s M r Pn R V α β γ : ℝ) : Prop where
  hσ : N.p * σ = 1 - N.q
  hs : N.q * s = 1 - N.p
  hM : N.a * M = N.u - 1
  hr : (1 - N.c₁ - N.c₂) * r = N.c₃
  hP : Pn = N.p * (1 + M)
  hR : N.c₁ * R = N.c₁ * (1 + M * N.q) - N.p * (1 - N.c₂ - N.c₃)
  hV : N.c₁ * V = N.c₁ * (1 + M * N.q) + M * N.p * (1 - N.c₂ - N.c₃)
  hα : α * (σ * N.u + r * (N.a + 1 - 2 * N.q) + N.u * (1 - σ) / (1 - s)) = V + r * (Pn - R)
  hβ : β = Pn - R - α * (N.a + 1 - 2 * N.q)
  hγ : γ = α * N.u * (1 - σ) / (1 - s)

/-- The multipliers of `tip_four_rows`: the views, and the conditions of `Excludes`. -/
theorem four_excludes (S : SameRow N) {σ s M r Pn R V α β γ : ℝ} (F : FourData N σ s M r Pn R V α β γ)
    (low : (1 - N.q) * (1 - N.c₁ - N.c₃) ≤ N.p * N.c₂) (edge : N.c₁ * (N.a + N.u - N.q) ≤ N.p * (1 - N.c₂ - N.c₃))
    (α1 : 1 + M ≤ α) (β0 : 0 ≤ β) (last : α * ((N.a - N.q) * (1 - σ) + 1 - N.q) ≤ Pn)
    (strict : 1 + M < α ∨ α * ((N.a - N.q) * (1 - σ) + 1 - N.q) < Pn)
    (T' : Tilt N r (N.c₂ / (1 - N.c₁ - N.c₃))) :
    Excludes N ⟨0, 0, r, 0, 0, 0, 0, σ⟩ ![1 / N.c₁, 0, 0, 0, 0, β, 0, α, γ] := by
  have S' := S.twoLarge
  have p0 := S.p
  have c1 := S.c₁
  have M0 : 0 ≤ M := nonneg_of_mul_nonneg_right (F.hM ▸ sub_nonneg.2 S.u1) S.a
  have α0 : 0 < α := by linarith
  have σ0 : 0 < σ := pos_of_mul_pos_right (F.hσ ▸ sub_pos.2 S.q1) p0.le
  have σ1 : σ < 1 := by
    have : N.p * σ < N.p * 1 := by linarith [S.pq, F.hσ]
    exact lt_of_mul_lt_mul_left this p0.le
  have s1 : s < 1 := by
    have : N.q * s < N.q * 1 := by linarith [S.pq, F.hs]
    exact lt_of_mul_lt_mul_left this S.q.le
  have s1' : 1 - s ≠ 0 := (sub_pos.2 s1).ne'
  have γ0 : 0 ≤ γ := F.hγ ▸ div_nonneg (mul_nonneg (mul_nonneg α0.le S.u.le) (sub_pos.2 σ1).le) (sub_pos.2 s1).le
  have tik : σ * (1 - N.c₁ - N.c₃) ≤ N.c₂ := by
    have : N.p * (σ * (1 - N.c₁ - N.c₃)) ≤ N.p * N.c₂ := by
      have := congrArg (· * (1 - N.c₁ - N.c₃)) F.hσ
      linarith
    exact le_of_mul_le_mul_left this p0
  have Y : AtY N σ := by
    refine ⟨F.hσ.ge, σ0, σ1.le, ?_, ?_⟩
    · exact add_pos_of_pos_of_nonneg (mul_pos S.a (sub_pos.2 S.v1)) (mul_nonneg (mul_nonneg S.b.le (sub_nonneg.2 S.u1)) σ0.le)
    · have k1 := S'.JXZ
      have k2 := congrArg (· * (N.b * N.u - N.p * N.u + N.p * N.v)) F.hσ
      have : N.p * (σ * (N.b * N.u - N.p * N.u + N.p * N.v)) < N.p * (N.a * N.v + N.q * N.u - N.q * N.v) := by linarith
      exact lt_of_mul_lt_mul_left this p0.le
  have kxy : 0 < N.a * (1 - N.v) + N.b * (N.u - 1) :=
    add_pos_of_pos_of_nonneg (mul_pos S.a (sub_pos.2 S.v1)) (mul_nonneg S.b.le (sub_nonneg.2 S.u1))
  have xyz : N.b * N.u - N.p * N.u + N.p * N.v < N.a * N.v + N.q * N.u - N.q * N.v := by
    have h1 : 0 < N.u * (N.p + N.q - N.b) := mul_pos S.u (by linarith [S.pq, S.b1])
    have h2 : 0 ≤ N.v * (N.a - N.q - N.p) ∨ N.v * (N.p + N.q - N.a) < N.u * (N.p + N.q - N.b) := by
      rcases le_or_gt (N.p + N.q) N.a with h | h
      · exact Or.inl (mul_nonneg S.v.le (by linarith))
      · refine Or.inr (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (S.v1.le.trans S.u1) (sub_pos.2 h).le) ?_)
        exact mul_lt_mul_of_pos_left (by linarith [S.a1, S.b1]) S.u
    rcases h2 with h2 | h2 <;> linarith
  obtain ⟨W, hW⟩ : ∃ W : Views, W = ⟨0, 0, r, 0, 0, 0, 0, σ⟩ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Fin 9 → ℝ, m = ![1 / N.c₁, 0, 0, 0, 0, β, 0, α, γ] := ⟨_, rfl⟩
  rw [← hW, ← hm]
  have t : ∀ k : Fin 6, total N W m k = (1 / N.c₁) * rowCoef (rowU W 0) (rowZ N 0) k + β * rowCoef (rowU W 5) (rowZ N 5) k +
      α * rowCoef (rowU W 7) (rowZ N 7) k + γ * rowCoef (rowU W 8) (rowZ N 8) k := fun k => by
    simp only [total, hm, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, zero_mul, zero_add, add_zero]
    simp only [Fin.succ_zero_eq_one, Fin.reduceSucc]
    ring
  have hM : mOf N = M := by rw [mOf, ← F.hM, mul_div_cancel_left₀ _ S.a.ne']
  have hs : sOf N = s := by rw [sOf, ← F.hs, mul_div_cancel_left₀ _ S.q.ne']
  have hR : R = (N.c₁ * (1 + M * N.q) - N.p * (1 - N.c₂ - N.c₃)) / N.c₁ := by rw [← F.hR, mul_div_cancel_left₀ _ c1.ne']
  have hV : V = (N.c₁ * (1 + M * N.q) + M * N.p * (1 - N.c₂ - N.c₃)) / N.c₁ := by rw [← F.hV, mul_div_cancel_left₀ _ c1.ne']
  have c10 := c1.ne'
  have E0 : (1 / N.c₁) * (N.c₁ * N.p * (1 + M)) = Pn := by rw [F.hP]; field_simp
  have E1 : (1 / N.c₁) * (N.c₁ * (1 + M * N.q) - N.p * (1 - N.c₂ - N.c₃)) = R := by rw [hR]; ring
  have E2 : (1 / N.c₁) * (N.c₁ * (1 + M * N.q) + M * N.p * (1 - N.c₂ - N.c₃)) = V := by rw [hV]; ring
  have t0 : total N W m 0 = Pn - α * N.p := by
    rw [t]
    simp only [hW, rowCoef, rowU, rowZ, vecE, hM, hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination E0
  have t1 : total N W m 1 = -R - α * σ * (N.a - N.q) - β := by
    rw [t]
    simp only [hW, rowCoef, rowU, rowZ, vecE, hM, hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -E1
  have t2 : total N W m 2 = 0 := by
    rw [t]
    simp only [hW, rowCoef, rowU, rowZ, vecE, hM, hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have t3 : total N W m 3 = 0 := by
    rw [t]
    simp only [hW, rowCoef, rowU, rowZ, vecE, hM, hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination E1 - E0 + α * F.hσ + F.hβ
  have G : α * N.u * (1 - σ) / (1 - s) * (1 - s) = α * N.u * (1 - σ) := div_mul_cancel₀ _ s1'
  have Ga : γ = α * (N.u * (1 - σ) / (1 - s)) := by rw [F.hγ]; ring
  have K : V + β * r - α * σ * N.u - γ = 0 := by linear_combination -F.hα + r * F.hβ - Ga
  have t4 : total N W m 4 = 0 := by
    rw [t]
    simp only [hW, rowCoef, rowU, rowZ, vecE, hM, hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have Gs : γ * (1 - s) = α * N.u * (1 - σ) := by rw [F.hγ]; exact G
    linear_combination -E2 - K - Gs
  have t5 : total N W m 5 = 0 := by
    rw [t]
    simp only [hW, rowCoef, rowU, rowZ, vecE, hM, hs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination E2 + K
  have d0 : Pn - α * N.p ≤ 0 := by
    have := mul_le_mul_of_nonneg_left α1 p0.le
    rw [F.hP]; linarith
  have e1 : -R - α * σ * (N.a - N.q) - β = α * ((N.a - N.q) * (1 - σ) + 1 - N.q) - Pn := by rw [F.hβ]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hm]
    fin_cases i
    exacts [(one_div_pos.2 c1).le, le_rfl, le_rfl, le_rfl, le_rfl, β0, le_rfl, α0.le, γ0]
  · intro i hi
    rw [hm] at hi
    rw [hW]
    fin_cases i
    · exact ⟨S.q1.le, kxy, xyz, edge⟩
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact ⟨T'.r0, T'.tij, T'.iyz', T'.xyz'⟩
    · exact absurd rfl hi
    · exact ⟨Y, tik⟩
    · trivial
  · intro k hk
    have : k = 3 ∨ k = 4 ∨ k = 5 := by revert hk; revert k; decide
    rcases this with rfl | rfl | rfl
    exacts [t3, t4, t5]
  · intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 := by revert hk; revert k; decide
    rcases this with rfl | rfl | rfl
    · rw [t0]; exact d0
    · rw [t1, e1]; linarith
    · rw [t2]
  · rcases strict with h | h
    · refine ⟨0, by decide, ?_⟩
      have := mul_lt_mul_of_pos_left h p0
      rw [t0, F.hP]; linarith
    · refine ⟨1, by decide, ?_⟩
      rw [t1, e1]; linarith

theorem tip_four_rows (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : SameRow N) {σ s M r Pn R V α β γ : ℝ} (F : FourData N σ s M r Pn R V α β γ)
    (low : (1 - N.q) * (1 - N.c₁ - N.c₃) ≤ N.p * N.c₂) (edge : N.c₁ * (N.a + N.u - N.q) ≤ N.p * (1 - N.c₂ - N.c₃))
    (α1 : 1 + M ≤ α) (β0 : 0 ≤ β) (last : α * ((N.a - N.q) * (1 - σ) + 1 - N.q) ≤ Pn)
    (strict : 1 + M < α ∨ α * ((N.a - N.q) * (1 - σ) + 1 - N.q) < Pn)
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  rcases tilt_or hD S A with h | T
  · exact h
  have T' : Tilt N r (N.c₂ / (1 - N.c₁ - N.c₃)) := by
    have e : r = N.c₃ / (1 - N.c₁ - N.c₂) := by
      have d : 0 < 1 - N.c₁ - N.c₂ := by linarith [S.sum, S.c₃]
      rw [eq_div_iff d.ne', mul_comm]; exact F.hr
    exact e ▸ T
  exact eight_rows hD S.twoLarge (four_excludes S F low edge α1 β0 last strict T') A

/-! ## A case from the rule for a low tip -/

/-- **A low tip against one side.** If `(1 - v) / b ≤ (1 - q) / p` and `p (1 - c₂ - c₃) < c₁ (a + u - q)`, with `q < a`, then the solid is locally
Rupert. This is the third rule of `ShapeRulesForATipAndTwoTriangles`. -/
theorem low_rule (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : TwoLarge N) (qa : N.q < N.a) (side : N.p * (1 - N.v) ≤ N.b * (1 - N.q))
    (low : N.p * (1 - N.c₂ - N.c₃) < N.c₁ * (N.a + N.u - N.q))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have hI : LinearIndependent ℝ fun i => A (P i) := by
    have h := (ParallelTriangles.linearIndependent_of_det3 hD).map' (A : ℝ³ →ₗ[ℝ] ℝ³) A.ker
    convert h using 1
    funext i; fin_cases i <;> rfl
  have hb : ∀ l, 0 < (![N.a, N.v, N.p] : Fin 3 → ℝ) l := by
    intro l; fin_cases l; exacts [S.a, S.v, S.p]
  have hg : ∀ l, 0 < (![N.u, N.b, N.q] : Fin 3 → ℝ) l := by
    intro l; fin_cases l; exacts [S.u, S.b, S.q]
  have hc : ∀ l, 0 < (![N.c₁, N.c₂, N.c₃] : Fin 3 → ℝ) l := by
    intro l; fin_cases l; exacts [S.c₁, S.c₂, S.c₃]
  have hs : ∑ l, (![N.c₁, N.c₂, N.c₃] : Fin 3 → ℝ) l < 1 := by
    rw [Fin.sum_univ_three]; exact S.sum
  have F := SixVertices.faces (b := ![N.a, N.v, N.p]) (g := ![N.u, N.b, N.q]) (c := ![N.c₁, N.c₂, N.c₃]) hb hg (by
    intro l; fin_cases l
    · change N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q
      exact S.IYZ
    · change N.v * N.p * (1 - N.a) + N.b * N.u * (1 - N.q) < N.p * N.u
      linarith [S.JXZ]
    · change N.p * N.a * (1 - N.v) + N.q * N.b * (1 - N.u) < N.a * N.b
      linarith [S.KXY]) hc hs
  have im : (univ.image fun i => A (P i)) ∪
      univ.image (fun l => (![N.a, N.v, N.p] : Fin 3 → ℝ) l • A (P (l + 1)) + (![N.u, N.b, N.q] : Fin 3 → ℝ) l • A (P (l + 2))) ∪
      {∑ l, (![N.c₁, N.c₂, N.c₃] : Fin 3 → ℝ) l • A (P l)} = univ.image fun i => A (pt N P i) := by
    have e : ∀ i : Fin 7, A (pt N P i) = (![A (P 0), A (P 1), A (P 2), N.a • A (P 1) + N.u • A (P 2), N.v • A (P 2) + N.b • A (P 0),
        N.p • A (P 0) + N.q • A (P 1), N.c₁ • A (P 0) + N.c₂ • A (P 1) + N.c₃ • A (P 2)] : Fin 7 → ℝ³) i := by
      intro i
      fin_cases i
      all_goals simp [pt, vec, Nums.e]
      abel
    simp only [e, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ext y
    simp only [mem_union, mem_image, mem_univ, true_and, mem_singleton, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceAdd, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, zero_add,
      eq_comm (a := y)]
    tauto
  rw [← im]
  refine EdgeShadowRules.of_tip (P := fun i => A (P i)) (b := ![N.a, N.v, N.p]) (g := ![N.u, N.b, N.q])
    (c := ![N.c₁, N.c₂, N.c₃]) hs.ne ?_
  · by_contra hN
    have k := (shapeRulesForATipAndTwoTriangles _ _ _ _ (SixVertices.independent hI hs.ne) F hN 2 0 1 (by decide) (by decide)
      (by decide)).2.2
    have e := fun l => SixVertices.sum_tipRows (b := ![N.a, N.v, N.p]) (g := ![N.u, N.b, N.q]) (c := ![N.c₁, N.c₂, N.c₃]) hs.ne l
    have d : 0 < 1 - ∑ l, (![N.c₁, N.c₂, N.c₃] : Fin 3 → ℝ) l := sub_pos.2 hs
    have t : ∀ l m, SixVertices.tipRows ![N.a, N.v, N.p] ![N.u, N.b, N.q] ![N.c₁, N.c₂, N.c₃] l m =
        SixVertices.rows ![N.a, N.v, N.p] ![N.u, N.b, N.q] l m + ![N.c₁, N.c₂, N.c₃] m *
          ((![N.a, N.v, N.p] l + ![N.u, N.b, N.q] l - 1) / (1 - ∑ l, (![N.c₁, N.c₂, N.c₃] : Fin 3 → ℝ) l)) := fun _ _ => rfl
    simp only [e] at k
    have r20 : SixVertices.rows ![N.a, N.v, N.p] ![N.u, N.b, N.q] 2 0 = N.p := rfl
    have r00 : SixVertices.rows ![N.a, N.v, N.p] ![N.u, N.b, N.q] 0 0 = 0 := rfl
    have r01 : SixVertices.rows ![N.a, N.v, N.p] ![N.u, N.b, N.q] 0 1 = N.a := rfl
    have r21 : SixVertices.rows ![N.a, N.v, N.p] ![N.u, N.b, N.q] 2 1 = N.q := rfl
    have r10 : SixVertices.rows ![N.a, N.v, N.p] ![N.u, N.b, N.q] 1 0 = N.b := rfl
    simp only [t, r20, r00, r01, r21, r10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_three] at k d
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 - (N.c₁ + N.c₂ + N.c₃) := ⟨_, rfl⟩
    rw [← hδ] at k d
    have d' := d.ne'
    have k1 : N.p + N.c₁ * ((N.p + N.q - 1) / δ) < 0 + N.c₁ * ((N.a + N.u - 1) / δ) := by
      refine lt_of_mul_lt_mul_left (?_ : δ * _ < δ * _) d.le
      have e1 : δ * (N.p + N.c₁ * ((N.p + N.q - 1) / δ)) = δ * N.p + N.c₁ * (N.p + N.q - 1) := by field_simp
      have e2 : δ * (0 + N.c₁ * ((N.a + N.u - 1) / δ)) = N.c₁ * (N.a + N.u - 1) := by field_simp; ring
      rw [e1, e2, hδ]; linarith
    have k2 : N.c₂ * ((N.a + N.u - 1) / δ - (N.p + N.q - 1) / δ) <
        N.a + N.c₂ * ((N.a + N.u - 1) / δ) - (N.q + N.c₂ * ((N.p + N.q - 1) / δ)) := by
      rw [mul_sub]; linarith
    have k3 := k k1 k2
    have k4 : N.p * ((N.v + N.b - 1) / δ) < N.b * ((N.p + N.q - 1) / δ) := by linarith
    rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff_of_pos_right d] at k4
    linarith

/-- The mirror image of `low_rule`. -/
theorem low_rule_mirror (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : TwoLarge N) (vu : N.v < N.u) (side : N.b * (1 - N.q) ≤ N.p * (1 - N.v))
    (low : N.b * (1 - N.c₂ - N.c₃) < N.c₁ * (N.a + N.u - N.v))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  by_contra hL
  obtain ⟨hD', hL'⟩ := mirror_same hD hL
  refine hL' (low_rule hD' S.mirrored vu side ?_ A)
  change N.b * (1 - N.c₃ - N.c₂) < N.c₁ * (N.u + N.a - N.v)
  linarith

end MinimalityExtra.TwoRowStar

namespace MinimalityExtra

open TiePair TwoRowStar

/-! ## The statements for the points -/

private theorem seven_det {P : Fin 3 → ℝ³} (hP : LinearIndependent ℝ P) : det3 (P 0) (P 1) (P 2) ≠ 0 :=
  DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)

/-- **Two large coefficients in one row: four rows with explicit multipliers**, for the points. -/
theorem sixVerticesWithATipAndFourRowsAreLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P → 1 ≤ a → 1 ≤ u → b < 1 → v < 1 → p < 1 → q < 1 →
    1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q → 0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    let σ := (1 - q) / p
    let s := (1 - p) / q
    let M := (u - 1) / a
    let r := c₃ / (1 - c₁ - c₂)
    let Pn := p * (1 + M)
    let t := 1 + (1 - c₁ - c₂ - c₃) / c₁
    let R := 1 + M * q - p * t
    let V := 1 + M * q + M * p * t
    let α := (V + r * (Pn - R)) / (σ * u + r * (a + 1 - 2 * q) + u * (1 - σ) / (1 - s))
    let β := Pn - R - α * (a + 1 - 2 * q)
    σ ≤ c₂ / (1 - c₁ - c₃) → a + u - q ≤ p * t → 1 + M ≤ α → 0 ≤ β → α * ((a - q) * (1 - σ) + 1 - q) ≤ Pn →
    1 + M < α ∨ α * ((a - q) * (1 - σ) + 1 - q) < Pn →
    IsLocallyRupert (univ.image ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1,
      c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum σ s M r Pn t R V α β low edge α1 β0 last strict
  have a0 := zero_lt_one.trans_le a1
  have u0 := zero_lt_one.trans_le u1
  have p0 : 0 < p := by linarith
  have q0 : 0 < q := by linarith
  have S := sameRow_of_numbers a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum
  have d12 : 0 < 1 - c₁ - c₂ := by linarith
  have d13 : 0 < 1 - c₁ - c₃ := by linarith
  have hσ : p * σ = 1 - q := mul_div_cancel₀ _ p0.ne'
  have hs : q * s = 1 - p := mul_div_cancel₀ _ q0.ne'
  have hM : a * M = u - 1 := mul_div_cancel₀ _ a0.ne'
  have hr : (1 - c₁ - c₂) * r = c₃ := mul_div_cancel₀ _ d12.ne'
  have ct : c₁ * t = 1 - c₂ - c₃ := by
    have : c₁ * ((1 - c₁ - c₂ - c₃) / c₁) = 1 - c₁ - c₂ - c₃ := mul_div_cancel₀ _ c10.ne'
    simp only [t]
    linarith
  have M0 : 0 ≤ M := div_nonneg (sub_nonneg.2 u1) a0.le
  have α0 : 0 < α := by linarith
  have den : σ * u + r * (a + 1 - 2 * q) + u * (1 - σ) / (1 - s) ≠ 0 := by
    intro h
    have : α = 0 := by simp only [α, h, div_zero]
    linarith
  have low' : (1 - q) * (1 - c₁ - c₃) ≤ p * c₂ := by
    have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ d13).1 low) p0.le
    rw [← mul_assoc, hσ] at h
    exact h
  have edge' : c₁ * (a + u - q) ≤ p * (1 - c₂ - c₃) := by
    have h := mul_le_mul_of_nonneg_left edge c10.le
    rwa [mul_left_comm, ct] at h
  have F : FourData ⟨a, b, u, v, p, q, c₁, c₂, c₃⟩ σ s M r Pn R V α β (α * u * (1 - σ) / (1 - s)) := by
    refine ⟨hσ, hs, hM, hr, rfl, ?_, ?_, ?_, rfl, rfl⟩
    · change c₁ * R = c₁ * (1 + M * q) - p * (1 - c₂ - c₃)
      rw [← ct]; simp only [R]; ring
    · change c₁ * V = c₁ * (1 + M * q) + M * p * (1 - c₂ - c₃)
      rw [← ct]; simp only [V]; ring
    · exact div_mul_cancel₀ _ den
  rw [sevenPoints_eq_pt]
  exact tip_four_rows (seven_det hP) S F low' edge' α1 β0 last strict _

/-- **Six vertices and a tip that is low against one side**, for the points. -/
theorem sixVerticesWithATipLowAgainstOneSideAreLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P → 1 ≤ a → 1 ≤ u → 0 < b → b < 1 → 0 < v → 0 < p → p < 1 →
    0 < q → q < a → 1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q → 0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    (1 - v) / b ≤ (1 - q) / p → p * (1 + (1 - c₁ - c₂ - c₃) / c₁) < a + u - q →
    IsLocallyRupert (univ.image ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1,
      c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 b0 b1 v0 p0 p1 q0 qa bv pq IYZ c10 c20 c30 csum side low
  have a0 := zero_lt_one.trans_le a1
  have u0 := zero_lt_one.trans_le u1
  have S : TwoLarge ⟨a, b, u, v, p, q, c₁, c₂, c₃⟩ :=
    ⟨⟨a0, u0, b0, v0, p0, q0, c10, c20, c30, csum, pq, show 1 < a + u by linarith, bv⟩, a1, u1, b1, p1, IYZ⟩
  have side' : p * (1 - v) ≤ b * (1 - q) := by
    rw [div_le_div_iff₀ b0 p0] at side
    linarith
  have low' : p * (1 - c₂ - c₃) < c₁ * (a + u - q) := by
    have h := mul_lt_mul_of_pos_left low c10
    have e : c₁ * (p * (1 + (1 - c₁ - c₂ - c₃) / c₁)) = p * (1 - c₂ - c₃) := by field_simp; ring
    rwa [e] at h
  rw [sevenPoints_eq_pt]
  exact low_rule (seven_det hP) S qa side' low' _

/-! ## Examples: the hypotheses can hold -/

/-- `one_low`. -/
example : (1 : ℝ) * (1 / 10 + 1 / 2 * (1 / 10)) + (1 - 1 * (1 / 2)) * (1 / 10) ≤ 1 - 1 * (1 / 2) ∨
    (1 : ℝ) * (1 / 10 + 1 / 4 * (1 / 10)) + (1 - 1 * (1 / 4)) * (1 / 10) ≤ 1 - 1 * (1 / 4) := by
  refine one_low (p := 3 / 4) (q := 1 / 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- The solid of the examples for the rows. -/
private theorem example_solid : SameRow ⟨11 / 10, 4 / 5, 1, 1 / 2, 9 / 10, 3 / 5, 3 / 10, 3 / 10, 1 / 10⟩ := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The conditions of all nine rows can hold at one solid: `row_edge`, `row_V'`, `row_XZ`, two rows `row_H'`, and the rows `b`, `b'`, `e`, `e'`. -/
example : ∀ i, RowOK ⟨11 / 10, 4 / 5, 1, 1 / 2, 9 / 10, 3 / 5, 3 / 10, 3 / 10, 1 / 10⟩
    ⟨1 / 2, 0, 0, 9 / 20, 1 / 5, 9 / 20, 1 / 5, 4 / 9⟩ i := by
  have H : HView ⟨11 / 10, 4 / 5, 1, 1 / 2, 9 / 10, 3 / 5, 3 / 10, 3 / 10, 1 / 10⟩ (9 / 20) (1 / 5) := by
    constructor <;> norm_num
  intro i
  fin_cases i
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [sOf, fOf]
  · exact H
  · exact H
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  · trivial
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num
  · trivial

/-- `Excludes`, so `eight_rows` and `tip_four_rows`: here `α = 513 / 481`. -/
example : ∃ V m, Excludes ⟨11 / 10, 4 / 5, 1, 1 / 2, 9 / 10, 3 / 5, 3 / 10, 3 / 10, 1 / 10⟩ V m := by
  refine ⟨_, _, four_excludes example_solid (σ := 4 / 9) (s := 1 / 6) (M := 0) (r := 1 / 4) (Pn := 9 / 10) (R := -4 / 5) (V := 1)
    (α := 513 / 481) (β := 9 / 10 - -4 / 5 - 513 / 481 * (11 / 10 + 1 - 2 * (3 / 5))) (γ := 513 / 481 * 1 * (1 - 4 / 9) / (1 - 1 / 6))
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ ?_ ?_ ?_ ?_ ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> norm_num

/-- `low_rule`. -/
example {P : Fin 3 → ℝ³} (hD' : det3 (P 0) (P 1) (P 2) ≠ 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => A (pt ⟨6 / 5, 7 / 10, 1, 9 / 10, 4 / 5, 7 / 10, 3 / 10, 3 / 20, 2 / 5⟩ P i)) := by
  refine low_rule hD' ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ A <;> norm_num

/-- `eight_rows_mirror`: the mirror image of the solid of the example for `Excludes`. -/
example {P : Fin 3 → ℝ³} (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³)
    (h : ∃ V m, Excludes ⟨11 / 10, 4 / 5, 1, 1 / 2, 9 / 10, 3 / 5, 3 / 10, 3 / 10, 1 / 10⟩ V m) :
    IsLocallyRupert (univ.image fun i => A (pt ⟨1, 9 / 10, 11 / 10, 3 / 5, 4 / 5, 1 / 2, 3 / 10, 1 / 10, 3 / 10⟩ P i)) := by
  obtain ⟨V, m, E⟩ := h
  exact eight_rows_mirror hD example_solid.mirrored.twoLarge E A

/-- `low_rule_mirror`. -/
example {P : Fin 3 → ℝ³} (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => A (pt ⟨1, 4 / 5, 6 / 5, 7 / 10, 7 / 10, 9 / 10, 3 / 10, 2 / 5, 3 / 20⟩ P i)) := by
  refine low_rule_mirror hD ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ A <;> norm_num

end MinimalityExtra
