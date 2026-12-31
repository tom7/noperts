module

public import MinimalityExtra.LargeCoordinates
public import MinimalityExtra.SixVertices
public import MinimalityExtra.TipBelow

/-!
# A tip and two triangles: rows that add up to minus a square

The solid is `tipAndTwoTriangles p q`, with `A l = ∑ m, q l m • p m`. Let `e l m = q l m - c m * (∑ n, q l n - 1)` and `P = -(∑ c l • p l) / (1 - ∑ c l)`. This is the common point of the three planes
`p 1, p 2, A 0` and so on. In the basis `w l = p l - P` all vertices minus `P` have simple coordinates. Three or four inequalities then add up to a negative multiple of the square of one vector, for all lengths and angles.

The outlines used are: `p 0, p 1, A 0, A 1` and `p 0, p 1, p 2, A 1` at the two sides of the view along `A 0 - p 2`, `p 0, p 1, p 2, A 1` next to the view `w 1`, and `p 0, A 2, A 0, p 2` next to the view
`w 2 - s • w 1`, where `s = max 0 ((1 - e 0 1) / e 0 2)`.

- `sum_three`, `sum_upper`, `sum_lower`: the three sums of rows.
- `of_frame`: the computation in the coordinates of the basis `w`.
- `isLocallyRupert_of_largeEntry`: the numbering `0`, `1`, `2`.
- `locallyRupertByRowsThatAddUpToMinusASquare`: every numbering.
- `locallyRupertForOneCoordinateAtLeastOneByRowsThatAddUpToMinusASquare`: the case `1 ≤ e i j` with `e i k`, `e j i` smaller than `1`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.LargeEntryRowsToMinusASquare

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.SixVertices

/-- The vector with the coordinates `a` in the basis `w`. -/
noncomputable def comb3 (w : Fin 3 → ℝ³) (a : Fin 3 → ℝ) : ℝ³ := a 0 • w 0 + a 1 • w 1 + a 2 • w 2

theorem inner_comb3 (F : ℝ³) (w : Fin 3 → ℝ³) (a : Fin 3 → ℝ) : ⟪F, comb3 w a⟫ = a 0 * ⟪F, w 0⟫ + a 1 * ⟪F, w 1⟫ + a 2 * ⟪F, w 2⟫ := by
  rw [comb3, comb]

theorem gram3 (w : Fin 3 → ℝ³) (a0 a1 a2 b0 b1 b2 : ℝ) : ⟪comb3 w ![a0, a1, a2], comb3 w ![b0, b1, b2]⟫ =
    a0 * b0 * ⟪w 0, w 0⟫ + a1 * b1 * ⟪w 1, w 1⟫ + a2 * b2 * ⟪w 2, w 2⟫ + (a0 * b1 + a1 * b0) * ⟪w 0, w 1⟫ + (a0 * b2 + a2 * b0) * ⟪w 0, w 2⟫ +
      (a1 * b2 + a2 * b1) * ⟪w 1, w 2⟫ := by
  simp only [comb3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (w 0) (w 1), real_inner_comm (w 0) (w 2), real_inner_comm (w 1) (w 2)]
  ring

/-- A face is visible after a small tilt. -/
theorem vis {a b : ℝ} (h : 0 < a) : 0 < a ∨ a = 0 ∧ 0 < b := .inl h

theorem hid {a b : ℝ} (h : a < 0) : a < 0 ∨ a = 0 ∧ b < 0 := .inl h

/-- The coordinates of the vertices in the basis `w`, from the point `P`. -/
structure Frame (x : Fin 7 → ℝ³) (w : Fin 3 → ℝ³) (P : ℝ³) (V : Fin 7 → Fin 3 → ℝ) : Prop where
  point : ∀ l, x l = P + comb3 w (V l)
  orient : 0 < det3 (w 0) (w 1) (w 2)

theorem Frame.sub {x : Fin 7 → ℝ³} {w : Fin 3 → ℝ³} {P : ℝ³} {V : Fin 7 → Fin 3 → ℝ} (F : Frame x w P V) (i j : Fin 7) :
    x j - x i = comb3 w (fun l => V j l - V i l) := by
  rw [F.point i, F.point j]; simp only [comb3]; module

/-- The turn of an outline at one corner, in coordinates. -/
theorem Frame.turn {x : Fin 7 → ℝ³} {w : Fin 3 → ℝ³} {P : ℝ³} {V : Fin 7 → Fin 3 → ℝ} (F : Frame x w P V) (i j k : Fin 7)
    (y : Fin 3 → ℝ) (h : 0 ≤ (V j 0 - V i 0) * ((V k 1 - V j 1) * y 2 - (V k 2 - V j 2) * y 1) - (V j 1 - V i 1) * ((V k 0 - V j 0) * y 2 - (V k 2 - V j 2) * y 0)
      + (V j 2 - V i 2) * ((V k 0 - V j 0) * y 1 - (V k 1 - V j 1) * y 0)) : 0 ≤ det3 (x j - x i) (x k - x j) (comb3 w y) := by
  have e : det3 (x j - x i) (x k - x j) (comb3 w y) = ((V j 0 - V i 0) * ((V k 1 - V j 1) * y 2 - (V k 2 - V j 2) * y 1)
      - (V j 1 - V i 1) * ((V k 0 - V j 0) * y 2 - (V k 2 - V j 2) * y 0) + (V j 2 - V i 2) * ((V k 0 - V j 0) * y 1 - (V k 1 - V j 1) * y 0)) * det3 (w 0) (w 1) (w 2) := by
    rw [F.sub i j, F.sub j k]
    simp only [comb3, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e]; exact mul_nonneg h F.orient.le

/-- The four rows if the signed volume `e01 * (1 - e20) - e21 * (1 - e02)` of `p 0, p 2, A 0, A 2` is not negative. -/
theorem sum_upper (w : Fin 3 → ℝ³) {e01 e02 e20 e21 s M : ℝ} (hM : M = e01 - (1 - e02) * s) (Mp : 0 < M) (h02 : 0 < 1 - e02) (h20 : 0 < 1 - e20)
    (d2 : 0 < e20 + e21 - 1) (usq : 0 < ⟪comb3 w ![0, -s, 1], comb3 w ![0, -s, 1]⟫)
    (R1 : 0 ≤ ⟪comb3 w ![0, e01, e02 - 1], comb3 w ![1, -1, 0]⟫) (C : 0 ≤ ⟪comb3 w ![0, 1, 0], comb3 w ![-1, 1, 0]⟫)
    (A : 0 ≤ ⟪comb3 w ![0, -s, 1], comb3 w ![1 - e20, -e21, 0]⟫) (B : 0 ≤ ⟪comb3 w ![0, -s, 1], comb3 w ![0, e01, e02 - 1]⟫) : False := by
  have e : (M * (1 - e20)) * ⟪comb3 w ![0, e01, e02 - 1], comb3 w ![1, -1, 0]⟫ + (M * M * (1 - e20)) * ⟪comb3 w ![0, 1, 0], comb3 w ![-1, 1, 0]⟫
      + (M * (1 - e02)) * ⟪comb3 w ![0, -s, 1], comb3 w ![1 - e20, -e21, 0]⟫ + ((e20 + e21 - 1) * (1 - e02)) * ⟪comb3 w ![0, -s, 1], comb3 w ![0, e01, e02 - 1]⟫
      = -((e20 + e21 - 1) * (1 - e02) * (1 - e02) * ⟪comb3 w ![0, -s, 1], comb3 w ![0, -s, 1]⟫) := by
    simp only [gram3]; rw [hM]; ring
  have := add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg Mp.le h20.le) R1) (mul_nonneg (mul_nonneg (mul_nonneg Mp.le Mp.le) h20.le) C))
    (mul_nonneg (mul_nonneg Mp.le h02.le) A)) (mul_nonneg (mul_nonneg d2.le h02.le) B)
  rw [e] at this
  linarith [mul_pos (mul_pos (mul_pos d2 h02) h02) usq]

/-- The four rows if the signed volume is negative and the number `e20 + e21 - e01 - e02 * s` is not negative. -/
theorem sum_lower (w : Fin 3 → ℝ³) {e01 e02 e20 e21 s M : ℝ} (hM : M = e01 - (1 - e02) * s) (Mp : 0 < M) (h02 : 0 < 1 - e02) (p20 : 0 < e20)
    (thr : (e20 + e21) * (1 - e02) < e01) (k0 : 0 ≤ e20 + e21 - e01 - e02 * s) (usq : 0 < ⟪comb3 w ![0, -s, 1], comb3 w ![0, -s, 1]⟫)
    (R1 : 0 ≤ ⟪comb3 w ![0, e01, e02 - 1], comb3 w ![1, -1, 0]⟫) (C : 0 ≤ ⟪comb3 w ![0, 1, 0], comb3 w ![-1, 1, 0]⟫)
    (A : 0 ≤ ⟪comb3 w ![0, -s, 1], comb3 w ![e20, e21 - e01, -e02]⟫) (B : 0 ≤ ⟪comb3 w ![0, -s, 1], comb3 w ![0, -e01, 1 - e02]⟫) : False := by
  have e : (M * e20) * ⟪comb3 w ![0, e01, e02 - 1], comb3 w ![1, -1, 0]⟫ + (M * M * e20) * ⟪comb3 w ![0, 1, 0], comb3 w ![-1, 1, 0]⟫
      + (M * (1 - e02)) * ⟪comb3 w ![0, -s, 1], comb3 w ![e20, e21 - e01, -e02]⟫
      + ((e20 + e21 - e01 - e02 * s) * (1 - e02)) * ⟪comb3 w ![0, -s, 1], comb3 w ![0, -e01, 1 - e02]⟫
      = -((e01 - (e20 + e21) * (1 - e02)) * (1 - e02) * ⟪comb3 w ![0, -s, 1], comb3 w ![0, -s, 1]⟫) := by
    simp only [gram3]; rw [hM]; ring
  have := add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg Mp.le p20.le) R1) (mul_nonneg (mul_nonneg (mul_nonneg Mp.le Mp.le) p20.le) C))
    (mul_nonneg (mul_nonneg Mp.le h02.le) A)) (mul_nonneg (mul_nonneg k0 h02.le) B)
  rw [e] at this
  linarith [mul_pos (mul_pos (sub_pos.2 thr) h02) usq]

/-- The three rows if `A < F` and `B > sigma`: the two rows at the view along `A 0 - p 2` and the row next to `(p k - P) - s • (p j - P)`. -/
theorem sum_three (w : Fin 3 → ℝ³) {e01 e02 e10 e12 s M N : ℝ} (hM : M = e01 - (1 - e02) * s) (hN : N = e01 * e12 - (1 - e10) * (1 - e02)) (Mp : 0 < M) (Np : 0 < N)
    (h10 : 0 ≤ 1 - e10) (hB : 0 < 1 - e10 - s * e12) (vsq : 0 < ⟪comb3 w ![0, e01, e02 - 1], comb3 w ![0, e01, e02 - 1]⟫)
    (R1 : 0 ≤ ⟪comb3 w ![0, e01, e02 - 1], comb3 w ![1, -1, 0]⟫) (R2 : 0 ≤ ⟪comb3 w ![0, e01, e02 - 1], comb3 w ![-(1 - e10), 0, e12]⟫)
    (R4 : 0 ≤ ⟪comb3 w ![0, -s, 1], comb3 w ![0, -e01, 1 - e02]⟫) : False := by
  have e : (M * (1 - e10)) * ⟪comb3 w ![0, e01, e02 - 1], comb3 w ![1, -1, 0]⟫ + M * ⟪comb3 w ![0, e01, e02 - 1], comb3 w ![-(1 - e10), 0, e12]⟫
      + N * ⟪comb3 w ![0, -s, 1], comb3 w ![0, -e01, 1 - e02]⟫
      = -((1 - e10 - s * e12) * ⟪comb3 w ![0, e01, e02 - 1], comb3 w ![0, e01, e02 - 1]⟫) := by
    simp only [gram3]; rw [hM, hN]; ring
  have := add_nonneg (add_nonneg (mul_nonneg (mul_nonneg Mp.le h10) R1) (mul_nonneg Mp.le R2)) (mul_nonneg Np.le R4)
  rw [e] at this
  linarith [mul_pos hB vsq]

set_option maxHeartbeats 1000000 in
-- one long proof with many facts in the context
/-- **The rows add up to minus a square.** Here `e01` and so on are the entries, `s` is the number with which the third view is formed, and `V` gives the coordinates of
the vertices. The signs of the values of the ten normals at the basis vectors are given. -/
theorem of_frame {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³} {m : ℝ³} {w : Fin 3 → ℝ³} {P : ℝ³} {e01 e02 e10 e12 e20 e21 s c0 c1 c2 K : ℝ}
    (F : Frame x w P ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, e01, e02], ![e10, 0, e12], ![e20, e21, 0], ![c0, c1, c2]])
    (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) (hm : IsOuterNormal x {3, 4, 5} m) (nm : ⟪m, x 3 - x 6⟫ = 1)
    (p01 : 0 < e01) (p02 : 0 < e02) (p10 : 0 < e10) (p12 : 0 < e12) (p20 : 0 < e20) (p21 : 0 < e21)
    (d0 : 1 < e01 + e02) (d1 : 1 < e10 + e12) (d2 : 1 < e20 + e21)
    (c0p : 0 < c0) (c1p : 0 < c1) (c2p : 0 < c2) (hK : 0 < K) (hKc : K * (1 - (c0 + c1 + c2)) = 1)
    (tv : ∀ a : Fin 3 → ℝ, ⟪t 0, comb3 w a⟫ = -(a 0 + c0 * (K * (a 0 + a 1 + a 2))) ∧ ⟪t 1, comb3 w a⟫ = -(a 1 + c1 * (K * (a 0 + a 1 + a 2)))
      ∧ ⟪t 2, comb3 w a⟫ = -(a 2 + c2 * (K * (a 0 + a 1 + a 2))))
    (fv : ∀ a : Fin 3 → ℝ, ⟪f 0, comb3 w a⟫ = -(a 0 / c0) ∧ ⟪f 1, comb3 w a⟫ = -(a 1 / c1) ∧ ⟪f 2, comb3 w a⟫ = -(a 2 / c2))
    (h02 : e02 < 1) (h10 : e10 < 1) (q01 : s * (1 - c0 - c2) < c1) (q02 : 0 < e02 - 1 + c2 * (K * (e01 + e02 - 1)))
    (s0 : 0 ≤ s) (sm : 0 < e01 - (1 - e02) * s) (se : 1 - e01 ≤ s * e02) (se' : s = 0 ∨ s * e02 = 1 - e01)
    (n2 : (1 - e10) * (1 - e02) * e21 ≤ (1 - e20) * e01 * e12) (v12 : e12 * (1 - e01) ≤ e02 * (1 - e10))
    (tie : e12 * (1 - e01) < e02 * (1 - e10) ∨ (e20 + e21) * (1 - e02) < e01)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : False := by
  have h10' : 0 < 1 - e10 := by linarith
  have h02' : 0 < 1 - e02 := by linarith
  have h20 : e20 < 1 := by
    have h : 0 < (1 - e20) * (e01 * e12) := by
      linarith only [mul_pos (mul_pos h10' h02') p21, n2]
    exact sub_pos.1 (pos_of_mul_pos_left h (mul_pos p01 p12).le)
  have sB : s * e12 ≤ 1 - e10 := by
    rcases se' with k | k
    · rw [k, zero_mul]; exact h10'.le
    · have h : e02 * (s * e12) ≤ e02 * (1 - e10) := by
        have e : e02 * (s * e12) = e12 * (1 - e01) := by linear_combination e12 * k
        rw [e]; exact v12
      exact le_of_mul_le_mul_left h p02
  have n1 : s * (1 - e20) * e12 < (1 - e10) * e21 := by
    have h1 : 0 ≤ s * e12 := mul_nonneg s0 p12.le
    rcases h1.eq_or_lt with k | k
    · have e : s * (1 - e20) * e12 = 0 := by linear_combination -(1 - e20) * k
      rw [e]; exact mul_pos h10' p21
    · have h2 : s * e12 * (1 - e20) < s * e12 * e21 := mul_lt_mul_of_pos_left (by linarith) k
      linarith only [h2, mul_le_mul_of_nonneg_right sB p21.le]
  -- the values of the upper normals and of the top normal
  have val : ∀ (N : ℝ³) (S : Finset (Fin 7)), IsOuterNormal x S N → ∀ i ∈ S, ∀ j, ∀ a : Fin 3 → ℝ,
      (∀ l, a l = ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, e01, e02], ![e10, 0, e12], ![e20, e21, 0], ![c0, c1, c2]] j l
        - ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, e01, e02], ![e10, 0, e12], ![e20, e21, 0], ![c0, c1, c2]] i l) →
      (j ∈ S → a 0 * ⟪N, w 0⟫ + a 1 * ⟪N, w 1⟫ + a 2 * ⟪N, w 2⟫ = 0) ∧ (j ∉ S → a 0 * ⟪N, w 0⟫ + a 1 * ⟪N, w 1⟫ + a 2 * ⟪N, w 2⟫ < 0) := by
    intro N S hS i hi j a ha
    have e : ⟪N, x j - x i⟫ = a 0 * ⟪N, w 0⟫ + a 1 * ⟪N, w 1⟫ + a 2 * ⟪N, w 2⟫ := by
      rw [F.sub i j, inner_comb3, ha 0, ha 1, ha 2]
    exact ⟨fun hj => e ▸ inner_eq hS hi hj, fun hj => e ▸ inner_lt hS hi hj⟩
  have G1 := (val _ _ H.g0 0 (by decide) 1 ![-1, 1, 0] (fun l => by fin_cases l <;> simp)).2 (by decide)
  have G4 := (val _ _ H.g0 0 (by decide) 4 ![e10 - 1, 0, e12] (fun l => by fin_cases l <;> simp)).1 (by decide)
  have G5 := (val _ _ H.g0 0 (by decide) 5 ![e20 - 1, e21, 0] (fun l => by fin_cases l <;> simp)).1 (by decide)
  have K0 := (val _ _ H.g1 1 (by decide) 0 ![1, -1, 0] (fun l => by fin_cases l <;> simp)).2 (by decide)
  have K2 := (val _ _ H.g1 1 (by decide) 2 ![0, -1, 1] (fun l => by fin_cases l <;> simp)).2 (by decide)
  have K3 := (val _ _ H.g1 1 (by decide) 3 ![0, e01 - 1, e02] (fun l => by fin_cases l <;> simp)).1 (by decide)
  have K5 := (val _ _ H.g1 1 (by decide) 5 ![e20, e21 - 1, 0] (fun l => by fin_cases l <;> simp)).1 (by decide)
  have L0 := (val _ _ H.g2 2 (by decide) 0 ![1, 0, -1] (fun l => by fin_cases l <;> simp)).2 (by decide)
  have L3 := (val _ _ H.g2 2 (by decide) 3 ![0, e01, e02 - 1] (fun l => by fin_cases l <;> simp)).1 (by decide)
  have L4 := (val _ _ H.g2 2 (by decide) 4 ![e10, 0, e12 - 1] (fun l => by fin_cases l <;> simp)).1 (by decide)
  have M0 := (val _ _ hm 3 (by decide) 0 ![1, -e01, -e02] (fun l => by fin_cases l <;> simp)).2 (by decide)
  have M1 := (val _ _ hm 3 (by decide) 1 ![0, 1 - e01, -e02] (fun l => by fin_cases l <;> simp)).2 (by decide)
  have M2 := (val _ _ hm 3 (by decide) 2 ![0, -e01, 1 - e02] (fun l => by fin_cases l <;> simp)).2 (by decide)
  have M4 := (val _ _ hm 3 (by decide) 4 ![e10, -e01, e12 - e02] (fun l => by fin_cases l <;> simp)).1 (by decide)
  have M5 := (val _ _ hm 3 (by decide) 5 ![e20, e21 - e01, -e02] (fun l => by fin_cases l <;> simp)).1 (by decide)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at G1 G4 G5 K0 K2 K3 K5 L0 L3 L4 M0 M1 M2 M4 M5
  have gv : ∀ (N : ℝ³) (a : Fin 3 → ℝ), ⟪N, comb3 w a⟫ = a 0 * ⟪N, w 0⟫ + a 1 * ⟪N, w 1⟫ + a 2 * ⟪N, w 2⟫ := fun N a => inner_comb3 N w a
  generalize ha0 : ⟪g 0, w 0⟫ = a0 at *
  generalize ha1 : ⟪g 0, w 1⟫ = a1 at *
  generalize ha2 : ⟪g 0, w 2⟫ = a2 at *
  generalize hb0 : ⟪g 1, w 0⟫ = b0 at *
  generalize hb1 : ⟪g 1, w 1⟫ = b1 at *
  generalize hb2 : ⟪g 1, w 2⟫ = b2 at *
  generalize hl0 : ⟪g 2, w 0⟫ = l0 at *
  generalize hl1 : ⟪g 2, w 1⟫ = l1 at *
  generalize hl2 : ⟪g 2, w 2⟫ = l2 at *
  generalize hm0 : ⟪m, w 0⟫ = m0 at *
  generalize hm1 : ⟪m, w 1⟫ = m1 at *
  generalize hm2 : ⟪m, w 2⟫ = m2 at *
  have a0p : 0 < a0 := by
    have : 0 < a0 * (e20 + e21 - 1) := by
      have e : a0 * (e20 + e21 - 1) = e21 * (a0 - a1) := by linear_combination G5
      exact e ▸ mul_pos p21 (by linarith)
    exact pos_of_mul_pos_left this (by linarith)
  have b1p : 0 < b1 := by
    have : 0 < b1 * (e20 + e21 - 1) := by
      have e : b1 * (e20 + e21 - 1) = e20 * (b1 - b0) := by linear_combination K5
      exact e ▸ mul_pos p20 (by linarith)
    exact pos_of_mul_pos_left this (by linarith)
  have l2p : 0 < l2 := by
    have : 0 < l2 * (e10 + e12 - 1) := by
      have e : l2 * (e10 + e12 - 1) = e10 * (l2 - l0) := by linear_combination L4
      exact e ▸ mul_pos p10 (by linarith)
    exact pos_of_mul_pos_left this (by linarith)
  obtain ⟨u, hu⟩ : ∃ u, u = e01 * m1 + e02 * m2 := ⟨_, rfl⟩
  have up : 0 < u := by
    have h1 : 0 < u - m1 := by linarith
    have h2 : 0 < u - m2 := by linarith
    have : 0 < u * (e01 + e02 - 1) := by
      have e : u * (e01 + e02 - 1) = e01 * (u - m1) + e02 * (u - m2) := by linear_combination -hu
      exact e ▸ add_pos (mul_pos p01 h1) (mul_pos p02 h2)
    exact pos_of_mul_pos_left this (by linarith)
  have mB : e10 * m0 + e12 * m2 = u := by linarith
  have mu : 0 < m2 - s * m1 := by
    rcases se' with k | k
    · rw [k, zero_mul, sub_zero]
      have h1 : e10 * m0 < e10 * u := mul_lt_mul_of_pos_left (by linarith) p10
      have h : 0 < e12 * m2 := by linarith only [h1, mB, mul_pos up h10']
      exact pos_of_mul_pos_right h p12.le
    · have h : e02 * (m2 - s * m1) = u - m1 := by linear_combination -hu - m1 * k
      exact pos_of_mul_pos_right (h ▸ (by linarith : (0 : ℝ) < u - m1)) p02.le
  have e21a1 : e21 * a1 = (1 - e20) * a0 := by linarith
  have e12a2 : e12 * a2 = (1 - e10) * a0 := by linarith
  have a1p : 0 < a1 := pos_of_mul_pos_right (e21a1 ▸ mul_pos (by linarith) a0p) p21.le
  have au : 0 < a2 - s * a1 := by
    have : (e12 * e21) * (a2 - s * a1) = a0 * ((1 - e10) * e21 - s * (1 - e20) * e12) := by linear_combination e21 * e12a2 - s * e12 * e21a1
    exact pos_of_mul_pos_right (this ▸ mul_pos a0p (by linarith)) (mul_pos p12 p21).le
  have aX : 0 ≤ e01 * a1 + (e02 - 1) * a2 := by
    have : (e12 * e21) * (e01 * a1 + (e02 - 1) * a2) = a0 * ((1 - e20) * e01 * e12 - (1 - e10) * (1 - e02) * e21) := by
      linear_combination e12 * e01 * e21a1 + e21 * (e02 - 1) * e12a2
    exact nonneg_of_mul_nonneg_right (this ▸ mul_nonneg a0p.le (by linarith)) (mul_pos p12 p21)
  have a02 : 0 < a0 - a2 := by
    have h : e12 * (a0 - a2) = a0 * (e10 + e12 - 1) := by linear_combination -e12a2
    exact pos_of_mul_pos_right (h ▸ mul_pos a0p (by linarith)) p12.le
  have e01l : e01 * l1 = (1 - e02) * l2 := by linarith
  have l1p : 0 < l1 := pos_of_mul_pos_right (e01l ▸ mul_pos (by linarith) l2p) p01.le
  have lu : 0 < l2 - s * l1 := by
    have : e01 * (l2 - s * l1) = l2 * (e01 - (1 - e02) * s) := by linear_combination -s * e01l
    exact pos_of_mul_pos_right (this ▸ mul_pos l2p sm) p01.le
  have bv : e20 * b0 - b1 = -(e21 * b1) := by linarith
  have bu : b2 - s * b1 ≤ 0 := by
    have h1 : e02 * (b2 - s * b1) = b1 * (1 - e01 - s * e02) := by linear_combination K3
    have h2 : e02 * (b2 - s * b1) ≤ 0 := h1 ▸ mul_nonpos_of_nonneg_of_nonpos b1p.le (by linarith)
    exact nonpos_of_mul_nonpos_right h2 p02
  have r1u : 0 < -s + c1 * (K * (0 + -s + 1)) := by
    have e : -s + c1 * (K * (0 + -s + 1)) = K * (c1 - s * (1 - c0 - c2)) := by linear_combination s * hKc
    rw [e]; exact mul_pos hK (by linarith)
  have Sp : 0 < K * (0 + e01 + (e02 - 1)) := mul_pos hK (by linarith)
  -- the three outlines
  have R1 : 0 ≤ ⟪comb3 w ![0, e01, e02 - 1], comb3 w ![1, -1, 0]⟫ := by
    obtain ⟨a, -, -, -⟩ : _ ∧ True ∧ True ∧ True := ⟨(H.sides hD (comb3 w ![0, e01, e02 - 1]) (comb3 w ![1, 0, -1])), trivial, trivial, trivial⟩
    obtain ⟨s01, s13, -, -, -, s40, -, -⟩ := a
    obtain ⟨-, -, -, s43⟩ := H.top_sides hD hm (-comb3 w ![0, e01, e02 - 1]) (-comb3 w ![1, 0, -1])
    have h01 : Side x (comb3 w ![0, e01, e02 - 1]) (comb3 w ![1, 0, -1]) 0 1 := by
      refine s01 (vis ?_) (hid ?_)
      · rw [(fv _).2.2]; simp; exact div_neg_of_neg_of_pos (by linarith) c2p
      · rw [(tv _).2.2]; simp; linarith
    have h13 : Side x (comb3 w ![0, e01, e02 - 1]) (comb3 w ![1, 0, -1]) 1 3 := by
      refine s13 (vis ?_) (.inr ⟨?_, ?_⟩)
      · rw [gv, hb0, hb1, hb2]; simp
        have e : e01 * b1 + (e02 - 1) * b2 = b1 - b2 := by linear_combination K3
        linarith
      · rw [(fv _).1]; simp
      · rw [(fv _).1]; simp [c0p]
    have h34 : Side x (comb3 w ![0, e01, e02 - 1]) (comb3 w ![1, 0, -1]) 3 4 := by
      refine side_rev (s43 (.inr ⟨?_, ?_⟩) (hid ?_))
      · rw [inner_neg_right, gv, hl0, hl1, hl2]; simp; linarith
      · rw [inner_neg_right, gv, hl0, hl1, hl2]; simp; linarith
      · rw [inner_neg_right, gv, hm0, hm1, hm2]; simp; linarith
    have h40 : Side x (comb3 w ![0, e01, e02 - 1]) (comb3 w ![1, 0, -1]) 4 0 := by
      refine s40 ?_ (hid ?_)
      · rcases aX.eq_or_lt with h | h
        · refine .inr ⟨?_, ?_⟩
          · rw [gv, ha0, ha1, ha2]; simp; linarith
          · rw [gv, ha0, ha1, ha2]; simp; linarith
        · refine vis ?_
          rw [gv, ha0, ha1, ha2]; simp; linarith
      · rw [(fv _).2.1]; simp; exact div_pos p01 c1p
    refine row4 (v := comb3 w ![1, 0, -1]) (by decide) h01 h13 h34 h40 ?_ ?_ ?_ ?_ hN
    all_goals refine F.turn _ _ _ _ ?_
    all_goals simp
    all_goals linarith only [v12]
  have R2v : 0 ≤ ⟪comb3 w ![0, e01, e02 - 1], comb3 w ![-(1 - e10), 0, e12]⟫ := by
    have tl : 0 < -(1 - e10) * l0 + 2 * e12 * l2 := by
      have h1 : (1 - e10) * l0 ≤ (1 - e10) * l2 := mul_le_mul_of_nonneg_left (by linarith) h10'.le
      have h2 : 0 < (e12 + (e10 + e12 - 1)) * l2 := mul_pos (by linarith) l2p
      linarith only [h1, h2]
    have ta : -(1 - e10) * a0 + 2 * e12 * a2 = (1 - e10) * a0 := by linear_combination 2 * e12a2
    obtain ⟨s01, -, -, -, s24, s40, -, -⟩ := H.sides hD (comb3 w ![0, e01, e02 - 1]) (comb3 w ![-(1 - e10), 0, 2 * e12])
    obtain ⟨s12, -, -, -⟩ := H.sides' hD (comb3 w ![0, e01, e02 - 1]) (comb3 w ![-(1 - e10), 0, 2 * e12])
    have h01 : Side x (comb3 w ![0, e01, e02 - 1]) (comb3 w ![-(1 - e10), 0, 2 * e12]) 0 1 := by
      refine s01 (vis ?_) (hid ?_)
      · rw [(fv _).2.2]; simp; exact div_neg_of_neg_of_pos (by linarith) c2p
      · rw [(tv _).2.2]; simp; linarith
    have h12 : Side x (comb3 w ![0, e01, e02 - 1]) (comb3 w ![-(1 - e10), 0, 2 * e12]) 1 2 := by
      refine s12 (.inr ⟨?_, ?_⟩) (hid ?_)
      · rw [(fv _).1]; simp
      · rw [(fv _).1]; simp; exact div_neg_of_neg_of_pos (by linarith) c0p
      · rw [(tv _).1]; simp; exact mul_pos c0p (mul_pos hK (by linarith))
    have h24 : Side x (comb3 w ![0, e01, e02 - 1]) (comb3 w ![-(1 - e10), 0, 2 * e12]) 2 4 := by
      refine s24 (.inr ⟨?_, ?_⟩) (hid ?_)
      · rw [gv, hl0, hl1, hl2]; simp; linarith
      · rw [gv, hl0, hl1, hl2]; simp; linarith only [tl]
      · rw [(fv _).2.1]; simp; exact div_pos p01 c1p
    have h40 : Side x (comb3 w ![0, e01, e02 - 1]) (comb3 w ![-(1 - e10), 0, 2 * e12]) 4 0 := by
      refine s40 ?_ (hid ?_)
      · rcases aX.eq_or_lt with h | h
        · refine .inr ⟨?_, ?_⟩
          · rw [gv, ha0, ha1, ha2]; simp; linarith
          · rw [gv, ha0, ha1, ha2]; simp; linarith only [ta, mul_pos h10' a0p]
        · refine vis ?_
          rw [gv, ha0, ha1, ha2]; simp; linarith
      · rw [(fv _).2.1]; simp; exact div_pos p01 c1p
    refine row4 (v := comb3 w ![-(1 - e10), 0, 2 * e12]) (by decide) h01 h12 h24 h40 ?_ ?_ ?_ ?_ hN
    all_goals refine F.turn _ _ _ _ ?_
    all_goals simp
    all_goals linarith only [h10, d1]
  have R2 : ∀ y : Fin 3 → ℝ, 0 ≤ det3 (x 1 - x 0) (x 2 - x 1) (comb3 w y) → 0 ≤ det3 (x 2 - x 1) (x 4 - x 2) (comb3 w y) →
      0 ≤ det3 (x 4 - x 2) (x 0 - x 4) (comb3 w y) → 0 ≤ det3 (x 0 - x 4) (x 1 - x 0) (comb3 w y) → 0 ≤ ⟪comb3 w ![0, 1, 0], comb3 w y⟫ := by
    intro y y1 y2 y3 y4
    obtain ⟨s01, -, -, -, s24, s40, -, -⟩ := H.sides hD (comb3 w ![0, 1, 0]) (comb3 w ![-1, 0, -1])
    obtain ⟨s12, -, -, -⟩ := H.sides' hD (comb3 w ![0, 1, 0]) (comb3 w ![-1, 0, -1])
    have h01 : Side x (comb3 w ![0, 1, 0]) (comb3 w ![-1, 0, -1]) 0 1 := by
      refine s01 (.inr ⟨?_, ?_⟩) (hid ?_)
      · rw [(fv _).2.2]; simp
      · rw [(fv _).2.2]; simp [neg_div, c2p]
      · rw [(tv _).2.2]; simp; positivity
    have h12 : Side x (comb3 w ![0, 1, 0]) (comb3 w ![-1, 0, -1]) 1 2 := by
      refine s12 (.inr ⟨?_, ?_⟩) (hid ?_)
      · rw [(fv _).1]; simp
      · rw [(fv _).1]; simp [neg_div, c0p]
      · rw [(tv _).1]; simp; positivity
    have h24 : Side x (comb3 w ![0, 1, 0]) (comb3 w ![-1, 0, -1]) 2 4 := by
      refine s24 (vis ?_) (hid ?_)
      · rw [gv, hl0, hl1, hl2]; simp; exact l1p
      · rw [(fv _).2.1]; simp [c1p]
    have h40 : Side x (comb3 w ![0, 1, 0]) (comb3 w ![-1, 0, -1]) 4 0 := by
      refine s40 (vis ?_) (hid ?_)
      · rw [gv, ha0, ha1, ha2]; simp; exact a1p
      · rw [(fv _).2.1]; simp [c1p]
    exact row4 (v := comb3 w ![-1, 0, -1]) (by decide) h01 h12 h24 h40 y1 y2 y3 y4 hN
  have R3 : ∀ y : Fin 3 → ℝ, 0 ≤ det3 (x 5 - x 0) (x 3 - x 5) (comb3 w y) → 0 ≤ det3 (x 3 - x 5) (x 2 - x 3) (comb3 w y) →
      0 ≤ det3 (x 2 - x 3) (x 0 - x 2) (comb3 w y) → 0 ≤ det3 (x 0 - x 2) (x 5 - x 0) (comb3 w y) → 0 ≤ ⟪comb3 w ![0, -s, 1], comb3 w y⟫ := by
    intro y y1 y2 y3 y4
    obtain ⟨-, -, s32, s20, -, -, -, -⟩ := H.sides hD (comb3 w ![0, -s, 1]) (comb3 w ![e20, -1, 0])
    obtain ⟨-, -, s05, -⟩ := H.sides' hD (comb3 w ![0, -s, 1]) (comb3 w ![e20, -1, 0])
    obtain ⟨-, s53⟩ := H.sides_top hD hm nm (comb3 w ![0, -s, 1]) (comb3 w ![e20, -1, 0])
    have h05 : Side x (comb3 w ![0, -s, 1]) (comb3 w ![e20, -1, 0]) 0 5 := by
      refine s05 (vis ?_) (hid ?_)
      · rw [gv, ha0, ha1, ha2]; simp; linarith
      · rw [(fv _).2.2]; simp [c2p]
    have h53 : Side x (comb3 w ![0, -s, 1]) (comb3 w ![e20, -1, 0]) 5 3 := by
      refine s53 (vis ?_) ?_
      · rw [gv, hm0, hm1, hm2]; simp; linarith
      · rcases bu.eq_or_lt with h | h
        · refine .inr ⟨?_, ?_⟩
          · rw [gv, hb0, hb1, hb2]; simp; linarith
          · rw [gv, hb0, hb1, hb2]; simp; nlinarith [mul_pos p21 b1p]
        · refine hid ?_
          rw [gv, hb0, hb1, hb2]; simp; linarith
    have h32 : Side x (comb3 w ![0, -s, 1]) (comb3 w ![e20, -1, 0]) 3 2 := by
      refine s32 (vis ?_) (.inr ⟨?_, ?_⟩)
      · rw [gv, hl0, hl1, hl2]; simp; linarith
      · rw [(fv _).1]; simp
      · rw [(fv _).1]; simp; exact div_pos p20 c0p
    have h20' : Side x (comb3 w ![0, -s, 1]) (comb3 w ![e20, -1, 0]) 2 0 := by
      refine s20 ?_ (hid ?_)
      · rcases s0.eq_or_lt with h | h
        · refine .inr ⟨?_, ?_⟩
          · rw [(fv _).2.1]; simp [← h]
          · rw [(fv _).2.1]; simp [neg_div, c1p]
        · refine vis ?_
          rw [(fv _).2.1]; simp [neg_div]; exact div_pos h c1p
      · rw [(tv _).2.1]; simp; simp at r1u; linarith
    exact row4 (v := comb3 w ![e20, -1, 0]) (by decide) h05 h53 h32 h20' y1 y2 y3 y4 hN
  have h20'' : 0 < 1 - e20 := by linarith
  have hd2 : 0 < e20 + e21 - 1 := by linarith
  have hd1 : 0 < e10 + e12 - 1 := by linarith
  have usq : 0 < ⟪comb3 w ![0, -s, 1], comb3 w ![0, -s, 1]⟫ := by
    refine real_inner_self_pos.2 fun h => ?_
    have := (fv ![0, -s, 1]).2.2
    rw [h, inner_zero_right] at this
    simp [c2p.ne'] at this
  have vsq : 0 < ⟪comb3 w ![0, e01, e02 - 1], comb3 w ![0, e01, e02 - 1]⟫ := by
    refine real_inner_self_pos.2 fun h => ?_
    have := (fv ![0, e01, e02 - 1]).2.1
    rw [h, inner_zero_right] at this
    simp [c1p.ne', p01.ne'] at this
  obtain ⟨M, hM⟩ : ∃ M, M = e01 - (1 - e02) * s := ⟨_, rfl⟩
  have Mp : 0 < M := hM ▸ sm
  rcases le_or_gt (e21 * (1 - e02)) (e01 * (1 - e20)) with VP | VP
  · have A := R3 ![1 - e20, -e21, 0] (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1]) (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1])
      (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1]) (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1])
    have B := R3 ![0, e01, e02 - 1] (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1]) (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1])
      (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1]) (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1])
    have C := R2 ![-1, 1, 0] (by refine F.turn _ _ _ _ ?_; simp) (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1])
      (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1]) (by refine F.turn _ _ _ _ ?_; simp)
    exact sum_upper w hM Mp h02' h20'' hd2 usq R1 C A B
  · have B := R3 ![0, -e01, 1 - e02] (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1]) (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1])
      (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1]) (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1])
    rcases (show 0 ≤ 1 - e10 - s * e12 by linarith).eq_or_lt with k | k
    · -- the tie `B = sigma`
      have thr : (e20 + e21) * (1 - e02) < e01 := tie.resolve_left fun h => by
        rcases se' with z | z
        · rw [z, zero_mul] at k; linarith
        · have e : e12 * (1 - e01) = e02 * (1 - e10) := by linear_combination -e12 * z + e02 * k
          linarith
      have se2 : s * e02 = 1 - e01 := se'.resolve_left fun z => by
        rw [z, zero_mul] at k; linarith
      have k0 : 0 ≤ e20 + e21 - e01 - e02 * s := by linarith only [se2, d2, mul_comm s e02]
      have A := R3 ![e20, e21 - e01, -e02] (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1]) (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1])
        (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1]) (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1])
      have C := R2 ![-1, 1, 0] (by refine F.turn _ _ _ _ ?_; simp) (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1])
        (by refine F.turn _ _ _ _ ?_; simp; linarith only [VP, v12, hd1]) (by refine F.turn _ _ _ _ ?_; simp)
      exact sum_lower w hM Mp h02' p20 thr k0 usq R1 C A B
    · obtain ⟨N, hN'⟩ : ∃ N, N = e01 * e12 - (1 - e10) * (1 - e02) := ⟨_, rfl⟩
      have Np : 0 < N := by
        have h1 : (1 - e10) * (1 - e02) < e12 * (1 - e02) := mul_lt_mul_of_pos_right (by linarith) h02'
        have h2 : e12 * (1 - e02) < e12 * e01 := mul_lt_mul_of_pos_left (by linarith) p12
        rw [hN']; linarith only [h1, h2]
      exact sum_three w hM hN' Mp Np h10'.le k vsq R1 R2v B

/-- **Three or four rows that add up to minus a square.** Let `e i j = coef q c i j` and `s = max 0 ((1 - e 0 1) / e 0 2)`. The faces are as usual (`Shape`, and the face
`A 0, A 1, A 2` given by `h`), and the sum of the `c l` is smaller than `1`. Suppose:
* `e 0 2 < 1` and `e 1 0 < 1`;
* `1 < q 0 1` (this is automatic if `1 ≤ e 0 1`) and `1 < q 0 2`;
* two polynomial inequalities for the entries, and one of them strict or `(e 2 0 + e 2 1) * (1 - e 0 2) < e 0 1`.

Then the solid is locally Rupert, for all lengths and angles. No sign of the numbers `n i l` is assumed, and the other entries may be large. -/
theorem isLocallyRupert_of_largeEntry {p : Fin 3 → ℝ³} {q b : Fin 3 → Fin 3 → ℝ} {c h : Fin 3 → ℝ} (hp : LinearIndependent ℝ p) (S : Shape q b c)
    (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hc : ∑ m, c m < 1) {e01 e02 e10 e12 e20 e21 s : ℝ} (E01 : SixVertices.coef q c 0 1 = e01) (E02 : SixVertices.coef q c 0 2 = e02)
    (E10 : SixVertices.coef q c 1 0 = e10) (E12 : SixVertices.coef q c 1 2 = e12) (E20 : SixVertices.coef q c 2 0 = e20) (E21 : SixVertices.coef q c 2 1 = e21) (Es : max 0 ((1 - e01) / e02) = s)
    (h02 : e02 < 1) (h10 : e10 < 1) (q01 : 1 < q 0 1) (q02 : 1 < q 0 2)
    (n2 : (1 - e10) * (1 - e02) * e21 ≤ (1 - e20) * e01 * e12) (v12 : e12 * (1 - e01) ≤ e02 * (1 - e10))
    (tie : e12 * (1 - e01) < e02 * (1 - e10) ∨ (e20 + e21) * (1 - e02) < e01) :
    IsLocallyRupert (tipAndTwoTriangles p q) := by
  refine of_det_pos (fun p => LinearIndependent ℝ p) (fun p hp => ?_) (fun p hp hD => ?_) hp hp
  · have : (fun i => -p i) = (fun _ : Fin 3 => (-1 : ℝˣ)) • p := by
      funext i; simp [Pi.smul_apply', Units.smul_def]
    rw [this]; exact hp.units_smul _
  by_contra hN
  rw [← image_pts] at hN
  obtain ⟨t, f, g, m, M⟩ := exists_model (p := p) S hh hD
  obtain ⟨H, -, hDx, hm, nm, -, ⟨f0, f1, f2⟩, -⟩ := M
  have x0 : pts p q 0 - pts p q 6 = p 0 := sub_zero _
  have x1 : pts p q 1 - pts p q 6 = p 1 := sub_zero _
  have x2 : pts p q 2 - pts p q 6 = p 2 := sub_zero _
  obtain ⟨R0, hR0⟩ : ∃ R, R = q 0 0 + q 0 1 + q 0 2 - 1 := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ R, R = q 1 0 + q 1 1 + q 1 2 - 1 := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R, R = q 2 0 + q 2 1 + q 2 2 - 1 := ⟨_, rfl⟩
  have Rq : ∀ l, ∑ j, q l j - 1 = ![R0, R1, R2] l := fun l => by
    fin_cases l <;> simp [Fin.sum_univ_three, hR0, hR1, hR2]
  have Rp : ∀ l, 0 < ![R0, R1, R2] l := fun l => Rq l ▸ LargeCoordinates.Shape.R_pos S l
  have r0 : 0 < R0 := Rp 0
  have r1 : 0 < R1 := Rp 1
  have r2 : 0 < R2 := Rp 2
  have dg : ∀ l, c l * ![R0, R1, R2] l = q l l := fun l => Rq l ▸ S.diag l
  have d00 : c 0 * R0 = q 0 0 := dg 0
  have d11 : c 1 * R1 = q 1 1 := dg 1
  have d22 : c 2 * R2 = q 2 2 := dg 2
  have off : ∀ i l, i ≠ l → c i * ![R0, R1, R2] l < q l i := fun i l hil => Rq l ▸ S.off i l hil
  have o10 : c 1 * R0 < q 0 1 := off 1 0 (by decide)
  have o20 : c 2 * R0 < q 0 2 := off 2 0 (by decide)
  have o01 : c 0 * R1 < q 1 0 := off 0 1 (by decide)
  have o21 : c 2 * R1 < q 1 2 := off 2 1 (by decide)
  have o02 : c 0 * R2 < q 2 0 := off 0 2 (by decide)
  have o12 : c 1 * R2 < q 2 1 := off 1 2 (by decide)
  have ee : ∀ i j, SixVertices.coef q c i j = q i j - c j * ![R0, R1, R2] i := fun i j => by rw [SixVertices.coef, Rq]
  have q01e : q 0 1 = e01 + c 1 * R0 := by rw [← E01, ee]; simp
  have q02e : q 0 2 = e02 + c 2 * R0 := by rw [← E02, ee]; simp
  have q10e : q 1 0 = e10 + c 0 * R1 := by rw [← E10, ee]; simp
  have q12e : q 1 2 = e12 + c 2 * R1 := by rw [← E12, ee]; simp
  have q20e : q 2 0 = e20 + c 0 * R2 := by rw [← E20, ee]; simp
  have q21e : q 2 1 = e21 + c 1 * R2 := by rw [← E21, ee]; simp
  have c0p := S.c_pos 0
  have c1p := S.c_pos 1
  have c2p := S.c_pos 2
  rw [Fin.sum_univ_three] at hc
  obtain ⟨K, hK⟩ : ∃ K, K = (1 - (c 0 + c 1 + c 2))⁻¹ := ⟨_, rfl⟩
  have Kp : 0 < K := hK ▸ inv_pos.2 (by linarith)
  have Kc : K * (1 - (c 0 + c 1 + c 2)) = 1 := by rw [hK]; exact inv_mul_cancel₀ (by linarith)
  have s0e : e01 + e02 = 1 + (1 - (c 0 + c 1 + c 2)) * R0 := by linear_combination -q01e - q02e - hR0 + d00
  have s1e : e10 + e12 = 1 + (1 - (c 0 + c 1 + c 2)) * R1 := by linear_combination -q10e - q12e - hR1 + d11
  have s2e : e20 + e21 = 1 + (1 - (c 0 + c 1 + c 2)) * R2 := by linear_combination -q20e - q21e - hR2 + d22
  have dp : ∀ R : ℝ, 0 < R → 0 < (1 - (c 0 + c 1 + c 2)) * R := fun R hR => mul_pos (by linarith) hR
  have p01 : 0 < e01 := by linarith
  have p02 : 0 < e02 := by linarith
  have p10 : 0 < e10 := by linarith
  have p12 : 0 < e12 := by linarith
  have p20 : 0 < e20 := by linarith
  have p21 : 0 < e21 := by linarith
  have d0 : 1 < e01 + e02 := by linarith [dp R0 r0]
  have d1 : 1 < e10 + e12 := by linarith [dp R1 r1]
  have d2 : 1 < e20 + e21 := by linarith [dp R2 r2]
  -- the number `s`
  have s0 : 0 ≤ s := Es ▸ le_max_left _ _
  have se : 1 - e01 ≤ s * e02 := (div_le_iff₀ p02).1 (Es ▸ le_max_right _ _)
  have se' : s = 0 ∨ s * e02 = 1 - e01 := by
    rcases le_total ((1 - e01) / e02) 0 with k | k
    · exact .inl (Es ▸ max_eq_left k)
    · right; rw [← Es, max_eq_right k]; exact div_mul_cancel₀ _ p02.ne'
  have s1 : s < 1 := by
    rw [← Es]; exact max_lt one_pos ((div_lt_one p02).2 (by linarith))
  have sm : 0 < e01 - (1 - e02) * s := by
    rcases se' with k | k
    · rw [k, mul_zero, sub_zero]; exact p01
    · linarith [show (1 - e02) * s = s - s * e02 by ring]
  have t01 : s * (1 - c 0 - c 2) < c 1 := by
    rcases se' with k | k
    · rw [k, zero_mul]; exact c1p
    · have e : e02 * (c 1 - s * (1 - c 0 - c 2)) = (1 - (c 0 + c 1 + c 2)) * (q 0 1 - 1) := by
        linear_combination (-(1 - c 0 - c 2)) * k + c 1 * s0e - (1 - (c 0 + c 1 + c 2)) * q01e
      have := pos_of_mul_pos_right (e ▸ dp _ (sub_pos.2 q01)) p02.le
      linarith
  have t02 : 0 < e02 - 1 + c 2 * (K * (e01 + e02 - 1)) := by
    have e : c 2 * (K * (e01 + e02 - 1)) = c 2 * R0 := by linear_combination c 2 * K * s0e + c 2 * R0 * Kc
    linarith
  -- the basis `w`
  obtain ⟨z, hz'⟩ : ∃ z, z = c 0 • p 0 + c 1 • p 1 + c 2 • p 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℝ³, w = fun l => p l + K • z := ⟨_, rfl⟩
  have key : ∀ a : Fin 3 → ℝ, comb3 w a = a 0 • p 0 + a 1 • p 1 + a 2 • p 2 + (K * (a 0 + a 1 + a 2)) • z := fun a => by
    simp only [comb3, hw]; module
  have F : Frame (fun i => if i = 6 then -(K • z) + comb3 w ![c 0, c 1, c 2] else pts p q i) w (-(K • z))
      ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, e01, e02], ![e10, 0, e12], ![e20, e21, 0], ![c 0, c 1, c 2]] := by
    refine ⟨fun l => ?_, ?_⟩
    swap
    · have e : det3 (w 0) (w 1) (w 2) = (1 + K * (c 0 + c 1 + c 2)) * det3 (p 0) (p 1) (p 2) := by
        simp only [hw, hz', det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e, show 1 + K * (c 0 + c 1 + c 2) = K by linear_combination -Kc]
      exact mul_pos Kp hD
    fin_cases l <;> simp [pts, key, Fin.sum_univ_three, hz']
    · match_scalars <;> ring
    · match_scalars <;> ring
    · match_scalars <;> ring
    · rw [q02e, q01e, ← d00]
      match_scalars
      · linear_combination (-(c 0 * K)) * s0e - c 0 * R0 * Kc
      · linear_combination (-(c 1 * K)) * s0e - c 1 * R0 * Kc
      · linear_combination (-(c 2 * K)) * s0e - c 2 * R0 * Kc
    · rw [q10e, q12e, ← d11]
      match_scalars
      · linear_combination (-(c 0 * K)) * s1e - c 0 * R1 * Kc
      · linear_combination (-(c 1 * K)) * s1e - c 1 * R1 * Kc
      · linear_combination (-(c 2 * K)) * s1e - c 2 * R1 * Kc
    · rw [q20e, q21e, ← d22]
      match_scalars
      · linear_combination (-(c 0 * K)) * s2e - c 0 * R2 * Kc
      · linear_combination (-(c 1 * K)) * s2e - c 1 * R2 * Kc
      · linear_combination (-(c 2 * K)) * s2e - c 2 * R2 * Kc
  have x6 : (fun i => if i = 6 then -(K • z) + comb3 w ![c 0, c 1, c 2] else pts p q i) = pts p q := by
    funext i
    split
    · rename_i k
      subst k
      rw [key, show pts p q 6 = 0 from rfl]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [← hz']
      match_scalars
      linear_combination -Kc
    · rfl
  rw [x6] at F
  -- the values of the normals
  have val : ∀ (N : ℝ³) (a : Fin 3 → ℝ) (n0 n1 n2 : ℝ), ⟪N, p 0⟫ = n0 → ⟪N, p 1⟫ = n1 → ⟪N, p 2⟫ = n2 →
      ⟪N, comb3 w a⟫ = a 0 * n0 + a 1 * n1 + a 2 * n2 + K * (a 0 + a 1 + a 2) * (c 0 * n0 + c 1 * n1 + c 2 * n2) := by
    intro N a n0 n1 n2 h0 h1 h2
    rw [key, inner_add_right, comb, real_inner_smul_right, hz', comb, h0, h1, h2]
  have zero : ∀ (N : ℝ³) (s : Finset (Fin 7)), IsOuterNormal (pts p q) s N → ∀ j ∈ s, (6 : Fin 7) ∈ s → ⟪N, pts p q j - pts p q 6⟫ = 0 :=
    fun N s hN j hj h6 => inner_eq hN h6 hj
  have tv : ∀ a : Fin 3 → ℝ, ⟪t 0, comb3 w a⟫ = -(a 0 + c 0 * (K * (a 0 + a 1 + a 2))) ∧ ⟪t 1, comb3 w a⟫ = -(a 1 + c 1 * (K * (a 0 + a 1 + a 2)))
      ∧ ⟪t 2, comb3 w a⟫ = -(a 2 + c 2 * (K * (a 0 + a 1 + a 2))) := by
    intro a
    refine ⟨?_, ?_, ?_⟩
    · rw [val (t 0) a (-1) 0 0 (x0 ▸ H.nt0) (x1 ▸ zero _ _ H.t0 1 (by decide) (by decide)) (x2 ▸ zero _ _ H.t0 2 (by decide) (by decide))]; ring
    · rw [val (t 1) a 0 (-1) 0 (x0 ▸ zero _ _ H.t1 0 (by decide) (by decide)) (x1 ▸ H.nt1) (x2 ▸ zero _ _ H.t1 2 (by decide) (by decide))]; ring
    · rw [val (t 2) a 0 0 (-1) (x0 ▸ zero _ _ H.t2 0 (by decide) (by decide)) (x1 ▸ zero _ _ H.t2 1 (by decide) (by decide)) (x2 ▸ H.nt2)]; ring
  have fv : ∀ a : Fin 3 → ℝ, ⟪f 0, comb3 w a⟫ = -(a 0 / c 0) ∧ ⟪f 1, comb3 w a⟫ = -(a 1 / c 1) ∧ ⟪f 2, comb3 w a⟫ = -(a 2 / c 2) := by
    intro a
    have w0 : ⟪f 0, p 2⟫ = 1 := x2 ▸ (same H.f0 (i := 1) (j := 2) (by decide) (by decide)).trans H.nf0
    have w1 : ⟪f 1, p 0⟫ = 1 := x0 ▸ (same H.f1 (i := 2) (j := 0) (by decide) (by decide)).trans H.nf1
    have w2 : ⟪f 2, p 1⟫ = 1 := x1 ▸ (same H.f2 (i := 0) (j := 1) (by decide) (by decide)).trans H.nf2
    rw [x0] at f0; rw [x1] at f1; rw [x2] at f2
    refine ⟨?_, ?_, ?_⟩
    · rw [val (f 0) a _ 1 1 f0 (x1 ▸ H.nf0) w0]
      field_simp
      linear_combination (-(c 0 * (a 0 + a 1 + a 2))) * Kc
    · rw [val (f 1) a 1 _ 1 w1 f1 (x2 ▸ H.nf1)]
      field_simp
      linear_combination (-(c 1 * (a 0 + a 1 + a 2))) * Kc
    · rw [val (f 2) a 1 1 _ (x0 ▸ H.nf2) w2 f2]
      field_simp
      linear_combination (-(c 2 * (a 0 + a 1 + a 2))) * Kc
  exact of_frame F H hDx hm nm p01 p02 p10 p12 p20 p21 d0 d1 d2 c0p c1p c2p Kp Kc tv fv h02 h10 t01 t02 s0 sm se se' n2 v12 tie hN

/-! ## Every numbering -/

theorem _root_.MinimalityExtra.locallyRupertByRowsThatAddUpToMinusASquare : LocallyRupertByRowsThatAddUpToMinusASquare := by
  intro p q b c H hp S hh hc i j k hij hjk hik e h02 h10 q01 q02 v12 n2 tie
  obtain ⟨π, rfl, rfl, rfl⟩ := exists_perm hij hjk hik
  have E : ∀ l m : Fin 3, SixVertices.coef (fun a b => q (π a) (π b)) (c ∘ π) l m = e (π l) (π m) := fun l m => by
    change q (π l) (π m) - c (π m) * (∑ n, q (π l) (π n) - 1) = _
    rw [Equiv.sum_comp π fun n => q (π l) n]
  rw [← points_perm p q π]
  refine isLocallyRupert_of_largeEntry (h := H ∘ π) (hp.comp π π.injective) (Shape.perm (shape_of S) π) (fun l => ⟨(hh (π l)).1, ?_⟩) ?_
    (E 0 1) (E 0 2) (E 1 0) (E 1 2) (E 2 0) (E 2 1) rfl h02 h10 q01 q02 n2 v12 tie
  · exact (Equiv.sum_comp π fun m => H m * q (π l) m).trans (hh (π l)).2
  · exact (Equiv.sum_comp π c).trans_lt hc

theorem _root_.MinimalityExtra.locallyRupertForOneCoordinateAtLeastOneByRowsThatAddUpToMinusASquare :
    LocallyRupertForOneCoordinateAtLeastOneByRowsThatAddUpToMinusASquare := by
  intro p q b c H hp S hh hc i j k hij hjk hik e h01 h02 h10 q02 n2
  have S' := shape_of S
  have pos : ∀ l m : Fin 3, l ≠ m → 0 < e l m := fun l m h => by
    have h' : c m * (∑ n, q l n - 1) < q l m := S'.off m l h.symm
    exact sub_pos.2 h'
  have q01 : 1 < q i j := by
    have hR : 0 < ∑ n, q i n - 1 := LargeCoordinates.Shape.R_pos S' i
    have e1 : e i j = q i j - c j * (∑ n, q i n - 1) := rfl
    have := mul_pos (S'.c_pos j) hR
    linarith
  have v : e j k * (1 - e i j) < e i k * (1 - e j i) :=
    (mul_nonpos_of_nonneg_of_nonpos (pos j k hjk).le (by linarith)).trans_lt (mul_pos (pos i k hik) (by linarith))
  exact locallyRupertByRowsThatAddUpToMinusASquare p q b c H hp S hh hc i j k hij hjk hik h02 h10 q01 q02 v.le n2 (.inl v)

/-! ## Three examples -/

private theorem example_shape {q b : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} (pos : ∀ i j, 0 < q i j) (c_pos : ∀ i, 0 < c i)
    (diag : ∀ i, c i * (q i 0 + q i 1 + q i 2 - 1) = q i i) (off : ∀ i l, i ≠ l → c i * (q l 0 + q l 1 + q l 2 - 1) < q l i) (one : ∀ i, b i i = 1)
    (face : ∀ i l, i ≠ l → b i l < 1 ∧ b i 0 * q l 0 + b i 1 * q l 1 + b i 2 * q l 2 = 1) (below : ∀ i, b i 0 * q i 0 + b i 1 * q i 1 + b i 2 * q i 2 < 1) :
    Shape q b c :=
  ⟨pos, c_pos, by simpa only [Fin.sum_univ_three] using diag, by simpa only [Fin.sum_univ_three] using off, one, by simpa only [Fin.sum_univ_three] using face,
    by simpa only [Fin.sum_univ_three] using below⟩

/-- The hypotheses can be satisfied with `e 0 1 = 1`. -/
example (p : Fin 3 → ℝ³) (hp : LinearIndependent ℝ p) : IsLocallyRupert (tipAndTwoTriangles p ![![1, 3, 2], ![6/5, 6/5, 8/5], ![11/10, 3/5, 3/10]]) := by
  have S : Shape ![![1, 3, 2], ![6/5, 6/5, 8/5], ![11/10, 3/5, 3/10]] ![![1, -1/6, 0], ![14/19, 1, -26/19], ![-1/4, -1/4, 1]] ![1/5, 2/5, 3/10] := by
    refine example_shape (fun i j => ?_) (fun i => ?_) (fun i => ?_) (fun i l h => ?_) (fun i => ?_) (fun i l h => ?_) (fun i => ?_)
    all_goals fin_cases i <;> try fin_cases j
    all_goals try fin_cases l
    all_goals first | exact absurd rfl h | norm_num
  refine isLocallyRupert_of_largeEntry (h := ![7/8, 1/8, -1/8]) (e01 := 1) (e02 := 1/2) (e10 := 3/5) (e12 := 7/10) (e20 := 9/10) (e21 := 1/5) (s := 0) hp S
    (fun i => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · fin_cases i <;> norm_num [Fin.sum_univ_three]
  all_goals norm_num [SixVertices.coef, Fin.sum_univ_three]

/-- The hypotheses can be satisfied with `e 0 1 < 1`. -/
example (p : Fin 3 → ℝ³) (hp : LinearIndependent ℝ p) : IsLocallyRupert (tipAndTwoTriangles p ![![3/2, 29/10, 8/5], ![3/2, 4/5, 7/10], ![3/2, 19/10, 3/5]]) := by
  have S : Shape ![![3/2, 29/10, 8/5], ![3/2, 4/5, 7/10], ![3/2, 19/10, 3/5]] ![![1, -1/17, -11/17], ![-1/5, 1, -1], ![3/7, -3/7, 1]] ![3/10, 2/5, 1/5] := by
    refine example_shape (fun i j => ?_) (fun i => ?_) (fun i => ?_) (fun i l h => ?_) (fun i => ?_) (fun i l h => ?_) (fun i => ?_)
    all_goals fin_cases i <;> try fin_cases j
    all_goals try fin_cases l
    all_goals first | exact absurd rfl h | norm_num
  refine isLocallyRupert_of_largeEntry (h := ![2/3, 0, 0]) (e01 := 9/10) (e02 := 3/5) (e10 := 9/10) (e12 := 3/10) (e20 := 3/5) (e21 := 7/10) (s := 1/6) hp S
    (fun i => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · fin_cases i <;> norm_num [Fin.sum_univ_three]
  all_goals norm_num [SixVertices.coef, Fin.sum_univ_three]

/-- The hypotheses can be satisfied with `A < F`, where `(e 2 0 + e 2 1) * (1 - e 0 2) < e 0 1` fails. -/
example (p : Fin 3 → ℝ³) (hp : LinearIndependent ℝ p) : IsLocallyRupert (tipAndTwoTriangles p ![![1, 21/10, 19/10], ![23/10, 14/5, 39/10], ![33/10, 11/2, 21/5]]) := by
  have S : Shape ![![1, 21/10, 19/10], ![23/10, 14/5, 39/10], ![33/10, 11/2, 21/5]] ![![1, -117/323, -71/969], ![-131/69, 1, 29/69], ![-51/29, 83/203, 1]] ![1/4, 7/20, 7/20] := by
    refine example_shape (fun i j => ?_) (fun i => ?_) (fun i => ?_) (fun i l h => ?_) (fun i => ?_) (fun i l h => ?_) (fun i => ?_)
    all_goals fin_cases i <;> try fin_cases j
    all_goals try fin_cases l
    all_goals first | exact absurd rfl h | norm_num
  refine isLocallyRupert_of_largeEntry (h := ![-519/353, 161/353, 281/353]) (e01 := 7/10) (e02 := 1/2) (e10 := 3/10) (e12 := 11/10) (e20 := 3/10) (e21 := 13/10) (s := 3/5) hp S
    (fun i => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · fin_cases i <;> norm_num [Fin.sum_univ_three]
  all_goals norm_num [SixVertices.coef, Fin.sum_univ_three]

end MinimalityExtra.LargeEntryRowsToMinusASquare
