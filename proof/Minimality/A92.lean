module

public import Minimality.A90

@[expose] public section

set_option autoImplicit false

/-!
# A92: the wall with `V <= U`, `s, t < 1`, `a > 1` closes (Astra A89 sec. 1-2a)  -- SKELETON

Part 1 (this file, filled): row combinators for the rim `0-5-2-6-4` with up set `{3,6,7,8}` in lex form.
Part 2: scalar regime `V <= U`; Part 3: depth gaps (9); Part 4: assembly.
-/

namespace Minimality.A92

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83
open Minimality.WallEdges (chi dlt lam F4 F5 L4 L5 K4 mm hh)

variable {x : Fin 7 → ℝ³}

def rimC : ZMod 5 → Fin 7 := ![0, 5, 2, 6, 4]
private theorem rimC_inj : Function.Injective rimC := by decide

/-- up facets `{3,6,7,8}` -/
def patC : Fin 9 → Bool := fun t => decide (t = 3 ∨ t = 6 ∨ t = 7 ∨ t = 8)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
private theorem rimC_ok : S0xCycOK s0x_S24 rimC patC := by
  unfold S0xCycOK; decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
private theorem rowsC1 : ∀ i j : ZMod 5, i ≠ 4 → (j = i ∨ j = i + 1) → j ≠ 3 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨
      (i = 3 ∧ j = 4) := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
private theorem rowsC2 : ∀ i j : ZMod 5, i ≠ 2 → (j = i ∨ j = i + 1) → j ≠ 4 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 3) ∨
      (i = 4 ∧ j = 0) := by decide

private theorem rc0 : rimC 0 = 0 := by decide
private theorem rc1 : rimC 1 = 5 := by decide
private theorem rc2 : rimC 2 = 2 := by decide
private theorem rc3 : rimC 3 = 6 := by decide
private theorem rc4 : rimC 4 = 4 := by decide
private theorem rs0 : rimC (0 + 1) = 5 := by decide
private theorem rs1 : rimC (1 + 1) = 2 := by decide
private theorem rs2 : rimC (2 + 1) = 6 := by decide
private theorem rs3 : rimC (3 + 1) = 4 := by decide
private theorem rs4 : rimC (4 + 1) = 0 := by decide

private theorem lex_cong {a b c a' b' c' : ℝ} (h : LexPos3 a b c) (ha : a = a') (hb : b = b') (hc : c = c') :
    LexPos3 a' b' c' := by subst ha hb hc; exact h

/-- Rim `0-5-2-6-4`, base `04` (edge 4->0), corner `6`; lex view `(b, d1, d2)`.
Depth rows `z6 > z0, z5, z2` and `z4 > z6`; determinant rows over base `04`. -/
theorem splitC1 (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³) (sg : ℝ)
    (hfac : ∀ t : Fin 9,
      LexPos3 (if patC t then ⟪F.N t, b⟫ else -⟪F.N t, b⟫)
              (if patC t then ⟪F.N t, d1⟫ else -⟪F.N t, d1⟫)
              (if patC t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫))
    (z0 : LexPos3 ⟪x 6 - x 0, b⟫ ⟪x 6 - x 0, d1⟫ ⟪x 6 - x 0, d2⟫)
    (z5 : LexPos3 ⟪x 6 - x 5, b⟫ ⟪x 6 - x 5, d1⟫ ⟪x 6 - x 5, d2⟫)
    (z2 : LexPos3 ⟪x 6 - x 2, b⟫ ⟪x 6 - x 2, d1⟫ ⟪x 6 - x 2, d2⟫)
    (z4 : LexPos3 ⟪x 4 - x 6, b⟫ ⟪x 4 - x 6, d1⟫ ⟪x 4 - x 6, d2⟫)
    (g0 : LexPos3 (-(sg * det3 (x 5 - x 0) (x 0 - x 4) b)) (-(sg * det3 (x 5 - x 0) (x 0 - x 4) d1))
      (-(sg * det3 (x 5 - x 0) (x 0 - x 4) d2)))
    (g1 : LexPos3 (-(sg * det3 (x 2 - x 5) (x 0 - x 4) b)) (-(sg * det3 (x 2 - x 5) (x 0 - x 4) d1))
      (-(sg * det3 (x 2 - x 5) (x 0 - x 4) d2)))
    (g2 : LexPos3 (-(sg * det3 (x 6 - x 2) (x 0 - x 4) b)) (-(sg * det3 (x 6 - x 2) (x 0 - x 4) d1))
      (-(sg * det3 (x 6 - x 2) (x 0 - x 4) d2)))
    (g3 : LexPos3 (sg * det3 (x 4 - x 6) (x 0 - x 4) b) (sg * det3 (x 4 - x 6) (x 0 - x 4) d1)
      (sg * det3 (x 4 - x 6) (x 0 - x 4) d2)) : Gen.SplitAny F := by
  refine Gen.splitAny_of_lex3 F (by norm_num) rimC rimC_inj patC rimC_ok b d1 d2 hfac 4 3 (by decide)
    (by decide) sg ?_
  intro i hi j hj hjc
  rcases rowsC1 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · refine ⟨-1, lex_cong z0 ?_ ?_ ?_, lex_cong g0 ?_ ?_ ?_⟩ <;>
      simp only [rc0, rc3, rc4, rs0, rs4, inner_sub_left] <;> ring
  · refine ⟨-1, lex_cong z5 ?_ ?_ ?_, lex_cong g0 ?_ ?_ ?_⟩ <;>
      simp only [rc0, rc1, rc3, rc4, rs0, rs4, inner_sub_left] <;> ring
  · refine ⟨-1, lex_cong z5 ?_ ?_ ?_, lex_cong g1 ?_ ?_ ?_⟩ <;>
      simp only [rc1, rc3, rc4, rs1, rs4, inner_sub_left] <;> ring
  · refine ⟨-1, lex_cong z2 ?_ ?_ ?_, lex_cong g1 ?_ ?_ ?_⟩ <;>
      simp only [rc1, rc2, rc3, rc4, rs1, rs4, inner_sub_left] <;> ring
  · refine ⟨-1, lex_cong z2 ?_ ?_ ?_, lex_cong g2 ?_ ?_ ?_⟩ <;>
      simp only [rc2, rc3, rc4, rs2, rs4, inner_sub_left] <;> ring
  · refine ⟨1, lex_cong z4 ?_ ?_ ?_, lex_cong g3 ?_ ?_ ?_⟩ <;>
      simp only [rc3, rc4, rs3, rs4, inner_sub_left] <;> ring

/-- Rim `0-5-2-6-4`, base `26` (edge 2->6), corner `4`.
Depth rows `z6 > z4 > z0, z5, z2`; determinant rows over base `26`. -/
theorem splitC2 (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³) (sg : ℝ)
    (hfac : ∀ t : Fin 9,
      LexPos3 (if patC t then ⟪F.N t, b⟫ else -⟪F.N t, b⟫)
              (if patC t then ⟪F.N t, d1⟫ else -⟪F.N t, d1⟫)
              (if patC t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫))
    (z0 : LexPos3 ⟪x 4 - x 0, b⟫ ⟪x 4 - x 0, d1⟫ ⟪x 4 - x 0, d2⟫)
    (z5 : LexPos3 ⟪x 4 - x 5, b⟫ ⟪x 4 - x 5, d1⟫ ⟪x 4 - x 5, d2⟫)
    (z2 : LexPos3 ⟪x 4 - x 2, b⟫ ⟪x 4 - x 2, d1⟫ ⟪x 4 - x 2, d2⟫)
    (z6 : LexPos3 ⟪x 6 - x 4, b⟫ ⟪x 6 - x 4, d1⟫ ⟪x 6 - x 4, d2⟫)
    (g0 : LexPos3 (-(sg * det3 (x 5 - x 0) (x 6 - x 2) b)) (-(sg * det3 (x 5 - x 0) (x 6 - x 2) d1))
      (-(sg * det3 (x 5 - x 0) (x 6 - x 2) d2)))
    (g1 : LexPos3 (-(sg * det3 (x 2 - x 5) (x 6 - x 2) b)) (-(sg * det3 (x 2 - x 5) (x 6 - x 2) d1))
      (-(sg * det3 (x 2 - x 5) (x 6 - x 2) d2)))
    (g3 : LexPos3 (sg * det3 (x 4 - x 6) (x 6 - x 2) b) (sg * det3 (x 4 - x 6) (x 6 - x 2) d1)
      (sg * det3 (x 4 - x 6) (x 6 - x 2) d2))
    (g4 : LexPos3 (-(sg * det3 (x 0 - x 4) (x 6 - x 2) b)) (-(sg * det3 (x 0 - x 4) (x 6 - x 2) d1))
      (-(sg * det3 (x 0 - x 4) (x 6 - x 2) d2))) : Gen.SplitAny F := by
  refine Gen.splitAny_of_lex3 F (by norm_num) rimC rimC_inj patC rimC_ok b d1 d2 hfac 2 4 (by decide)
    (by decide) sg ?_
  intro i hi j hj hjc
  rcases rowsC2 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · refine ⟨-1, lex_cong z0 ?_ ?_ ?_, lex_cong g0 ?_ ?_ ?_⟩ <;>
      simp only [rc0, rc2, rc4, rs0, rs2, inner_sub_left] <;> ring
  · refine ⟨-1, lex_cong z5 ?_ ?_ ?_, lex_cong g0 ?_ ?_ ?_⟩ <;>
      simp only [rc0, rc1, rc2, rc4, rs0, rs2, inner_sub_left] <;> ring
  · refine ⟨-1, lex_cong z5 ?_ ?_ ?_, lex_cong g1 ?_ ?_ ?_⟩ <;>
      simp only [rc1, rc2, rc4, rs1, rs2, inner_sub_left] <;> ring
  · refine ⟨-1, lex_cong z2 ?_ ?_ ?_, lex_cong g1 ?_ ?_ ?_⟩ <;>
      simp only [rc1, rc2, rc4, rs1, rs2, inner_sub_left] <;> ring
  · refine ⟨1, lex_cong z6 ?_ ?_ ?_, lex_cong g3 ?_ ?_ ?_⟩ <;>
      simp only [rc2, rc3, rc4, rs2, rs3, inner_sub_left] <;> ring
  · refine ⟨-1, lex_cong z0 ?_ ?_ ?_, lex_cong g4 ?_ ?_ ?_⟩ <;>
      simp only [rc0, rc2, rc4, rs2, rs4, inner_sub_left] <;> ring


/-! ## Part 2: pure scalar algebra of the depth gaps (Astra A89 sec. 1c), regime `V <= U`, `p > v` -/

section Scalars
variable {p m h κ u v R lam θ d0 Q B0 v0 D H R0 P L : ℝ}

/-- the identity `v (u - η) = λ u - κ (u - 1)` -/
theorem sc_I1 (hu : 0 < u) (hv0 : 0 < v0) (e1 : (1 - lam) / u + lam / v0 = 1)
    (e2 : R = v0 * (1 + κ / u)) (eR : R = v + κ) : v * (u - (1 - lam)) = lam * u - κ * (u - 1) := by
  have e1' : (1 - lam) * v0 + lam * u = u * v0 := by field_simp at e1; linarith
  have e2' : u * R = v0 * (u + κ) := by rw [e2]; field_simp
  have : u * (v * (u - (1 - lam))) = u * (lam * u - κ * (u - 1)) := by
    have hv : v = R - κ := by linarith
    subst hv
    have : u * ((R - κ) * (u - (1 - lam))) = (u * R) * (u - (1 - lam)) - u * κ * (u - (1 - lam)) := by ring
    rw [this, e2']
    have h3 : v0 * (u - (1 - lam)) = lam * u := by linarith
    calc _ = (v0 * (u - (1 - lam))) * (u + κ) - u * κ * (u - (1 - lam)) := by ring
      _ = _ := by rw [h3]; ring
  exact mul_left_cancel₀ hu.ne' this

/-- `Q <= u θ B0` (13) -/
theorem sc_13 (hu1 : 1 ≤ u) (hv0 : 0 < v0) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hκ : 0 ≤ κ)
    (e1 : (1 - lam) / u + lam / v0 = 1) (e2 : R = v0 * (1 + κ / u)) (eB0 : B0 = R * (1 - θ) + κ * θ)
    (q1 : Q ≤ u * lam * θ) (q2 : Q ≤ (1 - lam) * B0) : Q ≤ u * θ * B0 := by
  have hu : 0 < u := zero_lt_one.trans_le hu1
  have hσ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hRv : v0 ≤ R := by
    rw [e2]
    exact le_mul_of_one_le_right hv0.le (le_add_of_nonneg_right (div_nonneg hκ hu.le))
  have hB0 : v0 * (1 - θ) ≤ B0 := by
    rw [eB0]
    exact (mul_le_mul_of_nonneg_right hRv hσ.le).trans
      (le_add_of_nonneg_right (mul_nonneg hκ hθ0.le))
  by_cases hc : 1 - lam ≤ u * θ
  · exact q2.trans (mul_le_mul_of_nonneg_right hc ((mul_pos hv0 hσ).le.trans hB0))
  · have e1' : (1 - lam) * v0 + lam * u = u * v0 := by field_simp at e1; linarith only [e1]
    have hgap : u - (1 - lam) < u * (1 - θ) := by linarith only [lt_of_not_ge hc]
    have hscaled : u * lam < u * (v0 * (1 - θ)) := by
      linarith only [mul_lt_mul_of_pos_left hgap hv0, e1']
    have hlam := lt_of_mul_lt_mul_left hscaled hu.le
    linarith only [q1, mul_le_mul_of_nonneg_left (hlam.le.trans hB0) (mul_pos hu hθ0).le]


/-- (11): `Q - D L > 0` on `(0, d0]` when `v < p` -/
theorem sc_11 (hp : 0 < p) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hd0 : 0 < d0) (hR0 : 0 ≤ R0) (hκ : 0 ≤ κ)
    (hv : 0 < v) (hvp : v < p) (eP : P = R0 + θ * (1 - θ)) (eQ : Q = p * d0 * P)
    (eB0 : B0 = v * (1 - θ) + κ) (eL : L = v * R0 - κ * θ) (hD0 : 0 < D) (hDd : D ≤ d0) :
    0 < Q - D * L := by
  have hP : 0 < P := by rw [eP]; nlinarith [mul_pos hθ0 (sub_pos.2 hθ1)]
  have hQ : 0 < Q := by rw [eQ]; positivity
  have hB : 0 < B0 := by rw [eB0]; nlinarith [mul_pos hv (sub_pos.2 hθ1)]
  have hL : L = v * P - θ * B0 := by rw [eL, eP, eB0]; ring
  have hd : 0 < Q - d0 * L := by
    have : Q - d0 * L = d0 * ((p - v) * P + θ * B0) := by rw [hL, eQ]; ring
    rw [this]; exact mul_pos hd0 (by nlinarith [mul_pos (sub_pos.2 hvp) hP, mul_pos hθ0 hB])
  have : d0 * (Q - D * L) = (d0 - D) * Q + D * (Q - d0 * L) := by ring
  have h2 : 0 < d0 * (Q - D * L) := by
    rw [this]; nlinarith [mul_nonneg (sub_nonneg.2 hDd) hQ.le, mul_pos hD0 hd]
  exact pos_of_mul_pos_right h2 hd0.le

/-- (14): `Q (v + D) <= u (Q - D L + R B0)` on `[0, d0]` -/
private theorem sc_14 (hp : 0 < p) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hd0 : 0 < d0) (hR0 : 0 ≤ R0) (hκ : 0 ≤ κ)
    (hv : 0 < v) (hvp : v < p) (hu1 : 1 ≤ u) (hvu : v ≤ u) (hl0 : 0 < lam)
    (eP : P = R0 + θ * (1 - θ)) (eQ : Q = p * d0 * P) (eR : R = v + κ)
    (eB0 : B0 = v * (1 - θ) + κ) (eL : L = v * R0 - κ * θ)
    (I1 : v * (u - (1 - lam)) = lam * u - κ * (u - 1))
    (h13 : Q ≤ u * θ * B0) (q2 : Q ≤ (1 - lam) * B0) (hD0 : 0 ≤ D) (hDd : D ≤ d0) :
    Q * (v + D) ≤ u * (Q - D * L + R * B0) := by
  have hP : 0 < P := by rw [eP]; exact add_pos_of_nonneg_of_pos hR0 (mul_pos hθ0 (sub_pos.2 hθ1))
  have hQ : 0 < Q := by rw [eQ]; positivity
  have hB : 0 < B0 := by rw [eB0]; exact add_pos_of_pos_of_nonneg (mul_pos hv (sub_pos.2 hθ1)) hκ
  have hL : L = v * P - θ * B0 := by rw [eL, eP, eB0]; ring
  have hR : 0 < R := by rw [eR]; linarith
  have f0 : Q * v ≤ u * (Q + R * B0) := by linarith only [mul_nonneg (sub_nonneg.2 hvu) hQ.le, mul_nonneg (by linarith : (0:ℝ) ≤ u) (mul_pos hR hB).le]
  have fd : Q * (v + d0) ≤ u * (Q - d0 * L + R * B0) := by
    -- multiply by p
    have key : p * (u * (Q - d0 * L + R * B0) - Q * (v + d0)) =
        u * p * R * B0 + (u * p * d0 * θ * B0 - p * d0 * Q) + Q * (u * p - u * v - p * v) := by
      rw [hL, eQ]; ring
    have t1 : p * d0 * Q ≤ u * p * d0 * θ * B0 := by linarith only [mul_le_mul_of_nonneg_left h13 (mul_pos hp hd0).le]
    have t2 : 0 ≤ u * p * R * B0 + Q * (u * p - u * v - p * v) := by
      by_cases hc : 0 ≤ u * p - u * v - p * v
      · linarith only [mul_pos (mul_pos (by linarith : (0:ℝ) < u) hp) (mul_pos hR hB), mul_nonneg hQ.le hc]
      · push Not at hc
        have a1 : (1 - lam) * B0 * (u * p - u * v - p * v) ≤ Q * (u * p - u * v - p * v) :=
          mul_le_mul_of_nonpos_right q2 hc.le
        have a2 : u * p * R + (1 - lam) * (u * p - u * v - p * v) = p * κ + u * (p - (1 - lam) * v) := by
          have : u * p * R + (1 - lam) * (u * p - u * v - p * v) - (p * κ + u * (p - (1 - lam) * v)) = p * (v * (u - (1 - lam)) + κ * (u - 1) - lam * u) := by
            rw [eR]; ring
          have h0 : p * (v * (u - (1 - lam)) + κ * (u - 1) - lam * u) = 0 := by rw [I1]; ring
          linarith
        have w : 0 < p - (1 - lam) * v := by linarith only [hvp, mul_pos hv hl0]
        have a3 : 0 ≤ p * κ + u * (p - (1 - lam) * v) :=
          add_nonneg (mul_nonneg hp.le hκ) (mul_nonneg (by linarith : (0:ℝ) ≤ u) w.le)
        have a4 := mul_nonneg hB.le a3
        rw [← a2] at a4
        linarith only [a1, a4]
    have : 0 ≤ p * (u * (Q - d0 * L + R * B0) - Q * (v + d0)) := by rw [key]; linarith only [t1, t2]
    have := nonneg_of_mul_nonneg_right this hp
    linarith
  have : d0 * (u * (Q - D * L + R * B0) - Q * (v + D)) =
      (d0 - D) * (u * (Q + R * B0) - Q * v) + D * (u * (Q - d0 * L + R * B0) - Q * (v + d0)) := by ring
  have h2 : 0 ≤ d0 * (u * (Q - D * L + R * B0) - Q * (v + D)) := by
    rw [this]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 hDd) (sub_nonneg.2 f0)) (mul_nonneg hD0 (sub_nonneg.2 fd))
  have := nonneg_of_mul_nonneg_right h2 hd0
  linarith


set_option maxHeartbeats 800000 in
/-- the three depth gaps at `M` (9)-(12), (14) in scalar form: `z5 - z2 > 0`, `z6 - z5 > 0`, `z4 - z5 > 0`
(in units of `F4 DD`). -/
private theorem gaps_vu (D5 D4 : ℝ) (hp : 0 < p) (hm : 0 < m) (hκ : 0 ≤ κ) (hκm : κ < m) (hmL : m ≤ lam)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hd0 : 0 < d0) (hR0 : 0 ≤ R0)
    (hv : 0 < v) (hvp : v < p) (hu1 : 1 ≤ u) (hvu : v ≤ u)
    (hv0 : 0 < v0)
    (e1 : (1 - lam) / u + lam / v0 = 1) (e2 : R = v0 * (1 + κ / u))
    (eP : P = R0 + θ * (1 - θ)) (eQ : Q = p * d0 * P) (eR : R = v + κ)
    (eB0 : B0 = v * (1 - θ) + κ) (eL : L = v * R0 - κ * θ)
    (q1 : Q ≤ u * lam * θ) (q2 : Q ≤ (1 - lam) * B0)
    (k3 : m * u ≤ p * d0 * (R0 + (1 - θ)))
    (hD5 : 0 < D5) (hD5d : D5 ≤ d0) (hD4 : 0 < D4) (hD4d : D4 ≤ d0) :
    0 < Q - D5 * L ∧ (Q - D5 * L) / (u + D5) < B0 ∧
      (Q - D5 * L) / (u + D5) < (Q - D4 * L + R * B0) / (v + D4) := by
  have hl0 : 0 < lam := lt_of_lt_of_le hm hmL
  have hu : 0 < u := by linarith
  have I1 := sc_I1 hu hv0 e1 e2 eR
  have h13 := sc_13 hu1 hv0 hθ0 hθ1 hκ e1 e2 (by rw [eB0, eR]; ring) q1 q2
  have hP : 0 < P := by rw [eP]; exact add_pos_of_nonneg_of_pos hR0 (mul_pos hθ0 (sub_pos.2 hθ1))
  have hQ : 0 < Q := by rw [eQ]; positivity
  have hB : 0 < B0 := by rw [eB0]; exact add_pos_of_pos_of_nonneg (mul_pos hv (sub_pos.2 hθ1)) hκ
  have g1 := sc_11 hp hθ0 hθ1 hd0 hR0 hκ hv hvp eP eQ eB0 eL hD5 hD5d
  have g4 := sc_14 hp hθ0 hθ1 hd0 hR0 hκ hv hvp hu1 hvu hl0 eP eQ eR eB0 eL I1 h13 q2 hD4.le hD4d
  -- (7): Q >= m u θ
  have h7 : m * u * θ ≤ Q := by
    rw [eQ, eP]
    have := mul_le_mul_of_nonneg_right k3 hθ0.le
    linarith only [this, mul_nonneg (mul_pos hp hd0).le (mul_nonneg hR0 (sub_pos.2 hθ1).le)]
  have hQuL : 0 < Q + u * L := by
    rw [eL]
    linarith only [h7, mul_nonneg (mul_nonneg hu.le hv.le) hR0, mul_pos (mul_pos hu hθ0) (sub_pos.2 hκm)]
  have hu5 : 0 < u + D5 := by linarith
  have hv4 : 0 < v + D4 := by linarith
  have c5Q : (Q - D5 * L) / (u + D5) < Q / u := by
    rw [div_lt_div_iff₀ hu5 hu]; linarith [mul_pos hD5 hQuL]
  have cQ : Q / u ≤ (Q - D4 * L + R * B0) / (v + D4) := by
    rw [div_le_div_iff₀ hu hv4]; linarith [g4]
  have cB : Q / u < B0 := by
    rw [div_lt_iff₀ hu]
    have hη1 : (1 - lam) * B0 < B0 := by linarith only [mul_pos hl0 hB]
    linarith only [q2, hη1, mul_le_mul_of_nonneg_right hu1 hB.le]
  exact ⟨g1, c5Q.trans cB, c5Q.trans_le cQ⟩

end Scalars

/-! ## Part 3: the wall context at `V <= U`, `s, t < 1`, `a > 1` and the geometric inputs (SKELETON) -/

variable {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- the wall context: ResRefl2's hypotheses, `V <= U` (`n3(x6 - x2) <= 0`), `s, t < 1`, `a = x4 coordinate > 1` -/
structure Ctx2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  N : N2Hyp x F s t
  C : Cover11 (B5 x) (B4 x) (pp x) (ys F)
  R : Residue12 (QQ x) (WallEdges.dlt x) (PP x) (pp x) (ys F) (D5 x) (WallEdges.lam x) (e5 x) (D4 x)
        (1 - WallEdges.lam x) (e4 x)
  d : ⟪x 0, Tie236.Vv x⟫ = ⟪x 2, Tie236.Vv x⟫
  χ : WallEdges.chi x ≤ ⟪x 0 - x 2, x 0 - x 2⟫
  hV : ⟪F.N 3, x 6 - x 2⟫ ≤ 0
  hs : s < 1
  ht : t < 1
  ha : 1 < oblX0 x 4

/-! ported from A83 (they use only `N, R, d, χ`) -/

private theorem dlt_zero_2 (c : Ctx2 x F s t) : dlt x = 0 := by
  have h := c.d
  have e : Tie236.Vv x = -WallEdges.Wv x := WallEdges.Vv_eq_neg x
  rw [e] at h
  simp only [inner_neg_right] at h
  have hd : dlt x = -⟪x 0 - x 2, WallEdges.Wv x⟫ := rfl
  rw [hd]
  have : ⟪x 0 - x 2, WallEdges.Wv x⟫ = ⟪x 0, WallEdges.Wv x⟫ - ⟪x 2, WallEdges.Wv x⟫ := inner_sub_left _ _ _
  linarith

private theorem PP_pos_2 (c : Ctx2 x F s t) : 0 < PP x := by
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have h1 : pp x ≤ ys F := c.R.1
  rcases (PP_nonneg (x := x)).lt_or_eq with h | h
  · exact h
  · exfalso
    have hJ : Jv x = 0 := inner_self_eq_zero.1 h.symm
    have : ys F = 0 := by unfold ys s3; rw [hJ]; simp
    linarith

private theorem kap_lt_2 (c : Ctx2 x F s t) : enKa x < WallEdges.mm x := by
  have W := A54.wd_of A54.psiPos c.N
  have T := Minimality.T24.M4.type24OfFac F
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hbb : oblX2 x 4 = WallEdges.F4 x * (WallEdges.mm x - enKa x) := by
    unfold enKa WallEdges.K4; field_simp; ring
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hF4.le (sub_nonneg.2 hc)]

private theorem scA_of_2 (c : Ctx2 x F s t) : ScA (sdOf x) := by
  have W := A54.wd_of A54.psiPos c.N
  have T := Minimality.T24.M4.type24OfFac F
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hD := DD_pos F
  have hp0 : 0 < pp x := T.X0_pos (v := 3) (by decide)
  have hP := PP_pos_2 c
  have hQ : 0 < QQ x := W.H.Qp
  have hdl := dlt_zero_2 c
  have hc : chi x = th x * DD x := by unfold th; field_simp
  have hth : th x = chi x / DD x := rfl
  have hI : 0 < ⟪x 0 - x 2, x 0 - x 2⟫ := by
    have hx := Minimality.H24.SAT.inj_of_fac F
    exact real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hAA := en_AA F
  refine ⟨hp0, WallEdges.mm_pos F W.H.hO W.H.hR, div_nonneg (WallEdges.K4_nonneg F W.H.hO W.H.hR W.H.hC W.H.h4) hF4.le,
    kap_lt_2 c, ?_, WallEdges.hh_pos F W.H.hO W.H.hR, ?_, A54.th_pos W, A54.th_lt W, W.H.lam1, ?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · show WallEdges.mm x ≤ WallEdges.lam x
    have := W.H.hq; unfold WallEdges.mm; linarith
  · show WallEdges.hh x ≤ 1 - WallEdges.lam x
    have := W.H.hr; unfold WallEdges.hh; linarith
  · show 0 < enD0 x
    unfold enD0; rw [hdl]; simp only [zero_add, mul_zero, add_zero]
    exact div_pos hQ (mul_pos hp0 hP)
  · exact div_pos hI hD
  · show 0 ≤ ⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x
    rw [hth, ← sub_div]; exact div_nonneg (by have := c.χ; linarith) hD.le
  · show PP x / DD x = (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x) + th x * (1 - th x)
    rw [hAA, hc]; field_simp; ring
  · show QQ x / DD x = pp x * enD0 x * (PP x / DD x)
    unfold enD0; rw [hdl]; simp only [zero_add, mul_zero, add_zero]
    field_simp

private theorem vecM_2 (c : Ctx2 x F s t) : x 4 - x 0 = WallEdges.F4 x • WallEdges.Wv x + (WallEdges.L4 x - 1) • (x 0 - x 2) +
    (WallEdges.K4 x - WallEdges.L4 x + 1) • (x 6 - x 2) := by
  have W := A54.wd_of A54.psiPos c.N
  have := WallEdges.id4 F W.H.hO W.H.hR
  rw [show x 4 - x 0 = (x 4 - x 6) + (x 6 - x 2) - (x 0 - x 2) by abel, this]
  module

private theorem vec4_2 (c : Ctx2 x F s t) : x 4 - x 2 = WallEdges.F4 x • WallEdges.Wv x + WallEdges.L4 x • (x 0 - x 2) +
    (WallEdges.K4 x - WallEdges.L4 x + 1) • (x 6 - x 2) := by
  have W := A54.wd_of A54.psiPos c.N
  have := WallEdges.id4 F W.H.hO W.H.hR
  rw [show x 4 - x 2 = (x 4 - x 6) + (x 6 - x 2) by abel, this]
  module

private theorem vec5_2 (c : Ctx2 x F s t) : x 5 - x 2 = WallEdges.F5 x • WallEdges.Wv x + WallEdges.L5 x • (x 0 - x 2) +
    (0:ℝ) • (x 6 - x 2) := by
  have W := A54.wd_of A54.psiPos c.N
  rw [WallEdges.id3 F W.H.hhp W.H.hwall]; simp

/-- `z5 - z2 = F4 * DD * F5 (Q - D5 L)` at `M`; `z6 - z2 = F4 DD B0`; `z4 - z2 = F4 DD F4 (Q - D4 L + R B0)` -/
private theorem bridge52_2 (c : Ctx2 x F s t) :
    ⟪x 5 - x 2, x 4 - x 0⟫ = WallEdges.F4 x * DD x * (WallEdges.F5 x * ((sdOf x).Q - (sdOf x).D5 * (sdOf x).L)) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hF5 := (WallEdges.F5_pos F W.H.hhp).ne'
  have hD := (DD_pos F).ne'
  rw [vec5_2 c, vecM_2 c, gI F, dlt_zero_2 c]
  have hc : chi x = th x * DD x := by unfold th; field_simp
  simp only [sdOf, enV4, enKa, A54.D5, en_AA F, hc]
  field_simp
  ring

private theorem bridge62_2 (c : Ctx2 x F s t) :
    ⟪x 6 - x 2, x 4 - x 0⟫ = WallEdges.F4 x * DD x * (sdOf x).B0 := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hD := (DD_pos F).ne'
  rw [vec6, vecM_2 c, gI F, dlt_zero_2 c]
  have hc : chi x = th x * DD x := by unfold th; field_simp
  simp only [sdOf, enV4, enKa, hc]
  field_simp
  ring

private theorem bridge42_2 (c : Ctx2 x F s t) :
    ⟪x 4 - x 2, x 4 - x 0⟫ = WallEdges.F4 x * DD x *
      (WallEdges.F4 x * ((sdOf x).Q - (sdOf x).D4 * (sdOf x).L + (sdOf x).R * (sdOf x).B0)) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hD := (DD_pos F).ne'
  rw [vec4_2 c, vecM_2 c, gI F, dlt_zero_2 c]
  have hc : chi x = th x * DD x := by unfold th; field_simp
  simp only [sdOf, enV4, enKa, A54.D4, enRR, en_AA F, hc]
  field_simp
  ring
private theorem F5_eq_2 (c : Ctx2 x F s t) : WallEdges.F5 x = 1 / ((sdOf x).u + (sdOf x).D5) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF := (WallEdges.F5_pos F W.H.hhp).ne'
  simp only [sdOf, enU, A54.D5]
  field_simp
  ring
private theorem F4_eq_2 (c : Ctx2 x F s t) : WallEdges.F4 x = 1 / ((sdOf x).v + (sdOf x).D4) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  simp only [sdOf, enV4, A54.D4]
  field_simp
  ring

/-- the regime `V <= U` (Astra A89 sec. 1a): `u >= 1 >= v0 >= v > 0`, `R >= v0 > λ`, `e1`, `e2`.
NEEDS: adapt `A83.sc6_of` (same formulas `u = (a - λe)/a`, `v0 = (a - λe)/(a - e)`, now `e <= 0`). -/
structure Reg2 (S : SD) : Prop where
  hu1 : 1 ≤ S.u
  hv0 : 0 < S.v0
  hv01 : S.v0 ≤ 1
  hv : 0 < S.v
  hv0v : S.v ≤ S.v0
  e1 : (1 - S.lam) / S.u + S.lam / S.v0 = 1
  e2 : S.R = S.v0 * (1 + S.κ / S.u)

theorem reg2_of (c : Ctx2 x F s t) : Reg2 (sdOf x) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have A := scA_of_2 c
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have he : ⟪F.N 3, x 6 - x 2⟫ ≤ 0 := c.hV
  have hom := en_om F
  have hua := en_ua W
  have hRa := en_Ra W
  have hl0 := W.H.lamp
  have hl1 := W.H.lam1
  have hκ0 : 0 ≤ enKa x := A.hκ0
  have hκm : enKa x < WallEdges.mm x := A.hκm
  have hmL : WallEdges.mm x ≤ WallEdges.lam x := A.hmL
  set a := ⟪F.N 3, x 0 - x 2⟫ with ha_def
  set e := ⟪F.N 3, x 6 - x 2⟫ with he_def
  have hu : enU x = (a - lam x * e) / a := by
    rw [eq_div_iff ha.ne']; rw [hom] at hua; linarith
  have hae' : 0 < a - e := by linarith
  have hae2 : 0 < a - lam x * e := by nlinarith [mul_nonneg hl0.le (neg_nonneg.2 he)]
  have hd : enU x - (1 - lam x) = lam x * (a - e) / a := by rw [hu]; field_simp; ring
  have hdpos : 0 < enU x - (1 - lam x) := by rw [hd]; positivity
  have hv0 : lam x * enU x / (enU x - (1 - lam x)) = (a - lam x * e) / (a - e) := by
    rw [hd, hu]
    field_simp
  have hu1 : 1 ≤ enU x := by
    rw [hu, le_div_iff₀ ha]; nlinarith [mul_nonneg hl0.le (neg_nonneg.2 he)]
  have hu0 : 0 < enU x := by linarith
  have hR : enRR x = ((a - lam x * e) + enKa x * a) / (a - e) := by
    rw [eq_div_iff hae'.ne']; rw [hom] at hRa; linarith
  have hv01 : (a - lam x * e) / (a - e) ≤ 1 := by
    rw [div_le_one hae']; nlinarith [mul_nonneg (sub_nonneg.2 hl1.le) (neg_nonneg.2 he)]
  have hvpos : 0 < enV4 x := by
    have : enV4 x = enRR x - enKa x := by unfold enRR; ring
    rw [this, hR, sub_pos, lt_div_iff₀ hae']
    nlinarith [mul_nonneg (sub_nonneg.2 (hκm.trans_le hmL).le) (neg_nonneg.2 he)]
  have e2 : enRR x = lam x * enU x / (enU x - (1 - lam x)) * (1 + enKa x / enU x) := by
    rw [hv0]
    have : enRR x = ((a - lam x * e) + enKa x * a) / (a - e) := hR
    rw [this, hu]; field_simp
  refine ⟨hu1, ?_, ?_, hvpos, ?_, ?_, e2⟩
  · show 0 < lam x * enU x / (enU x - (1 - lam x))
    rw [hv0]; positivity
  · show lam x * enU x / (enU x - (1 - lam x)) ≤ 1
    rw [hv0]; exact hv01
  · show enV4 x ≤ lam x * enU x / (enU x - (1 - lam x))
    have h1 : enKa x / enU x ≤ enKa x := div_le_self hκ0 hu1
    have h2 : lam x * enU x / (enU x - (1 - lam x)) * (enKa x / enU x) ≤ 1 * enKa x :=
      mul_le_mul (by rw [hv0]; exact hv01) h1 (div_nonneg hκ0 hu0.le) zero_le_one
    have hR2 : enRR x = enV4 x + enKa x := rfl
    rw [e2] at hR2
    nlinarith [h2]
  · show (1 - lam x) / enU x + lam x / (lam x * enU x / (enU x - (1 - lam x))) = 1
    field_simp
    linarith

private theorem facings2 (c : Ctx2 x F s t) : 0 < ⟪F.N 6, x 4 - x 0⟫ ∧ 0 < ⟪F.N 8, x 4 - x 0⟫ := by
  have hCR := c.N.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht1 := c.ht
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · have e := congrArg (fun w => ⟪F.N 6, w⟫) hx3
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub 6 3 0, F.inner_sub 6 5 0, F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at e
    have hn := F.neg 6 0 (by decide)
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hs.le (neg_nonneg.2 hc), mul_pos (sub_pos.2 ht1) (neg_pos.2 hn)]
  · rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]

private theorem gm_pos83_2 (c : Ctx2 x F s t) : 0 < q83A x * q83B x - q83AB x ^ 2 ∧ 0 < q83A x * q83C x - q83AC x ^ 2 ∧
    q83AB x ≤ 0 ∧ q83AC x ≤ 0 ∧ q83BC x ≤ 0 ∧ 0 < q83A x ∧ 0 < q83B x ∧ 0 < q83C x := by
  have W := A54.wd_of A54.psiPos c.N
  have hO := W.H.hO
  have nA1 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub 1 0 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide)]; ring
  have nB1 : ⟪F.N 1, x 2 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 1 2 1, F.zero 1 1 (by decide)]; linarith [F.neg 1 2 (by decide)]
  have nA0 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub 0 0 1, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; ring
  have nC0 : ⟪F.N 0, x 6 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 0 6 1, F.zero 0 1 (by decide)]; linarith [F.neg 0 6 (by decide)]
  have nA5 : ⟪F.N 5, x 0 - x 1⟫ ≠ 0 := by
    rw [F.inner_sub 5 0 1, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nA5 (by rw [h0, inner_zero_right]))
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nB1 (by rw [h0, inner_zero_right]))
  have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (fun h0 => nC0 (by rw [h0, inner_zero_right]))
  have cAB := cs_strict nA1 nB1 hg
  have cAC := cs_strict nA0 nC0 hg
  refine ⟨?_, ?_, ?_, ?_, ?_, hg, hX, hY⟩
  · unfold q83A q83B q83AB; linarith
  · unfold q83A q83C q83AC; linarith
  · exact hO.1
  · exact hO.2.1
  · exact hO.2.2
private theorem gram_data_2 (c : Ctx2 x F s t) :
    pp x * q83AC x + mm x * q83BC x + hh x * q83C x = pp x * q83AB x + mm x * q83B x + hh x * q83BC x ∧
    pp x * q83A x + mm x * q83AB x + hh x * q83AC x = pp x * q83AB x + mm x * q83B x + hh x * q83BC x ∧
    DD x = q83C x - 2 * q83BC x + q83B x ∧
    ⟪x 0 - x 2, x 0 - x 2⟫ = q83A x - 2 * q83AB x + q83B x ∧
    chi x = q83AC x - q83BC x - q83AB x + q83B x ∧
    pp x * enD0 x * PP x = (pp x + mm x + hh x) * (pp x * q83AB x + mm x * q83B x + hh x * q83BC x) ∧
    PP x = ⟪x 0 - x 2, x 0 - x 2⟫ - 2 * th x * chi x + th x ^ 2 * DD x := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hP := PP_pos_2 c
  have hWB : enWB x = pp x * ⟪x 0 - x 1, x 2 - x 1⟫ + mm x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      hh x * ⟪x 6 - x 1, x 2 - x 1⟫ := by
    unfold enWB; rw [WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hWC : pp x * ⟪x 0 - x 1, x 6 - x 1⟫ + mm x * ⟪x 2 - x 1, x 6 - x 1⟫ + hh x * ⟪x 6 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← en_WC F, WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
  have hcb : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have hE : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have hA2 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have gD : ∀ C B : ℝ³, ⟪C - B, C - B⟫ = ⟪C, C⟫ - 2 * ⟪B, C⟫ + ⟪B, B⟫ := by
    intro C B; simp only [inner_sub_left, inner_sub_right]; rw [real_inner_comm B C]; ring
  have gχ : ∀ A B C : ℝ³, ⟪C - B, A - B⟫ = ⟪A, C⟫ - ⟪B, C⟫ - ⟪A, B⟫ + ⟪B, B⟫ := by
    intro A B C; simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm A C, real_inner_comm B C, real_inner_comm A B]; ring
  have hDD : DD x = ⟪x 6 - x 1, x 6 - x 1⟫ - 2 * ⟪x 2 - x 1, x 6 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold DD; rw [hE]; exact gD _ _
  have hχ : chi x = ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ +
      ⟪x 2 - x 1, x 2 - x 1⟫ := by
    unfold chi; rw [hE, hA2]; exact gχ _ _ _
  have hWA : ⟪WallEdges.Wv x, x 0 - x 1⟫ = enWB x := by
    have h0 : ⟪WallEdges.Wv x, x 0 - x 2⟫ = 0 := by
      rw [real_inner_comm, WallEdges.haW x, dlt_zero_2 c]; simp
    rw [hA2, inner_sub_right] at h0; unfold enWB; linarith
  have hWA2 : pp x * ⟪x 0 - x 1, x 0 - x 1⟫ + mm x * ⟪x 0 - x 1, x 2 - x 1⟫ + hh x * ⟪x 0 - x 1, x 6 - x 1⟫ =
      enWB x := by
    rw [← hWA, WallEdges.Wv_rep F]; unfold pp
    simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1)]
  have hI2 : ⟪x 0 - x 2, x 0 - x 2⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - 2 * ⟪x 0 - x 1, x 2 - x 1⟫ + ⟪x 2 - x 1, x 2 - x 1⟫ := by
    rw [hA2, gD]; have := real_inner_comm (x 0 - x 1) (x 2 - x 1); linarith
  have hd : enD0 x = QQ x / (pp x * PP x) := by unfold enD0; rw [dlt_zero_2 c]; simp
  have hQP := en_QP F
  rw [dlt_zero_2 c] at hQP
  have hQ : pp x * enD0 x * PP x = QQ x := by rw [hd]; field_simp
  have hPP : PP x = ⟪x 0 - x 2, x 0 - x 2⟫ - 2 * th x * chi x + th x ^ 2 * DD x := by
    have hAE : ⟪x 0 - x 2, x 6 - x 2⟫ = chi x := by rw [real_inner_comm]; exact WallEdges.haE x
    have hEA : ⟪x 6 - x 2, x 0 - x 2⟫ = chi x := WallEdges.haE x
    have hDDe : ⟪x 6 - x 2, x 6 - x 2⟫ = DD x := rfl
    have key : ∀ A E : ℝ³, ⟪A - th x • E, A - th x • E⟫ = ⟪A, A⟫ - 2 * th x * ⟪E, A⟫ + th x ^ 2 * ⟪E, E⟫ := by
      intro A E
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm A E]; ring
    unfold PP Jv sJ
    rw [key, hEA, hDDe]
  refine ⟨?_, ?_, hDD, hI2, hχ, ?_, hPP⟩
  · show _ = _; unfold q83AC q83BC q83C q83AB q83B; rw [hWC, hWB, hcb]
  · unfold q83A q83AB q83AC q83B q83BC; rw [hWA2, hWB, hcb]
  · rw [hQ]; rw [hWB, hcb] at hQP; unfold q83AB q83B q83BC; linarith [hQP]
  
private theorem sc10_k3_2 (c : Ctx2 x F s t) :
    (sdOf x).m * (sdOf x).u ≤ (sdOf x).p * (sdOf x).d0 * ((sdOf x).R0 + (1 - (sdOf x).θ)) := by
  have W := A54.wd_of A54.psiPos c.N
  have hRup := G10DUWire.notRupert_of_coreRest c.N.1
  have cap := A57.en_refCap c.N hRup
  obtain ⟨-, hM3, -, hAC, hBC, hA, -, hC⟩ := gm_pos83_2 c
  obtain ⟨R1, R2, hDD, hI2, hχ, hQ, hPP⟩ := gram_data_2 c
  have hD := DD_pos F
  have hP := PP_pos_2 c
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hhp := W.H.hhp
  have hm := WallEdges.mm_pos F W.H.hO W.H.hR
  have a := scA_of_2 c
  have b := reg2_of c
  have hθ : th x * DD x = chi x := (gram F).hθ
  have hμM : enMu' x * (q83A x * q83C x - q83AC x ^ 2) =
      (q83C x - q83AC x) * (-q83AB x) + (q83A x - q83AC x) * (-q83BC x) := by
    unfold enMu'; exact div_mul_cancel₀ _ hM3.ne'
  have hAB := (gm_pos83_2 c).2.2.1
  have hμ0 : 0 ≤ enMu' x := by
    have e : enMu' x = ((q83C x - q83AC x) * (-q83AB x) + (q83A x - q83AC x) * (-q83BC x)) /
        (q83A x * q83C x - q83AC x ^ 2) := rfl
    rw [e]
    apply div_nonneg _ hM3.le
    have h1 : 0 ≤ q83C x - q83AC x := by linarith
    have h2 : 0 ≤ q83A x - q83AC x := by linarith
    exact add_nonneg (mul_nonneg h1 (by linarith)) (mul_nonneg h2 (by linarith))
  have K := k3_alg (pp x) (mm x) (hh x) (q83A x) (q83AB x) (q83AC x) (q83BC x) (q83B x) (q83C x) (enMu' x)
    R1 R2 hμM hM3
  have hΦ : PP x * DD x = (q83A x - 2 * q83AB x + q83B x) * (q83C x - 2 * q83BC x + q83B x) -
      (q83AC x - q83BC x - q83AB x + q83B x) ^ 2 := by
    rw [← hDD, ← hχ, ← hI2, hPP]; linear_combination (th x * DD x - chi x) * hθ
  rw [← hΦ, ← hQ, ← hI2, ← hDD, ← hχ] at K
  have K2 : PP x * (mm x * (pp x + hh x - mm x * enMu' x) * DD x -
      pp x * enD0 x * (1 + enMu' x) * (⟪x 0 - x 2, x 0 - x 2⟫ + DD x - 2 * chi x)) = 0 := by
    linear_combination K
  have K3 := (mul_eq_zero.1 K2).resolve_left hP.ne'
  have hHd : ⟪x 0 - x 2, x 0 - x 2⟫ / DD x * DD x = ⟪x 0 - x 2, x 0 - x 2⟫ := div_mul_cancel₀ _ hD.ne'
  have K4 : mm x * (pp x + hh x - mm x * enMu' x) =
      pp x * enD0 x * (1 + enMu' x) * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x + 1 - 2 * th x) := by
    have : DD x * (mm x * (pp x + hh x - mm x * enMu' x) -
        pp x * enD0 x * (1 + enMu' x) * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x + 1 - 2 * th x)) = 0 := by
      linear_combination K3 - (pp x * enD0 x * (1 + enMu' x)) * hHd +
        2 * (pp x * enD0 x * (1 + enMu' x)) * hθ
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hD.ne')
  have hu : 0 < enU x := lt_of_lt_of_le one_pos b.hu1
  have h1 := mul_le_mul_of_nonneg_left cap hm.le
  have hmm := mul_nonneg hm.le hμ0
  show mm x * enU x ≤ pp x * enD0 x * (⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x + (1 - th x))
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 1 + enMu' x)
  linarith [h1, K4]
private theorem sc_q2 (c : Ctx2 x F s t) : QQ x / DD x ≤ enU x * lam x * th x ∧
    QQ x / DD x ≤ (1 - lam x) * (enV4 x * (1 - th x) + enKa x) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hD := DD_pos F
  have hdl := dlt_zero_2 c
  have b := reg2_of c
  have a := scA_of_2 c
  have hth0 := A54.th_pos W
  have hth1 := A54.th_lt W
  have hc : chi x = th x * DD x := by unfold th; field_simp
  obtain ⟨-, -, -, -, h5, h6⟩ := c.N.2.2.2.2.2.2.2.2
  have hx32 : x 3 - x 2 = WallEdges.Wv x + lam x • (x 6 - x 2) := by unfold WallEdges.Wv; abel
  have hx36 : x 3 - x 6 = WallEdges.Wv x + (lam x - 1) • (x 6 - x 2) := by unfold WallEdges.Wv; module
  have iWE : ⟪WallEdges.Wv x, x 6 - x 2⟫ = 0 := WallEdges.hWE F
  have iEW : ⟪x 6 - x 2, WallEdges.Wv x⟫ = 0 := WallEdges.hWE' F
  have iIW : ⟪x 0 - x 2, WallEdges.Wv x⟫ = 0 := by rw [WallEdges.haW x, hdl]; simp
  have iIE : ⟪x 0 - x 2, x 6 - x 2⟫ = th x * DD x := by rw [real_inner_comm, WallEdges.haE x, hc]
  have iEE : ⟪x 6 - x 2, x 6 - x 2⟫ = DD x := rfl
  have iWW : ⟪WallEdges.Wv x, WallEdges.Wv x⟫ = QQ x := rfl
  have e5 : L5 x - 1 = -(F5 x * enU x) := by unfold enU; field_simp; ring
  have e4a : L4 x - 1 = -(F4 x * enV4 x) := by unfold enV4; field_simp; ring
  have e4b : K4 x + 1 - L4 x = F4 x * enRR x := by unfold enRR enV4 enKa; field_simp; ring
  have hv : 0 < enV4 x := b.hv
  have hκ0 : 0 ≤ enKa x := a.hκ0
  refine ⟨?_, ?_⟩
  · rw [vecN2 W, hx32] at h5
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, iWE, iIW,
      iIE, iWW, e5] at h5
    rw [div_le_iff₀ hD]
    have : F5 x * (QQ x - enU x * lam x * th x * DD x) ≤ 0 := by nlinarith [h5]
    by_contra hcon; push Not at hcon
    nlinarith [mul_pos hF5 (sub_pos.2 hcon)]
  · rcases h6 with h6 | ⟨h6, -⟩
    · rw [vecM2 W, hx36] at h6
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        iWE, iEW, iIW, iIE, iEE, iWW, e4a, e4b] at h6
      rw [div_le_iff₀ hD]
      have : F4 x * (QQ x - (1 - lam x) * (enV4 x * (1 - th x) + enKa x) * DD x) ≤ 0 := by
        have hR : enRR x = enV4 x + enKa x := rfl
        rw [hR] at h6; nlinarith [h6]
      by_contra hcon; push Not at hcon
      nlinarith [mul_pos hF4 (sub_pos.2 hcon)]
    · exfalso
      rw [vecM2 W] at h6
      simp only [inner_add_left, real_inner_smul_left, iIE, iEE, e4a, e4b] at h6
      have hR : enRR x = enV4 x + enKa x := rfl
      rw [hR] at h6
      have : 0 < F4 x * DD x * (enKa x + enV4 x * (1 - th x)) := by
        apply mul_pos (mul_pos hF4 hD); nlinarith
      nlinarith [this]
private theorem scD_vec2 (c : Ctx2 x F s t) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ Tv x (ys F) = α • (x 4 - x 0) + β • (x 5 - x 0) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have hae : ⟪F.N 3, x 6 - x 2⟫ < ⟪F.N 3, x 0 - x 2⟫ := en_a3e F
  have he : ⟪F.N 3, x 6 - x 2⟫ ≤ 0 := c.hV
  have hom := en_om F
  have hua := en_ua W
  have hRa := en_Ra W
  have hl0 := W.H.lamp
  have hl1 := W.H.lam1
  have hκ0 : 0 ≤ enKa x := div_nonneg (WallEdges.K4_nonneg F W.H.hO W.H.hR W.H.hC W.H.h4) hF4.le
  have hth0 := A54.th_pos W
  have hth1 := A54.th_lt W
  set a := ⟪F.N 3, x 0 - x 2⟫ with ha_def
  set e := ⟪F.N 3, x 6 - x 2⟫ with he_def
  have hu : enU x = (a - lam x * e) / a := by
    rw [eq_div_iff ha.ne']; rw [hom] at hua; linarith
  have hae2 : 0 < a - lam x * e := by nlinarith [mul_nonneg hl0.le (neg_nonneg.2 he)]
  have hae3 : 0 < a - th x * e := by nlinarith [mul_nonneg hth0.le (neg_nonneg.2 he)]
  have hae' : 0 < a - e := by linarith
  have hys : ys F = (a - lam x * e) / (a - th x * e) := by
    unfold ys s3 Jv sJ
    rw [inner_sub_right, real_inner_smul_right, hom]
  have hR : enRR x = ((a - lam x * e) + enKa x * a) / (a - e) := by
    rw [eq_div_iff hae'.ne']; rw [hom] at hRa; linarith
  have hRp : 0 < enRR x := by rw [hR]; positivity
  have hyp : 0 < ys F := by rw [hys]; positivity
  have hyθ : ys F * th x < enRR x := by
    rw [hys, hR, div_mul_eq_mul_div, div_lt_div_iff₀ hae3 hae']
    nlinarith [mul_pos (mul_pos hae2 ha) (sub_pos.2 hth1), mul_nonneg (mul_nonneg hκ0 ha.le) hae3.le]
  have key : ys F * th x * (enRR x - enKa x - enU x) + enU x * enRR x = ys F * enRR x := by
    have hy : ys F * (a - th x * e) = a - lam x * e := by rw [hys]; exact div_mul_cancel₀ _ hae3.ne'
    have n2 : a ≠ 0 := ha.ne'
    have n3 : a - e ≠ 0 := hae'.ne'
    rw [hu, hR]; field_simp
    linear_combination (-(a - lam x * e + a * enKa x)) * hy
  have h1 : F4 x * enRR x = 1 - L4 x + K4 x := by unfold enRR enV4 enKa; field_simp
  have h2 : F4 x * enKa x = K4 x := by unfold enKa; field_simp
  have h3 : F4 x * enV4 x = 1 - L4 x := by unfold enV4; field_simp
  have h4 : F5 x * enU x = 1 - L5 x := by unfold enU; field_simp
  refine ⟨ys F * th x / (F4 x * enRR x), (1 - ys F * th x / enRR x) / F5 x, by positivity, ?_, ?_⟩
  · have : 0 < 1 - ys F * th x / enRR x := by
      rw [sub_pos, div_lt_one hRp]; exact hyθ
    positivity
  have hM : x 4 - x 0 = F4 x • WallEdges.Wv x + (L4 x - 1) • (x 0 - x 2) + (K4 x + 1 - L4 x) • (x 6 - x 2) := by
    have := WallEdges.id4 F W.H.hO W.H.hR
    rw [show x 4 - x 0 = (x 4 - x 6) - (x 0 - x 6) by abel, this]
    rw [show x 0 - x 6 = (x 0 - x 2) - (x 6 - x 2) by abel]; module
  have hN : x 5 - x 0 = F5 x • WallEdges.Wv x + (L5 x - 1) • (x 0 - x 2) := by
    have := WallEdges.id3 F W.H.hhp W.H.hwall
    rw [show x 5 - x 0 = (x 5 - x 2) - (x 0 - x 2) by abel, this]; module
  have hF4' := hF4.ne'
  have hF5' := hF5.ne'
  have hR' := hRp.ne'
  have c1 : ys F * th x / (F4 x * enRR x) * F4 x + (1 - ys F * th x / enRR x) / F5 x * F5 x = 1 := by
    field_simp; ring
  have c3 : ys F * th x / (F4 x * enRR x) * (K4 x + 1 - L4 x) = ys F * th x := by
    have : K4 x + 1 - L4 x = F4 x * enRR x := by linarith
    rw [this]; field_simp
  have c2 : ys F * th x / (F4 x * enRR x) * (L4 x - 1) + (1 - ys F * th x / enRR x) / F5 x * (L5 x - 1) =
      -ys F := by
    have e4 : L4 x - 1 = -(F4 x * enV4 x) := by linarith
    have e5 : L5 x - 1 = -(F5 x * enU x) := by linarith
    have ev : enV4 x = enRR x - enKa x := by unfold enRR; ring
    rw [e4, e5, ev]
    field_simp
    linear_combination (-1 : ℝ) * key
  have hTv : Tv x (ys F) = WallEdges.Wv x - ys F • ((x 0 - x 2) - th x • (x 6 - x 2)) := rfl
  set α := ys F * th x / (F4 x * enRR x)
  set β := (1 - ys F * th x / enRR x) / F5 x
  rw [hM, hN, hTv]
  calc _ = (1 : ℝ) • WallEdges.Wv x + (-ys F) • (x 0 - x 2) + (ys F * th x) • (x 6 - x 2) := by module
    _ = (α * F4 x + β * F5 x) • WallEdges.Wv x + (α * (L4 x - 1) + β * (L5 x - 1)) • (x 0 - x 2) +
        (α * (K4 x + 1 - L4 x)) • (x 6 - x 2) := by rw [c1, c2, c3]
    _ = _ := by module

private theorem scD_n6_2 (c : Ctx2 x F s t) : 0 < C5 x (ys F) := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hy0 : 0 < ys F := lt_of_lt_of_le hp0 c.R.1
  obtain ⟨α, β, hα, hβ, hT⟩ := scD_vec2 c
  have hM6 := (facings2 c).1
  have hN6 : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
    rw [F.inner_sub 6 5 0, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]
  have hE6 : ⟪F.N 6, x 6 - x 2⟫ < 0 := by
    rw [F.inner_sub 6 6 2, F.zero 6 2 (by decide)]; linarith [F.neg 6 6 (by decide)]
  have h1 : 0 < ⟪F.N 6, Tv x (ys F)⟫ := by
    rw [hT, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_pos (mul_pos hα hM6) (mul_pos hβ hN6)
  have h2 := en_Tθ W
  rw [← h2, real_inner_smul_right, en_n6 W] at h1
  have hr := en_r0θ W
  have e : C5 x (ys F) = ys F * (enR0 F (th x) * lam x + lam x / D5 x - th x) := by
    unfold C5 e5; linear_combination (-lam x) * hr
  rw [e]
  by_contra hc; push Not at hc
  have := mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.2 hE6.le) hc
  have e2 : ys F * ((-⟪F.N 6, x 6 - x 2⟫) * (enR0 F (th x) * lam x + lam x / D5 x - th x)) =
      (-⟪F.N 6, x 6 - x 2⟫) * (ys F * (enR0 F (th x) * lam x + lam x / D5 x - th x)) := by ring
  linarith

private theorem scD_n8_2 (c : Ctx2 x F s t) : 0 < C4 x (ys F) := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hy0 : 0 < ys F := lt_of_lt_of_le hp0 c.R.1
  obtain ⟨α, β, hα, hβ, hT⟩ := scD_vec2 c
  have hM8 := (facings2 c).2
  have hCR := c.N.1
  have hs0 : 0 < s := hCR.2.2.2.2.1
  have ht0 : 0 < t := hCR.2.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hN8 : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
    have e := congrArg (fun w => ⟪F.N 8, w⟫) hx3
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub 8 3 0, F.inner_sub 8 4 0, F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at e
    have hn := F.neg 8 0 (by decide)
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg ht0.le (neg_nonneg.2 hc), mul_pos (sub_pos.2 c.hs) (neg_pos.2 hn)]
  have hE8 : 0 < ⟪F.N 8, x 6 - x 2⟫ := by
    rw [F.inner_sub 8 6 2, F.zero 8 6 (by decide)]; linarith [F.neg 8 2 (by decide)]
  have h1 : 0 < ⟪F.N 8, Tv x (ys F)⟫ := by
    rw [hT, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_pos (mul_pos hα hM8) (mul_pos hβ hN8)
  have h2 := en_Tθ W
  rw [← h2, real_inner_smul_right, en_n8 W] at h1
  have hr := en_r0θ W
  have e : C4 x (ys F) = ys F * (enR0 F (th x) * (1 - lam x) - 1 + th x + ((1 - lam x) + enKa x) / D4 x) := by
    unfold C4 e4 enKa; linear_combination (-(1 - lam x)) * hr
  rw [e]
  by_contra hc; push Not at hc
  have := mul_nonpos_of_nonneg_of_nonpos hE8.le hc
  have e2 : ys F * (⟪F.N 8, x 6 - x 2⟫ * (enR0 F (th x) * (1 - lam x) - 1 + th x + ((1 - lam x) + enKa x) / D4 x)) =
      ⟪F.N 8, x 6 - x 2⟫ * (ys F * (enR0 F (th x) * (1 - lam x) - 1 + th x + ((1 - lam x) + enKa x) / D4 x)) := by ring
  linarith

theorem scD_of_2 (c : Ctx2 x F s t) : ScD (sdOf x) := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hdl := dlt_zero_2 c
  have hP := PP_pos_2 c
  have hys : pp x ≤ ys F := c.R.1
  have hd0 : enD0 x = QQ x / (pp x * PP x) := by unfold enD0; rw [hdl]; simp
  have g5 := good_side (c := lam x) (e := e5 x) (Q' := QQ x - D5 x * dlt x) (S := D5 x * PP x - dlt x)
    (q5_pos W) W.H.lamp hp0 hys (by have := scD_n6_2 c; unfold C5 at this; linarith)
    (fun y hy hyp => (c.C.avoid y hy hyp (lt_of_lt_of_le hyp hys)).1)
  have g4 := good_side (c := 1 - lam x) (e := e4 x) (Q' := QQ x - D4 x * dlt x) (S := D4 x * PP x - dlt x)
    (q4_pos W) (by linarith [W.H.lam1]) hp0 hys (by have := scD_n8_2 c; unfold C4 at this; linarith)
    (fun y hy hyp => (c.C.avoid y hy hyp (lt_of_lt_of_le hyp hys)).2)
  rw [hdl] at g5 g4
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact div_pos (WallEdges.L5_pos F W.H.hhp W.H.hwall) (WallEdges.F5_pos F W.H.hhp)
  · exact div_pos (WallEdges.L4_pos F W.H.hO W.H.hR) (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC)
  · show D5 x ≤ enD0 x
    rw [hd0, le_div_iff₀ (mul_pos hp0 hP)]; nlinarith [g5]
  · show D4 x ≤ enD0 x
    rw [hd0, le_div_iff₀ (mul_pos hp0 hP)]; nlinarith [g4]

/-! ## pure real algebra -/


/-- (3) `Q <= u λ θ`, `Q <= η B0`, (6) `m u <= p d0 (R0 + σ)`.
NEEDS: `A83.sc_q`, `sc10_k23` ported (they call `sc6_of`; use `reg2_of`). -/
private theorem sc8q_2 (c : Ctx2 x F s t) : (sdOf x).Q ≤ (sdOf x).u * (sdOf x).lam * (sdOf x).θ ∧
    (sdOf x).Q ≤ (1 - (sdOf x).lam) * (sdOf x).B0 ∧
    (sdOf x).m * (sdOf x).u ≤ (sdOf x).p * (sdOf x).d0 * ((sdOf x).R0 + (1 - (sdOf x).θ)) :=
  ⟨(sc_q2 c).1, (sc_q2 c).2, sc10_k3_2 c⟩

/-- tangent caps (8): `0 < D4, D5 <= d0`.  NEEDS: port of `A83.scD_of` (uses `A82.wallM_facings`, which needs `V > U`;
the n6/n8 facings at `M` do not: re-derive from the quad relation, as in `wallM_facings`). -/
private theorem scD2 (c : Ctx2 x F s t) : ScD (sdOf x) := scD_of_2 c

/-- `a > 1` is `v < p`: `a - 1 = F4 (p - v)`. -/
private theorem v_lt_p (c : Ctx2 x F s t) : (sdOf x).v < (sdOf x).p := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have eV : WallEdges.F4 x * A57.enV4 x = 1 - WallEdges.L4 x := by
    unfold A57.enV4; field_simp
  have hA : oblX0 x 4 = WallEdges.L4 x + A54.pp x * WallEdges.F4 x := by
    unfold WallEdges.L4 A54.pp; ring
  have ha1 : 1 - oblX0 x 4 = WallEdges.F4 x * (A57.enV4 x - A54.pp x) := by
    rw [hA]; linear_combination -eV
  have h1 := c.ha
  show A57.enV4 x < A54.pp x
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hF4.le (sub_nonneg.2 hc)]

/-- the three depth gaps at `M`, raw form (`bridge52/62/42` of A83 with `Ctx2`, then `gaps_vu`). -/
private theorem raw_gaps2 (c : Ctx2 x F s t) :
    0 < ⟪x 5 - x 2, x 4 - x 0⟫ ∧ ⟪x 5 - x 2, x 4 - x 0⟫ < ⟪x 6 - x 2, x 4 - x 0⟫ ∧
      ⟪x 5 - x 2, x 4 - x 0⟫ < ⟪x 4 - x 2, x 4 - x 0⟫ := by
  have a := scA_of_2 c
  have b := reg2_of c
  obtain ⟨q1, q2, k3⟩ := sc8q_2 c
  have d := scD2 c
  have hvp := v_lt_p c
  have hF := DD_pos F
  obtain ⟨c1, c2, c3⟩ := gaps_vu (sdOf x).D5 (sdOf x).D4 a.hp a.hm a.hκ0 a.hκm a.hmL a.hθ0 a.hθ1 a.hd0 a.hR0
    b.hv hvp b.hu1 (b.hv0v.trans (b.hv01.trans b.hu1)) b.hv0 b.e1 b.e2 a.eP a.eQ a.eR a.eB0 a.eL q1 q2
    k3 d.d5 d.d5d d.d4 d.d4d
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have e5 : WallEdges.F5 x * ((sdOf x).Q - (sdOf x).D5 * (sdOf x).L) =
      ((sdOf x).Q - (sdOf x).D5 * (sdOf x).L) / ((sdOf x).u + (sdOf x).D5) := by
    rw [F5_eq_2 c]; ring
  have e4 : WallEdges.F4 x * ((sdOf x).Q - (sdOf x).D4 * (sdOf x).L + (sdOf x).R * (sdOf x).B0) =
      ((sdOf x).Q - (sdOf x).D4 * (sdOf x).L + (sdOf x).R * (sdOf x).B0) / ((sdOf x).v + (sdOf x).D4) := by
    rw [F4_eq_2 c]; ring
  have hc : 0 < WallEdges.F4 x * DD x := mul_pos hF4 hF
  rw [bridge52_2 c, bridge62_2 c, bridge42_2 c, e5, e4]
  exact ⟨mul_pos hc (div_pos c1 (by linarith [d.d5, b.hu1])), mul_lt_mul_of_pos_left c2 hc, mul_lt_mul_of_pos_left c3 hc⟩

/-- `z6 - z0 > 0` at `M`, computed directly (replaces the use of `z_rim2`, which is FALSE on the pool):
`<x6 - x0, M> = F4 (DD B0 + v H' - R θ DD)`, `H' = |x0-x2|^2 >= θ DD` (`χ`). -/
theorem z60_pos2 (c : Ctx2 x F s t) : 0 < ⟪x 6 - x 0, x 4 - x 0⟫ := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hD := DD_pos F
  have hdl := dlt_zero_2 c
  have A := scA_of_2 c
  have hv : 0 < enV4 x := (reg2_of c).hv
  have hκ0 : 0 ≤ enKa x := A.hκ0
  have hth1 : th x < 1 := A.hθ1
  have hc : chi x = th x * DD x := by unfold th; field_simp
  have hI : th x * DD x ≤ ⟪x 0 - x 2, x 0 - x 2⟫ := by have := c.χ; linarith
  have hb : ⟪x 6 - x 2, x 4 - x 0⟫ = WallEdges.F4 x * DD x * (enV4 x * (1 - th x) + enKa x) := bridge62_2 c
  have e : ⟪x 6 - x 0, x 4 - x 0⟫ = ⟪x 6 - x 2, x 4 - x 0⟫ - ⟪x 0 - x 2, x 4 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have iIW : ⟪x 0 - x 2, WallEdges.Wv x⟫ = 0 := by rw [WallEdges.haW x, hdl]; simp
  have iIE : ⟪x 0 - x 2, x 6 - x 2⟫ = th x * DD x := by rw [real_inner_comm, WallEdges.haE x, hc]
  have e2 : ⟪x 0 - x 2, x 4 - x 0⟫ = (WallEdges.L4 x - 1) * ⟪x 0 - x 2, x 0 - x 2⟫ +
      (WallEdges.K4 x - WallEdges.L4 x + 1) * (th x * DD x) := by
    rw [vecM_2 c]
    simp only [inner_add_right, real_inner_smul_right, iIW, iIE]; ring
  have e4a : WallEdges.L4 x - 1 = -(WallEdges.F4 x * enV4 x) := by unfold enV4; field_simp; ring
  have e4b : WallEdges.K4 x - WallEdges.L4 x + 1 = WallEdges.F4 x * (enV4 x + enKa x) := by
    unfold enV4 enKa; field_simp; ring
  rw [e, hb, e2, e4a, e4b]
  have : WallEdges.F4 x * DD x * (enV4 x * (1 - th x) + enKa x) -
      (-(WallEdges.F4 x * enV4 x) * ⟪x 0 - x 2, x 0 - x 2⟫ + WallEdges.F4 x * (enV4 x + enKa x) * (th x * DD x)) =
      WallEdges.F4 x * (enV4 x * (DD x * (1 - th x) + (⟪x 0 - x 2, x 0 - x 2⟫ - th x * DD x)) +
        enKa x * ((1 - th x) * DD x)) := by ring
  rw [this]
  refine mul_pos hF4 ?_
  have h1 : 0 < DD x * (1 - th x) + (⟪x 0 - x 2, x 0 - x 2⟫ - th x * DD x) := by
    nlinarith [mul_pos hD (sub_pos.2 hth1)]
  have := mul_pos hv h1
  nlinarith [mul_nonneg hκ0 (mul_nonneg (sub_pos.2 hth1).le hD.le)]


private theorem lex_dich {a b c : ℝ} (h : ¬ LexPos3 a b c) (h' : ¬ LexPos3 (-a) (-b) (-c)) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  unfold LexPos3 at h h'
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact absurd (Or.inl (neg_pos.2 ha)) h'
  · subst ha
    rcases lt_trichotomy b 0 with hb | hb | hb
    · exact absurd (Or.inr ⟨by simp, Or.inl (neg_pos.2 hb)⟩) h'
    · subst hb
      rcases lt_trichotomy c 0 with hc | hc | hc
      · exact absurd (Or.inr ⟨by simp, Or.inr ⟨by simp, neg_pos.2 hc⟩⟩) h'
      · exact ⟨rfl, rfl, hc⟩
      · exact absurd (Or.inr ⟨rfl, Or.inr ⟨rfl, hc⟩⟩) h
    · exact absurd (Or.inr ⟨rfl, Or.inl hb⟩) h
  · exact absurd (Or.inl ha) h

private theorem n3_self_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, F.N 3⟫ := by
  have h := n3A_pos F
  refine real_inner_self_pos.2 (fun h0 => ?_)
  rw [h0, inner_zero_left] at h; exact lt_irrefl _ h

/-- `σ = -det3 N3 N M`, its square is positive, and the row property (Gram positivity from facet `2`). -/
private theorem rowdetC (F : S0xFac 9 s0x_S24 x) : ∃ σ : ℝ, σ = -det3 (F.N 3) (x 5 - x 0) (x 4 - x 0) ∧ 0 < σ * σ ∧
    ∀ (E : ℝ³) (s0 : ℝ), 0 < s0 * (-⟪F.N 3, E⟫) → 0 < σ * s0 * det3 E (x 5 - x 0) (x 4 - x 0) := by
  have hN3N : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have hN3M : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have hN2N : ⟪F.N 2, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
  have hN2M : ⟪F.N 2, x 4 - x 0⟫ ≠ 0 := by
    rw [F.inner_sub, F.zero 2 0 (by decide)]
    have := F.neg 2 4 (by decide); linarith
  have hb0 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 ((H24.SAT.inj_of_fac F).ne (by decide)))
  have hG0 := Minimality.A50.gamma_pos (x 4 - x 0) (x 5 - x 0) (F.N 2) hN2N hN2M hb0
  have hGp : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ * ⟪x 4 - x 0, x 4 - x 0⟫ -
      ⟪x 5 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 4 - x 0⟫ := by
    have := real_inner_comm (x 5 - x 0) (x 4 - x 0)
    rw [this] at hG0; linarith
  refine ⟨-det3 (F.N 3) (x 5 - x 0) (x 4 - x 0), rfl, ?_, ?_⟩
  · have h := Minimality.A50.det_row (F.N 3) (x 5 - x 0) (x 4 - x 0) (F.N 3) hN3N hN3M
    have : (-det3 (F.N 3) (x 5 - x 0) (x 4 - x 0)) * (-det3 (F.N 3) (x 5 - x 0) (x 4 - x 0)) =
        ⟪F.N 3, F.N 3⟫ * (⟪x 5 - x 0, x 5 - x 0⟫ * ⟪x 4 - x 0, x 4 - x 0⟫ -
          ⟪x 5 - x 0, x 4 - x 0⟫ * ⟪x 5 - x 0, x 4 - x 0⟫) := by rw [← h]; ring
    rw [this]; exact mul_pos (n3_self_pos F) hGp
  · intro E s0 hs
    exact Minimality.A50.det_pos _ _ _ _ s0 hGp
      (Minimality.A50.det_row E (x 5 - x 0) (x 4 - x 0) (F.N 3) hN3N hN3M) hs

/-- strict `V < U`: `n3(x6 - x2) < 0` (else `u = v0 = v = 1` and `p <= y* = 1`, contradicting `v < p`). -/
private theorem vu_strict (c : Ctx2 x F s t) : ⟪F.N 3, x 6 - x 2⟫ < 0 := by
  by_contra hc; push Not at hc
  have he : ⟪F.N 3, x 6 - x 2⟫ = 0 := le_antisymm c.hV hc
  have W := A54.wd_of A54.psiPos c.N
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have hom := en_om F
  have hua := en_ua W
  have hl0 := W.H.lamp
  have hu : enU x = 1 := by
    have : enU x * ⟪F.N 3, x 0 - x 2⟫ = ⟪F.N 3, x 0 - x 2⟫ := by rw [hua, hom, he]; ring
    exact mul_right_cancel₀ ha.ne' (by rw [this]; ring)
  have hys : ys F = 1 := by
    unfold ys s3 Jv sJ
    rw [inner_sub_right, real_inner_smul_right, hom, he]
    simp only [mul_zero, sub_zero]
    exact div_self ha.ne'
  have hp1 : pp x ≤ 1 := by rw [← hys]; exact c.R.1
  have hvp := v_lt_p c
  have e2 := (reg2_of c).e2
  have hv0 : (sdOf x).v0 = 1 := by
    show WallEdges.lam x * enU x / (enU x - (1 - WallEdges.lam x)) = 1
    rw [hu]
    have : (1:ℝ) - (1 - WallEdges.lam x) = WallEdges.lam x := by ring
    rw [this, mul_one, div_self hl0.ne']
  rw [hv0] at e2
  have e3 : enRR x = enV4 x + enKa x := rfl
  have e4 : (sdOf x).u = 1 := hu
  rw [e4] at e2
  have e5 : (sdOf x).R = enV4 x + enKa x := e3
  have e6 : (sdOf x).κ = enKa x := rfl
  rw [e5, e6] at e2
  have hv1 : enV4 x = 1 := by linarith
  have : (sdOf x).v = enV4 x := rfl
  have : (sdOf x).p = pp x := rfl
  linarith

private theorem fac_lex (c : Ctx2 x F s t) : ∀ t : Fin 9,
    LexPos3 (if patC t then ⟪F.N t, x 4 - x 0⟫ else -⟪F.N t, x 4 - x 0⟫)
      (if patC t then ⟪F.N t, x 5 - x 0⟫ else -⟪F.N t, x 5 - x 0⟫)
      (if patC t then ⟪F.N t, F.N 3⟫ else -⟪F.N t, F.N 3⟫) := by
  have hCR := c.N.1
  have hq := c.N.2.1
  have hr := c.N.2.2.1
  have hs : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have NL : ∀ k : Fin 9, ⟪F.N k, x 3 - x 0⟫ = s * ⟪F.N k, x 4 - x 0⟫ + t * ⟪F.N k, x 5 - x 0⟫ := by
    intro k; rw [hx3, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h6N : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
    rw [F.inner_sub, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]
  have e6 : s * ⟪F.N 6, x 4 - x 0⟫ = (1 - t) * ⟪F.N 6, x 5 - x 0⟫ := by
    have h := NL 6
    rw [F.inner_sub, F.zero 6 3 (by decide)] at h
    have h' : ⟪F.N 6, x 5 - x 0⟫ = -F.f 6 (x 0) := by
      rw [F.inner_sub, F.zero 6 5 (by decide)]; ring
    linarith
  have h6M : 0 < ⟪F.N 6, x 4 - x 0⟫ := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg hs.le (neg_nonneg.2 h), mul_pos (sub_pos.2 c.ht) h6N]
  have h8M : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
    rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]
  have m0 : ⟪F.N 0, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 4 (by decide)]
  have m1 : ⟪F.N 1, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 4 (by decide)]
  have m2 : ⟪F.N 2, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
  have m3 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]; ring
  have n3 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 5 (by decide)]; ring
  have m4 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; ring
  have n4 : ⟪F.N 4, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
  have m5 : ⟪F.N 5, x 4 - x 0⟫ < 0 := by
    have hM : ⟪F.N 5, x 4 - x 0⟫ = (oblX0 x 4 - 1) * F.f 5 (x 0) := by
      rw [F.inner_sub, f5_obl F 4]; ring
    rw [hM]; nlinarith [F.neg 5 0 (by decide), c.ha]
  obtain ⟨h7M, -⟩ := HB.hB_of_core hCR hq hr
  have g3 := n3_self_pos F
  intro k
  fin_cases k
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact Or.inl (neg_pos.2 m0)
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact Or.inl (neg_pos.2 m1)
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact Or.inl (neg_pos.2 m2)
  · rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]; exact Or.inr ⟨m3, Or.inr ⟨n3, g3⟩⟩
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    exact Or.inr ⟨neg_eq_zero.2 m4, Or.inl (neg_pos.2 n4)⟩
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; exact Or.inl (neg_pos.2 m5)
  · rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]; exact Or.inl h6M
  · rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]; exact Or.inl h7M
  · rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]; exact Or.inl h8M

/-- `x4 - x6` is not orthogonal to all of `M, N, n3` (their determinant is nonzero). -/
private theorem trich46 (F : S0xFac 9 s0x_S24 x) :
    LexPos3 ⟪x 4 - x 6, x 4 - x 0⟫ ⟪x 4 - x 6, x 5 - x 0⟫ ⟪x 4 - x 6, F.N 3⟫ ∨
    LexPos3 ⟪x 6 - x 4, x 4 - x 0⟫ ⟪x 6 - x 4, x 5 - x 0⟫ ⟪x 6 - x 4, F.N 3⟫ := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have e : ∀ w : ℝ³, ⟪x 6 - x 4, w⟫ = -⟪x 4 - x 6, w⟫ := fun w => by
    rw [← inner_neg_left, neg_sub]
  rw [e, e, e] at h2
  obtain ⟨a0, a1, a2⟩ := lex_dich h1 h2
  obtain ⟨σ, hσ, hσ2, -⟩ := rowdetC F
  have hD : det3 (x 4 - x 0) (x 5 - x 0) (F.N 3) ≠ 0 := by
    have : det3 (x 4 - x 0) (x 5 - x 0) (F.N 3) = σ := by
      rw [hσ]; simp only [det3_expand, PiLp.sub_apply]; ring
    rw [this]; intro h0; rw [h0] at hσ2; simp at hσ2
  have hz := eq_zero_of_inner3 hD (by rw [real_inner_comm]; exact a0) (by rw [real_inner_comm]; exact a1)
    (by rw [real_inner_comm]; exact a2)
  exact (H24.SAT.inj_of_fac F).ne (show (4 : Fin 7) ≠ 6 by decide) (sub_eq_zero.1 hz)

/-- determinant rows over base `04` (heights `K6 > K2 > K5 > K0 = K4 = 0`, `V < U < 1`). -/
private theorem dets_case1 (c : Ctx2 x F s t) : ∃ sg : ℝ,
    LexPos3 (-(sg * det3 (x 5 - x 0) (x 0 - x 4) (x 4 - x 0))) (-(sg * det3 (x 5 - x 0) (x 0 - x 4) (x 5 - x 0)))
      (-(sg * det3 (x 5 - x 0) (x 0 - x 4) (F.N 3))) ∧
    LexPos3 (-(sg * det3 (x 2 - x 5) (x 0 - x 4) (x 4 - x 0))) (-(sg * det3 (x 2 - x 5) (x 0 - x 4) (x 5 - x 0)))
      (-(sg * det3 (x 2 - x 5) (x 0 - x 4) (F.N 3))) ∧
    LexPos3 (-(sg * det3 (x 6 - x 2) (x 0 - x 4) (x 4 - x 0))) (-(sg * det3 (x 6 - x 2) (x 0 - x 4) (x 5 - x 0)))
      (-(sg * det3 (x 6 - x 2) (x 0 - x 4) (F.N 3))) ∧
    LexPos3 (sg * det3 (x 4 - x 6) (x 0 - x 4) (x 4 - x 0)) (sg * det3 (x 4 - x 6) (x 0 - x 4) (x 5 - x 0))
      (sg * det3 (x 4 - x 6) (x 0 - x 4) (F.N 3)) := by
  obtain ⟨σ, hσ, hσ2, hrow⟩ := rowdetC F
  have e1 : ∀ u : ℝ³, det3 u (x 0 - x 4) (x 4 - x 0) = 0 := fun u => by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have e2 : ∀ u : ℝ³, det3 u (x 0 - x 4) (x 5 - x 0) = det3 u (x 5 - x 0) (x 4 - x 0) := fun u => by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have e3 : det3 (x 5 - x 0) (x 0 - x 4) (x 5 - x 0) = 0 := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have e4 : det3 (x 5 - x 0) (x 0 - x 4) (F.N 3) = σ := by
    rw [hσ]; simp only [det3_expand, PiLp.sub_apply]; ring
  have nE1 : ⟪F.N 3, x 2 - x 5⟫ = F.f 3 (x 2) := by
    rw [F.inner_sub, F.zero 3 5 (by decide)]; ring
  have nE3 : ⟪F.N 3, x 4 - x 6⟫ = -F.f 3 (x 6) := by
    rw [F.inner_sub, F.zero 3 4 (by decide)]; ring
  have nf2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have nf6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have hV := vu_strict c
  refine ⟨-σ, ?_, ?_, ?_, ?_⟩
  · refine Or.inr ⟨by rw [e1]; ring, Or.inr ⟨by rw [e3]; ring, ?_⟩⟩
    rw [e4]; nlinarith
  · refine Or.inr ⟨by rw [e1]; ring, Or.inl ?_⟩
    rw [e2]; have := hrow (x 2 - x 5) 1 (by rw [nE1]; linarith); linarith
  · refine Or.inr ⟨by rw [e1]; ring, Or.inl ?_⟩
    rw [e2]; have := hrow (x 6 - x 2) 1 (by linarith); linarith
  · refine Or.inr ⟨by rw [e1]; ring, Or.inl ?_⟩
    rw [e2]; have := hrow (x 4 - x 6) (-1) (by rw [nE3]; linarith); linarith

/-- `u > 1 >= v` (strict `V < U` gives `u > 1`). -/
private theorem u_gt_v (c : Ctx2 x F s t) : (sdOf x).v < (sdOf x).u := by
  have W := A54.wd_of A54.psiPos c.N
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have hom := en_om F
  have hua := en_ua W
  have hl0 := W.H.lamp
  have he := vu_strict c
  have hu1 : 1 < enU x := by
    have : enU x * ⟪F.N 3, x 0 - x 2⟫ = ⟪F.N 3, x 0 - x 2⟫ - lam x * ⟪F.N 3, x 6 - x 2⟫ := by
      rw [hua, hom]
    nlinarith [mul_pos hl0 (neg_pos.2 he)]
  have r := reg2_of c
  have : (sdOf x).u = enU x := rfl
  linarith [r.hv0v, r.hv01]

/-- determinant rows over base `26` (heights `K4 > K0 > K5 > 0`; the tilt `kε` of Astra becomes lex level 3). -/
private theorem dets_case2 (c : Ctx2 x F s t) : ∃ sg : ℝ,
    LexPos3 (-(sg * det3 (x 5 - x 0) (x 6 - x 2) (x 4 - x 0))) (-(sg * det3 (x 5 - x 0) (x 6 - x 2) (x 5 - x 0)))
      (-(sg * det3 (x 5 - x 0) (x 6 - x 2) (F.N 3))) ∧
    LexPos3 (-(sg * det3 (x 2 - x 5) (x 6 - x 2) (x 4 - x 0))) (-(sg * det3 (x 2 - x 5) (x 6 - x 2) (x 5 - x 0)))
      (-(sg * det3 (x 2 - x 5) (x 6 - x 2) (F.N 3))) ∧
    LexPos3 (sg * det3 (x 4 - x 6) (x 6 - x 2) (x 4 - x 0)) (sg * det3 (x 4 - x 6) (x 6 - x 2) (x 5 - x 0))
      (sg * det3 (x 4 - x 6) (x 6 - x 2) (F.N 3)) ∧
    LexPos3 (-(sg * det3 (x 0 - x 4) (x 6 - x 2) (x 4 - x 0))) (-(sg * det3 (x 0 - x 4) (x 6 - x 2) (x 5 - x 0)))
      (-(sg * det3 (x 0 - x 4) (x 6 - x 2) (F.N 3))) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hp := scA_of_2 c
  have hr := reg2_of c
  have hd := scD2 c
  have hgap := u_gt_v c
  -- basis `Wv, I = x0 - x2, E = x6 - x2`
  set Dl : ℝ := det3 (WallEdges.Wv x) (x 0 - x 2) (x 6 - x 2) with hDl
  have hDl2 : Dl = -((pp x + WallEdges.mm x + WallEdges.hh x) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) := by
    have hA : x 0 - x 2 = (1 : ℝ) • (x 0 - x 1) + (-1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
    have hE : x 6 - x 2 = (0 : ℝ) • (x 0 - x 1) + (-1 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) := by module
    rw [hDl, det3_cc (WallEdges.Wv_rep F) hA hE]; unfold pp; ring
  have hZ : 0 < pp x + WallEdges.mm x + WallEdges.hh x := by
    have h1 : 0 < pp x := hp.hp
    have h2 : 0 < WallEdges.mm x := hp.hm
    have h3 := WallEdges.hh_pos F W.H.hO W.H.hR
    linarith
  have hDl0 : 0 < Dl * Dl := by
    have hne : Dl ≠ 0 := by
      rw [hDl2]; exact neg_ne_zero.2 (mul_ne_zero hZ.ne' (det3_e026_ne F))
    exact mul_self_pos.2 hne
  have key : ∀ (u v : ℝ³) (uw ui ue vw vi ve : ℝ),
      u = uw • WallEdges.Wv x + ui • (x 0 - x 2) + ue • (x 6 - x 2) →
      v = vw • WallEdges.Wv x + vi • (x 0 - x 2) + ve • (x 6 - x 2) →
      det3 u (x 6 - x 2) v = -(uw * vi - ui * vw) * Dl := by
    intro u v uw ui ue vw vi ve hu hv
    have hE : x 6 - x 2 = (0 : ℝ) • WallEdges.Wv x + (0 : ℝ) • (x 0 - x 2) + (1 : ℝ) • (x 6 - x 2) := by module
    rw [hDl, det3_cc hu hE hv]; ring
  have rM := vecM_2 c
  have r4 := vec4_2 c
  have r5 := vec5_2 c
  have hN : x 5 - x 0 = WallEdges.F5 x • WallEdges.Wv x + (WallEdges.L5 x - 1) • (x 0 - x 2) + (0 : ℝ) • (x 6 - x 2) := by
    rw [show x 5 - x 0 = (x 5 - x 2) - (x 0 - x 2) by abel, r5]; module
  have h25 : x 2 - x 5 = (-WallEdges.F5 x) • WallEdges.Wv x + (-WallEdges.L5 x) • (x 0 - x 2) + (0 : ℝ) • (x 6 - x 2) := by
    rw [show x 2 - x 5 = -(x 5 - x 2) by abel, r5]; module
  have h46 : x 4 - x 6 = WallEdges.F4 x • WallEdges.Wv x + WallEdges.L4 x • (x 0 - x 2) +
      (WallEdges.K4 x - WallEdges.L4 x) • (x 6 - x 2) := by
    rw [show x 4 - x 6 = (x 4 - x 2) - (x 6 - x 2) by abel, r4]; module
  have h04 : x 0 - x 4 = (-WallEdges.F4 x) • WallEdges.Wv x + (1 - WallEdges.L4 x) • (x 0 - x 2) +
      (WallEdges.L4 x - WallEdges.K4 x - 1) • (x 6 - x 2) := by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, rM]; module
  -- scalar facts
  have e1 : 1 - WallEdges.L4 x = WallEdges.F4 x * (sdOf x).v := by
    show 1 - WallEdges.L4 x = WallEdges.F4 x * ((1 - WallEdges.L4 x) / WallEdges.F4 x); field_simp
  have e2 : 1 - WallEdges.L5 x = WallEdges.F5 x * (sdOf x).u := by
    show 1 - WallEdges.L5 x = WallEdges.F5 x * ((1 - WallEdges.L5 x) / WallEdges.F5 x); field_simp
  have e3 : WallEdges.L5 x = WallEdges.F5 x * (sdOf x).D5 := by
    show WallEdges.L5 x = WallEdges.F5 x * (WallEdges.L5 x / WallEdges.F5 x); field_simp
  have P0 : 0 < WallEdges.F5 x * (1 - WallEdges.L4 x) + WallEdges.F4 x * WallEdges.L5 x := by
    rw [e1, e3]
    have := mul_pos (mul_pos hF4 hF5) (add_pos hr.hv hd.d5)
    nlinarith
  have Q0 : 0 < WallEdges.F4 x * (1 - WallEdges.L5 x) - WallEdges.F5 x * (1 - WallEdges.L4 x) := by
    rw [e1, e2]
    have := mul_pos (mul_pos hF4 hF5) (sub_pos.2 hgap)
    nlinarith
  have hk0 : ∀ u : ℝ³, det3 u (x 6 - x 2) (x 4 - x 0) = det3 u (x 6 - x 2) (x 4 - x 0) := fun _ => rfl
  have k3 := key (x 4 - x 6) (x 4 - x 0) _ _ _ _ _ _ h46 rM
  have k0 := key (x 5 - x 0) (x 4 - x 0) _ _ _ _ _ _ hN rM
  have k1 := key (x 2 - x 5) (x 4 - x 0) _ _ _ _ _ _ h25 rM
  have k4 := key (x 0 - x 4) (x 5 - x 0) _ _ _ _ _ _ h04 hN
  have z0 : det3 (x 0 - x 4) (x 6 - x 2) (x 4 - x 0) = 0 := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have z1 : det3 (x 5 - x 0) (x 6 - x 2) (x 5 - x 0) = 0 := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have z2 : det3 (x 2 - x 5) (x 6 - x 2) (x 5 - x 0) = det3 (x 2 - x 5) (x 6 - x 2) (x 5 - x 0) := rfl
  refine ⟨Dl, ?_, ?_, ?_, ?_⟩
  · refine Or.inl ?_
    rw [k0]; nlinarith [mul_pos hDl0 Q0]
  · refine Or.inl ?_
    rw [k1]; nlinarith [mul_pos hDl0 P0]
  · refine Or.inl ?_
    rw [k3]; nlinarith [mul_pos hDl0 hF4]
  · refine Or.inr ⟨by rw [z0]; ring, Or.inl ?_⟩
    rw [k4]; nlinarith [mul_pos hDl0 Q0]

/-- first-component depth facts at `M` assembled from `raw_gaps2`, `z_rim2`, `|M|^2 > 0`. -/
private theorem depth_first (c : Ctx2 x F s t) :
    0 < ⟪x 6 - x 2, x 4 - x 0⟫ ∧ 0 < ⟪x 6 - x 5, x 4 - x 0⟫ ∧ 0 < ⟪x 6 - x 0, x 4 - x 0⟫ ∧
    0 < ⟪x 4 - x 2, x 4 - x 0⟫ - ⟪x 5 - x 2, x 4 - x 0⟫ ∧ 0 < ⟪x 4 - x 5, x 4 - x 0⟫ ∧
    0 < ⟪x 4 - x 0, x 4 - x 0⟫ ∧ 0 < ⟪x 4 - x 2, x 4 - x 0⟫ := by
  obtain ⟨g1, g2, g3⟩ := raw_gaps2 c
  have hM : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := by
    have hx := Minimality.H24.SAT.inj_of_fac F
    exact real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have e60 : ⟪x 6 - x 0, x 4 - x 0⟫ = ⟪x 6 - x 2, x 4 - x 0⟫ + ⟪x 2 - x 1, x 4 - x 0⟫ - ⟪x 0 - x 1, x 4 - x 0⟫ := by
    rw [← inner_add_left, ← inner_sub_left]; congr 1; abel
  have e65 : ⟪x 6 - x 5, x 4 - x 0⟫ = ⟪x 6 - x 2, x 4 - x 0⟫ - ⟪x 5 - x 2, x 4 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have e45 : ⟪x 4 - x 5, x 4 - x 0⟫ = ⟪x 4 - x 2, x 4 - x 0⟫ - ⟪x 5 - x 2, x 4 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  refine ⟨by linarith, by rw [e65]; linarith, z60_pos2 c, by linarith, by rw [e45]; linarith, hM,
    by linarith⟩

/-- **the wall with `V <= U`, `s, t < 1`, `a > 1`** -/
theorem wall_vu_agt (c : Ctx2 x F s t) : Gen.SplitAny F := by
  obtain ⟨hz62, hz65, hz60, hz45', hz45, hz40, hz42⟩ := depth_first c
  have hf := fac_lex c
  have lp : ∀ {a : ℝ}, 0 < a → ∀ b d : ℝ, LexPos3 a b d := fun h _ _ => Or.inl h
  rcases trich46 F with h | h
  · -- z4 > z6 : base 04, corner 6
    obtain ⟨sg, g0, g1, g2, g3⟩ := dets_case1 c
    refine splitC1 F (x 4 - x 0) (x 5 - x 0) (F.N 3) sg hf ?_ ?_ ?_ h g0 g1 g2 g3
    · exact lp hz60 _ _
    · exact lp hz65 _ _
    · exact lp hz62 _ _
  · -- z6 > z4 : base 26, corner 4
    obtain ⟨sg, g0, g1, g3, g4⟩ := dets_case2 c
    refine splitC2 F (x 4 - x 0) (x 5 - x 0) (F.N 3) sg hf ?_ ?_ ?_ h g0 g1 g3 g4
    · exact lp hz40 _ _
    · exact lp hz45 _ _
    · exact lp hz42 _ _


/-- **The wall remainder** after A92: `V <= U` with `a <= 1` or `s >= 1` or `t >= 1`. -/
def ResRefl6 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), N2Hyp x F s t →
  Cover11 (B5 x) (B4 x) (pp x) (ys F) →
  Residue12 (QQ x) (WallEdges.dlt x) (PP x) (pp x) (ys F) (D5 x) (WallEdges.lam x) (e5 x) (D4 x) (1 - WallEdges.lam x) (e4 x) →
  ¬ StrictTan x F → ⟪x 0, Tie236.Vv x⟫ = ⟪x 2, Tie236.Vv x⟫ →
  WallEdges.chi x ≤ ⟪x 0 - x 2, x 0 - x 2⟫ →
  ⟪F.N 3, x 6 - x 2⟫ ≤ 0 → (oblX0 x 4 ≤ 1 ∨ 1 ≤ s ∨ 1 ≤ t) → False

theorem resRefl5_of (h : ResRefl6) : A90.ResRefl5 := by
  intro x F s t hN hC h12 hS hd hχ hV
  by_cases hs : s < 1
  · by_cases ht : t < 1
    · by_cases ha : 1 < oblX0 x 4
      · exact A48b.noSplit_of_dom F hN.1 (wall_vu_agt ⟨hN, hC, h12, hd, hχ, hV, hs, ht, ha⟩)
      · exact h x F s t hN hC h12 hS hd hχ hV (Or.inl (not_lt.1 ha))
    · exact h x F s t hN hC h12 hS hd hχ hV (Or.inr (Or.inr (not_lt.1 ht)))
  · exact h x F s t hN hC h12 hS hd hχ hV (Or.inr (Or.inl (not_lt.1 hs)))

end Minimality.A92
