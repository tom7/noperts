module

public import Minimality.Type24PinchBand

/-!
# Type24PinchGeneral

General PIV "pinch upper" and "pinch lower" region theorems off the `P126` stratum
(`OB1-A163-REFEREE.md` sections 2–3):

- `D y := (y 4 1 + y 4 2) * (1 - y 5 0) - (y 5 1 + y 5 2) * (1 - y 4 0)`
- `S1 y := y 3 2 * (1 - y 4 0) + y 3 0 * y 4 2`
- `S1' y := y 3 1 * (1 - y 5 0) + y 3 0 * y 5 1`
- `U y G := y 4 1 * (G 1 1 - G 1 2) - y 4 2 * (G 2 2 - G 1 2) - (1 - y 4 0) * (G 0 1 - G 0 2)`
- `L y G := y 5 2 * (G 2 2 - G 1 2) - y 5 1 * (G 1 1 - G 1 2) - (1 - y 5 0) * (G 0 2 - G 0 1)`

Key improvements over the referee note:
1. `R4 > 0` (`a4 + b4 + c4 - 1 > 0`, facet 4 `{0, 4, 6}` at `2`) and
   `R3 > 0` (`-a3 * (sg4 - sg3) - (a4 - a3) * (1 - sg3) > 0`, facet 7 `{2, 3, 6}` at `4`)
   hold on all of `S0xFac 9 s0x_S24 x`.
2. `R2 > 0` (`a4 * sg3 - a3 * sg4 > 0`) follows from `S0xFac 9 s0x_S24 x` + `0 ≤ D y`.
   Thus `R2`, `R3`, `R4` are proved and dropped as hypotheses.
3. Using the resolving direction `d1 := ![1, -1, 0]` (`y 0 - y 2`) for `q0 = ρ + ε • d1`
   avoids `CbarIn` / `0 < b3 + c3 - 1` completely.
4. `pinchLower` (`D ≤ 0`) is obtained from `pinchUpper` by `pi24` transport (`sym24`).
5. `Type24PinchBand.pinchBand_016` and `pinchBand_012` on `P126` (`D = 0`) are recovered as
   immediate corollaries (`pinchBand_016_of_general`, `pinchBand_012_of_general`).
6. Explicit rational satisfiability witnesses with `D > 0` (`puWitX`, `puWit_rupert`) and
   `D < 0` (`plWitX`, `plWit_rupert`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.Frame Minimality.CornerEQ
  Minimality.CoverOB1 Minimality.CoverCell Minimality.T24.SAT Minimality.T24.Sym
  Minimality.T24.RimFromSigns Minimality.T24.PinchBand

namespace Minimality.T24.PinchGeneral

/-- Quad-normal difference `D := (b4 + c4)(1 - a5) - (b5 + c5)(1 - a4)`. -/
def pinchD (y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  (y 4 1 + y 4 2) * (1 - y 5 0) - (y 5 1 + y 5 2) * (1 - y 4 0)

/-- Corner-123 `convSet` threshold `S1 := c3 (1 - a4) + a3 c4`. -/
def pinchS1 (y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  y 3 2 * (1 - y 4 0) + y 3 0 * y 4 2

/-- Mirror corner threshold `S1' := b3 (1 - a5) + a3 b5`. -/
def pinchS1' (y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  y 3 1 * (1 - y 5 0) + y 3 0 * y 5 1

/-- Upper pinch-band functional `U(G) := b4 (G11 - G12) - c4 (G22 - G12) - (1 - a4)(G01 - G02)`. -/
def pinchU (y : Fin 7 → Fin 3 → ℝ) (G : Fin 3 → Fin 3 → ℝ) : ℝ :=
  y 4 1 * (G 1 1 - G 1 2) - y 4 2 * (G 2 2 - G 1 2) - (1 - y 4 0) * (G 0 1 - G 0 2)

/-- Lower pinch-band functional `L(G) := c5 (G22 - G12) - b5 (G11 - G12) - (1 - a5)(G02 - G01)`. -/
def pinchL (y : Fin 7 → Fin 3 → ℝ) (G : Fin 3 → Fin 3 → ℝ) : ℝ :=
  y 5 2 * (G 2 2 - G 1 2) - y 5 1 * (G 1 1 - G 1 2) - (1 - y 5 0) * (G 0 2 - G 0 1)

/-- `R2 := a4 (b3 + c3) - a3 (b4 + c4)`. -/
def pinchR2 (y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  y 4 0 * (y 3 1 + y 3 2) - y 3 0 * (y 4 1 + y 4 2)

/-- `R3 := -a3 (sg4 - sg3) - (a4 - a3)(1 - sg3)`. -/
def pinchR3 (y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  -y 3 0 * (y 4 1 + y 4 2 - (y 3 1 + y 3 2)) - (y 4 0 - y 3 0) * (1 - (y 3 1 + y 3 2))

/-- `R4 := a4 + b4 + c4 - 1`. -/
def pinchR4 (y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  y 4 0 + y 4 1 + y 4 2 - 1

/-! ### Frame basis and facet-sign helpers -/

private theorem frameY_basis {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    frameY x 1 0 2 6 1 = 0 ∧
    frameY x 1 0 2 6 0 = ![1, 0, 0] ∧
    frameY x 1 0 2 6 2 = ![0, 1, 0] ∧
    frameY x 1 0 2 6 6 = ![0, 0, 1] := by
  have hinv := Matrix.nonsing_inv_mul (frameE x 1 0 2 6) (isUnit_iff_ne_zero.mpr hE)
  have col_eq : ∀ (k : Fin 7) (e : Fin 3 → ℝ),
      (x k - x 1).ofLp = Matrix.mulVec (frameE x 1 0 2 6) e →
      frameY x 1 0 2 6 k = e := by
    intro k e hk
    have hmul := congr_arg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) hk
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at hmul
    ext c
    simp only [frameY]
    exact congr_fun hmul c
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply col_eq 1 0
    ext c; simp [sub_self]
  · apply col_eq 0 ![1, 0, 0]
    ext c; simp [frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · apply col_eq 2 ![0, 1, 0]
    ext c; simp [frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · apply col_eq 6 ![0, 0, 1]
    ext c; simp [frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem aff_frameY {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) = F.f t (x 1) +
      frameY x 1 0 2 6 i 0 * (F.f t (x 0) - F.f t (x 1)) +
      frameY x 1 0 2 6 i 1 * (F.f t (x 2) - F.f t (x 1)) +
      frameY x 1 0 2 6 i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have hmul : Matrix.mulVec (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) = (x i - x 1).ofLp := by
    simp only [frameY, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hE), Matrix.one_mulVec]
  have hx : x i - x 1 =
      frameY x 1 0 2 6 i 0 • (x 0 - x 1) +
      frameY x 1 0 2 6 i 1 • (x 2 - x 1) +
      frameY x 1 0 2 6 i 2 • (x 6 - x 1) := by
    ext c
    have hc := congr_fun hmul c
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hfn := F.hN t (x i) (x 1)
  have h0 := F.hN t (x 0) (x 1)
  have h2 := F.hN t (x 2) (x 1)
  have h6 := F.hN t (x 6) (x 1)
  rw [hx, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right] at hfn
  rw [← h0, ← h2, ← h6] at hfn
  linarith

private theorem det3_of (u v w : Fin 3 → ℝ) :
    (Matrix.of ![u, v, w]).det =
      u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
        u 2 * (v 0 * w 1 - v 1 * w 0) := by
  simp [Matrix.det_fin_three]; ring

private theorem omega_of (q u v : Fin 3 → ℝ) :
    omega q u v =
      u 0 * (v 1 * q 2 - v 2 * q 1) - u 1 * (v 0 * q 2 - v 2 * q 0) +
        u 2 * (v 0 * q 1 - v 1 * q 0) := by
  simp [omega, Matrix.det_fin_three]; ring

private theorem det3_add (u v q1 q2 : Fin 3 → ℝ) (δ : ℝ) :
    (Matrix.of ![u, v, q1 + δ • q2]).det =
      (Matrix.of ![u, v, q1]).det + δ * (Matrix.of ![u, v, q2]).det := by
  simp only [Matrix.det_fin_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem omega_add (q1 q2 u v : Fin 3 → ℝ) (δ : ℝ) :
    omega (q1 + δ • q2) u v = omega q1 u v + δ * omega q2 u v := by
  simp only [omega, Matrix.det_fin_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem pos_add_smul_of_lex {r0 r1 : ℝ} (h : 0 < r0 ∨ (r0 = 0 ∧ 0 < r1)) :
    ∃ b : ℝ, 0 < b ∧ ∀ δ : ℝ, 0 < δ → δ < b → 0 < r0 + δ * r1 := by
  rcases h with h0 | ⟨rfl, h1⟩
  · by_cases hr1 : 0 ≤ r1
    · exact ⟨1, one_pos, fun δ hδ0 _ => by nlinarith⟩
    · have h1neg : r1 < 0 := lt_of_not_ge hr1
      refine ⟨r0 / (-r1), div_pos h0 (neg_pos.mpr h1neg), fun δ hδ0 hδb => ?_⟩
      have hmul : δ * (-r1) < r0 := (lt_div_iff₀ (neg_pos.mpr h1neg)).mp hδb
      linarith
  · exact ⟨1, one_pos, fun δ hδ0 _ => by simpa using mul_pos hδ0 h1⟩

private theorem general_coords_of_fac {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) {y : Fin 7 → Fin 3 → ℝ}
    (hY : frameY x 1 0 2 6 = y) :
    (0 < y 3 0 ∧ 0 < y 4 0 ∧ 0 < y 5 0) ∧
    (0 < y 3 1 ∧ 0 < y 4 1 ∧ 0 < y 5 1) ∧
    (0 < y 3 2 ∧ 0 < y 4 2 ∧ 0 < y 5 2) ∧
    (0 < y 3 0 + y 3 1 + y 3 2 - 1) ∧
    (0 < pinchR3 y) ∧
    (0 < y 3 0 * (1 - y 5 1 - y 5 2) - y 5 0 * (1 - y 3 1 - y 3 2)) ∧
    (0 < pinchR4 y) ∧
    (0 < y 5 2 * (1 - y 4 0 - y 4 1) + (y 5 0 + y 5 1 - 1) * y 4 2) ∧
    (0 < y 4 2 * y 5 1 - y 4 1 * y 5 2) := by
  have ha_pos : ∀ i : Fin 7, i ∉ s0x_S24 5 → 0 < y i 0 := by
    intro i hi
    have h0 := aff_frameY F hE 5 i
    have z1 := F.zero 5 1 (by decide)
    have z2 := F.zero 5 2 (by decide)
    have z6 := F.zero 5 6 (by decide)
    have n0 := F.neg 5 0 (by decide)
    have ni := F.neg 5 i hi
    rw [hY, z1, z2, z6] at h0
    nlinarith
  have hb_pos : ∀ i : Fin 7, i ∉ s0x_S24 1 → 0 < y i 1 := by
    intro i hi
    have h0 := aff_frameY F hE 1 i
    have z0 := F.zero 1 0 (by decide)
    have z1 := F.zero 1 1 (by decide)
    have z6 := F.zero 1 6 (by decide)
    have n2 := F.neg 1 2 (by decide)
    have ni := F.neg 1 i hi
    rw [hY, z0, z1, z6] at h0
    nlinarith
  have hc_pos : ∀ i : Fin 7, i ∉ s0x_S24 0 → 0 < y i 2 := by
    intro i hi
    have h0 := aff_frameY F hE 0 i
    have z0 := F.zero 0 0 (by decide)
    have z1 := F.zero 0 1 (by decide)
    have z2 := F.zero 0 2 (by decide)
    have n6 := F.neg 0 6 (by decide)
    have ni := F.neg 0 i hi
    rw [hY, z0, z1, z2] at h0
    nlinarith
  have hf7 : ∀ i : Fin 7, i ∉ s0x_S24 7 →
      0 < y 3 0 * (1 - y i 1 - y i 2) - y i 0 * (1 - y 3 1 - y 3 2) := by
    intro i hi
    have a3 := aff_frameY F hE 7 3
    have ai := aff_frameY F hE 7 i
    have z2 := F.zero 7 2 (by decide)
    have z3 := F.zero 7 3 (by decide)
    have z6 := F.zero 7 6 (by decide)
    have n1 := F.neg 7 1 (by decide)
    have ni := F.neg 7 i hi
    rw [hY, z2, z3, z6] at a3
    rw [hY, z2, z6] at ai
    have h0 : y 3 0 * F.f 7 (x 0) = (y 3 0 + y 3 1 + y 3 2 - 1) * F.f 7 (x 1) := by linarith
    have hi' : y 3 0 * F.f 7 (x i) =
        (y 3 0 * (1 - y i 1 - y i 2) - y i 0 * (1 - y 3 1 - y 3 2)) * F.f 7 (x 1) := by
      calc y 3 0 * F.f 7 (x i)
          = y 3 0 * (1 - y i 0 - y i 1 - y i 2) * F.f 7 (x 1) +
              y i 0 * (y 3 0 * F.f 7 (x 0)) := by rw [ai]; ring
        _ = (y 3 0 * (1 - y i 1 - y i 2) - y i 0 * (1 - y 3 1 - y 3 2)) * F.f 7 (x 1) := by
            rw [h0]; ring
    have ha3 : 0 < y 3 0 := ha_pos 3 (by decide)
    nlinarith
  have h70 : 0 < y 3 0 + y 3 1 + y 3 2 - 1 := by
    have := hf7 0 (by decide)
    have hb := (frameY_basis hE).2.1
    rw [hY] at hb
    simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    linarith
  have hR3 : 0 < pinchR3 y := by
    have := hf7 4 (by decide)
    unfold pinchR3
    linarith
  have h75 : 0 < y 3 0 * (1 - y 5 1 - y 5 2) - y 5 0 * (1 - y 3 1 - y 3 2) :=
    hf7 5 (by decide)
  have hR4 : 0 < pinchR4 y := by
    have a4 := aff_frameY F hE 4 4
    have a2 := aff_frameY F hE 4 2
    have z0 := F.zero 4 0 (by decide)
    have z4 := F.zero 4 4 (by decide)
    have z6 := F.zero 4 6 (by decide)
    have n1 := F.neg 4 1 (by decide)
    have n2 := F.neg 4 2 (by decide)
    rw [hY, z0, z4, z6] at a4
    rw [hY, z0, z6] at a2
    have hb2 : y 2 = ![0, 1, 0] := by rw [← hY]; exact (frameY_basis hE).2.2.1
    rw [hb2] at a2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at a2
    have hb4 : 0 < y 4 1 := hb_pos 4 (by decide)
    have hc_eq : y 4 1 * F.f 4 (x 2) = (y 4 0 + y 4 1 + y 4 2 - 1) * F.f 4 (x 1) := by linarith
    unfold pinchR4
    nlinarith
  have hf24 : 0 < y 5 2 * (1 - y 4 0 - y 4 1) + (y 5 0 + y 5 1 - 1) * y 4 2 := by
    have a5 := aff_frameY F hE 2 5
    have a4 := aff_frameY F hE 2 4
    have z0 := F.zero 2 0 (by decide)
    have z2 := F.zero 2 2 (by decide)
    have z5 := F.zero 2 5 (by decide)
    have n1 := F.neg 2 1 (by decide)
    have n4 := F.neg 2 4 (by decide)
    rw [hY, z0, z2, z5] at a5
    rw [hY, z0, z2] at a4
    have hc5 : 0 < y 5 2 := hc_pos 5 (by decide)
    have h6 : y 5 2 * F.f 2 (x 6) = (y 5 0 + y 5 1 + y 5 2 - 1) * F.f 2 (x 1) := by linarith
    have h4' : y 5 2 * F.f 2 (x 4) =
        (y 5 2 * (1 - y 4 0 - y 4 1) + (y 5 0 + y 5 1 - 1) * y 4 2) * F.f 2 (x 1) := by
      calc y 5 2 * F.f 2 (x 4)
          = y 5 2 * (1 - y 4 0 - y 4 1 - y 4 2) * F.f 2 (x 1) +
              y 4 2 * (y 5 2 * F.f 2 (x 6)) := by rw [a4]; ring
        _ = (y 5 2 * (1 - y 4 0 - y 4 1) + (y 5 0 + y 5 1 - 1) * y 4 2) * F.f 2 (x 1) := by
            rw [h6]; ring
    nlinarith
  have h45 : 0 < y 4 2 * y 5 1 - y 4 1 * y 5 2 := by
    have a4 := aff_frameY F hE 3 4
    have a5 := aff_frameY F hE 3 5
    have z0 := F.zero 3 0 (by decide)
    have z4 := F.zero 3 4 (by decide)
    have z5 := F.zero 3 5 (by decide)
    have n1 := F.neg 3 1 (by decide)
    have n2 := F.neg 3 2 (by decide)
    rw [hY, z0, z4] at a4
    rw [hY, z0, z5] at a5
    have helim : (y 5 2 * (1 - y 4 0 - y 4 1) + (y 5 0 + y 5 1 - 1) * y 4 2) * F.f 3 (x 1) +
        (y 4 1 * y 5 2 - y 4 2 * y 5 1) * F.f 3 (x 2) = 0 := by
      calc (y 5 2 * (1 - y 4 0 - y 4 1) + (y 5 0 + y 5 1 - 1) * y 4 2) * F.f 3 (x 1) +
            (y 4 1 * y 5 2 - y 4 2 * y 5 1) * F.f 3 (x 2)
          = y 5 2 * (F.f 3 (x 1) + y 4 0 * (0 - F.f 3 (x 1)) +
              y 4 1 * (F.f 3 (x 2) - F.f 3 (x 1)) + y 4 2 * (F.f 3 (x 6) - F.f 3 (x 1))) -
            y 4 2 * (F.f 3 (x 1) + y 5 0 * (0 - F.f 3 (x 1)) +
              y 5 1 * (F.f 3 (x 2) - F.f 3 (x 1)) + y 5 2 * (F.f 3 (x 6) - F.f 3 (x 1))) := by
              ring
        _ = 0 := by rw [← a4, ← a5]; ring
    nlinarith
  exact ⟨⟨ha_pos 3 (by decide), ha_pos 4 (by decide), ha_pos 5 (by decide)⟩,
    ⟨hb_pos 3 (by decide), hb_pos 4 (by decide), hb_pos 5 (by decide)⟩,
    ⟨hc_pos 3 (by decide), hc_pos 4 (by decide), hc_pos 5 (by decide)⟩,
    h70, hR3, h75, hR4, hf24, h45⟩

private theorem lemmaM_frameY {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (_hE : (frameE x 1 0 2 6).det ≠ 0) {y : Fin 7 → Fin 3 → ℝ}
    (hY : frameY x 1 0 2 6 = y) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧
      (∀ c : Fin 3, y 3 c - y 0 c = s * (y 4 c - y 0 c) + t * (y 5 c - y 0 c)) := by
  obtain ⟨s, t, hs, ht, hst, hdec⟩ := lemmaM_quad_decomp F
  refine ⟨s, t, hs, ht, hst, fun c => ?_⟩
  have hmul : Matrix.mulVec (frameE x 1 0 2 6)⁻¹ (x 3 - x 0).ofLp =
      s • Matrix.mulVec (frameE x 1 0 2 6)⁻¹ (x 4 - x 0).ofLp +
      t • Matrix.mulVec (frameE x 1 0 2 6)⁻¹ (x 5 - x 0).ofLp := by
    have h0 : (x 3 - x 0).ofLp = s • (x 4 - x 0).ofLp + t • (x 5 - x 0).ofLp := by
      ext k
      simp only [PiLp.sub_apply]
      have hk := congr_arg (fun v : ℝ³ => v k) hdec
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk
      exact hk
    rw [h0, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hsub : ∀ i : Fin 7, Matrix.mulVec (frameE x 1 0 2 6)⁻¹ (x i - x 0).ofLp =
      y i - y 0 := by
    intro i
    rw [← hY]
    have hdiff : (x i - x 0).ofLp = (x i - x 1).ofLp - (x 0 - x 1).ofLp := by
      ext k; simp [PiLp.sub_apply]
    rw [hdiff, Matrix.mulVec_sub]
    rfl
  rw [hsub 3, hsub 4, hsub 5] at hmul
  have hc := congr_fun hmul c
  simpa [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hc

/-- `R2 > 0` follows automatically from `S0xFac 9 s0x_S24 x` and `0 ≤ pinchD y`. -/
theorem pinchR2_pos_of_D {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) {y : Fin 7 → Fin 3 → ℝ}
    (hY : frameY x 1 0 2 6 = y) (hD : 0 ≤ pinchD y) :
    0 < pinchR2 y := by
  have ⟨⟨_, ha4, _⟩, ⟨_, hb4, hb5⟩, ⟨_, hc4, hc5⟩, _, hR3, _, hR4, _, _⟩ :=
    general_coords_of_fac F hE hY
  obtain ⟨s, t, hs, ht, _, hydec⟩ := lemmaM_frameY F hE hY
  have hy0 : y 0 = ![1, 0, 0] := by rw [← hY]; exact (frameY_basis hE).2.1
  have ha3_eq : y 3 0 = 1 + s * (y 4 0 - 1) + t * (y 5 0 - 1) := by
    have := hydec 0; rw [hy0] at this; simp at this; linarith
  have hsg3_eq : y 3 1 + y 3 2 = s * (y 4 1 + y 4 2) + t * (y 5 1 + y 5 2) := by
    have h1 := hydec 1; have h2 := hydec 2; rw [hy0] at h1 h2; simp at h1 h2; linarith
  have hid1 : pinchR2 y = pinchR3 y + (y 4 0 - y 3 0) := by
    unfold pinchR2 pinchR3; ring
  have hid2 : pinchR2 y = t * pinchD y + (y 3 1 + y 3 2 - (y 4 1 + y 4 2)) := by
    unfold pinchR2 pinchD
    rw [ha3_eq, hsg3_eq]
    ring
  have hid3 : y 4 0 * (t * pinchD y) + (1 - y 4 0) * pinchR3 y =
      (y 4 0 - y 3 0) * pinchR4 y := by
    unfold pinchD pinchR3 pinchR4
    rw [ha3_eq, hsg3_eq]
    ring
  by_cases ha4_lt : y 4 0 < 1
  · have hpos : 0 < (y 4 0 - y 3 0) * pinchR4 y := by
      rw [← hid3]
      have h1 : 0 ≤ y 4 0 * (t * pinchD y) := mul_nonneg ha4.le (mul_nonneg ht.le hD)
      have h2 : 0 < (1 - y 4 0) * pinchR3 y := mul_pos (by linarith) hR3
      linarith
    have ha43 : 0 < y 4 0 - y 3 0 := by
      by_contra hle
      have hle' : y 4 0 - y 3 0 ≤ 0 := le_of_not_gt hle
      have : (y 4 0 - y 3 0) * pinchR4 y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' hR4.le
      linarith
    linarith
  · have ha4_ge : 1 ≤ y 4 0 := le_of_not_gt ha4_lt
    by_cases hs_ge : 1 ≤ s
    · have hsg : 0 < y 3 1 + y 3 2 - (y 4 1 + y 4 2) := by
        rw [hsg3_eq]
        have h1 : 0 ≤ (s - 1) * (y 4 1 + y 4 2) := mul_nonneg (by linarith only [hs_ge]) (by linarith only [hb4, hc4])
        have h2 : 0 < t * (y 5 1 + y 5 2) := mul_pos ht (by linarith only [hb5, hc5])
        linarith only [h1, h2]
      have htd : 0 ≤ t * pinchD y := mul_nonneg ht.le hD
      linarith only [hid2, hsg, htd]
    · have hs_lt : s < 1 := lt_of_not_ge hs_ge
      by_cases ha3_le : y 3 0 ≤ y 4 0
      · linarith only [hid1, hR3, ha3_le]
      · have ha3_gt : y 4 0 < y 3 0 := lt_of_not_ge ha3_le
        have h1 : t * (1 - y 5 0) < (1 - s) * (1 - y 4 0) := by linarith only [ha3_eq, ha3_gt]
        have hsg4 : 0 < y 4 1 + y 4 2 := by linarith only [hb4, hc4]
        have h2 : t * (1 - y 5 0) * (y 4 1 + y 4 2) <
            (1 - s) * (1 - y 4 0) * (y 4 1 + y 4 2) :=
          mul_lt_mul_of_pos_right h1 hsg4
        have h3 : (1 - y 4 0) * (y 5 1 + y 5 2) ≤ (1 - y 5 0) * (y 4 1 + y 4 2) := by
          unfold pinchD at hD; linarith only [hD]
        have h4 : t * (1 - y 4 0) * (y 5 1 + y 5 2) <
            (1 - s) * (1 - y 4 0) * (y 4 1 + y 4 2) := by
          have h3t : t * ((1 - y 4 0) * (y 5 1 + y 5 2)) ≤ t * ((1 - y 5 0) * (y 4 1 + y 4 2)) :=
            mul_le_mul_of_nonneg_left h3 ht.le
          linarith only [h2, h3t]
        have ha4_ne : y 4 0 ≠ 1 := by
          intro heq
          rw [heq] at h1
          have h50 : 1 - y 5 0 < 0 := by nlinarith only [h1, ht]
          unfold pinchD at hD
          rw [heq] at hD
          nlinarith only [hD, hsg4, h50]
        have ha4_gt : 1 < y 4 0 := lt_of_le_of_ne ha4_ge ha4_ne.symm
        have h1ma4 : 1 - y 4 0 < 0 := by linarith only [ha4_gt]
        have hsg_cmp : (1 - s) * (y 4 1 + y 4 2) < t * (y 5 1 + y 5 2) := by
          have h4' : (1 - y 4 0) * (t * (y 5 1 + y 5 2)) < (1 - y 4 0) * ((1 - s) * (y 4 1 + y 4 2)) := by
            linarith only [h4]
          exact lt_of_mul_lt_mul_of_nonpos_left h4' h1ma4.le
        have hsg : 0 < y 3 1 + y 3 2 - (y 4 1 + y 4 2) := by
          rw [hsg3_eq]; linarith only [hsg_cmp]
        have htd : 0 ≤ t * pinchD y := mul_nonneg ht.le hD
        linarith only [hid2, hsg, htd]

/-! ### PINCH UPPER and PINCH LOWER -/

/-- **PINCH UPPER (T4):** For any Type-24 chamber shape `F : S0xFac 9 s0x_S24 x` with
`0 ≤ pinchD y` and `0 ≤ pinchS1 y` (where `y = frameY x 1 0 2 6`), if
`0 < pinchU y (frameGram x 1 0 2 6)`, then `x` is Rupert.
(`R2 > 0`, `R3 > 0`, `R4 > 0` are proved internally and dropped as hypotheses.) -/
theorem pinchUpper {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) {y : Fin 7 → Fin 3 → ℝ}
    (hY : frameY x 1 0 2 6 = y) (hD : 0 ≤ pinchD y) (hS1 : 0 ≤ pinchS1 y)
    (hband : 0 < pinchU y (frameGram x 1 0 2 6)) :
    IsRupert (univ.image x) := by
  have ⟨⟨ha3, ha4, ha5⟩, ⟨hb3, hb4, hb5⟩, ⟨hc3, hc4, hc5⟩, h70, hR3, h75, hR4, hf24, h45⟩ :=
    general_coords_of_fac F hE hY
  have hR2 : 0 < pinchR2 y := pinchR2_pos_of_D F hE hY hD
  obtain ⟨s, t, hs, ht, hst, hydec⟩ := lemmaM_frameY F hE hY
  have hy1 : y 1 = 0 := by rw [← hY]; exact (frameY_basis hE).1
  have hy0 : y 0 = ![1, 0, 0] := by rw [← hY]; exact (frameY_basis hE).2.1
  have hy2 : y 2 = ![0, 1, 0] := by rw [← hY]; exact (frameY_basis hE).2.2.1
  have hy6 : y 6 = ![0, 0, 1] := by rw [← hY]; exact (frameY_basis hE).2.2.2
  have ha3_eq : y 3 0 = 1 + s * (y 4 0 - 1) + t * (y 5 0 - 1) := by
    have := hydec 0; rw [hy0] at this; simp at this; linarith
  have hb3_eq : y 3 1 = s * y 4 1 + t * y 5 1 := by
    have := hydec 1; rw [hy0] at this; simp at this; linarith
  have hc3_eq : y 3 2 = s * y 4 2 + t * y 5 2 := by
    have := hydec 2; rw [hy0] at this; simp at this; linarith
  let cyc : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
  have hcyc_at : ∀ i : ZMod 5, y (cyc i) =
      match i with | 0 => y 0 | 1 => y 1 | 2 => y 2 | 3 => y 3 | 4 => y 4 := by
    intro i; fin_cases i <;> rfl
  have hcyc_succ : ∀ i : ZMod 5, y (cyc (i + 1)) =
      match i with | 0 => y 1 | 1 => y 2 | 2 => y 3 | 3 => y 4 | 4 => y 0 := by
    intro i; fin_cases i <;> rfl
  have hcyc_succ2 : ∀ i : ZMod 5, y (cyc (i + 2)) =
      match i with | 0 => y 2 | 1 => y 3 | 2 => y 4 | 3 => y 0 | 4 => y 1 := by
    intro i; fin_cases i <;> rfl
  let ρ : Fin 3 → ℝ := ![0, 1, -1]
  let dρ : Fin 3 → ℝ := ![1, -1, 0]
  have hpair : ∀ (i : ZMod 5) (w : Fin 7),
      w ≠ cyc i → w ≠ cyc (i + 1) →
      0 < (Matrix.of ![y (cyc (i + 1)) - y (cyc i), y w - y (cyc i), ρ]).det ∨
      ((Matrix.of ![y (cyc (i + 1)) - y (cyc i), y w - y (cyc i), ρ]).det = 0 ∧
       0 < (Matrix.of ![y (cyc (i + 1)) - y (cyc i), y w - y (cyc i), dρ]).det) := by
    intro i w h1 h2
    rw [hcyc_succ, hcyc_at]
    fin_cases i <;> fin_cases w <;> dsimp at h1 h2 ⊢ <;>
      (try exact absurd rfl h1) <;> (try exact absurd rfl h2)
    -- i = 0 (0 -> 1)
    · left; simp only [det3_of, hy0, hy1, hy2, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · left; simp only [det3_of, hy0, hy1, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [det3_of, hy0, hy1, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [det3_of, hy0, hy1, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [det3_of, hy0, hy1, hy6, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    -- i = 1 (1 -> 2)
    · left; simp only [det3_of, hy1, hy2, hy0, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · left; simp only [det3_of, hy1, hy2, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [det3_of, hy1, hy2, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [det3_of, hy1, hy2, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · right; refine ⟨?_, ?_⟩
      · simp only [det3_of, hy1, hy2, hy6, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
      · simp only [det3_of, hy1, hy2, hy6, dρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    -- i = 2 (2 -> 3)
    · left; simp only [det3_of, hy2, hy0, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [det3_of, hy2, hy1, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [det3_of, hy2, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; unfold pinchR3 at hR3; linarith
    · left; simp only [det3_of, hy2, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · right; refine ⟨?_, ?_⟩
      · simp only [det3_of, hy2, hy6, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · simp only [det3_of, hy2, hy6, dρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    -- i = 3 (3 -> 4)
    · have hdet_eq : (Matrix.of ![y 4 - y 3, y 0 - y 3, ρ]).det = t * pinchD y := by
        simp only [det3_of, hy0, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [ha3_eq, hb3_eq, hc3_eq]; unfold pinchD; ring
      have hd1_eq : (Matrix.of ![y 4 - y 3, y 0 - y 3, dρ]).det =
          t * (y 5 2 * (1 - y 4 0 - y 4 1) + (y 5 0 + y 5 1 - 1) * y 4 2) := by
        simp only [det3_of, hy0, dρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [ha3_eq, hb3_eq, hc3_eq]; ring
      rcases eq_or_lt_of_le hD with hD0 | hDpos
      · right; refine ⟨by rw [hdet_eq, ← hD0, mul_zero], by rw [hd1_eq]; exact mul_pos ht hf24⟩
      · left; rw [hdet_eq]; exact mul_pos ht hDpos
    · left; simp only [det3_of, hy1, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      unfold pinchR2 at hR2; linarith
    · left; simp only [det3_of, hy2, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      unfold pinchR3 at hR3; linarith
    · have hdet_eq : (Matrix.of ![y 4 - y 3, y 5 - y 3, ρ]).det = (s + t - 1) * pinchD y := by
        simp only [det3_of, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [ha3_eq, hb3_eq, hc3_eq]; unfold pinchD; ring
      have hd1_eq : (Matrix.of ![y 4 - y 3, y 5 - y 3, dρ]).det =
          (s + t - 1) * (y 5 2 * (1 - y 4 0 - y 4 1) + (y 5 0 + y 5 1 - 1) * y 4 2) := by
        simp only [det3_of, dρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [ha3_eq, hb3_eq, hc3_eq]; ring
      rcases eq_or_lt_of_le hD with hD0 | hDpos
      · right; refine ⟨by rw [hdet_eq, ← hD0, mul_zero], by rw [hd1_eq]; exact mul_pos (by linarith) hf24⟩
      · left; rw [hdet_eq]; exact mul_pos (by linarith) hDpos
    · left; simp only [det3_of, hy6, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      unfold pinchR3 at hR3; linarith
    -- i = 4 (4 -> 0)
    · left; simp only [det3_of, hy0, hy1, ρ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · left; simp only [det3_of, hy0, hy2, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      unfold pinchR4 at hR4; linarith
    · have hdet_eq : (Matrix.of ![y 0 - y 4, y 3 - y 4, ρ]).det = t * pinchD y := by
        simp only [det3_of, hy0, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [ha3_eq, hb3_eq, hc3_eq]; unfold pinchD; ring
      have hd1_eq : (Matrix.of ![y 0 - y 4, y 3 - y 4, dρ]).det =
          t * (y 5 2 * (1 - y 4 0 - y 4 1) + (y 5 0 + y 5 1 - 1) * y 4 2) := by
        simp only [det3_of, hy0, dρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [ha3_eq, hb3_eq, hc3_eq]; ring
      rcases eq_or_lt_of_le hD with hD0 | hDpos
      · right; refine ⟨by rw [hdet_eq, ← hD0, mul_zero], by rw [hd1_eq]; exact mul_pos ht hf24⟩
      · left; rw [hdet_eq]; exact mul_pos ht hDpos
    · have hdet_eq : (Matrix.of ![y 0 - y 4, y 5 - y 4, ρ]).det = pinchD y := by
        simp only [det3_of, hy0, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        unfold pinchD; ring
      have hd1_eq : (Matrix.of ![y 0 - y 4, y 5 - y 4, dρ]).det =
          y 5 2 * (1 - y 4 0 - y 4 1) + (y 5 0 + y 5 1 - 1) * y 4 2 := by
        simp only [det3_of, hy0, dρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rcases eq_or_lt_of_le hD with hD0 | hDpos
      · right; refine ⟨by rw [hdet_eq, ← hD0], by rw [hd1_eq]; exact hf24⟩
      · left; rw [hdet_eq]; exact hDpos
    · left; simp only [det3_of, hy0, hy6, ρ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      unfold pinchR4 at hR4; linarith
  have hρ_weak : ∀ i : ZMod 5, ∀ w : Fin 7, w ≠ cyc i → w ≠ cyc (i + 1) →
      0 ≤ (Matrix.of ![y (cyc (i + 1)) - y (cyc i), y w - y (cyc i), ρ]).det := by
    intro i w h1 h2
    rcases hpair i w h1 h2 with h | ⟨h, _⟩
    · exact h.le
    · exact h.ge
  have hq0_bound : ∀ p : ZMod 5 × Fin 7, ∃ b : ℝ, 0 < b ∧ ∀ δ : ℝ, 0 < δ → δ < b →
      p.2 ≠ cyc p.1 → p.2 ≠ cyc (p.1 + 1) →
      0 < (Matrix.of ![y (cyc (p.1 + 1)) - y (cyc p.1), y p.2 - y (cyc p.1), ρ + δ • dρ]).det := by
    rintro ⟨i, w⟩
    by_cases h : w ≠ cyc i ∧ w ≠ cyc (i + 1)
    · obtain ⟨b, hb, hpos⟩ := pos_add_smul_of_lex (hpair i w h.1 h.2)
      refine ⟨b, hb, fun δ hδ0 hδb _ _ => ?_⟩
      rw [det3_add]
      exact hpos δ hδ0 hδb
    · exact ⟨1, one_pos, fun _ _ _ h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose bq hbq_pos hbq using hq0_bound
  let ερ : ℝ := ((Finset.univ : Finset (ZMod 5 × Fin 7)).inf' Finset.univ_nonempty bq) / 2
  have hερ_pos : 0 < ερ := by
    apply half_pos
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ => hbq_pos p
  have hερ_lt : ∀ p, ερ < bq p := fun p =>
    lt_of_lt_of_le (half_lt_self ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun q _ => hbq_pos q))
      (Finset.inf'_le bq (Finset.mem_univ p))
  let q0 : Fin 3 → ℝ := ρ + ερ • dρ
  have hq0_strict : ∀ i : ZMod 5, ∀ w : Fin 7, w ≠ cyc i → w ≠ cyc (i + 1) →
      0 < (Matrix.of ![y (cyc (i + 1)) - y (cyc i), y w - y (cyc i), q0]).det :=
    fun i w h1 h2 => hbq (i, w) ερ hερ_pos (hερ_lt (i, w)) h1 h2
  -- Now convSet for σ = ![1 - y 4 0, -y 4 1, -y 4 2]
  let σ : Fin 3 → ℝ := ![1 - y 4 0, -y 4 1, -y 4 2]
  let e1 : Fin 3 → ℝ := ![1, 0, 0]
  let e2 : Fin 3 → ℝ := ![0, 1, 0]
  have hσ_lex : ∀ i : ZMod 5,
      0 < omega σ (y (cyc (i + 1)) - y (cyc i)) (y (cyc (i + 2)) - y (cyc i)) ∨
      (omega σ (y (cyc (i + 1)) - y (cyc i)) (y (cyc (i + 2)) - y (cyc i)) = 0 ∧
       0 < omega e1 (y (cyc (i + 1)) - y (cyc i)) (y (cyc (i + 2)) - y (cyc i))) ∨
      (omega σ (y (cyc (i + 1)) - y (cyc i)) (y (cyc (i + 2)) - y (cyc i)) = 0 ∧
       omega e1 (y (cyc (i + 1)) - y (cyc i)) (y (cyc (i + 2)) - y (cyc i)) = 0 ∧
       0 < omega e2 (y (cyc (i + 1)) - y (cyc i)) (y (cyc (i + 2)) - y (cyc i))) := by
    intro i
    rw [hcyc_succ, hcyc_succ2, hcyc_at]
    fin_cases i <;> dsimp
    · left; simp only [omega_of, hy0, hy1, hy2, σ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
    · rcases eq_or_lt_of_le hS1 with hS1_0 | hS1_pos
      · right; left; refine ⟨?_, ?_⟩
        · simp only [omega_of, hy1, hy2, σ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          unfold pinchS1 at hS1_0; linarith
        · simp only [omega_of, hy1, hy2, e1, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
      · left; simp only [omega_of, hy1, hy2, σ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        unfold pinchS1 at hS1_pos; linarith
    · left
      have hom : omega σ (y 3 - y 2) (y 4 - y 2) =
          t * (y 5 2 * (1 - y 4 0 - y 4 1) + (y 5 0 + y 5 1 - 1) * y 4 2) := by
        simp only [omega_of, hy2, σ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [ha3_eq, hb3_eq, hc3_eq]; ring
      rw [hom]; exact mul_pos ht hf24
    · right; left; refine ⟨?_, ?_⟩
      · simp only [omega_of, hy0, σ, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · have hom : omega e1 (y 4 - y 3) (y 0 - y 3) = t * (y 4 2 * y 5 1 - y 4 1 * y 5 2) := by
          simp only [omega_of, hy0, e1, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [ha3_eq, hb3_eq, hc3_eq]; ring
        rw [hom]; exact mul_pos ht h45
    · right; right; refine ⟨?_, ?_, ?_⟩
      · simp only [omega_of, hy0, hy1, σ, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · simp only [omega_of, hy0, hy1, e1, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      · simp only [omega_of, hy0, hy1, e2, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith
  have hσ_weak : ∀ i : ZMod 5,
      0 ≤ omega σ (y (cyc (i + 1)) - y (cyc i)) (y (cyc (i + 2)) - y (cyc i)) := by
    intro i
    rcases hσ_lex i with h | ⟨h, _⟩ | ⟨h, _, _⟩
    · exact h.le
    · exact h.ge
    · exact h.ge
  -- First perturb σ along e1 by δ1 so all (r0, r1) become > 0, then along e2 by δ2.
  have hσ1_bound : ∀ i : ZMod 5, ∃ b : ℝ, 0 < b ∧ ∀ δ1 : ℝ, 0 < δ1 → δ1 < b →
      0 < omega (σ + δ1 • e1) (y (cyc (i + 1)) - y (cyc i)) (y (cyc (i + 2)) - y (cyc i)) ∨
      (omega (σ + δ1 • e1) (y (cyc (i + 1)) - y (cyc i)) (y (cyc (i + 2)) - y (cyc i)) = 0 ∧
       0 < omega e2 (y (cyc (i + 1)) - y (cyc i)) (y (cyc (i + 2)) - y (cyc i))) := by
    intro i
    rcases hσ_lex i with h0 | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩
    · obtain ⟨b, hb, hpos⟩ := pos_add_smul_of_lex (Or.inl h0)
      exact ⟨b, hb, fun δ1 hδ0 hδb => Or.inl (by rw [omega_add]; exact hpos δ1 hδ0 hδb)⟩
    · obtain ⟨b, hb, hpos⟩ := pos_add_smul_of_lex (Or.inr ⟨h0, h1⟩)
      exact ⟨b, hb, fun δ1 hδ0 hδb => Or.inl (by rw [omega_add]; exact hpos δ1 hδ0 hδb)⟩
    · refine ⟨1, one_pos, fun δ1 _ _ => Or.inr ⟨?_, h2⟩⟩
      rw [omega_add, h0, h1, mul_zero, add_zero]
  choose bs1 hbs1_pos hbs1 using hσ1_bound
  let δ1 : ℝ := ((Finset.univ : Finset (ZMod 5)).inf' Finset.univ_nonempty bs1) / 2
  have hδ1_pos : 0 < δ1 := half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hbs1_pos i)
  have hδ1_lt : ∀ i, δ1 < bs1 i := fun i =>
    lt_of_lt_of_le (half_lt_self ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => hbs1_pos j))
      (Finset.inf'_le bs1 (Finset.mem_univ i))
  have hσ2_bound : ∀ i : ZMod 5, ∃ b : ℝ, 0 < b ∧ ∀ δ2 : ℝ, 0 < δ2 → δ2 < b →
      0 < omega ((σ + δ1 • e1) + δ2 • e2)
        (y (cyc (i + 1)) - y (cyc i)) (y (cyc (i + 2)) - y (cyc i)) := by
    intro i
    obtain ⟨b, hb, hpos⟩ := pos_add_smul_of_lex (hbs1 i δ1 hδ1_pos (hδ1_lt i))
    exact ⟨b, hb, fun δ2 hδ0 hδb => by rw [omega_add]; exact hpos δ2 hδ0 hδb⟩
  choose bs2 hbs2_pos hbs2 using hσ2_bound
  let δ2 : ℝ := ((Finset.univ : Finset (ZMod 5)).inf' Finset.univ_nonempty bs2) / 2
  have hδ2_pos : 0 < δ2 := half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hbs2_pos i)
  have hδ2_lt : ∀ i, δ2 < bs2 i := fun i =>
    lt_of_lt_of_le (half_lt_self ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => hbs2_pos j))
      (Finset.inf'_le bs2 (Finset.mem_univ i))
  let s0 : Fin 3 → ℝ := (σ + δ1 • e1) + δ2 • e2
  have hs0_strict : ∀ i : ZMod 5,
      0 < omega s0 (y (cyc (i + 1)) - y (cyc i)) (y (cyc (i + 2)) - y (cyc i)) :=
    fun i => hbs2 i δ2 hδ2_pos (hδ2_lt i)
  have hpos : 0 < pairG (frameGram x 1 0 2 6) (pivC ρ σ) := by
    have hs10 := frameGram_symm x 1 0 2 6 1 0
    have hs20 := frameGram_symm x 1 0 2 6 2 0
    have hs21 := frameGram_symm x 1 0 2 6 2 1
    simp only [pairG, pivC, ρ, σ, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hs10, hs20, hs21]
    unfold pinchU at hband
    linarith
  have hcyc_inj : Function.Injective cyc := (by decide : Function.Injective (![0, 1, 2, 3, 4] : ZMod 5 → Fin 7))
  rw [← hY] at hρ_weak hq0_strict hσ_weak hs0_strict
  exact pivLeaf_poly x 1 0 2 6 hE (EdgeViewLink.inj_of_fac24 F) (by norm_num) cyc hcyc_inj
    ρ σ q0 s0 hρ_weak hq0_strict hσ_weak hs0_strict hpos

/-- **PINCH LOWER (T5, mirror via `pi24`):** For any Type-24 chamber shape `F : S0xFac 9 s0x_S24 x`
with `pinchD y ≤ 0` and `0 ≤ pinchS1' y` (where `y = frameY x 1 0 2 6`), if
`0 < pinchL y (frameGram x 1 0 2 6)`, then `x` is Rupert. -/
theorem pinchLower {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) {y : Fin 7 → Fin 3 → ℝ}
    (hY : frameY x 1 0 2 6 = y) (hD : pinchD y ≤ 0) (hS1' : 0 ≤ pinchS1' y)
    (hband : 0 < pinchL y (frameGram x 1 0 2 6)) :
    IsRupert (univ.image x) := by
  let x' : Fin 7 → ℝ³ := x ∘ pi24
  let F' : S0xFac 9 s0x_S24 x' := sym24 F
  let swap : Fin 3 → Fin 3 := ![0, 2, 1]
  have hE' : frameE x' 1 0 2 6 = (frameE x 1 0 2 6).submatrix id swap := by
    ext i j
    fin_cases j <;> simp [frameE, x', pi24, swap]
  have hdet' : (frameE x' 1 0 2 6).det ≠ 0 := by
    have hdet_eq : (frameE x' 1 0 2 6).det = -(frameE x 1 0 2 6).det := by
      rw [hE']
      simp only [Matrix.det_fin_three, Matrix.submatrix_apply, id_eq, swap,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hdet_eq]
    exact neg_ne_zero.mpr hE
  let y' : Fin 7 → Fin 3 → ℝ := fun i a => y (pi24 i) (swap a)
  have hY' : frameY x' 1 0 2 6 = y' := by
    have hEinv : ∀ i, Matrix.mulVec (frameE x' 1 0 2 6) (y' i) = (x' i - x' 1).ofLp := by
      intro i
      have hi : Matrix.mulVec (frameE x 1 0 2 6) (y (pi24 i)) = (x (pi24 i) - x 1).ofLp := by
        have hfy : frameY x 1 0 2 6 (pi24 i) =
            Matrix.mulVec (frameE x 1 0 2 6)⁻¹ (x (pi24 i) - x 1).ofLp := rfl
        rw [← hY, hfy, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hE), Matrix.one_mulVec]
      ext r
      have hr := congr_fun hi r
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hr ⊢
      rw [hE']
      simp only [x', y', swap, Function.comp_apply, Matrix.submatrix_apply, id_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply] at hr ⊢
      rw [show pi24 1 = 1 from rfl]
      linarith
    ext i a
    have hmul := congr_arg (Matrix.mulVec (frameE x' 1 0 2 6)⁻¹) (hEinv i)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet'),
      Matrix.one_mulVec] at hmul
    have hfy : frameY x' 1 0 2 6 i = Matrix.mulVec (frameE x' 1 0 2 6)⁻¹ (x' i - x' 1).ofLp := rfl
    rw [hfy, ← hmul]
  have hD' : 0 ≤ pinchD y' := by
    have heq : pinchD y' = -pinchD y := by
      unfold pinchD
      simp [y', pi24, swap]
      ring
    linarith
  have hS1_eq : 0 ≤ pinchS1 y' := by
    have heq : pinchS1 y' = pinchS1' y := by
      unfold pinchS1 pinchS1'
      simp [y', pi24, swap]
    rw [heq]; exact hS1'
  have hG' : ∀ a b, frameGram x' 1 0 2 6 a b = frameGram x 1 0 2 6 (swap a) (swap b) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [frameGram, x', pi24, swap]
  have hband' : 0 < pinchU y' (frameGram x' 1 0 2 6) := by
    have hs12 := frameGram_symm x 1 0 2 6 1 2
    have heq : pinchU y' (frameGram x' 1 0 2 6) = pinchL y (frameGram x 1 0 2 6) := by
      unfold pinchU pinchL
      dsimp only [y']
      rw [show pi24 4 = 5 from rfl]
      simp only [hG', swap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs12]
    rw [heq]; exact hband
  exact isRupert_of_comp_pi24 (pinchUpper F' hdet' hY' hD' hS1_eq hband')

/-! ### Recovery of `P126` (`HT85`) as corollaries at `D = 0` -/

/-- `Type24PinchBand.pinchBand_016` recovered as the `a3 = a4 = a5 = 1` (`D = 0`) corollary of
`pinchUpper`. -/
theorem pinchBand_016_of_general {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) {y : Fin 7 → Fin 3 → ℝ}
    (hY : frameY x 1 0 2 6 = y) (hc : P126Coords y)
    (hband : y 4 2 * (frameGram x 1 0 2 6 2 2 - frameGram x 1 0 2 6 1 2) <
      y 4 1 * (frameGram x 1 0 2 6 1 1 - frameGram x 1 0 2 6 1 2)) :
    IsRupert (univ.image x) := by
  have ⟨_, _, ⟨_, hc4, _⟩, _, _, _, _, _, _⟩ := general_coords_of_fac F hE hY
  have hD : 0 ≤ pinchD y := by
    unfold pinchD; rw [hc.2.2.2.2.2.1, hc.2.2.2.2.2.2]; norm_num
  have hS1 : 0 ≤ pinchS1 y := by
    unfold pinchS1; rw [hc.2.2.2.2.1, hc.2.2.2.2.2.1]; nlinarith
  have hU : 0 < pinchU y (frameGram x 1 0 2 6) := by
    unfold pinchU; rw [hc.2.2.2.2.2.1]; linarith
  exact pinchUpper F hE hY hD hS1 hU

/-- `Type24PinchBand.pinchBand_012` recovered as the `a3 = a4 = a5 = 1` (`D = 0`) corollary of
`pinchLower`. -/
theorem pinchBand_012_of_general {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) {y : Fin 7 → Fin 3 → ℝ}
    (hY : frameY x 1 0 2 6 = y) (hc : P126Coords y)
    (hband : y 5 1 * (frameGram x 1 0 2 6 1 1 - frameGram x 1 0 2 6 1 2) <
      y 5 2 * (frameGram x 1 0 2 6 2 2 - frameGram x 1 0 2 6 1 2)) :
    IsRupert (univ.image x) := by
  have ⟨_, ⟨_, _, hb5⟩, _, _, _, _, _, _, _⟩ := general_coords_of_fac F hE hY
  have hD : pinchD y ≤ 0 := by
    unfold pinchD; rw [hc.2.2.2.2.2.1, hc.2.2.2.2.2.2]; norm_num
  have hS1' : 0 ≤ pinchS1' y := by
    unfold pinchS1'; rw [hc.2.2.2.2.1, hc.2.2.2.2.2.2]; nlinarith
  have hL : 0 < pinchL y (frameGram x 1 0 2 6) := by
    unfold pinchL; rw [hc.2.2.2.2.2.2]; linarith
  exact pinchLower F hE hY hD hS1' hL

/-! ### Explicit rational satisfiability witnesses (`D > 0` and `D < 0`) -/

/-- Unscaled witness coordinates with `D = 9/50 > 0`, `S1 = 16/25 > 0`. -/
noncomputable def puWitCoords : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0],
    !₂[0, 0, 0],
    !₂[0, 1, 0],
    !₂[(21 / 20 : ℝ), (2 / 5 : ℝ), (19 / 20 : ℝ)],
    !₂[(11 / 10 : ℝ), (1 / 5 : ℝ), (7 / 10 : ℝ)],
    !₂[(9 / 10 : ℝ), (2 / 5 : ℝ), (1 / 2 : ℝ)],
    !₂[0, 0, 1]]

noncomputable def puWitFacN (t : Fin 9) : ℝ³ :=
  match t with
  | 0 => !₂[0, 0, -1]
  | 1 => !₂[0, -1, 0]
  | 2 => !₂[(1 / 2 : ℝ), (1 / 2 : ℝ), -(3 / 10 : ℝ)]
  | 3 => !₂[(9 / 100 : ℝ), (3 / 50 : ℝ), -(3 / 100 : ℝ)]
  | 4 => !₂[(1 / 5 : ℝ), -(4 / 5 : ℝ), (1 / 5 : ℝ)]
  | 5 => !₂[-1, 0, 0]
  | 6 => !₂[(27 / 100 : ℝ), (33 / 100 : ℝ), -(9 / 100 : ℝ)]
  | 7 => !₂[-(7 / 20 : ℝ), (21 / 20 : ℝ), (21 / 20 : ℝ)]
  | 8 => !₂[(11 / 100 : ℝ), -(13 / 50 : ℝ), (23 / 100 : ℝ)]

noncomputable def puWitFacF (t : Fin 9) (z : ℝ³) : ℝ :=
  match t with
  | 0 => ⟪puWitFacN 0, z⟫
  | 1 => ⟪puWitFacN 1, z⟫
  | 2 => ⟪puWitFacN 2, z - !₂[1, 0, 0]⟫
  | 3 => ⟪puWitFacN 3, z - !₂[1, 0, 0]⟫
  | 4 => ⟪puWitFacN 4, z - !₂[1, 0, 0]⟫
  | 5 => ⟪puWitFacN 5, z⟫
  | 6 => ⟪puWitFacN 6, z - !₂[0, 1, 0]⟫
  | 7 => ⟪puWitFacN 7, z - !₂[0, 1, 0]⟫
  | 8 => ⟪puWitFacN 8, z - !₂[0, 0, 1]⟫

/-- Scaled `D > 0` witness `E = diag(1, 2, 1/2)` so `G = diag(1, 4, 1/4)` and `U = 5/8 > 0`. -/
noncomputable def puWitX : Fin 7 → ℝ³ :=
  fun i => !₂[(puWitCoords i) 0, 2 * (puWitCoords i) 1, (1 / 2 : ℝ) * (puWitCoords i) 2]

noncomputable def puScaleInv (z : ℝ³) : ℝ³ :=
  !₂[z 0, (1 / 2 : ℝ) * z 1, 2 * z 2]

noncomputable def puWitF : S0xFac 9 s0x_S24 puWitX where
  f t z := puWitFacF t (puScaleInv z)
  N t := puScaleInv (puWitFacN t)
  hN t y z := by
    fin_cases t <;> dsimp <;>
    · simp only [puWitFacF, puWitFacN, puScaleInv, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
  zero t i hi := by
    have heq : puScaleInv (puWitX i) = puWitCoords i := by
      ext c; fin_cases c <;> simp [puScaleInv, puWitX]
    rw [heq]
    fin_cases t <;> fin_cases i <;> dsimp at hi ⊢ <;>
      (try exact absurd hi (by decide)) <;>
      · simp only [puWitFacF, puWitFacN, puWitCoords, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial, Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        norm_num
  neg t i hi := by
    have heq : puScaleInv (puWitX i) = puWitCoords i := by
      ext c; fin_cases c <;> simp [puScaleInv, puWitX]
    rw [heq]
    fin_cases t <;> fin_cases i <;> dsimp at hi ⊢ <;>
      (try exact absurd (by decide) hi) <;>
      · simp only [puWitFacF, puWitFacN, puWitCoords, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial, Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        norm_num

theorem puWit_frameE : frameE puWitX 1 0 2 6 = Matrix.diagonal ![1, 2, (1 / 2 : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frameE, puWitX, puWitCoords, Matrix.diagonal]

theorem puWit_det_ne : (frameE puWitX 1 0 2 6).det ≠ 0 := by
  rw [puWit_frameE, Matrix.det_diagonal]
  simp [Fin.prod_univ_three]

theorem puWit_frameY : frameY puWitX 1 0 2 6 = fun i => (puWitCoords i).ofLp := by
  ext i c
  have hE : (frameE puWitX 1 0 2 6)⁻¹ = Matrix.diagonal ![1, (1 / 2 : ℝ), 2] := by
    rw [puWit_frameE]
    refine Matrix.inv_eq_right_inv ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal, Matrix.mul_apply]
  simp only [frameY, hE, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i <;> fin_cases c <;> simp [puWitX, puWitCoords, Matrix.diagonal]

theorem puWit_D_pos : 0 < pinchD (fun i => (puWitCoords i).ofLp) := by
  unfold pinchD; simp [puWitCoords]; norm_num

theorem puWit_S1_nonneg : 0 ≤ pinchS1 (fun i => (puWitCoords i).ofLp) := by
  unfold pinchS1; simp [puWitCoords]; norm_num

theorem puWit_U_pos : 0 < pinchU (fun i => (puWitCoords i).ofLp) (frameGram puWitX 1 0 2 6) := by
  unfold pinchU
  simp [frameGram, puWitX, puWitCoords, PiLp.inner_apply, Fin.sum_univ_three]
  norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem puWit_rupert : IsRupert (univ.image puWitX) :=
  pinchUpper puWitF puWit_det_ne puWit_frameY puWit_D_pos.le puWit_S1_nonneg puWit_U_pos

/-- Mirror witness (`D = -9/50 < 0`) via `pi24`. -/
noncomputable def plWitX : Fin 7 → ℝ³ := puWitX ∘ pi24

noncomputable def plWitF : S0xFac 9 s0x_S24 plWitX := sym24 puWitF

noncomputable def plWitCoords : Fin 7 → Fin 3 → ℝ :=
  fun i a => (puWitCoords (pi24 i)).ofLp (![0, 2, 1] a)

theorem plWit_det_ne : (frameE plWitX 1 0 2 6).det ≠ 0 := by
  let swap : Fin 3 → Fin 3 := ![0, 2, 1]
  have hE' : frameE plWitX 1 0 2 6 = (frameE puWitX 1 0 2 6).submatrix id swap := by
    ext i j; fin_cases j <;> simp [frameE, plWitX, pi24, swap]
  have hdet_eq : (frameE plWitX 1 0 2 6).det = -(frameE puWitX 1 0 2 6).det := by
    rw [hE']
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, id_eq, swap,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hdet_eq]
  exact neg_ne_zero.mpr puWit_det_ne

theorem plWit_frameY : frameY plWitX 1 0 2 6 = plWitCoords := by
  let swap : Fin 3 → Fin 3 := ![0, 2, 1]
  have hE' : frameE plWitX 1 0 2 6 = (frameE puWitX 1 0 2 6).submatrix id swap := by
    ext i j; fin_cases j <;> simp [frameE, plWitX, pi24, swap]
  have hEinv : ∀ i, Matrix.mulVec (frameE plWitX 1 0 2 6) (plWitCoords i) =
      (plWitX i - plWitX 1).ofLp := by
    intro i
    have hi : Matrix.mulVec (frameE puWitX 1 0 2 6) (puWitCoords (pi24 i)).ofLp =
        (puWitX (pi24 i) - puWitX 1).ofLp := by
      have hfy : frameY puWitX 1 0 2 6 (pi24 i) =
          Matrix.mulVec (frameE puWitX 1 0 2 6)⁻¹ (puWitX (pi24 i) - puWitX 1).ofLp := rfl
      have hYpi := congr_fun puWit_frameY (pi24 i)
      rw [← hYpi, hfy, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr puWit_det_ne), Matrix.one_mulVec]
    ext r
    have hr := congr_fun hi r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hr ⊢
    rw [hE']
    simp only [plWitX, plWitCoords, swap, Function.comp_apply, Matrix.submatrix_apply, id_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply] at hr ⊢
    rw [show pi24 1 = 1 from rfl]
    linarith
  ext i a
  have hmul := congr_arg (Matrix.mulVec (frameE plWitX 1 0 2 6)⁻¹) (hEinv i)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr plWit_det_ne),
    Matrix.one_mulVec] at hmul
  exact (congr_fun hmul a).symm

theorem plWit_D_neg : pinchD plWitCoords < 0 := by
  have heq : pinchD plWitCoords = -pinchD (fun i => (puWitCoords i).ofLp) := by
    unfold pinchD plWitCoords
    simp [pi24]
    ring
  rw [heq]; linarith [puWit_D_pos]

theorem plWit_S1'_nonneg : 0 ≤ pinchS1' plWitCoords := by
  have heq : pinchS1' plWitCoords = pinchS1 (fun i => (puWitCoords i).ofLp) := by
    unfold pinchS1' pinchS1 plWitCoords
    simp [pi24]
  rw [heq]; exact puWit_S1_nonneg

theorem plWit_L_pos : 0 < pinchL plWitCoords (frameGram plWitX 1 0 2 6) := by
  have hG' : ∀ a b, frameGram plWitX 1 0 2 6 a b =
      frameGram puWitX 1 0 2 6 (![0, 2, 1] a) (![0, 2, 1] b) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [frameGram, plWitX, pi24]
  have hs12 := frameGram_symm puWitX 1 0 2 6 1 2
  have heq : pinchL plWitCoords (frameGram plWitX 1 0 2 6) =
      pinchU (fun i => (puWitCoords i).ofLp) (frameGram puWitX 1 0 2 6) := by
    unfold pinchL pinchU plWitCoords
    rw [show pi24 5 = 4 from rfl]
    simp only [hG', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs12]
  rw [heq]; exact puWit_U_pos

theorem plWit_rupert : IsRupert (univ.image plWitX) :=
  pinchLower plWitF plWit_det_ne plWit_frameY plWit_D_neg.le plWit_S1'_nonneg plWit_L_pos

end Minimality.T24.PinchGeneral
