import Minimality.Cell1Wire
import Minimality.Cell1E5T
import Minimality.Type24HoleAtlasEP

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T

namespace Minimality.Cell1E9EP

variable {x : Fin 7 → ℝ³}


/-- coordinate determinant `det [u; v; w]`. -/
def cd3 (u0 u1 u2 v0 v1 v2 w0 w1 w2 : ℝ) : ℝ :=
  (u1 * v2 - u2 * v1) * w0 + (u2 * v0 - u0 * v2) * w1 + (u0 * v1 - u1 * v0) * w2

/-- frame coordinates of the seven vertices (rel. `x1`): x0,x1,x2,x3,x4,x5,x6 -/
def xi0 (p a d : ℝ) : Fin 7 → ℝ := ![1, 0, 0, p, a, d, 0]
def xi1 (q b e : ℝ) : Fin 7 → ℝ := ![0, 0, 1, q, b, e, 0]
def xi2 (r c f : ℝ) : Fin 7 → ℝ := ![0, 0, 0, r, c, f, 1]

def crimF (X0 X1 X2 : Fin 7 → ℝ) (w0 w1 w2 : ℝ) (A B m : Fin 7) : ℝ :=
  cd3 (X0 B - X0 A) (X1 B - X1 A) (X2 B - X2 A) (X0 m - X0 A) (X1 m - X1 A) (X2 m - X2 A) w0 w1 w2

/-- the view `(1, o3 - Z, Z)`; crim at the standard vertices. -/
def cr (p q r a b c d e f w0 w1 w2 : ℝ) (A B m : Fin 7) : ℝ :=
  crimF (xi0 p a d) (xi1 q b e) (xi2 r c f) w0 w1 w2 A B m

theorem crimF_aff (X0 X1 X2 : Fin 7 → ℝ) (w0 w1 w2 d0 d1 d2 ε : ℝ) (A B m : Fin 7) :
    crimF X0 X1 X2 (w0 + ε * d0) (w1 + ε * d1) (w2 + ε * d2) A B m =
      crimF X0 X1 X2 w0 w1 w2 A B m + ε * crimF X0 X1 X2 d0 d1 d2 A B m := by
  simp only [crimF, cd3]; ring

-- explicit values at w = (1, o3 - Z, Z)
section vals
variable (p q r a b c d e f o3 Z : ℝ)

theorem v026 : cr p q r a b c d e f 1 (o3 - Z) Z 0 2 6 = 1 + o3 := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v024 : cr p q r a b c d e f 1 (o3 - Z) Z 0 2 4 = c * (1 + o3) - Z * (a + b + c - 1) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v025 : cr p q r a b c d e f 1 (o3 - Z) Z 0 2 5 = f * (1 + o3) - Z * (d + e + f - 1) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v023 : cr p q r a b c d e f 1 (o3 - Z) Z 0 2 3 = r * (1 + o3) - Z * (p + q + r - 1) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v021 : cr p q r a b c d e f 1 (o3 - Z) Z 0 2 1 = Z := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v260 : cr p q r a b c d e f 1 (o3 - Z) Z 2 6 0 = 1 + o3 := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v261 : cr p q r a b c d e f 1 (o3 - Z) Z 2 6 1 = 1 := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v264 : cr p q r a b c d e f 1 (o3 - Z) Z 2 6 4 = a * o3 - (b + c - 1) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v265 : cr p q r a b c d e f 1 (o3 - Z) Z 2 6 5 = d * o3 - (e + f - 1) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v263 : cr p q r a b c d e f 1 (o3 - Z) Z 2 6 3 = p * o3 - (q + r - 1) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v640 : cr p q r a b c d e f 1 (o3 - Z) Z 6 4 0 = (o3 - Z) * (a + c - 1) - b * (1 + Z) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v642 : cr p q r a b c d e f 1 (o3 - Z) Z 6 4 2 = a * o3 - (b + c - 1) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v641 : cr p q r a b c d e f 1 (o3 - Z) Z 6 4 1 = a * (o3 - Z) - b := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v645 : cr p q r a b c d e f 1 (o3 - Z) Z 6 4 5 =
    b * (f - 1) - (c - 1) * e + (o3 - Z) * ((c - 1) * d - a * (f - 1)) + Z * (a * e - b * d) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v643 : cr p q r a b c d e f 1 (o3 - Z) Z 6 4 3 =
    b * (r - 1) - (c - 1) * q + (o3 - Z) * ((c - 1) * p - a * (r - 1)) + Z * (a * q - b * p) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v402 : cr p q r a b c d e f 1 (o3 - Z) Z 4 0 2 = c * (1 + o3) - Z * (a + b + c - 1) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v406 : cr p q r a b c d e f 1 (o3 - Z) Z 4 0 6 = (o3 - Z) * (a + c - 1) - b * (1 + Z) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v401 : cr p q r a b c d e f 1 (o3 - Z) Z 4 0 1 = c * o3 - Z * (b + c) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v405 : cr p q r a b c d e f 1 (o3 - Z) Z 4 0 5 =
    (c * e - b * f) + (o3 - Z) * (-c * (d - a) - (1 - a) * (f - c)) +
      Z * ((1 - a) * (e - b) + b * (d - a)) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v403 : cr p q r a b c d e f 1 (o3 - Z) Z 4 0 3 =
    (c * q - b * r) + (o3 - Z) * (-c * (p - a) - (1 - a) * (r - c)) +
      Z * ((1 - a) * (q - b) + b * (p - a)) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
end vals



/-- the 20 (edge, off-rim vertex) tests of the rim `0-2-6-4` -/
def Ltr : Finset (Fin 7 × Fin 7 × Fin 7) :=
  {(0,2,6),(0,2,4),(0,2,3),(0,2,5),(0,2,1),(2,6,0),(2,6,1),(2,6,4),(2,6,5),(2,6,3),
   (6,4,0),(6,4,2),(6,4,1),(6,4,5),(6,4,3),(4,0,2),(4,0,6),(4,0,1),(4,0,5),(4,0,3)}

theorem strict_c0 (p q r a b c d e f o3 Z s t : ℝ) (ho3 : 0 < o3) (hs : 0 < s) (ht : 0 < t)
    (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (hac : 0 < a + c - 1) (h236 : b + c - 1 < a * o3) (h236' : e + f - 1 < d * o3) (hb : 0 < b)
    (hZ : 0 ≤ Z)
    (hV2 : 0 < cr p q r a b c d e f 1 (o3 - Z) Z 6 4 0)
    (hT4 : 0 < cr p q r a b c d e f 1 (o3 - Z) Z 0 2 4)
    (hT5 : 0 < cr p q r a b c d e f 1 (o3 - Z) Z 0 2 5)
    (hM5a : 0 < cr p q r a b c d e f 1 (o3 - Z) Z 4 0 5)
    (hM5b : 0 < cr p q r a b c d e f 1 (o3 - Z) Z 6 4 5)
    (hC6 : 0 < cr p q r a b c d e f 1 (o3 - Z) Z 6 4 3) :
    ∀ A B m : Fin 7, (A, B, m) ∈ Ltr → (A, B, m) ≠ (0, 2, 1) → (A, B, m) ≠ (2, 6, 3) →
      0 < cr p q r a b c d e f 1 (o3 - Z) Z A B m := by
  have hV2' := hV2; rw [v640] at hV2'
  have hOZ : 0 < o3 - Z := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 (show (0:ℝ) ≤ 0 from le_rfl)) hZ, mul_nonpos_of_nonpos_of_nonneg hc hac.le, mul_nonneg hb.le hZ]
  intro A B m hm h1 h2
  simp only [Ltr, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h
  · rw [v026]; linarith
  · exact hT4
  · rw [v023]
    have e1 : r * (1 + o3) - Z * (p + q + r - 1) =
        s * (c * (1 + o3) - Z * (a + b + c - 1)) + t * (f * (1 + o3) - Z * (d + e + f - 1)) := by
      subst hp hq hr; ring
    rw [e1]; rw [v024] at hT4; rw [v025] at hT5
    nlinarith [mul_pos hs hT4, mul_pos ht hT5]
  · exact hT5
  · exact absurd rfl h1
  · rw [v260]; linarith
  · rw [v261]; norm_num
  · rw [v264]; linarith
  · rw [v265]; linarith
  · exact absurd rfl h2
  · exact hV2
  · rw [v642]; linarith
  · rw [v641]
    have key : (1 + o3) * (a * (o3 - Z) - b) =
        ((o3 - Z) * (a + c - 1) - b * (1 + Z)) + (o3 - Z) * (a * o3 - (b + c - 1)) := by ring
    have : 0 < (1 + o3) * (a * (o3 - Z) - b) := by
      rw [key]; nlinarith [mul_pos hOZ (sub_pos.2 h236)]
    exact pos_of_mul_pos_right this (by linarith)
  · exact hM5b
  · exact hC6
  · rw [v402]; rw [v024] at hT4; exact hT4
  · rw [v406]; exact hV2'
  · rw [v401]
    rw [v024] at hT4
    have key : (1 + o3) * (c * o3 - Z * (b + c)) =
        (o3 - Z) * (c * (1 + o3) - Z * (a + b + c - 1)) + Z * ((o3 - Z) * (a + c - 1) - b * (1 + Z)) := by ring
    have : 0 < (1 + o3) * (c * o3 - Z * (b + c)) := by
      rw [key]; nlinarith [mul_pos hOZ hT4, mul_nonneg hZ hV2'.le]
    exact pos_of_mul_pos_right this (by linarith)
  · exact hM5a
  · rw [v403]
    have e1 : (c * q - b * r) + (o3 - Z) * (-c * (p - a) - (1 - a) * (r - c)) +
        Z * ((1 - a) * (q - b) + b * (p - a)) =
        t * ((c * e - b * f) + (o3 - Z) * (-c * (d - a) - (1 - a) * (f - c)) +
          Z * ((1 - a) * (e - b) + b * (d - a))) := by
      subst hp hq hr; ring
    rw [e1]; rw [v405] at hM5a; exact mul_pos ht hM5a


theorem v021d (p q r a b c d e f w1 w2 : ℝ) : cr p q r a b c d e f 0 w1 w2 0 2 1 = w2 := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem v263d (p q r a b c d e f w1 w2 : ℝ) : cr p q r a b c d e f 0 w1 w2 2 6 3 = p * (w1 + w2) := by
  simp [cr, crimF, cd3, xi0, xi1, xi2] <;> ring
theorem cr_Z (p q r a b c d e f o3 Z : ℝ) (A B m : Fin 7) :
    cr p q r a b c d e f 1 (o3 - Z) Z A B m =
      cr p q r a b c d e f 1 o3 0 A B m + Z * cr p q r a b c d e f 0 (-1) 1 A B m := by
  simp only [cr, crimF, cd3]; ring
theorem cr_aff (p q r a b c d e f o3 Z κ ε : ℝ) (A B m : Fin 7) :
    cr p q r a b c d e f (1 + ε * 0) ((o3 - Z) + ε * (1 - κ)) (Z + ε * κ) A B m =
      cr p q r a b c d e f 1 (o3 - Z) Z A B m + ε * cr p q r a b c d e f 0 (1 - κ) κ A B m := by
  exact crimF_aff _ _ _ _ _ _ _ _ _ ε A B m

theorem det3_frame (e0 e1 e2 : ℝ³) (u0 u1 u2 v0 v1 v2 w0 w1 w2 : ℝ) :
    Split.det3 (u0 • e0 + u1 • e1 + u2 • e2) (v0 • e0 + v1 • e1 + v2 • e2)
        (w0 • e0 + w1 • e1 + w2 • e2) =
      Split.det3 e0 e1 e2 * cd3 u0 u1 u2 v0 v1 v2 w0 w1 w2 := by
  simp only [Split.det3, cd3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem det24_eq (x : Fin 7 → ℝ³) : Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := by
  simp only [Split.det3, det24, vol3]; ring

theorem det_edge (F : S0xFac 9 s0x_S24 x) (A B m : Fin 7) (w0 w1 w2 : ℝ) :
    Split.det3 (x B - x A) (x m - x A) (capView x w0 w1 w2) =
      det24 x * crimF (oblX0 x) (oblX2 x) (oblX6 x) w0 w1 w2 A B m := by
  have T := T24.M4.type24OfFac F
  have e1 : x B - x A = (oblX0 x B - oblX0 x A) • (x 0 - x 1) +
      (oblX2 x B - oblX2 x A) • (x 2 - x 1) + (oblX6 x B - oblX6 x A) • (x 6 - x 1) := by
    rw [T.rep B, T.rep A]; module
  have e2 : x m - x A = (oblX0 x m - oblX0 x A) • (x 0 - x 1) +
      (oblX2 x m - oblX2 x A) • (x 2 - x 1) + (oblX6 x m - oblX6 x A) • (x 6 - x 1) := by
    rw [T.rep m, T.rep A]; module
  rw [e1, e2, capView, det3_frame, det24_eq]
  rfl

theorem obl_vals (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 0 = 1 ∧ oblX2 x 0 = 0 ∧ oblX6 x 0 = 0 ∧ oblX0 x 1 = 0 ∧ oblX2 x 1 = 0 ∧
    oblX6 x 1 = 0 ∧ oblX0 x 2 = 0 ∧ oblX2 x 2 = 1 ∧ oblX6 x 2 = 0 ∧ oblX0 x 6 = 0 ∧
    oblX2 x 6 = 0 ∧ oblX6 x 6 = 1 := by
  have hD : vol3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := (T24.M4.type24OfFac F).det_ne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [oblX0, oblX2, oblX6, det24] <;> rw [div_eq_iff hD] <;>
    simp only [vol3, sub_self, PiLp.zero_apply] <;> ring

theorem obl_fun (F : S0xFac 9 s0x_S24 x) :
    oblX0 x = xi0 (oblX0 x 3) (oblX0 x 4) (oblX0 x 5) ∧
    oblX2 x = xi1 (oblX2 x 3) (oblX2 x 4) (oblX2 x 5) ∧
    oblX6 x = xi2 (oblX6 x 3) (oblX6 x 4) (oblX6 x 5) := by
  obtain ⟨a0, b0, c0, a1, b1, c1, a2, b2, c2, a6, b6, c6⟩ := obl_vals F
  refine ⟨?_, ?_, ?_⟩ <;> funext v <;> fin_cases v <;>
    simp [xi0, xi1, xi2, a0, b0, c0, a1, b1, c1, a2, b2, c2, a6, b6, c6]

theorem crimF_obl (F : S0xFac 9 s0x_S24 x) (w0 w1 w2 : ℝ) (A B m : Fin 7) :
    crimF (oblX0 x) (oblX2 x) (oblX6 x) w0 w1 w2 A B m =
      cr (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
        (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) w0 w1 w2 A B m := by
  obtain ⟨h0, h1, h2⟩ := obl_fun F
  unfold cr
  rw [← h0, ← h1, ← h2]

theorem obl0_comb {v a b : Fin 7} {s t : ℝ} (h : x v = x 0 + s • (x a - x 0) + t • (x b - x 0)) :
    oblX0 x v = (1 - s - t) * oblX0 x 0 + s * oblX0 x a + t * oblX0 x b := by
  simp only [oblX0, h]
  have e : vol3 (x 0 + s • (x a - x 0) + t • (x b - x 0) - x 1) (x 2 - x 1) (x 6 - x 1) =
      (1 - s - t) * vol3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) +
        s * vol3 (x a - x 1) (x 2 - x 1) (x 6 - x 1) +
        t * vol3 (x b - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp only [vol3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e]; ring

/-- F1a, the denominator, and the six candidate failure rows -/
noncomputable def F1a (x : Fin 7 → ℝ³) : ℝ := -G00 x + omega3 x * G11 x + (omega3 x - 1) * h01 x
noncomputable def Dd (x : Fin 7 → ℝ³) : ℝ := G11 x + h01 x - h02 x + h12 x

/-- row of the rim test `(A→B, m)` at `Z = F1a / Dd`, cleared of the denominator -/
noncomputable def crow (x : Fin 7 → ℝ³) (A B m : Fin 7) : ℝ :=
  cr (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
    (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) 1 (omega3 x) 0 A B m * Dd x +
  cr (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
    (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) 0 (-1) 1 A B m * F1a x

theorem crow_V2 (x : Fin 7 → ℝ³) : crow x 6 4 0 =
    (omega3 x * (oblX0 x 4 + oblX6 x 4 - 1) - oblX2 x 4) * Dd x
      - (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * F1a x := by
  simp [crow, cr, crimF, cd3, xi0, xi1, xi2] <;> ring

theorem crow_T4 (x : Fin 7 → ℝ³) : crow x 0 2 4 =
    oblX6 x 4 * (1 + omega3 x) * Dd x - (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * F1a x := by
  simp [crow, cr, crimF, cd3, xi0, xi1, xi2] <;> ring

theorem crow_T5 (x : Fin 7 → ℝ³) : crow x 0 2 5 =
    oblX6 x 5 * (1 + omega3 x) * Dd x - (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1) * F1a x := by
  simp [crow, cr, crimF, cd3, xi0, xi1, xi2] <;> ring

theorem row_pos {x : Fin 7 → ℝ³} (hD : 0 < Dd x) (A B m : Fin 7) (hr : 0 < crow x A B m) :
    0 < cr (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
      (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) 1 (omega3 x - F1a x / Dd x) (F1a x / Dd x) A B m := by
  rw [cr_Z]
  have : crow x A B m = (cr (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
      (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) 1 (omega3 x) 0 A B m + F1a x / Dd x *
      cr (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
        (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) 0 (-1) 1 A B m) * Dd x := by
    unfold crow; field_simp
  rw [this] at hr
  exact pos_of_mul_pos_left hr hD.le |> fun h => by simpa using h

def lab4 : ZMod 4 → Fin 7 := fun i => (![0, 2, 6, 4] : Fin 4 → Fin 7) i

theorem lab4_inj : Function.Injective lab4 := by decide
theorem lab4_img : Finset.univ.image lab4 ∉ T24.NC.badRims := by decide
theorem lab4_mem : ∀ i : ZMod 4, ∀ m : Fin 7, m ≠ lab4 i → m ≠ lab4 (i + 1) →
    (lab4 i, lab4 (i + 1), m) ∈ Ltr := by decide

/-- the view family, and its determinant tests -/
noncomputable def cW (X0 X1 X2 : Fin 7 → ℝ) (o3 Z κ ε : ℝ) (A B m : Fin 7) : ℝ :=
  crimF X0 X1 X2 (1 + ε * 0) ((o3 - Z) + ε * (1 - κ)) (Z + ε * κ) A B m

set_option maxHeartbeats 1000000 in
/-- **E9'_EP failure rows.**  If none of the six rows holds, the rim `0-2-6-4` is strict at a view
`w(ε) = (1, o3 - z, z) + ε e1`, `z = (F1a + ε (G11 + h01)) / Dd`, with edge `0-2` level: contradiction
with `hole24_no_level4`. -/
theorem e9pep_fail (F : S0xFac 9 s0x_S24 x) (h : T24.Hole24 x F) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hd3 : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0))
    (hh01 : 0 ≤ h01 x) (h9pa : 0 ≤ F1a x) (hD : 0 < Dd x) :
    crow x 6 4 0 ≤ 0 ∨ crow x 0 2 4 ≤ 0 ∨ crow x 0 2 5 ≤ 0 ∨ crow x 4 0 5 ≤ 0 ∨
      crow x 6 4 5 ≤ 0 ∨ crow x 6 4 3 ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hcon
  have T := T24.M4.type24OfFac F
  have hC : T24.CbarIn x := h.1.1
  obtain ⟨a0, b0, c0, a1, b1, c1, a2, b2, c2, a6, b6, c6⟩ := obl_vals F
  have ho3 : 0 < omega3 x := hC.1
  have ho4 : 0 < omega4 x := hC.2.1
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hp3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by unfold omega3; field_simp
  have hw4 : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by
    unfold omega4; exact div_mul_cancel₀ _ hb.ne'
  have hw5 : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by
    have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
    unfold omega5; exact div_mul_cancel₀ _ hf.ne'
  have hac : 0 < oblX0 x 4 + oblX6 x 4 - 1 := by rw [← hw4]; exact mul_pos ho4 hb
  have h236 : oblX2 x 4 + oblX6 x 4 - 1 < oblX0 x 4 * omega3 x := by
    have ev := T24.M4.fac_eval F 7 4
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide), T24.Belt.f7_rel F] at ev
    have := F.neg 7 4 (by decide)
    have := F.neg 7 1 (by decide)
    have e : F.f 7 (x 4) = F.f 7 (x 1) * (1 + oblX0 x 4 * omega3 x - oblX2 x 4 - oblX6 x 4) := by
      rw [ev]; ring
    nlinarith
  have h236' : oblX2 x 5 + oblX6 x 5 - 1 < oblX0 x 5 * omega3 x := by
    have ev := T24.M4.fac_eval F 7 5
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide), T24.Belt.f7_rel F] at ev
    have := F.neg 7 5 (by decide)
    have := F.neg 7 1 (by decide)
    have e : F.f 7 (x 5) = F.f 7 (x 1) * (1 + oblX0 x 5 * omega3 x - oblX2 x 5 - oblX6 x 5) := by
      rw [ev]; ring
    nlinarith
  have hp : oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by
    rw [obl0_comb hd3, a0]; ring
  have hq : oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 := by
    rw [Type24.oblX2_comb hd3, b0]; ring
  have hr : oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
    rw [Type24.oblX6_comb hd3, c0]; ring
  have hG11 : 0 < G11 x := by
    have := pd_Q F 0 1 0 (by simp)
    simp only [Cell1Leaves.Q] at this
    linarith
  set Z := F1a x / Dd x with hZdef
  set κ := (G11 x + h01 x) / Dd x with hκdef
  have hZ0 : 0 ≤ Z := div_nonneg h9pa hD.le
  have hκ : 0 < κ := div_pos (by linarith) hD
  have c0pos := strict_c0 (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
    (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) (omega3 x) Z s t ho3 hs ht hp hq hr hac h236 h236' hb hZ0
    (row_pos hD _ _ _ r1) (row_pos hD _ _ _ r2) (row_pos hD _ _ _ r3) (row_pos hD _ _ _ r4)
    (row_pos hD _ _ _ r5) (row_pos hD _ _ _ r6)
  have Egen : ∀ A B m : Fin 7, (A, B, m) ∈ Ltr →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < cW (oblX0 x) (oblX2 x) (oblX6 x) (omega3 x) Z κ ε A B m := by
    intro A B m hm
    unfold cW
    simp only [crimF_obl F, cr_aff]
    by_cases hs1 : (A, B, m) = (0, 2, 1)
    · simp only [Prod.mk.injEq] at hs1
      obtain ⟨rfl, rfl, rfl⟩ := hs1
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      rw [v021, v021d]; nlinarith [mul_pos hε' hκ]
    by_cases hs2 : (A, B, m) = (2, 6, 3)
    · simp only [Prod.mk.injEq] at hs2
      obtain ⟨rfl, rfl, rfl⟩ := hs2
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      rw [v263, v263d]
      nlinarith [mul_pos hε' hp3]
    exact ev_pos_aff _ _ (c0pos A B m hm hs1 hs2)
  have hall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i : ZMod 4, ∀ m : Fin 7, m ≠ lab4 i → m ≠ lab4 (i + 1) →
      0 < cW (oblX0 x) (oblX2 x) (oblX6 x) (omega3 x) Z κ ε (lab4 i) (lab4 (i + 1)) m := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun m => ?_
    by_cases h1 : m = lab4 i
    · exact Filter.Eventually.of_forall fun ε hh => absurd h1 hh
    by_cases h2 : m = lab4 (i + 1)
    · exact Filter.Eventually.of_forall fun ε _ hh => absurd h2 hh
    exact (Egen _ _ _ (lab4_mem i m h1 h2)).mono fun ε hε _ _ => hε
  obtain ⟨ε, hstrict, hε⟩ := (hall.and self_mem_nhdsWithin).exists
  have hDne : det24 x ≠ 0 := T.det_ne
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, 0 < σ * det24 x := by
    rcases lt_or_gt_of_ne hDne with hn | hp'
    · exact ⟨-1, by linarith⟩
    · exact ⟨1, by linarith⟩
  have hR : Split.StrictRimN x (capView x (σ * (1 + ε * 0)) (σ * ((omega3 x - Z) + ε * (1 - κ)))
      (σ * (Z + ε * κ))) lab4 := by
    intro m i hm1 hm2
    rw [det_edge F]
    have e : det24 x * crimF (oblX0 x) (oblX2 x) (oblX6 x) (σ * (1 + ε * 0))
        (σ * ((omega3 x - Z) + ε * (1 - κ))) (σ * (Z + ε * κ)) (lab4 i) (lab4 (i + 1)) m =
        (σ * det24 x) * cW (oblX0 x) (oblX2 x) (oblX6 x) (omega3 x) Z κ ε (lab4 i) (lab4 (i + 1)) m := by
      unfold cW; simp only [crimF, cd3]; ring
    rw [e]; exact mul_pos hσ (hstrict i m hm1 hm2)
  have hZ' : Z * Dd x = F1a x := div_mul_cancel₀ _ hD.ne'
  have hκ' : κ * Dd x = G11 x + h01 x := div_mul_cancel₀ _ hD.ne'
  unfold F1a Dd at hZ' hκ'
  have hlev : ⟪x (lab4 (0 + 1)) - x (lab4 0), capView x (σ * (1 + ε * 0))
      (σ * ((omega3 x - Z) + ε * (1 - κ))) (σ * (Z + ε * κ))⟫ = 0 := by
    have l1 : lab4 (0 + 1) = 2 := by decide
    have l0 : lab4 0 = 0 := by decide
    rw [l1, l0, depth_of_coords (u0 := -1) (u1 := 1) (u2 := 0) (by module)]
    linear_combination (-σ) * hZ' + (-σ * ε) * hκ'
  exact T24.Atlas.hole24_no_level4 h lab4 lab4_inj lab4_img _ hR 0 hlev

end Minimality.Cell1E9EP
