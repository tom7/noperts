module
public import Minimality.FaceTieBridge
public import Minimality.ResidueRows
public import Minimality.FaceCircleClosed
public import Minimality.SeamGeFCC

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.FaceTieBridge
  Minimality.SeamGeFCC

namespace Minimality.SeamGeCert

/-- basis `v1 = x3 - x2`, `v2 = x0 - x6`, `v3 = x5 - x0`. -/
def vb (x : Fin 7 → ℝ³) : Fin 3 → ℝ³ := ![x 3 - x 2, x 0 - x 6, x 5 - x 0]

/-- Gram entries of the basis. -/
noncomputable def gm (x : Fin 7 → ℝ³) (i j : Fin 3) : ℝ := ⟪vb x i, vb x j⟫

theorem gm_comm (x : Fin 7 → ℝ³) (i j : Fin 3) : gm x j i = gm x i j := real_inner_comm _ _

/-- coordinates of `x i - x 0` in the basis `v1 v2 v3` (row 1 unused). -/
def cfx (B A s t : ℝ) : Fin 7 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![0, 0, 0], ![s * B - 1, -(s * A), t], ![s * B, -(s * A), t], ![B, -A, 0],
    ![0, 0, 1], ![0, -1, 0]]

/-- The coordinate hypotheses: `x4 - x0 = B v1 - A v2`, `x3 - x0 = s (x4 - x0) + t v3`. -/
structure Coord (x : Fin 7 → ℝ³) (B A s t : ℝ) : Prop where
  h4 : x 4 - x 0 = B • (x 3 - x 2) - A • (x 0 - x 6)
  h3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)

theorem Coord.key {x : Fin 7 → ℝ³} {B A s t : ℝ} (C : Coord x B A s t) (i : Fin 7) (hi : i ≠ 1) :
    x i - x 0 = ∑ j, cfx B A s t i j • vb x j := by
  have e3 : x 3 - x 0 = (s * B) • (x 3 - x 2) + (-(s * A)) • (x 0 - x 6) + t • (x 5 - x 0) := by
    rw [C.h3, C.h4]; module
  have e2 : x 2 - x 0 = (s * B - 1) • (x 3 - x 2) + (-(s * A)) • (x 0 - x 6) + t • (x 5 - x 0) := by
    have : x 2 - x 0 = (x 3 - x 0) - (x 3 - x 2) := by abel
    rw [this, e3]; module
  match i, hi with
  | 0, _ => simp [cfx, vb, Fin.sum_univ_three]
  | 2, _ => simpa [cfx, vb, Fin.sum_univ_three] using e2
  | 3, _ => simpa [cfx, vb, Fin.sum_univ_three] using e3
  | 4, _ =>
    have e4 : x 4 - x 0 = B • (x 3 - x 2) + (-A) • (x 0 - x 6) + (0:ℝ) • (x 5 - x 0) := by
      rw [C.h4]; module
    simpa [cfx, vb, Fin.sum_univ_three] using e4
  | 5, _ => simp [cfx, vb, Fin.sum_univ_three]
  | 6, _ => simp [cfx, vb, Fin.sum_univ_three]

theorem Coord.diff {x : Fin 7 → ℝ³} {B A s t : ℝ} (C : Coord x B A s t) (a b : Fin 7) (ha : a ≠ 1)
    (hb : b ≠ 1) :
    x a - x b = ∑ i, (cfx B A s t a i - cfx B A s t b i) • vb x i := by
  have : x a - x b = (x a - x 0) - (x b - x 0) := by abel
  rw [this, C.key a ha, C.key b hb, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [sub_smul]

theorem Coord.ip {x : Fin 7 → ℝ³} {B A s t : ℝ} (C : Coord x B A s t) (a b c d : Fin 7)
    (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (hd : d ≠ 1) :
    ⟪x a - x b, x c - x d⟫ = ∑ i, ∑ j, (cfx B A s t a i - cfx B A s t b i) *
      (cfx B A s t c j - cfx B A s t d j) * gm x i j := by
  rw [C.diff a b ha hb, C.diff c d hc hd]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, gm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [real_inner_comm (vb x j) (vb x i)]; ring

set_option hygiene false in
macro "gev" : tactic => `(tactic| (
  simp only [Fin.sum_univ_three, cfx, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, gm_comm x 0 1, gm_comm x 0 2, gm_comm x 1 2]
  first | ring1 | ring_nf))

section rows
variable {x : Fin 7 → ℝ³} {B A s t : ℝ}

/-- `h5` (equality, `z5 = z0` at `x3 - x2`): `G(v1,v3) = 0`. -/
theorem r_h5 (C : Coord x B A s t) (h : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫) : gm x 0 2 = 0 := by
  have e : ⟪x 5 - x 0, x 3 - x 2⟫ = gm x 0 2 := by
    rw [C.ip 5 0 3 2 (by decide) (by decide) (by decide) (by decide)]; gev
  have := inner_sub_left (𝕜 := ℝ) (x 5) (x 0) (x 3 - x 2)
  linarith

/-- `h60`: `G(v1,v2) > 0`. -/
theorem r_h60 (C : Coord x B A s t) (h : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) : 0 < gm x 0 1 := by
  have e : ⟪x 0 - x 6, x 3 - x 2⟫ = gm x 0 1 := by
    rw [C.ip 0 6 3 2 (by decide) (by decide) (by decide) (by decide)]; gev
  have := inner_sub_left (𝕜 := ℝ) (x 0) (x 6) (x 3 - x 2)
  linarith

theorem r_ha5 (C : Coord x B A s t) (h : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) :
    0 ≤ (t - 1) * gm x 2 2 + (B * s - 1) * gm x 0 2 - A * s * gm x 1 2 := by
  have e : ⟪x 5 - x 0, x 5 - x 2⟫ = -((t - 1) * gm x 2 2 + (B * s - 1) * gm x 0 2 - A * s * gm x 1 2) := by
    rw [C.ip 5 0 5 2 (by decide) (by decide) (by decide) (by decide)]; gev
  linarith

theorem r_ha56 (C : Coord x B A s t) (h : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0) : 0 ≤ gm x 1 2 := by
  have e : ⟪x 5 - x 0, x 6 - x 0⟫ = -gm x 1 2 := by
    rw [C.ip 5 0 6 0 (by decide) (by decide) (by decide) (by decide)]; gev
  linarith

theorem r_h40 (C : Coord x B A s t) (h : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫) :
    0 ≤ B * gm x 0 0 - A * gm x 0 1 := by
  have e : ⟪x 4 - x 0, x 3 - x 2⟫ = B * gm x 0 0 - A * gm x 0 1 := by
    rw [C.ip 4 0 3 2 (by decide) (by decide) (by decide) (by decide)]; gev
  have := inner_sub_left (𝕜 := ℝ) (x 4) (x 0) (x 3 - x 2)
  linarith

theorem r_h43 (C : Coord x B A s t) (h : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫) :
    0 ≤ (1 - s) * (A * gm x 1 1 - B * gm x 0 1) + t * gm x 1 2 := by
  have e : ⟪x 3 - x 4, x 0 - x 6⟫ = (1 - s) * (A * gm x 1 1 - B * gm x 0 1) + t * gm x 1 2 := by
    rw [C.ip 3 4 0 6 (by decide) (by decide) (by decide) (by decide)]; gev
  have := inner_sub_left (𝕜 := ℝ) (x 3) (x 4) (x 0 - x 6)
  linarith

theorem r_h40p (C : Coord x B A s t) (h : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫) :
    0 ≤ A * gm x 1 1 - B * gm x 0 1 := by
  have e : ⟪x 0 - x 4, x 0 - x 6⟫ = A * gm x 1 1 - B * gm x 0 1 := by
    rw [C.ip 0 4 0 6 (by decide) (by decide) (by decide) (by decide)]; gev
  have := inner_sub_left (𝕜 := ℝ) (x 0) (x 4) (x 0 - x 6)
  linarith

theorem sq05 (C : Coord x B A s t) (h : x 0 ≠ x 5) : 0 < gm x 2 2 := by
  have e : ⟪x 0 - x 5, x 0 - x 5⟫ = gm x 2 2 := by
    rw [C.ip 0 5 0 5 (by decide) (by decide) (by decide) (by decide)]; gev
  rw [← e]; exact real_inner_self_pos.2 (sub_ne_zero.2 h)

end rows

/-! ### The eight facts -/

section facts
variable {x : Fin 7 → ℝ³} {B A s t : ℝ}

end facts

/-! ### Wrappers -/

/-! ### Satisfiability of the fact hypotheses (explicit shapes) -/

noncomputable def xs0 : Fin 7 → ℝ³ :=
  ![!₂[0, 0, 0], !₂[5, 7, 3], !₂[-1, -1/4, 2], !₂[0, -1/4, 2], !₂[0, -1/2, 0], !₂[0, 0, 1],
    !₂[-1, -1, 0]]

end Minimality.SeamGeCert

