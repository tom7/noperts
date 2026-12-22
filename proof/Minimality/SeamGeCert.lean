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


/-- The base set of sign literals (to be derived later). -/
structure Base (B A s t : ℝ) : Prop where
  hB : 0 < B
  hA0 : 0 < A
  hA1 : A < 1
  hs0 : 0 < s
  hs1 : s < 1
  ht : 1 ≤ t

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

theorem r_h30 (C : Coord x B A s t) (h : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫) :
    0 ≤ s * B * gm x 0 0 - s * A * gm x 0 1 + t * gm x 0 2 := by
  have e : ⟪x 3 - x 0, x 3 - x 2⟫ = s * B * gm x 0 0 - s * A * gm x 0 1 + t * gm x 0 2 := by
    rw [C.ip 3 0 3 2 (by decide) (by decide) (by decide) (by decide)]; gev
  have := inner_sub_left (𝕜 := ℝ) (x 3) (x 0) (x 3 - x 2)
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

/-- `n2 = -h40` as forms: with `h40` it is a tie `B g11 = A g12`. -/
theorem r_n2 (C : Coord x B A s t) (h : 0 ≤ ⟪x 2 - x 3, x 4 - x 0⟫) :
    B * gm x 0 0 - A * gm x 0 1 ≤ 0 := by
  have e : ⟪x 2 - x 3, x 4 - x 0⟫ = -(B * gm x 0 0 - A * gm x 0 1) := by
    rw [C.ip 2 3 4 0 (by decide) (by decide) (by decide) (by decide)]; gev
  linarith

theorem r_n3 (C : Coord x B A s t) (h : 0 ≤ ⟪x 3 - x 6, x 4 - x 0⟫) :
    0 ≤ s * B * B * gm x 0 0 - (1 - s * A) * A * gm x 1 1 + (B - 2 * s * A * B) * gm x 0 1
      + t * B * gm x 0 2 - t * A * gm x 1 2 := by
  have e : ⟪x 3 - x 6, x 4 - x 0⟫ = s * B * B * gm x 0 0 - (1 - s * A) * A * gm x 1 1
      + (B - 2 * s * A * B) * gm x 0 1 + t * B * gm x 0 2 - t * A * gm x 1 2 := by
    rw [C.ip 3 6 4 0 (by decide) (by decide) (by decide) (by decide)]; gev
  linarith

theorem r_n4 (C : Coord x B A s t) (h : 0 ≤ ⟪x 4 - x 6, x 4 - x 0⟫) :
    0 ≤ B * B * gm x 0 0 - (1 - A) * A * gm x 1 1 + (B - 2 * A * B) * gm x 0 1 := by
  have e : ⟪x 4 - x 6, x 4 - x 0⟫ = B * B * gm x 0 0 - (1 - A) * A * gm x 1 1
      + (B - 2 * A * B) * gm x 0 1 := by
    rw [C.ip 4 6 4 0 (by decide) (by decide) (by decide) (by decide)]; gev
  linarith

/-- square row `x0 - x4`. -/
theorem sq04 (C : Coord x B A s t) (h : x 0 ≠ x 4) :
    0 < B * B * gm x 0 0 + A * A * gm x 1 1 - 2 * A * B * gm x 0 1 := by
  have e : ⟪x 0 - x 4, x 0 - x 4⟫ = B * B * gm x 0 0 + A * A * gm x 1 1 - 2 * A * B * gm x 0 1 := by
    rw [C.ip 0 4 0 4 (by decide) (by decide) (by decide) (by decide)]; gev
  rw [← e]; exact real_inner_self_pos.2 (sub_ne_zero.2 h)

theorem sq04' (C : Coord x B A s t) :
    0 ≤ B * B * gm x 0 0 + A * A * gm x 1 1 - 2 * A * B * gm x 0 1 := by
  have e : ⟪x 0 - x 4, x 0 - x 4⟫ = B * B * gm x 0 0 + A * A * gm x 1 1 - 2 * A * B * gm x 0 1 := by
    rw [C.ip 0 4 0 4 (by decide) (by decide) (by decide) (by decide)]; gev
  rw [← e]; exact real_inner_self_nonneg

theorem sq05 (C : Coord x B A s t) (h : x 0 ≠ x 5) : 0 < gm x 2 2 := by
  have e : ⟪x 0 - x 5, x 0 - x 5⟫ = gm x 2 2 := by
    rw [C.ip 0 5 0 5 (by decide) (by decide) (by decide) (by decide)]; gev
  rw [← e]; exact real_inner_self_pos.2 (sub_ne_zero.2 h)

theorem sq06 (C : Coord x B A s t) : 0 ≤ gm x 1 1 := by
  have e : ⟪x 0 - x 6, x 0 - x 6⟫ = gm x 1 1 := by
    rw [C.ip 0 6 0 6 (by decide) (by decide) (by decide) (by decide)]; gev
  rw [← e]; exact real_inner_self_nonneg

theorem sq35 (C : Coord x B A s t) (h : x 3 ≠ x 5) :
    0 < s * B * (s * B) * gm x 0 0 + s * A * (s * A) * gm x 1 1 + (t - 1) * (t - 1) * gm x 2 2
      - 2 * (s * B) * (s * A) * gm x 0 1 + 2 * (s * B) * (t - 1) * gm x 0 2
      - 2 * (s * A) * (t - 1) * gm x 1 2 := by
  have e : ⟪x 3 - x 5, x 3 - x 5⟫ = s * B * (s * B) * gm x 0 0 + s * A * (s * A) * gm x 1 1
      + (t - 1) * (t - 1) * gm x 2 2
      - 2 * (s * B) * (s * A) * gm x 0 1 + 2 * (s * B) * (t - 1) * gm x 0 2
      - 2 * (s * A) * (t - 1) * gm x 1 2 := by
    rw [C.ip 3 5 3 5 (by decide) (by decide) (by decide) (by decide)]; gev
  rw [← e]; exact real_inner_self_pos.2 (sub_ne_zero.2 h)

end rows

/-! ### The eight facts -/

section facts
variable {x : Fin 7 → ℝ³} {B A s t : ℝ}

theorem Base.as_lt (b : Base B A s t) : A * s < 1 := by nlinarith [b.hA0, b.hA1, b.hs0, b.hs1]

/-- A, `z0 > z5` at `uA`. Certificate `{h5, ha56, x0-5}`. -/
theorem factA05 (C : Coord x B A s t) (b : Base B A s t) (h05 : x 0 ≠ x 5)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0) :
    0 < ⟪x 0 - x 5, uA x⟫ := by
  have g13 := r_h5 C h5
  have g23 := r_ha56 C ha56
  have g33 := sq05 C h05
  have e : ⟪x 0 - x 5, uA x⟫ = (B * s + 1) * gm x 0 2 + (1 - A * s) * gm x 1 2 + t * gm x 2 2 := by
    rw [uA, inner_add_right, C.ip 0 5 2 3 (by decide) (by decide) (by decide) (by decide),
      C.ip 0 5 6 3 (by decide) (by decide) (by decide) (by decide)]
    gev
  have h1 := b.as_lt
  rw [e, g13]
  nlinarith [mul_nonneg (sub_nonneg.2 h1.le) g23, mul_pos (by linarith [b.ht] : 0 < t) g33]

/-- A, `z4 > z0` at `uA`. Certificate `{h5, ha56, n2, x0-4}` (`n2` free: tie with `h40`). -/
theorem factA40 (C : Coord x B A s t) (b : Base B A s t) (h04 : x 0 ≠ x 4)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫) (n2 : 0 ≤ ⟪x 2 - x 3, x 4 - x 0⟫) :
    0 < ⟪x 4 - x 0, uA x⟫ := by
  have g13 := r_h5 C h5
  have g23 := r_ha56 C ha56
  have q := sq04 C h04
  have tie : B * gm x 0 0 - A * gm x 0 1 = 0 := le_antisymm (r_n2 C n2) (r_h40 C h40)
  have e : A * ⟪x 4 - x 0, uA x⟫ = (-(B * t * A)) * gm x 0 2 + (A * A * t) * gm x 1 2
      + (A + B) * (-(B * gm x 0 0 - A * gm x 0 1))
      + (1 - A * s) * (B * B * gm x 0 0 + A * A * gm x 1 1 - 2 * A * B * gm x 0 1) := by
    rw [uA, inner_add_right, C.ip 4 0 2 3 (by decide) (by decide) (by decide) (by decide),
      C.ip 4 0 6 3 (by decide) (by decide) (by decide) (by decide)]
    gev
  have h1 := b.as_lt
  have : 0 < A * ⟪x 4 - x 0, uA x⟫ := by
    rw [e, g13, tie]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg b.hA0.le b.hA0.le) (by linarith [b.ht] : (0:ℝ) ≤ t)) g23,
      mul_pos (sub_pos.2 h1) q]
  exact (mul_pos_iff_of_pos_left b.hA0).1 this

/-- A, `z6 > z0` at `uA`. Certificate `{h60, h43, x0-6}`. -/
theorem factA60 (C : Coord x B A s t) (b : Base B A s t)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (h43 : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫) :
    0 < ⟪x 6 - x 0, uA x⟫ := by
  have g12 := r_h60 C h60
  have r43 := r_h43 C h43
  have g22 := sq06 C
  have e : ⟪x 6 - x 0, uA x⟫ = (1 + B) * gm x 0 1
      + ((1 - s) * (A * gm x 1 1 - B * gm x 0 1) + t * gm x 1 2) + (1 - A) * gm x 1 1 := by
    rw [uA, inner_add_right, C.ip 6 0 2 3 (by decide) (by decide) (by decide) (by decide),
      C.ip 6 0 6 3 (by decide) (by decide) (by decide) (by decide)]
    gev
  rw [e]
  nlinarith [mul_pos (by linarith [b.hB] : (0:ℝ) < 1 + B) g12, mul_nonneg (sub_nonneg.2 b.hA1.le) g22]

/-- A, `z6 > z4` at `uA`. Certificate `{h60, ha56, h30, h40, x0-4}` (`h40` free: tie with `n2`). -/
theorem factA64 (C : Coord x B A s t) (b : Base B A s t)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h30 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫) (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫)
    (n2 : 0 ≤ ⟪x 2 - x 3, x 4 - x 0⟫) :
    0 < ⟪x 6 - x 4, uA x⟫ := by
  have g12 := r_h60 C h60
  have g23 := r_ha56 C ha56
  have r30 := r_h30 C h30
  have q := sq04' C
  have tie : B * gm x 0 0 - A * gm x 0 1 = 0 := le_antisymm (r_n2 C n2) (r_h40 C h40)
  have e : A * A * ⟪x 6 - x 4, uA x⟫ =
      (A * A * (B * s * (1 - A) + B + 1) + A * B * (1 - A) * (1 - A * s)) * gm x 0 1
      + (A * A * t * (1 - A)) * gm x 1 2 + (A * A * B) * (s * B * gm x 0 0 - s * A * gm x 0 1 + t * gm x 0 2)
      + (A * A - B * (1 - A) * (1 - A * s)) * (B * gm x 0 0 - A * gm x 0 1)
      + ((1 - A) * (1 - A * s)) * (B * B * gm x 0 0 + A * A * gm x 1 1 - 2 * A * B * gm x 0 1) := by
    rw [uA, inner_add_right, C.ip 6 4 2 3 (by decide) (by decide) (by decide) (by decide),
      C.ip 6 4 6 3 (by decide) (by decide) (by decide) (by decide)]
    gev
  have h1 := b.as_lt
  have hA : 0 < A * A := mul_pos b.hA0 b.hA0
  have c1 : 0 ≤ (1 - A) := sub_nonneg.2 b.hA1.le
  have c2 : 0 ≤ (1 - A * s) := sub_nonneg.2 h1.le
  have hc60 : 0 < A * A * (B * s * (1 - A) + B + 1) + A * B * (1 - A) * (1 - A * s) := by
    have : 0 ≤ B * s * (1 - A) := mul_nonneg (mul_nonneg b.hB.le b.hs0.le) c1
    have : 0 ≤ A * B * (1 - A) * (1 - A * s) :=
      mul_nonneg (mul_nonneg (mul_nonneg b.hA0.le b.hB.le) c1) c2
    nlinarith [b.hB]
  have : 0 < A * A * ⟪x 6 - x 4, uA x⟫ := by
    rw [e, tie]
    nlinarith [mul_pos hc60 g12,
      mul_nonneg (mul_nonneg hA.le (mul_nonneg (by linarith [b.ht] : (0:ℝ) ≤ t) c1)) g23,
      mul_nonneg (mul_nonneg hA.le b.hB.le) r30, mul_nonneg (mul_nonneg c1 c2) q]
  exact (mul_pos_iff_of_pos_left hA).1 this

/-- A, `z6 > z5` at `uA`. Certificate `{h5, h60, ha5, ha56, h40p}`. -/
theorem factA65 (C : Coord x B A s t) (b : Base B A s t) (ht1' : 1 < t)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫) (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h40p : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫) :
    0 < ⟪x 6 - x 5, uA x⟫ := by
  have g13 := r_h5 C h5
  have g12 := r_h60 C h60
  have r5 := r_ha5 C ha5
  have g23 := r_ha56 C ha56
  have r40 := r_h40p C h40p
  have e : (A * (t - 1)) * ⟪x 6 - x 5, uA x⟫ =
      (A * ((B * s + 1) * (t - 1) - t * (B * s - 1))) * gm x 0 2
      + ((t - 1) * (A * (B * s + 1) + B * (1 - A * s))) * gm x 0 1
      + (A * t) * ((t - 1) * gm x 2 2 + (B * s - 1) * gm x 0 2 - A * s * gm x 1 2)
      + (A * ((t - 1) * (1 + t) + A * s)) * gm x 1 2
      + ((t - 1) * (1 - A * s)) * (A * gm x 1 1 - B * gm x 0 1) := by
    rw [uA, inner_add_right, C.ip 6 5 2 3 (by decide) (by decide) (by decide) (by decide),
      C.ip 6 5 6 3 (by decide) (by decide) (by decide) (by decide)]
    gev
  have h1 := b.as_lt
  have ht1 : 0 < t - 1 := sub_pos.2 ht1'
  have hD : 0 < A * (t - 1) := mul_pos b.hA0 ht1
  have c2 : 0 ≤ (1 - A * s) := sub_nonneg.2 h1.le
  have hc60 : 0 < (t - 1) * (A * (B * s + 1) + B * (1 - A * s)) := by
    have : 0 ≤ B * (1 - A * s) := mul_nonneg b.hB.le c2
    have : 0 < A * (B * s + 1) := mul_pos b.hA0 (by nlinarith [b.hB, b.hs0])
    exact mul_pos ht1 (by linarith)
  have : 0 < (A * (t - 1)) * ⟪x 6 - x 5, uA x⟫ := by
    rw [g13] at r5
    rw [e, g13]
    have hm56 : 0 ≤ A * ((t - 1) * (1 + t) + A * s) := by
      apply mul_nonneg b.hA0.le
      nlinarith [b.hA0, b.hs0, b.ht]
    nlinarith [mul_pos hc60 g12, mul_nonneg (mul_nonneg b.hA0.le (by linarith [b.ht] : (0:ℝ) ≤ t)) r5,
      mul_nonneg hm56 g23, mul_nonneg (mul_nonneg ht1.le c2) r40]
  exact (mul_pos_iff_of_pos_left hD).1 this

/-- B, `z5 > z2` at `uB`. Certificate `{h5, ha5, n2, x3-5}` (only literal `s >= 0`). -/
theorem factB52 (C : Coord x B A s t) (b : Base B A s t) (h35 : x 3 ≠ x 5)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫) (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0)
    (n2 : 0 ≤ ⟪x 2 - x 3, x 4 - x 0⟫) :
    0 < ⟪x 5 - x 2, uB x⟫ := by
  have g13 := r_h5 C h5
  have r5 := r_ha5 C ha5
  have rn2 : 0 ≤ -(B * gm x 0 0 - A * gm x 0 1) := by linarith [r_n2 C n2]
  have q := sq35 C h35
  have e : ⟪x 5 - x 2, uB x⟫ = (1 - t) * gm x 0 2
      + 2 * ((t - 1) * gm x 2 2 + (B * s - 1) * gm x 0 2 - A * s * gm x 1 2)
      + s * (-(B * gm x 0 0 - A * gm x 0 1))
      + (s * B * (s * B) * gm x 0 0 + s * A * (s * A) * gm x 1 1 + (t - 1) * (t - 1) * gm x 2 2
      - 2 * (s * B) * (s * A) * gm x 0 1 + 2 * (s * B) * (t - 1) * gm x 0 2
      - 2 * (s * A) * (t - 1) * gm x 1 2) := by
    rw [uB, inner_add_right, C.ip 5 2 0 3 (by decide) (by decide) (by decide) (by decide),
      C.ip 5 2 0 5 (by decide) (by decide) (by decide) (by decide)]
    gev
  rw [g13] at r5 q
  rw [e, g13]
  nlinarith [mul_nonneg b.hs0.le rn2]

/-- E, `z2 > z3` at `uE`. Certificate `{h30, n4, x0-4}`. -/
theorem factE23 (C : Coord x B A s t) (b : Base B A s t) (h04 : x 0 ≠ x 4)
    (h30 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫) (n4 : 0 ≤ ⟪x 4 - x 6, x 4 - x 0⟫) :
    0 < ⟪x 2 - x 3, uE x⟫ := by
  have r30 := r_h30 C h30
  have r4 := r_n4 C n4
  have q := sq04 C h04
  have e : (t * B) * ⟪x 2 - x 3, uE x⟫ = (B * (t - 1)) * (s * B * gm x 0 0 - s * A * gm x 0 1 + t * gm x 0 2)
      + (A * (t + s)) * (B * B * gm x 0 0 - (1 - A) * A * gm x 1 1 + (B - 2 * A * B) * gm x 0 1)
      + ((1 - A) * (t + s)) * (B * B * gm x 0 0 + A * A * gm x 1 1 - 2 * A * B * gm x 0 1) := by
    rw [uE, inner_sub_right, C.ip 2 3 0 3 (by decide) (by decide) (by decide) (by decide),
      C.ip 2 3 4 5 (by decide) (by decide) (by decide) (by decide)]
    gev
  have ht1 : 0 ≤ t - 1 := sub_nonneg.2 b.ht
  have ht0 : 0 < t := by linarith [b.ht]
  have : 0 < (t * B) * ⟪x 2 - x 3, uE x⟫ := by
    rw [e]
    nlinarith [mul_nonneg (mul_nonneg b.hB.le ht1) r30, mul_nonneg (mul_nonneg b.hA0.le (by linarith [b.hs0] : (0:ℝ) ≤ t + s)) r4,
      mul_pos (mul_pos (sub_pos.2 b.hA1) (by linarith [b.hs0] : (0:ℝ) < t + s)) q]
  exact (mul_pos_iff_of_pos_left (mul_pos ht0 b.hB)).1 this

/-- E, `z6 > z4` at `uE`. Certificate `{ha56, n3, n4, x0-4}`. -/
theorem factE64 (C : Coord x B A s t) (b : Base B A s t) (ht1' : 1 < t) (h04 : x 0 ≠ x 4)
    (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0) (n3 : 0 ≤ ⟪x 3 - x 6, x 4 - x 0⟫)
    (n4 : 0 ≤ ⟪x 4 - x 6, x 4 - x 0⟫) :
    0 < ⟪x 6 - x 4, uE x⟫ := by
  have g23 := r_ha56 C ha56
  have r3 := r_n3 C n3
  have r4 := r_n4 C n4
  have q := sq04 C h04
  have e : t * ⟪x 6 - x 4, uE x⟫ = (t * (t - 1)) * gm x 1 2
      + (t - 1) * (s * B * B * gm x 0 0 - (1 - s * A) * A * gm x 1 1 + (B - 2 * s * A * B) * gm x 0 1
      + t * B * gm x 0 2 - t * A * gm x 1 2)
      + (s * t + 1) * (B * B * gm x 0 0 - (1 - A) * A * gm x 1 1 + (B - 2 * A * B) * gm x 0 1)
      + ((t - 1) * (1 - s)) * (B * B * gm x 0 0 + A * A * gm x 1 1 - 2 * A * B * gm x 0 1) := by
    rw [uE, inner_sub_right, C.ip 6 4 0 3 (by decide) (by decide) (by decide) (by decide),
      C.ip 6 4 4 5 (by decide) (by decide) (by decide) (by decide)]
    gev
  have ht1 : 0 < t - 1 := sub_pos.2 ht1'
  have ht0 : 0 < t := by linarith [b.ht]
  have : 0 < t * ⟪x 6 - x 4, uE x⟫ := by
    rw [e]
    nlinarith [mul_nonneg (mul_nonneg ht0.le ht1.le) g23, mul_nonneg ht1.le r3,
      mul_nonneg (by nlinarith [b.hs0, ht0] : (0:ℝ) ≤ s * t + 1) r4,
      mul_pos (mul_pos ht1 (sub_pos.2 b.hs1)) q]
  exact (mul_pos_iff_of_pos_left ht0).1 this

end facts

/-! ### Wrappers -/

theorem isRupert_seamGe_E1' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {B A s t : ℝ}
    (C : Coord x B A s t) (b : Base B A s t)
    (h30 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (n3 : 0 ≤ ⟪x 3 - x 6, x 4 - x 0⟫) (n4 : 0 ≤ ⟪x 4 - x 6, x 4 - x 0⟫) (ht1 : 1 < t)
    (h0 : 0 < ⟪F.N 0, uE x⟫) (h1 : 0 < ⟪F.N 1, uE x⟫) (h2 : 0 < ⟪F.N 2, uE x⟫)
    (h4 : 0 < ⟪F.N 4, uE x⟫) (h5 : ⟪F.N 5, uE x⟫ < 0) (h6 : 0 < ⟪F.N 6, uE x⟫)
    (h7 : ⟪F.N 7, uE x⟫ < 0) (h8 : ⟪F.N 8, uE x⟫ < 0)
    (f16 : 0 < ⟪x 1 - x 6, uE x⟫) : IsRupert (Finset.univ.image x) := by
  have hinj := EdgeViewLink.inj_of_fac24 F
  have h04 : x 0 ≠ x 4 := hinj.ne (by decide)
  exact isRupert_seamGe_E1 F h0 h1 h2 h4 h5 h6 h7 h8 f16 (factE23 C b h04 h30 n4)
    (factE64 C b ht1 h04 ha56 n3 n4)

theorem isRupert_seamGe_E0A' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {B A s t : ℝ}
    (C : Coord x B A s t) (b : Base B A s t)
    (h5s : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫) (h60s : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0) (h30 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫)
    (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫) (n2 : 0 ≤ ⟪x 2 - x 3, x 4 - x 0⟫)
    (h0 : 0 < ⟪F.N 0, uA x⟫) (h1 : 0 < ⟪F.N 1, uA x⟫) (h2 : 0 < ⟪F.N 2, uA x⟫)
    (h3 : ⟪F.N 3, uA x⟫ < 0) (h4 : 0 < ⟪F.N 4, uA x⟫) (h5 : 0 < ⟪F.N 5, uA x⟫)
    (h6 : ⟪F.N 6, uA x⟫ < 0) (h8 : ⟪F.N 8, uA x⟫ < 0) : IsRupert (Finset.univ.image x) := by
  have hinj := EdgeViewLink.inj_of_fac24 F
  exact isRupert_seamGe_E0A F h0 h1 h2 h3 h4 h5 h6 h8
    (factA05 C b (hinj.ne (by decide)) h5s ha56)
    (factA40 C b (hinj.ne (by decide)) h5s ha56 h40 n2)
    (factA64 C b h60s ha56 h30 h40 n2)


/-! ### Satisfiability of the fact hypotheses (explicit shapes) -/

noncomputable def xs0 : Fin 7 → ℝ³ :=
  ![!₂[0, 0, 0], !₂[5, 7, 3], !₂[-1, -1/4, 2], !₂[0, -1/4, 2], !₂[0, -1/2, 0], !₂[0, 0, 1],
    !₂[-1, -1, 0]]

/-- `B = A = s = 1/2`, `t = 2`, Gram of `v1 = e1`, `v2 = e1 + e2`, `v3 = e3`; all A- and B-fact hypotheses. -/
theorem sat_facts_A : 0 < ⟪xs0 0 - xs0 5, uA xs0⟫ ∧ 0 < ⟪xs0 4 - xs0 0, uA xs0⟫ ∧
    0 < ⟪xs0 6 - xs0 4, uA xs0⟫ ∧ 0 < ⟪xs0 5 - xs0 2, uB xs0⟫ := by
  have C : Coord xs0 (1/2) (1/2) (1/2) 2 := by
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> norm_num [xs0]
  have b : Base (1/2) (1/2) (1/2) 2 := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  have ne : ∀ i j : Fin 7, (i = 0 ∧ j = 5 ∨ i = 0 ∧ j = 4 ∨ i = 3 ∧ j = 5) → xs0 i ≠ xs0 j := by
    intro i j h h'; have := congrArg (fun v : ℝ³ => v 1) h'
    have h2 := congrArg (fun v : ℝ³ => v 2) h'
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [xs0] at this; norm_num [xs0] at h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply factA05 C b (ne 0 5 (by simp)) <;>
      norm_num [xs0, SeamInst.inner3, PiLp.sub_apply, Matrix.cons_val]
  · apply factA40 C b (ne 0 4 (by simp)) <;>
      norm_num [xs0, SeamInst.inner3, PiLp.sub_apply, Matrix.cons_val]
  · apply factA64 C b <;>
      norm_num [xs0, SeamInst.inner3, PiLp.sub_apply, Matrix.cons_val]
  · apply factB52 C b (ne 3 5 (by simp)) <;>
      norm_num [xs0, SeamInst.inner3, PiLp.sub_apply, Matrix.cons_val]

noncomputable def xs1 : Fin 7 → ℝ³ :=
  ![!₂[0, 0, 0], !₂[5, 7, 3], !₂[-1/2, -1/4, 2], !₂[1/2, -1/4, 2], !₂[1, -1/2, 0], !₂[0, 0, 1],
    !₂[0, -1, 0]]

/-- `B = 1`, `A = s = 1/2`, `t = 2`, identity Gram; the E-fact hypotheses (`n3`, `n4`, `h30`, `ha56`). -/
theorem sat_facts_E : 0 < ⟪xs1 2 - xs1 3, uE xs1⟫ ∧ 0 < ⟪xs1 6 - xs1 4, uE xs1⟫ := by
  have C : Coord xs1 1 (1/2) (1/2) 2 := by
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> norm_num [xs1]
  have b : Base 1 (1/2) (1/2) 2 := ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  have h04 : xs1 0 ≠ xs1 4 := by
    intro h; have := congrArg (fun v : ℝ³ => v 0) h; simp [xs1] at this
  refine ⟨?_, ?_⟩
  · apply factE23 C b h04 <;>
      norm_num [xs1, SeamInst.inner3, PiLp.sub_apply, Matrix.cons_val]
  · apply factE64 C b (by norm_num) h04 <;>
      norm_num [xs1, SeamInst.inner3, PiLp.sub_apply, Matrix.cons_val]

end Minimality.SeamGeCert

