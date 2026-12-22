module

public import Minimality.TailALFlip
public import Minimality.K02General
public import Minimality.TailLam2Neg
public import Minimality.NotFacetBundle

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000

set_option linter.unusedSimpArgs false

namespace Minimality.RowC01234N

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailRowsE
  Minimality.TailFlipFacet Minimality.TailALFlip

/-- cross product -/
def cr244 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- `rho = n_D x n_H` with `n_D = (x3-x2) x (x6-x2)`, `n_H = (x4-x0) x (x5-x0)`. -/
def rho244 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cr244 (cr244 (Y 3 - Y 2) (Y 6 - Y 2)) (cr244 (Y 4 - Y 0) (Y 5 - Y 0))

/-- Lam = a1 d0 + a6 (d1 - d0), Lam_2 = a1 d0 + a2 (d1 - d0) -/
noncomputable def Lam244 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  aD Y 1 * dD Y 0 + aD Y 6 * (dD Y 1 - dD Y 0)
noncomputable def Lam2_244 (Y : Fin 7 → Fin 3 → ℝ) : ℝ :=
  aD Y 1 * dD Y 0 + aD Y 2 * (dD Y 1 - dD Y 0)

macro "dt2" : tactic =>
  `(tactic| (simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]; ring))

theorem E_gen (Y : Fin 7 → Fin 3 → ℝ) (i j v : Fin 7) :
    (Matrix.of ![Y j - Y i, Y v - Y i, rho244 Y]).det =
      (dD Y j - dD Y i) * (aD Y v - aD Y i) - (aD Y j - aD Y i) * (dD Y v - dD Y i) := by
  unfold rho244 cr244 aD dD; dt2

section tab
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

theorem aD0 : aD Y 0 = 0 := by unfold aD; dt2
theorem aD3 (H : Facts Y s t) : aD Y 3 = 0 := H.h345
theorem aD4 : aD Y 4 = 0 := by unfold aD; dt2
theorem aD5 : aD Y 5 = 0 := by unfold aD; dt2
theorem dD2z : dD Y 2 = 0 := by unfold dD; dt2
theorem dD3z : dD Y 3 = 0 := by unfold dD; dt2
theorem dD6z : dD Y 6 = 0 := by unfold dD; dt2

/-- rho components -/
theorem rho_x (H : Facts Y s t) : rho244 Y 0 = Y 3 0 * (aD Y 2 - aD Y 6) := by
  unfold rho244 cr244 aD
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring

theorem rho_y (H : Facts Y s t) : rho244 Y 1 = Lam244 Y := by
  unfold rho244 cr244 Lam244 aD dD
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring

theorem rho_z (H : Facts Y s t) : rho244 Y 2 = - Lam2_244 Y := by
  unfold rho244 cr244 Lam2_244 aD dD
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring

theorem id40 (H : Facts Y s t) :
    aD Y 1 * (dD Y 0 - dD Y 4) = Y 4 2 * Lam244 Y + Y 4 1 * Lam2_244 Y := by
  unfold Lam244 Lam2_244 aD dD
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring

theorem id50 (H : Facts Y s t) :
    aD Y 1 * (dD Y 0 - dD Y 5) = Y 5 2 * Lam244 Y + Y 5 1 * Lam2_244 Y := by
  unfold Lam244 Lam2_244 aD dD
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring

theorem id124 (H : Facts Y s t) :
    (dD Y 2 - dD Y 1) * (aD Y 4 - aD Y 1) - (aD Y 2 - aD Y 1) * (dD Y 4 - dD Y 1) =
      Y 4 2 * (Y 3 0 * (aD Y 2 - aD Y 6)) + Y 4 0 * Lam2_244 Y := by
  unfold Lam2_244 aD dD
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring

theorem id125 (H : Facts Y s t) :
    (dD Y 2 - dD Y 1) * (aD Y 5 - aD Y 1) - (aD Y 2 - aD Y 1) * (dD Y 5 - dD Y 1) =
      Y 5 2 * (Y 3 0 * (aD Y 2 - aD Y 6)) + Y 5 0 * Lam2_244 Y := by
  unfold Lam2_244 aD dD
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring

theorem d1_eq (H : Facts Y s t) : dD Y 1 = Y 3 0 := by
  unfold dD
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring


/-- the perturbation direction -/
def dvec (Y : Fin 7 → Fin 3 → ℝ) (m : ℝ) : Fin 3 → ℝ :=
  ![1 + m * Y 4 0, m * (Y 4 1 - 1), m * Y 4 2]

theorem h3_of (H : Facts Y s t) :
    Y 3 = s • (Y 4 - ![1, 0, 0]) + t • (Y 5 - ![1, 0, 0]) + ![1, 0, 0] := by
  rw [← H.hY0]; exact eq_add_of_sub_eq H.hx3

theorem z23 (H : Facts Y s t) (m : ℝ) :
    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, dvec Y m]).det =
      (Y 3 1 + Y 3 2 - 1) + m * dD Y 4 := by
  unfold dvec dD
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring

theorem z12 (H : Facts Y s t) (m : ℝ) :
    (Matrix.of ![Y 2 - Y 1, Y 6 - Y 1, dvec Y m]).det = 1 + m * Y 4 0 := by
  unfold dvec
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]; ring

theorem z34_0 (H : Facts Y s t) (m : ℝ) :
    (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, dvec Y m]).det = t * (aD Y 1 + m * aD Y 2) := by
  unfold dvec aD; rw [h3_of H]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    H.hY0, H.hY1, H.hY2, H.hY6]; ring

theorem z34_5 (H : Facts Y s t) (m : ℝ) :
    (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, dvec Y m]).det = (s + t - 1) * (aD Y 1 + m * aD Y 2) := by
  unfold dvec aD; rw [h3_of H]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    H.hY0, H.hY1, H.hY2, H.hY6]; ring

theorem z40_3 (H : Facts Y s t) (m : ℝ) :
    (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, dvec Y m]).det = t * (aD Y 1 + m * aD Y 2) := by
  unfold dvec aD; rw [h3_of H]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    H.hY0, H.hY1, H.hY2, H.hY6]; ring

theorem z40_5 (H : Facts Y s t) (m : ℝ) :
    (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, dvec Y m]).det = aD Y 1 + m * aD Y 2 := by
  unfold dvec aD
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    H.hY0, H.hY1, H.hY2, H.hY6]; ring

set_option maxHeartbeats 3200000 in
theorem rho_mem_closure_cellSet_244 (H : Facts Y s t)
    (hLam : 0 < Lam244 Y) (hLam2 : 0 < Lam2_244 Y) (ha : aD Y 6 ≤ aD Y 2) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y01234 Y)) ∧
      rho244 Y ∈ closure (cellSet (Finset.univ.image Y) (y01234 Y)) := by
  have ha1 : 0 < aD Y 1 := H.a1
  have ha2 : 0 < aD Y 2 := H.a2
  have ha6 : 0 < aD Y 6 := H.a6
  have hD0 : 0 < dD Y 0 := H.d0
  have hD1 : 0 < dD Y 1 := H.d1
  have hD4 : 0 < dD Y 4 := H.d4
  have hD5 : 0 < dD Y 5 := H.d5
  have hL : 0 < aD Y 1 * dD Y 0 + aD Y 6 * (dD Y 1 - dD Y 0) := hLam
  have hL2 : 0 < aD Y 1 * dD Y 0 + aD Y 2 * (dD Y 1 - dD Y 0) := hLam2
  have hD40 : dD Y 4 < dD Y 0 := by
    have h := id40 H
    have : 0 < aD Y 1 * (dD Y 0 - dD Y 4) := by
      rw [h]; exact add_pos (mul_pos H.p42 hLam) (mul_pos H.p41 hLam2)
    have := (mul_pos_iff_of_pos_left ha1).mp this; linarith
  have hD50 : dD Y 5 < dD Y 0 := by
    have h := id50 H
    have : 0 < aD Y 1 * (dD Y 0 - dD Y 5) := by
      rw [h]; exact add_pos (mul_pos H.p52 hLam) (mul_pos H.p51 hLam2)
    have := (mul_pos_iff_of_pos_left ha1).mp this; linarith
  have hm0 : 0 < (|Y 3 1 + Y 3 2 - 1| + 1) / dD Y 4 := div_pos (by positivity) hD4
  obtain ⟨m, hm, hmpos⟩ : ∃ m : ℝ, m * dD Y 4 = |Y 3 1 + Y 3 2 - 1| + 1 ∧ 0 < m :=
    ⟨_, div_mul_cancel₀ _ hD4.ne', hm0⟩
  have hX : 0 < aD Y 1 + m * aD Y 2 := add_pos ha1 (mul_pos hmpos ha2)
  have hy0 : y01234 Y 0 = Y 0 := rfl
  have hy1 : y01234 Y 1 = Y 1 := rfl
  have hy2 : y01234 Y 2 = Y 2 := rfl
  have hy3 : y01234 Y 3 = Y 3 := rfl
  have hy4 : y01234 Y 4 = Y 4 := rfl
  have hy01 : y01234 Y (0 + 1) = Y 1 := rfl
  have hy11 : y01234 Y (1 + 1) = Y 2 := rfl
  have hy21 : y01234 Y (2 + 1) = Y 3 := rfl
  have hy31 : y01234 Y (3 + 1) = Y 4 := rfl
  have hy41 : y01234 Y (4 + 1) = Y 0 := rfl
  refine mem_closure_cellSet_dir (d := dvec Y m) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc5 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · -- E01 v2
    left; rw [hy0, hy01, E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]
    nlinarith [hL2]
  · left; rw [hy0, hy01, E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]
    nlinarith [mul_pos ha1 hD0]
  · left; rw [hy0, hy01, E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]
    nlinarith [mul_pos ha1 (sub_pos.2 hD40)]
  · left; rw [hy0, hy01, E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]
    nlinarith [mul_pos ha1 (sub_pos.2 hD50)]
  · left; rw [hy0, hy01, E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]
    nlinarith [hL]
  · -- E12 v0
    left; rw [hy1, hy11, E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]
    nlinarith [hL2]
  · left; rw [hy1, hy11, E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]
    nlinarith [mul_pos ha2 hD1]
  · left; rw [hy1, hy11, E_gen, id124 H]
    exact add_pos_of_nonneg_of_pos (mul_nonneg H.p42.le (mul_nonneg H.p30.le (sub_nonneg.2 ha)))
      (mul_pos H.p40 hLam2)
  · left; rw [hy1, hy11, E_gen, id125 H]
    exact add_pos_of_nonneg_of_pos (mul_nonneg H.p52.le (mul_nonneg H.p30.le (sub_nonneg.2 ha)))
      (mul_pos H.p50 hLam2)
  · rcases ha.lt_or_eq with h | h
    · left; rw [hy1, hy11, E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]
      nlinarith [mul_pos hD1 (sub_pos.2 h)]
    · right; rw [hy1, hy11]; refine ⟨?_, ?_⟩
      · rw [E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; rw [h]; ring
      · rw [z12 H]; nlinarith [mul_pos hmpos H.p40]
  · -- E23
    left; rw [hy2, hy21, E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]
    nlinarith [mul_pos ha2 hD0]
  · left; rw [hy2, hy21, E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]
    nlinarith [mul_pos ha2 hD1]
  · left; rw [hy2, hy21, E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]
    nlinarith [mul_pos ha2 hD4]
  · left; rw [hy2, hy21, E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]
    nlinarith [mul_pos ha2 hD5]
  · right; rw [hy2, hy21]; refine ⟨?_, ?_⟩
    · rw [E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; ring
    · rw [z23 H, hm]; linarith [neg_abs_le (Y 3 1 + Y 3 2 - 1)]
  · -- E34
    right; rw [hy3, hy31]; refine ⟨?_, ?_⟩
    · rw [E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; ring
    · rw [z34_0 H]; exact mul_pos H.ht hX
  · left; rw [hy3, hy31, E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]
    nlinarith [mul_pos hD4 ha1]
  · left; rw [hy3, hy31, E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]
    nlinarith [mul_pos hD4 ha2]
  · right; rw [hy3, hy31]; refine ⟨?_, ?_⟩
    · rw [E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; ring
    · rw [z34_5 H]; exact mul_pos H.hst hX
  · left; rw [hy3, hy31, E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]
    nlinarith [mul_pos hD4 ha6]
  · -- E40
    left; rw [hy4, hy41, E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]
    nlinarith [mul_pos (sub_pos.2 hD40) ha1]
  · left; rw [hy4, hy41, E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]
    nlinarith [mul_pos (sub_pos.2 hD40) ha2]
  · right; rw [hy4, hy41]; refine ⟨?_, ?_⟩
    · rw [E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; ring
    · rw [z40_3 H]; exact mul_pos H.ht hX
  · right; rw [hy4, hy41]; refine ⟨?_, ?_⟩
    · rw [E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]; ring
    · rw [z40_5 H]; exact hX
  · left; rw [hy4, hy41, E_gen]; simp only [aD0, aD3 H, aD4, aD5, dD2z, dD3z, dD6z]
    nlinarith [mul_pos (sub_pos.2 hD40) ha6]

/-- convSet closure for `σ = x0 - x1` on the cycle 0,1,2,3,4. -/
theorem sigmaA_mem_closure_convSet (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y01234 Y))
    (hN : 0 ≤ (Y 3 1 - 1) * (Y 4 2 - Y 3 2) - Y 3 2 * (Y 4 1 - Y 3 1)) :
    (Y 0 - Y 1) ∈ closure (convSet (y01234 Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (y01234_inj H) y01234_mem hq₀) fun i => ?_
  have hy0 : y01234 Y 0 = Y 0 := rfl
  have hy1 : y01234 Y 1 = Y 1 := rfl
  have hy2 : y01234 Y 2 = Y 2 := rfl
  have hy3 : y01234 Y 3 = Y 3 := rfl
  have hy4 : y01234 Y 4 = Y 4 := rfl
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · have h1 : y01234 Y (0 + 1) = Y 1 := rfl
    have h2 : y01234 Y (0 + 2) = Y 2 := rfl
    dsimp [omega]; rw [hy0, h1, h2]
    have h : (Matrix.of ![Y 1 - Y 0, Y 2 - Y 0, Y 0 - Y 1]).det = 0 := by dt H
    rw [h]
  · have h1 : y01234 Y (1 + 1) = Y 2 := rfl
    have h2 : y01234 Y (1 + 2) = Y 3 := rfl
    dsimp [omega]; rw [hy1, h1, h2]
    have h : (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, Y 0 - Y 1]).det = Y 3 2 := by dt H
    rw [h]; exact H.p32.le
  · have h1 : y01234 Y (2 + 1) = Y 3 := rfl
    have h2 : y01234 Y (2 + 2) = Y 4 := rfl
    dsimp [omega]; rw [hy2, h1, h2]
    have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 0 - Y 1]).det =
        (Y 3 1 - 1) * (Y 4 2 - Y 3 2) - Y 3 2 * (Y 4 1 - Y 3 1) := by dt H
    rw [h]; exact hN
  · have h1 : y01234 Y (3 + 1) = Y 4 := rfl
    have h2 : y01234 Y (3 + 2) = Y 0 := rfl
    dsimp [omega]; rw [hy3, h1, h2]
    have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 0 - Y 1]).det = t * aD Y 1 := by
      unfold aD; rw [h3_of H]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        H.hY0, H.hY1, H.hY2, H.hY6]; ring
    rw [h]; exact (mul_pos H.ht H.a1).le
  · have h1 : y01234 Y (4 + 1) = Y 0 := rfl
    have h2 : y01234 Y (4 + 2) = Y 1 := rfl
    dsimp [omega]; rw [hy4, h1, h2]
    have h : (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, Y 0 - Y 1]).det = 0 := by dt H
    rw [h]

theorem c01234n_A_of_not_rupert (H : Facts Y s t)
    (hLam : 0 < Lam244 Y) (hLam2 : 0 < Lam2_244 Y) (ha : aD Y 6 ≤ aD Y 2)
    (hN : 0 ≤ (Y 3 1 - 1) * (Y 4 2 - Y 3 2) - Y 3 2 * (Y 4 1 - Y 3 1))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 0 - Y 1)) ⬝ᵥ rho244 Y := by
  obtain ⟨hq₀, hρ⟩ := rho_mem_closure_cellSet_244 H hLam hLam2 ha
  have hσ := sigmaA_mem_closure_convSet H hq₀ hN
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (y01234 Y)
    (y01234_inj H) (Finset.univ.image Y) y01234_mem hρ hσ hlt)

theorem c01234n_B_of_not_rupert (H : Facts Y s t)
    (hLam : 0 < Lam244 Y) (hLam2 : 0 < Lam2_244 Y) (ha : aD Y 6 ≤ aD Y 2)
    (hL1 : Y 3 2 ≤ Y 4 2) (hL2 : Y 4 0 * Y 3 2 ≤ Y 4 2 * Y 3 0) (hqb : Y 4 1 ≤ Y 3 1)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 4)) ⬝ᵥ rho244 Y := by
  obtain ⟨hq₀, hρ⟩ := rho_mem_closure_cellSet_244 H hLam hLam2 ha
  have hσ := sigma_mem_closure_convSet_01234 H hq₀ hL1 hL2 hqb
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (y01234 Y)
    (y01234_inj H) (Finset.univ.image Y) y01234_mem hρ hσ hlt)


/-! ### Satisfiability: exact point with g = 0 (seam), all hypotheses of both rows. -/

noncomputable def Yex : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![99559/44400, 8593/5550, 18473/11100],
    ![33/20, 2/5, 11/5], ![11/4, 11/4, 1/2], ![0, 0, 1]]

theorem Yex_facts : Facts Yex (13/20) (52/111) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i; fin_cases i <;> norm_num [Yex]
  all_goals (norm_num [Yex, Matrix.det_fin_three])

theorem Yex_g0 : (Matrix.of ![Yex 4 - Yex 0, Yex 6 - Yex 0, Yex 3 - Yex 2]).det = 0 := by
  norm_num [Yex, Matrix.det_fin_three]

theorem Yex_hyps :
    0 < Lam244 Yex ∧ 0 < Lam2_244 Yex ∧ aD Yex 6 ≤ aD Yex 2 ∧
    0 ≤ (Yex 3 1 - 1) * (Yex 4 2 - Yex 3 2) - Yex 3 2 * (Yex 4 1 - Yex 3 1) ∧
    Yex 3 2 ≤ Yex 4 2 ∧ Yex 4 0 * Yex 3 2 ≤ Yex 4 2 * Yex 3 0 ∧ Yex 4 1 ≤ Yex 3 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Lam244, Lam2_244, aD, dD, Yex, Matrix.det_fin_three]

end tab
end Minimality.RowC01234N
