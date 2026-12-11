module

public import Minimality.HeadRowsC
public import Minimality.HeadRowsB
public import Minimality.PStarPivot

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.HeadRowsD

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailRowsE
  Minimality.TailFlipFacet Minimality.TailALFlip Minimality.RowC01234N Minimality.HeadRowsC0234
  Minimality.HeadRowsB Minimality.HeadRowsC

set_option hygiene false in
macro "chk255" H:term : tactic => `(tactic| (
  simp only [rho1a, rho2a, rho4m, rho4p, aD, dD, eD, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, ($H).hY0, ($H).hY1, ($H).hY2, ($H).hY6]
  try simp only [e30, e31, e32]
  ring))

/-! ## rho vectors, cell normals, directions -/

noncomputable def rho1a (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![aD Y 1 - aD Y 6, 0, -aD Y 1]
noncomputable def rho2a (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]
noncomputable def rho4m (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![eD Y 2 - eD Y 1, eD Y 1 - eD Y 0, 0]
noncomputable def rho4p (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![eD Y 1 - eD Y 2, eD Y 0 - eD Y 1, 0]

def dirv (n1 n2 : Fin 3 → ℝ) : Fin 3 → ℝ := cr244 n2 (cr244 n1 n2) + cr244 (cr244 n1 n2) n1

lemma det_eq_dot' (u w d : Fin 3 → ℝ) :
    (Matrix.of ![u, w, d]).det = dot3 (cr244 u w) d := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, cr244, dot3]; ring

/-- `n1 . d = n2 . d = |n1 x n2|^2` for `d = n2 x r + r x n1`, `r = n1 x n2`. -/
lemma dirlem' (n1 n2 : Fin 3 → ℝ) :
    dot3 n1 (dirv n1 n2) = dot3 (cr244 n1 n2) (cr244 n1 n2) ∧
    dot3 n2 (dirv n1 n2) = dot3 (cr244 n1 n2) (cr244 n1 n2) := by
  simp only [dirv, dot3, cr244, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  constructor <;> ring

lemma dir_pos (n1 n2 : Fin 3 → ℝ) (h : 0 < dot3 (cr244 n1 n2) (cr244 n1 n2)) :
    0 < dot3 n1 (dirv n1 n2) ∧ 0 < dot3 n2 (dirv n1 n2) := by
  rw [(dirlem' n1 n2).1, (dirlem' n1 n2).2]; exact ⟨h, h⟩

def nHa (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr244 (Y 4 - Y 0) (Y 5 - Y 0)
def nAa (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr244 (Y 1 - Y 0) (Y 6 - Y 0)
def dir1a (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := dirv (nHa Y) (nAa Y)
def nA2 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr244 (Y 6 - Y 2) (Y 3 - Y 2)
def nB2 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr244 (Y 0 - Y 6) (Y 1 - Y 6)
def dir2a (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := dirv (nB2 Y) (nA2 Y)
def nA4 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr244 (Y 2 - Y 0) (Y 1 - Y 0)
def nB4 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr244 (Y 4 - Y 3) (Y 6 - Y 3)
def dir4m (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := dirv (nB4 Y) (nA4 Y)
def dir4p (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := dirv (nA4 Y) (nB4 Y)

lemma hrho1a {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    cr244 (nHa Y) (nAa Y) = rho1a Y := by
  unfold nHa nAa rho1a
  funext i
  fin_cases i <;>
    simp [cr244, aD, Matrix.det_fin_three, H.hY0, H.hY1, H.hY2, H.hY6, Matrix.vecHead, Matrix.vecTail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;> ring

lemma hrho2a {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    cr244 (nB2 Y) (nA2 Y) = rho2a Y := by
  unfold nA2 nB2 rho2a
  funext i
  fin_cases i <;>
    simp [cr244, H.hY0, H.hY1, H.hY2, H.hY6, Matrix.vecHead, Matrix.vecTail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;> ring

lemma hrho4m {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    cr244 (nB4 Y) (nA4 Y) = rho4m Y := by
  unfold nA4 nB4 rho4m
  funext i
  fin_cases i <;>
    simp [cr244, eD, Matrix.det_fin_three, H.hY0, H.hY1, H.hY2, H.hY6, Matrix.vecHead, Matrix.vecTail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;> ring

lemma hrho4p {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    cr244 (nA4 Y) (nB4 Y) = rho4p Y := by
  unfold nA4 nB4 rho4p
  funext i
  fin_cases i <;>
    simp [cr244, eD, Matrix.det_fin_three, H.hY0, H.hY1, H.hY2, H.hY6, Matrix.vecHead, Matrix.vecTail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;> ring

lemma pos1a {Y : Fin 7 → Fin 3 → ℝ} (ha1 : 0 < aD Y 1) : 0 < dot3 (rho1a Y) (rho1a Y) := by
  unfold dot3 rho1a
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [mul_pos ha1 ha1, sq_nonneg (aD Y 1 - aD Y 6)]

lemma pos2a {Y : Fin 7 → Fin 3 → ℝ} (hp : 0 < Y 3 0) : 0 < dot3 (rho2a Y) (rho2a Y) := by
  unfold dot3 rho2a
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [mul_pos hp hp, sq_nonneg (Y 3 1 + Y 3 2 - 1)]

lemma pos4m {Y : Fin 7 → Fin 3 → ℝ} (h : 0 < eD Y 2 - eD Y 1) : 0 < dot3 (rho4m Y) (rho4m Y) := by
  unfold dot3 rho4m
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [mul_pos h h, sq_nonneg (eD Y 1 - eD Y 0)]

lemma pos4p {Y : Fin 7 → Fin 3 → ℝ} (h : 0 < eD Y 1 - eD Y 2) : 0 < dot3 (rho4p Y) (rho4p Y) := by
  unfold dot3 rho4p
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [mul_pos h h, sq_nonneg (eD Y 0 - eD Y 1)]

lemma det_x3 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (w : Fin 3 → ℝ) :
    (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, w]).det = s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, w]).det := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma det_x4 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (w : Fin 3 → ℝ) :
    (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, w]).det = (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, w]).det := by
  chk255 H

lemma lam_id {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    dD Y 0 * aD Y 1 - (Y 3 1 + Y 3 2 - 1) * aD Y 6 = Y 3 1 * aD Y 2 + (1 - Y 3 1) * aD Y 6 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

/-! ## zero-cell direction lemmas -/

lemma z1_A {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (ha1 : 0 < aD Y 1) :
    0 < (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, dir1a Y]).det := by
  rw [det_eq_dot']
  exact (dir_pos (nHa Y) (nAa Y) (by rw [hrho1a H]; exact pos1a ha1)).2

lemma z1_B {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (ha1 : 0 < aD Y 1) (hs : 0 < s) :
    0 < (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, dir1a Y]).det := by
  rw [det_x3 H, det_eq_dot']
  exact mul_pos hs (dir_pos (nHa Y) (nAa Y) (by rw [hrho1a H]; exact pos1a ha1)).1

lemma z1_C {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (ha1 : 0 < aD Y 1) :
    0 < (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, dir1a Y]).det := by
  rw [det_x4 H, det_eq_dot']
  exact (dir_pos (nHa Y) (nAa Y) (by rw [hrho1a H]; exact pos1a ha1)).1

lemma z2_A {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hp : 0 < Y 3 0) :
    0 < (Matrix.of ![Y 6 - Y 2, Y 3 - Y 2, dir2a Y]).det := by
  rw [det_eq_dot']
  exact (dir_pos (nB2 Y) (nA2 Y) (by rw [hrho2a H]; exact pos2a hp)).2

lemma z2_B {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hp : 0 < Y 3 0) :
    0 < (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, dir2a Y]).det := by
  rw [det_eq_dot']
  exact (dir_pos (nB2 Y) (nA2 Y) (by rw [hrho2a H]; exact pos2a hp)).1

lemma z4m_A {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (h : 0 < eD Y 2 - eD Y 1) :
    0 < (Matrix.of ![Y 2 - Y 0, Y 1 - Y 0, dir4m Y]).det := by
  rw [det_eq_dot']
  exact (dir_pos (nB4 Y) (nA4 Y) (by rw [hrho4m H]; exact pos4m h)).2

lemma z4m_B {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (h : 0 < eD Y 2 - eD Y 1) :
    0 < (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, dir4m Y]).det := by
  rw [det_eq_dot']
  exact (dir_pos (nB4 Y) (nA4 Y) (by rw [hrho4m H]; exact pos4m h)).1

lemma z4p_A {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (h : 0 < eD Y 1 - eD Y 2) :
    0 < (Matrix.of ![Y 2 - Y 0, Y 1 - Y 0, dir4p Y]).det := by
  rw [det_eq_dot']
  exact (dir_pos (nA4 Y) (nB4 Y) (by rw [hrho4p H]; exact pos4p h)).1

lemma z4p_B {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (h : 0 < eD Y 1 - eD Y 2) :
    0 < (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, dir4p Y]).det := by
  rw [det_eq_dot']
  exact (dir_pos (nA4 Y) (nB4 Y) (by rw [hrho4p H]; exact pos4p h)).2

/-! ## cycles (0,1,2,5) and (0,5,2,6) and conv sides -/

def y0125 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 1, Y 2, Y 5]
def y0526 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 2, Y 6]

lemma y0125_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : Function.Injective (y0125 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc4 i
  have hj := zc4 j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y0125] at hij; exact absurd hij (hne _ _ (by decide)))

lemma y0125_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, y0125 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

lemma y0526_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : Function.Injective (y0526 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc4 i
  have hj := zc4 j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y0526] at hij; exact absurd hij (hne _ _ (by decide)))

lemma y0526_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, y0526 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

lemma sigma_helper0125 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0125 Y)) (σ : Fin 3 → ℝ)
    (h0 : 0 ≤ (Matrix.of ![Y 1 - Y 0, Y 2 - Y 0, σ]).det)
    (h1 : 0 ≤ (Matrix.of ![Y 2 - Y 1, Y 5 - Y 1, σ]).det)
    (h2 : 0 ≤ (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, σ]).det)
    (h3 : 0 ≤ (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, σ]).det) :
    σ ∈ closure (convSet (y0125 Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (y0125_inj H) y0125_mem hq₀) fun i => ?_
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

lemma sigma_helper0526 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0526 Y)) (σ : Fin 3 → ℝ)
    (h0 : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, σ]).det)
    (h1 : 0 ≤ (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, σ]).det)
    (h2 : 0 ≤ (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, σ]).det)
    (h3 : 0 ≤ (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, σ]).det) :
    σ ∈ closure (convSet (y0526 Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (y0526_inj H) y0526_mem hq₀) fun i => ?_
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem sigma0125 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0125 Y)) :
    (Y 2 - Y 5) ∈ closure (convSet (y0125 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  refine sigma_helper0125 H hq₀ _ ?_ ?_ ?_ ?_
  · have h : (Matrix.of ![Y 1 - Y 0, Y 2 - Y 0, Y 2 - Y 5]).det = Y 5 2 := by chk255 H
    rw [h]; exact H.p52.le
  · have h : (Matrix.of ![Y 2 - Y 1, Y 5 - Y 1, Y 2 - Y 5]).det = 0 := by chk255 H
    exact h.ge
  · have h : (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, Y 2 - Y 5]).det = 0 := by chk255 H
    exact h.ge
  · have h : (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, Y 2 - Y 5]).det = Y 5 2 := by chk255 H
    rw [h]; exact H.p52.le

theorem sigma0526 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0526 Y)) :
    (Y 5 - Y 0) ∈ closure (convSet (y0526 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hc6 := H.c6
  refine sigma_helper0526 H hq₀ _ ?_ ?_ ?_ ?_
  · have h : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, Y 5 - Y 0]).det = 0 := by chk255 H
    exact h.ge
  · have h : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, Y 5 - Y 0]).det =
        -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by chk255 H
    rw [h]; exact (neg_pos.2 hc6).le
  · have h : (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, Y 5 - Y 0]).det =
        -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by chk255 H
    rw [h]; exact (neg_pos.2 hc6).le
  · have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, Y 5 - Y 0]).det = 0 := by chk255 H
    exact h.ge

/-! ## generated cell identities -/

lemma r1a_012 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 1 - Y 0, Y 2 - Y 0, rho1a Y]).det = aD Y 1 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_013 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 1 - Y 0, Y 3 - Y 0, rho1a Y]).det = Y 3 1 * aD Y 1 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_014 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 1 - Y 0, Y 4 - Y 0, rho1a Y]).det = Y 4 1 * aD Y 1 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_015 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 1 - Y 0, Y 5 - Y 0, rho1a Y]).det = Y 5 1 * aD Y 1 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_016 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, rho1a Y]).det = 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_501 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, rho1a Y]).det = Y 5 1 * aD Y 1 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_502 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, rho1a Y]).det = Y 5 1 * aD Y 2 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_503 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, rho1a Y]).det = 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_504 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, rho1a Y]).det = 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_506 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, rho1a Y]).det = Y 5 1 * aD Y 6 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_120 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 1, Y 0 - Y 1, rho1a Y]).det = aD Y 1 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_126 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 1, Y 6 - Y 1, rho1a Y]).det = aD Y 1 - aD Y 6 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_123 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 1, Y 3 - Y 1, rho1a Y]).det = Y 3 0 * aD Y 1 + Y 3 2 * (aD Y 1 - aD Y 6) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_124 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 1, Y 4 - Y 1, rho1a Y]).det = Y 4 0 * aD Y 1 + Y 4 2 * (aD Y 1 - aD Y 6) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_125 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 1, Y 5 - Y 1, rho1a Y]).det = Y 5 0 * aD Y 1 + Y 5 2 * (aD Y 1 - aD Y 6) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_250 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 2, Y 0 - Y 2, rho1a Y]).det = Y 5 1 * aD Y 2 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_251 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 2, Y 1 - Y 2, rho1a Y]).det = Y 5 1 * aD Y 2 + (1 - Y 5 1) * aD Y 1 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_253 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 2, Y 3 - Y 2, rho1a Y]).det = (Y 5 1 - Y 3 1) * aD Y 2 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_254 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 2, Y 4 - Y 2, rho1a Y]).det = (Y 5 1 - Y 4 1) * aD Y 2 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r1a_256 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 2, Y 6 - Y 2, rho1a Y]).det = Y 5 1 * aD Y 2 + (1 - Y 5 1) * aD Y 6 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_260 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, rho2a Y]).det = dD Y 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_261 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, rho2a Y]).det = Y 3 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_263 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 6 - Y 2, Y 3 - Y 2, rho2a Y]).det = 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_264 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, rho2a Y]).det = dD Y 4 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_265 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 6 - Y 2, Y 5 - Y 2, rho2a Y]).det = dD Y 5 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_601 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, rho2a Y]).det = 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_602 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, rho2a Y]).det = dD Y 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_603 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, rho2a Y]).det = Y 3 1 * dD Y 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_604 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, rho2a Y]).det = Y 4 1 * dD Y 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_605 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, rho2a Y]).det = Y 5 1 * dD Y 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_520 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 5, Y 0 - Y 5, rho2a Y]).det = Y 5 1 * dD Y 0 - (dD Y 0 - dD Y 5) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_521 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 5, Y 1 - Y 5, rho2a Y]).det = dD Y 5 + (Y 5 1 - 1) * Y 3 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_523 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 5, Y 3 - Y 5, rho2a Y]).det = dD Y 5 * (1 - Y 3 1) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_524 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, rho2a Y]).det = dD Y 5 * (1 - Y 4 1) + (Y 5 1 - 1) * dD Y 4 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_526 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, rho2a Y]).det = dD Y 5 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_051 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, rho2a Y]).det = Y 5 1 * (Y 3 1 + Y 3 2 - 1) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_052 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, rho2a Y]).det = Y 5 1 * dD Y 0 - (dD Y 0 - dD Y 5) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_053 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, rho2a Y]).det = s * (dD Y 0 * aD Y 1 - (Y 3 1 + Y 3 2 - 1) * aD Y 6) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_054 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, rho2a Y]).det = (dD Y 0 * aD Y 1 - (Y 3 1 + Y 3 2 - 1) * aD Y 6) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r2a_056 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, rho2a Y]).det = Y 5 1 * dD Y 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_021 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 0, Y 1 - Y 0, rho4m Y]).det = 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_023 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, rho4m Y]).det = (eD Y 2 - eD Y 0) * Y 3 2 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_024 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 0, Y 4 - Y 0, rho4m Y]).det = (eD Y 2 - eD Y 0) * Y 4 2 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_025 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, rho4m Y]).det = (eD Y 2 - eD Y 0) * Y 5 2 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_026 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, rho4m Y]).det = (eD Y 2 - eD Y 0) * 1 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_230 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, rho4m Y]).det = Y 3 2 * (eD Y 2 - eD Y 0) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_231 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, rho4m Y]).det = Y 3 2 * (eD Y 2 - eD Y 1) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_234 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, rho4m Y]).det = eD Y 2 * (Y 3 2 - Y 4 2) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_235 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, rho4m Y]).det = Y 3 2 * (eD Y 2 - eD Y 5) - Y 5 2 * eD Y 2 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_236 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, rho4m Y]).det = eD Y 2 * (Y 3 2 - 1) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_346 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, rho4m Y]).det = 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_340 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, rho4m Y]).det = (Y 3 2 - Y 4 2) * eD Y 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_341 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rho4m Y]).det = (Y 3 2 - Y 4 2) * eD Y 1 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_342 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 3, Y 2 - Y 3, rho4m Y]).det = (Y 3 2 - Y 4 2) * eD Y 2 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_345 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, rho4m Y]).det = (Y 3 2 - Y 4 2) * eD Y 5 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_401 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, rho4m Y]).det = Y 4 2 * (eD Y 1 - eD Y 0) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_402 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, rho4m Y]).det = Y 4 2 * (eD Y 2 - eD Y 0) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_403 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, rho4m Y]).det = eD Y 0 * (Y 3 2 - Y 4 2) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_405 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, rho4m Y]).det = aD Y 6 * (Y 3 2 - Y 4 2) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4m_406 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rho4m Y]).det = eD Y 0 * (1 - Y 4 2) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_021 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 0, Y 1 - Y 0, rho4p Y]).det = 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_023 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, rho4p Y]).det = (eD Y 0 - eD Y 2) * Y 3 2 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_024 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 0, Y 4 - Y 0, rho4p Y]).det = (eD Y 0 - eD Y 2) * Y 4 2 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_025 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, rho4p Y]).det = (eD Y 0 - eD Y 2) * Y 5 2 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_026 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, rho4p Y]).det = (eD Y 0 - eD Y 2) * 1 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_230 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, rho4p Y]).det = Y 3 2 * (eD Y 0 - eD Y 2) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_231 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 2, Y 1 - Y 2, rho4p Y]).det = Y 3 2 * (eD Y 1 - eD Y 2) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_234 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, rho4p Y]).det = eD Y 2 * (Y 4 2 - Y 3 2) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_235 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, rho4p Y]).det = Y 5 2 * eD Y 2 - Y 3 2 * (eD Y 2 - eD Y 5) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_236 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, rho4p Y]).det = eD Y 2 * (1 - Y 3 2) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_346 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 3, Y 6 - Y 3, rho4p Y]).det = 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_340 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, rho4p Y]).det = (Y 4 2 - Y 3 2) * eD Y 0 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_341 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 3, Y 1 - Y 3, rho4p Y]).det = (Y 4 2 - Y 3 2) * eD Y 1 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_342 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 3, Y 2 - Y 3, rho4p Y]).det = (Y 4 2 - Y 3 2) * eD Y 2 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_345 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, rho4p Y]).det = (Y 4 2 - Y 3 2) * eD Y 5 := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_401 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, rho4p Y]).det = Y 4 2 * (eD Y 0 - eD Y 1) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_402 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, rho4p Y]).det = Y 4 2 * (eD Y 0 - eD Y 2) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_403 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, rho4p Y]).det = eD Y 0 * (Y 4 2 - Y 3 2) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_405 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, rho4p Y]).det = aD Y 6 * (Y 4 2 - Y 3 2) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H

lemma r4p_406 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, rho4p Y]).det = eD Y 0 * (Y 4 2 - 1) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  chk255 H
set_option maxHeartbeats 6400000 in
theorem rho1a_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (h16 : aD Y 6 < aD Y 1) (heq : Y 3 1 < Y 5 1) (heb : Y 4 1 < Y 5 1)
    (hE : 0 < Y 5 1 * aD Y 2 + (1 - Y 5 1) * aD Y 1) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0125 Y)) ∧
      rho1a Y ∈ closure (cellSet (Finset.univ.image Y) (y0125 Y)) := by
  have ha1 : 0 < aD Y 1 := H.a1
  have ha2 : 0 < aD Y 2 := H.a2
  have ha6 : 0 < aD Y 6 := H.a6
  have hD0 : 0 < dD Y 0 := H.d0
  have hD1 : 0 < dD Y 1 := H.d1
  have hD4 : 0 < dD Y 4 := H.d4
  have hD5 : 0 < dD Y 5 := H.d5
  have hE0 : 0 < eD Y 0 := H.e0
  have hE1 : 0 < eD Y 1 := H.e1
  have hE2 : 0 < eD Y 2 := H.e2
  have hE5 : 0 < eD Y 5 := H.e5
  have hpx : 0 < Y 3 0 := H.p30
  have hqy : 0 < Y 3 1 := H.p31
  have hrz : 0 < Y 3 2 := H.p32
  have hax : 0 < Y 4 0 := H.p40
  have hby : 0 < Y 4 1 := H.p41
  have hcz : 0 < Y 4 2 := H.p42
  have hdx : 0 < Y 5 0 := H.p50
  have hey : 0 < Y 5 1 := H.p51
  have hfz : 0 < Y 5 2 := H.p52
  have hs : 0 < s := H.hs
  have E256 : 0 < Y 5 1 * aD Y 2 + (1 - Y 5 1) * aD Y 6 := by
    rcases le_total (Y 5 1) 1 with h | h
    · nlinarith [mul_pos hey ha2, mul_nonneg (sub_nonneg.2 h) ha6.le]
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_pos.2 h16).le]
  have hy0 : y0125 Y 0 = Y 0 := rfl
  have hy1 : y0125 Y 1 = Y 1 := rfl
  have hy2 : y0125 Y 2 = Y 2 := rfl
  have hy3 : y0125 Y 3 = Y 5 := rfl
  have hy01 : y0125 Y (0 + 1) = Y 1 := rfl
  have hy11 : y0125 Y (1 + 1) = Y 2 := rfl
  have hy21 : y0125 Y (2 + 1) = Y 5 := rfl
  have hy31 : y0125 Y (3 + 1) = Y 0 := rfl
  refine mem_closure_cellSet_dir (d := dir1a Y) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  all_goals simp only [hy0, hy1, hy2, hy3, hy01, hy11, hy21, hy31]
  · left; rw [r1a_012 H]; exact (ha1)
  · left; rw [r1a_013 H]; exact (mul_pos hqy ha1)
  · left; rw [r1a_014 H]; exact (mul_pos hby ha1)
  · left; rw [r1a_015 H]; exact (mul_pos hey ha1)
  · right; refine ⟨by rw [r1a_016 H], z1_A H ha1⟩
  · left; rw [r1a_120 H]; exact (ha1)
  · left; rw [r1a_123 H]; exact (add_pos (mul_pos hpx ha1) (mul_pos hrz (sub_pos.2 h16)))
  · left; rw [r1a_124 H]; exact (add_pos (mul_pos hax ha1) (mul_pos hcz (sub_pos.2 h16)))
  · left; rw [r1a_125 H]; exact (add_pos (mul_pos hdx ha1) (mul_pos hfz (sub_pos.2 h16)))
  · left; rw [r1a_126 H]; exact (sub_pos.2 h16)
  · left; rw [r1a_250 H]; exact (mul_pos hey ha2)
  · left; rw [r1a_251 H]; exact (hE)
  · left; rw [r1a_253 H]; exact (mul_pos (sub_pos.2 heq) ha2)
  · left; rw [r1a_254 H]; exact (mul_pos (sub_pos.2 heb) ha2)
  · left; rw [r1a_256 H]; exact (E256)
  · left; rw [r1a_501 H]; exact (mul_pos hey ha1)
  · left; rw [r1a_502 H]; exact (mul_pos hey ha2)
  · right; refine ⟨by rw [r1a_503 H], z1_B H ha1 hs⟩
  · right; refine ⟨by rw [r1a_504 H], z1_C H ha1⟩
  · left; rw [r1a_506 H]; exact (mul_pos hey ha6)

set_option maxHeartbeats 6400000 in
theorem rho2a_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hq1 : Y 3 1 < 1) (hW : 0 < Y 3 1 + Y 3 2 - 1)
    (hl1 : dD Y 0 - dD Y 5 < Y 5 1 * dD Y 0) (hl2 : 0 < dD Y 5 + (Y 5 1 - 1) * Y 3 0)
    (hl3 : 0 < dD Y 5 * (1 - Y 4 1) + (Y 5 1 - 1) * dD Y 4) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0526 Y)) ∧
      rho2a Y ∈ closure (cellSet (Finset.univ.image Y) (y0526 Y)) := by
  have ha1 : 0 < aD Y 1 := H.a1
  have ha2 : 0 < aD Y 2 := H.a2
  have ha6 : 0 < aD Y 6 := H.a6
  have hD0 : 0 < dD Y 0 := H.d0
  have hD1 : 0 < dD Y 1 := H.d1
  have hD4 : 0 < dD Y 4 := H.d4
  have hD5 : 0 < dD Y 5 := H.d5
  have hE0 : 0 < eD Y 0 := H.e0
  have hE1 : 0 < eD Y 1 := H.e1
  have hE2 : 0 < eD Y 2 := H.e2
  have hE5 : 0 < eD Y 5 := H.e5
  have hpx : 0 < Y 3 0 := H.p30
  have hqy : 0 < Y 3 1 := H.p31
  have hrz : 0 < Y 3 2 := H.p32
  have hax : 0 < Y 4 0 := H.p40
  have hby : 0 < Y 4 1 := H.p41
  have hcz : 0 < Y 4 2 := H.p42
  have hdx : 0 < Y 5 0 := H.p50
  have hey : 0 < Y 5 1 := H.p51
  have hfz : 0 < Y 5 2 := H.p52
  have hs : 0 < s := H.hs
  have l1 : 0 < Y 5 1 * dD Y 0 - (dD Y 0 - dD Y 5) := by linarith
  have l2 := hl2
  have l3 := hl3
  have hLam : 0 < dD Y 0 * aD Y 1 - (Y 3 1 + Y 3 2 - 1) * aD Y 6 := by
    rw [lam_id H]; nlinarith [mul_pos hqy ha2, mul_pos (sub_pos.2 hq1) ha6]
  have hy0 : y0526 Y 0 = Y 0 := rfl
  have hy1 : y0526 Y 1 = Y 5 := rfl
  have hy2 : y0526 Y 2 = Y 2 := rfl
  have hy3 : y0526 Y 3 = Y 6 := rfl
  have hy01 : y0526 Y (0 + 1) = Y 5 := rfl
  have hy11 : y0526 Y (1 + 1) = Y 2 := rfl
  have hy21 : y0526 Y (2 + 1) = Y 6 := rfl
  have hy31 : y0526 Y (3 + 1) = Y 0 := rfl
  refine mem_closure_cellSet_dir (d := dir2a Y) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  all_goals simp only [hy0, hy1, hy2, hy3, hy01, hy11, hy21, hy31]
  · left; rw [r2a_051 H]; exact (mul_pos hey hW)
  · left; rw [r2a_052 H]; exact (l1)
  · left; rw [r2a_053 H]; exact (mul_pos hs hLam)
  · left; rw [r2a_054 H]; exact (hLam)
  · left; rw [r2a_056 H]; exact (mul_pos hey hD0)
  · left; rw [r2a_520 H]; exact (l1)
  · left; rw [r2a_521 H]; exact (l2)
  · left; rw [r2a_523 H]; exact (mul_pos hD5 (sub_pos.2 hq1))
  · left; rw [r2a_524 H]; exact (l3)
  · left; rw [r2a_526 H]; exact (hD5)
  · left; rw [r2a_260 H]; exact (hD0)
  · left; rw [r2a_261 H]; exact (hpx)
  · right; refine ⟨by rw [r2a_263 H], z2_A H hpx⟩
  · left; rw [r2a_264 H]; exact (hD4)
  · left; rw [r2a_265 H]; exact (hD5)
  · right; refine ⟨by rw [r2a_601 H], z2_B H hpx⟩
  · left; rw [r2a_602 H]; exact (hD0)
  · left; rw [r2a_603 H]; exact (mul_pos hqy hD0)
  · left; rw [r2a_604 H]; exact (mul_pos hby hD0)
  · left; rw [r2a_605 H]; exact (mul_pos hey hD0)

set_option maxHeartbeats 6400000 in
theorem rho4m_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (h21 : eD Y 1 < eD Y 2) (h10 : eD Y 0 < eD Y 1) (hr : 1 < Y 3 2) (hc : Y 4 2 < 1)
    (hl : Y 5 2 * eD Y 2 < Y 3 2 * (eD Y 2 - eD Y 5)) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0234 Y)) ∧
      rho4m Y ∈ closure (cellSet (Finset.univ.image Y) (y0234 Y)) := by
  have ha1 : 0 < aD Y 1 := H.a1
  have ha2 : 0 < aD Y 2 := H.a2
  have ha6 : 0 < aD Y 6 := H.a6
  have hD0 : 0 < dD Y 0 := H.d0
  have hD1 : 0 < dD Y 1 := H.d1
  have hD4 : 0 < dD Y 4 := H.d4
  have hD5 : 0 < dD Y 5 := H.d5
  have hE0 : 0 < eD Y 0 := H.e0
  have hE1 : 0 < eD Y 1 := H.e1
  have hE2 : 0 < eD Y 2 := H.e2
  have hE5 : 0 < eD Y 5 := H.e5
  have hpx : 0 < Y 3 0 := H.p30
  have hqy : 0 < Y 3 1 := H.p31
  have hrz : 0 < Y 3 2 := H.p32
  have hax : 0 < Y 4 0 := H.p40
  have hby : 0 < Y 4 1 := H.p41
  have hcz : 0 < Y 4 2 := H.p42
  have hdx : 0 < Y 5 0 := H.p50
  have hey : 0 < Y 5 1 := H.p51
  have hfz : 0 < Y 5 2 := H.p52
  have hs : 0 < s := H.hs
  have hE20 : 0 < eD Y 2 - eD Y 0 := by linarith
  have hE21 : 0 < eD Y 2 - eD Y 1 := by linarith
  have hE10 : 0 < eD Y 1 - eD Y 0 := by linarith
  have hrc : 0 < Y 3 2 - Y 4 2 := by linarith
  have hr1 : 0 < Y 3 2 - 1 := by linarith
  have hc1 : 0 < 1 - Y 4 2 := by linarith
  have hlit : 0 < Y 3 2 * (eD Y 2 - eD Y 5) - Y 5 2 * eD Y 2 := by linarith
  have hy0 : y0234 Y 0 = Y 0 := rfl
  have hy1 : y0234 Y 1 = Y 2 := rfl
  have hy2 : y0234 Y 2 = Y 3 := rfl
  have hy3 : y0234 Y 3 = Y 4 := rfl
  have hy01 : y0234 Y (0 + 1) = Y 2 := rfl
  have hy11 : y0234 Y (1 + 1) = Y 3 := rfl
  have hy21 : y0234 Y (2 + 1) = Y 4 := rfl
  have hy31 : y0234 Y (3 + 1) = Y 0 := rfl
  refine mem_closure_cellSet_dir (d := dir4m Y) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  all_goals simp only [hy0, hy1, hy2, hy3, hy01, hy11, hy21, hy31]
  · right; refine ⟨by rw [r4m_021 H], z4m_A H hE21⟩
  · left; rw [r4m_023 H]; exact (mul_pos hE20 hrz)
  · left; rw [r4m_024 H]; exact (mul_pos hE20 hcz)
  · left; rw [r4m_025 H]; exact (mul_pos hE20 hfz)
  · left; rw [r4m_026 H]; exact (mul_pos hE20 one_pos)
  · left; rw [r4m_230 H]; exact (mul_pos hrz hE20)
  · left; rw [r4m_231 H]; exact (mul_pos hrz hE21)
  · left; rw [r4m_234 H]; exact (mul_pos hE2 hrc)
  · left; rw [r4m_235 H]; exact (hlit)
  · left; rw [r4m_236 H]; exact (mul_pos hE2 hr1)
  · left; rw [r4m_340 H]; exact (mul_pos hrc hE0)
  · left; rw [r4m_341 H]; exact (mul_pos hrc hE1)
  · left; rw [r4m_342 H]; exact (mul_pos hrc hE2)
  · left; rw [r4m_345 H]; exact (mul_pos hrc hE5)
  · right; refine ⟨by rw [r4m_346 H], z4m_B H hE21⟩
  · left; rw [r4m_401 H]; exact (mul_pos hcz hE10)
  · left; rw [r4m_402 H]; exact (mul_pos hcz hE20)
  · left; rw [r4m_403 H]; exact (mul_pos hE0 hrc)
  · left; rw [r4m_405 H]; exact (mul_pos ha6 hrc)
  · left; rw [r4m_406 H]; exact (mul_pos hE0 hc1)

set_option maxHeartbeats 6400000 in
theorem rho4p_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (h21 : eD Y 2 < eD Y 1) (h10 : eD Y 1 < eD Y 0) (hr : Y 3 2 < 1) (hc : 1 < Y 4 2)
    (hl : Y 3 2 * (eD Y 2 - eD Y 5) < Y 5 2 * eD Y 2) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0234 Y)) ∧
      rho4p Y ∈ closure (cellSet (Finset.univ.image Y) (y0234 Y)) := by
  have ha1 : 0 < aD Y 1 := H.a1
  have ha2 : 0 < aD Y 2 := H.a2
  have ha6 : 0 < aD Y 6 := H.a6
  have hD0 : 0 < dD Y 0 := H.d0
  have hD1 : 0 < dD Y 1 := H.d1
  have hD4 : 0 < dD Y 4 := H.d4
  have hD5 : 0 < dD Y 5 := H.d5
  have hE0 : 0 < eD Y 0 := H.e0
  have hE1 : 0 < eD Y 1 := H.e1
  have hE2 : 0 < eD Y 2 := H.e2
  have hE5 : 0 < eD Y 5 := H.e5
  have hpx : 0 < Y 3 0 := H.p30
  have hqy : 0 < Y 3 1 := H.p31
  have hrz : 0 < Y 3 2 := H.p32
  have hax : 0 < Y 4 0 := H.p40
  have hby : 0 < Y 4 1 := H.p41
  have hcz : 0 < Y 4 2 := H.p42
  have hdx : 0 < Y 5 0 := H.p50
  have hey : 0 < Y 5 1 := H.p51
  have hfz : 0 < Y 5 2 := H.p52
  have hs : 0 < s := H.hs
  have hE20 : 0 < eD Y 0 - eD Y 2 := by linarith
  have hE21 : 0 < eD Y 1 - eD Y 2 := by linarith
  have hE10 : 0 < eD Y 0 - eD Y 1 := by linarith
  have hrc : 0 < Y 4 2 - Y 3 2 := by linarith
  have hr1 : 0 < 1 - Y 3 2 := by linarith
  have hc1 : 0 < Y 4 2 - 1 := by linarith
  have hlit : 0 < Y 5 2 * eD Y 2 - Y 3 2 * (eD Y 2 - eD Y 5) := by linarith
  have hy0 : y0234 Y 0 = Y 0 := rfl
  have hy1 : y0234 Y 1 = Y 2 := rfl
  have hy2 : y0234 Y 2 = Y 3 := rfl
  have hy3 : y0234 Y 3 = Y 4 := rfl
  have hy01 : y0234 Y (0 + 1) = Y 2 := rfl
  have hy11 : y0234 Y (1 + 1) = Y 3 := rfl
  have hy21 : y0234 Y (2 + 1) = Y 4 := rfl
  have hy31 : y0234 Y (3 + 1) = Y 0 := rfl
  refine mem_closure_cellSet_dir (d := dir4p Y) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  all_goals simp only [hy0, hy1, hy2, hy3, hy01, hy11, hy21, hy31]
  · right; refine ⟨by rw [r4p_021 H], z4p_A H hE21⟩
  · left; rw [r4p_023 H]; exact (mul_pos hE20 hrz)
  · left; rw [r4p_024 H]; exact (mul_pos hE20 hcz)
  · left; rw [r4p_025 H]; exact (mul_pos hE20 hfz)
  · left; rw [r4p_026 H]; exact (mul_pos hE20 one_pos)
  · left; rw [r4p_230 H]; exact (mul_pos hrz hE20)
  · left; rw [r4p_231 H]; exact (mul_pos hrz hE21)
  · left; rw [r4p_234 H]; exact (mul_pos hE2 hrc)
  · left; rw [r4p_235 H]; exact (hlit)
  · left; rw [r4p_236 H]; exact (mul_pos hE2 hr1)
  · left; rw [r4p_340 H]; exact (mul_pos hrc hE0)
  · left; rw [r4p_341 H]; exact (mul_pos hrc hE1)
  · left; rw [r4p_342 H]; exact (mul_pos hrc hE2)
  · left; rw [r4p_345 H]; exact (mul_pos hrc hE5)
  · right; refine ⟨by rw [r4p_346 H], z4p_B H hE21⟩
  · left; rw [r4p_401 H]; exact (mul_pos hcz hE10)
  · left; rw [r4p_402 H]; exact (mul_pos hcz hE20)
  · left; rw [r4p_403 H]; exact (mul_pos hE0 hrc)
  · left; rw [r4p_405 H]; exact (mul_pos ha6 hrc)
  · left; rw [r4p_406 H]; exact (mul_pos hE0 hc1)

/-! ## the rows -/

/-- Row (1): cycle (0,1,2,5), rho = n_D x n_016 = (a1 - a6, 0, -a1), sigma = x2 - x5.
Strict literals: all four. -/
theorem c0125_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (h16 : aD Y 6 < aD Y 1) (heq : Y 3 1 < Y 5 1) (heb : Y 4 1 < Y 5 1)
    (hE : 0 < Y 5 1 * aD Y 2 + (1 - Y 5 1) * aD Y 1)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE' : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 2 - Y 5)) ⬝ᵥ rho1a Y := by
  obtain ⟨hq₀, hρ⟩ := rho1a_mem H h16 heq heb hE
  have hσ := sigma0125 H hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE' (y0125 Y)
    (y0125_inj H) (Finset.univ.image Y) y0125_mem hρ hσ hlt)

/-- Row (2): cycle (0,5,2,6), rho = (p, 0, W) with W = q + r - 1, sigma = x5 - x0.
Literals: q < 1 (strict), W > 0 (not derived by Carbon: extra), and three strict validity literals. -/
theorem c0526h_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq1 : Y 3 1 < 1) (hW : 0 < Y 3 1 + Y 3 2 - 1)
    (hl1 : dD Y 0 - dD Y 5 < Y 5 1 * dD Y 0) (hl2 : 0 < dD Y 5 + (Y 5 1 - 1) * Y 3 0)
    (hl3 : 0 < dD Y 5 * (1 - Y 4 1) + (Y 5 1 - 1) * dD Y 4)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE' : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 5 - Y 0)) ⬝ᵥ rho2a Y := by
  obtain ⟨hq₀, hρ⟩ := rho2a_mem H hq1 hW hl1 hl2 hl3
  have hσ := sigma0526 H hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE' (y0526 Y)
    (y0526_inj H) (Finset.univ.image Y) y0526_mem hρ hσ hlt)

/-- Row (2) validity literals follow from `e >= 1` and `b < 1` (Carbon's "auto when e >= 1" needs b < 1). -/
theorem lits2_of_e_ge_one {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (he : 1 ≤ Y 5 1) (hb : Y 4 1 < 1) :
    dD Y 0 - dD Y 5 < Y 5 1 * dD Y 0 ∧ 0 < dD Y 5 + (Y 5 1 - 1) * Y 3 0 ∧
      0 < dD Y 5 * (1 - Y 4 1) + (Y 5 1 - 1) * dD Y 4 := by
  have hD0 : 0 < dD Y 0 := H.d0
  have hD4 : 0 < dD Y 4 := H.d4
  have hD5 : 0 < dD Y 5 := H.d5
  have hp : 0 < Y 3 0 := H.p30
  have h1 : 0 ≤ Y 5 1 - 1 := sub_nonneg.2 he
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg h1 hD0.le]
  · nlinarith [mul_nonneg h1 hp.le]
  · nlinarith [mul_pos hD5 (sub_pos.2 hb), mul_nonneg h1 hD4.le]

theorem c0234_E02v1_E34v6m_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (h21 : eD Y 1 < eD Y 2) (h10 : eD Y 0 < eD Y 1) (hr : 1 < Y 3 2) (hc : Y 4 2 < 1)
    (hl : Y 5 2 * eD Y 2 < Y 3 2 * (eD Y 2 - eD Y 5))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE' : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 4)) ⬝ᵥ rho4m Y := by
  obtain ⟨hq₀, hρ⟩ := rho4m_mem H h21 h10 hr hc hl
  have hσ := sigma4_mem H hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE' (y0234 Y)
    (y_inj H) (Finset.univ.image Y) y_mem hρ hσ hlt)

theorem c0234_E02v1_E34v6p_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (h21 : eD Y 2 < eD Y 1) (h10 : eD Y 1 < eD Y 0) (hr : Y 3 2 < 1) (hc : 1 < Y 4 2)
    (hl : Y 3 2 * (eD Y 2 - eD Y 5) < Y 5 2 * eD Y 2)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE' : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 3 - Y 4)) ⬝ᵥ rho4p Y := by
  obtain ⟨hq₀, hρ⟩ := rho4p_mem H h21 h10 hr hc hl
  have hσ := sigma4_mem H hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE' (y0234 Y)
    (y_inj H) (Finset.univ.image Y) y_mem hρ hσ hlt)

/-! ## HEAD points (satisfiability) -/

noncomputable def P1 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![404374661/200000000000, 84626366187/125000000000, 43453735061/31250000000],
    ![99201/200000, 15429/62500, 39549/50000],
    ![50627/100000, 462039/500000, 137797/1000000], ![0, 0, 1]]

lemma P1_facts : Facts P1 (1709917/1000000) (68959/250000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [P1] <;> norm_num)
  | (simp [P1, Matrix.det_fin_three]; try norm_num)

lemma P1_hyps :
    aD P1 6 < aD P1 1 ∧ P1 3 1 < P1 5 1 ∧ P1 4 1 < P1 5 1 ∧
      0 < P1 5 1 * aD P1 2 + (1 - P1 5 1) * aD P1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [aD, P1, Matrix.det_fin_three] <;> norm_num

lemma Y2_hyps2 :
    let Y := Minimality.HeadRowsC0234.Yex
    Y 3 1 < 1 ∧ 0 < Y 3 1 + Y 3 2 - 1 ∧ dD Y 0 - dD Y 5 < Y 5 1 * dD Y 0 ∧
      0 < dD Y 5 + (Y 5 1 - 1) * Y 3 0 ∧ 0 < dD Y 5 * (1 - Y 4 1) + (Y 5 1 - 1) * dD Y 4 := by
  intro Y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Y, Minimality.HeadRowsC0234.Yex, dD, Matrix.det_fin_three] <;> norm_num

noncomputable def P4m : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![270900131779/250000000000, 117744566069/200000000000, 3153896873017/1000000000000],
    ![560801/500000, 97/10000, 925519/1000000],
    ![37697/50000, 527079/1000000, 491943/1000000], ![0, 0, 1]]

lemma P4m_facts : Facts P4m (177613/62500) (212931/200000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [P4m] <;> norm_num)
  | (simp [P4m, Matrix.det_fin_three]; try norm_num)

lemma P4m_hyps :
    eD P4m 1 < eD P4m 2 ∧ eD P4m 0 < eD P4m 1 ∧ 1 < P4m 3 2 ∧ P4m 4 2 < 1 ∧
      P4m 5 2 * eD P4m 2 < P4m 3 2 * (eD P4m 2 - eD P4m 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [eD, P4m, Matrix.det_fin_three] <;> norm_num

noncomputable def P4p : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![931493359967/1000000000000, 114470189619/125000000000, 206066546057/250000000000],
    ![993401/500000, 11437/1000000, 1313003/1000000],
    ![583647/1000000, 13193/15625, 14707/50000], ![0, 0, 1]]

lemma P4p_facts : Facts P4p (48247/125000) (215869/200000) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [P4p] <;> norm_num)
  | (simp [P4p, Matrix.det_fin_three]; try norm_num)

lemma P4p_hyps :
    eD P4p 2 < eD P4p 1 ∧ eD P4p 1 < eD P4p 0 ∧ P4p 3 2 < 1 ∧ 1 < P4p 4 2 ∧
      P4p 3 2 * (eD P4p 2 - eD P4p 5) < P4p 5 2 * eD P4p 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [eD, P4p, Matrix.det_fin_three] <;> norm_num

end Minimality.HeadRowsD
