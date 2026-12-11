module

public import Minimality.TailRow2346

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.TailRowsEG

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.TailRowsE Minimality.TailRow2346

def dF (Y : Fin 7 → Fin 3 → ℝ) (k : Fin 7) : ℝ :=
  (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y k - Y 2]).det * (-1)
def dBk (Y : Fin 7 → Fin 3 → ℝ) (k : Fin 7) : ℝ :=
  (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y k - Y 0]).det
def A4 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 4 0 + Y 4 2 - 1
def e0d (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det

def cr3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
def dotp (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
def nE (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (Y 3 - Y 2) (Y 5 - Y 2)
def nG (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (Y 4 - Y 0) (Y 6 - Y 0)

/-- The common ray `rho = n_E x n_G` of the two tail rows (Carbon A236 (3), (4)). -/
def rho3 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(-dBk Y 2) * dF Y 1 - A4 Y * dF Y 6, Y 4 1 * (dF Y 0 - dF Y 6),
    A4 Y * dF Y 0 - (-dBk Y 2) * dF Y 1]

def dir3 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  cr3 (nG Y) (rho3 Y) + cr3 (rho3 Y) (nE Y)

set_option hygiene false in
macro "chk2" : tactic => `(tactic| (
  simp only [dA1, dA2, dA6, dB2, dg, dD4, dF, dBk, A4, e0d, rho3, cr3, nE, nG, dir3, dotp,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply, H.hY0, H.hY1, H.hY2, H.hY6]
  try rw [e30, e31, e32]
  ring))

lemma x3coords {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) ∧ Y 3 1 = s * Y 4 1 + t * Y 5 1 ∧
      Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun H.hx3 0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith
  · have := congrFun H.hx3 1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith
  · have := congrFun H.hx3 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at this; simp at this; linarith

lemma det_eq_dot (u w d : Fin 3 → ℝ) :
    (Matrix.of ![u, w, d]).det = dotp (cr3 u w) d := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, cr3, dotp]; ring

lemma dirlem (n1 n2 r : Fin 3 → ℝ) (h : r = cr3 n1 n2) :
    dotp n1 (cr3 n2 r + cr3 r n1) = dotp r r ∧ dotp n2 (cr3 n2 r + cr3 r n1) = dotp r r := by
  subst h
  simp only [dotp, cr3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> ring

lemma rho_eq {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    rho3 Y = cr3 (nE Y) (nG Y) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  funext i
  fin_cases i <;> chk2

lemma zdirE {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (u w : Fin 3 → ℝ)
    (h : cr3 u w = nE Y) : (Matrix.of ![u, w, dir3 Y]).det = dotp (rho3 Y) (rho3 Y) := by
  rw [det_eq_dot, h]; exact (dirlem _ _ _ (rho_eq H)).1

lemma zdirG {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (u w : Fin 3 → ℝ)
    (h : cr3 u w = nG Y) : (Matrix.of ![u, w, dir3 Y]).det = dotp (rho3 Y) (rho3 Y) := by
  rw [det_eq_dot, h]; exact (dirlem _ _ _ (rho_eq H)).2

lemma dotp_pos (r : Fin 3 → ℝ) (h : r 1 ≠ 0) : 0 < dotp r r := by
  unfold dotp; nlinarith [sq_pos_of_ne_zero h, sq_nonneg (r 0), sq_nonneg (r 2)]

lemma zc5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

def yC3 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 2, Y 6]
def yC4 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 5 → Fin 3 → ℝ := ![Y 0, Y 4, Y 6, Y 3, Y 5]

lemma yC3_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : Function.Injective (yC3 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc4 i
  have hj := zc4 j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [yC3] at hij; exact absurd hij (hne _ _ (by decide)))

lemma yC3_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, yC3 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

lemma yC4_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : Function.Injective (yC4 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc5 i
  have hj := zc5 j
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [yC4] at hij; exact absurd hij (hne _ _ (by decide)))

lemma yC4_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 5, yC4 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

set_option maxHeartbeats 8000000 in
theorem rho3_closure_c0526 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht1 : t < 1) (hg : dg Y < 0) (hF : dF Y 6 < dF Y 4)
    (h3c : 0 < (-dBk Y 2) * dF Y 1 - A4 Y * dF Y 6)
    (h3d : 0 < dA6 Y * (dF Y 0 - dF Y 1) - Y 4 1 * dF Y 0) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yC3 Y)) ∧
      rho3 Y ∈ closure (cellSet (Finset.univ.image Y) (yC3 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have ha2 : 0 < dA2 Y := H.a2
  have ha6 : 0 < dA6 Y := H.a6
  have hF0 : 0 < dF Y 0 := H.f0
  have hF1 : 0 < dF Y 1 := H.f1
  have hF4 : 0 < dF Y 4 := H.f4
  have hF6 : 0 < dF Y 6 := H.f6
  have hbk1 : 0 < -dBk Y 1 := neg_pos.mpr H.b1
  have hm : 0 < -dBk Y 2 := neg_pos.mpr H.b2
  have hbk2 : 0 < -dBk Y 2 := neg_pos.mpr H.b2
  have hbk3 : 0 < -dBk Y 3 := neg_pos.mpr H.b3
  have hbk5 : 0 < -dBk Y 5 := neg_pos.mpr H.b5
  have hF04 : dF Y 0 - dF Y 4 = (1 - t) * dA2 Y := by chk2
  have hdgeq : dg Y = (-dBk Y 2) - t * dA6 Y := by chk2
  have ht1p : 0 < 1 - t := sub_pos.mpr ht1
  have hF06 : 0 < dF Y 0 - dF Y 6 := by nlinarith [mul_pos ht1p ha2]
  have hF46 : 0 < dF Y 4 - dF Y 6 := sub_pos.mpr hF
  have hng : 0 < -dg Y := neg_pos.mpr hg
  have hAm : 0 < dA6 Y - (-dBk Y 2) := by nlinarith [mul_pos ht1p ha6]
  have hρ1 : rho3 Y 1 ≠ 0 := by
    have : rho3 Y 1 = Y 4 1 * (dF Y 0 - dF Y 6) := by simp [rho3]
    rw [this]; exact (mul_pos H.p41 hF06).ne'
  have hdd : 0 < dotp (rho3 Y) (rho3 Y) := dotp_pos _ hρ1
  have hy0 : yC3 Y 0 = Y 0 := rfl
  have hy1 : yC3 Y 1 = Y 5 := rfl
  have hy2 : yC3 Y 2 = Y 2 := rfl
  have hy3 : yC3 Y 3 = Y 6 := rfl
  refine mem_closure_cellSet_dir (d := dir3 Y) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc4 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · -- E05 v1
    have h : (Matrix.of ![Y 5 - Y 0, Y 1 - Y 0, rho3 Y]).det = dA6 Y * (dF Y 0 - dF Y 1) - Y 4 1 * dF Y 0 := by chk2
    exact Or.inl (lt_of_lt_of_eq h3d h.symm)
  · -- E05 v2
    have h : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, rho3 Y]).det = (dF Y 0) * (dA6 Y - (-dBk Y 2)) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hF0 hAm) h.symm)
  · -- E05 v3
    have h : (Matrix.of ![Y 5 - Y 0, Y 3 - Y 0, rho3 Y]).det = (dF Y 0) * (dA6 Y) * (1 - t) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos hF0 ha6) ht1p) h.symm)
  · -- E05 v4
    have h : (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, rho3 Y]).det = (dA6 Y) * (dA2 Y) * (1 - t) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ha6 ha2) ht1p) h.symm)
  · -- E05 v6
    have h : (Matrix.of ![Y 5 - Y 0, Y 6 - Y 0, rho3 Y]).det = (dA6 Y) * (dF Y 0 - dF Y 6) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos ha6 hF06) h.symm)
  · -- E52 v0
    have h : (Matrix.of ![Y 2 - Y 5, Y 0 - Y 5, rho3 Y]).det = (dA6 Y - (-dBk Y 2)) * (dF Y 0) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hAm hF0) h.symm)
  · -- E52 v1
    have h : (Matrix.of ![Y 2 - Y 5, Y 1 - Y 5, rho3 Y]).det = (dA6 Y - (-dBk Y 2)) * (dF Y 1) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hAm hF1) h.symm)
  · -- E52 v3
    have h0 : (Matrix.of ![Y 2 - Y 5, Y 3 - Y 5, rho3 Y]).det = 0 := by chk2
    have hc : cr3 (Y 2 - Y 5) (Y 3 - Y 5) = nE Y := by
      funext i; fin_cases i <;> simp [cr3, nE, nG] <;> ring
    exact Or.inr ⟨h0, lt_of_lt_of_eq hdd (zdirE H _ _ hc).symm⟩
  · -- E52 v4
    have h : (Matrix.of ![Y 2 - Y 5, Y 4 - Y 5, rho3 Y]).det = (dA6 Y - (-dBk Y 2)) * (dF Y 4) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hAm hF4) h.symm)
  · -- E52 v6
    have h : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, rho3 Y]).det = (dA6 Y - (-dBk Y 2)) * (dF Y 6) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hAm hF6) h.symm)
  · -- E26 v0
    have h : (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, rho3 Y]).det = (-dBk Y 2) * (dF Y 0 - dF Y 6) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hm hF06) h.symm)
  · -- E26 v1
    have h : (Matrix.of ![Y 6 - Y 2, Y 1 - Y 2, rho3 Y]).det = (-dBk Y 2) * dF Y 1 - A4 Y * dF Y 6 := by chk2
    exact Or.inl (lt_of_lt_of_eq h3c h.symm)
  · -- E26 v3
    have h : (Matrix.of ![Y 6 - Y 2, Y 3 - Y 2, rho3 Y]).det = (dF Y 6) * (-dg Y) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hF6 hng) h.symm)
  · -- E26 v4
    have h : (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, rho3 Y]).det = (-dBk Y 2) * (dF Y 4 - dF Y 6) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hm hF46) h.symm)
  · -- E26 v5
    have h : (Matrix.of ![Y 6 - Y 2, Y 5 - Y 2, rho3 Y]).det = (dF Y 6) * (dA6 Y - (-dBk Y 2)) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hF6 hAm) h.symm)
  · -- E60 v1
    have h : (Matrix.of ![Y 0 - Y 6, Y 1 - Y 6, rho3 Y]).det = (dF Y 0 - dF Y 6) * (-dBk Y 1) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hF06 hbk1) h.symm)
  · -- E60 v2
    have h : (Matrix.of ![Y 0 - Y 6, Y 2 - Y 6, rho3 Y]).det = (dF Y 0 - dF Y 6) * (-dBk Y 2) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hF06 hbk2) h.symm)
  · -- E60 v3
    have h : (Matrix.of ![Y 0 - Y 6, Y 3 - Y 6, rho3 Y]).det = (dF Y 0 - dF Y 6) * (-dBk Y 3) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hF06 hbk3) h.symm)
  · -- E60 v4
    have h0 : (Matrix.of ![Y 0 - Y 6, Y 4 - Y 6, rho3 Y]).det = 0 := by chk2
    have hc : cr3 (Y 0 - Y 6) (Y 4 - Y 6) = nG Y := by
      funext i; fin_cases i <;> simp [cr3, nE, nG] <;> ring
    exact Or.inr ⟨h0, lt_of_lt_of_eq hdd (zdirG H _ _ hc).symm⟩
  · -- E60 v5
    have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, rho3 Y]).det = (dF Y 0 - dF Y 6) * (-dBk Y 5) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hF06 hbk5) h.symm)

set_option maxHeartbeats 8000000 in
theorem rho3_closure_c04635 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht1 : 1 < t) (hg : dg Y < 0) (hF : dF Y 4 < dF Y 6)
    (h4c : dA6 Y < -dBk Y 2)
    (h4d : 0 < dF Y 6 * (e0d Y - Y 4 1) - e0d Y * dF Y 1)
    (h4e : 0 < dA6 Y * (dF Y 1 - dF Y 0) + Y 4 1 * dF Y 0) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yC4 Y)) ∧
      rho3 Y ∈ closure (cellSet (Finset.univ.image Y) (yC4 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have ha2 : 0 < dA2 Y := H.a2
  have ha6 : 0 < dA6 Y := H.a6
  have hF0 : 0 < dF Y 0 := H.f0
  have hF1 : 0 < dF Y 1 := H.f1
  have hF4 : 0 < dF Y 4 := H.f4
  have hF6 : 0 < dF Y 6 := H.f6
  have hbk1 : 0 < -dBk Y 1 := neg_pos.mpr H.b1
  have hm : 0 < -dBk Y 2 := neg_pos.mpr H.b2
  have hbk2 : 0 < -dBk Y 2 := neg_pos.mpr H.b2
  have hbk3 : 0 < -dBk Y 3 := neg_pos.mpr H.b3
  have hbk5 : 0 < -dBk Y 5 := neg_pos.mpr H.b5
  have hF04 : dF Y 0 - dF Y 4 = (1 - t) * dA2 Y := by chk2
  have ht1p : 0 < t - 1 := sub_pos.mpr ht1
  have he0 : 0 < e0d Y := H.e0
  have hF64 : 0 < dF Y 6 - dF Y 4 := sub_pos.mpr hF
  have hF60 : 0 < dF Y 6 - dF Y 0 := by nlinarith [mul_pos ht1p ha2]
  have hng : 0 < -dg Y := neg_pos.mpr hg
  have hMa : 0 < (-dBk Y 2) - dA6 Y := sub_pos.mpr h4c
  have hρ1 : rho3 Y 1 ≠ 0 := by
    have : rho3 Y 1 = Y 4 1 * (dF Y 0 - dF Y 6) := by simp [rho3]
    rw [this]; exact (mul_neg_of_pos_of_neg H.p41 (by linarith)).ne
  have hdd : 0 < dotp (rho3 Y) (rho3 Y) := dotp_pos _ hρ1
  have hy0 : yC4 Y 0 = Y 0 := rfl
  have hy1 : yC4 Y 1 = Y 4 := rfl
  have hy2 : yC4 Y 2 = Y 6 := rfl
  have hy3 : yC4 Y 3 = Y 3 := rfl
  have hy4 : yC4 Y 4 = Y 5 := rfl
  refine mem_closure_cellSet_dir (d := dir3 Y) ?_
  intro i v hv hvi hvi1
  rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
  have hi := zc5 i
  have hw := fc7 w
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (exact absurd rfl hvi)
    try (exact absurd rfl hvi1)
  · -- E04 v1
    have h : (Matrix.of ![Y 4 - Y 0, Y 1 - Y 0, rho3 Y]).det = (t - 1) * (dA2 Y) * (-dBk Y 1) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ht1p ha2) hbk1) h.symm)
  · -- E04 v2
    have h : (Matrix.of ![Y 4 - Y 0, Y 2 - Y 0, rho3 Y]).det = (t - 1) * (dA2 Y) * (-dBk Y 2) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ht1p ha2) hbk2) h.symm)
  · -- E04 v3
    have h : (Matrix.of ![Y 4 - Y 0, Y 3 - Y 0, rho3 Y]).det = (t - 1) * (dA2 Y) * (-dBk Y 3) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ht1p ha2) hbk3) h.symm)
  · -- E04 v5
    have h : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, rho3 Y]).det = (t - 1) * (dA2 Y) * (-dBk Y 5) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ht1p ha2) hbk5) h.symm)
  · -- E04 v6
    have h0 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, rho3 Y]).det = 0 := by chk2
    have hc : cr3 (Y 4 - Y 0) (Y 6 - Y 0) = nG Y := by
      funext i; fin_cases i <;> simp [cr3, nE, nG] <;> ring
    exact Or.inr ⟨h0, lt_of_lt_of_eq hdd (zdirG H _ _ hc).symm⟩
  · -- E46 v0
    have h0 : (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, rho3 Y]).det = 0 := by chk2
    have hc : cr3 (Y 6 - Y 4) (Y 0 - Y 4) = nG Y := by
      funext i; fin_cases i <;> simp [cr3, nE, nG] <;> ring
    exact Or.inr ⟨h0, lt_of_lt_of_eq hdd (zdirG H _ _ hc).symm⟩
  · -- E46 v1
    have h : (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, rho3 Y]).det = (dF Y 6 - dF Y 4) * (-dBk Y 1) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hF64 hbk1) h.symm)
  · -- E46 v2
    have h : (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, rho3 Y]).det = (dF Y 6 - dF Y 4) * (-dBk Y 2) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hF64 hbk2) h.symm)
  · -- E46 v3
    have h : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, rho3 Y]).det = (dF Y 6 - dF Y 4) * (-dBk Y 3) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hF64 hbk3) h.symm)
  · -- E46 v5
    have h : (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, rho3 Y]).det = (dF Y 6 - dF Y 4) * (-dBk Y 5) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hF64 hbk5) h.symm)
  · -- E63 v0
    have h : (Matrix.of ![Y 3 - Y 6, Y 0 - Y 6, rho3 Y]).det = (e0d Y) * (dF Y 6 - dF Y 0) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos he0 hF60) h.symm)
  · -- E63 v1
    have h : (Matrix.of ![Y 3 - Y 6, Y 1 - Y 6, rho3 Y]).det = dF Y 6 * (e0d Y - Y 4 1) - e0d Y * dF Y 1 := by chk2
    exact Or.inl (lt_of_lt_of_eq h4d h.symm)
  · -- E63 v2
    have h : (Matrix.of ![Y 3 - Y 6, Y 2 - Y 6, rho3 Y]).det = (dF Y 6) * (-dg Y) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hF6 hng) h.symm)
  · -- E63 v4
    have h : (Matrix.of ![Y 3 - Y 6, Y 4 - Y 6, rho3 Y]).det = (e0d Y) * (dF Y 6 - dF Y 4) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos he0 hF64) h.symm)
  · -- E63 v5
    have h : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, rho3 Y]).det = (dF Y 6) * (dA6 Y) * (t - 1) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos hF6 ha6) ht1p) h.symm)
  · -- E35 v0
    have h : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, rho3 Y]).det = (t - 1) * (dA6 Y) * (dF Y 0) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ht1p ha6) hF0) h.symm)
  · -- E35 v1
    have h : (Matrix.of ![Y 5 - Y 3, Y 1 - Y 3, rho3 Y]).det = (t - 1) * (dA6 Y) * (dF Y 1) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ht1p ha6) hF1) h.symm)
  · -- E35 v2
    have h0 : (Matrix.of ![Y 5 - Y 3, Y 2 - Y 3, rho3 Y]).det = 0 := by chk2
    have hc : cr3 (Y 5 - Y 3) (Y 2 - Y 3) = nE Y := by
      funext i; fin_cases i <;> simp [cr3, nE, nG] <;> ring
    exact Or.inr ⟨h0, lt_of_lt_of_eq hdd (zdirE H _ _ hc).symm⟩
  · -- E35 v4
    have h : (Matrix.of ![Y 5 - Y 3, Y 4 - Y 3, rho3 Y]).det = (t - 1) * (dA6 Y) * (dF Y 4) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ht1p ha6) hF4) h.symm)
  · -- E35 v6
    have h : (Matrix.of ![Y 5 - Y 3, Y 6 - Y 3, rho3 Y]).det = (t - 1) * (dA6 Y) * (dF Y 6) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ht1p ha6) hF6) h.symm)
  · -- E50 v1
    have h : (Matrix.of ![Y 0 - Y 5, Y 1 - Y 5, rho3 Y]).det = dA6 Y * (dF Y 1 - dF Y 0) + Y 4 1 * dF Y 0 := by chk2
    exact Or.inl (lt_of_lt_of_eq h4e h.symm)
  · -- E50 v2
    have h : (Matrix.of ![Y 0 - Y 5, Y 2 - Y 5, rho3 Y]).det = (dF Y 0) * ((-dBk Y 2) - dA6 Y) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos hF0 hMa) h.symm)
  · -- E50 v3
    have h : (Matrix.of ![Y 0 - Y 5, Y 3 - Y 5, rho3 Y]).det = (dF Y 0) * (dA6 Y) * (t - 1) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos hF0 ha6) ht1p) h.symm)
  · -- E50 v4
    have h : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, rho3 Y]).det = (dA6 Y) * (dA2 Y) * (t - 1) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos ha6 ha2) ht1p) h.symm)
  · -- E50 v6
    have h : (Matrix.of ![Y 0 - Y 5, Y 6 - Y 5, rho3 Y]).det = (dA6 Y) * (dF Y 6 - dF Y 0) := by chk2
    exact Or.inl (lt_of_lt_of_eq (mul_pos ha6 hF60) h.symm)

lemma sig3 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yC3 Y)) (σ : Fin 3 → ℝ)
    (h0 : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, σ]).det) (h1 : 0 ≤ (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, σ]).det) (h2 : 0 ≤ (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, σ]).det) (h3 : 0 ≤ (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, σ]).det) :
    σ ∈ closure (convSet (yC3 Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (yC3_inj H) yC3_mem hq₀) fun i => ?_
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl
  · have e0 : yC3 Y (0 + 1) = Y 5 := rfl
    have e1 : yC3 Y (0 + 2) = Y 2 := rfl
    have e2 : yC3 Y 0 = Y 0 := rfl
    dsimp [omega]; rw [e2, e0, e1]; exact h0
  · have e0 : yC3 Y (1 + 1) = Y 2 := rfl
    have e1 : yC3 Y (1 + 2) = Y 6 := rfl
    have e2 : yC3 Y 1 = Y 5 := rfl
    dsimp [omega]; rw [e2, e0, e1]; exact h1
  · have e0 : yC3 Y (2 + 1) = Y 6 := rfl
    have e1 : yC3 Y (2 + 2) = Y 0 := rfl
    have e2 : yC3 Y 2 = Y 2 := rfl
    dsimp [omega]; rw [e2, e0, e1]; exact h2
  · have e0 : yC3 Y (3 + 1) = Y 0 := rfl
    have e1 : yC3 Y (3 + 2) = Y 5 := rfl
    have e2 : yC3 Y 3 = Y 6 := rfl
    dsimp [omega]; rw [e2, e0, e1]; exact h3

lemma sig4 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yC4 Y)) (σ : Fin 3 → ℝ)
    (h0 : 0 ≤ (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, σ]).det) (h1 : 0 ≤ (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, σ]).det) (h2 : 0 ≤ (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, σ]).det) (h3 : 0 ≤ (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, σ]).det) (h4 : 0 ≤ (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, σ]).det) :
    σ ∈ closure (convSet (yC4 Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (yC4_inj H) yC4_mem hq₀) fun i => ?_
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · have e0 : yC4 Y (0 + 1) = Y 4 := rfl
    have e1 : yC4 Y (0 + 2) = Y 6 := rfl
    have e2 : yC4 Y 0 = Y 0 := rfl
    dsimp [omega]; rw [e2, e0, e1]; exact h0
  · have e0 : yC4 Y (1 + 1) = Y 6 := rfl
    have e1 : yC4 Y (1 + 2) = Y 3 := rfl
    have e2 : yC4 Y 1 = Y 4 := rfl
    dsimp [omega]; rw [e2, e0, e1]; exact h1
  · have e0 : yC4 Y (2 + 1) = Y 3 := rfl
    have e1 : yC4 Y (2 + 2) = Y 5 := rfl
    have e2 : yC4 Y 2 = Y 6 := rfl
    dsimp [omega]; rw [e2, e0, e1]; exact h2
  · have e0 : yC4 Y (3 + 1) = Y 5 := rfl
    have e1 : yC4 Y (3 + 2) = Y 0 := rfl
    have e2 : yC4 Y 3 = Y 3 := rfl
    dsimp [omega]; rw [e2, e0, e1]; exact h3
  · have e0 : yC4 Y (4 + 1) = Y 0 := rfl
    have e1 : yC4 Y (4 + 2) = Y 4 := rfl
    have e2 : yC4 Y 4 = Y 5 := rfl
    dsimp [omega]; rw [e2, e0, e1]; exact h4

/-- Tail conv-pair row (3): cycle `(x0, x5, x2, x6)`, `σ = x6 - x0`.  Strict literals. -/
theorem c0526_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht1 : t < 1) (hg : dg Y < 0) (hF : dF Y 6 < dF Y 4)
    (h3c : 0 < (-dBk Y 2) * dF Y 1 - A4 Y * dF Y 6)
    (h3d : 0 < dA6 Y * (dF Y 0 - dF Y 1) - Y 4 1 * dF Y 0)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ rho3 Y := by
  obtain ⟨hq₀, hρ⟩ := rho3_closure_c0526 H ht1 hg hF h3c h3d
  have hc6 : 0 < -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := neg_pos.mpr H.c6
  have hσ := sig3 H hq₀ (Y 6 - Y 0)
    (by have h : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, Y 6 - Y 0]).det =
          -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by chk2
        rw [h]; exact hc6.le)
    (by have h : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, Y 6 - Y 0]).det =
          -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by chk2
        rw [h]; exact hc6.le)
    (by have h : (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, Y 6 - Y 0]).det = 0 := by chk2
        rw [h])
    (by have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, Y 6 - Y 0]).det = 0 := by chk2
        rw [h])
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (yC3 Y)
    (yC3_inj H) (Finset.univ.image Y) yC3_mem hρ hσ hlt)

/-- Variant of (3) with `σ = x5 - x0`. -/
theorem c0526_of_not_rupert5 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht1 : t < 1) (hg : dg Y < 0) (hF : dF Y 6 < dF Y 4)
    (h3c : 0 < (-dBk Y 2) * dF Y 1 - A4 Y * dF Y 6)
    (h3d : 0 < dA6 Y * (dF Y 0 - dF Y 1) - Y 4 1 * dF Y 0)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 5 - Y 0)) ⬝ᵥ rho3 Y := by
  obtain ⟨hq₀, hρ⟩ := rho3_closure_c0526 H ht1 hg hF h3c h3d
  have hc6 : 0 < -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := neg_pos.mpr H.c6
  have hσ := sig3 H hq₀ (Y 5 - Y 0)
    (by have h : (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, Y 5 - Y 0]).det = 0 := by chk2
        rw [h])
    (by have h : (Matrix.of ![Y 2 - Y 5, Y 6 - Y 5, Y 5 - Y 0]).det =
          -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by chk2
        rw [h]; exact hc6.le)
    (by have h : (Matrix.of ![Y 6 - Y 2, Y 0 - Y 2, Y 5 - Y 0]).det =
          -(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det := by chk2
        rw [h]; exact hc6.le)
    (by have h : (Matrix.of ![Y 0 - Y 6, Y 5 - Y 6, Y 5 - Y 0]).det = 0 := by chk2
        rw [h])
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (yC3 Y)
    (yC3_inj H) (Finset.univ.image Y) yC3_mem hρ hσ hlt)

/-- Tail conv-pair row (4): cycle `(x0, x4, x6, x3, x5)`, `σ = x6 - x3`.  Strict literals. -/
theorem c04635_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht1 : 1 < t) (hg : dg Y < 0) (hF : dF Y 4 < dF Y 6)
    (h4c : dA6 Y < -dBk Y 2)
    (h4d : 0 < dF Y 6 * (e0d Y - Y 4 1) - e0d Y * dF Y 1)
    (h4e : 0 < dA6 Y * (dF Y 1 - dF Y 0) + Y 4 1 * dF Y 0)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 6 - Y 3)) ⬝ᵥ rho3 Y := by
  obtain ⟨hq₀, hρ⟩ := rho3_closure_c04635 H ht1 hg hF h4c h4d h4e
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have hσ := sig4 H hq₀ (Y 6 - Y 3)
    (by have h : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 6 - Y 3]).det = e0d Y := by chk2
        rw [h]; exact H.e0.le)
    (by have h : (Matrix.of ![Y 6 - Y 4, Y 3 - Y 4, Y 6 - Y 3]).det = 0 := by chk2
        rw [h])
    (by have h : (Matrix.of ![Y 3 - Y 6, Y 5 - Y 6, Y 6 - Y 3]).det = 0 := by chk2
        rw [h])
    (by have h : (Matrix.of ![Y 5 - Y 3, Y 0 - Y 3, Y 6 - Y 3]).det = s * dA6 Y := by chk2
        rw [h]; exact (mul_pos H.hs H.a6).le)
    (by have h : (Matrix.of ![Y 0 - Y 5, Y 4 - Y 5, Y 6 - Y 3]).det = dA6 Y := by chk2
        rw [h]; exact H.a6.le)
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 5) E hE (yC4 Y)
    (yC4_inj H) (Finset.univ.image Y) yC4_mem hρ hσ hlt)

/-! Satisfiable instances. -/
noncomputable def Yex3 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![7/2, 5, 59/4], ![2, 1, 6], ![2, 6, 11/2], ![0, 0, 1]]
noncomputable def Yex4 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![11/2, 17/2, 15/2], ![4, 4, 9/2], ![2, 3, 2], ![0, 0, 1]]

lemma facts_ex3 : Facts Yex3 2 (1/2) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [Yex3] <;> (try norm_num))
  | (simp [Yex3, Matrix.det_fin_three]; try norm_num)

lemma facts_ex4 : Facts Yex4 1 (3/2) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (funext i; fin_cases i <;> simp [Yex4] <;> (try norm_num))
  | (simp [Yex4, Matrix.det_fin_three]; try norm_num)

lemma lits_ex3 : (1/2 : ℝ) < 1 ∧ dg Yex3 < 0 ∧ dF Yex3 6 < dF Yex3 4 ∧
    0 < (-dBk Yex3 2) * dF Yex3 1 - A4 Yex3 * dF Yex3 6 ∧
    0 < dA6 Yex3 * (dF Yex3 0 - dF Yex3 1) - Yex3 4 1 * dF Yex3 0 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩ <;>
  simp [Yex3, dg, dF, dBk, A4, dA6, Matrix.det_fin_three] <;> norm_num

lemma lits_ex4 : 1 < (3/2 : ℝ) ∧ dg Yex4 < 0 ∧ dF Yex4 4 < dF Yex4 6 ∧
    dA6 Yex4 < -dBk Yex4 2 ∧
    0 < dF Yex4 6 * (e0d Yex4 - Yex4 4 1) - e0d Yex4 * dF Yex4 1 ∧
    0 < dA6 Yex4 * (dF Yex4 1 - dF Yex4 0) + Yex4 4 1 * dF Yex4 0 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [Yex4, dg, dF, dBk, A4, dA6, e0d, Matrix.det_fin_three] <;> norm_num

end Minimality.TailRowsEG
