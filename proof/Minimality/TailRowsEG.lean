module
public import Minimality.TailRowsE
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
  first | ring1 | ring_nf))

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

lemma zc5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

def yC3 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 5, Y 2, Y 6]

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

/-! Satisfiable instances. -/

end Minimality.TailRowsEG
