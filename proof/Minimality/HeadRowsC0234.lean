module

public import Minimality.TailRowsE

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.HeadRowsC0234

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.TailRowsE

def dA2 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det
def dA6 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
def dB2 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det
def dB5 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det
def dg (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det
def dH0 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det
def dH4 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det
def dH5 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det
def dE0 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det

def y0234 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 2, Y 3, Y 4]

lemma y_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) : Function.Injective (y0234 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc4 i
  have hj := zc4 j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y0234] at hij; exact absurd hij (hne _ _ (by decide)))

lemma y_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, y0234 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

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

set_option hygiene false in
macro "chk" : tactic => `(tactic| (
  simp only [dA2, dA6, dB2, dB5, dg, dH0, dH4, dH5, dE0, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1, H.hY2,
    H.hY6]
  try simp only [e30, e31, e32]
  ring))

lemma sigma_helper {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0234 Y)) (σ : Fin 3 → ℝ)
    (h0 : 0 ≤ (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, σ]).det)
    (h1 : 0 ≤ (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, σ]).det)
    (h2 : 0 ≤ (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, σ]).det)
    (h3 : 0 ≤ (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, σ]).det) :
    σ ∈ closure (convSet (y0234 Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (y_inj H) y_mem hq₀) fun i => ?_
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl
  · dsimp [omega]; exact h0
  · dsimp [omega]; exact h1
  · dsimp [omega]; exact h2
  · dsimp [omega]; exact h3

/-! ## Row (3): rho3 = (p, W, 0), sigma3 = x0 - x2 -/

/-! ## Row (4): rho4 = (A4, b, 0), sigma4 = x3 - x4 -/

theorem sigma4_mem {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0234 Y)) :
    (Y 3 - Y 4) ∈ closure (convSet (y0234 Y)) := by
  obtain ⟨e30, e31, e32⟩ := x3coords H
  have ha2 : 0 < dA2 Y := H.a2
  refine sigma_helper H hq₀ _ ?_ ?_ ?_ ?_
  · have h : (Matrix.of ![Y 2 - Y 0, Y 3 - Y 0, Y 3 - Y 4]).det = t * dA2 Y := by chk
    rw [h]; exact (mul_pos H.ht ha2).le
  · have h : (Matrix.of ![Y 3 - Y 2, Y 4 - Y 2, Y 3 - Y 4]).det = 0 := by chk
    exact h.ge
  · have h : (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, Y 3 - Y 4]).det = 0 := by chk
    exact h.ge
  · have h : (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, Y 3 - Y 4]).det = t * dA2 Y := by chk
    rw [h]; exact (mul_pos H.ht ha2).le

/-! ## Head instance (s208headM16_021464) -/

end Minimality.HeadRowsC0234
