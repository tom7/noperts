module

public import Minimality.TailRowsEG
public import Minimality.RowDirs
public import Minimality.HeadRowsC0234

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.TailRowsB

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows
  Minimality.TailRowsE Minimality.TailRow2346 Minimality.TailRowsEG

def nZ (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (Y 2 - Y 0) (Y 1 - Y 0)
def nA (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (Y 6 - Y 2) (Y 1 - Y 2)
def nC (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (Y 2 - Y 0) (Y 5 - Y 0)
def mc6 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 5 0 + Y 5 1 + Y 5 2 - 1
def D5d (Y : Fin 7 → Fin 3 → ℝ) : ℝ := Y 5 0 + Y 5 1 - 1

/-- row (3) ray: `n_012 x n_G = (F1, F0 - F1, 0)` -/
def rhoT3 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![dF Y 1, dF Y 0 - dF Y 1, 0]
/-- row (6) ray: `n_126 x n_C = (0, D5, f)` -/
def rhoT6 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![0, D5d Y, Y 5 2]
def dirT3 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (nZ Y) (rhoT3 Y) + cr3 (rhoT3 Y) (nE Y)
def dirT6 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr3 (nC Y) (rhoT6 Y) + cr3 (rhoT6 Y) (nA Y)

set_option hygiene false in
macro "chk3" : tactic => `(tactic| (
  simp only [dA1, dA2, dA6, dB2, dg, dD4, dF, dBk, A4, e0d, rho3, cr3, nE, nG, dir3, dotp,
    nZ, nA, nC, mc6, D5d, rhoT3, rhoT6, dirT3, dirT6,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply, H.hY0, H.hY1, H.hY2, H.hY6]
  try rw [e30, e31, e32]
  first | ring1 | ring_nf))

lemma dotp_pos0 (r : Fin 3 → ℝ) (h : r 0 ≠ 0) : 0 < dotp r r := RowDirs.dotp_pos0 r h

/-! ## cycle (0,2,6,4) -/
def y0264 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 2, Y 6, Y 4]

lemma y0264_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (y0264 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc4 i
  have hj := zc4 j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y0264] at hij; exact absurd hij (hne _ _ (by decide)))

lemma y0264_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, y0264 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

lemma sig0264 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq₀ : ∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (y0264 Y)) (σ : Fin 3 → ℝ)
    (h0 : 0 ≤ (Matrix.of ![Y 2 - Y 0, Y 6 - Y 0, σ]).det)
    (h1 : 0 ≤ (Matrix.of ![Y 6 - Y 2, Y 4 - Y 2, σ]).det)
    (h2 : 0 ≤ (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, σ]).det)
    (h3 : 0 ≤ (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, σ]).det) :
    σ ∈ closure (convSet (y0264 Y)) := by
  obtain ⟨q₀, hq₀⟩ := hq₀
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (y0264_inj H) y0264_mem hq₀) fun i => ?_
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl
  · dsimp [omega]; exact h0
  · dsimp [omega]; exact h1
  · dsimp [omega]; exact h2
  · dsimp [omega]; exact h3

/-! ## Row (4) -/

/-! ## Row (3) -/

/-! ## Row (6) -/

/-! ## Satisfiable instance: tail shape s205M205_002687 of tail_sel.lines (s = 11297/100000,
t = 1231073/1000000); all literals of rows (3) and (6) hold strictly. -/

end Minimality.TailRowsB
