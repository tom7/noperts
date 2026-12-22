module

public import Minimality.PStarPivot
public import Minimality.TailRow12346
public import Minimality.ViewSOS

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Minimality.TailALFlip

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailRowsE

macro "dt" H:term : tactic =>
  `(tactic| (simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, ($H).hY0, ($H).hY1, ($H).hY2, ($H).hY6]; ring))

/-- the 5-cycle `0,1,2,3,4` -/
def y01234 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 5 → Fin 3 → ℝ := ![Y 0, Y 1, Y 2, Y 3, Y 4]

lemma y01234_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (y01234 Y) := by
  have hne := ne_all H
  intro i j hij
  have hi := zc5 i
  have hj := zc5 j
  rcases hi with rfl | rfl | rfl | rfl | rfl <;>
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (dsimp [y01234] at hij; exact absurd hij (hne _ _ (by decide)))

lemma y01234_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 5, y01234 Y i ∈ (Finset.univ.image Y : Finset (Fin 3 → ℝ)) := by
  intro i
  have hi := zc5 i
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

/-! Row 3: cycle 1,2,3,4,6, sigma = x1 - x2. -/

end Minimality.TailALFlip
