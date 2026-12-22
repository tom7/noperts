module

public import Minimality.RowC01234N
public import Minimality.HeadRowsB

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality.HeadRowsC

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailRowsE
  Minimality.TailFlipFacet Minimality.TailALFlip Minimality.RowC01234N Minimality.HeadRowsC0234
  Minimality.HeadRowsB

def dot3 (u w : Fin 3 → ℝ) : ℝ := u 0 * w 0 + u 1 * w 1 + u 2 * w 2

macro "dtt" H:term : tactic =>
  `(tactic| (try rw [h3_of $H]
             simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, ($H).hY0, ($H).hY1, ($H).hY2, ($H).hY6]; ring))

/-! ## Item (2): cycle (0,1,6,3,4) -/

def nD2 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr244 (Y 3 - Y 2) (Y 6 - Y 2)
def nH2 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr244 (Y 4 - Y 0) (Y 5 - Y 0)
def dd244 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr244 (nD2 Y - nH2 Y) (rho244 Y)
def R244 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := dot3 (rho244 Y) (rho244 Y)

lemma keyG (a b : Fin 3 → ℝ) :
    dot3 a (cr244 (a - b) (cr244 a b)) = - dot3 (cr244 a b) (cr244 a b) ∧
    dot3 b (cr244 (a - b) (cr244 a b)) = - dot3 (cr244 a b) (cr244 a b) := by
  unfold dot3 cr244
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> ring

lemma key2 (Y : Fin 7 → Fin 3 → ℝ) :
    dot3 (nD2 Y) (dd244 Y) = - R244 Y ∧ dot3 (nH2 Y) (dd244 Y) = - R244 Y :=
  keyG (nD2 Y) (nH2 Y)

lemma L1 (Y : Fin 7 → Fin 3 → ℝ) (w : Fin 3 → ℝ) :
    (Matrix.of ![Y 3 - Y 6, Y 2 - Y 6, w]).det = - dot3 (nD2 Y) w := by
  unfold nD2 dot3 cr244
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply]; ring

lemma L2 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (w : Fin 3 → ℝ) :
    (Matrix.of ![Y 4 - Y 3, Y 0 - Y 3, w]).det = - t * dot3 (nH2 Y) w := by
  unfold nH2 dot3 cr244; dtt H

lemma L3 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (w : Fin 3 → ℝ) :
    (Matrix.of ![Y 4 - Y 3, Y 5 - Y 3, w]).det = - (s + t - 1) * dot3 (nH2 Y) w := by
  unfold nH2 dot3 cr244; dtt H

lemma L4 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (w : Fin 3 → ℝ) :
    (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, w]).det = - t * dot3 (nH2 Y) w := by
  unfold nH2 dot3 cr244; dtt H

lemma L5 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (w : Fin 3 → ℝ) :
    (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, w]).det = - dot3 (nH2 Y) w := by
  unfold nH2 dot3 cr244; dtt H

/-! ## Item (7): cycle (0,5,3,6) -/

noncomputable def FF7 (Y : Fin 7 → Fin 3 → ℝ) (k : Fin 7) : ℝ :=
  (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y k - Y 2]).det * (-1)
noncomputable def rho7 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![FF7 Y 1 - FF7 Y 6, 0, FF7 Y 0 - FF7 Y 1]

macro "c7" H:term : tactic =>
  `(tactic| (simp only [FF7, rho7]
             try rw [h3_of $H]
             simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, ($H).hY0, ($H).hY1, ($H).hY2, ($H).hY6]; ring))

noncomputable def R7 (Y : Fin 7 → Fin 3 → ℝ) : ℝ := dot3 (rho7 Y) (rho7 Y)
def g7 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr244 (Y 3 - Y 5) (Y 2 - Y 5)
noncomputable def d7 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := cr244 (![0, 1, 0] - g7 Y) (rho7 Y)

lemma hrho7 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    cr244 (g7 Y) ![0, 1, 0] = rho7 Y := by
  unfold g7
  simp only [rho7, FF7]
  rw [h3_of H]
  funext i
  fin_cases i <;>
    simp [cr244, Matrix.det_fin_three, H.hY0, H.hY1, H.hY2, H.hY6, Matrix.vecHead, Matrix.vecTail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two] <;> ring

lemma keyG7 (g e : Fin 3 → ℝ) :
    dot3 g (cr244 (e - g) (cr244 g e)) = dot3 (cr244 g e) (cr244 g e) ∧
    dot3 e (cr244 (e - g) (cr244 g e)) = dot3 (cr244 g e) (cr244 g e) := by
  unfold dot3 cr244
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> ring

lemma key7 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    dot3 (g7 Y) (d7 Y) = R7 Y ∧ dot3 ![0, 1, 0] (d7 Y) = R7 Y := by
  have h := hrho7 H
  unfold d7 R7
  rw [← h]
  exact keyG7 (g7 Y) ![0, 1, 0]

/-! ## Satisfiability -/

noncomputable def Y2 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![36285894627/50000000000, 9509529639/20000000000, 51707672091/50000000000],
    ![192237/200000, 155691/1000000, 7023/6250],
    ![12261/31250, 423373/500000, 1679/250000], ![0, 0, 1]]

end Minimality.HeadRowsC
