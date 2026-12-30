module

public import MinimalityExtra.TricappedCapDirectionRows

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.ViewsAlongAHubFace Minimality.FourViews

/-!
# A unimodal view with the outline `0 6 3 2 4`

The base and the cap `5` are hidden behind the hub. Going around the outline from the hub `0`, the heights fall along `6`, `3`, `2`, `4`.
-/

namespace Minimality.TricappedRows

/-- The row for the outline `0 6 3 2 4`: the heights of `6`, `3`, `2`, `4` do not fall in this order. -/
def RowA (L : Letters) : Prop := ∀ y z : ℝ, 0 < y → y + z < 1 → L.d1 * (1 - y - z) < 1 → L.d3 * (y + z - 1) < z → L.b21 * y < L.d2 →
  L.b31 * z < L.d3 → 0 < L.d3 * y + L.b32 * z →
  let h := L.h (-1) y z
  h 3 < h 6 → h 2 < h 3 → h 4 < h 2 → False

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g : ℝ³} {y z : ℝ} {L : Letters}

/-- The outline `0 6 3 2 4`. -/
theorem outline06324 (hS : Solid x) (F : Frame x d b e f g) (y0 : 0 < y) (c1 : y + z < 1) (c2 : d 1 * (1 - y - z) < 1) (c3 : d 3 * (y + z - 1) < z)
    (c4 : b 2 1 * y < d 2) (c5 : b 3 1 * z < d 3) (c6 : 0 < d 3 * y + b 3 2 * z) : HasOutline x (ray x y z) ![0, 6, 3, 2, 4] := by
  obtain ⟨⟨s123, -, -, s036, s016⟩, s024, s014, s235, s136, s124⟩ := face_signs hS F y z
  have k1 : 0 < d 2 * z + b 2 3 * y := by
    refine pos_of_mul_pos_right (a := b 3 2) ?_ F.T.ck.b1.le
    have h1 := mul_pos F.T.cj.d0 c6
    have h2 := mul_pos (sub_pos.2 F.T.jk) y0
    linarith
  have k2 : d 2 * (y + z - 1) < 0 := mul_neg_of_pos_of_neg F.T.cj.d0 (by linarith)
  refine ⟨ray_ne F y z, fun l => ?_⟩
  fin_cases l
  exacts [side_of_signs s036 s016 (by linarith) (by linarith) 0 6, side_of_signs s036 s136 (by linarith) (by linarith) 6 3,
    side_of_signs s235 s123 (by linarith) (by linarith) 3 2, side_of_signs s024 s124 (by linarith) (by linarith) 2 4,
    side_of_signs s024 s014 (by linarith) (by linarith) 4 0]

/-- **The row.** Only `0` and `6` can be peaks, and they are neighbors. -/
theorem rowA (M : Model x L) (hN : ¬ IsLocallyRupert (univ.image x)) : RowA L := by
  intro y z y0 c1 c2 c3 c4 c5 c6 h h1 h2 h3
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame M.solid
  obtain ⟨a1, -, -⟩ := numbers F.T M.k1
  obtain ⟨a4, a5, -⟩ := numbers F.T.rot.swap M.k2
  obtain ⟨a7, a8, a9⟩ := numbers F.T.rot M.k3
  rw [a1] at c2; rw [a7] at c3 c5 c6; rw [a5, a4] at c4; rw [a8] at c5; rw [a9] at c6
  have eu : ray x y z = U x (-1) y z := by simp only [ray, U]; module
  have lt : ∀ i j, h i < h j → ⟪x i, ray x y z⟫ < ⟪x j, ray x y z⟫ := fun i j k => by
    rw [eu, real_inner_comm, real_inner_comm (U x (-1) y z) (x j)]; exact (M.lt_iff _ _ _ _ _).2 k
  refine hN (LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) (outline06324 M.solid F y0 c1 c2 c3 c4 c5 c6) 0 fun l l1 l2 => ?_)
  fin_cases l
  exacts [absurd rfl l1, absurd rfl l2, Or.inl (lt 3 6 h1), Or.inl (lt 2 3 h2), Or.inl (lt 4 2 h3)]

end Minimality.TricappedRows
