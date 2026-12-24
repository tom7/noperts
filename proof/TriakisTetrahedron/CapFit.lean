module

public import Pipeline.QuarterCap
public import Pipeline.IdCap
public import TriakisTetrahedron.FarTree

@[expose] public section

/-!
# The triakis tetrahedron at the normal of a mirror: fits with contact

The views of the chamber close to the mirror normal `(1, 0, 1)` are `(1 + a, b, 1 - a)` with `0 ≤ a, b ≤ 1/16` (`InCap`), and the relative rotations have a
Cayley vector `w = ω₀ (0, -1, 0) + ω₁ (1, 0, -1) + ω₂ (1, 0, 1)` with `|w| ≤ 1/91`. A certificate for this cap (`Pipeline.QuarterCap`) shows that the
identity is the only fit with contact there (`CapFitHolds`).

Two faces of the solid are seen edge-on along lines of views through the mirror normal. These are the lines `b = 9/11 a` and `a = 2/9 b`, where the ranges of
the ratios are cut.
-/

namespace TriakisTetrahedron

open Noperts TriakisTetrahedron.Model Noperts.Pipeline Noperts.Pipeline.GroupFar Matrix
open Noperts.Pipeline.KCap.PVec (kval)
open Noperts.Pipeline.KCap.QuarterCap

/-- Close to the normal of a mirror, the identity is the only small relative rotation in the cell that gives a fit. -/
def CapFitHolds : Prop :=
  ∀ q : MatrixPose, FitsWithin 0 q (convexHull ℝ points) → chamber.Mem q.view → InCap q.view → InCell tetrahedral q.view q.relativeRotation →
    ∀ w : Fin 3 → ℝ, q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2) → w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 91) ^ 2 → w = 0

namespace CapFit

/-- The cap at the normal `(1, 0, 1)`. The columns `Q` are the ones of the half turn `(x, y, z) ↦ (z, -y, x)`. -/
def setup : Setup ℚ where
  X := ![1, 0, 1]
  A := ![1, 0, -1]
  B := ![0, 1, 0]
  W := ![![0, -1, 0], ![1, 0, -1], ![1, 0, 1]]
  Q := ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0]]
  mu0 := 1 / 16
  R := ![2, 2, 4]
  c := ![1 / 2, 1 / 2, 1]
  cut side := if side then 2 / 9 else 9 / 11

def verts : Array (KCap.KVec ℚ) := Array.ofFn vertices

theorem hull_verts : hull verts = convexHull ℝ points := by
  unfold hull
  congr 1
  ext v
  simp only [verts, Array.toList_ofFn, List.map_ofFn, List.mem_ofFn, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, rfl⟩

theorem colMat_setup : colMat setup.Q = tetrahedral.rot (22 : Fin 24) := by
  ext i j
  have e : tetrahedral.rot (22 : Fin 24) i j = (matZ 22 i j : ℝ) := by
    show (((matZ 22 i j : ℤ) : ℚ) : ℝ) = _
    push_cast
    rfl
  rw [e]
  fin_cases i <;> fin_cases j <;> simp [colMat, setup, kval, ExactScalarVal.val, matZ, matsZ]

theorem kval_eq (v : KCap.KVec ℚ) : kval v = fun i => (v i : ℝ) := rfl

/-- **A checked certificate verifies the claim.** `d` is the depth at which the check is divided into tasks. -/
theorem capFitHolds_of_cert {d : ℕ} (cert : List Chart) (h : certOk verts setup d cert = true) : CapFitHolds := by
  intro q hfit hmem hcap hcell w hR hw
  obtain ⟨h20, h12, h01⟩ := hmem
  obtain ⟨hc1, hc2⟩ := hcap
  have hsq := view_sq_sum q
  rw [Fin.sum_univ_three] at hsq
  have hpos : 0 < q.view 0 + q.view 2 := by
    by_contra hn
    have e0 : q.view 0 = 0 := by linarith
    have e1 : q.view 1 = 0 := by linarith
    have e2 : q.view 2 = 0 := by linarith
    rw [e0, e1, e2] at hsq
    norm_num at hsq
  rw [abs_of_nonneg (by linarith)] at hc1
  rw [abs_of_nonneg h01] at hc2
  have hmu : ((setup.mu0 : ℚ) : ℝ) = 1 / 16 := by norm_num [setup]
  refine eq_zero_of_fits h q (ξ := (q.view 0 + q.view 2) / 2) (a := (q.view 0 - q.view 2) / (q.view 0 + q.view 2))
    (b := 2 * q.view 1 / (q.view 0 + q.view 2)) (ω := ![-w 1, (w 0 - w 2) / 2, (w 0 + w 2) / 2]) ?_ (div_nonneg (by linarith) hpos.le) ?_
    (div_nonneg (by linarith) hpos.le) ?_ hR ?_ ?_ ?_ (hull_verts ▸ hfit)
  · funext i
    fin_cases i <;> simp [setup, kval_eq] <;> field_simp <;> ring
  · rw [hmu, div_le_iff₀ hpos]; linarith
  · rw [hmu, div_le_iff₀ hpos]; linarith
  · funext i
    fin_cases i <;> simp [setup, kval_eq] <;> ring
  · intro i
    rw [hmu]
    fin_cases i <;> simp [setup, order] <;> refine abs_le.mpr ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2),
      sq_nonneg (w 0 + w 2), sq_nonneg (w 0 - w 2)]
  · have h1 := hcell (22 : Fin 24)
    rw [colMat_setup]
    exact h1

end CapFit

end TriakisTetrahedron
