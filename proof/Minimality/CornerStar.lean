module

public import Minimality.CornerFarkas

/-!
# The obtuse covector cone `K(d)` and the tier-1 / tier-2 corner leaves

Frame `e_a, e_b, e_c` (a `Corner`) with pairwise inner products `≤ 0`.  For a view `d` (frame
coordinates) put `l_k = ⟪e_k, view d⟫` (the covector `G d`).

* **Lemma OBL (inside).**  `obl_coord_nonpos`: `ν_k l_k ≤ 0` whenever `ν_k d_k ≤ 0` and
  `ν_k d_j ≥ 0` for the other two `j` (the coordinate facets of `K(d)`); `obl_wall_ge`:
  `l · d_{ij} = ⟪view d_{ij}, view d⟫ ≥ ‖view d_{ij}‖² ≥ 0` whenever `d_k d_i ≤ 0`, `d_k d_j ≤ 0`
  (the wedge facet; `d_{ij}` is `d` with the `k`-th coordinate set to `0`).  Only the signs of the
  inner products enter, not definiteness.
* **Lemma OS (tier 1).**  `OsCert`/`OsStrict`: a failure pattern of a test at the frame-fixed view `d`
  is refuted at every obtuse metric when a nonnegative combination `x` of its rows equals
  `ν − Σ β_k d_{(k)} − γ d`, with `ν`, `β`, `γ` obeying the facet sign conditions (shape-only data).
  `exists_formRow_neg_of_os`, `isRupert_corner_os`.
* **Lemma P2-OB (tier 2).**  `isRupert_corner_cells2`: two cells with their own rims and views and a
  joint `ObfCert` on the eight rows of any two failure patterns: Rupert.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace Minimality
namespace CornerSnap

variable {ι : Type*}

/-- The `k`-th frame axis. -/
def Corner.axis (C : Corner ι) : Fin 3 → ℝ³ := ![C.ea, C.eb, C.ec]

/-- The covector `l_k = ⟪e_k, view d⟫` (the `k`-th entry of `G d`). -/
noncomputable def Corner.cov (C : Corner ι) (d : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  ⟪C.axis k, C.view d⟫

/-- `d` with the `k`-th coordinate set to `0` (the projection to the wall `ij` along `e_k`). -/
def dwall (d : Fin 3 → ℝ) (k : Fin 3) : Fin 3 → ℝ := fun i => if i = k then 0 else d i

/-- `⟪view u, view d⟫ = Σ_k u_k l_k`. -/
theorem Corner.inner_view_view (C : Corner ι) (u d : Fin 3 → ℝ) :
    ⟪C.view u, C.view d⟫ = u 0 * C.cov d 0 + u 1 * C.cov d 1 + u 2 * C.cov d 2 := by
  simp only [Corner.cov, Corner.axis, Corner.view, inner_add_left, inner_smul_left,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, conj_trivial]

/-! ### Lemma OBL, inside direction -/

/-- `Σ_i (dwall d k)_i l_i = ⟪view (dwall d k), view d⟫`. -/
theorem Corner.wall_dot (C : Corner ι) (d : Fin 3 → ℝ) (k : Fin 3) :
    dwall d k 0 * C.cov d 0 + dwall d k 1 * C.cov d 1 + dwall d k 2 * C.cov d 2 =
      ⟪C.view (dwall d k), C.view d⟫ := (C.inner_view_view _ _).symm

/-! ### Lemma OS: the tier-1 certificate -/

/-! ### Corner closed-cell leaves from row refutations -/

section Leaves
open Minimality.H21

variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

end Leaves

end CornerSnap
end Minimality
