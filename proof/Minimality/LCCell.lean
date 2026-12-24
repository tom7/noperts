module

public import Minimality.Cell2LC
public import Minimality.RimCellClosed
public import Minimality.EdgeViewLink

@[expose] public section

/-!
# Level-chord letters from facet signs (`lcRows_of_cell`)

A level-chord letter `LCRows F f a b c` (facet `f`, chord `a - b`, apex `c`, view the foot
`m = footVec (x a) (x b) (x c)`) follows from facet signs alone:

* the rim `r` (with `r 0 = a`, `r 1 = b`) is an up/down silhouette path for its edges `i ≠ 0`
  (`S0xPathUD`, decidable), at a view `m` with strict facings of those facets (`CellAt`);
* `r 2 ∉ S f`;
* (quad facets only) the vertices of `f` off `a, b, c` lie on the side of `c` of the chord inside `f`;
* the rim depths at `m` are cyclically unimodal.

The rim rows `hR` come from `edge_same_sign` (each silhouette edge has one sign over all other vertices)
chained along the path by the triangle identity `det3_tri`; the chord orientation `hdir` is not a
hypothesis: the four-vector identity `det3_normal` (`N ⊥ e`, `N ⊥ m`) links edge 1's row at `r 0` with
`det3 N e m`; the facet row `hF` at the apex is the identity `det3_chord`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Kenobi Minimality.T24.HC

namespace Minimality.LCCell

/-! ## Identities -/

/-! ## Silhouette edges (type-free) -/

variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

/-- Up/down silhouette condition for the edges `i ≠ 0` of `c` (edge `0` is left free: there the chord
lies in an edge-on facet). -/
def S0xPathUD {k : ℕ} [NeZero k] (S : Fin m → Finset (Fin n)) (c : ZMod k → Fin n)
    (U Dn : Finset (Fin m)) : Prop :=
  ∀ i, i ≠ 0 → ∃ a ∈ U, ∃ b ∈ Dn, c i ∈ S a ∧ c i ∈ S b ∧ c (i + 1) ∈ S a ∧ c (i + 1) ∈ S b ∧
    ∀ q : Fin n, q ≠ c i → q ≠ c (i + 1) → q ∉ S a ∨ q ∉ S b

instance {k : ℕ} [NeZero k] (S : Fin m → Finset (Fin n)) (c : ZMod k → Fin n)
    (U Dn : Finset (Fin m)) : Decidable (S0xPathUD S c U Dn) := by
  unfold S0xPathUD; infer_instance

/-! ## The level-chord letter from a cell (type 24) -/

/-! ## Test: `Cell2LC.lc016_four` with facet-sign rows -/

section Test
open Minimality.Cell2LC
variable {x : Fin 7 → ℝ³}

theorem lcFval (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    F.f t (x v) = F.f t (x 1) + oblX0 x v * (F.f t (x 0) - F.f t (x 1)) +
      oblX2 x v * (F.f t (x 2) - F.f t (x 1)) + oblX6 x v * (F.f t (x 6) - F.f t (x 1)) := by
  have h := congrArg (fun y => ⟪F.N t, y⟫) (hrep x F v)
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
  linarith

end Test

end Minimality.LCCell
