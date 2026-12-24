module

public import MathlibSubset
public import MinimalityExtra
public import MinimalityExtra.OneVertexMoves
public import MinimalityExtra.SeptopertsNeedSymmetry

/-!
# The mirror-odd displacements of a solid with the symmetry of the Septopert

`ps12` swaps the coordinates 1 and 2; `ss12` is the permutation `0 ↦ 0, 1 ↔ 2, 3 ↦ 3, 4 ↔ 5, 6 ↦ 6` of the
vertices.  A displacement `d` of the vertices is odd under this mirror `s` if `d (ss12 j) = - s (d j)`.
After subtraction of an odd infinitesimal rigid motion the vertices 0, 3 and 6 rest, and `d` is given by
the velocities `a` of vertex 1 and `b` of vertex 4: this is `oddD a b`.  `OddServed` says that every such
displacement except 0 opens a passage near the pose "inner copy reflected by `s`".
-/

@[expose] public section

namespace NearSept
open Minimality SymOpen SymReq

/-- The displacement, odd under the mirror `ps12`, that moves vertex 1 by `a`, vertex 4 by `b`, and keeps
the vertices 0, 3 and 6. -/
noncomputable def oddD (a b : ℝ³) : Fin 7 → ℝ³ :=
  ![0, a, !₂[-a 0, -a 2, -a 1], 0, b, !₂[-b 0, -b 2, -b 1], 0]

/-- The displacement `d` opens the solid `X` near the pose reflected by the mirror `ps12`. -/
def Served (X d : Fin 7 → ℝ³) : Prop :=
  ∃ (w : ℝ³) (T : Fin 7 → Fin 3 → Fin 7) (ω τ : ℝ³), w ≠ 0 ∧
    Opening (permMat ps12) ss12 w T X d ω τ

/-- Every odd displacement that is not an infinitesimal rigid motion opens the solid `X`.  (The sign
`d ↦ -d`, that is the change from the view `w` to its mirror image, belongs to the proof of this.) -/
def OddServed (X : Fin 7 → ℝ³) : Prop := ∀ a b : ℝ³, a ≠ 0 ∨ b ≠ 0 → Served X (oddD a b)

end NearSept
