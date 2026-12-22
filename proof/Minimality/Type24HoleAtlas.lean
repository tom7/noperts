module

public import Minimality.Type24HoleReduce
public import Minimality.Q4Lex
public import Minimality.SplitApex
public import Minimality.RimOrder
public import Minimality.Type24LexRc
public import Minimality.Type24HiddenCone
public import Minimality.RCell24
public import Minimality.RDispatch24
public import Minimality.Type24MerC6C10
public import Minimality.GenericLeaves
public import Minimality.SlideDS
public import Minimality.SplitRows
public import Minimality.SilS0XA
public import Minimality.LexCell
public import Minimality.MonoCorner
public import Minimality.Type21SAT.Lex2
public import Minimality.Type24Z0
public import Mathlib
public import Minimality.DiagCross
public import Minimality.Thm73
public import Minimality.SameView
public import Minimality.RimCell
public import Minimality.RimCellClosed
public import Minimality.Type24SAT.Geo.Top
public import Minimality.Type24SAT.K24.CornerOB1
public import Minimality.FaceChordFac
public import Minimality.Type24NxSign
public import Minimality.SplitLeaf
public import Minimality.FiveRim
public import Minimality.FiveRimApex
public import Minimality.Type24M42
public import Minimality.Type24Pieces236
public import Minimality.Type24Sectors236
public import Minimality.Type24J54
public import Minimality.Type24C0125

/-!
# Type 24: the hole atlas

No new mathematics.  `Hole24 x F` (Type24HoleReduce.lean) is the single named open proposition of type 24.
This file collects, in one place, (A) the implication lattice between the generic leaves (`Q4Any`, `EdgeAny`,
`LexAny`, `SplitAny`, `FaceChordView`, ...) and (B) the "atlas": for each merged region leaf (a lemma
"criterion on a rim at a view gives `IsRupert`"), the contrapositive on the hole "the criterion fails".

Every atlas fact is obtained by running the leaf's own cell data through a generic leaf (`LexAny`, `AnyFaceChord`,
`SplitAny`), which `Hole24` excludes (`hole24_leaves`).  The hole supplies `CbarIn x` and injectivity of `x`
(`inj_of_fac`); `OB1`, `Delta24 > 0`, `b3 < 1` and the other region hypotheses of the leaves are kept as explicit
hypotheses (they are not consequences of `Hole24`).  See nopert229 notes/TYPE24-HOLE-ATLAS.md.

Later atlas modules: `Type24HoleAtlasEP` / `Type24HoleAtlasEPRev` (contrapositives of the Edge-Plane arrows, 5-rim
classification) and `Type24HoleAtlasNC` (the named-view certificates: arrows "certificate => generic leaf", the bundle
`holeLeaf_namedCoverResidue`, and `NamedCoverEmpty → OpenOB1`).  `Type24HoleAtlasNC`'s module docstring is the
index of all lattice arrows proved elsewhere (Edge-Plane, order certificates, Split family, RobUni).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell Minimality.T24.HC

namespace Minimality.T24.Atlas

variable {x : Fin 7 → ℝ³} {fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ} {F : S0xFac 9 s0x_S24 x}

/-! ## Section A: the leaf implication lattice -/

/-- The closed-cell lemma: strict cone point, closed-cell point `u₀` with `RobUni` rim depths give `LexAny`
(tilt `a - u₀`). -/
theorem closedCell_lexAny {m n : ℕ} {S : Fin m → Finset (Fin n)} {y : Fin n → ℝ³} {k : ℕ} [NeZero k]
    (hk : 4 ≤ k) (F : S0xFac m S y) {c : ZMod k → Fin n} (hc : Function.Injective c)
    {U Dn : Finset (Fin m)} (hcyc : S0xCycUD S c U Dn) {a u₀ : ℝ³} (ha : CellAt F U Dn a)
    (hu : CellLe F U Dn u₀) (hR : RobUni (fun i => ⟪y (c i), u₀⟫)) : Gen.LexAny F :=
  GenRev.lexAny_of_closedCell hk F hc hcyc ha hu hR

/-! ## The hole itself, from several angles -/

/-! ## Section B: the atlas, circle 236 -/

/-! ### J_54 (cone of facet 0345) -/

/-! ### The ray c0125 -/

/-! ### The meridian view M_42 -/

/-! ### The edge view u_32 -/

/-! ### Lex triples R^(c) -/

/-! ### Hidden-cap frame facts -/

end Minimality.T24.Atlas
