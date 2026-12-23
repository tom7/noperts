module

public import Minimality.Type21Cover
public import Minimality.Type29K4

@[expose] public section

/-!
# Type 29: certificates (`FEWER-FACES-PROOFS.md` §28, §18.2, §21)

The named views of type 29 and the certificate `Cert29` that every step of the K3a / K4a covers
ends in (the analogue of type 16's `Cert16`, `Type16NF.lean`):

* `view29`: the 21 segments and the 7 vertex lines `012/145`, `234/145`, `035/145`, `015/124`,
  `015/356`, `124/346`, `035/234` (`vtxLines29`), as functions of the shape `x` alone.
  `NF29.vtxView29_t`: `view29 x (.inr t) = κ_t D • N.v..` (`D` the frame determinant,
  `κ_t = ±1`), so the labelled view of a test is `c • view29 x v` with `c ≠ 0`
  (`namedAt_of_eq`, as type 16's `namedAt_vA`).
* `Cert29 x`: a labelled rim certificate (`RimCertPts` at `c • view29 x v`, a quadrilateral, a
  pentagon or a triangle of the whitelists `quadLabels29`, …) with closed region facts (`Ex29`),
  or an edge pair of Lemma E (`EPairData`).
* `OneTie29`: at most one tied pair at each nonzero named view (the hypothesis of the tie-tolerant
  tests); the pair cores `pair_core` (Corollary 13.3 with ties; the partner is preferred and the
  other test carries `⟪u, v⟫ ≤ 0`, as `VQuadCone`) and `robust_of_view_nhds`.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-- The view index: a segment `x j − x i` or one of the seven vertex lines. -/
abbrev View29 := (Fin 7 × Fin 7) ⊕ Fin 7

/-- The vertex lines of type 29, each by three labels on either plane
(`012/145`, `234/145`, `035/145`, `015/124`, `015/356`, `124/346`, `035/234`). -/
def vtxLines29 : Fin 7 → (Fin 7 × Fin 7 × Fin 7) × (Fin 7 × Fin 7 × Fin 7) :=
  ![((0, 1, 2), (1, 4, 5)), ((2, 3, 4), (1, 4, 5)), ((0, 3, 5), (1, 4, 5)),
    ((0, 1, 5), (1, 2, 4)), ((0, 1, 5), (3, 5, 6)), ((1, 2, 4), (3, 4, 6)),
    ((0, 3, 5), (2, 3, 4))]

/-- The direction of the line of two planes of `x` (`vtxLines29`). -/
noncomputable def vtxView29 (x : Fin 7 → ℝ³) (t : Fin 7) : ℝ³ :=
  planeLine (x (vtxLines29 t).1.1) (x (vtxLines29 t).1.2.1) (x (vtxLines29 t).1.2.2)
    (x (vtxLines29 t).2.1) (x (vtxLines29 t).2.2.1) (x (vtxLines29 t).2.2.2)

/-- **The named views** of a type-29 shape. -/
noncomputable def view29 (x : Fin 7 → ℝ³) : View29 → ℝ³
  | .inl (i, j) => x j - x i
  | .inr t => vtxView29 x t

/-! ### Labelled views of a normal form -/

variable {x : Fin 7 → ℝ³}

/-! ### The certificate -/

/-- **Closed region facts carried by a certificate** (§22: what the limit argument needs at the
tests whose view can degenerate).  `t1`: `T1` of `P14` (`θ ≥ α`, `h2 ≤ 1`, and the partner `T2`
failing gives `⟪vT1, vT2⟫ ≤ 0`, i.e. `⟪w₀, w₁⟫ ≥ 0` for the named views); `t1o`: `T1` of `P11`
(`1 ≤ h2`, `⟪vT1, vT3⟫ ≤ 0`, i.e. `⟪w₀, w₃⟫ ≤ 0`); `t2`: `T2` of the region `h2 < 1`
(`h0 ≤ h2 ≤ 1`); `t2o`: `T2` of the region `1 < h2` (`h0 ≤ 1 ≤ h2`). -/
inductive Ex29 | none | t1 | t1o | t2 | t2o
  deriving DecidableEq

/-- The facts of an `Ex29` tag (existentially in a normal form of `x`). -/
def Ex29.facts (x : Fin 7 → ℝ³) : Ex29 → Prop
  | .none => True
  | .t1 => (∃ N : NF29 x, 0 ≤ -N.a2 * N.t + N.b2 * N.s ∧ N.h2 ≤ 1) ∧
      0 ≤ ⟪view29 x (.inr 0), view29 x (.inr 1)⟫
  | .t1o => (∃ N : NF29 x, 0 ≤ -N.a2 * N.t + N.b2 * N.s ∧ 1 ≤ N.h2) ∧
      ⟪view29 x (.inr 0), view29 x (.inr 3)⟫ ≤ 0
  | .t2 => ∃ N : NF29 x, N.h0 ≤ N.h2 ∧ N.h2 ≤ 1
  | .t2o => ∃ N : NF29 x, N.h0 ≤ 1 ∧ 1 ≤ N.h2

end Minimality

end
