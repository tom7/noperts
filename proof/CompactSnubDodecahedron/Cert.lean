module

public import CompactSnubDodecahedron.Cert1
public import CompactSnubDodecahedron.Cert2
public import CompactSnubDodecahedron.Cert3
public import CompactSnubDodecahedron.Cert4
public import CompactSnubDodecahedron.Cert5
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The certificate

Each fit is the identity or in one of the `regions`. The files `Cert1.lean`, … have the trees of boxes, cut into parts; here the parts are joined.

Written by `search/compact/write-lean.cc`.
-/

namespace CompactSnubDodecahedron

open Compact

theorem cover_0 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 Symmetry.icosa.root :=
  (.split 2
    (.split 3
      (.split 4
        (part_0_1 hV)
        (.split 0
          (.split 1
            (part_0_2 hV)
            (part_0_3 hV))
          (part_0_4 hV)))
      (.split 4
        (.split 0
          (.split 1
            (part_0_5 hV)
            (part_0_6 hV))
          (part_0_7 hV))
        (part_0_8 hV)))
    (.split 3
      (.split 4
        (.split 0
          (.split 1
            (part_0_9 hV)
            (part_0_10 hV))
          (part_0_11 hV))
        (.split 0
          (.split 1
            (part_0_12 hV)
            (part_0_13 hV))
          (part_0_14 hV)))
      (.split 4
        (.split 0
          (.split 1
            (part_0_15 hV)
            (part_0_16 hV))
          (part_0_17 hV))
        (part_0_18 hV))))

/-- **All root boxes are covered.** -/
theorem covered {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 Symmetry.icosa.root :=
  cover_0 hV

end CompactSnubDodecahedron

end
