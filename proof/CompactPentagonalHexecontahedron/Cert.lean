module

public import CompactPentagonalHexecontahedron.Cert1
public import CompactPentagonalHexecontahedron.Cert2
public import CompactPentagonalHexecontahedron.Cert3
public import CompactPentagonalHexecontahedron.Cert4
public import CompactPentagonalHexecontahedron.Cert5
public import CompactPentagonalHexecontahedron.Cert6
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The certificate

Each fit is the identity or in one of the `regions`. The files `Cert1.lean`, … have the trees of boxes, cut into parts; here the parts are joined.

Written by `search/compact/write-lean.cc`.
-/

namespace CompactPentagonalHexecontahedron

open Compact

theorem cover_0 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 Symmetry.icosa.root :=
  (.split 2
    (.split 3
      (.split 4
        (part_0_1 hV)
        (part_0_2 hV))
      (.split 4
        (.split 0
          (.split 1
            (.split 2
              (part_0_3 hV)
              (.split 3
                (.split 4
                  (part_0_4 hV)
                  (.split 0
                    (.split 1
                      (part_0_5 hV)
                      (part_0_6 hV))
                    (part_0_7 hV)))
                (part_0_8 hV)))
            (part_0_9 hV))
          (part_0_10 hV))
        (.split 0
          (.split 1
            (.split 2
              (part_0_11 hV)
              (.split 3
                (.split 4
                  (.split 0
                    (part_0_12 hV)
                    (part_0_13 hV))
                  (part_0_14 hV))
                (part_0_15 hV)))
            (part_0_16 hV))
          (part_0_17 hV))))
    (.split 3
      (.split 4
        (part_0_18 hV)
        (.split 0
          (.split 1
            (part_0_19 hV)
            (part_0_20 hV))
          (part_0_21 hV)))
      (.split 4
        (part_0_22 hV)
        (.split 0
          (.split 1
            (.split 2
              (.split 3
                (.split 4
                  (.split 0
                    (.split 1
                      (part_0_23 hV)
                      (part_0_24 hV))
                    (part_0_25 hV))
                  (part_0_26 hV))
                (part_0_27 hV))
              (part_0_28 hV))
            (part_0_29 hV))
          (part_0_30 hV)))))

/-- **All root boxes are covered.** -/
theorem covered {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 Symmetry.icosa.root :=
  cover_0 hV

end CompactPentagonalHexecontahedron

end
