module

public import CompactSnubCube.Cert1
public import CompactSnubCube.Cert2
public import CompactSnubCube.Cert3
public import CompactSnubCube.Cert4
public import CompactSnubCube.Cert5
public import CompactSnubCube.Cert6
public import CompactSnubCube.Cert7
public import CompactSnubCube.Cert8
public import CompactSnubCube.Cert9
public import CompactSnubCube.Cert10
public import CompactSnubCube.Cert11
public import CompactSnubCube.Cert12
public import CompactSnubCube.Cert13
public import CompactSnubCube.Cert14
public import CompactSnubCube.Cert15
public import CompactSnubCube.Cert16
public import CompactSnubCube.Cert17
public import CompactSnubCube.Cert18
public import CompactSnubCube.Cert19
public import CompactSnubCube.Cert20
public import CompactSnubCube.Cert21
public import CompactSnubCube.Cert22
public import CompactSnubCube.Cert23
public import CompactSnubCube.Cert24
public import CompactSnubCube.Cert25
public import CompactSnubCube.Cert26
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The certificate

Each fit is the identity or in one of the `regions`. The files `Cert1.lean`, … have the trees of boxes, cut into parts; here the parts are joined.

Written by `search/compact/write-lean.cc`.
-/

namespace CompactSnubCube

open Compact

theorem cover_0 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .cube regions 0 Symmetry.cube.root :=
  (.split 2
    (.split 3
      (.split 4
        (.split 0
          (part_0_1 hV)
          (.split 1
            (part_0_2 hV)
            (part_0_3 hV)))
        (.split 0
          (.split 1
            (.split 2
              (part_0_4 hV)
              (.split 3
                (part_0_5 hV)
                (.split 4
                  (.split 0
                    (part_0_6 hV)
                    (part_0_7 hV))
                  (part_0_8 hV))))
            (part_0_9 hV))
          (.split 1
            (part_0_10 hV)
            (part_0_11 hV))))
      (.split 4
        (.split 0
          (part_0_12 hV)
          (.split 1
            (part_0_13 hV)
            (part_0_14 hV)))
        (.split 0
          (.split 1
            (part_0_15 hV)
            (part_0_16 hV))
          (.split 1
            (part_0_17 hV)
            (part_0_18 hV)))))
    (.split 3
      (.split 4
        (.split 0
          (part_0_19 hV)
          (.split 1
            (.split 2
              (part_0_20 hV)
              (part_0_21 hV))
            (part_0_22 hV)))
        (.split 0
          (.split 1
            (.split 2
              (.split 3
                (part_0_23 hV)
                (.split 4
                  (.split 0
                    (part_0_24 hV)
                    (.split 4
                      (.split 2
                        (.split 4
                          (part_0_25 hV)
                          (part_0_26 hV))
                        (part_0_27 hV))
                      (part_0_28 hV)))
                  (part_0_29 hV)))
              (part_0_30 hV))
            (part_0_31 hV))
          (.split 1
            (part_0_32 hV)
            (part_0_33 hV))))
      (.split 4
        (.split 0
          (part_0_34 hV)
          (.split 1
            (part_0_35 hV)
            (part_0_36 hV)))
        (.split 0
          (part_0_37 hV)
          (.split 1
            (part_0_38 hV)
            (part_0_39 hV))))))

/-- **All root boxes are covered.** -/
theorem covered {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .cube regions 0 Symmetry.cube.root :=
  cover_0 hV

end CompactSnubCube

end
