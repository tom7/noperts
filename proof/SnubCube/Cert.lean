module

public import SnubCube.Cert1
public import SnubCube.Cert2
public import SnubCube.Cert3
public import SnubCube.Cert4
public import SnubCube.Cert5
public import SnubCube.Cert6
public import SnubCube.Cert7
public import SnubCube.Cert8
public import SnubCube.Cert9
public import SnubCube.Cert10
public import SnubCube.Cert11
public import SnubCube.Cert12
public import SnubCube.Cert13
public import SnubCube.Cert14
public import SnubCube.Cert15
public import SnubCube.Cert16
public import SnubCube.Cert17
public import SnubCube.Cert18
public import SnubCube.Cert19
public import SnubCube.Cert20
public import SnubCube.Cert21
public import SnubCube.Cert22
public import SnubCube.Cert23
public import SnubCube.Cert24
public import SnubCube.Cert25
public import SnubCube.Cert26
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The certificate

Each fit is the identity or in one of the `regions`. The files `Cert1.lean`, … have the trees of boxes, cut into parts; here the parts are joined.

Written by `search/compact/write-lean.cc`.
-/

namespace SnubCube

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

end SnubCube

end
