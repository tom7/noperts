module

public import CompactSnubDodecahedron.Cert1
public import CompactSnubDodecahedron.Cert2
public import CompactSnubDodecahedron.Cert3
public import CompactSnubDodecahedron.Cert4
public import CompactSnubDodecahedron.Cert5
public import CompactSnubDodecahedron.Cert6
public import CompactSnubDodecahedron.Cert7
public import CompactSnubDodecahedron.Cert8
public import CompactSnubDodecahedron.Cert9
public import CompactSnubDodecahedron.Cert10
public import CompactSnubDodecahedron.Cert11
public import CompactSnubDodecahedron.Cert12
public import CompactSnubDodecahedron.Cert13
public import CompactSnubDodecahedron.Cert14
public import CompactSnubDodecahedron.Cert15
public import CompactSnubDodecahedron.Cert16
public import CompactSnubDodecahedron.Cert17
public import CompactSnubDodecahedron.Cert18
public import CompactSnubDodecahedron.Cert19
public import CompactSnubDodecahedron.Cert20
public import CompactSnubDodecahedron.Cert21
public import CompactSnubDodecahedron.Cert22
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
        (.split 0
          (.split 1
            (.split 2
              (part_0_1 hV)
              (.split 4
                (part_0_2 hV)
                (.split 4
                  (part_0_3 hV)
                  (.split 3
                    (part_0_4 hV)
                    (.split 3
                      (part_0_5 hV)
                      (part_0_6 hV))))))
            (part_0_7 hV))
          (part_0_8 hV))
        (.split 0
          (.split 1
            (.split 2
              (part_0_9 hV)
              (.split 4
                (.split 2
                  (part_0_10 hV)
                  (.split 4
                    (.split 4
                      (part_0_11 hV)
                      (part_0_12 hV))
                    (part_0_13 hV)))
                (part_0_14 hV)))
            (part_0_15 hV))
          (part_0_16 hV)))
      (.split 4
        (.split 0
          (.split 1
            (.split 2
              (part_0_17 hV)
              (.split 4
                (part_0_18 hV)
                (.split 4
                  (part_0_19 hV)
                  (.split 3
                    (.split 3
                      (.split 4
                        (part_0_20 hV)
                        (part_0_21 hV))
                      (part_0_22 hV))
                    (part_0_23 hV)))))
            (part_0_24 hV))
          (part_0_25 hV))
        (.split 0
          (.split 1
            (.split 2
              (part_0_26 hV)
              (.split 4
                (.split 4
                  (.split 3
                    (.split 3
                      (.split 3
                        (part_0_27 hV)
                        (part_0_28 hV))
                      (part_0_29 hV))
                    (part_0_30 hV))
                  (part_0_31 hV))
                (part_0_32 hV)))
            (part_0_33 hV))
          (part_0_34 hV))))
    (.split 3
      (.split 4
        (.split 0
          (.split 1
            (.split 2
              (.split 3
                (part_0_35 hV)
                (.split 1
                  (.split 4
                    (part_0_36 hV)
                    (.split 3
                      (part_0_37 hV)
                      (.split 2
                        (part_0_38 hV)
                        (part_0_39 hV))))
                  (part_0_40 hV)))
              (part_0_41 hV))
            (part_0_42 hV))
          (part_0_43 hV))
        (.split 0
          (.split 1
            (.split 2
              (.split 4
                (.split 4
                  (.split 3
                    (part_0_44 hV)
                    (.split 4
                      (.split 2
                        (.split 4
                          (part_0_45 hV)
                          (part_0_46 hV))
                        (part_0_47 hV))
                      (part_0_48 hV)))
                  (part_0_49 hV))
                (part_0_50 hV))
              (part_0_51 hV))
            (part_0_52 hV))
          (part_0_53 hV)))
      (.split 4
        (.split 0
          (.split 1
            (.split 2
              (.split 4
                (part_0_54 hV)
                (.split 4
                  (part_0_55 hV)
                  (.split 2
                    (.split 4
                      (part_0_56 hV)
                      (part_0_57 hV))
                    (part_0_58 hV))))
              (part_0_59 hV))
            (part_0_60 hV))
          (part_0_61 hV))
        (.split 0
          (.split 1
            (.split 2
              (.split 4
                (.split 3
                  (.split 2
                    (.split 2
                      (part_0_62 hV)
                      (part_0_63 hV))
                    (part_0_64 hV))
                  (part_0_65 hV))
                (part_0_66 hV))
              (part_0_67 hV))
            (part_0_68 hV))
          (part_0_69 hV)))))

/-- **All root boxes are covered.** -/
theorem covered {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 Symmetry.icosa.root :=
  cover_0 hV

end CompactSnubDodecahedron

end
