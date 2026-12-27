module

public import DeltoidalHexecontahedron.Cert1
public import DeltoidalHexecontahedron.Cert2
public import DeltoidalHexecontahedron.Cert3
public import DeltoidalHexecontahedron.Cert4
public import DeltoidalHexecontahedron.Cert5
public import DeltoidalHexecontahedron.Cert6
public import DeltoidalHexecontahedron.Cert7
public import DeltoidalHexecontahedron.Cert8
public import DeltoidalHexecontahedron.Cert9
public import DeltoidalHexecontahedron.Cert10
public import DeltoidalHexecontahedron.Cert11
public import DeltoidalHexecontahedron.Cert12
public import DeltoidalHexecontahedron.Cert13
public import DeltoidalHexecontahedron.Cert14
public import DeltoidalHexecontahedron.Cert15
public import DeltoidalHexecontahedron.Cert16
public import DeltoidalHexecontahedron.Cert17
public import DeltoidalHexecontahedron.Cert18
public import DeltoidalHexecontahedron.Cert19
public import DeltoidalHexecontahedron.Cert20
public import DeltoidalHexecontahedron.Cert21
public import DeltoidalHexecontahedron.Cert22
public import DeltoidalHexecontahedron.Cert23
public import DeltoidalHexecontahedron.Cert24
public import DeltoidalHexecontahedron.Cert25
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The certificate

Each fit is the identity or in one of the `regions`. The files `Cert1.lean`, … have the trees of boxes, cut into parts; here the parts are joined.

Written by `search/compact/write-lean.cc`.
-/

namespace DeltoidalHexecontahedron

open Compact

theorem cover_0 {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosaFull regions 0 Symmetry.icosaFull.root :=
  (.split 2
    (.split 3
      (.split 4
        (.split 0
          (.split 1
            (.split 2
              (part_0_1 hV)
              (.split 3
                (part_0_2 hV)
                (.split 4
                  (part_0_3 hV)
                  (.split 3
                    (part_0_4 hV)
                    (.split 2
                      (part_0_5 hV)
                      (part_0_6 hV))))))
            (part_0_7 hV))
          (part_0_8 hV))
        (.split 0
          (.split 1
            (.split 2
              (part_0_9 hV)
              (.split 3
                (part_0_10 hV)
                (.split 4
                  (.split 3
                    (part_0_11 hV)
                    (.split 2
                      (part_0_12 hV)
                      (part_0_13 hV)))
                  (part_0_14 hV))))
            (part_0_15 hV))
          (part_0_16 hV)))
      (.split 4
        (.split 0
          (.split 1
            (.split 2
              (part_0_17 hV)
              (.split 3
                (.split 4
                  (part_0_18 hV)
                  (.split 4
                    (part_0_19 hV)
                    (.split 3
                      (.split 4
                        (part_0_20 hV)
                        (part_0_21 hV))
                      (part_0_22 hV))))
                (part_0_23 hV)))
            (part_0_24 hV))
          (part_0_25 hV))
        (.split 0
          (.split 1
            (.split 2
              (part_0_26 hV)
              (.split 3
                (.split 4
                  (.split 3
                    (.split 4
                      (.split 3
                        (.split 2
                          (part_0_27 hV)
                          (.split 4
                            (.split 2
                              (part_0_28 hV)
                              (.split 0
                                (part_0_29 hV)
                                (.split 1
                                  (.split 4
                                    (.split 0
                                      (.split 2
                                        (part_0_30 hV)
                                        (.split 4
                                          (.split 2
                                            (part_0_31 hV)
                                            (.split 3
                                              (part_0_32 hV)
                                              (part_0_33 hV)))
                                          (part_0_34 hV)))
                                      (part_0_35 hV))
                                    (part_0_36 hV))
                                  (part_0_37 hV))))
                            (part_0_38 hV)))
                        (.split 2
                          (part_0_39 hV)
                          (part_0_40 hV)))
                      (part_0_41 hV))
                    (part_0_42 hV))
                  (part_0_43 hV))
                (part_0_44 hV)))
            (part_0_45 hV))
          (part_0_46 hV))))
    (.split 3
      (.split 4
        (.split 0
          (.split 1
            (.split 2
              (.split 3
                (part_0_47 hV)
                (.split 4
                  (part_0_48 hV)
                  (.split 3
                    (part_0_49 hV)
                    (.split 2
                      (.split 3
                        (part_0_50 hV)
                        (part_0_51 hV))
                      (part_0_52 hV)))))
              (part_0_53 hV))
            (part_0_54 hV))
          (part_0_55 hV))
        (.split 0
          (.split 1
            (.split 2
              (.split 3
                (part_0_56 hV)
                (.split 4
                  (.split 2
                    (.split 4
                      (.split 3
                        (part_0_57 hV)
                        (.split 3
                          (part_0_58 hV)
                          (part_0_59 hV)))
                      (part_0_60 hV))
                    (part_0_61 hV))
                  (part_0_62 hV)))
              (part_0_63 hV))
            (part_0_64 hV))
          (part_0_65 hV)))
      (.split 4
        (.split 0
          (.split 1
            (.split 2
              (.split 3
                (.split 4
                  (part_0_66 hV)
                  (.split 3
                    (.split 2
                      (.split 4
                        (part_0_67 hV)
                        (part_0_68 hV))
                      (part_0_69 hV))
                    (part_0_70 hV)))
                (part_0_71 hV))
              (part_0_72 hV))
            (part_0_73 hV))
          (part_0_74 hV))
        (.split 0
          (.split 1
            (.split 2
              (.split 3
                (.split 4
                  (.split 2
                    (.split 4
                      (.split 3
                        (.split 3
                          (part_0_75 hV)
                          (part_0_76 hV))
                        (part_0_77 hV))
                      (part_0_78 hV))
                    (part_0_79 hV))
                  (part_0_80 hV))
                (part_0_81 hV))
              (part_0_82 hV))
            (part_0_83 hV))
          (part_0_84 hV)))))

/-- **All root boxes are covered.** -/
theorem covered {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosaFull regions 0 Symmetry.icosaFull.root :=
  cover_0 hV

end DeltoidalHexecontahedron

end
