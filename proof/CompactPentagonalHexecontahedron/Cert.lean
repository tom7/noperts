module

public import CompactPentagonalHexecontahedron.Cert1
public import CompactPentagonalHexecontahedron.Cert2
public import CompactPentagonalHexecontahedron.Cert3
public import CompactPentagonalHexecontahedron.Cert4
public import CompactPentagonalHexecontahedron.Cert5
public import CompactPentagonalHexecontahedron.Cert6
public import CompactPentagonalHexecontahedron.Cert7
public import CompactPentagonalHexecontahedron.Cert8
public import CompactPentagonalHexecontahedron.Cert9
public import CompactPentagonalHexecontahedron.Cert10
public import CompactPentagonalHexecontahedron.Cert11
public import CompactPentagonalHexecontahedron.Cert12
public import CompactPentagonalHexecontahedron.Cert13
public import CompactPentagonalHexecontahedron.Cert14
public import CompactPentagonalHexecontahedron.Cert15
public import CompactPentagonalHexecontahedron.Cert16
public import CompactPentagonalHexecontahedron.Cert17
public import CompactPentagonalHexecontahedron.Cert18
public import CompactPentagonalHexecontahedron.Cert19
public import CompactPentagonalHexecontahedron.Cert20
public import CompactPentagonalHexecontahedron.Cert21
public import CompactPentagonalHexecontahedron.Cert22
public import CompactPentagonalHexecontahedron.Cert23
public import CompactPentagonalHexecontahedron.Cert24
public import CompactPentagonalHexecontahedron.Cert25
public import CompactPentagonalHexecontahedron.Cert26
public import CompactPentagonalHexecontahedron.Cert27
public import CompactPentagonalHexecontahedron.Cert28
public import CompactPentagonalHexecontahedron.Cert29
public import CompactPentagonalHexecontahedron.Cert30
public import CompactPentagonalHexecontahedron.Cert31
public import CompactPentagonalHexecontahedron.Cert32
public import CompactPentagonalHexecontahedron.Cert33
public import CompactPentagonalHexecontahedron.Cert34
public import CompactPentagonalHexecontahedron.Cert35
public import CompactPentagonalHexecontahedron.Cert36
public import CompactPentagonalHexecontahedron.Cert37
public import CompactPentagonalHexecontahedron.Cert38
public import CompactPentagonalHexecontahedron.Cert39
public import CompactPentagonalHexecontahedron.Cert40
public import CompactPentagonalHexecontahedron.Cert41
public import CompactPentagonalHexecontahedron.Cert42
public import CompactPentagonalHexecontahedron.Cert43
public import CompactPentagonalHexecontahedron.Cert44
public import CompactPentagonalHexecontahedron.Cert45
public import CompactPentagonalHexecontahedron.Cert46
public import CompactPentagonalHexecontahedron.Cert47
public import CompactPentagonalHexecontahedron.Cert48
public import CompactPentagonalHexecontahedron.Cert49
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
        (.split 0
          (.split 1
            (.split 2
              (part_0_1 hV)
              (.split 3
                (part_0_2 hV)
                (.split 4
                  (part_0_3 hV)
                  (.split 0
                    (.split 1
                      (part_0_4 hV)
                      (part_0_5 hV))
                    (.split 1
                      (.split 2
                        (part_0_6 hV)
                        (.split 4
                          (part_0_7 hV)
                          (part_0_8 hV)))
                      (part_0_9 hV))))))
            (part_0_10 hV))
          (part_0_11 hV))
        (.split 0
          (.split 1
            (.split 2
              (part_0_12 hV)
              (.split 3
                (part_0_13 hV)
                (.split 4
                  (.split 0
                    (.split 1
                      (.split 2
                        (part_0_14 hV)
                        (.split 3
                          (part_0_15 hV)
                          (part_0_16 hV)))
                      (part_0_17 hV))
                    (part_0_18 hV))
                  (part_0_19 hV))))
            (part_0_20 hV))
          (part_0_21 hV)))
      (.split 4
        (.split 0
          (.split 1
            (.split 2
              (part_0_22 hV)
              (.split 3
                (.split 4
                  (part_0_23 hV)
                  (.split 0
                    (.split 1
                      (.split 2
                        (part_0_24 hV)
                        (.split 3
                          (.split 4
                            (part_0_25 hV)
                            (.split 3
                              (part_0_26 hV)
                              (part_0_27 hV)))
                          (part_0_28 hV)))
                      (.split 2
                        (part_0_29 hV)
                        (.split 4
                          (part_0_30 hV)
                          (.split 3
                            (.split 3
                              (part_0_31 hV)
                              (part_0_32 hV))
                            (part_0_33 hV)))))
                    (.split 1
                      (.split 2
                        (part_0_34 hV)
                        (part_0_35 hV))
                      (part_0_36 hV))))
                (part_0_37 hV)))
            (part_0_38 hV))
          (part_0_39 hV))
        (.split 0
          (.split 1
            (.split 2
              (part_0_40 hV)
              (.split 3
                (.split 4
                  (.split 0
                    (.split 1
                      (.split 2
                        (part_0_41 hV)
                        (.split 4
                          (.split 3
                            (.split 4
                              (.split 3
                                (part_0_42 hV)
                                (part_0_43 hV))
                              (part_0_44 hV))
                            (part_0_45 hV))
                          (part_0_46 hV)))
                      (.split 2
                        (part_0_47 hV)
                        (.split 4
                          (.split 4
                            (part_0_48 hV)
                            (part_0_49 hV))
                          (part_0_50 hV))))
                    (.split 1
                      (.split 2
                        (part_0_51 hV)
                        (.split 4
                          (.split 4
                            (part_0_52 hV)
                            (part_0_53 hV))
                          (part_0_54 hV)))
                      (part_0_55 hV)))
                  (part_0_56 hV))
                (part_0_57 hV)))
            (part_0_58 hV))
          (part_0_59 hV))))
    (.split 3
      (.split 4
        (.split 0
          (.split 1
            (.split 2
              (.split 3
                (part_0_60 hV)
                (.split 4
                  (part_0_61 hV)
                  (.split 0
                    (.split 1
                      (.split 2
                        (.split 3
                          (part_0_62 hV)
                          (.split 2
                            (part_0_63 hV)
                            (part_0_64 hV)))
                        (part_0_65 hV))
                      (part_0_66 hV))
                    (.split 1
                      (.split 2
                        (.split 4
                          (part_0_67 hV)
                          (part_0_68 hV))
                        (part_0_69 hV))
                      (part_0_70 hV)))))
              (part_0_71 hV))
            (part_0_72 hV))
          (part_0_73 hV))
        (.split 0
          (.split 1
            (.split 2
              (.split 3
                (part_0_74 hV)
                (.split 4
                  (.split 0
                    (.split 1
                      (.split 2
                        (.split 3
                          (part_0_75 hV)
                          (part_0_76 hV))
                        (part_0_77 hV))
                      (part_0_78 hV))
                    (.split 1
                      (.split 2
                        (.split 4
                          (.split 4
                            (part_0_79 hV)
                            (part_0_80 hV))
                          (part_0_81 hV))
                        (part_0_82 hV))
                      (part_0_83 hV)))
                  (part_0_84 hV)))
              (part_0_85 hV))
            (part_0_86 hV))
          (part_0_87 hV)))
      (.split 4
        (.split 0
          (.split 1
            (.split 2
              (.split 3
                (.split 4
                  (part_0_88 hV)
                  (.split 0
                    (.split 1
                      (.split 2
                        (.split 3
                          (part_0_89 hV)
                          (part_0_90 hV))
                        (part_0_91 hV))
                      (.split 2
                        (.split 2
                          (part_0_92 hV)
                          (part_0_93 hV))
                        (part_0_94 hV)))
                    (part_0_95 hV)))
                (part_0_96 hV))
              (part_0_97 hV))
            (part_0_98 hV))
          (part_0_99 hV))
        (.split 0
          (.split 1
            (.split 2
              (.split 3
                (.split 4
                  (.split 0
                    (.split 1
                      (.split 2
                        (.split 3
                          (.split 2
                            (part_0_100 hV)
                            (part_0_101 hV))
                          (part_0_102 hV))
                        (part_0_103 hV))
                      (.split 2
                        (.split 4
                          (.split 4
                            (part_0_104 hV)
                            (part_0_105 hV))
                          (part_0_106 hV))
                        (part_0_107 hV)))
                    (.split 1
                      (.split 2
                        (.split 4
                          (part_0_108 hV)
                          (part_0_109 hV))
                        (part_0_110 hV))
                      (part_0_111 hV)))
                  (part_0_112 hV))
                (part_0_113 hV))
              (part_0_114 hV))
            (part_0_115 hV))
          (part_0_116 hV)))))

/-- **All root boxes are covered.** -/
theorem covered {V : Fin solid.pts.length → Fin 3 → ℝ} (hV : solid.Between V) : Covered V .icosa regions 0 Symmetry.icosa.root :=
  cover_0 hV

end CompactPentagonalHexecontahedron

end
