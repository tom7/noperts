module

public import EightFaces.Cert1
public import EightFaces.Cert2
public import EightFaces.Cert3
public import EightFaces.Cert4
public import EightFaces.Cert5
public import EightFaces.Cert6
public import EightFaces.Cert7
public import EightFaces.Cert8
public import EightFaces.Cert9
public import EightFaces.Cert10
public import EightFaces.Cert11
public import EightFaces.Cert12
public import EightFaces.Cert13
public import EightFaces.Cert14
public import EightFaces.Cert15
public import EightFaces.Cert16
public import EightFaces.Cert17
public import EightFaces.Cert18
public import EightFaces.Cert19
public import EightFaces.Cert20
public import EightFaces.Cert21
public import EightFaces.Cert22
public import EightFaces.Cert23
public import EightFaces.Cert24
public import EightFaces.Cert25
public import EightFaces.Cert26
public import EightFaces.Cert27
public import EightFaces.Cert28
public import EightFaces.Cert29
public import EightFaces.Cert30
public import EightFaces.Cert31
public import EightFaces.Cert32
public import EightFaces.Cert33
public import EightFaces.Cert34
public import EightFaces.Cert35
public import EightFaces.Cert36
public import EightFaces.Cert37
public import EightFaces.Cert38
public import EightFaces.Cert39
public import EightFaces.Cert40
public import EightFaces.Cert41
public import EightFaces.Cert42
public import EightFaces.Cert43
public import EightFaces.Cert44
public import EightFaces.Cert45
public import EightFaces.Cert46
public import EightFaces.Cert47
public import EightFaces.Cert48
public import EightFaces.Cert49
public import EightFaces.Cert50
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The certificate

Each fit is the identity or in one of the `regions`. The files `Cert1.lean`, … have the trees of boxes, cut into parts; here the parts are joined.

Written by `search/compact/write-lean.cc`.
-/

namespace EightFaces

open Compact

theorem cover_0_0 : Covered (solid.chart 0).vert .none (regions 0) 0 root :=
  (.split 0
    (.split 1
      (.split 2
        (.split 3
          (.split 4
            part_0_0_1
            part_0_0_2)
          part_0_0_3)
        (.split 3
          (.split 4
            part_0_0_4
            part_0_0_5)
          part_0_0_6))
      (.split 2
        (.split 3
          (.split 4
            part_0_0_7
            part_0_0_8)
          part_0_0_9)
        (.split 3
          part_0_0_10
          (.split 4
            (.split 0
              part_0_0_11
              part_0_0_12)
            part_0_0_13))))
    (.split 1
      (.split 2
        (.split 3
          part_0_0_14
          (.split 4
            part_0_0_15
            part_0_0_16))
        (.split 3
          (.split 4
            (.split 0
              part_0_0_17
              part_0_0_18)
            part_0_0_19)
          part_0_0_20))
      (.split 2
        (.split 3
          (.split 4
            part_0_0_21
            (.split 0
              part_0_0_22
              part_0_0_23))
          (.split 4
            part_0_0_24
            part_0_0_25))
        (.split 3
          (.split 4
            part_0_0_26
            part_0_0_27)
          part_0_0_28))))

theorem cover_0_1 : Covered (solid.chart 0).vert .none (regions 0) 1 root :=
  (.split 0
    (.split 1
      (.split 2
        (.split 3
          part_0_1_1
          part_0_1_2)
        (.split 3
          part_0_1_3
          part_0_1_4))
      (.split 2
        (.split 3
          part_0_1_5
          part_0_1_6)
        (.split 3
          part_0_1_7
          part_0_1_8)))
    (.split 1
      (.split 2
        (.split 3
          part_0_1_9
          part_0_1_10)
        (.split 3
          (.split 4
            part_0_1_11
            part_0_1_12)
          part_0_1_13))
      (.split 2
        (.split 3
          part_0_1_14
          part_0_1_15)
        (.split 3
          part_0_1_16
          part_0_1_17))))

theorem cover_0_2 : Covered (solid.chart 0).vert .none (regions 0) 2 root :=
  (.split 0
    (.split 1
      (.split 2
        (.split 3
          part_0_2_1
          part_0_2_2)
        (.split 3
          part_0_2_3
          (.split 4
            (.split 0
              part_0_2_4
              (.split 1
                part_0_2_5
                part_0_2_6))
            part_0_2_7)))
      (.split 2
        (.split 3
          part_0_2_8
          part_0_2_9)
        (.split 3
          part_0_2_10
          part_0_2_11)))
    (.split 1
      (.split 2
        (.split 3
          part_0_2_12
          (.split 4
            part_0_2_13
            part_0_2_14))
        (.split 3
          part_0_2_15
          part_0_2_16))
      (.split 2
        (.split 3
          part_0_2_17
          part_0_2_18)
        (.split 3
          (.split 4
            part_0_2_19
            part_0_2_20)
          (.split 4
            part_0_2_21
            part_0_2_22)))))

theorem cover_0_3 : Covered (solid.chart 0).vert .none (regions 0) 3 root :=
  (.split 0
    (.split 1
      (.split 2
        part_0_3_1
        (.split 3
          part_0_3_2
          part_0_3_3))
      (.split 2
        part_0_3_4
        (.split 3
          part_0_3_5
          part_0_3_6)))
    (.split 1
      (.split 2
        part_0_3_7
        part_0_3_8)
      (.split 2
        part_0_3_9
        (.split 3
          part_0_3_10
          part_0_3_11))))

theorem cover_1_0 : Covered (solid.chart 1).vert .none (regions 1) 0 root :=
  (.split 0
    (.split 1
      (.split 2
        (.split 3
          (.split 4
            (.split 0
              part_1_0_1
              (.split 1
                part_1_0_2
                part_1_0_3))
            (.split 0
              part_1_0_4
              (.split 1
                part_1_0_5
                (.split 2
                  part_1_0_6
                  (.split 4
                    (.split 3
                      part_1_0_7
                      (.split 4
                        (.split 3
                          part_1_0_8
                          (.split 2
                            part_1_0_9
                            (.split 4
                              (.split 1
                                part_1_0_10
                                (.split 2
                                  part_1_0_11
                                  (.split 4
                                    (.split 2
                                      part_1_0_12
                                      (.split 3
                                        part_1_0_13
                                        (.split 1
                                          (.split 0
                                            part_1_0_14
                                            (.split 2
                                              part_1_0_15
                                              (.split 4
                                                (.split 3
                                                  part_1_0_16
                                                  (.split 0
                                                    (.split 2
                                                      part_1_0_17
                                                      (.split 4
                                                        (.split 3
                                                          part_1_0_18
                                                          part_1_0_19)
                                                        part_1_0_20))
                                                    part_1_0_21))
                                                part_1_0_22)))
                                          part_1_0_23)))
                                    part_1_0_24)))
                              part_1_0_25)))
                        part_1_0_26))
                    part_1_0_27)))))
          (.split 4
            part_1_0_28
            part_1_0_29))
        (.split 3
          part_1_0_30
          part_1_0_31))
      (.split 2
        (.split 3
          part_1_0_32
          (.split 4
            part_1_0_33
            (.split 0
              part_1_0_34
              part_1_0_35)))
        (.split 3
          part_1_0_36
          (.split 4
            part_1_0_37
            part_1_0_38))))
    (.split 1
      (.split 2
        (.split 3
          part_1_0_39
          part_1_0_40)
        (.split 3
          part_1_0_41
          part_1_0_42))
      (.split 2
        part_1_0_43
        (.split 3
          (.split 4
            (.split 0
              (.split 1
                (.split 2
                  (.split 3
                    part_1_0_44
                    (.split 2
                      (.split 3
                        part_1_0_45
                        (.split 2
                          (.split 4
                            part_1_0_46
                            (.split 3
                              part_1_0_47
                              (.split 4
                                part_1_0_48
                                (.split 4
                                  part_1_0_49
                                  (.split 2
                                    (.split 4
                                      part_1_0_50
                                      (.split 3
                                        part_1_0_51
                                        (.split 1
                                          part_1_0_52
                                          (.split 1
                                            (.split 0
                                              part_1_0_53
                                              (.split 2
                                                (.split 4
                                                  part_1_0_54
                                                  (.split 0
                                                    (.split 2
                                                      (.split 0
                                                        (.split 0
                                                          (.split 0
                                                            (.split 4
                                                              part_1_0_55
                                                              (.split 3
                                                                part_1_0_56
                                                                (.split 1
                                                                  (.split 2
                                                                    (.split 0
                                                                      (.split 4
                                                                        part_1_0_57
                                                                        (.split 3
                                                                          part_1_0_58
                                                                          (.split 1
                                                                            part_1_0_59
                                                                            part_1_0_60)))
                                                                      part_1_0_61)
                                                                    part_1_0_62)
                                                                  part_1_0_63)))
                                                            part_1_0_64)
                                                          part_1_0_65)
                                                        part_1_0_66)
                                                      part_1_0_67)
                                                    part_1_0_68))
                                                part_1_0_69))
                                            part_1_0_70))))
                                    part_1_0_71)))))
                          part_1_0_72))
                      part_1_0_73))
                  part_1_0_74)
                part_1_0_75)
              part_1_0_76)
            part_1_0_77)
          (.split 4
            (.split 0
              (.split 1
                (.split 2
                  (.split 3
                    (.split 3
                      (.split 4
                        part_1_0_78
                        (.split 3
                          (.split 2
                            (.split 4
                              part_1_0_79
                              (.split 3
                                (.split 2
                                  part_1_0_80
                                  part_1_0_81)
                                part_1_0_82))
                            part_1_0_83)
                          part_1_0_84))
                      part_1_0_85)
                    part_1_0_86)
                  part_1_0_87)
                part_1_0_88)
              part_1_0_89)
            part_1_0_90)))))

theorem cover_1_1 : Covered (solid.chart 1).vert .none (regions 1) 1 root :=
  (.split 0
    (.split 1
      (.split 2
        (.split 3
          part_1_1_1
          part_1_1_2)
        part_1_1_3)
      (.split 2
        (.split 3
          part_1_1_4
          (.split 4
            part_1_1_5
            part_1_1_6))
        (.split 3
          part_1_1_7
          part_1_1_8)))
    (.split 1
      (.split 2
        part_1_1_9
        part_1_1_10)
      (.split 2
        part_1_1_11
        part_1_1_12)))

theorem cover_1_2 : Covered (solid.chart 1).vert .none (regions 1) 2 root :=
  (.split 0
    (.split 1
      (.split 2
        (.split 3
          part_1_2_1
          part_1_2_2)
        part_1_2_3)
      (.split 2
        (.split 3
          part_1_2_4
          part_1_2_5)
        (.split 3
          part_1_2_6
          part_1_2_7)))
    (.split 1
      (.split 2
        part_1_2_8
        part_1_2_9)
      (.split 2
        (.split 3
          part_1_2_10
          part_1_2_11)
        part_1_2_12)))

theorem cover_1_3 : Covered (solid.chart 1).vert .none (regions 1) 3 root :=
  (.split 0
    (.split 1
      (.split 2
        part_1_3_1
        (.split 3
          part_1_3_2
          part_1_3_3))
      (.split 2
        (.split 3
          part_1_3_4
          part_1_3_5)
        part_1_3_6))
    (.split 1
      (.split 2
        part_1_3_7
        part_1_3_8)
      (.split 2
        part_1_3_9
        part_1_3_10)))

theorem cover_2_0 : Covered (solid.chart 2).vert .none (regions 2) 0 root :=
  (.split 0
    (.split 1
      (.split 2
        (.split 3
          (.split 4
            part_2_0_1
            part_2_0_2)
          part_2_0_3)
        (.split 3
          part_2_0_4
          (.split 4
            part_2_0_5
            part_2_0_6)))
      (.split 2
        (.split 3
          (.split 4
            part_2_0_7
            part_2_0_8)
          part_2_0_9)
        (.split 3
          part_2_0_10
          part_2_0_11)))
    (.split 1
      (.split 2
        (.split 3
          part_2_0_12
          (.split 4
            part_2_0_13
            part_2_0_14))
        (.split 3
          (.split 4
            part_2_0_15
            part_2_0_16)
          (.split 4
            part_2_0_17
            (.split 0
              part_2_0_18
              part_2_0_19))))
      (.split 2
        (.split 3
          (.split 4
            part_2_0_20
            (.split 0
              part_2_0_21
              part_2_0_22))
          (.split 4
            part_2_0_23
            part_2_0_24))
        (.split 3
          (.split 4
            (.split 0
              part_2_0_25
              part_2_0_26)
            (.split 0
              part_2_0_27
              part_2_0_28))
          part_2_0_29))))

theorem cover_2_1 : Covered (solid.chart 2).vert .none (regions 2) 1 root :=
  (.split 0
    (.split 1
      (.split 2
        part_2_1_1
        part_2_1_2)
      (.split 2
        part_2_1_3
        part_2_1_4))
    (.split 1
      (.split 2
        (.split 3
          part_2_1_5
          part_2_1_6)
        (.split 3
          part_2_1_7
          part_2_1_8))
      (.split 2
        (.split 3
          part_2_1_9
          part_2_1_10)
        (.split 3
          part_2_1_11
          part_2_1_12))))

theorem cover_2_2 : Covered (solid.chart 2).vert .none (regions 2) 2 root :=
  (.split 0
    (.split 1
      (.split 2
        part_2_2_1
        part_2_2_2)
      (.split 2
        part_2_2_3
        (.split 3
          part_2_2_4
          part_2_2_5)))
    (.split 1
      (.split 2
        part_2_2_6
        (.split 3
          (.split 4
            part_2_2_7
            part_2_2_8)
          part_2_2_9))
      (.split 2
        part_2_2_10
        (.split 3
          part_2_2_11
          part_2_2_12))))

theorem cover_2_3 : Covered (solid.chart 2).vert .none (regions 2) 3 root :=
  (.split 0
    (.split 1
      (.split 2
        part_2_3_1
        (.split 3
          (.split 4
            part_2_3_2
            part_2_3_3)
          part_2_3_4))
      (.split 2
        (.split 3
          part_2_3_5
          part_2_3_6)
        part_2_3_7))
    (.split 1
      (.split 2
        (.split 3
          part_2_3_8
          part_2_3_9)
        (.split 3
          part_2_3_10
          part_2_3_11))
      (.split 2
        (.split 3
          part_2_3_12
          (.split 4
            part_2_3_13
            part_2_3_14))
        (.split 3
          part_2_3_15
          part_2_3_16))))

/-- **All root boxes are covered.** -/
theorem covered : ∀ i < 3, ∀ c < 4, Covered (solid.chart i).vert .none (regions i) c root := by
  intro i hi c hc
  interval_cases i <;> interval_cases c
  exacts [cover_0_0, cover_0_1, cover_0_2, cover_0_3, cover_1_0, cover_1_1, cover_1_2, cover_1_3, cover_2_0, cover_2_1, cover_2_2, cover_2_3]

end EightFaces

end
