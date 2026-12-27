module

public import NineFaces.Cert1
public import NineFaces.Cert2
public import NineFaces.Cert3
public import NineFaces.Cert4
public import NineFaces.Cert5
public import NineFaces.Cert6
public import NineFaces.Cert7
public import NineFaces.Cert8
public import NineFaces.Cert9
public import NineFaces.Cert10
public import NineFaces.Cert11
public import NineFaces.Cert12
public import NineFaces.Cert13
public import NineFaces.Cert14
public import NineFaces.Cert15
public import NineFaces.Cert16
public import NineFaces.Cert17
public import NineFaces.Cert18
public import NineFaces.Cert19
public import NineFaces.Cert20
public import NineFaces.Cert21
public import NineFaces.Cert22
public import NineFaces.Cert23
public import NineFaces.Cert24
public import NineFaces.Cert25
public import NineFaces.Cert26
public import NineFaces.Cert27
public import NineFaces.Cert28
public import NineFaces.Cert29
public import NineFaces.Cert30
public import NineFaces.Cert31
public import NineFaces.Cert32
public import NineFaces.Cert33
public import NineFaces.Cert34
public import NineFaces.Cert35
public import NineFaces.Cert36
public import NineFaces.Cert37
public import NineFaces.Cert38
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The certificate

Each fit is the identity or in one of the `regions`. The files `Cert1.lean`, … have the trees of boxes, cut into parts; here the parts are joined.

Written by `search/compact/write-lean.cc`.
-/

namespace NineFaces

open Compact

theorem cover_0_0 : Covered (solid.chart 0).vert .none (regions 0) 0 root :=
  (.split 0
    (.split 1
      (.split 2
        (.split 3
          (.split 4
            part_0_0_1
            (.split 0
              part_0_0_2
              part_0_0_3))
          part_0_0_4)
        (.split 3
          (.split 4
            part_0_0_5
            (.split 0
              part_0_0_6
              part_0_0_7))
          part_0_0_8))
      (.split 2
        (.split 3
          part_0_0_9
          (.split 4
            part_0_0_10
            (.split 0
              part_0_0_11
              (.split 1
                part_0_0_12
                part_0_0_13))))
        (.split 3
          part_0_0_14
          (.split 4
            part_0_0_15
            part_0_0_16))))
    (.split 1
      (.split 2
        (.split 3
          part_0_0_17
          part_0_0_18)
        (.split 3
          (.split 4
            part_0_0_19
            part_0_0_20)
          part_0_0_21))
      (.split 2
        (.split 3
          part_0_0_22
          (.split 4
            part_0_0_23
            part_0_0_24))
        (.split 3
          part_0_0_25
          part_0_0_26))))

theorem cover_0_1 : Covered (solid.chart 0).vert .none (regions 0) 1 root :=
  (.split 0
    (.split 1
      (.split 2
        (.split 3
          part_0_1_1
          part_0_1_2)
        part_0_1_3)
      part_0_1_4)
    (.split 1
      (.split 2
        (.split 3
          part_0_1_5
          part_0_1_6)
        part_0_1_7)
      (.split 2
        part_0_1_8
        part_0_1_9)))

theorem cover_0_2 : Covered (solid.chart 0).vert .none (regions 0) 2 root :=
  (.split 0
    (.split 1
      (.split 2
        part_0_2_1
        (.split 3
          part_0_2_2
          part_0_2_3))
      (.split 2
        part_0_2_4
        part_0_2_5))
    (.split 1
      (.split 2
        (.split 3
          part_0_2_6
          part_0_2_7)
        (.split 3
          part_0_2_8
          part_0_2_9))
      (.split 2
        part_0_2_10
        part_0_2_11)))

theorem cover_0_3 : Covered (solid.chart 0).vert .none (regions 0) 3 root :=
  (.split 0
    (.split 1
      (.split 2
        part_0_3_1
        part_0_3_2)
      (.split 2
        part_0_3_3
        part_0_3_4))
    (.split 1
      (.split 2
        (.split 3
          part_0_3_5
          part_0_3_6)
        part_0_3_7)
      (.split 2
        part_0_3_8
        part_0_3_9)))

theorem cover_1_0 : Covered (solid.chart 1).vert .none (regions 1) 0 root :=
  (.split 0
    (.split 1
      (.split 2
        (.split 3
          part_1_0_1
          part_1_0_2)
        part_1_0_3)
      (.split 2
        (.split 3
          part_1_0_4
          part_1_0_5)
        (.split 3
          part_1_0_6
          part_1_0_7)))
    (.split 1
      (.split 2
        (.split 3
          part_1_0_8
          part_1_0_9)
        (.split 3
          (.split 4
            part_1_0_10
            part_1_0_11)
          part_1_0_12))
      (.split 2
        part_1_0_13
        (.split 3
          part_1_0_14
          part_1_0_15))))

theorem cover_1_1 : Covered (solid.chart 1).vert .none (regions 1) 1 root :=
  (.split 0
    (.split 1
      (.split 2
        part_1_1_1
        part_1_1_2)
      (.split 2
        part_1_1_3
        part_1_1_4))
    (.split 1
      (.split 2
        part_1_1_5
        part_1_1_6)
      (.split 2
        (.split 3
          part_1_1_7
          part_1_1_8)
        part_1_1_9)))

theorem cover_1_2 : Covered (solid.chart 1).vert .none (regions 1) 2 root :=
  (.split 0
    (.split 1
      (.split 2
        part_1_2_1
        part_1_2_2)
      (.split 2
        (.split 3
          part_1_2_3
          part_1_2_4)
        part_1_2_5))
    (.split 1
      (.split 2
        part_1_2_6
        part_1_2_7)
      (.split 2
        (.split 3
          part_1_2_8
          part_1_2_9)
        part_1_2_10)))

theorem cover_1_3 : Covered (solid.chart 1).vert .none (regions 1) 3 root :=
  (.split 0
    (.split 1
      (.split 2
        part_1_3_1
        part_1_3_2)
      (.split 2
        part_1_3_3
        (.split 3
          part_1_3_4
          part_1_3_5)))
    (.split 1
      (.split 2
        part_1_3_6
        part_1_3_7)
      (.split 2
        part_1_3_8
        part_1_3_9)))

theorem cover_2_0 : Covered (solid.chart 2).vert .none (regions 2) 0 root :=
  (.split 0
    (.split 1
      (.split 2
        (.split 3
          part_2_0_1
          part_2_0_2)
        (.split 3
          part_2_0_3
          part_2_0_4))
      (.split 2
        (.split 3
          (.split 4
            part_2_0_5
            part_2_0_6)
          part_2_0_7)
        (.split 3
          part_2_0_8
          part_2_0_9)))
    (.split 1
      (.split 2
        (.split 3
          part_2_0_10
          (.split 4
            part_2_0_11
            part_2_0_12))
        (.split 3
          part_2_0_13
          part_2_0_14))
      (.split 2
        (.split 3
          part_2_0_15
          (.split 4
            part_2_0_16
            part_2_0_17))
        part_2_0_18)))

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
        part_2_1_5
        part_2_1_6)
      (.split 2
        part_2_1_7
        part_2_1_8)))

theorem cover_2_2 : Covered (solid.chart 2).vert .none (regions 2) 2 root :=
  (.split 0
    (.split 1
      (.split 2
        part_2_2_1
        part_2_2_2)
      (.split 2
        part_2_2_3
        part_2_2_4))
    (.split 1
      (.split 2
        (.split 3
          part_2_2_5
          part_2_2_6)
        part_2_2_7)
      (.split 2
        part_2_2_8
        part_2_2_9)))

theorem cover_2_3 : Covered (solid.chart 2).vert .none (regions 2) 3 root :=
  (.split 0
    (.split 1
      (.split 2
        part_2_3_1
        part_2_3_2)
      (.split 2
        (.split 3
          part_2_3_3
          part_2_3_4)
        part_2_3_5))
    (.split 1
      (.split 2
        part_2_3_6
        (.split 3
          part_2_3_7
          part_2_3_8))
      (.split 2
        part_2_3_9
        part_2_3_10)))

/-- **All root boxes are covered.** -/
theorem covered : ∀ i < 3, ∀ c < 4, Covered (solid.chart i).vert .none (regions i) c root := by
  intro i hi c hc
  interval_cases i <;> interval_cases c
  exacts [cover_0_0, cover_0_1, cover_0_2, cover_0_3, cover_1_0, cover_1_1, cover_1_2, cover_1_3, cover_2_0, cover_2_1, cover_2_2, cover_2_3]

end NineFaces

end
