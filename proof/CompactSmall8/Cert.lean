module

public import CompactSmall8.Cert1
public import CompactSmall8.Cert2
public import CompactSmall8.Cert3
public import CompactSmall8.Cert4
public import CompactSmall8.Cert5
public import CompactSmall8.Cert6
public import CompactSmall8.Cert7
public import CompactSmall8.Cert8
public import CompactSmall8.Cert9
public import CompactSmall8.Cert10
public import CompactSmall8.Cert11
public import CompactSmall8.Cert12
public import CompactSmall8.Cert13
public import CompactSmall8.Cert14
public import CompactSmall8.Cert15
public import CompactSmall8.Cert16
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The certificate

Each fit is the identity or in one of the `regions`. The files `Cert1.lean`, … have the trees of boxes, cut into parts; here the parts are joined.

Written by `search/compact/write-lean.cc`.
-/

namespace CompactSmall8

open Compact

theorem cover_0_0 : Covered (solid.chart 0).vert .none regions 0 root :=
  (.split 0
    (.split 1
      (.split 2
        part_0_0_1
        (.split 3
          part_0_0_2
          (.split 4
            part_0_0_3
            (.split 0
              (.split 3
                (.split 4
                  part_0_0_4
                  part_0_0_5)
                part_0_0_6)
              part_0_0_7))))
      (.split 2
        part_0_0_8
        part_0_0_9))
    (.split 1
      (.split 2
        part_0_0_10
        part_0_0_11)
      part_0_0_12))

theorem cover_0_1 : Covered (solid.chart 0).vert .none regions 1 root :=
  (.split 0
    part_0_1_1
    (.split 1
      part_0_1_2
      part_0_1_3))

theorem cover_0_2 : Covered (solid.chart 0).vert .none regions 2 root :=
  (.split 0
    (.split 1
      part_0_2_1
      part_0_2_2)
    (.split 1
      part_0_2_3
      part_0_2_4))

theorem cover_0_3 : Covered (solid.chart 0).vert .none regions 3 root :=
  (.split 0
    (.split 1
      (.split 2
        part_0_3_1
        part_0_3_2)
      part_0_3_3)
    (.split 1
      part_0_3_4
      part_0_3_5))

theorem cover_1_0 : Covered (solid.chart 1).vert .none regions 0 root :=
  (.split 0
    (.split 1
      (.split 2
        part_1_0_1
        (.split 3
          part_1_0_2
          part_1_0_3))
      (.split 2
        part_1_0_4
        part_1_0_5))
    (.split 1
      (.split 2
        part_1_0_6
        part_1_0_7)
      (.split 2
        part_1_0_8
        part_1_0_9)))

theorem cover_1_1 : Covered (solid.chart 1).vert .none regions 1 root :=
  (.split 0
    part_1_1_1
    (.split 1
      part_1_1_2
      part_1_1_3))

theorem cover_1_2 : Covered (solid.chart 1).vert .none regions 2 root :=
  (.split 0
    part_1_2_1
    (.split 1
      part_1_2_2
      part_1_2_3))

theorem cover_1_3 : Covered (solid.chart 1).vert .none regions 3 root :=
  (.split 0
    part_1_3_1
    (.split 1
      part_1_3_2
      part_1_3_3))

theorem cover_2_0 : Covered (solid.chart 2).vert .none regions 0 root :=
  (.split 0
    (.split 1
      (.split 2
        part_2_0_1
        part_2_0_2)
      (.split 2
        part_2_0_3
        part_2_0_4))
    (.split 1
      (.split 2
        part_2_0_5
        part_2_0_6)
      (.split 2
        part_2_0_7
        part_2_0_8)))

theorem cover_2_1 : Covered (solid.chart 2).vert .none regions 1 root :=
  (.split 0
    (.split 1
      part_2_1_1
      part_2_1_2)
    (.split 1
      part_2_1_3
      part_2_1_4))

theorem cover_2_2 : Covered (solid.chart 2).vert .none regions 2 root :=
  (.split 0
    (.split 1
      part_2_2_1
      part_2_2_2)
    (.split 1
      part_2_2_3
      part_2_2_4))

theorem cover_2_3 : Covered (solid.chart 2).vert .none regions 3 root :=
  (.split 0
    (.split 1
      part_2_3_1
      part_2_3_2)
    (.split 1
      part_2_3_3
      part_2_3_4))

/-- **All root boxes are covered.** -/
theorem covered : ∀ i < 3, ∀ c < 4, Covered (solid.chart i).vert .none regions c root := by
  intro i hi c hc
  interval_cases i <;> interval_cases c
  exacts [cover_0_0, cover_0_1, cover_0_2, cover_0_3, cover_1_0, cover_1_1, cover_1_2, cover_1_3, cover_2_0, cover_2_1, cover_2_2, cover_2_3]

end CompactSmall8

end
