module

public import Minimality.Type29ChamberResidual

@[expose] public section

open scoped RealInnerProductSpace
open Minimality.H21 Minimality.H29S

namespace Minimality.H29

/-- The cap chamber inherits the generic segment and facet-pair tests
from the first Type 29 reduction. -/
theorem Chamber29Remaining.genResid {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : Chamber29Remaining N) : H29GenResid N.facets := by
  have h23 : Hole29R23 x N := h.2.1.1.1.1.1.1
  exact (hole29_of_hole29R7 h23.1.1.1.1.1.1.1.1.1.1.1.1.1).2.2.2.1

/-- The common four-rim facing pattern from the exact segment replay. -/
def capSegment1235Pattern : Fin 9 → Bool :=
  ![false,false,false,false,true,true,true,true,true]

private theorem capSegment02Good :
    (h29g_seg 0 2 capSegment1235Pattern).Good s0x_S29 := by decide

private theorem capSegment03Good :
    (h29g_seg 0 3 capSegment1235Pattern).Good s0x_S29 := by decide

/-- Only the facets 1456, 346 and 356 are free for the segment 02
pattern with rim 1235. The signs at other facets are forced or tied. -/
theorem capSegment02_1235 {x : Fin 7 → ℝ³} (N : NF29 x)
    (h5 : 0 < ⟪(s0x_fac29 N.facets).N 5,x 2-x 0⟫)
    (h7 : 0 < ⟪(s0x_fac29 N.facets).N 7,x 2-x 0⟫)
    (h8 : 0 < ⟪(s0x_fac29 N.facets).N 8,x 2-x 0⟫)
    (hdepth : RobUni (fun i : ZMod 4 => ⟪x ((![1,2,3,5] : ZMod 4 → Fin 7) i),x 2-x 0⟫)) :
    H29GSegLeaf N.facets 0 2 capSegment1235Pattern := by
  refine ⟨capSegment02Good, ?_, ?_⟩
  · intro t hi hj
    have ht : t = 5 ∨ t = 7 ∨ t = 8 := by
      have H : ∀ t : Fin 9, 0 ∉ s0x_S29 t → 2 ∉ s0x_S29 t →
          t = 5 ∨ t = 7 ∨ t = 8 := by decide
      exact H t hi hj
    rcases ht with rfl | rfl | rfl
    · exact ⟨fun _ => by rw [(s0x_fac29 N.facets).hN]; exact h5, fun hn => absurd hn (by decide)⟩
    · exact ⟨fun _ => by rw [(s0x_fac29 N.facets).hN]; exact h7, fun hn => absurd hn (by decide)⟩
    · exact ⟨fun _ => by rw [(s0x_fac29 N.facets).hN]; exact h8, fun hn => absurd hn (by decide)⟩
  · exact h29g_robUni_tr capSegment1235Pattern (k := 4) (by decide) ![1,2,3,5]
      (by intro i; fin_cases i <;> decide) (x 2-x 0) hdepth

/-- The same rim at segment 03 has just two free facets, 124 and 1456. -/
theorem capSegment03_1235 {x : Fin 7 → ℝ³} (N : NF29 x)
    (h4 : 0 < ⟪(s0x_fac29 N.facets).N 4,x 3-x 0⟫)
    (h5 : 0 < ⟪(s0x_fac29 N.facets).N 5,x 3-x 0⟫)
    (hdepth : RobUni (fun i : ZMod 4 => ⟪x ((![1,2,3,5] : ZMod 4 → Fin 7) i),x 3-x 0⟫)) :
    H29GSegLeaf N.facets 0 3 capSegment1235Pattern := by
  refine ⟨capSegment03Good, ?_, ?_⟩
  · intro t hi hj
    have ht : t = 4 ∨ t = 5 := by
      have H : ∀ t : Fin 9, 0 ∉ s0x_S29 t → 3 ∉ s0x_S29 t → t = 4 ∨ t = 5 := by decide
      exact H t hi hj
    rcases ht with rfl | rfl
    · exact ⟨fun _ => by rw [(s0x_fac29 N.facets).hN]; exact h4, fun hn => absurd hn (by decide)⟩
    · exact ⟨fun _ => by rw [(s0x_fac29 N.facets).hN]; exact h5, fun hn => absurd hn (by decide)⟩
  · exact h29g_robUni_tr capSegment1235Pattern (k := 4) (by decide) ![1,2,3,5]
      (by intro i; fin_cases i <;> decide) (x 3-x 0) hdepth

theorem Chamber29Remaining.segment02_1235_obstruction {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : Chamber29Remaining N)
    (hdepth : RobUni (fun i : ZMod 4 => ⟪x ((![1,2,3,5] : ZMod 4 → Fin 7) i),x 2-x 0⟫)) :
    ⟪(s0x_fac29 N.facets).N 5,x 2-x 0⟫ ≤ 0 ∨
      ⟪(s0x_fac29 N.facets).N 7,x 2-x 0⟫ ≤ 0 ∨
      ⟪(s0x_fac29 N.facets).N 8,x 2-x 0⟫ ≤ 0 := by
  by_contra! hn
  exact h.genResid.1 _ _ _ (capSegment02_1235 N hn.1 hn.2.1 hn.2.2 hdepth)

theorem Chamber29Remaining.segment03_1235_obstruction {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : Chamber29Remaining N)
    (hdepth : RobUni (fun i : ZMod 4 => ⟪x ((![1,2,3,5] : ZMod 4 → Fin 7) i),x 3-x 0⟫)) :
    ⟪(s0x_fac29 N.facets).N 4,x 3-x 0⟫ ≤ 0 ∨
      ⟪(s0x_fac29 N.facets).N 5,x 3-x 0⟫ ≤ 0 := by
  by_contra! hn
  exact h.genResid.1 _ _ _ (capSegment03_1235 N hn.1 hn.2 hdepth)

end Minimality.H29
