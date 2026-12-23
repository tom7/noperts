module

public import MathlibSubset
public import Minimality.Type24OffOB1Spine2

/-!
# Type 24 off-`OB1`: dispatch of the B1T / C1T residue (job B1TX2-WIRE)

* `b1tx2_of_resB1T`, `b1tx2_of_resC1T` (via `resB1T_of_resC1T`, the `pi24` mirror): the X2 side gives a face chord;
* `resB1T_dispatch`, `resC1T_dispatch`: `AnyFaceChord F ∨ B1TX2Left F ∨ (X6 side ∧ ¬B1TLet'' F)`;
* `B1TX2Left`: one disjunct per special-position letter of `B1TX2Let'` (five depth ties along `x6 - x2`,
  `⟪x2 - x6, x4 - x0⟫ = 0`, `f7(x0) = f7(x1)`, failure of the far-vertex foot).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT
  Minimality.T24.Q45 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

theorem hlexB1_pi24_imp (x : Fin 7 → ℝ³) : HlexB1 (x ∘ pi24) → HlexC1 x := by
  rintro ⟨i, hi, j, hj, h⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp only [Function.comp_apply, pi24_0, pi24_2, pi24_4, pi24_5, pi24_6] at h
  · exact ⟨5, by simp, 2, by simp, h⟩
  · exact ⟨5, by simp, 0, by simp, h⟩
  · exact ⟨6, by simp, 2, by simp, h⟩
  · exact ⟨6, by simp, 0, by simp, h⟩

/-- `ResC1T x t` is `ResB1T` (without the `h6hi` clause, unused) for `x ∘ pi24`, with `s := t`. -/
theorem resB1T_of_resC1T {t : ℝ} (hR : ResC1T x t) : ResB1T (x ∘ pi24) t := by
  obtain ⟨hk, ht1, hmx, hnH, hT⟩ := hR
  refine ⟨?_, ht1, ?_, fun h => hnH (hlexB1_pi24_imp x h), ?_⟩
  · rw [sp2_kOm_pi24]; linarith
  · simpa only [Function.comp_apply, pi24_0, pi24_2, pi24_4, pi24_5, pi24_6, max_comm] using hmx
  · simp only [Q45TieLocusB1, Function.comp_apply, pi24_0, pi24_2, pi24_4, pi24_5, pi24_6]
    exact ⟨hT.2.symm, hT.1.symm⟩

end Minimality.T24.OSpec
