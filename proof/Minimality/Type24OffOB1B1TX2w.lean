module

public import Minimality.Type24OffOB1B1TX2b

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

/-- X2 side of `ResB1T`: the letters give a face chord. -/
theorem b1tx2_of_resB1T (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hR : ResB1T x s)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hX : F.f 3 (x 2) ≤ F.f 3 (x 6))
    (hL : B1TX2Let' F) : FaceChordView F 7 :=
  b1tx2_faceChordView' F hd hR.2.1 hR.2.2.2.1 hR.2.2.2.2 hX hL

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

/-- Mirror: the X2 side of `ResC1T` (`f3(x6) <= f3(x2)` in the original labelling). -/
theorem b1tx2_of_resC1T (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hR : ResC1T x t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hX : F.f 3 (x 6) ≤ F.f 3 (x 2))
    (hL : B1TX2Let' (sym24 F)) : Gen.AnyFaceChord F := by
  have hR' := resB1T_of_resC1T hR
  have hd' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
      t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    simp only [Function.comp_apply, pi24_0, pi24_3, pi24_4, pi24_5, hd]; abel
  exact ⟨_, faceChordView_sym F (b1tx2_of_resB1T (sym24 F) hR' hd' (by simpa using hX) hL)⟩

/-- The leftover letters of the X2 side: the failure of `B1TX2Let'`, one disjunct per letter. -/
def B1TX2Left {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 1 - x 0, x 6 - x 2⟫ = 0 ∨ ⟪x 1 - x 3, x 6 - x 2⟫ = 0 ∨ ⟪x 1 - x 6, x 6 - x 2⟫ = 0 ∨
  ⟪x 6 - x 3, x 6 - x 2⟫ = 0 ∨ ⟪x 6 - x 0, x 6 - x 2⟫ = 0 ∨ ⟪x 2 - x 6, x 4 - x 0⟫ = 0 ∨
  F.f 7 (x 0) = F.f 7 (x 1) ∨
  ¬ (∀ w ∈ ({0, 1} : Finset (Fin 7)),
    (∀ m ∈ ({0, 1, 5} : Finset (Fin 7)), m ≠ w → F.f 7 (x w) < F.f 7 (x m)) →
      ⟪F.N 7, cross (x 3 - x 6) (x w - x 6)⟫ ≠ 0 ∨ ⟪x w - x 6, x 3 - x 6⟫ < 0 ∨
        ⟪x w - x 3, x 6 - x 3⟫ < 0)

theorem b1tx2Left_of_not {F : S0xFac 9 s0x_S24 x} (h : ¬ B1TX2Let' F) : B1TX2Left F := by
  unfold B1TX2Let' at h
  unfold B1TX2Left
  by_contra hc
  push Not at hc
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc
  exact h ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩

/-- **X2 side of `ResB1T`**: face chord, or a leftover special-position letter. -/
theorem resB1T_x2_dispatch (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hR : ResB1T x s)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hX : F.f 3 (x 2) ≤ F.f 3 (x 6)) :
    Gen.AnyFaceChord F ∨ B1TX2Left F := by
  by_cases hL : B1TX2Let' F
  · exact Or.inl ⟨_, b1tx2_of_resB1T F hR hd hX hL⟩
  · exact Or.inr (b1tx2Left_of_not hL)

/-- Both sides of `ResB1T` (X6 by SPINE6's `B1TLet''`, left as `¬ B1TLet'' F`). -/
theorem resB1T_dispatch (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hR : ResB1T x s)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    Gen.AnyFaceChord F ∨ B1TX2Left F ∨ (F.f 3 (x 6) < F.f 3 (x 2) ∧ ¬ B1TLet'' F) := by
  rcases le_or_gt (F.f 3 (x 2)) (F.f 3 (x 6)) with hX | hX
  · rcases resB1T_x2_dispatch F hR hd hX with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · by_cases hL : B1TLet'' F
    · exact Or.inl ⟨3, sp6_faceChordView F hd hR.2.1 hR.2.2.2.1 hR.2.2.2.2 hX hL⟩
    · exact Or.inr (Or.inr ⟨hX, hL⟩)

/-- Mirror: `ResC1T`; leftovers are those of `sym24 F`. -/
theorem resC1T_dispatch (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hR : ResC1T x t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    Gen.AnyFaceChord F ∨ B1TX2Left (sym24 F) ∨
      (F.f 3 (x 2) < F.f 3 (x 6) ∧ ¬ B1TLet'' (sym24 F)) := by
  have hR' := resB1T_of_resC1T hR
  have hd' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
      t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    simp only [Function.comp_apply, pi24_0, pi24_3, pi24_4, pi24_5, hd]; abel
  rcases resB1T_dispatch (sym24 F) hR' hd' with ⟨k, hk⟩ | h | ⟨hX, hL⟩
  · exact Or.inl ⟨_, faceChordView_sym F hk⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨by simpa using hX, hL⟩)

end Minimality.T24.OSpec
