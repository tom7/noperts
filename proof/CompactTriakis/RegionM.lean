module

public import CompactTriakis.Solid

@[expose] public section

/-!
# The region M of the triakis tetrahedron

The view `(1, 1, 0)` is normal to a mirror. The face with the vertices 0, 3 and 5 is edge-on for the views with `22 q = 9 (1 - p)`, so there are two wedges, one on each side of
this line. This file has the data of the charts, the list of the tests, and the proof that the region is correct if they succeed.
-/

namespace CompactTriakis

open Compact Compact.Local
open scoped Matrix

/-- The wedge `22 q ≤ 9 (1 - p)`. -/
def specM1 (P : Solid) : Spec where
  P := P
  e := ⟨22, 22, 0⟩
  B1 := ⟨0, -22, 0⟩
  B2 := ⟨0, -22, 9⟩
  W0 := ⟨0, 0, 11⟩
  W1 := ⟨9, -9, 0⟩
  W2 := ⟨11, 11, 0⟩
  k := 1
  l := 4
  q := 22
  E := 1
  cham := []
  den := ⟨4, 16, 16, 16, 16⟩
  mir := some (1, 1, 0)

/-- The wedge `9 (1 - p) ≤ 22 q`. -/
def specM2 (P : Solid) : Spec := { specM1 P with B1 := ⟨0, -22, 9⟩, B2 := ⟨0, 0, 22⟩ }

/-- The tests for M. -/
structure TestsM (P : Solid) : Prop where
  a1 : Oks (specM1 P).pt1 ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  a20 : Oks ((specM1 P).pt2 0) ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  a22 : Oks ((specM1 P).pt2 2) ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  b1 : Oks (specM2 P).pt1 ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  b20 : Oks ((specM2 P).pt2 0) ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  b22 : Oks ((specM2 P).pt2 2) ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces

theorem inRegion_M {p q : ℝ} {w : Fin 3 → ℝ} : InRegion regionM p q w ↔ (7 / 8 ≤ p ∧ q ≤ 1 / 8) ∧ |w 0| ≤ 1 / 16 ∧ |w 1| ≤ 1 / 16 ∧ |w 2| ≤ 1 / 16 := by
  simp only [InRegion, regionM, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, abs_le]
  push_cast
  constructor <;> intro h <;> casesm* _ ∧ _ <;> constructorm* _ ∧ _ <;> linarith

/-- (M): in the wedges the view is `(1, 1, 0) + y₁ B₁ / 22 + y₂ B₂ / 22`, with `y₁` and `y₂` at least 0. -/
theorem TestsM.regionOK (h : TestsM triakis) : RegionOK triakis.vert regionM .td := by
  intro p q w hd hc hN
  have hq0 : 0 ≤ q := by simpa [Symmetry.td] using hd.low_q
  have hp1 := hd.p_le
  obtain ⟨⟨hp, hq⟩, w0, w1, w2⟩ := inRegion_M.mp hN
  rw [abs_le] at w0 w1 w2
  have hc := mirrorOK_some hc (v := (1, 1, 0)) 1 (k := 1) (by simp [Symmetry.td]) one_ne_zero rfl
  have hlow : ∀ {y1 y2 : ℝ}, 0 ≤ y1 → 0 ≤ y2 → ∀ s x : ℝ, 0 < s → |x| ≤ 1 → y1 = s * x ∨ y2 = s * x → ((0 : ℤ) : ℝ) ≤ 16 * x := by
    intro y1 y2 h1 h2 s x hs _ e
    have : 0 ≤ x := nonneg_of_mul_nonneg_right (by rcases e with e | e <;> rw [← e] <;> assumption) hs
    push_cast; linarith
  have z0 : |2 * w 2| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
  have z1 : |11 / 9 * (w 0 - w 1)| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith
  have z2 : |(w 0 + w 1) / 4| ≤ (1 / 4 : ℝ) ^ (1 + 1) := by rw [abs_le]; constructor <;> linarith
  rcases le_total (22 / 9 * q) (1 - p) with h12 | h12
  · have y1 : 0 ≤ 1 - p - 22 / 9 * q := by linarith
    have y2 : 0 ≤ 22 / 9 * q := by linarith
    refine point_good (S := specM1 triakis) (a := 0) (h0 := 1) (D0 := 4) (σ := 1 / 4) (by simp [specM1]) (by simp [specM1]) rfl (by norm_num) hc (α := 22)
      (by norm_num) (y1 := 1 - p - 22 / 9 * q) (y2 := 22 / 9 * q) (Z0 := 2 * w 2) (Z1 := 11 / 9 * (w 0 - w 1)) (Z2 := (w 0 + w 1) / 4)
      ?_ ?_ ?_ ?_ z0 z1 z2 (by simp [specM1]) (hlow y1 y2) h.a1.all ?_ ?_
    · funext j; fin_cases j <;> simp [specM1, IV.R] <;> ring
    · funext j; fin_cases j <;> simp [specM1, IV.R, Spec.Zw] <;> ring
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · intro f s x hs _ _ f1 _ i e
      rw [sg_one hs f1 y1]; exact h.a20.all i e
    · intro f s x hs _ _ _ _ f2 i e _ _ _ _ _ _ _ _ _
      left; rw [sg_one hs f2 y2]; exact h.a22.all i e
  · have y1 : 0 ≤ 1 - p := by linarith
    have y2 : 0 ≤ q - 9 / 22 * (1 - p) := by linarith
    refine point_good (S := specM2 triakis) (a := 0) (h0 := 1) (D0 := 4) (σ := 1 / 4) (by simp [specM2, specM1]) (by simp [specM2, specM1]) rfl (by norm_num) hc
      (α := 22) (by norm_num) (y1 := 1 - p) (y2 := q - 9 / 22 * (1 - p)) (Z0 := 2 * w 2) (Z1 := 11 / 9 * (w 0 - w 1)) (Z2 := (w 0 + w 1) / 4)
      ?_ ?_ ?_ ?_ z0 z1 z2 (by simp [specM2, specM1]) (hlow y1 y2) h.b1.all ?_ ?_
    · funext j; fin_cases j <;> simp [specM2, specM1, IV.R] <;> ring
    · funext j; fin_cases j <;> simp [specM2, specM1, IV.R, Spec.Zw] <;> ring
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · intro f s x hs _ _ f1 _ i e
      rw [sg_one hs f1 y1]; exact h.b20.all i e
    · intro f s x hs _ _ _ _ f2 i e _ _ _ _ _ _ _ _ _
      left; rw [sg_one hs f2 y2]; exact h.b22.all i e

end CompactTriakis

end
