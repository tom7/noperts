module

public import Compact.SpecialViews

@[expose] public section

/-!
# The special view of solids with all symmetries of the tetrahedron

The view `(1, 1, 0)` is normal to a mirror, and so the mirror image of a pose near the identity is near the identity too. As for the special views in `SpecialCharts.lean`,
there is a region, the data of its charts, the list of the tests, and the proof that the region is correct if they succeed. All this is for any solid with these symmetries.
-/

namespace Compact.Local.Tetra

open scoped Matrix

/-- `p ≥ 3/4`, `q ≤ 1/4`; `|w₂|`, `|w₀ + w₁|/2`, `|w₀ - w₁|/2 ≤ 1/8`. -/
def regionMirror : Region := ⟨[(-3, 4, 0), (1, 0, -4)], [(0, 0, 8, 1), (4, 4, 0, 1), (4, -4, 0, 1)], []⟩

/-- The data of its charts. -/
def specMirror (P : Solid) : Spec where
  P := P
  e := ⟨1, 1, 0⟩
  B1 := ⟨0, -1, 0⟩
  B2 := ⟨0, 0, 1⟩
  W0 := ⟨0, 0, 1⟩
  W1 := ⟨1, -1, 0⟩
  W2 := ⟨1, 1, 0⟩
  k := 1
  l := 4
  q := 2
  E := 1
  cham := []
  den := ⟨4, 16, 16, 16, 16⟩
  mir := some (1, 1, 0)

/-- The tests for M. -/
structure TestsMirror (P : Solid) : Prop where
  c1 : Oks (specMirror P).pt1 ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c20 : Oks ((specMirror P).pt2 0) ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces
  c22 : Oks ((specMirror P).pt2 2) ⟨0, 0, 0, -16, -16⟩ ⟨1, 16, 16, 16, 16⟩ faces

variable {P : Solid} {p q : ℝ} {w : Fin 3 → ℝ}

theorem inRegion_mirror : InRegion regionMirror p q w ↔ (3 / 4 ≤ p ∧ q ≤ 1 / 4) ∧ |w 2| ≤ 1 / 8 ∧ |(w 0 + w 1) / 2| ≤ 1 / 8 ∧ |(w 0 - w 1) / 2| ≤ 1 / 8 := by
  simp only [InRegion, regionMirror, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, abs_le]
  push_cast
  constructor <;> intro h <;> casesm* _ ∧ _ <;> constructorm* _ ∧ _ <;> linarith

/-- (M): the offset of the view is `(1 - p, q)`, and both numbers are at least 0. -/
theorem TestsMirror.regionOK (h : TestsMirror P) : RegionOK P.vert regionMirror .td := by
  intro p q w hd hc hN
  have hq0 : 0 ≤ q := by simpa [Symmetry.td] using hd.low_q
  have hp1 := hd.p_le
  obtain ⟨⟨hp, hq⟩, w2, w0, w1⟩ := inRegion_mirror.mp hN
  rw [abs_le] at w0 w1 w2
  refine point_good (S := specMirror P) (a := 0) (h0 := 1) (D0 := 4) (σ := 1 / 4) (by simp [specMirror]) (by simp [specMirror]) rfl (by norm_num)
    (mirrorOK_some hc (v := (1, 1, 0)) 1 (k := 1) (by simp [Symmetry.td]) one_ne_zero rfl) (α := 1) one_ne_zero (y1 := 1 - p) (y2 := q)
    (Z0 := 2 * w 2) (Z1 := w 0 - w 1) (Z2 := (w 0 + w 1) / 4)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by simp [specMirror]) (fun s x hs _ hx => ?_) h.c1.all ?_ ?_
  · funext j; fin_cases j <;> simp [specMirror, IV.R]
  · funext j; fin_cases j <;> simp [specMirror, IV.R, Spec.Zw] <;> ring
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · show |_| ≤ (1 / 4 : ℝ) ^ (1 + 1); rw [abs_le]; constructor <;> linarith
  · have : 0 ≤ x := nonneg_of_mul_nonneg_right (by rcases hx with hx | hx <;> linarith) hs
    push_cast; linarith
  · intro f s x hs _ _ h1 _ i e
    rw [sg_one hs h1 (by linarith)]
    exact h.c20.all i e
  · intro f s x hs _ _ _ _ h2 i e _ _ _ _ _ _ _ _ _
    left
    rw [sg_one hs h2 hq0]
    exact h.c22.all i e

end Compact.Local.Tetra

end
