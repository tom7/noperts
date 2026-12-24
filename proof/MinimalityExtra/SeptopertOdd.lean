module

public import MathlibSubset
public import MinimalityExtra
public import MinimalityExtra.OneVertexMoves
public import MinimalityExtra.SeptopertsNeedSymmetry

/-!
# The mirror-odd displacements of a solid with the symmetry of the Septopert

`ps12` swaps the coordinates 1 and 2; `ss12` is the permutation `0 ↦ 0, 1 ↔ 2, 3 ↦ 3, 4 ↔ 5, 6 ↦ 6` of the
vertices.  A displacement `d` of the vertices is odd under this mirror `s` if `d (ss12 j) = - s (d j)`.
After subtraction of an odd infinitesimal rigid motion the vertices 0, 3 and 6 rest, and `d` is given by
the velocities `a` of vertex 1 and `b` of vertex 4: this is `oddD a b`.  `OddServed` says that every such
displacement except 0 opens a passage near the pose "inner copy reflected by `s`".
-/

@[expose] public section

namespace NearSept
open Minimality SymOpen SymReq

/-- The displacement, odd under the mirror `ps12`, that moves vertex 1 by `a`, vertex 4 by `b`, and keeps
the vertices 0, 3 and 6. -/
noncomputable def oddD (a b : ℝ³) : Fin 7 → ℝ³ :=
  ![0, a, !₂[-a 0, -a 2, -a 1], 0, b, !₂[-b 0, -b 2, -b 1], 0]

/-- The displacement `d` opens the solid `X` near the pose reflected by the mirror `ps12`. -/
def Served (X d : Fin 7 → ℝ³) : Prop :=
  ∃ (w : ℝ³) (T : Fin 7 → Fin 3 → Fin 7) (ω τ : ℝ³), w ≠ 0 ∧
    Opening (permMat ps12) ss12 w T X d ω τ

theorem det3_mirror (a b c : ℝ³) : det3 ((permMat ps12).toEuclideanLin a) ((permMat ps12).toEuclideanLin b)
    ((permMat ps12).toEuclideanLin c) = -det3 a b c := by
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, permMat_apply]
  simp [ps12]
  ring

theorem leftOf_mirror {X : Fin 7 → ℝ³} (hX : ∀ j, (permMat ps12).toEuclideanLin (X j) = X (ss12 j)) {w v : ℝ³}
    {c a b : Fin 7} (h : LeftOf X w v c a b) :
    LeftOf X ((permMat ps12).toEuclideanLin w) ((permMat ps12).toEuclideanLin v) (ss12 c) (ss12 b) (ss12 a) := by
  unfold LeftOf at h ⊢
  rw [← hX, ← hX, ← hX, ← map_sub, ← map_sub, det3_mirror, det3_mirror]
  have e1 : -det3 (X a - X b) (X c - X b) w = det3 (X b - X a) (X c - X a) w := by
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have e2 : -det3 (X a - X b) v w = det3 (X b - X a) v w := by
    simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [e1, e2]
  exact h.imp_right fun h => ⟨h.1.symm.imp (congrArg ss12) (congrArg ss12), h.2⟩

/-- The mirror image of a passage for the displacement `d` is a passage for `-d`.  (This needs only that the
solid has the mirror symmetry; `d` is any displacement.) -/
theorem Served.neg {X d : Fin 7 → ℝ³} (hX : ∀ j, (permMat ps12).toEuclideanLin (X j) = X (ss12 j))
    (h : Served X d) : Served X (-d) := by
  obtain ⟨w, T, ω, τ, hw, h⟩ := h
  have hs : ∀ j, ss12 (ss12 j) = j := by decide
  refine ⟨(permMat ps12).toEuclideanLin w, fun i => ![ss12 (T (ss12 i) 0), ss12 (T (ss12 i) 2), ss12 (T (ss12 i) 1)],
    -(permMat ps12).toEuclideanLin ω, (permMat ps12).toEuclideanLin τ, fun e => hw ?_, fun i => ?_⟩
  · have e' : ∀ k, (permMat ps12).toEuclideanLin w k = 0 := fun k => by rw [e]; rfl
    simp only [permMat_apply] at e'
    ext k
    fin_cases k
    · exact e' 0
    · exact e' 2
    · exact e' 1
  · have hv : openVel (permMat ps12) ss12 X (-d) (-(permMat ps12).toEuclideanLin ω)
        ((permMat ps12).toEuclideanLin τ) i =
        (permMat ps12).toEuclideanLin (openVel (permMat ps12) ss12 X d ω τ (ss12 i)) := by
      have e : cross (-(permMat ps12).toEuclideanLin ω) (X (ss12 i)) =
          (permMat ps12).toEuclideanLin (cross ω (X i)) := by
        rw [← hX]
        ext k
        rw [permMat_apply]
        fin_cases k <;> simp [ps12, cross, permMat_apply] <;> ring
      have hP : ∀ v : ℝ³, (permMat ps12).toEuclideanLin ((permMat ps12).toEuclideanLin v) = v := by
        intro v
        ext k
        fin_cases k <;> simp [ps12, permMat_apply]
      simp only [openVel, hs, map_add, map_sub, hP, e, Pi.neg_apply, map_neg]
      abel
    rw [hv]
    obtain ⟨h0, h1, h2, h3⟩ := h (ss12 i)
    rw [hs] at h1 h2 h3
    refine ⟨?_, leftOf_mirror hX h3, leftOf_mirror hX h2, leftOf_mirror hX h1⟩
    simp only [Matrix.cons_val]
    rw [← hX, ← hX, ← hX, ← map_sub, ← map_sub, det3_mirror]
    have e : ∀ x y z u : ℝ³, -det3 (z - x) (y - x) u = det3 (y - x) (z - x) u := by
      intro x y z u
      simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [e]
    exact h0

/-- Every odd displacement that is not an infinitesimal rigid motion opens the solid `X`.  (The sign
`d ↦ -d`, that is the change from the view `w` to its mirror image, belongs to the proof of this.) -/
def OddServed (X : Fin 7 → ℝ³) : Prop := ∀ a b : ℝ³, a ≠ 0 ∨ b ≠ 0 → Served X (oddD a b)

end NearSept
