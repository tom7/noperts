module

public import Minimality.Oct9Par

@[expose] public section

/-!
# Every convex octahedron is Rupert

Octahedra are the hardest case of step 5 of
`minimality.md`.  For every octahedron the proof finds an edge view with the
antipodal vertex hidden (a *quad edge*) whose tilted silhouette is robustly
unimodal (`hasInwardMotion_quad_edge`, `Oct9Quad.lean`), or two touching edges seen along an
axis (`hasInwardMotion_of_touching_pair`), or a planar equator (both in `Oct9Axis.lean`).  The right
pair of edges is found in the Gale diagram (`Oct9Gale.lean`), with the
case of two parallel opposite faces treated separately (`Oct9Par.lean`,
`Oct9Weak.lean`).  Everything is reduced to the frame-free tilted-silhouette criterion
of `Tilt.lean`.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-- Normalized labels: `κ_W > 0` for the three opposite pairs. -/
private theorem hasInwardMotion_octahedron_normalized {a a' b b' c c' : ℝ³} (h : IsOctahedron a a' b b' c c')
    (G : GaleData a a' b b' c c') (hκa : 0 < galeD G.l G.m a a')
    (hκb : 0 < galeD G.l G.m b b') (hκc : 0 < galeD G.l G.m c c') :
    HasInwardMotion {a, a', b, b', c, c'} := by
  by_cases hf : G.l a + G.l b + G.l c = 0 ∧ G.m a + G.m b + G.m c = 0
  · exact hasInwardMotion_octahedron_parallel h G hκa hκb hκc hf
  · exact hasInwardMotion_octahedron_generic h G hκa hκb hκc hf

/-- Nonzero `κ` on all three pairs: relabel within each pair. -/
private theorem hasInwardMotion_octahedron_nonplanar {a a' b b' c c' : ℝ³} (h : IsOctahedron a a' b b' c c')
    (G : GaleData a a' b b' c c') (hκa : galeD G.l G.m a a' ≠ 0)
    (hκb : galeD G.l G.m b b' ≠ 0) (hκc : galeD G.l G.m c c' ≠ 0) :
    HasInwardMotion {a, a', b, b', c, c'} := by
  have anti := galeD_anti G.l G.m
  have e : ∀ s : Finset ℝ³, s = {a, a', b, b', c, c'} → HasInwardMotion s →
      HasInwardMotion {a, a', b, b', c, c'} := fun s hs hr => hs ▸ hr
  rcases lt_or_gt_of_ne hκa with ha | ha <;> rcases lt_or_gt_of_ne hκb with hb | hb <;>
    rcases lt_or_gt_of_ne hκc with hc | hc
  · exact e _ (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm])
      (hasInwardMotion_octahedron_normalized h.swap₁.swap₂.swap₃ G.swap₁.swap₂.swap₃
        (by simp only [GaleData.swap₁, GaleData.swap₂, GaleData.swap₃]; rw [anti]; linarith)
        (by simp only [GaleData.swap₁, GaleData.swap₂, GaleData.swap₃]; rw [anti]; linarith)
        (by simp only [GaleData.swap₁, GaleData.swap₂, GaleData.swap₃]; rw [anti]; linarith))
  · exact e _ (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm])
      (hasInwardMotion_octahedron_normalized h.swap₁.swap₂ G.swap₁.swap₂
        (by simp only [GaleData.swap₁, GaleData.swap₂]; rw [anti]; linarith)
        (by simp only [GaleData.swap₁, GaleData.swap₂]; rw [anti]; linarith)
        (by simp only [GaleData.swap₁, GaleData.swap₂]; linarith))
  · exact e _ (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm])
      (hasInwardMotion_octahedron_normalized h.swap₁.swap₃ G.swap₁.swap₃
        (by simp only [GaleData.swap₁, GaleData.swap₃]; rw [anti]; linarith)
        (by simp only [GaleData.swap₁, GaleData.swap₃]; linarith)
        (by simp only [GaleData.swap₁, GaleData.swap₃]; rw [anti]; linarith))
  · exact e _ (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm])
      (hasInwardMotion_octahedron_normalized h.swap₁ G.swap₁
        (by simp only [GaleData.swap₁]; rw [anti]; linarith)
        (by simp only [GaleData.swap₁]; linarith) (by simp only [GaleData.swap₁]; linarith))
  · exact e _ (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm])
      (hasInwardMotion_octahedron_normalized h.swap₂.swap₃ G.swap₂.swap₃
        (by simp only [GaleData.swap₂, GaleData.swap₃]; linarith)
        (by simp only [GaleData.swap₂, GaleData.swap₃]; rw [anti]; linarith)
        (by simp only [GaleData.swap₂, GaleData.swap₃]; rw [anti]; linarith))
  · exact e _ (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm])
      (hasInwardMotion_octahedron_normalized h.swap₂ G.swap₂
        (by simp only [GaleData.swap₂]; linarith)
        (by simp only [GaleData.swap₂]; rw [anti]; linarith) (by simp only [GaleData.swap₂]; linarith))
  · exact e _ (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      (hasInwardMotion_octahedron_normalized h.swap₃ G.swap₃
        (by simp only [GaleData.swap₃]; linarith) (by simp only [GaleData.swap₃]; linarith)
        (by simp only [GaleData.swap₃]; rw [anti]; linarith))
  · exact hasInwardMotion_octahedron_normalized h G ha hb hc

/-- Every convex octahedron is Rupert. -/
theorem hasInwardMotion_octahedron {a a' b b' c c' : ℝ³} (h : IsOctahedron a a' b b' c c') :
    HasInwardMotion {a, a', b, b', c, c'} := by
  obtain ⟨G⟩ := h.nonempty_galeData
  have e : ∀ s : Finset ℝ³, s = {a, a', b, b', c, c'} → HasInwardMotion s →
      HasInwardMotion {a, a', b, b', c, c'} := fun s hs hr => hs ▸ hr
  by_cases hκa : galeD G.l G.m a a' = 0
  · exact hasInwardMotion_of_kappa_zero h G hκa
  by_cases hκb : galeD G.l G.m b b' = 0
  · exact e _ (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm])
      (hasInwardMotion_of_kappa_zero h.perm₁₂ G.perm₁₂ hκb)
  by_cases hκc : galeD G.l G.m c c' = 0
  · exact e _ (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm])
      (hasInwardMotion_of_kappa_zero h.perm₂₃.perm₁₂ G.perm₂₃.perm₁₂ hκc)
  exact hasInwardMotion_octahedron_nonplanar h G hκa hκb hκc

end Minimality

end
