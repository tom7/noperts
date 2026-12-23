module

public import Minimality.QuadFacets
public import Minimality.Type08Lemmas

@[expose] public section

/-!
# Type 08: Theorem 10.1

A type-08 point set is an octahedron `O` (opposite pairs `(a, a')`, `(b, b')`,
`(c, c')`) with a cap `d` (`IsCap`): `d` lies on the planes of `abc'`, `ab'c`,
`a'bc`, beyond `abc` and beneath the other four faces.  **Theorem 10.1**
(`isRupert_type08`): with no planar equator of `O`, in general position
(`GenPos`: no two segments parallel or orthogonal; `NoPlaneParallel`: no plane
through three of the points parallel to the segment of two others) and without a
horizontal double normal at the views along the segments (`NoHDNAt`), the seven
points are Rupert.

The proof (`isRupert_type08_normalized`): in the labelling of Lemma 6
(`type08_lemma6`; `κ_a, κ_b > 0`, `[b c] < 0`), view along the QQ edge `d b`.
* If the far end of `Q_bc` is `a'` (Lemma 1 (a)), Lemma 7 makes `a' → c` a quad edge
  of `O` that is not bad, Lemma 2 makes the cap a middle at its view, and Lemma 9.3
  with a middle applies (`isRupert_quad_edge_middle`).
* If the far ends are `a` and `c`, `K_d` is the face `Q_ac` (Lemma 1 (c),
  `isRupert_type08_Q`).
* If the far ends are `c'` and `c`, the T4 `K − a` at its edge `d b` (Lemma 5,
  `isRupert_type08_T4`, with Lemmas 9.7, 4, 3 for "not bad").
Ties between the far ends would make two segments parallel (`GenPos`).
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-- No plane through three of the points is parallel to the segment of two
others (a general-position condition; for type 08 it excludes, at the view along a
QQ edge `d b`, the vertex `b'` lying on the line of the images of `c`, `c'`). -/
def NoPlaneParallel (V : Finset ℝ³) : Prop :=
  ∀ p ∈ V, ∀ q ∈ V, ∀ r ∈ V, ∀ v ∈ V, ∀ w ∈ V, [p, q, r, v, w].Nodup →
    det3 (q - p) (r - p) (w - v) ≠ 0

/-- `GenPos`: distinct depths along a segment, for a pair not containing its
second end. -/
theorem GenPos.inner_ne_of_ne {V : Finset ℝ³} (hg : GenPos V) {s t x y : ℝ³} (hs : s ∈ V)
    (ht : t ∈ V) (hx : x ∈ V) (hy : y ∈ V) (hst : s ≠ t) (hxy : x ≠ y)
    (hne : t ≠ x ∧ t ≠ y ∨ s ≠ y ∧ t ≠ y) : ⟪s, y - x⟫ ≠ ⟪t, y - x⟫ := by
  have hpair : ({s, t} : Finset ℝ³) ≠ {x, y} := by
    intro heq
    rcases hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : t ∈ ({x, y} : Finset ℝ³) := heq ▸ (by simp)
      simp only [mem_insert, mem_singleton] at this
      tauto
    · have : y ∈ ({s, t} : Finset ℝ³) := heq ▸ (by simp)
      simp only [mem_insert, mem_singleton] at this
      tauto
  intro h
  apply (hg s hs t ht x hx y hy hst hxy hpair).2
  rw [inner_sub_left, h, sub_self]

/-- `GenPos`: two segments that are not the same pair are not parallel. -/
theorem GenPos.ne_smul {V : Finset ℝ³} (hg : GenPos V) {s t x y : ℝ³} (hs : s ∈ V)
    (ht : t ∈ V) (hx : x ∈ V) (hy : y ∈ V) (hst : s ≠ t) (hxy : x ≠ y) (hty : t ≠ x ∧ t ≠ y)
    (r : ℝ) : t - s ≠ r • (y - x) := by
  have hpair : ({s, t} : Finset ℝ³) ≠ {x, y} := by
    intro heq
    have : t ∈ ({x, y} : Finset ℝ³) := heq ▸ (by simp)
    simp only [mem_insert, mem_singleton] at this
    tauto
  exact (hg s hs t ht x hx y hy hst hxy hpair).1 r

/-- A facet function with its linear part is an affine map: a facet. -/
private theorem FacetFn.isFacetTriangle {V : Finset ℝ³} {P Q R : ℝ³} (F : FacetFn V P Q R) :
    IsFacetTriangle V P Q R :=
  ⟨{ toFun := F.f
     linear :=
       { toFun := fun v => ⟪F.N, v⟫
         map_add' := fun u v => inner_add_right _ _ _
         map_smul' := fun r v => by simp [real_inner_smul_right] }
     map_vadd' := fun p v => by
       have h1 := F.hN (v + p) p
       rw [add_sub_cancel_right] at h1
       show F.f (v + p) = ⟪F.N, v⟫ + F.f p
       linarith }, F.hP, F.hQ, F.hR, F.neg⟩

theorem OctFacets.isOctahedron {a a' b b' c c' : ℝ³} (F : OctFacets a a' b b' c c') :
    IsOctahedron a a' b b' c c' :=
  ⟨F.nodup, F.abc.isFacetTriangle, F.abc'.isFacetTriangle, F.ab'c.isFacetTriangle,
    F.ab'c'.isFacetTriangle, F.a'bc.isFacetTriangle, F.a'bc'.isFacetTriangle,
    F.a'b'c.isFacetTriangle, F.a'b'c'.isFacetTriangle⟩

/-- The mirrored Gale vectors (`[s t] ↦ −[s t]`). -/
def GaleData.mirror {a a' b b' c c' : ℝ³} (G : GaleData a a' b b' c c') :
    GaleData a a' b b' c c' :=
  ⟨G.m, G.l, G.hm, G.hl, fun α β h1 h2 h3 h4 h5 h6 =>
    (G.indep β α (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)).symm⟩

theorem GaleData.galeD_mirror {a a' b b' c c' : ℝ³} (G : GaleData a a' b b' c c') (s t : ℝ³) :
    galeD G.mirror.l G.mirror.m s t = -galeD G.l G.m s t := by
  simp only [GaleData.mirror, galeD]; ring

/-! ### Theorem 10.1 from facet functionals of the seven points -/

/-- A facet function of `{x i : i ∈ I}` from an affine map that vanishes exactly
on the indices `S`. -/
noncomputable def facetFn_of_index (x : Fin 7 → ℝ³) (f : ℝ³ →ᵃ[ℝ] ℝ) (S : Finset (Fin 7))
    (hf : ∀ i, (i ∈ S → f (x i) = 0) ∧ (i ∉ S → f (x i) < 0)) (I : Finset (Fin 7))
    {i j k : Fin 7} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (hI : ∀ l ∈ I, l ≠ i → l ≠ j → l ≠ k → l ∉ S) : FacetFn (I.image x) (x i) (x j) (x k) :=
  ⟨f, Classical.choose (exists_normal_of_affine f), Classical.choose_spec (exists_normal_of_affine f),
    (hf i).1 hi, (hf j).1 hj, (hf k).1 hk, fun w hw h1 h2 h3 => by
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hw
      exact (hf l).2 (hI l hl (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))
        (fun h => h3 (by rw [h])))⟩

end Minimality

end
