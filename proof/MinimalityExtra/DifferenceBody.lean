module

public import MinimalityExtra
public import Minimality.Basic
public import Nopert

/-!
# The difference body of a Rupert solid is Rupert

The *difference body* of a convex body `K` is `K - K`, the set of all differences of two points of
`K` (a classical notion of convex geometry).  It is symmetric about the origin.

Suppose that `K` has a passage: at the rotations `R` (inner) and `O` (outer) and the offset `o`, the
shadow of `R K`, moved by `o`, lies in the interior of the shadow of `O K`.  Point reflection commutes
with rotations, so `-K` has the passage with the same rotations and the offset `-o`.  Passages at the
same rotations add up: an inner point of the first body lands in the interior of the outer shadow of
the first, an inner point of the second lands in the outer shadow of the second, and an open set plus a
point is open.  So `K + μ K` has the passage with the offset `(1 + μ) o`, for every real `μ`; for
`μ = -1` this is the difference body, and the offset is zero.

So a solid whose difference body is a nopert is a nopert.
-/

@[expose] public section

namespace MinimalityExtra

open scoped Pointwise
open Set

/-- Passages at the same two linear maps add up. -/
theorem passage_add_smul {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] (f g : E →ₗ[ℝ] F) (o : F) (K : Set E)
    (h : ∀ p ∈ K, o + f p ∈ interior (g '' K)) (μ : ℝ) :
    ∀ x ∈ K + μ • K, (1 + μ) • o + f x ∈ interior (g '' (K + μ • K)) := by
  rintro _ ⟨p, hp, _, ⟨q, hq, rfl⟩, rfl⟩
  obtain ⟨q', hq', hqq⟩ := interior_subset (h q hq)
  have hsub : interior (g '' K) + {μ • g q'} ⊆ g '' (K + μ • K) := by
    rintro _ ⟨y, hy, _, rfl, rfl⟩
    obtain ⟨p', hp', rfl⟩ := interior_subset hy
    exact ⟨p' + μ • q', add_mem_add hp' (smul_mem_smul_set hq'), by simp⟩
  refine interior_maximal hsub isOpen_interior.add_right ⟨_, h p hp, _, rfl, ?_⟩
  simp only [hqq, map_add, map_smul, smul_add, add_smul, one_smul]
  abel

/-- The passage of `V` at `R`, `O`, `o` gives the passage of any solid `D` with the hull
`hull V + μ hull V`, at the same rotations and the offset `(1 + μ) o`. -/
theorem shadow_subset_add_smul (R O : Matrix (Fin 3) (Fin 3) ℝ) (o : ℝ²) (K : Set ℝ³) (μ : ℝ)
    (h : {o + proj_xy (R.toEuclideanLin p) | p ∈ K} ⊆ interior {proj_xy (O.toEuclideanLin p) | p ∈ K}) :
    {(1 + μ) • o + proj_xy (R.toEuclideanLin p) | p ∈ K + μ • K} ⊆
      interior {proj_xy (O.toEuclideanLin p) | p ∈ K + μ • K} := by
  rintro _ ⟨x, hx, rfl⟩
  exact passage_add_smul (Minimality.projL ∘ₗ R.toEuclideanLin) (Minimality.projL ∘ₗ O.toEuclideanLin) o K
    (fun p hp => h ⟨p, hp, rfl⟩) μ x hx

/-- If `V` is Rupert, so is every solid with the hull `hull V + μ hull V`, for every real `μ`. -/
theorem isRupert_add_smul {V D : Finset ℝ³} (μ : ℝ)
    (hD : convexHull ℝ (D : Set ℝ³) = convexHull ℝ (V : Set ℝ³) + μ • convexHull ℝ (V : Set ℝ³))
    (h : IsRupert V) : IsRupert D := by
  obtain ⟨R, hR, o, O, hO, hs⟩ := h
  refine ⟨R, hR, (1 + μ) • o, O, hO, ?_⟩
  simp only [hD]
  exact shadow_subset_add_smul R O o _ μ hs

/-- The same for locally Rupert solids. -/
theorem isLocallyRupert_add_smul {V D : Finset ℝ³} (μ : ℝ)
    (hD : convexHull ℝ (D : Set ℝ³) = convexHull ℝ (V : Set ℝ³) + μ • convexHull ℝ (V : Set ℝ³))
    (h : IsLocallyRupert V) : IsLocallyRupert D := by
  intro ε hε
  have h1 : 0 < 1 + |1 + μ| := by positivity
  obtain ⟨R, hR, o, O, hO, hRO, ho, hs⟩ := h (ε / (1 + |1 + μ|)) (by positivity)
  have hle : ε / (1 + |1 + μ|) ≤ ε := div_le_self hε.le (by linarith [abs_nonneg (1 + μ)])
  refine ⟨R, hR, (1 + μ) • o, O, hO, fun i j => (hRO i j).trans_le hle, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    rw [lt_div_iff₀ h1] at ho
    nlinarith [norm_nonneg o, abs_nonneg (1 + μ)]
  · simp only [hD]
    exact shadow_subset_add_smul R O o _ μ hs

/-- The hull of the differences of the points of `V`. -/
theorem convexHull_differences (V : Set ℝ³) :
    convexHull ℝ {x | ∃ a ∈ V, ∃ b ∈ V, x = a - b} =
      convexHull ℝ V + (-1 : ℝ) • convexHull ℝ V := by
  rw [← convexHull_smul, ← convexHull_add]
  congr 1
  ext x
  simp only [mem_ofPred_eq, mem_add, mem_smul_set]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, _, ⟨b, hb, rfl⟩, by module⟩
  · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, by module⟩

theorem _root_.MinimalityExtra.differenceBodyIsRupert : DifferenceBodyIsRupert := fun V _ hD =>
  ⟨isRupert_add_smul (-1) (hD.trans (convexHull_differences V)),
    isLocallyRupert_add_smul (-1) (hD.trans (convexHull_differences V))⟩

/-- **A solid whose difference body is a nopert is a nopert.** -/
theorem isNopert_of_differences {V D : Finset ℝ³}
    (hD : convexHull ℝ (D : Set ℝ³) = convexHull ℝ {x | ∃ a ∈ V, ∃ b ∈ V, x = a - b})
    (h : IsNopert D) : IsNopert V := by
  refine ⟨fun hV => h.1 ?_, fun hV => h.2 ((differenceBodyIsRupert V D hD).1 hV)⟩
  rw [coplanar_iff_finrank_le_two] at hV ⊢
  refine (Submodule.finrank_mono ?_).trans hV
  have hsub : (D : Set ℝ³) ⊆ vectorSpan ℝ (V : Set ℝ³) := by
    refine (subset_convexHull ℝ _).trans (hD.le.trans (convexHull_min ?_ (Submodule.convex _)))
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact vsub_mem_vectorSpan ℝ ha hb
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact Submodule.sub_mem _ (hsub ha) (hsub hb)

end MinimalityExtra

end
