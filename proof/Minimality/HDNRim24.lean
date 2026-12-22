module

public import Minimality.Type24Side
public import Minimality.RimHDN
public import Minimality.Type24Circle

@[expose] public section

/-!
# Rim-only horizontal double normals: the antipodal reduction (Lemma HA)

* `hdr_noHDN` (Lemma HA, plane): on a strictly convex ccw polygon `p` with injective depths `z`, if every
  edge `i` has a strictly farthest vertex `c i` and its foot on the edge line is either outside the open
  edge or at a different depth than `c i`, then `p` has no horizontal double normal.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
open scoped RealInnerProductSpace

namespace Minimality.HDNRim
open Minimality

section bridge

theorem depth_rot {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ SO3) {u : ℝ³} {r : ℝ}
    (hRu : R.toEuclideanLin u = r • ez) (a : ℝ³) : r * (R.toEuclideanLin a) 2 = ⟪a, u⟫ := by
  have := inner_toEuclideanLin_SO3 hR a u
  rw [hRu, real_inner_smul_right] at this
  rw [← this]
  simp [ez, PiLp.inner_apply]

end bridge

/-! ### `EdgeRim'`: the edge rim with a rim-only no-HDN hypothesis -/

/-- `EdgeRim` with `NoHDNRim` of the rim cycle `x ∘ r` in place of `NoHDNAt` of its point set. -/
def EdgeRim' (x : Fin 7 → ℝ³) (u : ℝ³) (d : Fin 7) (h : ℝ) (k : ℕ) [NeZero k]
    (r : ZMod k → Fin 7) : Prop :=
  3 ≤ k ∧ h ≠ 0 ∧ x d = x (r 0) - h • u ∧
    (∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i)) u) ∧
    (∀ v, v ≠ d → (∀ j, v ≠ r j) → ∀ i,
      0 < det3 (x (r (i + 1)) - x (r i)) (x v - x (r i)) u) ∧
    Function.Injective (fun i => ⟪x (r i), u⟫) ∧
    NoHDNRim (fun i => x (r i)) u

/-- Theorem 8.10 with 8.9 at an `EdgeRim'` view (rim-only no HDN). -/
theorem isRupert_edgeRim_dsp_rim {x : Fin 7 → ℝ³} {u : ℝ³} (hu : u ≠ 0) {d : Fin 7} {h : ℝ}
    {k : ℕ} [NeZero k] {r : ZMod k → Fin 7} (hR : EdgeRim' x u d h k r) {a c : ZMod k}
    (hpp : ParPairAt (fun i => x (r i)) u a c) (hds : DepthSepZ (fun i => ⟪x (r i), u⟫) a c) :
    IsRupert (Finset.univ.image x) := by
  classical
  obtain ⟨hk, hh, hd, hcyc, hrest, -, hnd⟩ := hR
  refine isRupert_of_edgeView_depthSeparated_rim (Finset.univ.image x) ∅ u hu hk
    (fun i => x (r i)) 0 (x d) h (Finset.mem_image_of_mem x (Finset.mem_univ _)) hd hh
    (fun i => Finset.mem_image_of_mem x (Finset.mem_univ _))
    (fun _ => Finset.notMem_empty _) hcyc ?_ (depthSepAt_of hpp hds) hnd
    (fun m hm => absurd hm (Finset.notMem_empty _))
  intro v hv _ hvw hvp i
  obtain ⟨v', -, rfl⟩ := Finset.mem_image.mp hv
  exact hrest v' (fun e => hvw (by rw [e])) (fun j e => hvp j (by rw [e])) i

end Minimality.HDNRim
