module

public import MinimalityExtra
public import CompactTriakis.Final
public import Compact.Unique
public import MinimalityExtra.TriakisTetrahedronNear
import MinimalityExtra.TriakisTetrahedronRigid

@[expose] public section

/-!
# Triakis tetrahedra near this one are noperts

The certificates exclude also the fits with contact (`Compact/Unique.lean`): the solid fits into itself only by its symmetries. With the limit argument of
`MinimalityExtra/TriakisTetrahedronNear.lean` and the rigid views of `MinimalityExtra/TriakisTetrahedronRigid.lean`, the triakis tetrahedra with slightly higher or lower
pyramids are noperts too.
-/

namespace CompactTriakis

open Compact TriakisTetrahedron
open scoped Matrix

/-- The symmetries permute the corners of the tetrahedron. -/
theorem corner_perm : ∀ g ∈ Symmetry.tetra, ∃ π : Equiv.Perm (Fin 4), ∀ i, g.mulVec (cornerZ i) = cornerZ (π i) := by decide +kernel

theorem solid_eq (i : Fin 8) : solid (11 / 20) i = (1 / 20 : ℝ) • WithLp.toLp 2 (triakis.vert i) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [solid, triakis, Solid.vert, vec] <;> norm_num

/-- **The solid fits into itself only by its symmetries**, also with contact. -/
theorem fitsOnlyTrivially : FitsOnlyTrivially (11 / 20) := by
  intro Ri hRi Ro hRo o h
  have e : ∀ i : Fin 8, WithLp.toLp 2 (triakis.vert i) = (20 : ℝ) • solid (11 / 20) i := fun i => by
    rw [solid_eq, smul_smul]; norm_num
  have sm : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ³), proj_xy (M.toEuclideanLin ((20 : ℝ) • x)) = (20 : ℝ) • proj_xy (M.toEuclideanLin x) := fun M x => by
    rw [map_smul]; ext i; fin_cases i <;> simp [proj_xy]
  have h20 : ∀ i : Fin 8, (20 : ℝ) • o + proj_xy (Ri.toEuclideanLin (WithLp.toLp 2 (triakis.vert i))) ∈
      convexHull ℝ (Set.range fun j : Fin 8 => proj_xy (Ro.toEuclideanLin (WithLp.toLp 2 (triakis.vert j)))) := fun i => by
    have h1 := Set.mem_image_of_mem ((20 : ℝ) • LinearMap.id : ℝ² →ₗ[ℝ] ℝ²) (h i)
    rw [LinearMap.image_convexHull, ← Set.range_comp] at h1
    simp only [e, sm, ← smul_add]
    exact h1
  obtain ⟨_, ⟨g, hg, rfl⟩, hs⟩ := shadow_symmetry_of_fits (V := triakis.vert) td_reduces hasSymmetry_triakis.acts (T := regions)
    (by simpa [regions] using ⟨regionOK_M, near_regionOK regionOK_M⟩) (fun c hc => by obtain rfl := Nat.lt_one_iff.mp hc; exact check_sound check_0) hRi hRo h20
  obtain ⟨π, hπ⟩ := corner_perm g hg
  refine ⟨π, fun i => ?_⟩
  have c : ∀ i, corner i = WithLp.toLp 2 fun k => (cornerZ i k : ℝ) := fun i => by ext k; fin_cases k <;> rfl
  have m : real g *ᵥ (fun k => (cornerZ i k : ℝ)) = fun k => (cornerZ (π i) k : ℝ) := by
    rw [← hπ]; funext k; simp [Matrix.mulVec, dotProduct]
  rw [c, c, ← m]
  exact hs _

/-- **The triakis tetrahedra with `a` close to `11/20` are noperts, and no two of them are similar.** -/
theorem triakisTetrahedraAreNoperts : MinimalityExtra.TriakisTetrahedraAreNoperts := by
  obtain ⟨ε, hε, h1, h2⟩ := family_of_fits fitsOnlyTrivially fun x y z hz hy hx _ h hM => rigidAt_views (by norm_num) (by norm_num) x y z hz hy hx h hM
  refine ⟨ε, hε, fun a ha => ⟨fun h => (h1 a ha).1 ?_, (h1 a ha).2⟩, h2⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact h

end CompactTriakis

end

/--
info: 'CompactTriakis.triakisTetrahedraAreNoperts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactTriakis.triakisTetrahedraAreNoperts
