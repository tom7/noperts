module

public import MinimalityExtra.M18Near
public import SeptopertM18.ArcFit
public import SeptopertM18.CapFit
public import MinimalityExtra.OnlyLocalM18
public import MinimalityExtra.SeptopertM18Rigid
import MinimalityExtra.PassageSymmetry

/-!
# The SeptopertM18 fits into itself only in the trivial poses

`fits_trivial`: If a shadow of the SeptopertM18 lies in a shadow of the SeptopertM18, even with contact, then the two poses differ by a symmetry:
the shadows of the three edges at the right-angled corner are the same, up to a permutation. The proof has three parts. The first and the third are
hypotheses, since compiled programs check their data:

* `FarTablesValid (1 / 200)`: every fit is equivalent to one whose relative rotation has a Cayley vector `w` with `|w| ≤ 1 / 200`;
* `M18Near.near_or_cap` (proved here in full): then `w = 0`, or the view lies in one of two regions;
* `ArcFitHolds`, `CapFitHolds`: `w = 0` in these regions.

`not_isRupert_near_m18_of_tables` uses this for the symmetric solids near the SeptopertM18.
-/

@[expose] public section

namespace MinimalityExtra.M18Near

open Noperts SeptopertM18 SeptopertM18.SolutionTree Noperts.Pipeline Matrix ThreefoldNear
open Robust (sh sh_eq)

/-- The vertices, as a set. -/
abbrev V7 : Set ℝ³ := Set.range fun i : Fin 7 => toR3 (vertexQ i)

/-- **Every fit of the solid is a trivial pose**, up to a symmetry of the solid. -/
theorem nearTrivial_zero (hF : FarTablesValid (1 / 200)) (hA : ArcFitHolds) (hC : CapFitHolds) {p : MatrixPose}
    (hfit : FitsWithin 0 p solid) : NearTrivial V7 0 p.innerRot.val p.outerRot.val := by
  obtain ⟨q, w, hq, hdom, hcell, hR, hw, hback⟩ := exists_reduced_fit hF 0 p hfit
  push_cast at hw
  refine hback ?_
  have h0 : w = 0 := by
    rcases near_or_cap hq hdom hR hw with h | h | h
    · exact h
    · refine hA q h w hR ?_ hq
      simp only [KCap.rdot]
      nlinarith
    · refine hC q h w hR ?_ (hcell.2 1) hq
      simp only [InCapCayley, capMu0]
      push_cast
      refine ⟨abs_le_of_sq_le_sq ?_ (by norm_num), abs_le_of_sq_le_sq ?_ (by norm_num), abs_le_of_sq_le_sq ?_ (by norm_num)⟩ <;>
        nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 0 + w 2), sq_nonneg (w 0 - w 2)]
  have hO : q.outerRot.val * q.outerRot.valᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp q.outerRot.property.1
  have e : q.innerRot.val = q.outerRot.val := by
    have h1 : q.outerRot.val * q.relativeRotation = q.innerRot.val := by
      rw [MatrixPose.relativeRotation, ← Matrix.mul_assoc, hO, Matrix.one_mul]
    rw [← h1, hR, h0]
    simp [cayleyMatrix_zero]
  refine ⟨1, .one _, fun v => ?_⟩
  simp [e, screenSign_one]

theorem norm_vertex (i : Fin 7) : (toR3 (vertexQ i)).ofLp ⬝ᵥ (toR3 (vertexQ i)).ofLp = ![486, 486, 486, 307, 307, 307, 243] i / 1024 := by
  fin_cases i <;> simp [vertexQ, toR3, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- The edge directions at the corner. -/
theorem edges_eq (i : Fin 3) : edgesM18 i = (32 / 27 : ℝ) • (toR3 (vertexQ (![0, 1, 2] i)) - toR3 (vertexQ 6)) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [edgesM18, vertexQ, toR3] <;> norm_num

/-- A linear symmetry of the solid permutes the three edges at the corner. -/
theorem symmetry_edges {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsLinearSymmetry V7 g) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i, g.toEuclideanLin (edgesM18 i) = edgesM18 (π i) := by
  have hn : ∀ i : Fin 7, ∃ j : Fin 7, g.toEuclideanLin (toR3 (vertexQ i)) = toR3 (vertexQ j) ∧
      (![486, 486, 486, 307, 307, 307, 243] i : ℝ) = ![486, 486, 486, 307, 307, 307, 243] j := by
    intro i
    obtain ⟨j, hj⟩ := hg.2 ⟨i, rfl⟩
    refine ⟨j, hj.symm, ?_⟩
    have h1 := dotProduct_mulVec_orthogonal hg.1 (toR3 (vertexQ i)).ofLp
    have h2 : g *ᵥ (toR3 (vertexQ i)).ofLp = (toR3 (vertexQ j)).ofLp := congrArg (·.ofLp) hj.symm
    rw [h2, norm_vertex, norm_vertex] at h1
    linarith
  have h6 : g.toEuclideanLin (toR3 (vertexQ 6)) = toR3 (vertexQ 6) := by
    obtain ⟨j, h1, h2⟩ := hn 6
    rw [h1]
    fin_cases j <;> first | rfl | (norm_num at h2)
  have h3 : ∀ i : Fin 3, ∃ j : Fin 3, g.toEuclideanLin (edgesM18 i) = edgesM18 j := by
    intro i
    obtain ⟨j, h1, h2⟩ := hn (![0, 1, 2] i)
    have hj : ∃ k : Fin 3, ![(0 : Fin 7), 1, 2] k = j := by
      fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      all_goals (exfalso; fin_cases i <;> norm_num at h2)
    obtain ⟨k, rfl⟩ := hj
    exact ⟨k, by rw [edges_eq, edges_eq, map_smul, map_sub, h1, h6]⟩
  choose f hf using h3
  have hinj : Function.Injective g.toEuclideanLin := by
    intro x y hxy
    have h : gᵀ * g = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hg.1
    have h2 := congrArg gᵀ.toEuclideanLin hxy
    have h3 : ∀ x : ℝ³, (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin x = x := fun x => by ext i; simp
    rwa [← tel_mul, ← tel_mul, h, h3, h3] at h2
  have he : Function.Injective edgesM18 := by
    intro i j hij
    by_contra hne
    have h1 := sym_edgesM18 i j
    have h2 := sym_edgesM18 i i
    rw [← hij, ite_eq_right hne] at h1
    rw [ite_eq_left rfl, h1] at h2
    norm_num at h2
  have hfi : Function.Injective f := fun i j hij => he (hinj (by rw [hf, hf, hij]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi), hf⟩

/-- **The SeptopertM18 fits into itself only in the trivial poses**, given valid far trees and the two statements about the regions of dangerous
views. The solid is here `cap (64 / 81) (22 / 81) edgesM18`, that is, the solid moved so that the corner is the origin, and scaled. -/
theorem fits_trivial (hF : FarTablesValid (1 / 200)) (hA : ArcFitHolds) (hC : CapFitHolds) :
    ∀ Ri ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ o : ℝ²,
      (∀ i, o + sh Ri (cap (64 / 81) (22 / 81) edgesM18 i) ∈ convexHull ℝ (Set.range fun j => sh Ro (cap (64 / 81) (22 / 81) edgesM18 j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (edgesM18 i) = sh Ro (edgesM18 (π i)) := by
  intro Ri hRi Ro hRo o h
  let a : ℝ³ := !₂[-9 / 32, -9 / 32, -9 / 32]
  have e : ∀ i, septopertM18Pulled 0 (![6, 0, 1, 2, 3, 4, 5] i) = a + (27 / 32 : ℝ) • cap (64 / 81) (22 / 81) edgesM18 i := septopertM18_eq
  have hs : ∀ j : Fin 7, ∃ i : Fin 7, ![(6 : Fin 7), 0, 1, 2, 3, 4, 5] i = j := by decide
  have hS : ShadowFits (septopertM18Pulled 0) Ri ((27 / 32 : ℝ) • o + sh Ro a - sh Ri a) Ro := by
    intro j
    obtain ⟨i, rfl⟩ := hs j
    let L : ℝ² →ᵃ[ℝ] ℝ² := (27 / 32 : ℝ) • AffineMap.id ℝ ℝ² + AffineMap.const ℝ ℝ² (sh Ro a)
    have hL : ∀ y, L y = (27 / 32 : ℝ) • y + sh Ro a := fun y => rfl
    have h1 : L (o + sh Ri (cap (64 / 81) (22 / 81) edgesM18 i)) ∈
        L '' convexHull ℝ (Set.range fun j => sh Ro (cap (64 / 81) (22 / 81) edgesM18 j)) := Set.mem_image_of_mem _ (h i)
    rw [AffineMap.image_convexHull, hL] at h1
    have h2 : (27 / 32 : ℝ) • o + sh Ro a - sh Ri a + proj_xy (Ri.toEuclideanLin (septopertM18Pulled 0 (![6, 0, 1, 2, 3, 4, 5] i))) =
        (27 / 32 : ℝ) • (o + sh Ri (cap (64 / 81) (22 / 81) edgesM18 i)) + sh Ro a := by
      change _ + sh Ri _ = _
      rw [e, _root_.ArcCap.sh_add_right, _root_.ArcCap.sh_smul_right]
      module
    rw [h2]
    refine convexHull_mono ?_ h1
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨![6, 0, 1, 2, 3, 4, 5] k, ?_⟩
    change sh Ro _ = _
    rw [e, _root_.ArcCap.sh_add_right, _root_.ArcCap.sh_smul_right, hL, add_comm]
  obtain ⟨g, hg, hn⟩ := nearTrivial_zero hF hA hC (OnlyLocalM18.fitsWithin_of_shadowFits hRi hRo hS)
  have hE : Ri = screenSign g.det * Ro * g := by
    rw [← sub_eq_zero]
    refine Matrix.ext_of_mulVec_single fun j => ?_
    have h1 := hn (Pi.single j 1)
    rw [zero_mul] at h1
    rw [Matrix.zero_mulVec]
    exact dotProduct_self_eq_zero.mp (le_antisymm h1 (by simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  obtain ⟨π, hπ⟩ := symmetry_edges hg
  refine ⟨π, fun i => ?_⟩
  rw [hE, Matrix.mul_assoc, ← hπ]
  refine (proj_diag _ _ _).trans ?_
  rw [tel_mul]
  rfl

/-- **Symmetric solids near the SeptopertM18 with angles of at least 90 degrees at the corner are Noperts**, given valid far trees and the two
statements about the regions of dangerous views. -/
theorem not_isRupert_near_m18_of_tables (hF : FarTablesValid (1 / 200)) (hA : ArcFitHolds) (hC : CapFitHolds) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x z g s : ℝ) (a : ℝ³) (p : Fin 3 → ℝ³), |x - 64 / 81| < ε → |z - 22 / 81| < ε → |g| < ε → g ≤ 0 → 0 < s →
      Sym g p → (∀ i, ‖p i - edgesM18 i‖ < ε) → ¬ IsRupert (Finset.univ.image fun i => a + s • cap x z p i) :=
  not_isRupert_near_m18 (fits_trivial hF hA hC) M18Rigid.rigidAt_m18

end MinimalityExtra.M18Near
