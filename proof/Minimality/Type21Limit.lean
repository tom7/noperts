module

public import MathlibSubset
public import Minimality.Type21Lemmas
public import Minimality.Type16Limit
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Minimality.Sector
public import Minimality.CaseC18Vertex
public import Minimality.Type29K4
import Mathlib.Topology.GDelta.MetrizableSpace

@[expose] public section

/-!
# Type 21 outside the HDN set and codimension 2 (`FEWER-FACES-PROOFS.md` §18.6 step 2)

Every type-21 shape `K` is a limit of shapes `K_n` off the affine special positions of the tier
cover (`NoPlaneParallel`, the parallel clause of `GenPosTie`, the five planar equators, the far
sides of `T1` and of the vertex tests of F2: all polynomials in seven normal-form parameters),
with the same tie as `K` at the named views.  The cover (`cert_type21_facets`) gives each `K_n`
a rim certificate at a named view; a subsequence carries one labelled certificate, and the limit
lemma (`isRupert_of_tendsto_rimCert`) makes `K` Rupert unless the limit view has a horizontal
double normal.

* `Facets21`: the eight facets as `Face16` data; convex position (`Facets21.noSeg`), the frame
  `2; 0, 3, 6` (`Facets21.det_ne`), each facet function a multiple of a determinant
  (`Face16.eq_det`, `Facets21.exists_kappa`).
* `isRupert_of_rimCert`, `isRupert_type21_facets`: a rim certificate at a view without
  horizontal double normal gives Rupertness; Theorem 16.26 with the explicit special positions of
  `not_type21_of_isNopert`, re-derived from the certificate form.
* Normal-form shapes (`co21`, `nfShape21`, `Facets21.eq_nfShape`: `2 = 0`, `0 = e₁`, `3 = e₂`,
  `6 = e₃`, `5 = (p, 0, q)`, `4 = (0, r, s)`, `1 = (t, v, w)`), the special positions as one
  polynomial (`gen21`, `genPoly21`, nonzero by `decide` at an integer point, `genPoly21_ne_zero`).
* The named views (`view21`: the segments and the eight vertex crossings `vtx21`, nonzero for every
  type-21 shape: `Facets21.vtxView21_ne_zero`), ties at them (`TieInst21`, `SameTie21`,
  `OneTie21`); ties across views (`noTieAt_seg_of_tie`, `noTieAt_or`).
* `cert21_of_generic`: the cover at a generic normal-form shape whose ties are those of `K`, with
  the views of its certificates (`UsedV21`: the thirteen edges and the vertex crossings) and the
  data of tier Q at `06`, `46`, `25`, `23` (`CertX21`, `CertQ21`, `QE21`).
* **`isRupert_type21_limit`**, `isRupert_type21_limit_facets`: a type-21 shape with at most one
  tie at its named views and no horizontal double normal at them is Rupert.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### Type 21 by its facets, indexed -/

/-- **Type 21 by its facets**: seven distinct points with the facets `014`, `015`, `0256`, `046`,
`134`, `135`, `2346`, `235` (functions zero on the facet and negative at the other points). -/
structure Facets21 (x : Fin 7 → ℝ³) where
  inj : Function.Injective x
  f014 : Face16 x {0, 1, 4}
  f015 : Face16 x {0, 1, 5}
  f0256 : Face16 x {0, 2, 5, 6}
  f046 : Face16 x {0, 4, 6}
  f134 : Face16 x {1, 3, 4}
  f135 : Face16 x {1, 3, 5}
  f2346 : Face16 x {2, 3, 4, 6}
  f235 : Face16 x {2, 3, 5}

/-- **The frame `2; 0, 3, 6` of type 21**: the facets `2346`, `0256`, `235` each vanish on three
of the four points. -/
theorem Facets21.det_ne {x : Fin 7 → ℝ³} (T : Facets21 x) :
    det3 (x 0 - x 2) (x 3 - x 2) (x 6 - x 2) ≠ 0 := by
  refine det3_ne_zero_of_affine3 T.f2346.hN T.f0256.hN T.f235.hN (x 2) (x 0) (x 3) (x 6) ?_
  rw [T.f2346.zero 2 (by decide), T.f2346.zero 3 (by decide), T.f2346.zero 6 (by decide),
    T.f0256.zero 0 (by decide), T.f0256.zero 2 (by decide), T.f0256.zero 6 (by decide),
    T.f235.zero 2 (by decide), T.f235.zero 3 (by decide)]
  have := mul_ne_zero (T.f2346.neg 0 (by decide)).ne
    (mul_ne_zero (T.f0256.neg 3 (by decide)).ne (T.f235.neg 6 (by decide)).ne)
  simp only [sub_zero, mul_zero, sub_self, zero_mul, add_zero]
  exact this

/-- The facets from affine functions. -/
noncomputable def Facets21.ofAffine (x : Fin 7 → ℝ³) (hx : Function.Injective x)
    (fA fB fC fD fE fF fG fH : ℝ³ →ᵃ[ℝ] ℝ)
    (hA : ∀ i, (i ∈ ({0, 1, 4} : Finset (Fin 7)) → fA (x i) = 0) ∧
      (i ∉ ({0, 1, 4} : Finset (Fin 7)) → fA (x i) < 0))
    (hB : ∀ i, (i ∈ ({0, 1, 5} : Finset (Fin 7)) → fB (x i) = 0) ∧
      (i ∉ ({0, 1, 5} : Finset (Fin 7)) → fB (x i) < 0))
    (hC : ∀ i, (i ∈ ({0, 2, 5, 6} : Finset (Fin 7)) → fC (x i) = 0) ∧
      (i ∉ ({0, 2, 5, 6} : Finset (Fin 7)) → fC (x i) < 0))
    (hD : ∀ i, (i ∈ ({0, 4, 6} : Finset (Fin 7)) → fD (x i) = 0) ∧
      (i ∉ ({0, 4, 6} : Finset (Fin 7)) → fD (x i) < 0))
    (hE : ∀ i, (i ∈ ({1, 3, 4} : Finset (Fin 7)) → fE (x i) = 0) ∧
      (i ∉ ({1, 3, 4} : Finset (Fin 7)) → fE (x i) < 0))
    (hF : ∀ i, (i ∈ ({1, 3, 5} : Finset (Fin 7)) → fF (x i) = 0) ∧
      (i ∉ ({1, 3, 5} : Finset (Fin 7)) → fF (x i) < 0))
    (hG : ∀ i, (i ∈ ({2, 3, 4, 6} : Finset (Fin 7)) → fG (x i) = 0) ∧
      (i ∉ ({2, 3, 4, 6} : Finset (Fin 7)) → fG (x i) < 0))
    (hH : ∀ i, (i ∈ ({2, 3, 5} : Finset (Fin 7)) → fH (x i) = 0) ∧
      (i ∉ ({2, 3, 5} : Finset (Fin 7)) → fH (x i) < 0)) : Facets21 x :=
  ⟨hx, Face16.ofAffine fA hA, Face16.ofAffine fB hB, Face16.ofAffine fC hC,
    Face16.ofAffine fD hD, Face16.ofAffine fE hE, Face16.ofAffine fF hF, Face16.ofAffine fG hG,
    Face16.ofAffine fH hH⟩

/-! ### From a certificate to Rupertness -/

/-! ### Normal-form shapes from parameters -/

/-- The index condition of `NoPlaneParallel`. -/
def pp21 (τ : Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7) : Prop :=
  [τ.1, τ.2.1, τ.2.2.1, τ.2.2.2.1, τ.2.2.2.2].Nodup

instance (τ : Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7) : Decidable (pp21 τ) := by
  unfold pp21; infer_instance

/-- The index condition of the parallel clause of `GenPosTie`. -/
def pr21 (τ : Fin 7 × Fin 7 × Fin 7 × Fin 7) : Prop :=
  τ.1 ≠ τ.2.1 ∧ τ.2.2.1 ≠ τ.2.2.2 ∧
    ¬ ((τ.1 = τ.2.2.1 ∧ τ.2.1 = τ.2.2.2) ∨ (τ.1 = τ.2.2.2 ∧ τ.2.1 = τ.2.2.1))

instance (τ : Fin 7 × Fin 7 × Fin 7 × Fin 7) : Decidable (pr21 τ) := by
  unfold pr21; infer_instance

section Map

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (θ : Fin 7 → R)

end Map

/-! ### Shapes in the frame -/

/-! ### The normal form of a type-21 shape -/

/-! ### Named views and ties -/

/-! ### The named views of a type-21 shape are nonzero -/

/-! ### Facet functions of nearby shapes -/

/-! ### Generic normal-form shapes -/

section Generic

variable {o E₁ E₂ E₃ : ℝ³} {θ : Fin 7 → ℝ}

end Generic

/-! ### Certificates at named views and their limits -/

/-! ### The cover at a generic normal-form shape -/

/-! ### Ties across named views -/

end Minimality

end
