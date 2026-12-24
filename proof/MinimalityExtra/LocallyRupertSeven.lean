module

public import MinimalityExtra
public import MinimalityExtra.LocallyRupert
public import Minimality
public meta import MinimalityExtra.Replay
import all Minimality
import all Minimality.Basic
import all Minimality.CaseC18E
import all Minimality.CaseC18Fo
import all Minimality.Cases
import all Minimality.Chords
import all Minimality.Crossing
import all Minimality.DepthSeparated
import all Minimality.EdgeChord
import all Minimality.FaceFive
import all Minimality.FirstOrder
import all Minimality.Forces
import all Minimality.LexCellBase
import all Minimality.ParallelFacets
import all Minimality.ParallelFar
import all Minimality.ParallelFarMid
import all Minimality.ParallelFarNM
import all Minimality.ParallelOr
import all Minimality.Pyramid
import all Minimality.RightPrism
import all Minimality.RightSlide
import all Minimality.SignSAT.ClassDec
import all Minimality.SignSAT.Core
import all Minimality.SignSAT.CoreK
import all Minimality.SignSAT.Rule2
import all Minimality.SignSAT.SplitDec
import all Minimality.SignSAT.SSplit
import all Minimality.SignSAT.TDec
import all Minimality.SignSAT.TRule
import all Minimality.SilS0XB
import all Minimality.SixClass
import all Minimality.SlideDS
import all Minimality.SpecialFrame
import all Minimality.SpecialTriple
import all Minimality.SpecialTypes
import all Minimality.SpecialValue
import all Minimality.SplitLeaf
import all Minimality.SplitRows
import all Minimality.TieFrame
import all Minimality.TieRight
import all Minimality.TieRobust
import all Minimality.Tilt
import all Minimality.TriBridge
import all Minimality.TriFacesChord
import all Minimality.TriFacetsChord
import all Minimality.TripleTie
import all Minimality.TripleTieObtuse
import all Minimality.TriShadow
import all Minimality.TriShadow2Chord
import all Minimality.TriShadow2Mid
import all Minimality.TriShadowChord
import all Minimality.TriShadowMid
import all Minimality.TriShadowMidP
import all Minimality.TriShadowNM
import all Minimality.TriTie
import all Minimality.Type02SAT.Main
import all Minimality.Type02SAT.Rect
import all Minimality.Type02X
import all Minimality.Type05
import all Minimality.Type08Rd
import all Minimality.Type08SAT.ChkEIGHT
import all Minimality.Type08SAT.Core08
import all Minimality.Type08SAT.LinkEIGHT
import all Minimality.Type08SAT.Main08
import all Minimality.Type08SAT.Prism08
import all Minimality.Type08S.C2K20B
import all Minimality.Type08S.C2K20C
import all Minimality.Type08S.C2K20D
import all Minimality.Type09SAT.Main
import all Minimality.Type10
import all Minimality.Type10Prism
import all Minimality.Type10RightPrism
import all Minimality.Type12
import all Minimality.Type13
import all Minimality.Type16SAT.ChkONEH
import all Minimality.Type16SAT.Cls16
import all Minimality.Type16SAT.LinkONEH
import all Minimality.Type16SAT.Main16
import all Minimality.Type16SAT.PLSlide16
import all Minimality.Type16SAT.ResA16
import all Minimality.Type16SAT.ResW16
import all Minimality.Type17
import all Minimality.Type18SAT.Main
import all Minimality.Type18SAT.Tower
import all Minimality.Type19
import all Minimality.Type20SAT.Main
import all Minimality.Type21SAT.Final
import all Minimality.Type21SAT.Lex2
import all Minimality.Type21SAT.LexSound
import all Minimality.Type21SAT.Main
import all Minimality.Type21SAT.Mir
import all Minimality.Type21SAT.Top
import all Minimality.Type21SAT.TopB
import all Minimality.Type21SAT.TopT
import all Minimality.Type22
import all Minimality.Type23
import all Minimality.Type25
import all Minimality.Type26
import all Minimality.Type27
import all Minimality.Type28
import all Minimality.Type29SAT.Mir
import all Minimality.UnimodalCert
import all Nopert
import all Pipeline.Similarity

/-!
# Non-simplicial solids with seven vertices are locally Rupert, types 24 and 29 excepted

`type24_or_type29_of_not_isRupert` (`Minimality.lean`) shows that a solid with at most seven vertices
and a non-triangular face is Rupert or of type 24 or 29. All passages in its proof come from
strictly inward first-order motions. Apart from that, the proof uses of `IsRupert` only that it depends
on the hull alone and is invariant under rotations, translations and scalings. `HasInwardMotion` has
the same properties (first section), so the proof also shows that the solid has an inward motion
or is of type 24 or 29. `replay_theorem` (`MinimalityExtra/Replay.lean`) makes that copy of the proof.

The modules imported with `import all` are those that contain a proof to be copied.
-/

@[expose] public section

namespace Minimality

open scoped Matrix Pointwise

/-! ### The properties of `IsRupert` that the proof uses, for `HasInwardMotion` -/

/-- The counterpart of `HasInwardMotion.isRupert`. -/
theorem HasInwardMotion.self {V : Finset ℝ³} (h : HasInwardMotion V) : HasInwardMotion V := h

/-- Having an inward motion depends only on the hull. -/
theorem hasInwardMotion_of_convexHull_eq {V W : Finset ℝ³}
    (h : convexHull ℝ (V : Set ℝ³) = convexHull ℝ (W : Set ℝ³)) (hV : HasInwardMotion V) :
    HasInwardMotion W :=
  (hasInwardMotion_congr_hull h).1 hV

/-- Having an inward motion passes to a rotated copy. -/
theorem hasInwardMotion_image_rotation (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (V : Finset ℝ³) (h : HasInwardMotion V) :
    HasInwardMotion (V.image Q.toEuclideanLin) := by
  have hQt : Qᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    have := (Matrix.mem_specialOrthogonalGroup_iff).mp hQ
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    exact ⟨by simpa using (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp this.1,
      by simpa using this.2⟩
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hQ.1
  refine hasInwardMotion_of_hasInwardMotion_image_rotation Qᵀ hQt _ ?_
  have hid : (Qᵀ.toEuclideanLin ∘ Q.toEuclideanLin : ℝ³ → ℝ³) = id := by
    funext p
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hQtQ]
  rwa [Finset.image_image, hid, Finset.image_id]

/-- Having an inward motion passes to a translate. -/
theorem hasInwardMotion_image_add (c : ℝ³) (V : Finset ℝ³) (h : HasInwardMotion V) :
    HasInwardMotion (V.image fun x => c + x) := by
  refine hasInwardMotion_of_hasInwardMotion_image_add (-c) _ ?_
  have hid : ((-c + ·) ∘ (c + ·) : ℝ³ → ℝ³) = id := by
    funext p
    simp
  rwa [Finset.image_image, hid, Finset.image_id]

/-- Having an inward motion passes to a scaled copy (also with a negative factor): The offset
velocity is scaled too. -/
theorem hasInwardMotion_image_smul (t : ℝ) (ht : t ≠ 0) (V : Finset ℝ³) (h : HasInwardMotion V) :
    HasInwardMotion (V.image fun x => t • x) := by
  obtain ⟨Q, hQ, ω, τ, hfo⟩ := h
  refine ⟨Q, hQ, ω, t • τ, fun y hy => ?_⟩
  obtain ⟨_, hx, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨ε, hε, hin⟩ := hfo _ (Finset.mem_image_of_mem _ hv)
  refine ⟨ε, hε, ?_⟩
  have himg : proj_xy '' convexHull ℝ
      (((V.image fun x => t • x).image Q.toEuclideanLin : Finset ℝ³) : Set ℝ³) =
      t • (proj_xy '' convexHull ℝ ((V.image Q.toEuclideanLin : Finset ℝ³) : Set ℝ³)) := by
    have hset : (((V.image fun x => t • x).image Q.toEuclideanLin : Finset ℝ³) : Set ℝ³) =
        t • ((V.image Q.toEuclideanLin : Finset ℝ³) : Set ℝ³) := by
      simp only [Finset.coe_image, ← Set.image_smul, Set.image_image, map_smul]
    rw [hset, convexHull_smul, ← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => by simp only [proj_xy_smul']
  rw [himg, interior_smul₀ ht]
  refine ⟨_, hin, ?_⟩
  simp only [screenVel, map_smul, proj_xy_add', proj_xy_smul', smul_add, smul_comm t ε]

/-! ### The copy of the proof -/

replay_theorem type24_or_type29_of_not_isRupert as type24_or_type29_replayed where
  IsRupert, HasInwardMotion.isRupert, isRupert_of_convexHull_eq,
  Noperts.Pipeline.isRupert_image_rotation, Noperts.Pipeline.isRupert_image_add,
  Noperts.Pipeline.isRupert_image_smul =>
  HasInwardMotion, HasInwardMotion.self, hasInwardMotion_of_convexHull_eq,
  hasInwardMotion_image_rotation, hasInwardMotion_image_add, hasInwardMotion_image_smul

/-- **A solid with at most 7 vertices, a non-triangular face and no inward motion has type 24
or 29.** This is `type24_or_type29_of_not_isRupert` with `HasInwardMotion` for `IsRupert`. -/
theorem type24_or_type29_of_not_hasInwardMotion (V : Finset ℝ³) (hcard : V.card ≤ 7)
    (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (hV : ¬ HasInwardMotion V)
    (face : Set ℝ³)
    (hface : IsExtreme ℝ (convexHull ℝ (V : Set ℝ³)) face ∧ (affineSpan ℝ face).finDim = 2 ∧
      Convex ℝ face)
    (hne : (face.extremePoints ℝ).ncard ≠ 3) :
    ∃ x : Fin 7 → ℝ³, Function.Injective x ∧ Finset.univ.image x = V ∧
      (RealizesFaces x (sevenTypeFaces 23) ∨ RealizesFaces x (sevenTypeFaces 28)) :=
  type24_or_type29_replayed V hcard hsol hV face hface hne

end Minimality

namespace MinimalityExtra

theorem nonSimplicialSevenVerticesLocallyRupert : NonSimplicialSevenVerticesLocallyRupert := by
  intro vs hcard hint face hface hne h24 h29
  refine isLocallyRupert_of_hasInwardMotion (by_contra fun h => ?_)
  obtain ⟨x, hx, hV, hR | hR⟩ :=
    Minimality.type24_or_type29_of_not_hasInwardMotion vs hcard hint h face hface hne
  · exact h24 ⟨x, hx, hV, hR⟩
  · exact h29 ⟨x, hx, hV, hR⟩

end MinimalityExtra

end
