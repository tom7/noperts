module

public import ProofOfMinimalityExtra.Basics
public import ProofOfMinimalityExtra.FreeViews
public import ProofOfMinimalityExtra.Metrics
public import ProofOfMinimalityExtra.Combinatorics
public import ProofOfMinimalityExtra.Outlines
public import ProofOfMinimalityExtra.Faces
public import ProofOfMinimalityExtra.Passages
public import ProofOfMinimalityExtra.Sections
public import ProofOfMinimalityExtra.Solids
public import ProofOfMinimalityExtra.Noperts
public import ProofOfMinimalityExtra.Septopert
public import ProofOfMinimalityExtra.SevenVertices
public import ProofOfMinimalityExtra.TricappedTetrahedra
public import ProofOfMinimalityExtra.PentagonalBipyramid
public import ProofOfMinimalityExtra.CappedOctahedron
public import MinimalityExtra.NoUnimodal
public import MinimalityExtra.Sanity
public import MinimalityExtra.MetricUniform
public import MinimalityExtra.TetraViews
public import MinimalityExtra.Chirotope
public import MinimalityExtra.MetricFreedom
public import MinimalityExtra.ArrangementVertex
public import MinimalityExtra.Box
public import MinimalityExtra.DepthSeparated
public import MinimalityExtra.MetricIdentities
public import MinimalityExtra.Merge
public import MinimalityExtra.RupertNearFewPoints
public import MinimalityExtra.TestPairs
public import MinimalityExtra.LemmaAQ
public import MinimalityExtra.MetricSpin
public import MinimalityExtra.EdgePlane
public import MinimalityExtra.Sandwich
public import MinimalityExtra.TwoPeakRim
public import MinimalityExtra.Opposite
public import MinimalityExtra.WallViewEG
public import MinimalityExtra.FacePairRigid
public import MinimalityExtra.PatchEdge
public import MinimalityExtra.BoxShadow
public import MinimalityExtra.FlatMetrics
public import MinimalityExtra.CornerWedge
public import MinimalityExtra.TorqueForms
public import MinimalityExtra.TwoDisjointFaces
public import MinimalityExtra.VertexOverBoundary
public import MinimalityExtra.FaceCircleSkeleton
public import MinimalityExtra.FaceNormal
public import MinimalityExtra.NoUnimodalOpen
public import MinimalityExtra.SeptLimit
public import MinimalityExtra.PictureSymmetric
public import MinimalityExtra.LimitRows
public import MinimalityExtra.QuadEdge
public import MinimalityExtra.GramExtension
public import MinimalityExtra.TricappedWithOneDeterminantExamples
public import MinimalityExtra.BipyramidWithAPositivePolynomialExamples
public import MinimalityExtra.BipyramidWithOutlinesAndAShortEdgeExamples
public import MinimalityExtra.OneWrongSignSeparatedViewExamples
public import MinimalityExtra.PiercingSumOne.Examples
public import MinimalityExtra.NearSide.Examples

/-!
# The definitions of `MinimalityExtra.lean` agree with the project's

* `MinimalityExtra.det3`, `cross`, `TiltCert`, `IsCyclicUnimodal` agree with the
  `Minimality` ones, so `HasFirstOrderPassage V` implies `IsRupert V`.
* `unimodalViewIsRupert`: `HasUnimodalView x → IsRupert`, by `Minimality.isRupert_of_tilted_unimodal`
  with no tilt; `coplanarSilhouetteIsRupert` (Theorem 5), `triangleShadowIsRupert`, `FreeAt.isRupert`.

The theorems and the checks are in the files of `ProofOfMinimalityExtra/`, one for each subject.
-/
