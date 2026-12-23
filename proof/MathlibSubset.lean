module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The part of Mathlib that most of the project uses

Every module pays about 0.4 ms for each Mathlib module it loads, so this list holds what many modules need.  A file that needs
more imports it itself, with a plain `import` if only its proofs use it: then its importers do not load it.
-/
