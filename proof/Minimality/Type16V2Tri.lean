module
public import Minimality.Type16
public import Minimality.Type08S.C2K3C
public import Minimality.Type08S.P2RFinalJ
public import Minimality.TwoRayCell

@[expose] public section

/-!
# V2: triangle cells at the 11 vertex views of type 16 (affine hypotheses)

Facets `A..H` = indices `0..7` (`fIdx`); the 11 vertex views `(P, Q, w)` (`vtxPQW`).  `FreeTT` is the triangle cell:
for chosen far vertices `a ∈ P`, `b ∈ Q` and edge facets `eP ∋ w, a`, `eQ ∋ w, b`, every other vertex `j` is
* inside: `fQ(j) fP(b) + fP(j) fQ(a) < fQ(a) fP(b)` (off both facets), or
* on P (side point of ray P): `fQ(a) < fQ(j)`, and off `eP`; or on Q: `fP(b) < fP(j)`, off `eQ`.
All data are values of facet functions at the seven points (affine).  `DepthOK`: the depths of `w, a, b` along the
view direction are distinct.
-/

set_option autoImplicit true
set_option linter.unusedVariables false
open scoped RealInnerProductSpace
open Finset Filter

namespace Minimality
namespace V2
open Type08Sp Type08Sp.C2

/-- The vertex sets of the facets `A = 0235, B = 1356, C = 024, D = 036, E = 046, F = 145, G = 146, H = 245`. -/
def fIdx : Fin 8 → Finset (Fin 7) :=
  ![{0, 2, 3, 5}, {1, 3, 5, 6}, {0, 2, 4}, {0, 3, 6}, {0, 4, 6}, {1, 4, 5}, {1, 4, 6}, {2, 4, 5}]

variable {x : Fin 7 → ℝ³}

def _root_.Minimality.Type16.ff (T : Type16 x) : Fin 8 → ℝ³ → ℝ
  | 0 => T.q0235.f | 1 => T.q1356.f | 2 => T.t024.f | 3 => T.t036.f | 4 => T.t046.f | 5 => T.t145.f
  | 6 => T.t146.f | 7 => T.t245.f

def _root_.Minimality.Type16.fN (T : Type16 x) : Fin 8 → ℝ³
  | 0 => T.q0235.N | 1 => T.q1356.N | 2 => T.t024.N | 3 => T.t036.N | 4 => T.t046.N | 5 => T.t145.N
  | 6 => T.t146.N | 7 => T.t245.N

theorem ff_hN (T : Type16 x) (i : Fin 8) : ∀ y z, T.ff i y - T.ff i z = ⟪T.fN i, y - z⟫ := by
  fin_cases i
  · exact T.q0235.hN
  · exact T.q1356.hN
  · exact T.t024.hN
  · exact T.t036.hN
  · exact T.t046.hN
  · exact T.t145.hN
  · exact T.t146.hN
  · exact T.t245.hN

theorem ff_zero (T : Type16 x) (i : Fin 8) (j : Fin 7) (h : j ∈ fIdx i) : T.ff i (x j) = 0 := by
  fin_cases i
  · exact T.q0235.zero j h
  · exact T.q1356.zero j h
  · exact T.t024.zero j h
  · exact T.t036.zero j h
  · exact T.t046.zero j h
  · exact T.t145.zero j h
  · exact T.t146.zero j h
  · exact T.t245.zero j h

theorem ff_neg (T : Type16 x) (i : Fin 8) (j : Fin 7) (h : j ∉ fIdx i) : T.ff i (x j) < 0 := by
  fin_cases i
  · exact T.q0235.neg j h
  · exact T.q1356.neg j h
  · exact T.t024.neg j h
  · exact T.t036.neg j h
  · exact T.t046.neg j h
  · exact T.t145.neg j h
  · exact T.t146.neg j h
  · exact T.t245.neg j h

end V2
end Minimality
