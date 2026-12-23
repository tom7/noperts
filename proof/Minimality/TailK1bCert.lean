module

public import MathlibSubset
public import Minimality.SeamT1Neg
public import Minimality.TailK2Close
public import Minimality.TailK2Facts

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Minimality.TailK1bCert

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailK2Facts
  Minimality.TailK2Close Minimality.TailFlipFacet
  Minimality.RowC01234N Minimality.Frame Minimality.H21 Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.CoverOB1 Minimality.TailWire Minimality.MidAssembly Minimality.T24.TailCerts

/-! K1b certificate (REPORT445 sec 5).  Frame `x1 = 0, x0 = e0, x2 = e1, x6 = e2`,
`x3 = (p,q,r)`, `x4 = (a,b,c)`, `x5 = (d,e,f)`, `W = q + r - 1`. -/

structure Pt where
  p : ℝ
  q : ℝ
  r : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

namespace Pt
variable (P : Pt)

def W : ℝ := P.q + P.r - 1
def sg4 : ℝ := P.a + P.b + P.c - 1
def n0 : ℝ := P.b * P.f - P.c * P.e
def n1 : ℝ := P.c * (P.d - 1) - (P.a - 1) * P.f
def n2 : ℝ := P.b * (1 - P.d) - P.e * (1 - P.a)

end Pt

end Minimality.TailK1bCert
