module

public import MathlibSubset
public import Minimality.TailK1Facts
public import Minimality.TailK1bCert
public import Minimality.TailSplit

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Minimality.TailK1bClosed

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailK2Facts
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailFlipFacet
  Minimality.RowC01234N Minimality.Frame Minimality.H21 Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.CoverOB1 Minimality.TailWire Minimality.MidAssembly Minimality.T24.TailCerts
  Minimality.TailK1bCert Minimality.TailK1Facts

/-! ### Pure part: frame data with `x3 = x0 + s (x4 - x0) + t (x5 - x0)` built in -/

def mkP (s t a b c d e f : ℝ) : Pt :=
  ⟨1 + s * (a - 1) + t * (d - 1), s * b + t * e, s * c + t * f, a, b, c, d, e, f⟩

def gd (P : Pt) : ℝ := -(P.a - 1) * (P.q - 1) + P.b * (P.r + P.p) - P.c * (P.q - 1)
def d0P (P : Pt) : ℝ := P.p + P.W
def d4P (P : Pt) : ℝ := P.a * P.W - P.p * (P.b + P.c - 1)
def d5P (P : Pt) : ℝ := P.d * P.W - P.p * (P.e + P.f - 1)
def lamP (P : Pt) : ℝ := d0P P - d4P P
def a2P (P : Pt) : ℝ := P.n1 - P.n0
def a6P (P : Pt) : ℝ := P.n2 - P.n0
def LamDP (P : Pt) : ℝ := P.q * a2P P + (1 - P.q) * a6P P
def CcP (P : Pt) : ℝ := P.p * (P.c - 1) + P.a * (1 - P.r)

macro "idt" : tactic => `(tactic| (simp only [mkP, gd, d0P, d4P, d5P, lamP, a2P, a6P, LamDP, CcP,
  Pt.W, Pt.sg4, Pt.D, Pt.Dl, Pt.Gam, Pt.mk4, Pt.n0, Pt.n1, Pt.n2, Pt.rho42, Pt.v0, Pt.v1, Pt.v2,
  Pt.mv2, Pt.CB, Pt.CA] <;> ring))

section ids
variable {s t a b c d e f : ℝ}
local notation "Q" => mkP s t a b c d e f

structure K1bFree (s t a b c d e f : ℝ) : Prop where
  hs : 0 < s
  ht : 0 < t
  hp : 0 < (mkP s t a b c d e f).p
  hb : 0 < (mkP s t a b c d e f).b
  hc : 0 < (mkP s t a b c d e f).c
  hf : 0 < (mkP s t a b c d e f).f
  hr0 : 0 < (mkP s t a b c d e f).r
  hq1 : 1 < (mkP s t a b c d e f).q
  hr1 : (mkP s t a b c d e f).r < 1
  hsg : 0 < (mkP s t a b c d e f).sg4
  hd4 : 0 < d4P (mkP s t a b c d e f)
  hd5 : 0 < d5P (mkP s t a b c d e f)
  hg : gd (mkP s t a b c d e f) < 0
  ha1 : 0 < -(mkP s t a b c d e f).n0
  ha2 : 0 < a2P (mkP s t a b c d e f)
  hLamD : 0 ≤ LamDP (mkP s t a b c d e f)
  hC : 0 < CcP (mkP s t a b c d e f)
  hpa : (mkP s t a b c d e f).a < (mkP s t a b c d e f).p
  hale : (mkP s t a b c d e f).a ≤ 1

variable (H : K1bFree s t a b c d e f)
include H

end ids

/-! ### The six-term contradiction with `a <= 1` -/

/-! ### Wiring: all named literals derived -/

/-! ### Satisfiability: the frame hypotheses at the exact K1b witness R1_2 (REPORT452 sec 4) -/

end Minimality.TailK1bClosed
