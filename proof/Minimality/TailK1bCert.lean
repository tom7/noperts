module

public import Minimality.TailK2Facts
public import Minimality.TailK2Wire
public import Minimality.RowC01234N
public import Minimality.TailLamPos
public import Minimality.TailRowsC

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Minimality.TailK1bCert

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailK2Facts
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailK2Wire Minimality.TailFlipFacet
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
def D : ℝ := P.W * (1 - P.a) + P.p * P.b
def Dl : ℝ := P.W * (1 - P.d) + P.p * P.e
def Gam : ℝ := P.p * P.e - P.W * (P.d + P.f - 1)
def mk4 : ℝ := -(P.W * (1 - P.a) + P.p * (P.b + P.c))
def n0 : ℝ := P.b * P.f - P.c * P.e
def n1 : ℝ := P.c * (P.d - 1) - (P.a - 1) * P.f
def n2 : ℝ := P.b * (1 - P.d) - P.e * (1 - P.a)
/-- `rho4 = n046 x n236`. -/
def rho40 : ℝ := P.p * P.sg4
def rho41 : ℝ := P.b * (P.p + P.W)
def rho42 : ℝ := P.W * (P.a + P.c - 1) - P.p * P.b
/-- `v = m x n`, `m = (W, -p, -p)`, `n = (x4 - x0) x (x5 - x0)`. -/
def v0 : ℝ := P.p * (P.n1 - P.n2)
def v1 : ℝ := -(P.p * P.n0 + P.W * P.n2)
def v2 : ℝ := P.W * P.n1 + P.p * P.n0
def mv2 : ℝ := -P.v2
def CQ : ℝ := P.p * P.D * P.W * P.mv2
def CC : ℝ := P.p * P.D * P.Dl * P.rho42
def C2 : ℝ := P.p * P.D * P.f * P.W * P.rho42 * P.mv2
def CM : ℝ := P.p * P.n2 * P.mk4 * P.b * P.Gam
def CA : ℝ :=
  P.W * P.Dl * (P.p * P.sg4 * P.mv2 + P.v0 * P.rho42) - P.e * P.p ^ 2 * P.rho42 * P.mv2
def CB : ℝ := P.c * P.CA - P.D * P.p * P.mv2 * (P.e * P.rho42 + P.W * P.sg4 * P.f)

end Pt

def bg (g00 g11 g22 g01 g02 g12 : ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  bil g00 g11 g22 g01 g02 g12 (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)

theorem tailK1b_identity (P : Pt) (g00 g11 g22 g01 g02 g12 : ℝ) :
    P.CA * bil g00 g11 g22 g01 g02 g12 (P.a - 1) P.b P.c P.p P.W 0 +
    P.CQ * bil g00 g11 g22 g01 g02 g12 (1 - P.d) (-P.e) (-P.f) P.rho40 P.rho41 P.rho42 +
    P.CC * bil g00 g11 g22 g01 g02 g12 1 0 0 P.v0 P.v1 P.v2 +
    P.C2 * (g22 - g12) + P.CB * (-(P.p * g02 + P.W * g12)) +
    P.CM * bil g00 g11 g22 g01 g02 g12 P.p P.W 0 P.p P.W 0 = 0 := by
  -- The certificate only uses the sum W, so normalize with W as a single variable.
  simp only [Pt.CA, Pt.CQ, Pt.CC, Pt.C2, Pt.CB, Pt.CM, Pt.sg4, Pt.D, Pt.Dl, Pt.Gam, Pt.mk4,
    Pt.n0, Pt.n1, Pt.n2, Pt.rho40, Pt.rho41, Pt.rho42, Pt.v0, Pt.v1, Pt.v2, Pt.mv2, bil]
  generalize P.W = W
  ring

/-- The frame data of `x`. -/
noncomputable def ptOf (x : Fin 7 → ℝ³) : Pt :=
  ⟨Yf x 3 0, Yf x 3 1, Yf x 3 2, Yf x 4 0, Yf x 4 1, Yf x 4 2, Yf x 5 0, Yf x 5 1, Yf x 5 2⟩

theorem Lam2_eq {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t) :
    Lam2_244 (Yf x) = (ptOf x).mv2 := by
  simp only [Lam2_244, aD, dD, ptOf, Pt.mv2, Pt.v2, Pt.n0, Pt.n1, Pt.W, Matrix.det_fin_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply,
    H.hY0, H.hY1, H.hY2, H.hY6]
  simp; ring

theorem Lam1_eq {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t) :
    Lam244 (Yf x) = (ptOf x).v1 := by
  simp only [Lam244, aD, dD, ptOf, Pt.v1, Pt.n0, Pt.n2, Pt.W, Matrix.det_fin_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply,
    H.hY0, H.hY1, H.hY2, H.hY6]
  simp; ring

theorem rho244_eq {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t) (i : Fin 3) :
    rho244 (Yf x) i = ![(ptOf x).v0, (ptOf x).v1, (ptOf x).v2] i := by
  fin_cases i <;>
  · simp only [rho244, cr244, ptOf, Pt.v0, Pt.v1, Pt.v2, Pt.n0, Pt.n1, Pt.n2, Pt.W,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2,
      H.hY6, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    ring

end Minimality.TailK1bCert
