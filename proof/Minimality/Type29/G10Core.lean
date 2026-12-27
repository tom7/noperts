module

public import MathlibSubset

/-!
# The `g < 10` needle: the pure-real setting (YY = 1 normalisation)

The frame: Y.Y = 1, F = (X + fY)/l, P = Z - X.  The free reals are
`h k l g f r J δ` (letters) and the Gram entries `N M L x w` of (F, P, Y):
N = F.F, M = F.P, L = P.P, x = F.Y, w = P.Y.  Coordinates of the points in (F, P, Y):
X = (l,0,-f), Z = (l,1,-f), A = (-q,k,-f), O = (-h,h,1-δ), Q = (l+r,0,J-f), Y = (0,0,1);
letters a = hS/l, b = 1-δ-hf/l, c = g-1+k, e = g f, s = 1 + r/l... (s-1 = r/l), t = J + r f/l.
-/

@[expose] public section

set_option autoImplicit false

namespace G10

/-- The free reals. -/
structure Par where
  h : ℝ
  k : ℝ
  l : ℝ
  g : ℝ
  f : ℝ
  r : ℝ
  J : ℝ
  δ : ℝ
  N : ℝ
  M : ℝ
  L : ℝ
  x : ℝ
  w : ℝ

namespace Par
noncomputable section
variable (P : Par)

/-- Gram form of two vectors given by coordinates in the frame (F, P, Y). -/
def gram (P : Par) (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 * P.N + (u 0 * v 1 + v 0 * u 1) * P.M + u 1 * v 1 * P.L
    + (u 0 * v 2 + v 0 * u 2) * P.x + (u 1 * v 2 + v 1 * u 2) * P.w + u 2 * v 2

def n : ℝ := 1 - P.k
def m : ℝ := P.g * P.l
def q : ℝ := P.m - P.l
def d : ℝ := P.k - P.m
def D : ℝ := P.d + P.l
def S : ℝ := 1 + P.l
def z : ℝ := 1 / P.g
def th : ℝ := P.m / P.k
def a : ℝ := P.h * P.S / P.l
def b : ℝ := 1 - P.δ - P.h * P.f / P.l
def c : ℝ := P.g - 1 + P.k
def e : ℝ := P.g * P.f
def t : ℝ := P.J + P.r * P.f / P.l
def B0 : ℝ := 1 - P.δ + P.f
def H0 : ℝ := 1 - P.δ + P.h * P.f
def K0 : ℝ := P.k * (1 - P.δ) + P.h * P.f
def tau : ℝ := P.δ / P.h
def nu : ℝ := P.l * P.x - P.f
def y : ℝ := P.M / P.N
def j : ℝ := P.N / P.M
def B1 : ℝ := P.j - 1
def zeta : ℝ := P.x / P.w
def eta : ℝ := P.zeta - 1
def alpha : ℝ := P.L / P.M - 1
def v : ℝ := P.B0 * P.w / P.M
def T : ℝ := P.w / P.B0
def p : ℝ := P.w ^ 2 / P.M
def H : ℝ := P.H0 / P.B0
def R : ℝ := P.K0 / (P.k * P.B0)
def G : ℝ := P.m * (1 - P.h) - P.n * (P.h + P.l)
/-- Transverse Gram entries (B = F - xY, U = P - wY). -/
def Np : ℝ := P.N - P.x ^ 2
def Mp : ℝ := P.M - P.x * P.w
def Lp : ℝ := P.L - P.w ^ 2
def Yp : ℝ := P.Mp / P.Np

/-- Vertex vectors (coordinates in F, P, Y). -/
def Xv : Fin 3 → ℝ := ![P.l, 0, -P.f]
def Zv : Fin 3 → ℝ := ![P.l, 1, -P.f]
def Av : Fin 3 → ℝ := ![-P.q, P.k, -P.f]
def Ov : Fin 3 → ℝ := ![-P.h, P.h, 1 - P.δ]
def Qv : Fin 3 → ℝ := ![P.l + P.r, 0, P.J - P.f]
def Yv (_P : Par) : Fin 3 → ℝ := ![0, 0, 1]
def Pv (_P : Par) : Fin 3 → ℝ := ![0, 1, 0]
def Vv : Fin 3 → ℝ := ![-1, 1, P.x - P.w]

/-- The `Y`-coordinates of the vertices `x2`, `x0` and `x6`. -/
def zA : ℝ := P.k * P.w - P.q * P.x - P.f
def zO : ℝ := 1 - P.δ - P.h * P.x + P.h * P.w
def zQ : ℝ := P.nu + P.r * P.x + P.J

/-- The rows of the main side in these numbers (`MainPar.rows`). -/
structure Rows (P : Par) : Prop where
  hh0 : 0 < P.h
  hhk : P.h < P.k
  hh1 : P.h ≤ 1
  hl0 : 0 < P.l
  hg1 : 1 < P.g
  hf0 : 0 < P.f
  hr0 : 0 < P.r
  hr1 : P.r < 1
  hd0 : 0 < P.d
  hδ0 : 0 < P.δ
  hqJ : P.r * P.f < P.q * P.J
  hb0 : 0 < P.b
  ht1 : P.t < 1
  psd : ∀ u : Fin 3 → ℝ, 0 ≤ P.gram u u
  hxN : P.x ^ 2 < P.N
  hQZ : P.r * P.x + P.J ≤ P.w
  hwx : P.w ≤ P.x
  haZ : P.a * P.gram P.Zv P.Yv ≤ P.b
  hOYP : 0 ≤ P.gram (P.Ov - P.Yv) P.Pv
  hOAP : 0 ≤ P.gram (P.Ov - P.Av) P.Pv
  hYQP : P.gram (P.Yv - P.Qv) P.Pv ≤ 0
  hXQ : P.gram (P.Xv - P.Qv) (P.Yv - P.Qv) ≤ 0
  hZV : P.gram P.Zv P.Vv ≤ 0
  hAZOA : 0 ≤ P.gram (P.Av - P.Zv) (P.k • P.Ov - P.h • P.Av)
  hnuneg : P.nu ≤ 0 → P.gram P.Av P.Xv ≤ 0
  hAC : 0 ≤ P.gram P.Av (P.Yv - P.Qv)
  hE01 : (1 - P.t) * P.a ≤ (1 + P.r / P.l) * (P.b + P.h)
  hXV : P.a * P.h * (- P.gram P.Xv P.Vv) ≤ (1 - P.gram P.Ov P.Yv) * (P.b - P.a * P.nu)
  hDG' : P.tau < 1 + P.f → P.S * P.tau * P.M ≤ (P.L - P.M) * (1 + P.f - P.tau)

/-- The rows and walls of the main side for `k < 1` (`MainPar.hyp`). -/
structure Hyp (P : Par) : Prop extends Rows P where
  hk1 : P.k < 1
  hca : P.c < P.a
  hba : P.b < P.a
  hden : 0 ≤ P.c * (1 - P.h) - P.a * P.n
  hAXAZ : P.gram (P.Av - P.Xv) (P.Av - P.Zv) ≤ 0
  hnupos : 0 ≤ P.nu → 0 ≤ P.gram P.Av (P.nu • P.Yv - P.Xv)
  hτ : P.tau < 1 + P.f
  hW18 : P.gram (P.Ov - P.Zv) ((P.c * (1 - P.h) - P.a * P.n) • P.Xv + (P.b * P.n + P.e * (1 - P.h)) • P.Yv) ≤ 0

theorem Rows.hN0 {P : Par} (R : Rows P) : 0 < P.N := (sq_nonneg P.x).trans_lt R.hxN

theorem Hyp.hDG {P : Par} (H : Hyp P) : P.S * P.tau * P.M ≤ (P.L - P.M) * (1 + P.f - P.tau) := H.hDG' H.hτ

/-- The rows and walls of the main side for `1 ≤ k` (`MainPar.hyp1`). -/
structure Hyp1 (P : Par) : Prop extends Rows P where
  hk1 : 1 ≤ P.k
  hν : P.nu < 0
  hF : P.m * P.N ≤ P.k * P.M
  hSZ : P.d < P.r
  hAK : P.a * (P.k - 1) < P.k * (1 - P.h)
  hFar : P.k * (1 - P.d * (1 - P.δ)) ≤ P.h * (1 + P.d * P.f)

/-- Writes the inequalities between the parameters as polynomials. -/
macro "par_simp" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [gram, n, m, q, Par.d, S, nu, Np, Mp, Lp, zA, zO, zQ, Xv, Zv, Av, Ov, Qv, Yv, Pv, Vv,
  Matrix.cons_val, Fin.isValue, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] $[$l]?)

end
end Par
end G10
