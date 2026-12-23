module

public import MathlibSubset

/-!
# A202 needle: the pure-real setting (YY = 1 normalisation)

Astra's frame (A202 1a): Y.Y = 1, F = (X + fY)/l, P = Z - X.  The free reals are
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
def s : ℝ := 1 + P.r / P.l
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
/-- Σ of (13). -/
noncomputable def Sig : ℝ :=
  if P.z ≤ 1 / 2 then (1 - P.th + 2 * P.th * P.z) ^ 2 / 4 else P.z ^ 2
/-- Wall18's λ. -/
def lam18 : ℝ := (P.b * P.n + P.e * (1 - P.h)) / (P.c * (1 - P.h) - P.a * P.n)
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

/-- The scalar inputs and metric inputs of A202 1a (with the DG row and tau < 1+f). -/
structure Hyp (P : Par) : Prop where
  hh0 : 0 < P.h
  hhk : P.h < P.k
  hk1 : P.k < 1
  hl0 : 0 < P.l
  hg1 : 1 < P.g
  hf0 : 0 < P.f
  hr0 : 0 < P.r
  hr1 : P.r < 1
  hd0 : 0 < P.d
  hδ0 : 0 < P.δ
  hqJ : P.r * P.f < P.q * P.J
  hca : P.c < P.a
  hb0 : 0 < P.b
  hba : P.b < P.a
  ht1 : P.t < 1
  hden : 0 < P.c * (1 - P.h) - P.a * P.n
  psd : ∀ u : Fin 3 → ℝ, 0 ≤ P.gram u u
  hN0 : 0 < P.N
  hQZ : P.r * P.x + P.J ≤ P.w
  hwx : P.w ≤ P.x
  haZ : P.a * P.gram P.Zv P.Yv ≤ P.b
  hOYP : 0 ≤ P.gram (P.Ov - P.Yv) P.Pv
  hOAP : 0 ≤ P.gram (P.Ov - P.Av) P.Pv
  hYQP : P.gram (P.Yv - P.Qv) P.Pv ≤ 0
  hXQ : P.gram (P.Xv - P.Qv) (P.Yv - P.Qv) ≤ 0
  hZV : P.gram P.Zv P.Vv ≤ 0
  hXV : P.a * P.h * (- P.gram P.Xv P.Vv) ≤ (1 - P.gram P.Ov P.Yv) * (P.b - P.a * P.nu)
  hAZOA : 0 ≤ P.gram (P.Av - P.Zv) (P.k • P.Ov - P.h • P.Av)
  hAXAZ : P.gram (P.Av - P.Xv) (P.Av - P.Zv) ≤ 0
  hnuneg : P.nu ≤ 0 → P.gram P.Av P.Xv ≤ 0
  hnupos : 0 ≤ P.nu → 0 ≤ P.gram P.Av (P.nu • P.Yv - P.Xv)
  hτ : P.tau < 1 + P.f
  hDG : P.S * P.tau * P.M ≤ (P.L - P.M) * (1 + P.f - P.tau)
  hW18 : P.gram (P.Ov - P.Zv) (P.Xv + P.lam18 • P.Yv) ≤ 0

end
end Par
end G10
