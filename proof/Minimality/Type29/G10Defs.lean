module

public import Minimality.Type29.G10Core

@[expose] public section

set_option autoImplicit false

namespace G10
namespace Par
noncomputable section
variable (P : Par)

def C_ : ℝ := P.k * P.S / P.D
def A0_ : ℝ := (1 - P.d) / (P.m * P.j + P.n)
def A1_ : ℝ := P.h * P.S / (P.v * P.H)
def u_ : ℝ := P.eta / P.B1
def K_ : ℝ := P.S + (P.h + P.l) * P.B1

end
end Par
end G10

namespace G10
namespace Par
noncomputable section
variable (P : Par)

def t0 : ℝ := (49 / 100) / (1 - 49 / 100 * P.x)

/-- The seven values of the first inner coordinate (order O, x1, A, Z, X, Y, Q). -/
def Ivec : Fin 7 → ℝ :=
  ![P.h * (P.Yp - 1) + P.t0 * (1 - P.δ + P.h * (P.w - P.x)),
    0,
    P.k * P.Yp - P.q + P.t0 * (P.k * P.w - P.q * P.x - P.f),
    P.Yp + P.l + P.t0 * (P.w + P.nu),
    P.l + P.t0 * P.nu,
    P.t0,
    P.l + P.r + P.t0 * ((P.l + P.r) * P.x + P.J - P.f)]

/-- Lower bound for the outer altitude (A202 (29)). -/
def rhoLo : ℝ := (1 - P.nu) * Real.sqrt (1 - P.p)

end
end Par
end G10
