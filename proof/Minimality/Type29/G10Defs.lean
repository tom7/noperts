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

end
end Par
end G10
