module

public import MinimalityExtra.NearSide.BoxCertificateMask

/-!
# One wrong sign on the near side: the polynomials for the angles to `x k` and to the tip

The variables are `p = 1 - v`, `f = 1 / (1 + u - v)`, `r`, `y`, `θ`, `φ`, all in `[0, 1]`. There are two charts for `η = (1 - α - β) / (p f)` and `γ`:
`η = r / (1 + p)`, `γ = η p f y`, and `η = (1 + p r) / (1 + p)`, `γ = p f y / (1 + p)`. In both of them `γ ≤ η p f` and `γ (1 + p) ≤ p f`.
Moreover `Q / (1 + Q) = θ p γ` and `g = φ β`.

* `Chart`: the numbers that depend on the chart, multiplied by `1 + p`, and `γ / f`.
* `Corner`: a corner of the set of the numbers `a`, `b`, `d`.
* `Chart.angleK`, `Chart.angleT`: the numerators at a corner.
-/

@[expose] public section

namespace MinimalityExtra.OneWrongSignAngles

open BoxCertificate

/-- The constant `1`. -/
def one : Term := .num 1
/-- `1 - v` -/
def p : Term := .var 0
/-- `1 / (1 + u - v)` -/
def f : Term := .var 1
/-- The third variable. -/
def r : Term := .var 2
/-- The fourth variable. -/
def y : Term := .var 3
/-- The fifth variable. -/
def θ : Term := .var 4
/-- The sixth variable. -/
def φ : Term := .var 5
/-- `1 + p` -/
def q : Term := one + p
/-- `u f` -/
def U : Term := one - p * f

/-- The numbers that depend on the chart: `η`, `1 - η`, `γ`, `γ / f`, and `κ / f ^ 2`, multiplied by `1 + p`. Here `κ` is the weight of the row `base₁`
against the row `ijk`. -/
structure Chart where
  η : Term
  η' : Term
  K : Term
  L : Term
  κ' : Term

/-- `γ` is small because of the sum of the piercing numbers. -/
def chart₁ : Chart := ⟨r, q - r, p * f * r * y, p * r * y, q⟩
/-- `γ` is small because of the edge of the base. -/
def chart₂ : Chart := ⟨one + p * r, p * (one - r), p * f * y, p * y, q + f * (p * f * y)⟩

namespace Chart

variable (c : Chart)

/-- `g (1 + p)` -/
def G : Term := φ * p * f * c.η'
/-- `(1 + p) / (1 + Q)` -/
def R : Term := q - θ * p * c.K
/-- The numerator of `1 + g o - o`. -/
def e : Term := q * c.R - (q - c.G) * c.K
/-- The numerator of `t`. -/
def t : Term := q * (q - c.K) + c.G * c.K
/-- The numerator of `1 + κ`. -/
def κ : Term := q + f * f * c.κ'
/-- The numerator of the factor of `I · I`. -/
def S : Term := q * q * q - c.κ * c.G * p * c.η
/-- The numerator of `1 + t`. -/
def V : Term := q * q + c.G * c.K
/-- The numerator of `1 + (1 + g o - o) u`. -/
def w : Term := f * q * c.R + c.e * U
/-- The coefficient of `D`. -/
def nD : Term := c.κ * (one - p) * c.t - f * f * c.κ' * p * q * c.K
/-- The coefficient of `a`. -/
def na : Term := (c.κ * ((one - p) * c.G * f * c.K + U * c.t) + f * f * c.κ' * U * c.K * q) * c.η + c.η' * c.K * f * q * q
/-- The coefficient of `b`. -/
def nb : Term := (f + U) * p * c.η * q * q - U * q * q * q - c.G * c.κ * f * p * c.η
/-- The coefficient of `d`. -/
def nd : Term := c.t * c.κ * c.η - (one - p) * q * q * c.K * c.η - c.η' * q * q * c.K

end Chart

/-- The numerators of `a`, `b`, the denominator, the number `d / (u - v)`, and the numerator of `t - d`. -/
structure Corner where
  a : Term
  b : Term
  W : Term
  δ : Term
  s : Term

namespace Chart

variable (c : Chart)

/-- The eight corners. -/
def corner : Fin 8 → Corner
  | 0 => ⟨.num 0, .num 0, one, .num 0, c.t⟩
  | 1 => ⟨c.t, .num 0, c.V, .num 0, c.t⟩
  | 2 => ⟨.num 0, q - c.K, one, .num 0, c.t⟩
  | 3 => ⟨c.t, c.K * (q * (q - c.K)), c.V, .num 0, c.t⟩
  | 4 => ⟨.num 0, .num 0, one, one, c.t - (one - f) * q * c.L⟩
  | 5 => ⟨c.t - (one - f) * q * c.L, .num 0, c.V, one, c.t - (one - f) * q * c.L⟩
  | 6 => ⟨.num 0, q - c.K - (one - f) * c.L, one, one, c.t - (one - f) * q * c.L⟩
  | 7 => ⟨c.t - (one - f) * q * c.L, c.K * (q * (q - c.K) - (one - f) * (q + c.G) * c.L), c.V, one, c.t - (one - f) * q * c.L⟩

variable (v : Corner)

/-- The height of `x j`. -/
def A : Term := v.s * c.R * v.W + c.G * θ * p * c.K * c.K * v.a
/-- The number `t a + b`. -/
def Y : Term := c.t * v.a + q * v.b
/-- The bound for `I · I`. -/
def N : Term := c.nD * f * c.η * c.R * v.W + c.K * θ * (p * v.a * c.na + v.b * c.nb) + v.δ * (one - f) * c.nd * c.R * v.W
/-- The lower bound for the height of `x k`. -/
def X : Term := p * f * q * c.K * c.R * v.W - U * q * c.K * θ * p * c.K * v.a + (U * q + f * c.G) * c.K * θ * p * v.b -
  v.δ * (one - f) * ((one - p) * q * c.K + c.t) * c.R * v.W
/-- The numerator for the angle to `x k`. -/
def angleK : Term := f * U * c.S * ((c.e + q * θ * c.K) * c.A v - c.w * θ * c.L * c.Y v) - c.G * c.w * c.N v
/-- The numerator for the angle to the tip. -/
def angleT : Term := U * c.S * ((c.e + q * θ * p * c.K) * c.A v - θ * p * c.Y v * q * c.K * c.R + q * c.L * c.X v) - p * q * c.G * c.R * c.N v

end Chart

end MinimalityExtra.OneWrongSignAngles
