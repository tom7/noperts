module

public import MinimalityExtra.TricappedInequalities.KroneckerBoxCheck

/-!
# The polynomials of the inequality in six numbers

The variables are `q`, `r`, `l = t / (r q)`, `g = a / t`.
-/

@[expose] public section

namespace SixNumbers

open KroneckerBoxCheck Poly4

/-- Names for the variables. -/
def q : Poly4 := var .a
@[inherit_doc q] def r : Poly4 := var .b
@[inherit_doc q] def l : Poly4 := var .c
@[inherit_doc q] def g : Poly4 := var .d
/-- The number `1`. -/
def one : Poly4 := num 1

/-- The numbers of the problem in the new variables. -/
def c : Poly4 := one - g
@[inherit_doc c] def t : Poly4 := r * q * l
@[inherit_doc c] def s : Poly4 := one - t
@[inherit_doc c] def a : Poly4 := g * t
@[inherit_doc c] def p : Poly4 := one - c * t
@[inherit_doc c] def k : Poly4 := q * (one - c * r * l)
@[inherit_doc c] def D0 : Poly4 := one - q * (one - l)
@[inherit_doc c] def b : Poly4 := r + t * (one - r)
@[inherit_doc c] def h : Poly4 := q * (one - r * l)
@[inherit_doc c] def J : Poly4 := q + r * s
@[inherit_doc c] def w : Poly4 := one - r
@[inherit_doc c] def G : Poly4 := r + q * w
/-- The number `M / q`. -/
def M1 : Poly4 := s - p * r * l
@[inherit_doc c] def M : Poly4 := q * M1
/-- The difference that is not positive in the region. -/
def wall : Poly4 := s * D0 - p * b
/-- The numbers `D + h` for `D = D0`, `D = 1`. -/
def Dh0 : Poly4 := one + q * l * w
@[inherit_doc Dh0] def Dh1 : Poly4 := one + h
/-- The common denominators `N` for `D = D0`, `D = 1`. -/
def N0 : Poly4 := J * Dh0 + a * r * h
@[inherit_doc N0] def N1 : Poly4 := J * Dh1 + a * r * h
/-- The numbers `p D G + r b M` for `D = D0`, `D = 1`. -/
def O0 : Poly4 := p * D0 * G + r * b * M
@[inherit_doc O0] def O1 : Poly4 := p * G + r * b * M
/-- The factor of `M`. -/
def e : Poly4 := r * s * (p * b + M)

/-- The numbers that depend on the value `v` of `eta`. -/
def B (v : Poly4) : Poly4 := b + v
@[inherit_doc B] def R (v : Poly4) : Poly4 := g * G * v
@[inherit_doc B] def H (v : Poly4) : Poly4 := R v + c * B v * J
@[inherit_doc B] def n (v : Poly4) : Poly4 := v * H v - r * t * R v
@[inherit_doc B] def C (v : Poly4) : Poly4 := (b * w - r * v) * H v + r * t * R v

/-- The four tests at the second corner, for the numbers `D`, `N`, `O` and `eta = v`. -/
def T (v N O : Poly4) : Poly4 := B v * O * H v - p * N * n v
@[inherit_doc T] def U (v N O : Poly4) : Poly4 := b * T v N O + N * M * C v
@[inherit_doc T] def Lz (v N : Poly4) : Poly4 := C v * N + r * B v * (b * b) * H v
@[inherit_doc T] def Z (v D N : Poly4) : Poly4 := p * C v * N + b * r * B v * H v * (p * D + M)

/-- The two tests at the first corner, for `eta = k` and for `eta = s`. -/
def Vk : Poly4 := ((c * b + k) * M - p * b * g) * H k + R k * e
@[inherit_doc Vk] def Sk : Poly4 := (w * q * M + r * (c * s * (q * q + p * h) - p * q * t)) * H k + p * s * r * J * R k
@[inherit_doc Vk] def Vs : Poly4 := ((b + t * s) * M - p * s * b * s) * H s + t * R s * e
@[inherit_doc Vk] def Ss : Poly4 := (q * b * M - r * h * s * p * s) * H s + t * p * s * r * J * R s

/-- The second test for `eta = 0`, without the factor `b`. -/
def U00 : Poly4 := b * O0 + N0 * M * w
@[inherit_doc U00] def U01 : Poly4 := b * O1 + N1 * M * w

/-- The lists: one of them is positive at every point. -/
def lists : List Goal :=
  [⟨⟨2, 3, 2, 1⟩, [wall]⟩,
   ⟨⟨5, 8, 5, 4⟩, [M1, Vk, Sk]⟩,
   ⟨⟨6, 9, 6, 2⟩, [M1, Vs, Ss]⟩,
   ⟨⟨7, 13, 7, 5⟩, [T k N0 O0, U k N0 O0, Lz k N0, Z k D0 N0, T k N1 O1, U k N1 O1, Lz k N1, Z k one N1]⟩,
   ⟨⟨7, 13, 7, 3⟩, [T s N0 O0, U s N0 O0, Lz s N0, Z s D0 N0, T s N1 O1, U s N1 O1, Lz s N1, Z s one N1]⟩]

/-- These four are positive everywhere. -/
def other : Goal := ⟨⟨5, 7, 5, 2⟩, [O0, O1, U00, U01]⟩

end SixNumbers
