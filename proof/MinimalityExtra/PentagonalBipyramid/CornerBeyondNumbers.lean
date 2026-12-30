module

public import MathlibSubset

@[expose] public section

/-!
# The corner case, the corner on the far wall or beyond it: the system of a cover

`CaseOneFacts` are inequalities between seven real numbers. The module `CornerBeyond` derives them from the case; a cover refutes them.
-/

namespace MinimalityExtra.PentagonalBipyramid

/-- Five letters for a shape of the case `Nums.CornerWeak`. For `N : Nums`: `n = (1 - J - k) / c`, `ρ = (1 - J) / c`, `δ = s0 - n`, `v = 1 - m / b`,
`l = (c + k - 1) / k`. -/
structure CornerFive where
  (n ρ δ v l : ℝ)

namespace CornerFive
variable (L : CornerFive)
/-- `(J + c + k - 1) / c` -/
def P : ℝ := 1 - L.n
/-- `k / c` -/
def τ : ℝ := L.ρ - L.n
/-- `k / (J + c + k - 1)` -/
noncomputable def T : ℝ := L.τ / L.P
/-- `(c + k - 1) / (J + c + k - 1)` -/
noncomputable def Q : ℝ := L.l * L.T
/-- `J / (J + c + k - 1)` -/
noncomputable def a₀ : ℝ := 1 - L.Q
/-- `J / c` -/
noncomputable def α : ℝ := L.a₀ * L.P
/-- `s0` -/
def z : ℝ := L.n + L.δ
/-- `1 - s0` -/
def Z : ℝ := 1 - L.z
/-- `m / b` -/
def u : ℝ := 1 - L.v
/-- `1 - H` -/
noncomputable def h : ℝ := L.δ / L.α
/-- `H` -/
noncomputable def H : ℝ := 1 - L.h
end CornerFive

namespace CornerFive
variable (L : CornerFive)
/-- `X + s0 - s1 ≤ C + δ`, `X ≤ C + t`. -/
noncomputable def C : ℝ := L.v - L.δ - L.Q * L.Z
/-- `e ≤ eU` -/
noncomputable def eU : ℝ := L.α * L.z / (L.Z + L.τ - L.l * L.τ)
/-- `A + e ≤ UU` -/
noncomputable def UU : ℝ := L.a₀ * L.Z + L.eU
/-- `WL ≤ W` -/
noncomputable def WL : ℝ := L.u + L.T * (L.v - L.eU)
/-- `r ≤ W / (A + e)` -/
noncomputable def r : ℝ := L.WL / L.UU
/-- `T F / (A + e) ≤ X` -/
noncomputable def X : ℝ := L.T * (L.a₀ - L.l * L.r)
/-- `(s0 - s1) R / s1` for `s1 = n + t` -/
noncomputable def step (t : ℝ) : ℝ := (L.δ - t) * (1 + t / L.ρ) / (L.n + t)
end CornerFive

/-- **The facts in the five letters `n ρ δ v l`, and `t = s1 - n`, `j = i / d`,** that a counterexample to `Nums.FarRow` satisfies. A cover of the box
`0 ≤ n / ρ ≤ 1`, `1 / 50 ≤ ρ ≤ 1`, `0 ≤ δ / ρ ≤ 25`, `0 ≤ v / ρ ≤ 50`, `0 ≤ l ≤ 1` has to refute them. -/
structure CaseOneFacts (L : CornerFive) (t j : ℝ) : Prop where
  n0 : 0 < L.n
  nρ : L.n < L.ρ
  ρ0 : 1 / 50 ≤ L.ρ
  ρ1 : L.ρ ≤ 1
  l0 : 0 < L.l
  l1 : L.l < 1
  /-- F0 -/
  δ0 : 0 < L.δ
  δP : 2 * L.δ ≤ L.P
  δv : L.δ ≤ L.v
  vZ : L.v ≤ L.Z
  H0 : 0 < L.H
  /-- F1 -/
  T1 : L.T ≤ 1 / 2
  /-- F2 -/
  ten : L.P * L.v ≤ L.l * (L.ρ + L.δ * (L.v / L.Z))
  /-- F3 -/
  g0 : L.a₀ * L.τ ≤ L.v - L.l * L.τ
  /-- F4 -/
  eU : L.n ≤ L.eU
  /-- F5 -/
  WL0 : 0 < L.WL
  /-- F6 -/
  jL : L.n + (L.δ + L.n * L.h) * (L.WL / (L.H * L.WL + L.T * L.UU)) ≤ j
  /-- F7 -/
  t0 : 0 < t
  tδ : t ≤ L.δ
  tL : L.ρ * (L.δ + j * L.h) ≤ t * (L.ρ + L.a₀ * L.Z)
  /-- F8; the third upper bound of `j` is `tL` -/
  jH : j * L.H ≤ L.eU + L.v - L.Q * L.Z
  jρ : L.ρ * j ≤ L.α * (L.a₀ * L.Z)
  /-- F9 -/
  tK : t * (L.u + L.T * L.v + L.v * L.r + (1 - (L.n + t)) * L.X) ≤ (L.u + L.eU - (L.n + t)) * L.X * (L.C + t)
  /-- F10: the first explicit witness fails -/
  last : 0 < L.H - L.step t → (L.H - L.step t) * (1 - j / L.Z * (t / L.ρ + L.h + L.step t)) ≤
    L.Q / (L.a₀ * L.v) * (L.u - (L.n + t) + j / L.Z * (L.H * (L.δ - t) + L.step t * (L.u - L.z)))

end MinimalityExtra.PentagonalBipyramid
