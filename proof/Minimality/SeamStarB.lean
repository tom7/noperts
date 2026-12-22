module

public import Minimality.SeamInstances
public import Minimality.SeamCerts2

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.Seam333

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.Seam311

/-! ### Closed form of the case-B certificate `S* = {h5, h60, ha5, h43, OB02, B}` (s333) -/

noncomputable def stc0 (D : P1Data) (T : TS) : ℝ := T.T11 / ((D.s - 1) * D.β ^ 2)
noncomputable def stc1 (D : P1Data) : ℝ := D.e ^ 2 / ((D.s - 1) * D.β ^ 2)
noncomputable def sth0 (D : P1Data) (T : TS) : ℝ := (T.T33 + D.t * stc0 D T) / (D.d0 - D.dl)
noncomputable def sth1 (D : P1Data) : ℝ := (D.t * stc1 D + D.q1 ^ 2) / (D.d0 - D.dl)
noncomputable def stm0 (D : P1Data) (T : TS) : ℝ :=
  ((D.s - 1) * D.α ^ 2 * stc0 D T - T.T22) / ((D.s - 1) * D.α)
noncomputable def stm1 (D : P1Data) : ℝ :=
  ((D.s - 1) * D.α ^ 2 * stc1 D - D.L0 * D.L2) / ((D.s - 1) * D.α)
noncomputable def stNn (D : P1Data) (T : TS) : ℝ :=
  T.T23 + skB D * D.α * stc0 D T - D.c3 * sth0 D T - D.t * stm0 D T
noncomputable def stDn (D : P1Data) : ℝ :=
  -skB D * D.α * stc1 D + D.c3 * sth1 D + D.t * stm1 D + D.q1 * (D.L0 + D.L2)
noncomputable def stn (D : P1Data) (T : TS) : ℝ := stNn D T / stDn D
noncomputable def stmB (D : P1Data) (T : TS) : ℝ := stc0 D T + stc1 D * stn D T
noncomputable def stma (D : P1Data) (T : TS) : ℝ := sth0 D T + sth1 D * stn D T
noncomputable def stm43 (D : P1Data) (T : TS) : ℝ := stm0 D T + stm1 D * stn D T
noncomputable def stm60 (D : P1Data) (T : TS) : ℝ :=
  T.T12 + 2 * (D.s - 1) * D.α * D.β * stmB D T - (D.s - 1) * D.β * stm43 D T
    + D.e * (D.L0 + D.L2) * stn D T

/-- Sign literals of `S*` (`mOB = Nn / Dn`, `m60` the residual of the `H12` slot). -/
def StarLits (D : P1Data) (T : TS) : Prop :=
  0 < D.dl ∧ D.d0 - D.dl ≠ 0 ∧ 0 < stDn D ∧ 0 ≤ stNn D T ∧ 0 ≤ stmB D T ∧ 0 ≤ stma D T ∧
    0 ≤ stm43 D T ∧ 0 < stm60 D T

/-! ### Vector layer and frame-level assembly -/

section vec
variable (E0 E1 E2 v1 v2 v3 : ℝ³) (p q r d e f : ℝ)
  (hv1 : v1 = p • E0 + (q - 1) • E1 + r • E2) (hv2 : v2 = E0 - E2)
  (hv3 : v3 = (d - 1) • E0 + e • E1 + f • E2)

end vec

/-! ### Satisfiability at an exact shape (s208seamR6P104_007146; frame `x1 = 0, x0 = e0, x2 = e1, x6 = e2`) -/

example :
    let p : ℝ := 1081006427758255930499147 / 1281631307612250000000000
    let q : ℝ := 4237710756026568670064723 / 1281631307612250000000000
    let r : ℝ := 3016839046593027550891367 / 366180373603500000000000
    let a : ℝ := 406469 / 500000
    let b : ℝ := 1013021 / 500000
    let c : ℝ := 8164863 / 1000000
    let d : ℝ := 1016157 / 1000000
    let e : ℝ := 650597 / 1000000
    let f : ℝ := 15337 / 1000000
    let s : ℝ := 502687 / 500000
    let t : ℝ := 10003843000000 / 5126525230449
    let β : ℝ := 2563262615224500000 / 2918083088518716463
    let α : ℝ := 2707875314221000000 / 2918083088518716463
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    (let D := ofFrame p q r d e f s t β α
     StarLits D (p2T D D.dl 0 0) ∧
     StarLits D (p2T D (D.dl * (1 + (1 - s) * β)) (D.dl * ((s - 1) * α)) (D.dl * (-t))) ∧
     StarLits D (p2T D D.e D.L2 (-D.q1)) ∧
     StarLits D (p2T D (D.dl * (s * β)) (D.dl * (1 - s * α)) (D.dl * t)) ∧
     StarLits D (p2T D (D.dl * β) (D.dl * (1 - α)) 0)) := by
  intro p q r a b c d e f s t β α
  simp only [StarLits, stNn, stDn, stmB, stma, stm43, stm60, stn, stc0, stc1, sth0, sth1, stm0, stm1,
    p2T, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23,
    sdf, sL1, spr, sKe, sKf, skB, p, q, r, a, b, c, d, e, f, s, t, β, α]
  norm_num

end Minimality.Seam333
