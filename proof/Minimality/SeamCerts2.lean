module

public import Minimality.SeamView53

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.Seam311

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT Minimality.LexCell Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4 Minimality.Seam295 Minimality.Seam297

/-! ### Part 1: pattern P1_h21 = {h5, h60, ha5, h43, OB02, h21} (Carbon A263 part 1) -/

noncomputable def h21DP (D : P1Data) : ℝ := (D.s - 1) * D.α * spr D + D.t * sL1 D
noncomputable def h21N (D : P1Data) : ℝ := -(D.s - 1) * D.α * D.U23 - D.t * D.U22
noncomputable def h21m21 (D : P1Data) : ℝ := h21N D / h21DP D
noncomputable def h21m43 (D : P1Data) : ℝ := (-(spr D) * D.U22 + sL1 D * D.U23) / h21DP D
noncomputable def h21m60 (D : P1Data) : ℝ :=
  D.T12 - (D.s - 1) * D.β * h21m43 D + (D.L0 + D.L2) * D.e * D.nu - sdf D * h21m21 D

/-- Sign literals of P1_h21 (all polynomial inequalities in the frame data). -/
def H21Lits (D : P1Data) : Prop :=
  0 < D.dl ∧ D.dl < D.d0 ∧ 0 < h21DP D ∧ 0 ≤ h21m21 D ∧ 0 ≤ h21m43 D ∧ 0 < h21m60 D

/-! ### Part 2: pattern P1c = {h5, h60, ha5, ha56, OB02, Bc} (REPORT304 section 1) -/

noncomputable def p1T (D : P1Data) : TS where
  T11 := D.T11
  T22 := D.T22
  T33 := D.T33
  T12 := D.T12
  T23 := D.T23

noncomputable def pcO (D : P1Data) (T : TS) : ℝ :=
  (D.s - 1) * (-T.T11 * D.α ^ 2 + D.β ^ 2 * T.T22) /
    ((D.s - 1) * (D.e ^ 2 * D.α ^ 2 - D.β ^ 2 * (D.L0 * D.L2)))
noncomputable def pcB (D : P1Data) (T : TS) : ℝ :=
  (-D.e ^ 2 * T.T22 + D.L0 * D.L2 * T.T11) /
    ((D.s - 1) * (D.e ^ 2 * D.α ^ 2 - D.β ^ 2 * (D.L0 * D.L2)))
noncomputable def pch (D : P1Data) (T : TS) : ℝ :=
  (T.T33 + D.q1 ^ 2 * pcO D T - D.t * pcB D T) / (D.d0 - D.dl)
noncomputable def pc56 (D : P1Data) (T : TS) : ℝ :=
  T.T23 - D.c3 * pch D T - (D.L0 + D.L2) * D.q1 * pcO D T - skB D * D.α * pcB D T
noncomputable def pc60 (D : P1Data) (T : TS) : ℝ :=
  T.T12 + (D.L0 + D.L2) * D.e * pcO D T - 2 * (D.s - 1) * D.α * D.β * pcB D T

/-- Sign literals of P1c. -/
def PcLits (D : P1Data) (T : TS) : Prop :=
  0 < D.dl ∧ D.dl < D.d0 ∧ 0 < D.e ^ 2 * D.α ^ 2 - D.β ^ 2 * (D.L0 * D.L2) ∧
    0 ≤ pcO D T ∧ 0 ≤ pcB D T ∧ 0 ≤ pch D T ∧ 0 ≤ pc56 D T ∧ 0 < pc60 D T

/-! ### Part 3: case C' pattern {h5, ha5, h21, h43, C, OB02, G22}, nu_OB = 0 (A263 part 3) -/

noncomputable def cpC11 (D : P1Data) : ℝ := (D.s - 1) * D.β * (1 - (D.s - 1) * D.β)
noncomputable def cpmC (D : P1Data) (T : TS) : ℝ := T.T11 / cpC11 D
noncomputable def cpmha (D : P1Data) (T : TS) : ℝ :=
  (T.T33 + D.t ^ 2 * cpmC D T) / (D.d0 - D.dl)
noncomputable def cpK (D : P1Data) : ℝ := sKe D / sKf D
noncomputable def cpm0 (D : P1Data) (T : TS) : ℝ :=
  (-T.T22 - (D.s - 1) ^ 2 * D.α ^ 2 * cpmC D T) / ((D.s - 1) * D.α)
noncomputable def cpm1 (D : P1Data) : ℝ := -(D.L2 + sL1 D * cpK D) / ((D.s - 1) * D.α)
noncomputable def cpDC (D : P1Data) : ℝ := D.q1 - spr D * cpK D + D.t * cpm1 D
noncomputable def cpN (D : P1Data) (T : TS) : ℝ :=
  T.T23 - D.t * cpm0 D T - 2 * D.t * (D.s - 1) * D.α * cpmC D T - D.c3 * cpmha D T
noncomputable def cpnu2 (D : P1Data) (T : TS) : ℝ := cpN D T / cpDC D
noncomputable def cpm43 (D : P1Data) (T : TS) : ℝ := cpm0 D T + cpm1 D * cpnu2 D T

/-- Sign literals of case C' (`(s-1) beta < 1` makes `C11 > 0`). -/
def CpLits (D : P1Data) (T : TS) : Prop :=
  0 < D.dl ∧ D.dl < D.d0 ∧ 0 < sKe D ∧ 0 < sKf D ∧ (D.s - 1) * D.β < 1 ∧ 0 < cpnu2 D T ∧
    0 ≤ cpm43 D T ∧ 0 ≤ cpmha D T

/-! ### Vector layer -/

section vec2
variable (E0 E1 E2 v1 v2 v3 : ℝ³) (p q r d e f : ℝ)
  (hv1 : v1 = p • E0 + (q - 1) • E1 + r • E2) (hv2 : v2 = E0 - E2)
  (hv3 : v3 = (d - 1) • E0 + e • E1 + f • E2)

end vec2

/-! ### Frame-level assemblies -/

/-! ### Seam theorems -/

/-! ### Satisfiability at exact shapes (frame coordinates `x1 = 0, x0 = e0, x2 = e1, x6 = e2`) -/

example : -- P1_h21 (z2<z6 and z2<z0) s208seamR6P9001_000000
    let p : ℝ := 14935200715285790576397 / 17612703184437500000000
    let q : ℝ := 367864338275670326127909 / 281803250951000000000000
    let r : ℝ := 1642300750032550562266239 / 281803250951000000000000
    let a : ℝ := 36101 / 62500
    let b : ℝ := 113497 / 1000000
    let c : ℝ := 2903387 / 1000000
    let d : ℝ := 1073187 / 1000000
    let e : ℝ := 255033 / 1000000
    let f : ℝ := 267957 / 500000
    let s : ℝ := 1157547 / 1000000
    let t : ℝ := 1297250000000 / 281803250951
    let β : ℝ := 281803250951000000 / 758267507728577197
    let α : ℝ := 559243274429000000 / 758267507728577197
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    H21Lits (ofFrame p q r d e f s t β α) ∧ (ofFrame p q r d e f s t β α).dl ≤ h21m43 (ofFrame p q r d e f s t β α) := by
  intro p q r a b c d e f s t β α
  simp only [H21Lits, h21DP, h21N, h21m21, h21m43, h21m60, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- P1c s208seamR6P9001_000000
    let p : ℝ := 14935200715285790576397 / 17612703184437500000000
    let q : ℝ := 367864338275670326127909 / 281803250951000000000000
    let r : ℝ := 1642300750032550562266239 / 281803250951000000000000
    let a : ℝ := 36101 / 62500
    let b : ℝ := 113497 / 1000000
    let c : ℝ := 2903387 / 1000000
    let d : ℝ := 1073187 / 1000000
    let e : ℝ := 255033 / 1000000
    let f : ℝ := 267957 / 500000
    let s : ℝ := 1157547 / 1000000
    let t : ℝ := 1297250000000 / 281803250951
    let β : ℝ := 281803250951000000 / 758267507728577197
    let α : ℝ := 559243274429000000 / 758267507728577197
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    PcLits (ofFrame p q r d e f s t β α) (p1T (ofFrame p q r d e f s t β α)) := by
  intro p q r a b c d e f s t β α
  simp only [PcLits, p1T, pcO, pcB, pch, pc56, pc60, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- Cp P2a s208seamR6P9001_000001
    let p : ℝ := 255170125353915871389779 / 274172422181000000000000
    let q : ℝ := 358857390593027310589869 / 274172422181000000000000
    let r : ℝ := 1547177890027832003044919 / 274172422181000000000000
    let a : ℝ := 594253 / 1000000
    let b : ℝ := 112883 / 1000000
    let c : ℝ := 2808233 / 1000000
    let d : ℝ := 135791 / 125000
    let e : ℝ := 257111 / 1000000
    let f : ℝ := 13203 / 25000
    let s : ℝ := 1146803 / 1000000
    let t : ℝ := 1257684500000 / 274172422181
    let β : ℝ := 274172422181000000 / 750201256274437343
    let α : ℝ := 559562034483500000 / 750201256274437343
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    CpLits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) β (1 - α) 0) := by
  intro p q r a b c d e f s t β α
  simp only [CpLits, p2T, cpC11, cpmC, cpmha, cpK, cpm0, cpm1, cpDC, cpN, cpnu2, cpm43, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- Cp P2b s208seamR6P9001_000001
    let p : ℝ := 255170125353915871389779 / 274172422181000000000000
    let q : ℝ := 358857390593027310589869 / 274172422181000000000000
    let r : ℝ := 1547177890027832003044919 / 274172422181000000000000
    let a : ℝ := 594253 / 1000000
    let b : ℝ := 112883 / 1000000
    let c : ℝ := 2808233 / 1000000
    let d : ℝ := 135791 / 125000
    let e : ℝ := 257111 / 1000000
    let f : ℝ := 13203 / 25000
    let s : ℝ := 1146803 / 1000000
    let t : ℝ := 1257684500000 / 274172422181
    let β : ℝ := 274172422181000000 / 750201256274437343
    let α : ℝ := 559562034483500000 / 750201256274437343
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    CpLits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) (s * β) (1 - s * α) t) := by
  intro p q r a b c d e f s t β α
  simp only [CpLits, p2T, cpC11, cpmC, cpmha, cpK, cpm0, cpm1, cpDC, cpN, cpnu2, cpm43, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, p, q, r, d, e, f, s, t, β, α]
  norm_num

end Minimality.Seam311
