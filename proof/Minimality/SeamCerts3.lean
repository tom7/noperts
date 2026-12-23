module

public import Minimality.SeamCerts2

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.Seam316

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.Seam311

/-! ### Part 1 (T4): case C' pattern {h5, ha5, h43, OB02, G00, C} at view 53, facts 1<6 and 2<6 -/

noncomputable def c4rr (D : P1Data) : ℝ := D.β * D.dl / sa1 D
noncomputable def c4w (D : P1Data) : ℝ := D.dl * (D.α * D.e - D.β * D.L0) / sa1 D
noncomputable def c4u (D : P1Data) : ℝ := D.L0 * D.α * D.e * D.dl / sa1 D
noncomputable def c4k (D : P1Data) : ℝ := sKe D / sa1 D
noncomputable def c4c0 (D : P1Data) (T : TS) : ℝ := T.T11 / cpC11 D
noncomputable def c4c1 (D : P1Data) : ℝ := c4rr D * D.e ^ 2 / cpC11 D
noncomputable def c4h0 (D : P1Data) (T : TS) : ℝ := (T.T33 + D.t ^ 2 * c4c0 D T) / (D.d0 - D.dl)
noncomputable def c4h1 (D : P1Data) : ℝ := (D.t ^ 2 * c4c1 D + c4rr D * D.q1 ^ 2) / (D.d0 - D.dl)
noncomputable def c4m0 (D : P1Data) (T : TS) : ℝ :=
  -((D.s - 1) * D.α) * c4c0 D T - T.T22 / ((D.s - 1) * D.α)
noncomputable def c4m1 (D : P1Data) : ℝ :=
  -((D.s - 1) * D.α) * c4c1 D + c4u D / ((D.s - 1) * D.α)
noncomputable def c4N (D : P1Data) (T : TS) : ℝ :=
  T.T23 - 2 * D.t * ((D.s - 1) * D.α) * c4c0 D T - D.t * c4m0 D T - D.c3 * c4h0 D T
noncomputable def c4Dn (D : P1Data) : ℝ :=
  2 * D.t * ((D.s - 1) * D.α) * c4c1 D + D.t * c4m1 D + D.c3 * c4h1 D - c4w D * D.q1
noncomputable def c4n (D : P1Data) (T : TS) : ℝ := c4N D T / c4Dn D
noncomputable def c4mha (D : P1Data) (T : TS) : ℝ := c4h0 D T + c4h1 D * c4n D T
noncomputable def c4m43 (D : P1Data) (T : TS) : ℝ := c4m0 D T + c4m1 D * c4n D T

/-- Sign literals of the T4 pattern `{h5, ha5, h43, OB02, G00, C}` (case C'). -/
def C4Lits (D : P1Data) (T : TS) : Prop :=
  0 < D.dl ∧ D.dl < D.d0 ∧ 0 < sKe D ∧ (D.s - 1) * D.β < 1 ∧ 0 < c4Dn D ∧ 0 < c4N D T ∧
    0 ≤ c4m43 D T ∧ 0 ≤ c4mha D T

/-! ### Vector layer for G00 -/

section vec3
variable (E0 E1 E2 v1 v2 v3 : ℝ³) (p q r d e f : ℝ)
  (hv1 : v1 = p • E0 + (q - 1) • E1 + r • E2) (hv2 : v2 = E0 - E2)
  (hv3 : v3 = (d - 1) • E0 + e • E1 + f • E2) (h13 : ⟪v1, v3⟫ = 0)

end vec3

/-! ### Seam theorems (view 53, case C', T4) -/

/-! ### Part 2 (T5): pattern {h5, ha5, h21, OB02, G22, Z} at view 34, fact `z2 < z0` -/

/-- Coefficients of a row `Z` (in the `H`-basis; `H13 = 0`). -/
structure ZRow where
  z11 : ℝ
  z22 : ℝ
  z33 : ℝ
  z12 : ℝ
  z23 : ℝ

/-- Target `Δ ⟪x0 - x2, x4 - x3⟫` in the `H`-basis. -/
noncomputable def x5W (D : P1Data) : TS where
  T11 := D.T11
  T22 := D.T22 + D.dl * ((D.s - 1) * D.α)
  T33 := D.T33
  T12 := D.T12 - D.dl * ((D.s - 1) * D.β)
  T23 := D.T23 - D.dl * D.t

noncomputable def x5kap (D : P1Data) : ℝ := sKe D / (D.β * sKf D)
noncomputable def x5g0 (D : P1Data) (Z : ZRow) : ℝ := (x5W D).T11 / Z.z11
noncomputable def x5g1 (D : P1Data) (Z : ZRow) : ℝ := -D.e ^ 2 / Z.z11
noncomputable def x5h0 (D : P1Data) (Z : ZRow) : ℝ :=
  ((x5W D).T33 - Z.z33 * x5g0 D Z) / (D.d0 - D.dl)
noncomputable def x5h1 (D : P1Data) (Z : ZRow) : ℝ :=
  (-D.q1 ^ 2 - Z.z33 * x5g1 D Z) / (D.d0 - D.dl)
noncomputable def x5A22 (D : P1Data) : ℝ := -(D.dl * D.L2) - sL1 D * x5kap D * (D.β * D.dl)
noncomputable def x5B22 (D : P1Data) (Z : ZRow) : ℝ :=
  D.L2 ^ 2 + sL1 D * x5kap D * sKe D + Z.z22 * x5g1 D Z
noncomputable def x5R22 (D : P1Data) (Z : ZRow) : ℝ := (x5W D).T22 - Z.z22 * x5g0 D Z
noncomputable def x5A23 (D : P1Data) : ℝ := D.dl * D.q1 - spr D * x5kap D * (D.β * D.dl)
noncomputable def x5B23 (D : P1Data) (Z : ZRow) : ℝ :=
  -2 * D.L2 * D.q1 + spr D * x5kap D * sKe D + D.c3 * x5h1 D Z + Z.z23 * x5g1 D Z
noncomputable def x5R23 (D : P1Data) (Z : ZRow) : ℝ :=
  (x5W D).T23 - D.c3 * x5h0 D Z - Z.z23 * x5g0 D Z
noncomputable def x5det (D : P1Data) (Z : ZRow) : ℝ :=
  x5A22 D * x5B23 D Z - x5A23 D * x5B22 D Z
noncomputable def x5O (D : P1Data) (Z : ZRow) : ℝ :=
  (x5R22 D Z * x5B23 D Z - x5R23 D Z * x5B22 D Z) / x5det D Z
noncomputable def x5nu (D : P1Data) (Z : ZRow) : ℝ :=
  (x5A22 D * x5R23 D Z - x5A23 D * x5R22 D Z) / x5det D Z
noncomputable def x5mZ (D : P1Data) (Z : ZRow) : ℝ := x5g0 D Z + x5g1 D Z * x5nu D Z
noncomputable def x5mha (D : P1Data) (Z : ZRow) : ℝ := x5h0 D Z + x5h1 D Z * x5nu D Z
noncomputable def x5m21 (D : P1Data) (Z : ZRow) : ℝ :=
  x5kap D * (D.β * D.dl * x5O D Z - sKe D * x5nu D Z)
noncomputable def x5mG (D : P1Data) (Z : ZRow) : ℝ := x5O D Z + x5nu D Z

/-- Sign literals of the T5 pattern with row `Z`. -/
def X5Lits (D : P1Data) (Z : ZRow) : Prop :=
  0 < D.dl ∧ D.dl < D.d0 ∧ 0 < sKf D ∧ x5det D Z ≠ 0 ∧ 0 ≤ x5mZ D Z ∧ 0 ≤ x5mha D Z ∧
    0 ≤ x5m21 D Z ∧ 0 ≤ x5O D Z ∧ 0 < x5mG D Z

/-! ### Seam theorems (view 34, T5) -/

/-! ### Satisfiability at exact shapes (frame coordinates `x1 = 0, x0 = e0, x2 = e1, x6 = e2`) -/

example : -- T4 1<6 (C') s208seamR6P21_000975
    let p : ℝ := 2429302229252782702089 / 2354930344217500000000
    let q : ℝ := 258669586881812898578119 / 235493034421750000000000
    let r : ℝ := 645074262628164590240571 / 235493034421750000000000
    let a : ℝ := 9329 / 10000
    let b : ℝ := 50159 / 1000000
    let c : ℝ := 1988931 / 1000000
    let d : ℝ := 263507 / 250000
    let e : ℝ := 495577 / 1000000
    let f : ℝ := 38543 / 250000
    let s : ℝ := 303743 / 250000
    let t : ℝ := 1971990000000 / 941972137687
    let β : ℝ := 235493034421750000 / 462061693017462441
    let α : ℝ := 91311520842250000 / 154020564339154147
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
C4Lits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) (ofFrame p q r d e f s t β α).e (ofFrame p q r d e f s t β α).L2 (-(ofFrame p q r d e f s t β α).q1)) := by
  intro p q r a b c d e f s t β α
  simp only [C4Lits, p2T, c4rr, c4w, c4u, c4k, c4c0, c4c1, c4h0, c4h1, c4m0, c4m1, c4N, c4Dn, c4n, c4mha, c4m43, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, sa1, cpC11, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- T4 2<6 (C') s208seamR6P21_000975
    let p : ℝ := 2429302229252782702089 / 2354930344217500000000
    let q : ℝ := 258669586881812898578119 / 235493034421750000000000
    let r : ℝ := 645074262628164590240571 / 235493034421750000000000
    let a : ℝ := 9329 / 10000
    let b : ℝ := 50159 / 1000000
    let c : ℝ := 1988931 / 1000000
    let d : ℝ := 263507 / 250000
    let e : ℝ := 495577 / 1000000
    let f : ℝ := 38543 / 250000
    let s : ℝ := 303743 / 250000
    let t : ℝ := 1971990000000 / 941972137687
    let β : ℝ := 235493034421750000 / 462061693017462441
    let α : ℝ := 91311520842250000 / 154020564339154147
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
C4Lits (ofFrame p q r d e f s t β α) (p2T (ofFrame p q r d e f s t β α) (ofFrame p q r d e f s t β α).c6 ((ofFrame p q r d e f s t β α).d5 - (ofFrame p q r d e f s t β α).d0) (-(ofFrame p q r d e f s t β α).d0)) := by
  intro p q r a b c d e f s t β α
  simp only [C4Lits, p2T, c4rr, c4w, c4u, c4k, c4c0, c4c1, c4h0, c4h1, c4m0, c4m1, c4N, c4Dn, c4n, c4mha, c4m43, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, sa1, cpC11, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- T5 Bc s208seamR6P7303_002535
    let p : ℝ := 112154656019544217663 / 127954221932000000000
    let q : ℝ := 31419950645716550542001 / 15994277741500000000000
    let r : ℝ := 15232316949876372249299 / 3198855548300000000000
    let a : ℝ := 4979 / 8000
    let b : ℝ := 436733 / 1000000
    let c : ℝ := 586167 / 200000
    let d : ℝ := 1083881 / 1000000
    let e : ℝ := 331753 / 1000000
    let f : ℝ := 244207 / 1000000
    let s : ℝ := 635359 / 500000
    let t : ℝ := 135906500000 / 31988555483
    let β : ℝ := 175937055156500000 / 388526632854357367
    let α : ℝ := 300930021758500000 / 388526632854357367
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
X5Lits (ofFrame p q r d e f s t β α) ⟨-((s - 1) * β ^ 2), -((s - 1) * α ^ 2), t, 2 * (s - 1) * α * β, (t - s + 1) * α⟩ := by
  intro p q r a b c d e f s t β α
  simp only [X5Lits, x5W, x5kap, x5g0, x5g1, x5h0, x5h1, x5A22, x5B22, x5R22, x5A23, x5B23, x5R23, x5det, x5O, x5nu, x5mZ, x5mha, x5m21, x5mG, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, sa1, cpC11, p, q, r, d, e, f, s, t, β, α]
  norm_num

example : -- T5 Cc s208seamR6P9001_000201
    let p : ℝ := 12600577496628695317049 / 11401500032125000000000
    let q : ℝ := 1071230429875025004383 / 814392859437500000000
    let r : ℝ := 64952440454871667230151 / 11401500032125000000000
    let a : ℝ := 603117 / 1000000
    let b : ℝ := 56973 / 500000
    let c : ℝ := 2854483 / 1000000
    let d : ℝ := 1119293 / 1000000
    let e : ℝ := 15757 / 62500
    let f : ℝ := 25769 / 50000
    let s : ℝ := 143421 / 125000
    let t : ℝ := 428591000000 / 91212000257
    let β : ℝ := 11401500032125000 / 31556403788859197
    let α : ℝ := 25124777701562500 / 31556403788859197
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    (s - 1) * β < 1 ∧
X5Lits (ofFrame p q r d e f s t β α) ⟨-((s - 1) * β * (1 - (s - 1) * β)), (s - 1) ^ 2 * α ^ 2, t ^ 2, -((s - 1) * α * (2 * (s - 1) * β - 1)), -(2 * t * (s - 1) * α)⟩ := by
  intro p q r a b c d e f s t β α
  simp only [X5Lits, x5W, x5kap, x5g0, x5g1, x5h0, x5h1, x5A22, x5B22, x5R22, x5A23, x5B23, x5R23, x5det, x5O, x5nu, x5mZ, x5mha, x5m21, x5mG, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33, TS.T12, TS.T23,
    P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, P1Data.U22, P1Data.U23,
    P1Data.nu, P1Data.mha, sdf, sL1, spr, sKe, sKf, skB, sa1, cpC11, p, q, r, d, e, f, s, t, β, α]
  norm_num

end Minimality.Seam316
