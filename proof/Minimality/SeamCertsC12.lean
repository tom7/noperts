module

public import Minimality.SeamCerts3

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace Minimality.Seam321

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.Seam311
  Minimality.Seam316

/-! ### Part 0: the row C12346 in the H-basis -/

section vec3
variable (E0 E1 E2 v1 v2 v3 : ℝ³) (p q r d e f : ℝ)
  (hv1 : v1 = p • E0 + (q - 1) • E1 + r • E2) (hv2 : v2 = E0 - E2)
  (hv3 : v3 = (d - 1) • E0 + e • E1 + f • E2) (h13 : ⟪v1, v3⟫ = 0)

end vec3

/-- The row `Δ² C12346 = -F1 Δ² G02 + (F1 - F0) Δ² G12` in the `H`-basis. -/
noncomputable def zC12 (D : P1Data) (F0 F1 : ℝ) : ZRow where
  z11 := -(F1 * D.e ^ 2 + (F1 - F0) * D.e * sdf D)
  z22 := -F1 * D.L0 * D.L2 + (F1 - F0) * sL1 D * D.L2
  z33 := -(F1 * D.q1 ^ 2 + (F1 - F0) * spr D * D.q1)
  z12 := -F1 * (D.L0 + D.L2) * D.e + (F1 - F0) * (D.e * sL1 D - sdf D * D.L2)
  z23 := F1 * (D.L0 + D.L2) * D.q1 + (F1 - F0) * (spr D * D.L2 - D.q1 * sL1 D)

/-! ### Part 1: pattern `{h5, ha5, h21, OB02, C12346, H33}` at view 34, fact `z2 < z0` -/

noncomputable def y6phi (D : P1Data) (Z : ZRow) : ℝ :=
  D.α ^ 2 * Z.z11 + D.α * D.β * Z.z12 + D.β ^ 2 * Z.z22
noncomputable def y6kO (D : P1Data) : ℝ := sa1 D * x5kap D
noncomputable def y6kC (D : P1Data) (Z : ZRow) : ℝ := -(y6phi D Z) / (D.β * sKf D)
noncomputable def y6AO (D : P1Data) : ℝ := -(D.L0 * D.L2) - sL1 D * y6kO D
noncomputable def y6AC (D : P1Data) (Z : ZRow) : ℝ := Z.z22 - sL1 D * y6kC D Z
noncomputable def y6det (D : P1Data) (Z : ZRow) : ℝ :=
  -(D.e ^ 2) * y6AC D Z - Z.z11 * y6AO D
noncomputable def y6O (D : P1Data) (Z : ZRow) : ℝ :=
  ((x5W D).T11 * y6AC D Z - Z.z11 * (x5W D).T22) / y6det D Z
noncomputable def y6C (D : P1Data) (Z : ZRow) : ℝ :=
  (-(D.e ^ 2) * (x5W D).T22 - y6AO D * (x5W D).T11) / y6det D Z
noncomputable def y6m21 (D : P1Data) (Z : ZRow) : ℝ := y6kO D * y6O D Z + y6kC D Z * y6C D Z
noncomputable def y6mha (D : P1Data) (Z : ZRow) : ℝ :=
  ((x5W D).T23 - Z.z23 * y6C D Z + spr D * y6m21 D Z - (D.L0 + D.L2) * D.q1 * y6O D Z) / D.c3
noncomputable def y6mH (D : P1Data) (Z : ZRow) : ℝ :=
  (x5W D).T33 - Z.z33 * y6C D Z - (D.d0 - D.dl) * y6mha D Z + D.q1 ^ 2 * y6O D Z

/-- Sign literals of the pattern `{h5, ha5, h21, OB02, Z, H33}`. -/
def Y6Lits (D : P1Data) (Z : ZRow) : Prop :=
  0 < D.dl ∧ D.dl < D.d0 ∧ 0 < sKf D ∧ y6det D Z ≠ 0 ∧ D.c3 ≠ 0 ∧ 0 ≤ y6O D Z ∧ 0 ≤ y6C D Z ∧
    0 ≤ y6mha D Z ∧ 0 ≤ y6m21 D Z ∧ 0 < y6mH D Z

/-- Positivity literals of the C12346 certificates (all simple facts of the frame data). -/
def C12Pos (D : P1Data) (F0 F1 : ℝ) : Prop :=
  0 < F0 ∧ F0 ≤ F1 ∧ 0 < D.e ∧ 0 < sdf D ∧ 0 < D.q1 ∧ 0 < spr D ∧ 0 < D.t ∧ 0 < D.dl ∧
    D.dl < D.d0

/-! ### Part 2: case B is empty under C12346 -/

noncomputable def b7mB (D : P1Data) (Z : ZRow) : ℝ := -Z.z11 / ((D.s - 1) * D.β ^ 2)
noncomputable def b7mha (D : P1Data) (Z : ZRow) : ℝ :=
  (D.t * b7mB D Z - Z.z33) / (D.d0 - D.dl)
noncomputable def b7M22 (D : P1Data) (Z : ZRow) : ℝ :=
  Z.z22 + b7mB D Z * ((D.s - 1) * D.α ^ 2)
noncomputable def b7M23 (D : P1Data) (Z : ZRow) : ℝ :=
  (D.t - D.s + 1) * D.α * b7mB D Z - D.c3 * b7mha D Z - Z.z23
noncomputable def b7H23s (D : P1Data) (Z : ZRow) : ℝ :=
  (D.t * b7M22 D Z - (D.s - 1) * D.α * b7M23 D Z) / ((D.s - 1) * D.α)
/-- Branch 2b multipliers (`mu_21 = 0`). -/
noncomputable def b7m43b (D : P1Data) (Z : ZRow) : ℝ := b7M22 D Z / ((D.s - 1) * D.α)
noncomputable def b7m60b (D : P1Data) (Z : ZRow) : ℝ :=
  -(Z.z12 - 2 * b7mB D Z * ((D.s - 1) * D.α * D.β) + b7m43b D Z * ((D.s - 1) * D.β))
/-- Branch 2a multipliers (`mu_56 = 0`). -/
noncomputable def b7DP (D : P1Data) : ℝ := (D.s - 1) * D.α * spr D + D.t * sL1 D
noncomputable def b7m21a (D : P1Data) (Z : ZRow) : ℝ :=
  (D.t * b7M22 D Z - (D.s - 1) * D.α * b7M23 D Z) / b7DP D
noncomputable def b7m43a (D : P1Data) (Z : ZRow) : ℝ :=
  (spr D * b7M22 D Z + sL1 D * b7M23 D Z) / b7DP D
noncomputable def b7m60a (D : P1Data) (Z : ZRow) : ℝ :=
  -(Z.z12 - 2 * b7mB D Z * ((D.s - 1) * D.α * D.β) + b7m43a D Z * ((D.s - 1) * D.β)
    + b7m21a D Z * sdf D)

/-! ### Seam level: case B -/

/-- The sign literals of the case-B certificates (both branches, selected by `H23_s`). -/
def B7Lits (D : P1Data) (F0 F1 : ℝ) : Prop :=
  C12Pos D F0 F1 ∧
  (0 < b7H23s D (zC12 D F0 F1) →
    0 < b7DP D ∧ 0 ≤ b7m43a D (zC12 D F0 F1) ∧ 0 < b7m60a D (zC12 D F0 F1)) ∧
  (b7H23s D (zC12 D F0 F1) ≤ 0 →
    0 ≤ b7m43b D (zC12 D F0 F1) ∧ 0 < b7m60b D (zC12 D F0 F1))

/-! ### Satisfiability at exact shapes (frame coordinates `x1 = 0, x0 = e0, x2 = e1, x6 = e2`) -/

example : -- T6 s208seamR6P9001_000428
    let p : ℝ := 2022656533576886831079 / 1858990410290000000000
    let q : ℝ := 2364770792627473192949 / 1858990410290000000000
    let r : ℝ := 26166647976208339565301 / 4647476025725000000000
    let a : ℝ := 126913 / 200000
    let b : ℝ := 20803 / 200000
    let c : ℝ := 1466947 / 500000
    let d : ℝ := 275041 / 250000
    let e : ℝ := 121089 / 500000
    let f : ℝ := 518277 / 1000000
    let s : ℝ := 53627 / 50000
    let t : ℝ := 2672474000000 / 557697123087
    let β : ℝ := 9294952051450000 / 24312857873262183
    let α : ℝ := 6332683961600000 / 8104285957754061
    let F0 : ℝ := 477566497699767 / 390625000000000
    let F1 : ℝ := 52333726406931402498283964313 / 9294952051450000000000000000
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    (let D := ofFrame p q r d e f s t β α; C12Pos D F0 F1 ∧ 0 < sKf D ∧ 0 < sKe D ∧ 0 < sa1 D ∧ y6det D (zC12 D F0 F1) ≠ 0 ∧ D.c3 ≠ 0 ∧ 0 ≤ y6O D (zC12 D F0 F1) ∧ 0 ≤ y6C D (zC12 D F0 F1) ∧ 0 ≤ y6mha D (zC12 D F0 F1) ∧ 0 < y6mH D (zC12 D F0 F1)) := by
  intro p q r a b c d e f s t β α F0 F1
  simp only [C12Pos, B7Lits, Y6Lits, zC12, y6det, y6O, y6C, y6mha, y6mH, y6m21, y6kO, y6kC, y6AO, y6AC, y6phi, b7mB, b7mha, b7M22, b7M23, b7H23s, b7m43a, b7m43b, b7m60a, b7m60b, b7m21a, b7DP, x5kap, x5W, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, sdf, sL1, spr, sKe, sKf, skB, sa1, cpC11, p, q, r, d, e, f, s, t, β, α, F0, F1]
  norm_num

example : -- B7 s208seamR6M7312_001476
    let p : ℝ := 5100572446646185094051 / 5479779304820000000000
    let q : ℝ := 71720809935888931644603 / 54797793048200000000000
    let r : ℝ := 154525136291819402034249 / 27398896524100000000000
    let a : ℝ := 59407 / 100000
    let b : ℝ := 112871 / 1000000
    let c : ℝ := 1403693 / 500000
    let d : ℝ := 271573 / 250000
    let e : ℝ := 257061 / 1000000
    let f : ℝ := 264031 / 500000
    let s : ℝ := 229173 / 200000
    let t : ℝ := 1257163500000 / 273988965241
    let β : ℝ := 54797793048200000 / 149932373131175693
    let α : ℝ := 111867772691600000 / 149932373131175693
    let F0 : ℝ := 64092682677630117 / 50000000000000000
    let F1 : ℝ := 77196163458054346454457309449 / 13699448262050000000000000000
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    (let D := ofFrame p q r d e f s t β α; B7Lits D F0 F1) := by
  intro p q r a b c d e f s t β α F0 F1
  simp only [C12Pos, B7Lits, Y6Lits, zC12, y6det, y6O, y6C, y6mha, y6mH, y6m21, y6kO, y6kC, y6AO, y6AC, y6phi, b7mB, b7mha, b7M22, b7M23, b7H23s, b7m43a, b7m43b, b7m60a, b7m60b, b7m21a, b7DP, x5kap, x5W, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, sdf, sL1, spr, sKe, sKf, skB, sa1, cpC11, p, q, r, d, e, f, s, t, β, α, F0, F1]
  norm_num

example : -- B7 s208seamR6P9001_000046
    let p : ℝ := 13911956464070256246323 / 12529610315800000000000
    let q : ℝ := 1343971476449889754693 / 1027017239000000000000
    let r : ℝ := 339978700929545294727087 / 62648051579000000000000
    let a : ℝ := 119497 / 200000
    let b : ℝ := 112547 / 1000000
    let c : ℝ := 2786493 / 1000000
    let d : ℝ := 1140119 / 1000000
    let e : ℝ := 74237 / 250000
    let f : ℝ := 583463 / 1000000
    let s : ℝ := 1113121 / 1000000
    let t : ℝ := 249652500000 / 62648051579
    let β : ℝ := 1027017239000000 / 2816194456092919
    let α : ℝ := 138706973521500000 / 171787861821668059
    let F0 : ℝ := 308795290146451203 / 200000000000000000
    let F1 : ℝ := 10844706789159785383678435019 / 1957751611843750000000000000
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f) ∧
    (let D := ofFrame p q r d e f s t β α; B7Lits D F0 F1) := by
  intro p q r a b c d e f s t β α F0 F1
  simp only [C12Pos, B7Lits, Y6Lits, zC12, y6det, y6O, y6C, y6mha, y6mH, y6m21, y6kO, y6kC, y6AO, y6AC, y6phi, b7mB, b7mha, b7M22, b7M23, b7H23s, b7m43a, b7m43b, b7m60a, b7m60b, b7m21a, b7DP, x5kap, x5W, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23, sdf, sL1, spr, sKe, sKf, skB, sa1, cpC11, p, q, r, d, e, f, s, t, β, α, F0, F1]
  norm_num

end Minimality.Seam321
