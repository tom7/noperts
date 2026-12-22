module

public import Minimality.SeamStarB
public import Minimality.SeamCertsC12
public import Minimality.SeamRowC05264

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.Seam336

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.Seam311
  Minimality.Seam316 Minimality.Seam321 Minimality.Seam333

/-! ### Generic triangular certificate for `F3 = {h5, h60, h43, B, S225, C12346}` -/

/-- Hat functional killing `B` and `h43` (slots 33 and 23). -/
noncomputable def f3c1 (D : P1Data) : ℝ := D.t / ((D.s - 1) * D.β ^ 2)
noncomputable def f3c2 (D : P1Data) : ℝ := D.t / ((D.s - 1) * D.α)
noncomputable def f3c3 (D : P1Data) : ℝ := -D.α / D.β ^ 2
noncomputable def f3h33 (D : P1Data) (a11 a33 : ℝ) : ℝ := a33 + f3c1 D * a11
noncomputable def f3h23 (D : P1Data) (a11 a22 a23 : ℝ) : ℝ := a23 + f3c2 D * a22 + f3c3 D * a11

noncomputable def f3Δ (D : P1Data) (Rs Rc : ZRow) : ℝ :=
  f3h33 D Rs.z11 Rs.z33 * f3h23 D Rc.z11 Rc.z22 Rc.z23
    - f3h23 D Rs.z11 Rs.z22 Rs.z23 * f3h33 D Rc.z11 Rc.z33
noncomputable def f3nS (D : P1Data) (T : TS) (Rc : ZRow) : ℝ :=
  f3h33 D T.T11 T.T33 * f3h23 D Rc.z11 Rc.z22 Rc.z23
    - f3h23 D T.T11 T.T22 T.T23 * f3h33 D Rc.z11 Rc.z33
noncomputable def f3nC (D : P1Data) (T : TS) (Rs : ZRow) : ℝ :=
  f3h33 D Rs.z11 Rs.z33 * f3h23 D T.T11 T.T22 T.T23
    - f3h23 D Rs.z11 Rs.z22 Rs.z23 * f3h33 D T.T11 T.T33
noncomputable def f3mS (D : P1Data) (T : TS) (Rs Rc : ZRow) : ℝ := f3nS D T Rc / f3Δ D Rs Rc
noncomputable def f3mC (D : P1Data) (T : TS) (Rs Rc : ZRow) : ℝ := f3nC D T Rs / f3Δ D Rs Rc
noncomputable def f3mB (D : P1Data) (T : TS) (Rs Rc : ZRow) : ℝ :=
  (T.T11 - f3mS D T Rs Rc * Rs.z11 - f3mC D T Rs Rc * Rc.z11) / ((D.s - 1) * D.β ^ 2)
noncomputable def f3m43 (D : P1Data) (T : TS) (Rs Rc : ZRow) : ℝ :=
  ((D.s - 1) * D.α ^ 2 * f3mB D T Rs Rc + f3mS D T Rs Rc * Rs.z22 + f3mC D T Rs Rc * Rc.z22
    - T.T22) / ((D.s - 1) * D.α)
noncomputable def f3m60 (D : P1Data) (T : TS) (Rs Rc : ZRow) : ℝ :=
  T.T12 + 2 * (D.s - 1) * D.α * D.β * f3mB D T Rs Rc - (D.s - 1) * D.β * f3m43 D T Rs Rc
    - f3mS D T Rs Rc * Rs.z12 - f3mC D T Rs Rc * Rc.z12

/-- Sign literals of `F3`. -/
def F3Lits (D : P1Data) (T : TS) (Rs Rc : ZRow) : Prop :=
  0 < D.dl ∧ 0 < f3Δ D Rs Rc ∧ 0 ≤ f3nS D T Rc ∧ 0 ≤ f3nC D T Rs ∧ 0 ≤ f3mB D T Rs Rc ∧
    0 ≤ f3m43 D T Rs Rc ∧ 0 < f3m60 D T Rs Rc

/-! ### The S225 row in the `H`-basis -/

/-- Frame vector `σ0 E0 + σ1 E1 + σ2 E2` times `Δ`, in the basis `v1 v2 v3`. -/
noncomputable def fh1 (d e f σ0 σ1 σ2 : ℝ) : ℝ := e * σ0 - (d + f - 1) * σ1 + e * σ2
noncomputable def fh2 (p q r d e f σ0 σ1 σ2 : ℝ) : ℝ :=
  fL0 q r e f * σ0 + fL1 p r d f * σ1 + fL2 p q d e * σ2
noncomputable def fh3 (p q r σ0 σ1 σ2 : ℝ) : ℝ := -(q - 1) * σ0 + (p + r) * σ1 - (q - 1) * σ2

/-- The row `Δ² * Hf(σ, ρ)`: `sym(σ^ ⊗ ρ^)` in the `H`-slots (`H13` dropped). -/
noncomputable def f3Rs (p q r d e f σ0 σ1 σ2 ρ0 ρ1 ρ2 : ℝ) : ZRow where
  z11 := fh1 d e f σ0 σ1 σ2 * fh1 d e f ρ0 ρ1 ρ2
  z22 := fh2 p q r d e f σ0 σ1 σ2 * fh2 p q r d e f ρ0 ρ1 ρ2
  z33 := fh3 p q r σ0 σ1 σ2 * fh3 p q r ρ0 ρ1 ρ2
  z12 := fh1 d e f σ0 σ1 σ2 * fh2 p q r d e f ρ0 ρ1 ρ2
    + fh2 p q r d e f σ0 σ1 σ2 * fh1 d e f ρ0 ρ1 ρ2
  z23 := fh2 p q r d e f σ0 σ1 σ2 * fh3 p q r ρ0 ρ1 ρ2
    + fh3 p q r σ0 σ1 σ2 * fh2 p q r d e f ρ0 ρ1 ρ2

section vec
variable (E0 E1 E2 v1 v2 v3 : ℝ³) (p q r d e f σ0 σ1 σ2 : ℝ)
  (hv1 : v1 = p • E0 + (q - 1) • E1 + r • E2) (hv2 : v2 = E0 - E2)
  (hv3 : v3 = (d - 1) • E0 + e • E1 + f • E2)

end vec

/-! ### Frame-level assembly -/

noncomputable abbrev yF (x : Fin 7 → ℝ³) := frameY x 1 0 2 6

/-! ### Satisfiability at an exact shape (s208seamR6C105_011597, one of the 16 `S*`-failing shapes) -/

set_option maxHeartbeats 4000000 in
example :
    let p : ℝ := 11106911176203679301161 / 11133758901300000000000
    let q : ℝ := 9177558808447635430639 / 2226751780260000000000
    let r : ℝ := 7677632447837352222233 / 1590536985900000000000
    let a : ℝ := 958703 / 1000000
    let b : ℝ := 472697 / 200000
    let c : ℝ := 4451513 / 1000000
    let d : ℝ := 1005477 / 1000000
    let e : ℝ := 210349 / 1000000
    let f : ℝ := 10171 / 1000000
    let s : ℝ := 106699 / 100000
    let t : ℝ := 846712625000 / 111337589013
    let β : ℝ := 11133758901300000 / 14704571910098087
    let α : ℝ := 11714165882375000 / 14704571910098087
    let F1 : ℝ := d * r - f * p
    let D := ofFrame p q r d e f s t β α
    let F0 : ℝ := -D.c3
    let DD : ℝ := d * (q + r - 1) + p * (1 - e - f)
    let σ0 : ℝ := a * (d + e + f - 1)
    let σ1 : ℝ := (d + e - 1) * (b + c - 1) - a * f
    let σ2 : ℝ := f * (a + b + c - 1)
    let Rs := f3Rs p q r d e f σ0 σ1 σ2 0 (DD - F1) F1
    let Rc := zC12 D F0 F1
    (p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f) ∧
    (a - 1 = β * p - α ∧ b = β * (q - 1) ∧ c = β * r + α) ∧
    (1 < s ∧ 0 < t ∧ 0 < β ∧ 0 < α ∧ 1 < d ∧ 1 < q ∧ 0 < e ∧ 0 < f ∧ p < d ∧ F0 < F1) ∧
    (F3Lits D (p2T D (D.dl * β) (D.dl * (1 - α)) 0) Rs Rc ∧
     F3Lits D (p2T D (D.dl * (s * β)) (D.dl * (1 - s * α)) (D.dl * t)) Rs Rc) := by
  intro p q r a b c d e f s t β α F1 D F0 DD σ0 σ1 σ2 Rs Rc
  simp only [F3Lits, f3Δ, f3nS, f3nC, f3mB, f3m43, f3m60, f3mS, f3mC, f3h33, f3h23, f3c1, f3c2,
    f3c3, f3Rs, fh1, fh2, fh3, zC12, p2T, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0,
    sdf, sL1, spr, Rs, Rc, D, F0, F1, DD, σ0, σ1, σ2, p, q, r, a, b, c, d, e, f, s, t, β, α]
  norm_num

end Minimality.Seam336
