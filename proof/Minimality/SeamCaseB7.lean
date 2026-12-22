module
public import Minimality.SeamRouteFrame
public import Minimality.Type24A1Tie
public import Minimality.MidG0SeamS
public import Minimality.SeamInstances
public import Minimality.TailRowsE
public import Minimality.TailFlipFacet
public import Minimality.TailLam2Neg
public import Minimality.SeamView53Lits
public import Minimality.SeamF3B
public import Minimality.SeamRowC12346

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.Seam341

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.MidQuad
  Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly
  Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0 Minimality.MidG0Seam
  Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.EdgeTieBridge
  Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute2 Minimality.T24.ResidueRows
  Minimality.TailFlipFacet Minimality.SeamRoute3 Minimality.Seam311 Minimality.Seam316
  Minimality.T24.A1 Minimality.Seam321 Minimality.Seam333 Minimality.Seam336

/-! ### 1. The exact identity for `m60` -/

structure Pk (D : P1Data) : Prop where
  hs : 1 < D.s
  hβ : 0 < D.β
  hα : 0 < D.α
  ht : 1 < D.t
  he : 0 < D.e
  hq1 : 0 < D.q1
  hdl : 0 < D.dl
  hdd : 0 < D.d0 - D.dl
  hc6 : 0 < D.c6
  hc6' : D.c6 = D.dl * (1 - D.s * D.β)
  hKe : 0 < sKe D
  hL0 : 0 ≤ D.L0
  hL2 : D.L2 ≤ 0

theorem Pk.s1 {D : P1Data} (k : Pk D) : 0 < D.s - 1 := sub_pos.2 k.hs

/-! ### 2. Sign facts for the multipliers -/

/-! ### 3. Frame layer -/

theorem coords3_eq {E0 E1 E2 : ℝ³} (hΔ : 0 < Minimality.Split.det3 E0 E1 E2)
    {u0 u1 u2 w0 w1 w2 : ℝ}
    (h : u0 • E0 + u1 • E1 + u2 • E2 = w0 • E0 + w1 • E1 + w2 • E2) :
    u0 = w0 ∧ u1 = w1 ∧ u2 = w2 := by
  have h0 := congrArg (fun v : ℝ³ => v 0) h
  have h1 := congrArg (fun v : ℝ³ => v 1) h
  have h2 := congrArg (fun v : ℝ³ => v 2) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1 h2
  unfold Minimality.Split.det3 at hΔ
  have hne : (E0 1 * E1 2 - E0 2 * E1 1) * E2 0 + (E0 2 * E1 0 - E0 0 * E1 2) * E2 1
      + (E0 0 * E1 1 - E0 1 * E1 0) * E2 2 ≠ 0 := hΔ.ne'
  refine ⟨?_, ?_, ?_⟩
  · refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right hne)
    linear_combination (E1 1 * E2 2 - E1 2 * E2 1) * h0 + (E1 2 * E2 0 - E1 0 * E2 2) * h1
      + (E1 0 * E2 1 - E1 1 * E2 0) * h2
  · refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right hne)
    linear_combination (E2 1 * E0 2 - E2 2 * E0 1) * h0 + (E2 2 * E0 0 - E2 0 * E0 2) * h1
      + (E2 0 * E0 1 - E2 1 * E0 0) * h2
  · refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right hne)
    linear_combination (E0 1 * E1 2 - E0 2 * E1 1) * h0 + (E0 2 * E1 0 - E0 0 * E1 2) * h1
      + (E0 0 * E1 1 - E0 1 * E1 0) * h2

theorem c6_id {p q r d e f s β α t : ℝ} (hR1 : p - 1 = s * (β * p - α) + t * (d - 1))
    (hR2 : q = s * (β * (q - 1)) + t * e) (hR3 : r = s * (α + β * r) + t * f) :
    d + e + f - 1 = (e * (p + r) - (q - 1) * (d + f - 1)) * (1 - s * β) := by
  first
  | linear_combination e * hR1 - (d + f - 1) * hR2 + e * hR3
  | linear_combination (-e) * hR1 + (d + f - 1) * hR2 - e * hR3

/-! ### 4. Case-B route with the `S*` literals reduced to `Nn > 0`, `L2 <= 0` and two guards -/

/-! ### Satisfiability (shape of `SeamStarB`): `L2 <= 0`, `Nn > 0` (5 facts), guards. -/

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
     D.dl < D.d0 ∧ D.L2 ≤ 0 ∧ 0 < stNn D (p2T D D.dl 0 0) ∧
     0 < stNn D (p2T D (D.dl * (1 + (1 - s) * β)) (D.dl * ((s - 1) * α)) (D.dl * (-t))) ∧
     0 ≤ sth0 D (p2T D (D.dl * (1 + (1 - s) * β)) (D.dl * ((s - 1) * α)) (D.dl * (-t))) ∧
     0 < stNn D (p2T D D.e D.L2 (-D.q1)) ∧ 0 ≤ sth0 D (p2T D D.e D.L2 (-D.q1)) ∧
     0 < stNn D (p2T D (D.dl * (s * β)) (D.dl * (1 - s * α)) (D.dl * t)) ∧
     0 < stNn D (p2T D (D.dl * β) (D.dl * (1 - α)) 0)) := by
  intro p q r a b c d e f s t β α
  simp only [stNn, sth0, stc0, stm0, p2T, ofFrame, fDl, fL0, fL1, fL2, P1Data.L0, TS.T11, TS.T22, TS.T33,
    TS.T12, TS.T23, P1Data.T11, P1Data.T22, P1Data.T33, P1Data.T12, P1Data.T23,
    sdf, sL1, spr, sKe, sKf, skB, p, q, r, a, b, c, d, e, f, s, t, β, α]
  norm_num

end Minimality.Seam341
