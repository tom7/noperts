module

public import Minimality.Type24OffOB1SpineA5n

/-!
# Type 24 off-`OB1`: wiring the A5 / S3 cell into the J0a residue (job SPA5-WIRE)

* `spa5w_letters`: from `ResJ0aT` and `¬Q45S2AdjJ0`, S3, the plane decomposition of `x 2 - x 6`, the frame of `x 1` and
  the N3-offset crossing;
* `spa5w_cell`: `spa5r_cell` with those derived;
* `spa5w_resJ0aU`, `spa5w_resJ0aF`: the J0a residue (with `hdec ht hst` from `Q45ResWF`, corner signs `h4 h5`,
  `0 < omega3 x`) gives `Q45S2AdjJ0 x e5 e4 ∨ Gen.LexAny F`; the S2adj case is left to its own job.
The J0c mirror is not wired yet (no `pi24` transports for the J0 letters; `Q45S4LocusJ0` is not `pi24`-symmetric).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45 Minimality.T24.A19 Minimality.T24.M4
open Minimality.T24.ViewGen Minimality.LexCell

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Triple-product literal of the far pair vs a chord end, in the frame `e4 e5 n`. -/
theorem spa5w_lit {n e4 e5 : ℝ³} {u v h α β : ℝ} :
    ⟪n, cross (α • e4 + β • e5) (e4 - (u • e4 + v • e5 + h • n))⟫ = (α * (-v) - β * (1 - u)) * det3 e4 e5 n ∧
    ⟪n, cross (α • e4 + β • e5) (e5 - (u • e4 + v • e5 + h • n))⟫ = (α * (1 - v) + β * u) * det3 e4 e5 n := by
  constructor <;>
  · simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp
    ring

/-- **Real core of the crossing**: `m1 m2 ≥ 0` and `α + β ≠ 0` give `lam, mu` with `mu ∈ [0,1]` on the line. -/
theorem spa5w_core {u v α β : ℝ} (hS : α + β ≠ 0) (hm : 0 ≤ (α * v + β * (1 - u)) * (α * (1 - v) + β * u)) :
    ∃ lam mu : ℝ, 0 ≤ mu ∧ mu ≤ 1 ∧ u + lam * α = 1 - mu ∧ v + lam * β = mu := by
  refine ⟨(1 - u - v) / (α + β), (α * v + β * (1 - u)) / (α + β), ?_, ?_, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have h1 : (α * v + β * (1 - u)) / (α + β) * (1 - (α * v + β * (1 - u)) / (α + β)) =
        (α * v + β * (1 - u)) * (α * (1 - v) + β * u) / (α + β) ^ 2 := by field_simp; ring
    have h2 : 0 ≤ (α * v + β * (1 - u)) / (α + β) * (1 - (α * v + β * (1 - u)) / (α + β)) := by
      rw [h1]; positivity
    nlinarith
  · by_contra hc
    push Not at hc
    have h1 : (α * v + β * (1 - u)) / (α + β) * (1 - (α * v + β * (1 - u)) / (α + β)) =
        (α * v + β * (1 - u)) * (α * (1 - v) + β * u) / (α + β) ^ 2 := by field_simp; ring
    have h2 : 0 ≤ (α * v + β * (1 - u)) / (α + β) * (1 - (α * v + β * (1 - u)) / (α + β)) := by
      rw [h1]; positivity
    nlinarith
  · field_simp; ring
  · field_simp; ring

end Minimality.T24.OSpec
