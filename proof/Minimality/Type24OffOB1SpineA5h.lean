module
public import MathlibSubset
public import Minimality.Type24OffOB1SpineA5b
public import Minimality.Type24OffOB1SpineA5d

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0a locus, part h (job SPINEA5L)

nopert229 notes/SPINEA5-SPEC.md, section SPINEA5L.  Closed form for the depth letter `z6 < z2`
(`d = x 3 - x 6`, `z v = ⟪x v, d⟫`): with `x 2 - x 6 = α e4 + β e5`, `x 3 - x 6 = D1 e4 + D2 e5 + k n`, `n ⟂ e4, e5`,
  `⟪e5,e5⟫ ⟪x2 - x6, d⟫ = (-α)(-D1)(⟪e4,e4⟫⟪e5,e5⟫ - ⟪e4,e5⟫²) + ⟪x2 - x6, e5⟫ ⟪d, e5⟫`  (`spa5_w_ident`),
so `z6 < z2` follows from `α < 0`, `u > 1 ≥ s`, the Mid chain along `e5` and `z0 < z5` (`spa5_w_mid`, `spa5_w_geom`).
* `spa5_v1_up_geom''`: the V1 UP cell of the S3 sliver, `spa5_v1_up_geom'` without the depth-letter hypotheses
  (all derived).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Satisfiable instance: e4 = (1,0,0), e5 = (0,1,0), n = (0,0,1), al = -1, be = 0, D1 = -1, D2 = 1, k = 0. -/
example : ∃ (e4 e5 n : ℝ³), ⟪n, e4⟫ = 0 ∧ ⟪n, e5⟫ = 0 ∧ 0 < ⟪(-1 : ℝ) • e4 + (0 : ℝ) • e5, (-1 : ℝ) • e4 + (1 : ℝ) • e5 + (0 : ℝ) • n⟫ := by
  refine ⟨!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], ?_, ?_, ?_⟩ <;>
    simp [PiLp.inner_apply, Fin.sum_univ_three]

/-- Vector form of `u > 1` (copy of the front part of `spa5_U1_vec`). -/
private theorem spa5_u_vec {n e4 e5 p : ℝ³} {α β : ℝ} (h4 : ⟪n, e4⟫ = 0) (h5 : ⟪n, e5⟫ = 0)
    (hD : det3 e4 e5 p ≠ 0) (hnp : ⟪n, p⟫ ≠ 0) (hq : 0 < ⟪e5, e5⟫)
    (hmid : 0 < ⟪e4 - p, e5⟫ ∨ (⟪e4 - p, e5⟫ = 0 ∧ 0 < ⟪e4 - p, e4⟫))
    (hcq : 0 ≤ ⟪e5 - e4, e5⟫) (h52 : 0 ≤ ⟪p + (α • e4 + β • e5) - e5, e5⟫) (hs : α + β < 0)
    (hpair : ¬ 0 < ⟪n, cross (e5 - e4) (p - e4)⟫ * ⟪n, cross (e5 - e4) (p + (α • e4 + β • e5) - e4)⟫) :
    ∃ u v : ℝ, 1 < u ∧ ⟪e4, p⟫ = u * ⟪e4, e4⟫ + v * ⟪e4, e5⟫ ∧ ⟪e5, p⟫ = u * ⟪e4, e5⟫ + v * ⟪e5, e5⟫ := by
  have hK : det3 e4 e5 n ≠ 0 := by
    intro h0
    have e := Minimality.T24.Cell.det3_mul_inner_of_perp n e4 e5 n p h4 h5
    simp only [spa5_split_det3] at e
    rw [h0, zero_mul] at e
    have hnn : ⟪n, n⟫ = 0 := by
      rcases mul_eq_zero.1 e with h | h
      · exact absurd h hD
      · exact h
    exact hnp (by rw [inner_self_eq_zero.1 hnn]; simp)
  obtain ⟨u, v, ha, hb, hA1, hA2⟩ := spa5_decomp (p := p) h4 h5 hK
  have hA2 := hA2 α β
  have hKK : 0 < det3 e4 e5 n * det3 e4 e5 n := mul_self_pos.2 hK
  rw [hA1, hA2] at hpair
  have hx : 0 ≤ u + v - 1 := by
    by_contra hneg
    push Not at hneg
    apply hpair
    have : 0 < (u + v - 1) * (u + v - 1 + α + β) := by nlinarith
    nlinarith [mul_pos this hKK]
  have c1 : ⟪e5, e4⟫ = ⟪e4, e5⟫ := real_inner_comm _ _
  have c2 : ⟪p, e5⟫ = ⟪e5, p⟫ := real_inner_comm _ _
  have c3 : ⟪p, e4⟫ = ⟪e4, p⟫ := real_inner_comm _ _
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at hmid hcq h52
  exact ⟨u, v, spa5_u_gt_one (g := ⟪e4, e4⟫) (c := ⟪e4, e5⟫) (q := ⟪e5, e5⟫) (a := ⟪e4, p⟫) (b := ⟪e5, p⟫)
    (al := α) (be := β) hq (by linarith) (by
      rcases hmid with h | ⟨h, -⟩ <;> linarith)
    (by
      rcases hmid with h | ⟨h, h'⟩
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, by linarith⟩)
    (by linarith) hs ha hb hx, ha, hb⟩

/-- Geometric `u > 1` with the decomposition of `⟪e4, x6 - x0⟫`, `⟪e5, x6 - x0⟫`. -/
theorem spa5_u_geom {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) :
    ∃ u v : ℝ, 1 < u ∧ ⟪x 4 - x 0, x 6 - x 0⟫ = u * ⟪x 4 - x 0, x 4 - x 0⟫ + v * ⟪x 4 - x 0, x 5 - x 0⟫ ∧
      ⟪x 5 - x 0, x 6 - x 0⟫ = u * ⟪x 4 - x 0, x 5 - x 0⟫ + v * ⟪x 5 - x 0, x 5 - x 0⟫ := by
  obtain ⟨hPO, hm, h45, h25, hq⟩ := spa5_mid_fwd hT hn
  have hs := spa5_sum_neg F hd hT.1.1
  have hpos := spa5_Om_D_pos F
  have h4 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have h5 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have hr : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have hnp : ⟪F.N 3, x 6 - x 0⟫ ≠ 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith
  have hD : det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0 := fun h => by rw [h, mul_zero] at hpos; exact lt_irrefl _ hpos
  have e46 : x 4 - x 6 = (x 4 - x 0) - (x 6 - x 0) := by abel
  have e54 : x 5 - x 4 = (x 5 - x 0) - (x 4 - x 0) := by abel
  have e64 : x 6 - x 4 = (x 6 - x 0) - (x 4 - x 0) := by abel
  have e24 : x 2 - x 4 = (x 6 - x 0) + (α • (x 4 - x 0) + β • (x 5 - x 0)) - (x 4 - x 0) := by
    rw [← hd]; abel
  have e25 : x 2 - x 5 = (x 6 - x 0) + (α • (x 4 - x 0) + β • (x 5 - x 0)) - (x 5 - x 0) := by
    rw [← hd]; abel
  have hm' : 0 < ⟪(x 4 - x 0) - (x 6 - x 0), x 5 - x 0⟫ ∨ (⟪(x 4 - x 0) - (x 6 - x 0), x 5 - x 0⟫ = 0 ∧
      0 < ⟪(x 4 - x 0) - (x 6 - x 0), x 4 - x 0⟫) := by
    rw [← e46]; exact hm
  refine spa5_u_vec h4 h5 hD hnp hq hm' (by rw [← e54]; exact h45) (by rw [← e25]; exact h25) hs ?_
  intro hlt
  apply hPO
  left
  rw [e54, e64, e24]
  exact hlt

end Minimality.T24.OSpec
