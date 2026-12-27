module
public import Minimality.SignCore.Core18
public import Minimality.CaseC18E

@[expose] public section

/-!
# Type 18: the exceptions of the core

`TowerPos x nD nE` (`nD`, `nE` normals of the facets `0356`, `1245`): the facet `1425` is a rectangle, the edges `01` and `26`
are perpendicular to it, the line of the planes `0356`, `1245` is orthogonal to `35` and `45`, and `x 0`, `x 6` lie behind `x 3`
seen from `x 5` along `35`.  At these positions no view of the core works.  `hasInwardMotion_of_towerPos`: they are the normalised
family of `Frame7.rupert_of_EFam` (Theorem E*).
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.SignCore
open Minimality.CaseC18 (Frame7)
namespace Minimality.H18.SAT
variable {x : Fin 7 → ℝ³}

/-- `1425` is a rectangle, `01` and `26` are perpendicular to it, the line `nD × nE` is orthogonal to `35` and `45`, and the
projections of `x 0` and `x 6` to the line `35` lie on the side of `x 5` from `x 3`. -/
def TowerPos (x : Fin 7 → ℝ³) (nD nE : ℝ³) : Prop :=
  ⟪x 1 - x 4, x 1 - x 5⟫ = 0 ∧ ⟪x 2 - x 4, x 2 - x 5⟫ = 0 ∧ ⟪x 1 - x 4, x 2 - x 4⟫ = 0 ∧
    ⟪x 0 - x 1, x 1 - x 4⟫ = 0 ∧ ⟪x 0 - x 1, x 1 - x 5⟫ = 0 ∧ ⟪x 2 - x 4, x 2 - x 6⟫ = 0 ∧ ⟪x 2 - x 5, x 2 - x 6⟫ = 0 ∧
    ⟪x 3 - x 5, cross nD nE⟫ = 0 ∧ ⟪x 4 - x 5, cross nD nE⟫ = 0 ∧
    ⟪x 0 - x 3, x 3 - x 5⟫ < 0 ∧ 0 < ⟪x 3 - x 5, x 3 - x 6⟫

/-- **The tower positions have an inward motion**: `x` is in the family of `Frame7.rupert_of_EFam`. -/
theorem hasInwardMotion_of_towerPos (hx : Function.Injective x) {nA nD nE : ℝ³}
    (hA : ∀ i ∈ ({1, 4} : Finset (Fin 7)), ⟪nA, x i - x 0⟫ = 0) (hA3 : ⟪nA, x 3 - x 0⟫ < 0) (hA5 : ⟪nA, x 5 - x 0⟫ < 0)
    (hD : ∀ i ∈ ({0, 3, 6} : Finset (Fin 7)), ⟪nD, x i - x 5⟫ = 0) (hD1 : ⟪nD, x 1 - x 5⟫ < 0)
    (hE : ∀ i ∈ ({1, 2, 4} : Finset (Fin 7)), ⟪nE, x i - x 5⟫ = 0)
    (hE' : ∀ i ∈ ({0, 3, 6} : Finset (Fin 7)), ⟪nE, x i - x 5⟫ < 0) (h : TowerPos x nD nE) : HasInwardMotion (univ.image x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have A1 := hA 1 (by decide); have A4 := hA 4 (by decide)
  have D0 := hD 0 (by decide); have D3 := hD 3 (by decide); have D6 := hD 6 (by decide)
  have E1 := hE 1 (by decide); have E2 := hE 2 (by decide); have E4 := hE 4 (by decide)
  have E0 := hE' 0 (by decide); have E3 := hE' 3 (by decide); have E6 := hE' 6 (by decide)
  clear hA hD hE hE'
  have np : x 1 - x 5 ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
  have nq : x 2 - x 5 ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
  have nu2 : x 4 - x 5 ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
  have hN : nE ≠ 0 := by rintro rfl; simp at E3
  have hNN : 0 < ⟪nE, nE⟫ := real_inner_self_pos.2 hN
  obtain ⟨p, hp⟩ : ∃ p, p = x 1 - x 5 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x 2 - x 5 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = x 3 - x 5 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = x 4 - x 5 := ⟨_, rfl⟩
  -- the rectangle: `w = p + q`, `p ⟂ q`
  have hz : w - p - q = 0 := by
    have k1 : w - p - q = -(x 1 - x 4) - (x 2 - x 5) := by rw [hw, hp, hq]; abel
    have k2 : w - p - q = -(x 2 - x 4) - (x 1 - x 5) := by rw [hw, hp, hq]; abel
    have e24 : x 2 - x 5 = (x 2 - x 4) + (x 4 - x 1) + (x 1 - x 5) := by abel
    have e15 : x 1 - x 5 = (x 1 - x 4) + (x 4 - x 2) + (x 2 - x 5) := by abel
    have s1 : ⟪x 2 - x 5, x 1 - x 4⟫ = -⟪x 1 - x 4, x 1 - x 4⟫ := by
      have t : x 4 - x 1 = -(x 1 - x 4) := by abel
      rw [e24, inner_add_left, inner_add_left, real_inner_comm, h3, t, inner_neg_left, real_inner_comm (x 1 - x 4) (x 1 - x 5), h1]
      ring
    have s2 : ⟪x 1 - x 5, x 2 - x 4⟫ = -⟪x 2 - x 4, x 2 - x 4⟫ := by
      have t : x 4 - x 2 = -(x 2 - x 4) := by abel
      rw [e15, inner_add_left, inner_add_left, h3, t, inner_neg_left, real_inner_comm (x 2 - x 4) (x 2 - x 5), h2]
      ring
    refine eq_zero_of_orth3 (sub_ne_zero.2 (hx.ne (by decide : (1 : Fin 7) ≠ 4))) (sub_ne_zero.2 (hx.ne (by decide : (2 : Fin 7) ≠ 4)))
      hN h3 ?_ ?_ ?_ ?_ ?_
    · have t : x 1 - x 4 = (x 1 - x 5) - (x 4 - x 5) := by abel
      rw [real_inner_comm, t, inner_sub_right, E1, E4, sub_zero]
    · have t : x 2 - x 4 = (x 2 - x 5) - (x 4 - x 5) := by abel
      rw [real_inner_comm, t, inner_sub_right, E2, E4, sub_zero]
    · rw [k1, inner_sub_left, inner_neg_left, s1]; ring
    · rw [k2, inner_sub_left, inner_neg_left, s2]; ring
    · rw [real_inner_comm, inner_sub_right, inner_sub_right, hw, hp, hq, E4, E1, E2]; simp
  have wpq : w = p + q := by rw [← sub_eq_zero, ← hz]; abel
  have e14 : x 1 - x 4 = -q := by
    have : x 1 - x 4 = p - w := by rw [hp, hw]; abel
    rw [this, wpq]; abel
  have e24 : x 2 - x 4 = -p := by
    have : x 2 - x 4 = q - w := by rw [hq, hw]; abel
    rw [this, wpq]; abel
  rw [← hp] at np E1 hD1 h5; rw [← hq] at nq E2 h7; rw [← hw] at nu2 E4 h9
  rw [← hu] at E3 D3 h8 h10 h11
  rw [e14, ← hp, inner_neg_left, neg_eq_zero, real_inner_comm] at h1
  rw [e14, inner_neg_right, neg_eq_zero] at h4
  rw [e24, inner_neg_left, neg_eq_zero] at h6
  clear h2 h3 hz
  have hP : 0 < ⟪p, p⟫ := real_inner_self_pos.2 np
  have hQ : 0 < ⟪q, q⟫ := real_inner_self_pos.2 nq
  have hqp : ⟪q, p⟫ = 0 := by rwa [real_inner_comm]
  have hW : ⟪w, w⟫ = ⟪p, p⟫ + ⟪q, q⟫ := by
    rw [wpq, inner_add_left, inner_add_right, inner_add_right, h1, hqp]; ring
  have hW0 : 0 < ⟪w, w⟫ := by linarith
  -- the direction `e` of the line of the two planes
  obtain ⟨s, hs⟩ : ∃ s, s = ⟪p, p⟫ / ⟪w, w⟫ := ⟨_, rfl⟩
  have hsP : ⟪p, p⟫ = s * ⟪w, w⟫ := by rw [hs, div_mul_cancel₀ _ hW0.ne']
  have hsQ : ⟪q, q⟫ = (1 - s) * ⟪w, w⟫ := by linear_combination -hW - hsP
  have s0 : 0 < s := by rw [hs]; positivity
  have s1 : 0 < 1 - s := pos_of_mul_pos_left (hsQ ▸ hQ) hW0.le
  obtain ⟨e, he⟩ : ∃ e, e = p - s • w := ⟨_, rfl⟩
  have pe : p = s • w + e := by rw [he]; abel
  have qe : q = (1 - s) • w - e := by rw [he, sub_smul, one_smul, wpq]; abel
  have hpw : ⟪p, w⟫ = ⟪p, p⟫ := by rw [wpq, inner_add_right, h1, add_zero]
  have hew : ⟪e, w⟫ = 0 := by rw [he, inner_sub_left, inner_smul_left, conj_trivial, hpw, hsP, sub_self]
  have hwe : ⟪w, e⟫ = 0 := by rwa [real_inner_comm]
  have hgg : ⟪e, e⟫ = s * (1 - s) * ⟪w, w⟫ := by
    have : ⟪p, p⟫ = s ^ 2 * ⟪w, w⟫ + ⟪e, e⟫ := by
      nth_rw 1 [pe]; nth_rw 1 [pe]
      rw [inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, conj_trivial, hew, hwe]; ring
    linear_combination hsP - this
  have hg0 : 0 < ⟪e, e⟫ := by rw [hgg]; positivity
  have ne : e ≠ 0 := real_inner_self_pos.1 hg0
  have Ew : ⟪nE, e⟫ = 0 := by rw [he, inner_sub_right, inner_smul_right, E1, E4]; simp
  have hwN : ⟪w, nE⟫ = 0 := by rwa [real_inner_comm]
  have heN : ⟪e, nE⟫ = 0 := by rwa [real_inner_comm]
  have hpN : ⟪p, nE⟫ = 0 := by rwa [real_inner_comm]
  have hqN : ⟪q, nE⟫ = 0 := by rwa [real_inner_comm]
  -- the line of the planes is along `e`
  obtain ⟨L, hL⟩ : ∃ L, L = cross nD nE := ⟨_, rfl⟩
  rw [← hL] at h8 h9
  have LD : ⟪nD, L⟫ = 0 := by rw [hL, real_inner_comm, inner_cross_left]
  have LE' : ⟪L, nE⟫ = 0 := by rw [hL, inner_cross_right]
  have L0 : L ≠ 0 := by
    intro h0
    rw [hL] at h0
    have nD0 : nD ≠ 0 := by rintro rfl; simp at hD1
    obtain ⟨r, hr⟩ : ∃ r : ℝ, nE = r • nD := ⟨_, eq_smul_of_cross_eq_zero nD0 h0⟩
    rw [hr, inner_smul_left] at E1
    rcases mul_eq_zero.1 E1 with h | h
    · exact hN (by rw [hr, show r = 0 from h, zero_smul])
    · exact hD1.ne h
  have hLe : L = (⟪L, e⟫ / ⟪e, e⟫) • e := by
    refine sub_eq_zero.1 (eq_zero_of_orth3 nu2 ne hN hwe hwN heN ?_ ?_ ?_)
    · rw [inner_sub_left, inner_smul_left, hew, real_inner_comm, h9]; simp
    · rw [inner_sub_left, inner_smul_left, conj_trivial, div_mul_cancel₀ _ hg0.ne', sub_self]
    · rw [inner_sub_left, inner_smul_left, heN, LE']; simp
  have hl : ⟪L, e⟫ / ⟪e, e⟫ ≠ 0 := by intro h0; rw [h0, zero_smul] at hLe; exact L0 hLe
  have De : ⟪nD, e⟫ = 0 := by
    rw [hLe, inner_smul_right] at LD; exact (mul_eq_zero.1 LD).resolve_left hl
  have hue : ⟪u, e⟫ = 0 := by
    rw [hLe, inner_smul_right] at h8; exact (mul_eq_zero.1 h8).resolve_left hl
  clear h8 h9 LD LE' L0 hLe hl hL
  -- multiples of the normal `nE`
  have par : ∀ {y : ℝ³}, ⟪y, p⟫ = 0 → ⟪y, q⟫ = 0 → ∃ c : ℝ, y = c • nE := by
    intro y y1 y2
    refine ⟨⟪y, nE⟫ / ⟪nE, nE⟫, sub_eq_zero.1 (eq_zero_of_orth3 np nq hN h1 hpN hqN ?_ ?_ ?_)⟩
    · rw [inner_sub_left, inner_smul_left, y1, E1]; simp
    · rw [inner_sub_left, inner_smul_left, y2, E2]; simp
    · rw [inner_sub_left, inner_smul_left, conj_trivial, div_mul_cancel₀ _ hNN.ne', sub_self]
  obtain ⟨a, ha⟩ := par h5 h4
  obtain ⟨b, hb⟩ : ∃ b : ℝ, x 6 - x 2 = b • nE := by
    have t : x 6 - x 2 = -(x 2 - x 6) := by abel
    refine par ?_ ?_
    · rw [t, inner_neg_left, real_inner_comm, h6, neg_zero]
    · rw [t, inner_neg_left, real_inner_comm, h7, neg_zero]
  obtain ⟨α, hα⟩ : ∃ α, α = ⟪u, w⟫ / ⟪w, w⟫ := ⟨_, rfl⟩
  have huw : ⟪u, w⟫ = α * ⟪w, w⟫ := by rw [hα, div_mul_cancel₀ _ hW0.ne']
  obtain ⟨c, hc⟩ : ∃ c : ℝ, u - α • w = c • nE := by
    have o1 : ⟪u - α • w, w⟫ = 0 := by rw [inner_sub_left, inner_smul_left, conj_trivial, huw, sub_self]
    have o2 : ⟪u - α • w, e⟫ = 0 := by rw [inner_sub_left, inner_smul_left, hue, hwe]; simp
    refine par ?_ ?_
    · rw [pe, inner_add_right, inner_smul_right, o1, o2]; simp
    · rw [qe, inner_sub_right, inner_smul_right, o1, o2]; simp
  have ue : u = α • w + c • nE := by rw [← hc]; abel
  have d0 : x 0 - x 5 = s • w + e + a • nE := by
    have : x 0 - x 5 = (x 0 - x 1) + p := by rw [hp]; abel
    rw [this, ha, pe]; abel
  have d6 : x 6 - x 5 = (1 - s) • w - e + b • nE := by
    have : x 6 - x 5 = (x 6 - x 2) + q := by rw [hq]; abel
    rw [this, hb, qe]; abel
  clear par ha hb hc h4 h5 h6 h7
  -- the signs of the heights
  have c0 : c < 0 := by
    rw [ue, inner_add_right, inner_smul_right, inner_smul_right, E4, mul_zero, zero_add] at E3
    exact neg_of_mul_neg_left E3 hNN.le
  have a0 : a < 0 := by
    rw [d0, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, E4, Ew, mul_zero, zero_add, zero_add] at E0
    exact neg_of_mul_neg_left E0 hNN.le
  have b0 : b < 0 := by
    rw [d6, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, E4, Ew, mul_zero, sub_zero, zero_add] at E6
    exact neg_of_mul_neg_left E6 hNN.le
  -- `x 0`, `x 3`, `x 6` are in one plane with `x 5`
  rw [ue, inner_add_right, inner_smul_right, inner_smul_right] at D3
  rw [d0, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, De, add_zero] at D0
  rw [d6, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, De, sub_zero] at D6
  rw [pe, inner_add_right, inner_smul_right, De, add_zero] at hD1
  have δ0 : ⟪nD, w⟫ ≠ 0 := by intro h0; rw [h0, mul_zero] at hD1; exact lt_irrefl _ hD1
  have αa : α * a = c * s := mul_right_cancel₀ δ0 (by linear_combination a * D3 - c * D0)
  have αb : α * b = c * (1 - s) := mul_right_cancel₀ δ0 (by linear_combination b * D3 - c * D6)
  obtain ⟨tp, htp⟩ : ∃ tp, tp = a / c := ⟨_, rfl⟩
  obtain ⟨tm, htm⟩ : ∃ tm, tm = b / c := ⟨_, rfl⟩
  have tpc : tp * c = a := by rw [htp, div_mul_cancel₀ _ c0.ne]
  have tmc : tm * c = b := by rw [htm, div_mul_cancel₀ _ c0.ne]
  have tp0 : 0 < tp := by rw [htp]; exact div_pos_of_neg_of_neg a0 c0
  have tm0 : 0 < tm := by rw [htm]; exact div_pos_of_neg_of_neg b0 c0
  have αtp : α * tp = s := mul_right_cancel₀ c0.ne (by linear_combination α * tpc + αa)
  have αtm : α * tm = 1 - s := mul_right_cancel₀ c0.ne (by linear_combination α * tmc + αb)
  have α0 : 0 < α := pos_of_mul_pos_left (αtp ▸ s0) tp0.le
  have αT : α * (tp + tm) = 1 := by linear_combination αtp + αtm
  have hT : tp + tm ≠ 0 := by positivity
  have sT : tp / (tp + tm) = s := by rw [div_eq_iff hT]; linear_combination -tp * αT + (tp + tm) * αtp
  have sT' : tm / (tp + tm) = 1 - s := by rw [div_eq_iff hT]; linear_combination -tm * αT + (tp + tm) * αtm
  have d0' : x 0 - x 5 = tp • u + e := by rw [d0, ue, ← αtp, ← tpc]; module
  have d6' : x 6 - x 5 = tm • u - e := by rw [d6, ue, ← αtm, ← tmc]; module
  have a11 : ⟪u, u⟫ = α ^ 2 * ⟪w, w⟫ + c ^ 2 * ⟪nE, nE⟫ := by
    rw [ue, inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, conj_trivial, hwN, E4]; ring
  have hc2 : 0 < c ^ 2 * ⟪nE, nE⟫ := mul_pos (sq_pos_of_neg c0) hNN
  have hU : 0 < ⟪u, u⟫ := by rw [a11]; positivity
  have tp1 : tp < 1 := by
    have : x 0 - x 3 = (tp - 1) • u + e := by
      have : x 0 - x 3 = (x 0 - x 5) - u := by rw [hu]; abel
      rw [this, d0']; module
    rw [this, inner_add_left, inner_smul_left, conj_trivial, real_inner_comm u e, hue, add_zero] at h10
    linarith [neg_of_mul_neg_left h10 hU.le]
  have tm1 : tm < 1 := by
    have : x 3 - x 6 = (1 - tm) • u + e := by
      have : x 3 - x 6 = u - (x 6 - x 5) := by rw [hu]; abel
      rw [this, d6']; module
    rw [this, inner_add_right, inner_smul_right, hue, add_zero] at h11
    linarith [pos_of_mul_pos_left h11 hU.le]
  have T1 : 1 < tp + tm := by
    have r1 : x 1 - x 0 = p - (tp • u + e) := by rw [← d0', hp]; abel
    have r4 : x 4 - x 0 = w - (tp • u + e) := by rw [← d0', hw]; abel
    have r3 : x 3 - x 0 = u - (tp • u + e) := by rw [← d0', hu]; abel
    have r5 : x 5 - x 0 = -(tp • u + e) := by rw [← d0']; abel
    rw [r1, pe] at A1; rw [r4] at A4; rw [r3] at hA3; rw [r5] at hA5
    simp only [inner_sub_right, inner_add_right, inner_neg_right, inner_smul_right] at A1 A4 hA3 hA5
    have hV : 0 < ⟪nA, w⟫ := by linarith
    have hUV : ⟪nA, u⟫ = α * ⟪nA, w⟫ := mul_left_cancel₀ tp0.ne' (by linear_combination -A1 - ⟪nA, w⟫ * αtp)
    have : α < 1 := by
      have : (1 - α) * ⟪nA, w⟫ > 0 := by linarith
      linarith [pos_of_mul_pos_left this hV.le]
    have : 0 < (tp + tm) * (1 - α) := mul_pos (by positivity) (by linarith)
    linarith
  let G : Frame7 x :=
    { base := x 5, u1 := u, u2 := w, e := e
      indep := by
        refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons] at hg
        have k1 := congrArg (fun v => ⟪nE, v⟫) hg
        simp only [inner_add_right, inner_smul_right, E4, Ew, inner_zero_right, mul_zero, add_zero] at k1
        have g0 : g 0 = 0 := (mul_eq_zero.1 k1).resolve_right (by
          rw [ue, inner_add_right, inner_smul_right, inner_smul_right, E4, mul_zero, zero_add]; exact mul_ne_zero c0.ne hNN.ne')
        rw [g0, zero_smul, zero_add] at hg
        have k2 := congrArg (fun v => ⟪w, v⟫) hg
        have k3 := congrArg (fun v => ⟪e, v⟫) hg
        simp only [inner_add_right, inner_smul_right, hwe, hew, inner_zero_right, mul_zero, add_zero, zero_add] at k2 k3
        intro i
        fin_cases i
        · exact g0
        · exact (mul_eq_zero.1 k2).resolve_right hW0.ne'
        · exact (mul_eq_zero.1 k3).resolve_right hg0.ne'
      inner_u1_e := hue, inner_u2_e := hwe
      ptC := ![⟨tp, 0, 1⟩, ⟨0, tp / (tp + tm), 1⟩, ⟨0, tm / (tp + tm), -1⟩, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 0⟩, ⟨tm, 0, -1⟩]
      x_eq := by
        rw [sT, sT']
        intro j
        have k : ∀ {y v : ℝ³}, y - x 5 = v → y = x 5 + v := fun h => by rw [← h]; abel
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
        · rw [k d0']; module
        · rw [k (hp.symm.trans pe)]; module
        · rw [k (hq.symm.trans qe)]; module
        · rw [k hu.symm]; module
        · rw [k hw.symm]; module
        · module
        · rw [k d6']; module }
  have hTT : tp * tm ≠ 0 := by positivity
  have hg : ⟪e, e⟫ = α ^ 2 * (tp * tm) * ⟪w, w⟫ := by rw [hgg, ← αtm, ← αtp]; ring
  have e12 : ⟪u, u⟫ * (⟪e, e⟫ / ⟪u, u⟫ * (tp + tm) / (tp * tm)) = α * ⟪w, w⟫ := by
    rw [hg]; field_simp; linear_combination αT
  refine CaseC18.Frame7.rupert_of_EFam G (tp := tp) (tm := tm) (γ := ⟪e, e⟫ / ⟪u, u⟫) (lam := ⟪u, u⟫)
    ⟨tp0, tp1, tm0, tm1, T1, div_pos hg0 hU, ?_, hU, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hU, hg, a11]
    have : 0 < tp * tm := by positivity
    linarith [mul_pos this hc2]
  · rw [e12]; exact huw
  · rw [e12]; show ⟪w, w⟫ = _; linear_combination -⟪w, w⟫ * αT
  · show ⟪e, e⟫ = _; rw [mul_div_cancel₀ _ hU.ne']

private theorem det3_eq_inner_cross (u v w : ℝ³) : det3 u v w = ⟪u, cross v w⟫ := by
  simp [det3_expand, cross, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- **The exceptions have an inward motion.** -/
theorem hasInwardMotion_of_exception {N : ℕ → ℝ³} (hS : Solid faces (extend x) N) :
    ∀ c ∈ exceptions, c.Holds (vec (extend x) N) → HasInwardMotion (univ.image x) := by
  have fz := hS.inner_eq_zero
  have fn := hS.inner_neg
  simp only [exceptions, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Condition.Holds,
    isZero_iff, isNeg_iff, isPos_iff, Key.val]
  rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  rw [det3_eq_inner_cross] at h10 h11
  exact hasInwardMotion_of_towerPos hS.injective (nA := N 0) (nD := N 3) (nE := N 4)
    (fun i hi => fz 0 i 0 ((by decide : ∀ i ∈ ({1, 4} : Finset (Fin 7)), (face faces 0).has i = true) i hi) (by decide))
    (fn 0 3 0 (by decide) (by decide)) (fn 0 5 0 (by decide) (by decide))
    (fun i hi => fz 3 i 5 ((by decide : ∀ i ∈ ({0, 3, 6} : Finset (Fin 7)), (face faces 3).has i = true) i hi) (by decide))
    (fn 3 1 5 (by decide) (by decide))
    (fun i hi => fz 4 i 5 ((by decide : ∀ i ∈ ({1, 2, 4} : Finset (Fin 7)), (face faces 4).has i = true) i hi) (by decide))
    (fun i hi => fn 4 i 5 ((by decide : ∀ i ∈ ({0, 3, 6} : Finset (Fin 7)), (face faces 4).has i = false) i hi) (by decide))
    ⟨h4, h6, h5, h1, h2, h7, h8, h10, h11, h3, h9⟩

/-- **Type 18: every realizing solid has an inward motion**, with no hypothesis on its position. -/
theorem hasInwardMotion_type18 {x : Fin 7 → ℝ³} (hR : RealizesFaces x (sevenTypeFaces 17)) : HasInwardMotion (univ.image x) :=
  hasInwardMotion_of_exceptions hasInwardMotion_of_exception hR

end Minimality.H18.SAT
