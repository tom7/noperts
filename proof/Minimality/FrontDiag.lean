module

public import Minimality.Cell0234
public import Minimality.OctaTools

@[expose] public section

set_option autoImplicit true
set_option relaxedAutoImplicit true
open scoped RealInnerProductSpace

namespace Minimality.T24.FrontDiag
open Minimality Minimality.H21 Minimality.RimCell

theorem ip3 (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

/-- Two tests at an edge `PQ` seen from two facets (one up, one down at `u`) have the same
nonzero sign. -/
theorem fd_edge {u Na Nb e r t : ℝ³} (he : e ≠ 0) (hNa : 0 < ⟪Na, u⟫) (hNb : ⟪Nb, u⟫ < 0)
    (hae : ⟪Na, e⟫ = 0) (hbe : ⟪Nb, e⟫ = 0)
    (hr1 : ⟪Na, r⟫ ≤ 0) (hr2 : ⟪Nb, r⟫ ≤ 0) (hr3 : ⟪Na, r⟫ < 0 ∨ ⟪Nb, r⟫ < 0)
    (ht1 : ⟪Na, t⟫ ≤ 0) (ht2 : ⟪Nb, t⟫ ≤ 0) (ht3 : ⟪Na, t⟫ < 0 ∨ ⟪Nb, t⟫ < 0) :
    0 < det3 e r u * det3 e t u := by
  set g : ℝ³ := ⟪Na, u⟫ • Nb - ⟪Nb, u⟫ • Na with hg
  have hgu : ⟪g, u⟫ = 0 := by
    simp only [hg, inner_sub_left, real_inner_smul_left]; ring
  have hge : ⟪g, e⟫ = 0 := by
    simp only [hg, inner_sub_left, real_inner_smul_left, hae, hbe]; ring
  have hgr : ⟪g, r⟫ < 0 := by
    simp only [hg, inner_sub_left, real_inner_smul_left]
    rcases hr3 with h | h <;> nlinarith
  have hgt : ⟪g, t⟫ < 0 := by
    simp only [hg, inner_sub_left, real_inner_smul_left]
    rcases ht3 with h | h <;> nlinarith
  set n : ℝ³ := cross u e with hn
  have hdet : ∀ w : ℝ³, det3 e w u = ⟪n, w⟫ := by
    intro w; simp only [hn, det3_expand, ip3, cross_apply_zero, cross_apply_one, cross_apply_two]; ring
  have hnn : 0 < ⟪n, n⟫ := by
    by_contra hcon
    have h0 : n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0 := by
      rw [ip3] at hcon; refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
    obtain ⟨h0, h1, h2⟩ := h0
    simp only [hn, cross_apply_zero, cross_apply_one, cross_apply_two] at h0 h1 h2
    have ha : ⟪Na, e⟫ = 0 := hae
    rw [ip3] at ha
    apply he
    have e0 : ⟪Na, u⟫ * e 0 = 0 := by
      rw [ip3]; linear_combination (Na 2) * h1 - (Na 1) * h2 + (u 0) * ha
    have e1 : ⟪Na, u⟫ * e 1 = 0 := by
      rw [ip3]; linear_combination (Na 0) * h2 - (Na 2) * h0 + (u 1) * ha
    have e2 : ⟪Na, u⟫ * e 2 = 0 := by
      rw [ip3]; linear_combination (Na 1) * h0 - (Na 0) * h1 + (u 2) * ha
    ext i; fin_cases i <;> simp
    · exact (mul_eq_zero.mp e0).resolve_left hNa.ne'
    · exact (mul_eq_zero.mp e1).resolve_left hNa.ne'
    · exact (mul_eq_zero.mp e2).resolve_left hNa.ne'
  have key : ∀ w : ℝ³, ⟪g, w⟫ * ⟪n, n⟫ = ⟪g, n⟫ * ⟪n, w⟫ := by
    intro w
    simp only [hn, ip3, cross_apply_zero, cross_apply_one, cross_apply_two]
    rw [ip3] at hgu hge
    have n0 : (u 1 * e 2 - u 2 * e 1) = (u 1 * e 2 - u 2 * e 1) := rfl
    linear_combination
      (-(w 0 * (u 1 * (u 0 * e 1 - u 1 * e 0) - u 2 * (u 2 * e 0 - u 0 * e 2))
        + w 1 * (u 2 * (u 1 * e 2 - u 2 * e 1) - u 0 * (u 0 * e 1 - u 1 * e 0))
        + w 2 * (u 0 * (u 2 * e 0 - u 0 * e 2) - u 1 * (u 1 * e 2 - u 2 * e 1)))) * hge
      + (w 0 * (e 1 * (u 0 * e 1 - u 1 * e 0) - e 2 * (u 2 * e 0 - u 0 * e 2))
        + w 1 * (e 2 * (u 1 * e 2 - u 2 * e 1) - e 0 * (u 0 * e 1 - u 1 * e 0))
        + w 2 * (e 0 * (u 2 * e 0 - u 0 * e 2) - e 1 * (u 1 * e 2 - u 2 * e 1))) * hgu
  rw [hdet r, hdet t]
  have k1 := key r
  have k2 := key t
  by_contra hcon
  push Not at hcon
  have h1 : ⟪g, r⟫ * ⟪g, t⟫ * (⟪n, n⟫ * ⟪n, n⟫) = (⟪g, n⟫ * ⟪g, n⟫) * (⟪n, r⟫ * ⟪n, t⟫) := by
    linear_combination (⟪g, t⟫ * ⟪n, n⟫) * k1 + (⟪g, n⟫ * ⟪n, r⟫) * k2
  have h2 : 0 < ⟪g, r⟫ * ⟪g, t⟫ * (⟪n, n⟫ * ⟪n, n⟫) := by
    have := mul_pos_of_neg_of_neg hgr hgt
    positivity
  have h3 : (⟪g, n⟫ * ⟪g, n⟫) * (⟪n, r⟫ * ⟪n, t⟫) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hcon
  linarith

section Glue
variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

/-- Tests at one rim edge have one sign (from the up and down facets of the edge). -/
theorem edge_pos (F : S0xFac m S x) (hx : Function.Injective x) {c : ZMod 4 → Fin n}
    (hc : Function.Injective c) {U Dn : Finset (Fin m)} (hcyc : S0xCycUD S c U Dn) {u : ℝ³}
    (hu : CellAt F U Dn u) (k j j' : ZMod 4) (hj : j ≠ k) (hj1 : j ≠ k + 1) (hj' : j' ≠ k)
    (hj1' : j' ≠ k + 1) :
    0 < det3 (x (c (k + 1)) - x (c k)) (x (c j) - x (c k)) u *
      det3 (x (c (k + 1)) - x (c k)) (x (c j') - x (c k)) u := by
  obtain ⟨a, ha, b, hb, hka, hkb, hk1a, hk1b, hrest⟩ := hcyc k
  have hk1 : k + 1 ≠ k := (by decide : ∀ k : ZMod 4, k + 1 ≠ k) k
  have hxc : ∀ i i', i ≠ i' → x (c i) ≠ x (c i') := fun i i' h e => h (hc (hx e))
  have hne : x (c (k + 1)) - x (c k) ≠ 0 := sub_ne_zero.mpr (hxc _ _ hk1)
  have f0a := F.zero a (c k) hka
  have f0b := F.zero b (c k) hkb
  have f1a := F.zero a (c (k + 1)) hk1a
  have f1b := F.zero b (c (k + 1)) hk1b
  have side : ∀ i, i ≠ k → i ≠ k + 1 →
      ⟪F.N a, x (c i) - x (c k)⟫ ≤ 0 ∧ ⟪F.N b, x (c i) - x (c k)⟫ ≤ 0 ∧
        (⟪F.N a, x (c i) - x (c k)⟫ < 0 ∨ ⟪F.N b, x (c i) - x (c k)⟫ < 0) := by
    intro i hi hi1
    rw [F.inner_sub, F.inner_sub, f0a, f0b]
    refine ⟨by simpa using F.le a (c i), by simpa using F.le b (c i), ?_⟩
    rcases hrest (c i) (fun h => hi (hc h)) (fun h => hi1 (hc h)) with h | h
    · left; simpa using F.neg a (c i) h
    · right; simpa using F.neg b (c i) h
  obtain ⟨s1, s2, s3⟩ := side j hj hj1
  obtain ⟨t1, t2, t3⟩ := side j' hj' hj1'
  refine fd_edge hne (hu.1 a ha) (hu.2 b hb) ?_ ?_ s1 s2 s3 t1 t2 t3
  · rw [F.inner_sub, f0a, f1a]; ring
  · rw [F.inner_sub, f0b, f1b]; ring

end Glue

section Cells
open Minimality.T24.SAT Minimality.T24.Cell0234

private theorem injc0234 : Function.Injective c0234 := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
private theorem injc0536 : Function.Injective c0536 := by
  intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

end Cells

end Minimality.T24.FrontDiag
