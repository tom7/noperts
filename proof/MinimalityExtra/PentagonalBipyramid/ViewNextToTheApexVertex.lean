module

public import MinimalityExtra.PentagonalBipyramid.TwoOutlines
public import MinimalityExtra.PentagonalBipyramid.Statements4

/-!
# A bipyramid over a pentagon: two outlines next to the view from `3` to the apex `5`

Proof of `BipyramidVisibleFaceAtApexVertexLocally`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

open PairsOfRows RingAndQuadrilateral SweepThroughAFace in
theorem bipyramidVisibleFaceAtApexVertexLocally : BipyramidVisibleFaceAtApexVertexLocally := by
  intro x a b m i d f J c k R H s0 s1 G N u v F I Lt I0 mb mF bs1 bs0 cs
  obtain ⟨U, V, W⟩ := Lt.ring
  obtain ⟨a0', a1', a2', a3', a4', b0', b1', b2', b3', b4', hm, hA, hB, c0, d0, iJ, J1⟩ := W
  obtain ⟨-, -, -, -, -, -, -, -, es, hR, e1, e2, hG, hu, hN, hv, hF, hI⟩ := id Lt
  have W : StoppedWall.Ring x U V a b m i d f J c k := ⟨a0', a1', a2', a3', a4', b0', b1', b2', b3', b4', hm, hA, hB, c0, d0, iJ, J1⟩
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  have J0 : 0 < J := i0.trans iJ
  have an := a0.ne'
  have bn := b0.ne'
  have faces := forms W es hR hG hu hF e1 e2 hN hv hI
  -- the parameter of the view next to `p`
  obtain ⟨α, αc, αv⟩ : ∃ α, c / k ≤ α ∧ v * α + 1 ≠ 0 := by
    by_cases h : v * (c / k) + 1 = 0
    · refine ⟨c / k + 1, by linarith, fun h' => ?_⟩
      have : v = 0 := by linear_combination h' - h
      rw [this, zero_mul, zero_add] at h
      exact one_ne_zero h
    · exact ⟨_, le_rfl, h⟩
  have α0 : 0 < α := (div_pos c0 k0).trans_le αc
  have kα : c ≤ k * α := by rw [mul_comm]; exact (div_le_iff₀ k0).1 αc
  have mb1 : m / b < 1 := (div_lt_one b0).2 mb
  have mF1 : F * (m / b) < 1 := by rw [mul_div_assoc', div_lt_one b0, mul_comm]; exact mF
  have s1m : s1 < m / b := by rw [lt_div_iff₀ b0, mul_comm]; exact bs1
  have s0m : s0 ≤ m / b := by rw [le_div_iff₀ b0, mul_comm]; exact bs0
  have mbp : 0 < m / b := div_pos m0 b0
  -- the quadrilateral `0 5 3 6` next to `(m / b) g - e`
  set z : ℝ := if 0 < H then H / 2 else 1 with hz
  have z0 : 0 < z := by
    rw [hz]; split_ifs with h
    · exact half_pos h
    · exact one_pos
  have zH : s0 - m / b < 0 ∨ s0 - m / b ≤ 0 ∧ -H + z < 0 := by
    rcases cs with h | ⟨-, h⟩
    · exact .inr ⟨sub_nonpos.2 s0m, by rw [hz, ite_eq_left h]; linarith⟩
    · refine .inl (sub_neg.2 ?_)
      rw [lt_div_iff₀ b0, mul_comm]; exact h
  set w0 : Fin 3 → ℝ := ![0, 1, -(m / b)] with hw0
  set dw : Fin 3 → ℝ := ![-1, 0, z] with hdw
  have pw : ∀ j : Fin 4, 0 < fv b m R s1 u G F H s0 N v I w0 (![4, 3, 8, 9] j) ∨
      0 ≤ fv b m R s1 u G F H s0 N v I w0 (![4, 3, 8, 9] j) ∧ 0 < fv b m R s1 u G F H s0 N v I dw (![4, 3, 8, 9] j) := by
    intro j; fin_cases j <;> simp [fv, hw0, hdw]
    · left; linarith
    · left; exact mbp
    · left; exact mb1
  have nw : ∀ j : Fin 4, fv b m R s1 u G F H s0 N v I w0 (![0, 2, 7, 5] j) < 0 ∨
      fv b m R s1 u G F H s0 N v I w0 (![0, 2, 7, 5] j) ≤ 0 ∧ fv b m R s1 u G F H s0 N v I dw (![0, 2, 7, 5] j) < 0 := by
    intro j; fin_cases j <;> simp [fv, hw0, hdw]
    · left; linarith
    · exact z0
    · left; exact b0
    · simpa [sub_eq_add_neg] using zH
  have h1 : (-1) * Tn a b m i d f J c k (l := 1) ![0, 5, 3, 6] 2 w0 < 0 := by
    change (-1) * turnOf a b m i d f J c k 3 6 0 (w0 0) (w0 1) (w0 2) < 0
    rw [T360]; simp [hw0]; exact J0
  set v0 : Fin 3 → ℝ := ![1, 0, 0] with hv0
  set dv : Fin 3 → ℝ := ![0, -α, -1] with hdv
  have hv' : ∀ j : Fin 4, 0 < (-1) * Tn a b m i d f J c k (l := 1) ![0, 5, 3, 6] j v0 ∨
      0 ≤ (-1) * Tn a b m i d f J c k (l := 1) ![0, 5, 3, 6] j v0 ∧ 0 ≤ (-1) * Tn a b m i d f J c k (l := 1) ![0, 5, 3, 6] j dv := by
    intro j; fin_cases j
    · change 0 < (-1) * turnOf a b m i d f J c k 0 5 3 (v0 0) (v0 1) (v0 2) ∨
        0 ≤ (-1) * turnOf a b m i d f J c k 0 5 3 (v0 0) (v0 1) (v0 2) ∧ 0 ≤ (-1) * turnOf a b m i d f J c k 0 5 3 (dv 0) (dv 1) (dv 2)
      rw [T053, T053]; simp [hv0, hdv]; linarith
    · change 0 < (-1) * turnOf a b m i d f J c k 5 3 6 (v0 0) (v0 1) (v0 2) ∨
        0 ≤ (-1) * turnOf a b m i d f J c k 5 3 6 (v0 0) (v0 1) (v0 2) ∧ 0 ≤ (-1) * turnOf a b m i d f J c k 5 3 6 (dv 0) (dv 1) (dv 2)
      rw [T536, T536]; simp [hv0, hdv]; exact α0.le
    · change 0 < (-1) * turnOf a b m i d f J c k 3 6 0 (v0 0) (v0 1) (v0 2) ∨
        0 ≤ (-1) * turnOf a b m i d f J c k 3 6 0 (v0 0) (v0 1) (v0 2) ∧ 0 ≤ (-1) * turnOf a b m i d f J c k 3 6 0 (dv 0) (dv 1) (dv 2)
      rw [T360, T360]; simp [hv0, hdv]; exact .inl c0
    · change 0 < (-1) * turnOf a b m i d f J c k 6 0 5 (v0 0) (v0 1) (v0 2) ∨
        0 ≤ (-1) * turnOf a b m i d f J c k 6 0 5 (v0 0) (v0 1) (v0 2) ∧ 0 ≤ (-1) * turnOf a b m i d f J c k 6 0 5 (dv 0) (dv 1) (dv 2)
      rw [T605, T605]; simp [hv0, hdv]; exact .inl c0
  have mbv : 1 - m / b = (b - m) / b := by field_simp
  have inj' : Function.Injective ![(0 : Fin 7), 5, 3, 6] := by decide
  have side : (0 < H ∧ (N < 0 ∨ N = 0 ∧ 0 < v * α + 1)) ∨ (0 < N ∨ N = 0 ∧ v * α + 1 < 0) := by
    rcases lt_trichotomy N 0 with h | h | h
    · rcases cs with h' | ⟨h', -⟩
      · exact .inl ⟨h', .inl h⟩
      · exact absurd h (not_lt.2 h'.le)
    · rcases lt_or_gt_of_ne αv with h' | h'
      · exact .inr (.inr ⟨h, h'⟩)
      · rcases cs with h'' | ⟨h'', -⟩
        · exact .inl ⟨h'', .inr ⟨h, h'⟩⟩
        · exact absurd h'' (by rw [h]; exact lt_irrefl _)
    · exact .inr (.inl h)
  rcases side with ⟨H0, hQ⟩ | hQ
  · -- the outline `1 2 3 4 6`
    have N0 : N ≤ 0 := by rcases hQ with h | ⟨h, -⟩; exacts [h.le, h.le]
    have aN : 0 < a - N := by linarith
    refine two (k' := 2) (l := 1) W faces ![1, 2, 3, 4, 6] ![0, 5, 3, 6] (by decide) inj' ![1, 2, 3, 9, 5] ![6, 7, 8, 8, 6] ![4, 3, 8, 9] ![0, 2, 7, 5]
      (by decide) (by decide) v0 dv w0 dw ?_ ?_ pw nw 1 (-1) 2 ?_ ?_ hv' 2 h1
    · intro j; fin_cases j <;> simp [fv, hv0, hdv]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg mbp.le α0.le) one_pos
      · exact .inl I0
      · exact .inl H0
    · intro j; fin_cases j <;> simp [fv, hv0, hdv]
      · rcases hQ with h | ⟨h, h'⟩
        · exact .inl h
        · exact .inr ⟨h.le, by linarith⟩
      · rcases hQ with h | ⟨h, h'⟩
        · exact .inl h
        · exact .inr ⟨h.le, by linarith⟩
    · change 0 < 1 * turnOf a b m i d f J c k 3 4 6 (v0 0) (v0 1) (v0 2)
      rw [T346]; simp [hv0]
    · intro j; fin_cases j
      · change 0 ≤ 1 * turnOf a b m i d f J c k 1 2 3 (w0 0) (w0 1) (w0 2)
        have e : 1 * turnOf a b m i d f J c k 1 2 3 (w0 0) (w0 1) (w0 2) = (b * f - d * m) / (a * b) := by
          rw [T123 an]; simp [hw0]; field_simp; ring
        exact e ▸ div_nonneg L0.le (mul_nonneg a0.le b0.le)
      · change 0 ≤ 1 * turnOf a b m i d f J c k 2 3 4 (w0 0) (w0 1) (w0 2)
        rw [T234 an]; simp [hw0]; exact div_nonneg mbp.le a0.le
      · change 0 ≤ 1 * turnOf a b m i d f J c k 3 4 6 (w0 0) (w0 1) (w0 2)
        rw [T346]; simp [hw0]
      · change 0 ≤ 1 * turnOf a b m i d f J c k 4 6 1 (w0 0) (w0 1) (w0 2)
        rw [T461]; simp [hw0]; exact mul_nonneg i0.le (by linarith)
      · change 0 ≤ 1 * turnOf a b m i d f J c k 6 1 2 (w0 0) (w0 1) (w0 2)
        have e : 1 * turnOf a b m i d f J c k 6 1 2 (w0 0) (w0 1) (w0 2) = (i * b - d) * (a - N) / (a * b) := by
          rw [T612 an]; simp [hw0]; field_simp; linear_combination hN
        exact e ▸ div_nonneg (mul_nonneg (sub_pos.2 di).le aN.le) (mul_nonneg a0.le b0.le)
  · -- the outline `2 3 4 6`
    refine two (k' := 1) (l := 1) W faces ![2, 3, 4, 6] ![0, 5, 3, 6] (by decide) inj' ![2, 3, 9, 6] ![7, 8, 8, 7] ![4, 3, 8, 9] ![0, 2, 7, 5]
      (by decide) (by decide) v0 dv w0 dw ?_ ?_ pw nw 1 (-1) 1 ?_ ?_ hv' 2 h1
    · intro j; fin_cases j <;> simp [fv, hv0, hdv]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg mbp.le α0.le) one_pos
      · exact .inl I0
      · rcases hQ with h | ⟨h, h'⟩
        · exact .inl h
        · exact .inr ⟨h.ge, by linarith⟩
    · intro j; fin_cases j <;> simp [fv, hv0, hdv]
    · change 0 < 1 * turnOf a b m i d f J c k 3 4 6 (v0 0) (v0 1) (v0 2)
      rw [T346]; simp [hv0]
    · intro j; fin_cases j
      · change 0 ≤ 1 * turnOf a b m i d f J c k 2 3 4 (w0 0) (w0 1) (w0 2)
        rw [T234 an]; simp [hw0]; exact div_nonneg mbp.le a0.le
      · change 0 ≤ 1 * turnOf a b m i d f J c k 3 4 6 (w0 0) (w0 1) (w0 2)
        rw [T346]; simp [hw0]
      · change 0 ≤ 1 * turnOf a b m i d f J c k 4 6 2 (w0 0) (w0 1) (w0 2)
        rw [T462 an]; simp [hw0, ← sub_eq_add_neg]; exact div_nonneg (by linarith) a0.le
      · change 0 ≤ 1 * turnOf a b m i d f J c k 6 2 3 (w0 0) (w0 1) (w0 2)
        rw [T623 an]; simp [hw0]; exact a0.le

end MinimalityExtra
