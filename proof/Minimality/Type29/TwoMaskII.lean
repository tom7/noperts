module

public import Minimality.Type29.TwoMask

/-!
# Type29.TwoMaskII: Astra A163 sec. 1e (Cell II, t < 1) as abstract lemmas
-/

@[expose] public section

set_option autoImplicit true
open scoped RealInnerProductSpace

namespace Minimality
namespace H29TM

/-- Sign lemma (13): `⟪U,X⟫ ≥ 0` from `t < 1`, `0 ≤ t`, `S > 0` and OB6 signs `U·B4, U·B5 ≤ 0`. -/
theorem sign13 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U B4 B5 X : E) (t S : ℝ) (hX : X = (1 / S) • ((t - 1) • B4 - t • B5))
    (ht0 : 0 ≤ t) (ht : t < 1) (hS : 0 < S) (h4 : ⟪U, B4⟫ ≤ 0) (h5 : ⟪U, B5⟫ ≤ 0) :
    0 ≤ ⟪U, X⟫ := by
  subst hX
  rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right]
  apply mul_nonneg (by positivity)
  linarith only [mul_nonneg (sub_nonneg.2 ht.le) (neg_nonneg.2 h4),
    mul_nonneg ht0 (neg_nonneg.2 h5), ht, h4, ht0, h5]

/-- Depth algebra of sec. 1e on the rim `1235` (all depths unnormalized, `n = |X|²`):
if the 4-cycle `[0,z,l,u]` fails RobUni, `l ≥ s n + t u` (14), then `1 - s - t u > 0` in the
sense `0 < (1-s) n - t u`. -/
theorem cellII_depth (a c e k s t d n u l z : ℝ)
    (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) (hn : 0 < n)
    (hda : a < d) (hJ5 : 0 < a * (1 + c + e - k) - c * d)
    (hz : z = -c * n - e * u + k * l) (h14 : s * n + t * u ≤ l)
    (hguard : s < 1 ∨ (c ≤ k ∧ ¬ (s = 1 ∧ c = k)))
    (hfail : ¬ H21.RobUni (tmZ4 0 z l u)) :
    0 < (1 - s) * n - t * u := by
  rw [robUni4_iff] at hfail
  have hk1 : k < 1 + e := by
    by_contra hh
    push Not at hh
    linarith only [mul_nonneg ha.le (sub_nonneg.2 hh), mul_pos hc (sub_pos.2 hda), hJ5, ha, hh, hc,
      hda]
  have hP : (z ≤ 0 ∧ z ≤ l ∧ u ≤ 0 ∧ u ≤ l) := by
    by_contra hP
    apply hfail
    refine ⟨fun h => hP h, ?_⟩
    rintro ⟨h1, h2, h3, h4⟩
    have hu0 : 0 ≤ u := h4
    have hl : 0 < l := by linarith only [mul_pos hs hn, mul_nonneg ht.le hu0, h14, hs, hn, ht, hu0]
    nlinarith only [mul_nonneg he.le (sub_nonneg.2 h3), mul_pos he hl,
      mul_nonneg (sub_nonneg.2 hk1.le) hl.le, mul_pos hc hn, hz, h1, hk1, hl, hc, hn, he, h2]
  obtain ⟨hz0, -, hu0, -⟩ := hP
  rcases hguard with hs1 | ⟨hck, hne⟩
  · linarith only [mul_nonneg ht.le (neg_nonneg.2 hu0), mul_pos (sub_pos.2 hs1) hn, ht, hu0, hs1, hn]
  · by_contra hq
    push Not at hq
    -- s n + t u ≥ n
    have hl1 : n ≤ l := by linarith only [h14, hq]
    -- z ≥ 0
    have hzge : 0 ≤ z := by
      rw [hz]
      linarith only [mul_nonneg hk.le (sub_nonneg.2 hl1), mul_nonneg he.le (neg_nonneg.2 hu0),
        mul_nonneg (sub_nonneg.2 hck) hn.le, hk, hl1, he, hu0, hck, hn]
    have hz00 : z = 0 := le_antisymm hz0 hzge
    -- all three terms vanish
    have t1 : k * (l - n) = 0 := by
      linarith only [mul_nonneg hk.le (sub_nonneg.2 hl1), mul_nonneg he.le (neg_nonneg.2 hu0),
        mul_nonneg (sub_nonneg.2 hck) hn.le, hk, hl1, hz, hz0, he, hu0, hck, hn]
    have t2 : e * u = 0 := by
      linarith only [mul_nonneg hk.le (sub_nonneg.2 hl1), mul_nonneg he.le (neg_nonneg.2 hu0),
        mul_nonneg (sub_nonneg.2 hck) hn.le, hz, hz0, t1, hck, hn, he, hu0]
    have t3 : (k - c) * n = 0 := by
      linarith only [mul_nonneg hk.le (sub_nonneg.2 hl1), mul_nonneg he.le (neg_nonneg.2 hu0),
        mul_nonneg (sub_nonneg.2 hck) hn.le, hz, hzge, t1, t2, hz0]
    have hl' : l = n := by
      rcases mul_eq_zero.1 t1 with h | h
      · exact absurd h hk.ne'
      · linarith
    have hu' : u = 0 := by
      rcases mul_eq_zero.1 t2 with h | h
      · exact absurd h he.ne'
      · exact h
    have hc' : c = k := by
      rcases mul_eq_zero.1 t3 with h | h
      · linarith
      · exact absurd h hn.ne'
    apply hne
    refine ⟨?_, hc'⟩
    subst hu' hl'
    nlinarith only [hq, hn, h14]

/-- **Cell II, abstract** (Astra A163 sec. 1e): from the core hypotheses, `⟪U,X⟫ ≥ 0` (13),
the rim `1235` failure `[0,⟪Z,X⟫,⟪L,X⟫,⟪Y,X⟫]` and the guard (17), conclude RobUni at linCH. -/
theorem cellII {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X Y O L Z U B4 V : E) (a c e k s t d r R b A0 A1 A2 : ℝ)
    (hV : V = r • U + R • B4) (hr : 0 < r) (hR : 0 < R) (hV0 : V ≠ 0)
    (hrel : -b • V = A0 • X + A1 • O - A2 • L)
    (hb : 0 < b) (hA0 : 0 < A0) (hA1 : 0 < A1) (hA2 : 0 < A2) (hA2' : A2 < A0 + A1)
    (hX0 : X ≠ 0)
    (hU : U = L - s • X - t • Y) (hB4 : B4 = (1 - s) • X - t • Y)
    (hZ : Z = -c • X - e • Y + k • L)
    (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (hk : 0 < k) (hs : 0 < s) (ht : 0 < t)
    (hda : a < d) (hJ5 : 0 < a * (1 + c + e - k) - c * d)
    (hUX : 0 ≤ ⟪U, X⟫)
    (hguard : s < 1 ∨ (c ≤ k ∧ ¬ (s = 1 ∧ c = k)))
    (hfail : ¬ H21.RobUni (tmZ4 0 ⟪Z, X⟫ ⟪L, X⟫ ⟪Y, X⟫)) :
    H21.RobUni (tmZ4 ⟪O, V⟫ 0 ⟪X, V⟫ ⟪L, V⟫) := by
  have hn : 0 < ⟪X, X⟫ := real_inner_self_pos.2 hX0
  have hzv : ⟪Z, X⟫ = -c * ⟪X, X⟫ - e * ⟪Y, X⟫ + k * ⟪L, X⟫ := by
    rw [hZ]; simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
  have hUv : ⟪U, X⟫ = ⟪L, X⟫ - s * ⟪X, X⟫ - t * ⟪Y, X⟫ := by
    rw [hU]; simp only [inner_sub_left, real_inner_smul_left]
  have hBv : ⟪B4, X⟫ = (1 - s) * ⟪X, X⟫ - t * ⟪Y, X⟫ := by
    rw [hB4]; simp only [inner_sub_left, real_inner_smul_left]
  have hq := cellII_depth a c e k s t d ⟪X, X⟫ ⟪Y, X⟫ ⟪L, X⟫ ⟪Z, X⟫ ha hc he hk hs ht hn hda hJ5
    hzv (by linarith) hguard hfail
  apply core_robUni X O L U B4 V r R b A0 A1 A2 hV hr hR hV0 hrel hb hA0 hA1 hA2 hA2'
  rw [hV, inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm U X,
    real_inner_comm B4 X, hBv]
  linarith only [mul_nonneg hr.le hUX, mul_pos hR hq, hr, hUX, hR, hq]

end H29TM
end Minimality
