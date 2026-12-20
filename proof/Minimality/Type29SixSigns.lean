module

public import Minimality.Type29NF

/-!
# Type 29: six sign patterns

Four determinants of facet normals decide the rays of the rim 0143: `D1 = [015, 035, 234] / a`, `D2 = [015, 023, 234]`, `D3 = [015, 023, 346]`, `D4 = [015, 035, 346] / a`.
In convex position with `h < a` and `k ≤ 1 + c` the positive ones satisfy `D4 ⇒ D1`, `D4 ⇒ D3`, `D1 ⇒ D2`, `D3 ⇒ D2`: six patterns out of sixteen, ties included.
So a case split by these signs is exhaustive.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.H29.SixSigns

/-- `[015, 035, 234] / a`. -/
def D1 (a b h c e k : ℝ) : ℝ := (1 - b) * (1 + c - k) - (a - h) * e
/-- `[015, 035, 346] / a`. -/
def D4 (a b h s t : ℝ) : ℝ := (1 - b) * (s - 1) - (a - h) * t
/-- `[015, 023, 234]`. -/
def D2 (a b h c e k : ℝ) : ℝ :=
  (1 + c - k) * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) + (a - h) * e * (a * (1 - k) - c * (1 - h))
/-- `[015, 023, 346]`. -/
def D3 (a b h c e k s t : ℝ) : ℝ :=
  (s - 1) * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) + (a - h) * t * (a * (1 - k) - c * (1 - h))

/-- The hypotheses: letters positive, `h < a`, `k ≤ 1 + c`, and three facets have the remaining vertices on one side. -/
structure Hyp (a b h c e k s t : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  he : 0 < e
  ht : 0 < t
  hst : 1 < s + t
  hL : h < a
  hg : k ≤ 1 + c
  /-- vertex 4 and the facet 035 -/
  h4 : 0 < 1 - b - h + a
  /-- vertex 2 and the facet 035 -/
  h2 : 0 < a * e + a * (1 - k) - c * (1 - b - h)
  /-- vertex 2 and the facet 346 -/
  h6 : 0 < t * (1 + c - k) - (s - 1) * e

variable {a b h c e k s t : ℝ}

/-- `D4 > 0` forces `b < 1 < s`. -/
theorem of_D4 (H : Hyp a b h c e k s t) (h4 : 0 < D4 a b h s t) : b < 1 ∧ 1 < s := by
  unfold D4 at h4
  have hLt : 0 < (a - h) * t := mul_pos (sub_pos.2 H.hL) H.ht
  have hb : b < 1 := by
    by_contra hb
    push Not at hb
    have h1 : (b - 1) * (1 - s) ≤ (b - 1) * t := mul_le_mul_of_nonneg_left (by linarith [H.hst]) (by linarith)
    have h2 : (b - 1) * t ≤ (a - h) * t := mul_le_mul_of_nonneg_right (by linarith [H.h4]) H.ht.le
    nlinarith
  refine ⟨hb, ?_⟩
  by_contra hs
  push Not at hs
  nlinarith [mul_nonneg (sub_nonneg.2 hb.le) (sub_nonneg.2 hs)]

theorem D4_D1 (H : Hyp a b h c e k s t) (h4 : 0 < D4 a b h s t) : 0 < D1 a b h c e k := by
  obtain ⟨hb, -⟩ := of_D4 H h4
  unfold D4 at h4
  unfold D1
  have h1 := mul_pos (sub_pos.2 hb) H.h6
  have h2 := mul_pos H.he h4
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg H.ht.le (neg_nonneg.2 hcon)]

theorem D4_D3 (H : Hyp a b h c e k s t) (h4 : 0 < D4 a b h s t) : 0 < D3 a b h c e k s t := by
  obtain ⟨hb, hs⟩ := of_D4 H h4
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  rcases le_total (a * (1 - k) - c * (1 - h)) 0 with hq | hq
  · have e1 : D3 a b h c e k s t = (s - 1) * (a * e + a * (1 - k) - c * (1 - b - h)) +
        (-(a * (1 - k) - c * (1 - h))) * D4 a b h s t := by unfold D3 D4; ring
    rw [e1]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hs) H.h2) (mul_nonneg (neg_nonneg.2 hq) h4.le)
  · have e1 : D3 a b h c e k s t = (s - 1) * ((a * e + b * c) + b * (a * (1 - k) - c * (1 - h))) +
        (a - h) * t * (a * (1 - k) - c * (1 - h)) := by unfold D3; ring
    rw [e1]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hs) (add_pos_of_pos_of_nonneg hM (mul_nonneg H.hb.le hq)))
      (mul_nonneg (mul_pos (sub_pos.2 H.hL) H.ht).le hq)

theorem D1_D2 (H : Hyp a b h c e k s t) (h1 : 0 < D1 a b h c e k) : 0 < D2 a b h c e k := by
  have hLe : 0 < (a - h) * e := mul_pos (sub_pos.2 H.hL) H.he
  have hg : 0 < 1 + c - k := by
    rcases (sub_nonneg.2 H.hg).lt_or_eq with hg | hg
    · exact hg
    · unfold D1 at h1; rw [← hg] at h1; linarith
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  rcases le_total (a * (1 - k) - c * (1 - h)) 0 with hq | hq
  · have e1 : D2 a b h c e k = (1 + c - k) * (a * e + a * (1 - k) - c * (1 - b - h)) +
        (-(a * (1 - k) - c * (1 - h))) * D1 a b h c e k := by unfold D2 D1; ring
    rw [e1]
    exact add_pos_of_pos_of_nonneg (mul_pos hg H.h2) (mul_nonneg (neg_nonneg.2 hq) h1.le)
  · have e1 : D2 a b h c e k = (1 + c - k) * ((a * e + b * c) + b * (a * (1 - k) - c * (1 - h))) +
        (a - h) * e * (a * (1 - k) - c * (1 - h)) := by unfold D2; ring
    rw [e1]
    exact add_pos_of_pos_of_nonneg (mul_pos hg (add_pos_of_pos_of_nonneg hM (mul_nonneg H.hb.le hq)))
      (mul_nonneg hLe.le hq)

theorem D3_D2 (H : Hyp a b h c e k s t) (h3 : 0 < D3 a b h c e k s t) : 0 < D2 a b h c e k := by
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  obtain ⟨q, hq⟩ : ∃ q, q = a * (1 - k) - c * (1 - h) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)) := ⟨_, rfl⟩
  have hPq : P = (a * e + b * c) + b * q := by rw [hP, hq]; ring
  have hE : 0 < P + q * (1 - b) := by
    have : P + q * (1 - b) = a * e + a * (1 - k) - c * (1 - b - h) := by rw [hP, hq]; ring
    rw [this]; exact H.h2
  have e3 : D3 a b h c e k s t = (s - 1) * P + (a - h) * t * q := by unfold D3; rw [hP, hq]
  have e2 : D2 a b h c e k = (1 + c - k) * P + (a - h) * e * q := by unfold D2; rw [hP, hq]
  rw [e3] at h3
  rw [e2]
  rcases lt_or_ge 0 P with hP0 | hP0
  · have h1 := mul_pos hP0 H.h6
    have h2 := mul_pos H.he h3
    have h5 : 0 < t * ((1 + c - k) * P + (a - h) * e * q) := by nlinarith
    exact pos_of_mul_pos_right h5 H.ht.le |> fun h => h
  · exfalso
    have hq0 : q < 0 := by
      by_contra hq0
      push Not at hq0
      nlinarith [mul_nonneg H.hb.le hq0]
    have hb1 : 1 < b := by
      by_contra hb1
      push Not at hb1
      nlinarith [mul_nonneg (neg_nonneg.2 hq0.le) (sub_nonneg.2 hb1)]
    have hLt : 0 < (a - h) * t := mul_pos (sub_pos.2 H.hL) H.ht
    have hs : s < 1 := by
      by_contra hs
      push Not at hs
      nlinarith [mul_nonneg (sub_nonneg.2 hs) (neg_nonneg.2 hP0), mul_pos hLt (neg_pos.2 hq0)]
    have k1 : (1 - s) * (-P) ≤ (1 - s) * ((-q) * (b - 1)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have k2 : (b - 1) * (1 - s) ≤ (a - h) * t :=
      mul_le_mul (by linarith [H.h4]) (by linarith [H.hst]) (by linarith) (sub_pos.2 H.hL).le
    nlinarith [mul_le_mul_of_nonneg_left k2 (neg_nonneg.2 hq0.le)]

/-- **Six patterns**: the split by the signs of `D1 … D4` is exhaustive (ties go to the side `≤ 0`). -/
theorem six_signs (H : Hyp a b h c e k s t) :
    (D2 a b h c e k ≤ 0 ∧ D1 a b h c e k ≤ 0 ∧ D3 a b h c e k s t ≤ 0 ∧ D4 a b h s t ≤ 0) ∨
    (0 < D2 a b h c e k ∧ D1 a b h c e k ≤ 0 ∧ D3 a b h c e k s t ≤ 0 ∧ D4 a b h s t ≤ 0) ∨
    (0 < D2 a b h c e k ∧ D1 a b h c e k ≤ 0 ∧ 0 < D3 a b h c e k s t ∧ D4 a b h s t ≤ 0) ∨
    (0 < D2 a b h c e k ∧ 0 < D1 a b h c e k ∧ D3 a b h c e k s t ≤ 0 ∧ D4 a b h s t ≤ 0) ∨
    (0 < D2 a b h c e k ∧ 0 < D1 a b h c e k ∧ 0 < D3 a b h c e k s t ∧ D4 a b h s t ≤ 0) ∨
    (0 < D2 a b h c e k ∧ 0 < D1 a b h c e k ∧ 0 < D3 a b h c e k s t ∧ 0 < D4 a b h s t) := by
  have i1 := D4_D1 H
  have i2 := D4_D3 H
  have i3 := D1_D2 H
  have i4 := D3_D2 H
  simp only [← not_lt]
  tauto

/-- A solid in normal form with `b0 > 0`, `a2 < 0`, `h0 < -a0` and `a2 + h2 ≤ 1` satisfies the hypotheses. -/
theorem hyp_of_nf {x : Fin 7 → ℝ³} (N : NF29 x) (hb0 : 0 < N.b0) (ha2 : N.a2 < 0) (hL : N.h0 < -N.a0)
    (hg : N.a2 + N.h2 ≤ 1) : Hyp (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t where
  ha := neg_pos.2 N.ha0
  hb := hb0
  hc := neg_pos.2 ha2
  he := neg_pos.2 N.hb2
  ht := N.ht
  hst := N.hst
  hL := hL
  hg := by linarith
  h4 := by linarith [N.t345_0]
  h2 := by nlinarith [N.hE35]
  h6 := by nlinarith [N.d234]

/-- The hypotheses are satisfiable (a shape of the pool). -/
example : Hyp 1 (7/8) (1/8) 7 1 (15/8) (7/2) (3/4) := by constructor <;> norm_num

end Minimality.H29.SixSigns
