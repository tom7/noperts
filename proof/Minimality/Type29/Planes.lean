module

public import Minimality.Type29.Edge36

/-!
# Type 29: two walls, views in the plane of one facet

**The plane of 1456** (`plane1456_false`): `c ≤ k s` and `t c < s e` is impossible for `a (1 - k) < c (1 - h)`.
The views `Y(y) = -(x4 - x1) + y (x5 - x1)` lie in the plane of the facet 1456; one of them, `y`, is in the closed cone of the rim 1235.  The rows 2, 1 and 2, 3 with the weights
`s - k s + c` and `k s - c` add up to `c (x3 - x6) - (s e - t c) (x5 - x1)`, so `⟪x5 - x1, Y(y)⟫ ≤ 0`.  So the row 5, 1 is `0 ≤` at the tilt `-(x5 - x1)`, which is false.

**The plane of 356** (`plane356_false`): for `1 < s` the line 234/356 is not in the open cone of the rim 1435.
At its direction `T = X U + W C` the rows 1, 4 and 1, 5 give `⟪B, T⟫ = ⟪C, T⟫ = 0`.  So the row 1, 4 is `0 ≤` at the tilt towards the edge 36, which gives `⟪U, B⟫ = ⟪U, C⟫ = 0`;
then `⟪C, T⟫ = W |C|²` is positive.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts

namespace Minimality.H29.Planes
open Minimality.H29.Edge34 Minimality.H29.Edge36

/-- A view `(1, -y, 0)` in the plane of 1456, in the closed cone of the rim 1235. -/
private theorem view1456 {a b h c e k s t : ℝ} (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hq : a * (1 - k) - c * (1 - h) ≤ 0) (hhk : h < k) :
    ∃ y0 : ℝ, 0 < y0 ∧ 0 ≤ (k * b + h * e) - (k * a - h * c) * y0 ∧ 0 < (1 - b - h) + a * y0 ∧
      0 < (b * (1 - k) + e * (1 - h)) - (a * (1 - k) - c * (1 - h)) * y0 ∧ 0 ≤ (1 - t) - s * y0 ∧ 0 < t + (s - 1) * y0 := by
  have ha := H.ha
  have hs := H.hs
  have ht0 : 0 < 1 - t := sub_pos.2 ht1
  have hZ := H.x0F4
  have hH : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have hM : 0 < a * e + b * c := add_pos (mul_pos ha H.he) (mul_pos H.hb H.hc)
  rcases le_total (s * (k * b + h * e)) ((1 - t) * (k * a - h * c)) with hu | hu
  · refine ⟨(k * b + h * e) / (k * a - h * c), div_pos hH hZ, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mul_div_cancel₀ _ hZ.ne', sub_self]
    · rw [show (1 - b - h) + a * ((k * b + h * e) / (k * a - h * c)) = ((1 - b - h) * (k * a - h * c) + a * (k * b + h * e)) / (k * a - h * c) by
        rw [eq_div_iff hZ.ne', add_mul, mul_assoc a, div_mul_cancel₀ _ hZ.ne']]
      refine div_pos ?_ hZ
      linarith [mul_pos H.hh H.x2F3, mul_pos ha (sub_pos.2 hhk)]
    · rw [show (b * (1 - k) + e * (1 - h)) - (a * (1 - k) - c * (1 - h)) * ((k * b + h * e) / (k * a - h * c)) =
        (k - h) * (a * e + b * c) / (k * a - h * c) by field_simp; ring]
      exact div_pos (mul_pos (sub_pos.2 hhk) hM) hZ
    · rw [show (1 - t) - s * ((k * b + h * e) / (k * a - h * c)) = ((1 - t) * (k * a - h * c) - s * (k * b + h * e)) / (k * a - h * c) by field_simp]
      exact div_nonneg (sub_nonneg.2 hu) hZ.le
    · rw [show t + (s - 1) * ((k * b + h * e) / (k * a - h * c)) = (t * (k * a - h * c) + s * (k * b + h * e) - (k * b + h * e)) / (k * a - h * c) by field_simp; ring]
      refine div_pos ?_ hZ
      have w : 0 < s * (t * (k * a - h * c) + s * (k * b + h * e) - (k * b + h * e)) := by
        rcases le_total 1 s with h1s | h1s
        · exact mul_pos hs (by linarith [mul_pos H.ht hZ, mul_nonneg (sub_nonneg.2 h1s) hH.le])
        · linarith [mul_nonneg (sub_nonneg.2 h1s) (sub_nonneg.2 hu), mul_pos (sub_pos.2 H.hst) hZ]
      exact (mul_pos_iff_of_pos_left hs).1 w
  · refine ⟨(1 - t) / s, div_pos ht0 hs, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show (k * b + h * e) - (k * a - h * c) * ((1 - t) / s) = (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) / s by field_simp]
      exact div_nonneg (sub_nonneg.2 hu) hs.le
    · rw [show (1 - b - h) + a * ((1 - t) / s) = ((1 - t) * a - s * b - s * h + s) / s by field_simp; ring]
      exact div_pos H.x0F8 hs
    · rw [show (b * (1 - k) + e * (1 - h)) - (a * (1 - k) - c * (1 - h)) * ((1 - t) / s) =
        ((1 - t) * (-(a * (1 - k) - c * (1 - h))) + s * (b * (1 - k) + e * (1 - h))) / s by field_simp; ring]
      exact div_pos (by linarith [F0_pos H ht1 h1 hhk hq]) hs
    · rw [mul_div_cancel₀ _ hs.ne', sub_self]
    · rw [show t + (s - 1) * ((1 - t) / s) = (s + t - 1) / s by field_simp; ring]
      exact div_pos (by linarith [H.hst]) hs

section geom
variable {x : Fin 7 → ℝ³}

/-- **The plane of 1456**: `c ≤ k s` and `t c < s e` never hold together (for `a (1 - k) ≤ c (1 - h)`, `h < k`). -/
theorem plane1456_false (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hg : k ≤ 1 + c)
    (hq : a * (1 - k) - c * (1 - h) ≤ 0) (hhk : h < k) (hks : c ≤ k * s) (hE : t * c < s * e) : False := by
  have hs := H.hs
  have ht := H.ht
  have hc := H.hc
  have he := H.he
  have hk0 := H.hk
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hg0 : 0 ≤ 1 + c - k := by linarith
  have hm : 0 < s - k * s + c := by
    rcases le_total s 1 with h1s | h1s
    · rcases le_total k 1 with hk | hk
      · linarith [mul_nonneg hs.le (sub_nonneg.2 hk)]
      · by_contra hcon
        have hk1 : 0 < k - 1 := by
          rcases hk.eq_or_lt with hk' | hk'
          · rw [← hk'] at hcon; linarith
          · linarith
        have w1 := mul_nonneg (sub_nonneg.2 h1s) hk1.le
        have hs1 : s = 1 := by
          have w2 : (1 - s) * (k - 1) = 0 := by linarith
          rcases mul_eq_zero.1 w2 with w | w <;> linarith
        subst hs1
        have hgk : k = 1 + c := by linarith
        subst hgk
        linarith [H.x2F7]
    · have w1 := mul_pos hs H.x2F7
      have w2 := mul_nonneg (sub_nonneg.2 h1s) (sub_pos.2 hE).le
      have w3 : 0 < t * (s - k * s + c) := by linarith
      exact (mul_pos_iff_of_pos_left ht).1 w3
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha he) (mul_pos H.hb hc)
  have hZ := H.x0F4
  obtain ⟨y, i0, i1, i2, i3, j4, j5⟩ := view1456 H ht1 h1 hq hhk
  have q4 := mul_pos hk0 i0
  have q6 := mul_nonneg hg0 i0.le
  have row := row_gen N hN ha2 hb0 L 1 (v := ![1, -y, 0]) (d := ![0, (a * e + b * c) + (k * a - h * c), -(k * a - h * c)]) (by
    facing_lex [rimSgn] [H.hh, mul_pos hZ hZ, mul_pos hs hM])
  have r21 : 0 ≤ ⟪x 2 - x 1, Y N 1 (-y) 0⟫ := row 0
  have r23 : 0 ≤ ⟪x 2 - x 3, Y N 1 (-y) 0⟫ := row 1
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by simpa [rimCpt] using coord N L 2
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have comb : (s - k * s + c) • (x 2 - x 1) + (k * s - c) • (x 2 - x 3) = c • (x 3 - x 6) - (s * e - t * c) • (x 5 - x 1) := by
    rw [h36, show x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) by abel, h2]; module
  have yBC : (s + t - 1) • Y N 1 (-y) 0 = ((1 - t) - s * y) • (x 4 - x 6) + (t + (s - 1) * y) • (x 5 - x 6) := by rw [h46, h56]; unfold Y; module
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hUY : ⟪x 3 - x 6, Y N 1 (-y) 0⟫ ≤ 0 := by
    have p : (s + t - 1) * ⟪x 3 - x 6, Y N 1 (-y) 0⟫ ≤ 0 := by
      rw [← real_inner_smul_right, yBC, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith [mul_nonneg j4 (neg_nonneg.2 hUB), mul_nonneg j5.le (neg_nonneg.2 hUC)]
    by_contra hcon
    linarith [mul_pos hsg (not_le.1 hcon)]
  have p1 := add_nonneg (mul_nonneg hm.le r21) (mul_nonneg (sub_nonneg.2 hks) r23)
  rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, comb, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at p1
  have p2 : ⟪x 5 - x 1, Y N 1 (-y) 0⟫ ≤ 0 := by
    by_contra hcon
    linarith [mul_pos (sub_pos.2 hE) (not_le.1 hcon), mul_nonneg hc.le (neg_nonneg.2 hUY)]
  -- the row 5, 1 is `≤ 0` here, so it is `0 ≤` at the tilt `-(x5 - x1)`
  have r51 : 0 ≤ ⟪x 5 - x 1, Y N 0 1 0⟫ := by
    refine row_lex N hN ha2 hb0 L 1 (v := ![1, -y, 0]) (d := ![0, 1, 0]) (d' := ![0, 0, -1]) ?_ 2 p2
    facing_lex [rimSgn] [H.hh]
  rw [show Y N 0 1 0 = -(x 5 - x 1) by unfold Y; module, inner_neg_right] at r51
  linarith [real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide : (5 : Fin 7) ≠ 1)))]

/-- **The plane of 356**: for `1 < s` the line 234/356 is not in the open cone of 1435. -/
theorem plane356_false (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (hg : k ≤ 1 + c) (hs1 : 1 < s)
    (A1 : a * (e * s + (1 + c - k) * (1 - t)) < h * (s * ((1 + c - k) + e))) (A4 : e * s + (1 + c - k) * (1 - t) < k * (s + t - 1)) : False := by
  have ha := H.ha
  have he := H.he
  have hh := H.hh
  have hs := H.hs
  have ht := H.ht
  have hk0 := H.hk
  have ht0 : 0 < 1 - t := sub_pos.2 ht1
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hg0 : 0 ≤ 1 + c - k := by linarith
  have hY2 := H.x2F7
  have hP : 0 < e * s + (1 + c - k) * (1 - t) := add_pos_of_pos_of_nonneg (mul_pos he hs) (mul_nonneg hg0 ht0.le)
  have E1 := sub_pos.2 A1
  have kr : 0 < k * (s * ((1 + c - k) + e)) - c * (e * s + (1 + c - k) * (1 - t)) := by
    have p1 := mul_pos hk0 E1
    have p2 := mul_pos H.x0F4 hP
    have p3 : 0 < h * (k * (s * ((1 + c - k) + e)) - c * (e * s + (1 + c - k) * (1 - t))) := by linarith
    exact (mul_pos_iff_of_pos_left hh).1 p3
  have q0 := mul_pos H.hb kr
  have q0' := mul_pos he E1
  have q0'' := mul_pos H.x0F4 (mul_pos he hsg)
  have q2 := mul_pos H.x2F8 H.x4F2
  have q3 := mul_pos (by linarith : 0 < (1 + c - k) + e) H.x0F8
  have q4 := mul_pos he (sub_pos.2 A4)
  have q7 := mul_pos hsg hY2
  have F0 : 0 < (k * b + h * e) * (s * ((1 + c - k) + e)) + (k * a - h * c) * (e * (s + t - 1)) - (a * e + b * c) * (e * s + (1 + c - k) * (1 - t)) := by linarith
  have F2 : 0 < (b * (1 - k) + e * (1 - h)) * (s * ((1 + c - k) + e)) + (a * (1 - k) - c * (1 - h)) * (e * (s + t - 1)) +
      (a * e + b * c) * (e * s + (1 + c - k) * (1 - t)) := by linarith
  have F3 : 0 < (1 - b - h) * (s * ((1 + c - k) + e)) - a * (e * (s + t - 1)) + a * (e * s + (1 + c - k) * (1 - t)) := by linarith
  -- row 1, 5 on the line 234/356
  have r15 : 0 ≤ ⟪x 1 - x 5, Y N (s * ((1 + c - k) + e)) (e * (s + t - 1)) (-(e * s + (1 + c - k) * (1 - t)))⟫ := by
    refine row_gen N hN ha2 hb0 L 2 (v := ![s * ((1 + c - k) + e), e * (s + t - 1), -(e * s + (1 + c - k) * (1 - t))]) (d := ![0, 2, -1]) ?_ 1
    facing_lex [rimSgn] []
  have r14 : 0 ≤ ⟪x 1 - x 4, Y N (s * ((1 + c - k) + e)) (e * (s + t - 1)) (-(e * s + (1 + c - k) * (1 - t)))⟫ := by
    refine row_gen N hN ha2 hb0 L 2 (v := ![s * ((1 + c - k) + e), e * (s + t - 1), -(e * s + (1 + c - k) * (1 - t))]) (d := ![0, 2, -1]) ?_ 0
    facing_lex [rimSgn] []
  -- the row 1, 4 towards the edge 36, if the first one is `≤ 0`
  have r14' := row_lex N hN ha2 hb0 L 2 (v := ![s * ((1 + c - k) + e), e * (s + t - 1), -(e * s + (1 + c - k) * (1 - t))]) (d := ![s, t, -1])
    (d' := ![0, 2, -1]) (by facing_lex [rimSgn] []) 0
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have y1 : Y N (s * ((1 + c - k) + e)) (e * (s + t - 1)) (-(e * s + (1 + c - k) * (1 - t))) =
      (e * s + (1 + c - k) * (1 - t)) • (x 3 - x 6) + (t * (1 + c - k) - (s - 1) * e) • (x 5 - x 6) := by rw [h36, h56]; unfold Y; module
  replace r14' : ⟪x 1 - x 4, Y N (s * ((1 + c - k) + e)) (e * (s + t - 1)) (-(e * s + (1 + c - k) * (1 - t)))⟫ ≤ 0 → 0 ≤ ⟪x 1 - x 4, Y N s t (-1)⟫ := r14'
  rw [show Y N s t (-1) = x 3 - x 6 by rw [h36]; unfold Y; module] at r14'
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hCC : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  generalize Y N _ _ (-(e * s + (1 + c - k) * (1 - t))) = T at *
  have bT : ⟪x 4 - x 6, T⟫ = (e * s + (1 + c - k) * (1 - t)) * ⟪x 3 - x 6, x 4 - x 6⟫ + (t * (1 + c - k) - (s - 1) * e) * ⟪x 4 - x 6, x 5 - x 6⟫ := by
    rw [y1, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 3 - x 6)]
  have cT : ⟪x 5 - x 6, T⟫ = (e * s + (1 + c - k) * (1 - t)) * ⟪x 3 - x 6, x 5 - x 6⟫ + (t * (1 + c - k) - (s - 1) * e) * ⟪x 5 - x 6, x 5 - x 6⟫ := by
    rw [y1, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 3 - x 6)]
  -- both rows are zero at the first view `T`
  have w14 := frame14 N L T
  have b0 : ⟪x 4 - x 6, T⟫ ≤ 0 := by linarith only [bT, mul_nonneg hP.le (neg_nonneg.2 hUB), mul_nonneg hY2.le (neg_nonneg.2 hBC)]
  have c0 : ⟪x 5 - x 6, T⟫ ≤ 0 := by
    by_contra hc
    linarith only [frame15 N L T, mul_nonneg hsg.le r15, mul_nonneg hs.le (neg_nonneg.2 b0), mul_pos (sub_pos.2 hs1) (not_le.1 hc)]
  have p := mul_nonneg hsg.le r14
  have q1 := mul_nonneg ht0.le (neg_nonneg.2 b0)
  have c1 : ⟪x 5 - x 6, T⟫ = 0 := (mul_eq_zero.1 (by linarith only [w14, p, q1, mul_nonneg ht.le (neg_nonneg.2 c0)] : t * ⟪x 5 - x 6,
    T⟫ = 0)).resolve_left ht.ne'
  -- so the row 1, 4 is `0 ≤` at the edge 36, and `⟪U, C⟫ = 0`
  have z := mul_nonneg hsg.le (r14' (nonpos_of_mul_nonpos_right
    (by linarith only [w14, q1, mul_nonneg ht.le (neg_nonneg.2 c0)] : (s + t - 1) * ⟪x 1 - x 4, T⟫ ≤ 0) hsg))
  rw [frame14 N L, real_inner_comm (x 3 - x 6), real_inner_comm (x 3 - x 6)] at z
  have u : ⟪x 3 - x 6, x 5 - x 6⟫ = 0 := (mul_eq_zero.1
    (by linarith only [z, mul_nonneg ht0.le (neg_nonneg.2 hUB), mul_nonneg ht.le (neg_nonneg.2 hUC)] :
    t * ⟪x 3 - x 6, x 5 - x 6⟫ = 0)).resolve_left ht.ne'
  rw [c1, u, mul_zero, zero_add] at cT
  exact (mul_pos hY2 hCC).ne cT

/-- The wall `P1456N` in the letters of the normal form (`a = -a0`, `c = -a2`, `e = -b2`). -/
def P1456N (N : NF29 x) : Prop :=
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) ≤ 0 → N.h0 < N.h2 → -N.a2 ≤ N.h2 * N.s → N.s * -N.b2 ≤ N.t * -N.a2

/-- The wall `P356N`. -/
def P356N (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (-N.b2 * N.s + (1 + -N.a2 - N.h2) * (1 - N.t)) < N.h0 * (N.s * ((1 + -N.a2 - N.h2) + -N.b2)) →
    N.h2 * (N.s + N.t - 1) ≤ -N.b2 * N.s + (1 + -N.a2 - N.h2) * (1 - N.t)

theorem walls_of (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x) (ht1 : N.t < 1) (h1 : N.h0 ≤ 1)
    (hg : N.a2 + N.h2 ≤ 1) : P1456N N ∧ P356N N := by
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have H := cvx_of N ha2 hb0
  refine ⟨fun hq hhk hks => ?_, fun hs1 A1 => ?_⟩
  · by_contra hE
    exact plane1456_false N hN hOB ha2 hb0 L H ht1 h1 (by linarith) hq hhk hks (not_le.1 hE)
  · by_contra A4
    exact plane356_false N hN hOB ha2 hb0 L H ht1 (by linarith) hs1 A1 (not_le.1 A4)

end geom

theorem p1456N_of {x : Fin 7 → ℝ³} {N : NF29 x} (hI : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (ha : N.a2 + N.h2 ≤ 1) : P1456N N :=
  (walls_of N hI hD.ha2 hD.hb0 hD.hOB ht (Minimality.EdgeStrata.h0_le_one N hI hD) ha).1

theorem p356N_of {x : Fin 7 → ℝ³} {N : NF29 x} (hI : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1) (ha : N.a2 + N.h2 ≤ 1) : P356N N :=
  (walls_of N hI hD.ha2 hD.hb0 hD.hOB ht (Minimality.EdgeStrata.h0_le_one N hI hD) ha).2

end Minimality.H29.Planes
