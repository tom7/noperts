module

public import Minimality.Type29.MainSide

/-!
# Type 29: the walls of the main side

What the rows of `MainSide` say about the shape alone, and the rows that need these walls.  `K = k a - h c`, `H' = k b + h e`, `M = a e + b c`, `g = 1 + c - k`,
`α = a - K = h c + a (1 - k)`, `m₁ = g (1 - b) - e (a - h)`, and `F = g X + e Y`.

* `K_gt : h < K`, and for `k < 1` also `H' < K`, `c < a` and `h α < k (a - h) K`.
* For `1 ≤ k`: `K < h s`, `⟪X, Y⟫ < 0`, `0 < b (1 - k) + e (1 - h)` and `a (k - 1) < k (1 - h)`.
* The row of the view on the line of the facets 035 and 234 (`rowDG`), and for `k < 1` the sign of its last coordinate (`dg_pos`).
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H29 Minimality.H29.QuadView Minimality.H29.Edge34 Minimality.EdgeTie Minimality.LexCell

namespace Minimality.H29.MainSide

variable {x : Fin 7 → ℝ³} {N : NF29 x} {a b h c e k s t δ R ν p w q : ℝ}

theorem M_pos (M : MainSide N a b h c e k s t) : 0 < a * e + b * c := add_pos (mul_pos M.H.ha M.H.he) (mul_pos M.H.hb M.H.hc)

/-- `⟪F, P⟫ > 0`. -/
theorem FP (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) : 0 < (1 + c - k) * p + e * w :=
  add_pos (mul_pos M.hg (M.p_pos S)) (mul_pos M.H.he (M.w_pos S))

/-! ### `k < 1` -/

/-- The far row for `k < 1`, with `⟪X, D⟫`, `⟪Y, D⟫` and `|P|²` eliminated. -/
theorem far_lt (M : MainSide N a b h c e k s t) (hk : k < 1) :
    (k * (a * e + b * c) + (1 - k) * (k * b + h * e)) * (h * c + a * (1 - k)) ≤
      k * (a - h) * (a * e + b * c + (a * (1 - k) - c * (1 - h))) := by
  have S := nums N
  have hw := M.w_pos S
  have H := M.H
  have hK := H.x0F4
  have ha := sub_pos.2 M.hah
  have hkh := sub_pos.2 M.hhk
  have hk0 := H.hk
  obtain ⟨-, r1, r2⟩ := M.rowsP S
  have r3 := (M.rowsT S).1
  have r4 := M.DQ S
  have r5 := (M.far S).1 hk
  refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := (k - h) * (⟪x 5 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)) ?_ (mul_pos hkh hw))
  have i1 := mul_nonneg (mul_nonneg hkh.le (add_pos (mul_pos M.hg M.hH) (mul_pos H.he hK)).le) (sub_nonneg.2 r3)
  have i2 := mul_nonneg (mul_nonneg hkh.le (mul_pos ha M.hg).le) r4
  have i3 := mul_nonneg (mul_nonneg hkh.le (mul_pos hK ha).le) (sub_nonneg.2 r5)
  have i4 := mul_nonneg (mul_nonneg (mul_pos hk0 (sub_pos.2 hk)).le (mul_pos hK ha).le) (sub_nonneg.2 r2)
  have i5 := mul_nonneg (mul_nonneg (mul_pos hk0 ha).le (neg_nonneg.2 M.hq)) (mul_nonneg hkh.le (sub_nonneg.2 r1))
  have i6 := mul_nonneg (mul_nonneg (mul_pos hk0 ha).le (neg_nonneg.2 M.hq)) (mul_nonneg H.hh.le (sub_nonneg.2 r2))
  linarith

/-- `h < K`. -/
theorem K_gt (M : MainSide N a b h c e k s t) : h < k * a - h * c := by
  have H := M.H
  have hK := H.x0F4
  rcases lt_or_ge k 1 with hk | hk
  · refine sub_pos.1 (pos_of_mul_pos_right (a := k * (a * e + b * c)) ?_ (mul_pos H.hk M.M_pos).le)
    linarith [M.far_lt hk, mul_pos (mul_pos (sub_pos.2 hk) M.hH) M.hal, mul_nonneg (mul_pos H.hk (sub_pos.2 M.hah)).le (neg_nonneg.2 M.hq)]
  · have S := nums N
    refine sub_pos.1 (pos_of_mul_pos_right (a := ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (⟪x 5 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)) ?_
      (mul_pos (add_pos (mul_pos M.hg M.hH) (mul_pos H.he hK)) (M.w_pos S)).le)
    have ha := sub_pos.2 M.hah
    linarith [mul_nonneg (add_pos (mul_pos M.hg M.hH) (mul_pos H.he hK)).le (sub_nonneg.2 (M.rowsT S).1), mul_nonneg (mul_pos ha M.hg).le (M.DQ S),
      mul_nonneg (mul_pos hK ha).le (sub_nonneg.2 ((M.far S).2 hk)), mul_pos (mul_pos ha M.hg) (sub_pos.2 (M.QP S))]

/-- `h α < k (a - h) K`. -/
theorem al_lt (M : MainSide N a b h c e k s t) (hk : k < 1) : h * (h * c + a * (1 - k)) < k * (a - h) * (k * a - h * c) := by
  have H := M.H
  have ha := sub_pos.2 M.hah
  by_contra! hc
  have h3 : 0 < a * (k * a - h * c - h) - (1 - k) * (k * a - h * c) * (a - h) := by
    refine pos_of_mul_pos_right (a := k * (k * b + h * e)) ?_ (mul_pos H.hk M.hH).le
    linarith [mul_nonneg H.hh.le (sub_nonneg.2 (M.far_lt hk)), mul_pos (mul_pos H.hk (mul_pos H.hb H.x0F4)) (sub_pos.2 M.K_gt),
      mul_nonneg (mul_nonneg H.hh.le (mul_pos H.hk ha).le) (neg_nonneg.2 M.hq), mul_nonneg (mul_pos (sub_pos.2 hk) M.hH).le (sub_nonneg.2 hc)]
  linarith

/-- `e K < (g + e) h`. -/
theorem eK_lt (M : MainSide N a b h c e k s t) : e * (k * a - h * c) < (1 + c - k + e) * h := by
  have H := M.H
  refine sub_pos.1 (pos_of_mul_pos_right (a := s) ?_ H.hs.le)
  linarith [mul_pos M.hg (sub_pos.2 M.ord), mul_pos (mul_pos H.hs H.hk) M.m1, mul_pos (mul_pos (sub_pos.2 M.ht1) M.hg) H.x0F4]

theorem c_lt (M : MainSide N a b h c e k s t) (hk : k < 1) : c < a := by
  have H := M.H
  by_contra! hc
  have hK := sub_pos.2 M.K_gt
  have h1 : (a * e + b * c) * (k * a - h * c - h) < c * (k * a - h * c - h) + h * (h * c + a * (1 - k)) := by
    refine sub_pos.1 (pos_of_mul_pos_right (a := 1 + c - k) ?_ M.hg.le)
    linarith [mul_pos (mul_pos H.hc hK) M.m1, mul_pos M.hal (sub_pos.2 M.eK_lt)]
  linarith [M.far_lt hk, mul_pos H.hk (sub_pos.2 h1), mul_nonneg (mul_pos H.hk M.hal).le (sub_nonneg.2 hc), mul_pos (mul_pos (sub_pos.2 hk) M.hH) M.hal]

theorem H_lt (M : MainSide N a b h c e k s t) (hk : k < 1) : k * b + h * e < k * a - h * c := by
  have H := M.H
  have hkh := mul_pos H.hk (sub_pos.2 M.hah)
  have h1 : (1 + c - k) * (k * (a * e + b * c) + (1 - k) * (k * b + h * e)) < k * (a - h) * (1 + c - k + e) := by
    refine sub_pos.1 (pos_of_mul_pos_right (a := h * c + a * (1 - k)) ?_ M.hal.le)
    linarith [mul_nonneg M.hg.le (sub_nonneg.2 (M.far_lt hk)), mul_pos (mul_pos hkh H.hc) M.m1]
  refine sub_pos.1 (pos_of_mul_pos_right (a := (1 + c - k) * (1 + c - k)) ?_ (mul_pos M.hg M.hg).le)
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.2 M.hck) (sub_pos.2 M.K_gt).le) (add_pos M.hg H.he).le]

/-! ### `1 ≤ k` -/

/-- `K < h s`: otherwise `⟪Q, D⟫ ≥ 0` and the rows at `E` and at `ν⁺ Y - X` contradict each other. -/
theorem K_lt (M : MainSide N a b h c e k s t) (hk : 1 ≤ k) : k * a - h * c < h * s := by
  have H := M.H
  have S := nums N
  by_contra! hc
  set ν := ⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫
  set w := ⟪x 5 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫
  obtain ⟨u, hu⟩ : ∃ u, u = (1 + c - k) * ν + e := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = u + (1 + c - k) * w := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = t * (1 + c - k) - (s - 1) * e := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ M.f_pos S
  have hg := M.hg
  have hk1 := sub_nonneg.2 hk
  have m1 := M.m1
  have hal := M.hal
  have as := sub_pos.2 (M.hsa S)
  have j0 : 0 < j := hj ▸ H.x2F7
  -- the strip of `(u, V)`
  have v1 : h * V ≤ a * u := by rw [hV, hu]; linarith [(M.rowsT S).1]
  have v2 : s * u + j ≤ V := by rw [hV, hu, hj]; linarith [mul_nonneg hg.le (sub_nonneg.2 (M.UY S))]
  -- its corner
  have j1 : k * ((1 + c - k) * (1 - b) - e * (a - h)) * (a - h * s) < h * (h * c + a * (1 - k)) * j := by
    refine sub_pos.1 (pos_of_mul_pos_right (a := s) ?_ H.hs.le)
    have i1 : 0 < (k * a - h * c) * j - (1 + c - k + e) * (k * a - h * c - h * s) - s * k * ((1 + c - k) * (1 - b) - e * (a - h)) := by
      rw [hj]; linarith [mul_pos hg (sub_pos.2 M.ord)]
    have i2 : 0 ≤ (1 + c - k + e) * (a - h * s) - a * j := by rw [hj]; linarith [M.h8]
    linarith [mul_pos as i1, mul_nonneg (sub_nonneg.2 hc) i2]
  have j2 : k * ((1 + c - k) * (1 - b) - e * (a - h)) < (h * c + a * (1 - k)) * u := by
    refine sub_pos.1 (pos_of_mul_pos_right (a := a - h * s) ?_ as.le)
    linarith [mul_nonneg (mul_pos hal H.hh).le (sub_nonneg.2 v2), mul_nonneg hal.le (sub_nonneg.2 v1)]
  have j3 : c * ((1 + c - k) * (1 - b) - e * (a - h)) < k * (h * c + a * (1 - k)) * V := by
    have i1 : a * k * ((1 + c - k) * (1 - b) - e * (a - h)) < h * (h * c + a * (1 - k)) * V := by
      refine sub_pos.1 (pos_of_mul_pos_right (a := a - h * s) ?_ as.le)
      linarith [mul_pos H.ha (sub_pos.2 j1), mul_nonneg (mul_nonneg (mul_pos H.hh hal).le as.le) (sub_nonneg.2 v2),
        mul_nonneg (mul_nonneg (mul_pos H.hh hal).le H.hs.le) (sub_nonneg.2 v1), mul_nonneg (mul_nonneg (mul_pos H.hh hal).le (mul_pos H.hh H.hs).le) (sub_nonneg.2 v2)]
    refine sub_pos.1 (pos_of_mul_pos_right (a := h) ?_ H.hh.le)
    linarith [mul_pos H.hk (sub_pos.2 i1), mul_pos H.x0F4 m1, mul_nonneg (mul_nonneg hk1 (mul_pos H.ha H.hk).le) m1.le]
  have j4 : (h * c + a * (1 - k)) * u ≤ h * (c * u - (k - 1) * V) := by linarith [mul_nonneg hk1 (sub_nonneg.2 v1)]
  have hM := mul_pos hg M.M_pos
  have r1 := mul_nonneg (mul_pos (mul_pos hg hg) H.ha).le (M.DQ S)
  have r2 := mul_nonneg (mul_pos (mul_pos hg hg) H.hc).le (sub_nonneg.2 (M.rowE S))
  have r3 := mul_pos H.ha hal
  rcases le_total 0 ν with hν | hν
  · have hb : 0 < b - a * ν := by
      refine pos_of_mul_pos_right (a := 1 - (h * w - (a - h) * ν + b)) ?_ (sub_pos.2 (M.z_lt S)).le
      linarith [M.rowE S, mul_pos H.ha (sub_pos.2 (M.XV S))]
    have r4 := mul_nonneg (mul_pos (mul_pos hg hg) r3).le (sub_nonneg.2 ((M.rowA S).2 hν))
    have p1 := mul_pos (mul_pos hg hb) (sub_pos.2 j3)
    have p2 := mul_nonneg hM.le (sub_nonneg.2 j4)
    have p3 := mul_nonneg (mul_pos hal hu0).le (mul_nonneg (mul_pos H.ha H.hc).le (mul_nonneg hg.le hν))
    have p4 := mul_pos (mul_pos hal hu0) (mul_pos (mul_pos H.ha H.he) hg)
    rw [hV] at p1 p2
    rw [hu] at p1 p2 p3 p4
    linarith
  · have r4 := mul_nonneg (mul_pos (mul_pos hg hg) r3).le (sub_nonneg.2 ((M.rowA S).1 hν))
    have p1 := mul_pos (mul_pos hg H.hb) (sub_pos.2 j3)
    have p2 := mul_nonneg hM.le (sub_nonneg.2 j4)
    have p3 := mul_pos (mul_pos hg (mul_pos H.ha H.he)) (sub_pos.2 j2)
    have p4 := mul_nonneg (mul_pos (mul_pos H.ha H.he) m1).le (mul_nonneg hk1 (sub_nonneg.2 M.hck))
    have p5 := mul_pos (mul_pos (mul_pos H.hc m1) H.ha) hu0
    have p6 := mul_nonneg (mul_pos r3 H.he).le (mul_nonneg hg.le (neg_nonneg.2 hν))
    rw [hV] at p1 p2
    rw [hu] at p1 p2 p3 p5
    linarith

/-- `⟪X, Y⟫ < 0`. -/
theorem ν_neg (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) (hk : 1 ≤ k) : ν < 0 := by
  have H := M.H
  by_contra! hν
  have hg := M.hg
  have hal := M.hal
  have hk1 := sub_nonneg.2 hk
  have hξ := sub_pos.2 (S.det N)
  have hw := M.w_pos S
  have a1 := (M.rowA S).2 hν
  have hks : k * s < c := by
    have h1 : 0 < s * ((p - ν * w) - (s - 1) * (R - ν ^ 2)) := by
      linarith [M.UC S, mul_nonneg (sub_pos.2 (M.CY S)).le (sub_nonneg.2 (M.UY S))]
    have h2 := pos_of_mul_pos_right h1 H.hs.le
    refine sub_pos.1 (pos_of_mul_pos_left (b := R - ν ^ 2) ?_ hξ.le)
    linarith [mul_pos H.hk h2]
  -- `K < k α`
  have hK : k * a - h * c < k * (h * c + a * (1 - k)) := by linarith [mul_pos H.hh (sub_pos.2 hks), mul_pos H.hk (sub_pos.2 (M.K_lt hk))]
  have hK0 := H.x0F4
  obtain ⟨u, hu⟩ : ∃ u, u = (1 + c - k) * ν + e := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ M.f_pos S
  have hgw := mul_pos hg hw
  have hy : 0 < u - (k - 1) * w := sub_pos.2 (hu ▸ M.DY S)
  have yT : h * (1 + c - k) * w ≤ (a - h) * u := hu ▸ (M.rowsT S).1
  have hKg := add_pos hK0 (mul_pos hg H.hh)
  -- `⟪F, P⟫` from below and from above
  have i1 : ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (u - (k - 1) * w) ≤ (k * a - h * c) * ((1 + c - k) * p + e * w) := by
    rw [hu]; linarith [mul_nonneg hg.le (M.DQ S), mul_nonneg hK0.le (sub_nonneg.2 ((M.far S).2 hk))]
  have i2 : k * ((1 + c - k) * p + e * w) ≤ u * (k * (1 + c - k) * w - (c - k) * u) := by
    rw [hu]; linarith [mul_nonneg (sub_nonneg.2 M.hck) (sub_nonneg.2 ((M.far S).2 hk)), mul_nonneg (mul_pos hg hg).le (sub_nonneg.2 a1)]
  have i3 : ((k * a - h * c) + (1 + c - k) * h) * (u + (1 + c - k) * w) ≤ (1 + c - k) * (k * b + h * e) + e * (k * a - h * c) := by
    refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := a) ?_ H.ha)
    rw [hu]; linarith [mul_nonneg hKg.le (mul_nonneg hg.le (sub_nonneg.2 (M.v_le S))), mul_nonneg (mul_pos hg H.hh).le (mul_nonneg H.hb.le hk1)]
  have i4 : k * ((k * a - h * c) + (1 + c - k) * h) * (u + (1 + c - k) * w) * (u - (k - 1) * w) ≤ (k * a - h * c) * (u * (k * (1 + c - k) * w - (c - k) * u)) := by
    linarith [mul_nonneg (mul_pos H.hk hy).le (sub_nonneg.2 i3), mul_nonneg H.hk.le (sub_nonneg.2 i1), mul_nonneg hK0.le (sub_nonneg.2 i2)]
  have i5 : (h * c + a * (1 - k)) * u ≤ (1 + c - k) * h * (u - (k - 1) * w) := by linarith [mul_nonneg hk1 (sub_nonneg.2 yT)]
  have i6 : a * (k * (1 + c - k) * w - (c - k) * u) ≤ (k * a - h * c) * (u + (1 + c - k) * w) := by linarith [mul_nonneg H.hc.le (sub_nonneg.2 yT)]
  have hz := mul_pos hu0 (add_pos hu0 hgw)
  have j1 := mul_nonneg (mul_pos (mul_pos H.hk hKg) (mul_pos H.ha (add_pos hu0 hgw))).le (sub_nonneg.2 i5)
  have j2 := mul_nonneg (mul_pos (mul_pos hg H.hh) H.ha).le (sub_nonneg.2 i4)
  have j3 := mul_nonneg (mul_pos (mul_pos hg H.hh) (mul_pos hK0 hu0)).le (sub_nonneg.2 i6)
  have j4 := mul_pos (mul_pos hz (mul_pos hKg H.ha)) (sub_pos.2 hK)
  have j5 := mul_pos (mul_pos hz (mul_pos hK0 hKg)) hal
  have j6 := mul_pos hz (mul_pos hK0 (mul_pos hK0 hK0))
  linarith

/-- `κ = h (1 + e) - k (1 - b) > 0`. -/
theorem κ_pos (M : MainSide N a b h c e k s t) : 0 < h * (1 + e) - k * (1 - b) :=
  pos_of_mul_pos_right ((mul_pos (sub_pos.2 M.ht1) M.H.x0F4).trans M.ord) M.H.hs.le

/-- The view `X - ν Y`, tilted by `-Y` and `-P`: the rim is 05142. -/
theorem p0_nonneg (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) (hk : 1 ≤ k) :
    0 ≤ b * (1 - k) + e * (1 - h) - (a * (1 - k) - c * (1 - h)) * ν := by
  have H := M.H
  have hν := neg_pos.2 (M.ν_neg S hk)
  by_contra! hc
  have hR := S.det N
  have q0 : 0 < a * (k - 1) + c * (1 - h) := by
    rcases M.h1.lt_or_eq with h2 | h2
    · linarith [mul_pos H.hc (sub_pos.2 h2), mul_nonneg H.ha.le (sub_nonneg.2 hk)]
    · linarith [mul_pos H.ha (sub_pos.2 (h2 ▸ M.hhk)), congrArg (c * ·) h2]
  have h9 : 0 < -(1 - b - h) - a * ν := by
    rcases le_or_gt (1 - b - h) 0 with h2 | h2
    · linarith [mul_pos H.ha hν]
    · have i1 : 0 < a * (e - k + 1) - c * (1 - b - h) := by
        refine pos_of_mul_pos_right (a := h) ?_ H.hh.le
        linarith [mul_pos H.ha M.κ_pos, mul_pos h2 H.x0F4]
      refine pos_of_mul_pos_right (a := a * (k - 1) + c * (1 - h)) ?_ q0.le
      linarith [mul_pos H.ha (neg_pos.2 hc), mul_nonneg (sub_nonneg.2 M.h1) i1.le]
  have f7 : 0 < (s - 1) * ν + t := pos_of_mul_pos_right (a := 1 + c - k) (by linarith [H.x2F7, mul_pos (sub_pos.2 M.hs) (M.f_pos S)]) M.hg.le
  exact S.rim M.L M.hn 5 [0, 5, 1, 4] [2] {2, 3, 5, 6, 7, 8} {0, 1, 4} (1, -ν, 0) (0, -1, 0) (0, 0, -1)
    (by num_lex [M.f_pos S, mul_pos H.hs hν, M.ht1]) (by num_lex [M.hH, mul_pos H.x0F4 hν, H.hh, mul_pos H.hk hν]) (by num_lex [M.XV S]) (by num_lex [])

/-- `a (k - 1) < k (1 - h)`. -/
theorem ak_lt (M : MainSide N a b h c e k s t) (hk : 1 ≤ k) : a * (k - 1) < k * (1 - h) := by
  have H := M.H
  have S := nums N
  have hν := M.ν_neg S hk
  have hk1 := sub_nonneg.2 hk
  have h0 := M.p0_nonneg S hk
  have hh : h < 1 := by
    refine M.h1.lt_of_ne fun h1 => ?_
    have := mul_pos H.ha (sub_pos.2 (h1 ▸ M.hhk))
    rw [h1] at h0
    linarith [mul_nonneg H.hb.le hk1, mul_pos this (neg_pos.2 hν)]
  -- `⟪x4 - x2, Y⟫ < 0`
  have h7 : 0 < k * (⟪x 5 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) - ((1 + c - k) * (⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) + e) :=
    pos_of_mul_pos_right (a := e) (by
      linarith [(M.far S).2 hk, mul_nonneg M.hg.le (sub_nonneg.2 ((M.rowA S).1 hν.le)), mul_pos M.hg ((sq_nonneg _).trans_lt (S.det N))]) H.he.le
  refine sub_pos.1 (pos_of_mul_pos_left (b := ⟪x 5 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) ?_ (M.w_pos S).le)
  linarith [mul_nonneg hk1 (sub_nonneg.2 (M.v_le S)), mul_pos (sub_pos.2 hh) h7, mul_nonneg (mul_nonneg (sub_pos.2 hh).le hk1) (neg_pos.2 hν).le]

/-- The far row for `1 ≤ k`, with `⟪X, D⟫` and `⟪Y, D⟫` eliminated. -/
theorem far_ge (M : MainSide N a b h c e k s t) (hk : 1 ≤ k) :
    ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) ≤
      (a - h) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) := by
  have H := M.H
  have S := nums N
  have hK := H.x0F4
  have ha := sub_pos.2 M.hah
  obtain ⟨-, r1, r2⟩ := M.rowsP S
  refine sub_nonneg.1 (nonneg_of_mul_nonneg_left (b := ⟪x 5 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) ?_ (M.w_pos S))
  linarith [mul_nonneg (add_pos (mul_pos M.hg M.hH) (mul_pos H.he hK)).le (sub_nonneg.2 (M.rowsT S).1), mul_nonneg (mul_pos ha M.hg).le (M.DQ S),
    mul_nonneg (mul_pos hK ha).le (sub_nonneg.2 ((M.far S).2 hk)), mul_nonneg (mul_pos ha M.hg).le (mul_nonneg (sub_pos.2 M.hhk).le (sub_nonneg.2 r1)),
    mul_nonneg (mul_pos ha M.hg).le (mul_nonneg H.hh.le (sub_nonneg.2 r2))]

/-- The view on the line of the facets 035 and 234, tilted by `x1 - x3`: the rim is 4351. -/
theorem rowDG (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) (hv : 0 < h * (1 + c - k + e) - ((1 + c - k) * (1 - b) - e * (a - h))) :
    (a + (1 - b - h)) * ((1 + c - k) * p + e * w) ≤ (h * (1 + c - k + e) - ((1 + c - k) * (1 - b) - e * (a - h))) * q := by
  have H := M.H
  by_contra! hc
  have hn := M.han
  have ha := sub_pos.2 M.hah
  have am := mul_pos H.ha M.m1
  obtain ⟨v, hv'⟩ : ∃ v, v = h * (1 + c - k + e) - ((1 + c - k) * (1 - b) - e * (a - h)) := ⟨_, rfl⟩
  rw [← hv'] at hv hc
  have e1 : (a - h) * v = (a + (1 - b - h)) * (1 + c - k) * h - a * ((1 + c - k) * (1 - b) - e * (a - h)) := by rw [hv']; ring
  have f0 : 0 < (v + (a + (1 - b - h)) * (1 + c - k)) * (k * b + h * e) + (a + (1 - b - h)) * e * (k * a - h * c) - v * (a * e + b * c) := by
    refine pos_of_mul_pos_right (a := h) ?_ H.hh.le
    linarith [mul_pos am M.hH, congrArg (· * (k * b + h * e)) e1, mul_pos hv (mul_pos H.hb H.x0F4), mul_pos (mul_pos hn (mul_pos H.hh H.he)) H.x0F4]
  have f2 : 0 < (v + (a + (1 - b - h)) * (1 + c - k)) * (b * (1 - k) + e * (1 - h)) + (a + (1 - b - h)) * e * (a * (1 - k) - c * (1 - h)) + v * (a * e + b * c) := by
    have := mul_pos hv H.x5F2
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 M.h1) H.x2F3.le) (add_pos M.hg H.he).le
    rw [hv'] at *; linarith
  have f4 : 0 < k * (a + (1 - b - h)) - v := by
    refine pos_of_mul_pos_right (a := a - h) ?_ ha.le
    linarith [mul_nonneg hn.le (sub_pos.2 M.K_gt).le]
  have f8 : 0 < (v + (a + (1 - b - h)) * (1 + c - k)) * (1 - t) + (a + (1 - b - h)) * e * s - v * s := by
    refine pos_of_mul_pos_right (a := a - h) ?_ ha.le
    linarith [mul_nonneg hn.le M.h8, mul_pos am (show 0 < s + t - 1 by linarith [H.hst]), congrArg (· * (s + t - 1)) e1]
  have z5 : 0 < (a + (1 - b - h)) * ((1 + c - k) * ν + e) - v * w := by
    refine pos_of_mul_pos_right (a := a - h) ?_ ha.le
    linarith [mul_nonneg hn.le (sub_nonneg.2 (M.rowsT S).1), mul_pos am (M.w_pos S), congrArg (· * w) e1]
  exact S.rim M.L M.hn 4 [4, 3] [5, 1] {5, 7, 8} {0, 1, 2, 3, 4, 6}
    ((a + (1 - b - h)) * (1 + c - k), (a + (1 - b - h)) * e, -v) (-1, 0, -1) (0, 0, 0)
    (by num_lex [mul_pos hn H.x2F7]) (by num_lex [mul_pos H.he f4, H.ha, H.he, congrArg (· * (a + (1 - b - h))) hv']) (by num_lex []) (by num_lex [])

/-- The view `F`, tilted by `-P` and `x1 - x3`: the rim is 4351. -/
theorem dg_pos (M : MainSide N a b h c e k s t) (hk : k < 1) : 0 < h * (1 + c - k + e) - ((1 + c - k) * (1 - b) - e * (a - h)) := by
  have H := M.H
  have S := nums N
  by_contra! hc
  have hg := M.hg
  exact S.rim M.L M.hn 4 [4, 3] [5, 1] {5, 7, 8} {0, 1, 2, 3, 4, 6} (1 + c - k, e, 0) (0, 0, -1) (-1, 0, -1)
    (by num_lex [H.x2F7, mul_pos hg (sub_pos.2 M.ht1), mul_pos H.he H.hs])
    (by num_lex [mul_pos hg M.hH, mul_pos H.he H.x0F4, mul_pos hg H.hh, mul_pos H.he H.hk, M.han, H.he, mul_pos (sub_pos.2 hk) (mul_pos hg H.hb),
      mul_pos (sub_pos.2 hk) (mul_pos H.he H.ha), mul_nonneg (sub_pos.2 hk).le (mul_nonneg H.he.le (sub_nonneg.2 M.h1))])
    (by num_lex [M.FP S]) (by num_lex [M.f_pos S])


end Minimality.H29.MainSide
