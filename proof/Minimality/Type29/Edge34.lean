module

public import Minimality.Type29.Exchange
public import Minimality.Type29.RimCert

/-!
# Type 29: rows of the 4-rims with tilts, and the rows at the edge 34

* `row_lex`, `row_gen`: the rows of the rims 0143, 1235, 1435 at a view of the closed cone that one or two tilts bring into the open cone.
* Put `P = x3 - x4`.  The exchange of 3 and 4 gives two rows `0 ≤ ⟪P, w⟫` in each of its two cases (`cases34`), and the rims give more of them.  They add up (`cone_row`), and
  `OB6` refutes such a row for the `w` of `no_row34`.  So a case is impossible as soon as a positive combination of its rows is such a `w`.

The metric enters only through `OB6`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts

namespace Minimality.H29.Edge34

/-- The shape inequalities used: letters positive and the stated vertices strictly inside the stated facets. -/
structure Cvx (a b h c e k s t : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hh : 0 < h
  hc : 0 < c
  he : 0 < e
  hk : 0 < k
  hs : 0 < s
  ht : 0 < t
  hst : 1 < s + t
  x2F3 : 0 < a * e + a * (1 - k) - c * (1 - b - h)
  x0F4 : 0 < k * a - h * c
  x4F2 : 0 < (a * e + b * c) + (b * (1 - k) + e * (1 - h))
  x5F2 : 0 < (a * e + b * c) + (a * (1 - k) - c * (1 - h))
  x0F8 : 0 < (1 - t) * a - s * b - s * h + s
  x0F7 : 0 < t * a + (s - 1) * b - t * h + t
  x2F8 : 0 < (1 - t) * c + s * e - s * k + s
  x2F7 : 0 < t * (1 + c - k) - (s - 1) * e
  x24 : 0 < a * e + b * (1 + c - k) + e * (1 - h)

/-- The facet inequalities 035 and 234 at the common direction of the facets 1456 and 023. -/
theorem F0_pos {a b h c e k s t : ℝ} (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hhk : h < k) (hq : a * (1 - k) - c * (1 - h) ≤ 0) :
    0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) := by
  rcases le_or_gt k 1 with hk | hk
  · linarith [mul_pos H.hs (add_pos_of_nonneg_of_pos (mul_nonneg H.hb.le (sub_nonneg.2 hk)) (mul_pos H.he (sub_pos.2 (hhk.trans_le hk)))),
      mul_nonneg (sub_nonneg.2 ht1.le) (neg_nonneg.2 hq)]
  · linarith [mul_pos (sub_pos.2 hk) H.x0F8, mul_nonneg (sub_nonneg.2 h1) H.x2F8.le]

/-- A polynomial with lexicographically positive coefficients is positive for large `K`. -/
theorem eventually_lex {A B C : ℝ} (h : 0 < A ∨ 0 ≤ A ∧ (0 < B ∨ 0 ≤ B ∧ 0 < C)) : ∀ᶠ K : ℝ in Filter.atTop, 0 < K * (K * A + B) + C := by
  rcases h with hA | ⟨hA, hB | ⟨hB, hC⟩⟩
  · filter_upwards [Filter.eventually_gt_atTop ((1 - B) / A), Filter.eventually_gt_atTop (-C), Filter.eventually_ge_atTop 0] with K h1 h2 h0
    rw [div_lt_iff₀ hA] at h1
    nlinarith
  · filter_upwards [Filter.eventually_gt_atTop (-C / B), Filter.eventually_ge_atTop 0] with K h1 h0
    rw [div_lt_iff₀ hB] at h1
    nlinarith [mul_nonneg h0 (mul_nonneg h0 hA)]
  · filter_upwards [Filter.eventually_ge_atTop 0] with K h0
    nlinarith [mul_nonneg h0 (mul_nonneg h0 hA), mul_nonneg h0 hB]

section geom
variable {x : Fin 7 → ℝ³}

/-- A vertex outside a facet is on its inner side. -/
theorem inside (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {i : Fin 9} {j p : Fin 7}
    (hj : j ∈ s0x_S29 i) (hp : p ∉ s0x_S29 i) :
    0 < ffp a b h c e k s t (rimCpt a b h c e k s t p 0 - rimCpt a b h c e k s t j 0)
      (rimCpt a b h c e k s t p 1 - rimCpt a b h c e k s t j 1) (rimCpt a b h c e k s t p 2 - rimCpt a b h c e k s t j 2) i := by
  have h1 := (s0x_fac29 N.facets).hN i (x p) (x j)
  have h2 := (s0x_fac29 N.facets).zero i j hj
  have h3 := (s0x_fac29 N.facets).neg i p hp
  have e1 : x p - x j = -Y N (rimCpt a b h c e k s t p 0 - rimCpt a b h c e k s t j 0)
      (rimCpt a b h c e k s t p 1 - rimCpt a b h c e k s t j 1) (rimCpt a b h c e k s t p 2 - rimCpt a b h c e k s t j 2) := by
    rw [show x p - x j = (x p - x 1) - (x j - x 1) by abel, coord N L p, coord N L j]
    unfold Y; module
  rw [e1, inner_neg_right, inner_Y, ff_eq L, h2] at h1
  have hD := stageG_D2pos N
  by_contra hcon
  push Not at hcon
  linarith only [h1, h3, mul_nonneg hD.le (neg_nonneg.2 hcon)]

theorem cvx_of (N : NF29 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) :
    Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := by
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have i1 := inside N L (i := 7) (j := 3) (p := 0) (by decide) (by decide)
  have i2 := inside N L (i := 8) (j := 3) (p := 2) (by decide) (by decide)
  have i3 := inside N L (i := 8) (j := 3) (p := 0) (by decide) (by decide)
  simp [ffp, rimCpt] at i1 i2 i3
  exact
  { ha := neg_pos.2 N.ha0
    hb := hb0
    hh := N.hh0
    hc := neg_pos.2 ha2
    he := neg_pos.2 N.hb2
    hk := N.hh2
    hs := N.hs
    ht := N.ht
    hst := N.hst
    x2F3 := by linarith only [N.hE35]
    x0F4 := by nlinarith [N.hF5]
    x4F2 := by linarith only [N.hDG4]
    x5F2 := by linarith only [N.hDG5]
    x0F8 := by nlinarith [i3]
    x0F7 := by nlinarith [i1]
    x2F8 := by nlinarith [i2]
    x2F7 := by nlinarith [N.d234]
    x24 := by linarith only [N.hE24] }

/-- **The rows of the rims 0143, 1235, 1435 at a view with tilts.**  If `v`, tilted by `d` and then by `d'`, is in the open cone and a row is `≤ 0` at `v`, it is `0 ≤` at `d`. -/
theorem row_lex (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (m : Fin 3) {v d d' : Fin 3 → ℝ}
    (hv : ∀ i, 0 < -rimSgn m i * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∨ 0 ≤ -rimSgn m i * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧
      (0 < -rimSgn m i * ffp a b h c e k s t (d 0) (d 1) (d 2) i ∨
        0 ≤ -rimSgn m i * ffp a b h c e k s t (d 0) (d 1) (d 2) i ∧ 0 < -rimSgn m i * ffp a b h c e k s t (d' 0) (d' 1) (d' 2) i)) (j : Fin 4)
    (h0 : ⟪x (rimPair m j).1 - x (rimPair m j).2, Y N (v 0) (v 1) (v 2)⟫ ≤ 0) :
    0 ≤ ⟪x (rimPair m j).1 - x (rimPair m j).2, Y N (d 0) (d 1) (d 2)⟫ := by
  by_contra hd
  push Not at hd
  obtain ⟨K, hK, h1, h2⟩ := ((Filter.eventually_all.2 fun i => eventually_lex (hv i)).and ((Filter.eventually_ge_atTop 0).and
    (Filter.eventually_gt_atTop (⟪x (rimPair m j).1 - x (rimPair m j).2, Y N (d' 0) (d' 1) (d' 2)⟫ /
      -⟪x (rimPair m j).1 - x (rimPair m j).2, Y N (d 0) (d 1) (d 2)⟫)))).exists
  rw [div_lt_iff₀ (neg_pos.2 hd)] at h2
  have r := strict_rows N hN ha2 hb0 L m (v := fun n => -(K * (K * v n + d n) + d' n)) (fun i => by
    refine (hK i).trans_eq ?_
    fin_cases i <;> simp [ffp] <;> ring) j
  have e : Y N (-(K * (K * v 0 + d 0) + d' 0)) (-(K * (K * v 1 + d 1) + d' 1)) (-(K * (K * v 2 + d 2) + d' 2)) =
      -(K • (K • Y N (v 0) (v 1) (v 2) + Y N (d 0) (d 1) (d 2)) + Y N (d' 0) (d' 1) (d' 2)) := by unfold Y; module
  rw [← sub_nonpos, ← inner_sub_left, e, inner_neg_right, inner_add_right, real_inner_smul_right, inner_add_right, real_inner_smul_right] at r
  linarith only [h2, r, mul_nonneg h1 (mul_nonneg h1 (neg_nonneg.2 h0))]

/-- **Any row of the rims 0143, 1235, 1435** at any view `v` of the closed cone, with a direction `d` that enters the open cone from `v`. -/
theorem row_gen (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (m : Fin 3) {v d : Fin 3 → ℝ}
    (hv : ∀ i, 0 < -rimSgn m i * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∨
      (0 ≤ -rimSgn m i * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧ 0 < -rimSgn m i * ffp a b h c e k s t (d 0) (d 1) (d 2) i)) (j : Fin 4) :
    0 ≤ ⟪x (rimPair m j).1 - x (rimPair m j).2, Y N (v 0) (v 1) (v 2)⟫ :=
  row_lex N hN ha2 hb0 L m (v := 0) (d := v) (d' := d) (fun i => Or.inr ⟨by fin_cases i <;> simp [ffp], hv i⟩) j (by simp [Y])

/-- `(s + t - 1) Y` in the frame `x3 - x6, x4 - x6, x5 - x6`. -/
theorem frame_Y (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (w0 w1 w2 : ℝ) :
    (s + t - 1) • Y N w0 w1 w2 = -(((s + t - 1) * w2) • (x 3 - x 6) +
      (ffp a b h c e k s t w0 w1 w2 8) • (x 4 - x 6) + (ffp a b h c e k s t w0 w1 w2 7) • (x 5 - x 6)) := by
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel,
    show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, h6]
  simp [ffp, Y]; module

/-- `x1 - x4` and `x1 - x5` in the corner at `x6`. -/
theorem frame14 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (V : ℝ³) :
    (s + t - 1) * ⟪x 1 - x 4, V⟫ = (1 - t) * ⟪x 4 - x 6, V⟫ + t * ⟪x 5 - x 6, V⟫ := by
  rw [← real_inner_smul_left, ← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]
  congr 1; simp only [nfP]; module

theorem frame15 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (V : ℝ³) :
    (s + t - 1) * ⟪x 1 - x 5, V⟫ = s * ⟪x 4 - x 6, V⟫ + (1 - s) * ⟪x 5 - x 6, V⟫ := by
  rw [← real_inner_smul_left, ← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]
  congr 1; simp only [nfP]; module

/-- `frame_Y` against the edge 34. -/
theorem frame_P (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (w0 w1 w2 : ℝ) :
    (s + t - 1) * ⟪x 3 - x 4, Y N w0 w1 w2⟫ = -((s + t - 1) * w2 * ⟪x 3 - x 6, x 3 - x 4⟫) + ((1 - t) * w0 + s * (w1 + w2)) * ⟪x 4 - x 6, x 3 - x 4⟫ +
      (t * (w0 + w2) - (s - 1) * w1) * ⟪x 5 - x 6, x 3 - x 4⟫ := by
  rw [← real_inner_smul_right, frame_Y N L, inner_neg_right, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm (x 3 - x 6), real_inner_comm (x 4 - x 6), real_inner_comm (x 5 - x 6)]
  simp [ffp]; ring

/-- **No row at the edge 34**: `OB6` refutes `0 ≤ ⟪P, w⟫` for `F5 ≥ 0`, `F8 ≤ 0`, and `F7` of the sign of `⟪x5 - x6, P⟫`. -/
theorem no_row34 (N : NF29 x) (hOB : OB6 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) {w0 w1 w2 : ℝ}
    (r : 0 ≤ ⟪x 3 - x 4, Y N w0 w1 w2⟫) (h5 : 0 ≤ w2) (h8 : 0 ≤ (1 - t) * w0 + s * (w1 + w2)) (hne : 0 < w2 ∨ 0 < (1 - t) * w0 + s * (w1 + w2))
    (h7 : 0 ≤ ((s - 1) * w1 - t * (w0 + w2)) * ⟪x 5 - x 6, x 3 - x 4⟫) : False := by
  obtain ⟨hB, hU⟩ := Exchange.signsP N hOB
  have hsg : 0 < s + t - 1 := sub_pos.2 H.hst
  have e := frame_P N L w0 w1 w2
  have p0 := mul_nonneg hsg.le r
  have p1 := mul_nonneg (mul_nonneg hsg.le h5) hU.le
  have p2 := mul_nonneg h8 (neg_pos.2 hB).le
  rcases hne with h | h
  · linarith [mul_pos (mul_pos hsg h) hU]
  · linarith [mul_pos h (neg_pos.2 hB)]

/-- A row at a view that is a positive combination of two others. -/
theorem cone_row (N : NF29 x) {P : ℝ³} {α β γ u0 u1 u2 v0 v1 v2 w0 w1 w2 : ℝ} (hγ : 0 < γ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hu : 0 ≤ ⟪P, Y N u0 u1 u2⟫)
    (hv : 0 ≤ ⟪P, Y N v0 v1 v2⟫) (e0 : γ * w0 = α * u0 + β * v0) (e1 : γ * w1 = α * u1 + β * v1) (e2 : γ * w2 = α * u2 + β * v2) :
    0 ≤ ⟪P, Y N w0 w1 w2⟫ := by
  have e : γ • Y N w0 w1 w2 = α • Y N u0 u1 u2 + β • Y N v0 v1 v2 := by
    rw [show γ • Y N w0 w1 w2 = Y N (γ * w0) (γ * w1) (γ * w2) by unfold Y; module, e0, e1, e2]; unfold Y; module
  refine nonneg_of_mul_nonneg_right (a := γ) ?_ hγ
  rw [← real_inner_smul_right, e, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg hα hu) (mul_nonneg hβ hv)

/-- The exchange as rows at the edge 34. -/
theorem cases34 (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t)
    (hL : h < a) (hM : b * k + h * e < a * e + b * c) :
    (0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫ ∧ 0 ≤ ⟪x 3 - x 4, Y N (-a) (b - 1) h⟫ ∧ 0 ≤ ⟪x 3 - x 4, Y N (c - a) (b + e) (h - k)⟫) ∨
    (⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 4, Y N (a - c) (-b - e) (k - h)⟫ ∧ 0 ≤ ⟪x 3 - x 4, Y N a (1 - b) (-h)⟫) := by
  have hd : ∀ i j w0 w1 w2, w0 = rimCpt a b h c e k s t i 0 - rimCpt a b h c e k s t j 0 → w1 = rimCpt a b h c e k s t i 1 - rimCpt a b h c e k s t j 1 →
      w2 = rimCpt a b h c e k s t i 2 - rimCpt a b h c e k s t j 2 → ⟪x i - x j, x 3 - x 4⟫ ≤ 0 → 0 ≤ ⟪x 3 - x 4, Y N w0 w1 w2⟫ := by
    rintro i j _ _ _ rfl rfl rfl hh
    rw [show Y N _ _ _ = -(x i - x j) by
      rw [show x i - x j = (x i - x 1) - (x j - x 1) by abel, coord N L i, coord N L j]; unfold Y; module, inner_neg_right, real_inner_comm]
    linarith
  have e := Exchange.exchange2 N hN hOB (by linarith [L.ha, L.hh]) (by rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk] at hM; linarith)
  refine e.imp (fun h => ⟨h.1, hd 0 5 _ _ _ ?_ ?_ ?_ h.2.1, hd 0 2 _ _ _ ?_ ?_ ?_ h.2.2⟩) (fun h => ⟨h.1, hd 2 0 _ _ _ ?_ ?_ ?_ h.2.1, hd 5 0 _ _ _ ?_ ?_ ?_ h.2.2⟩) <;>
    simp [rimCpt] <;> ring

end geom
end Minimality.H29.Edge34
