module

public import Minimality.Type29.Numbers
public import Minimality.Type29.StageGOpen
public import Minimality.Type29.EndgameTie
public import Minimality.Type29.Edge34
public import Minimality.Type29.MoveRegion

/-!
# Type 29: the main side

`MainSide N a b h c e k s t`: a nopert of type 29 with `1 < s`, `q ≤ 0` and `J < 0`, and the walls that hold there.

The theorems below are the rows of the views in general position, in the numbers of `Nums`: `X = x4 - x1`, `Y = x5 - x1`, `P = x3 - x4` are the frame, `|Y| = 1`,
and `R = ⟪X, X⟫`, `ν = ⟪X, Y⟫`, `p = ⟪X, P⟫`, `w = ⟪Y, P⟫`, `q = ⟪P, P⟫`.  Every row is a polynomial inequality.
The other edges are `B = x4 - x6`, `C = x5 - x6`, `U = x3 - x6`, `A = x2 - x1`, `O = x0 - x1`, `D = x2 - x3`, `E = x0 - x5`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29 Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.Edge34 Minimality.H29.Transport
open Minimality.EdgeTie Minimality.LexCell

namespace Minimality.H29

variable {x : Fin 7 → ℝ³} {N : NF29 x} {a b h c e k s t δ R ν p w q : ℝ}

/-- The main side `1 < s`, `q ≤ 0`, `J < 0` with its walls. -/
structure MainSide (N : NF29 x) (a b h c e k s t : ℝ) : Prop extends GuardT a b h c e k s t where
  hN : IsFirstOrderNopert (univ.image x)
  hD : StageGDomain N
  L : Lt N a b h c e k s t
  H : Cvx a b h c e k s t
  h1 : h ≤ 1
  hq : a * (1 - k) - c * (1 - h) ≤ 0
  ord : (1 - t) * (k * a - h * c) < s * (h * (1 + e) - k * (1 - b))
  has : h * s ≤ a
  e01 : (1 - t) * a ≤ s * (b + h)

namespace MainSide

theorem hn (M : MainSide N a b h c e k s t) : ¬ LexAny29 (s0x_fac29 N.facets) := fun h => M.hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj h)

/-- The facet 345 has `x0` below. -/
theorem han (M : MainSide N a b h c e k s t) : 0 < a + (1 - b - h) := by rw [M.L.ha, M.L.hb, M.L.hh]; linarith [N.t345_0]

theorem hL (M : MainSide N a b h c e k s t) : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by
  linarith [M.ord, mul_pos M.H.hs (sub_pos.2 M.hhk)]

theorem hH (M : MainSide N a b h c e k s t) : 0 < k * b + h * e := add_pos (mul_pos M.H.hk M.H.hb) (mul_pos M.H.hh M.H.he)

theorem f2 (M : MainSide N a b h c e k s t) : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) :=
  F0_pos M.H M.ht1 M.h1 M.hhk M.hq

/-- The corner at `x6` is obtuse. -/
theorem corner (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) :
    (1 - s) * ((1 - s) * R - t * ν + p) - t * ((1 - s) * ν - t + w) ≤ 0 ∧ -s * ((1 - s) * R - t * ν + p) + (1 - t) * ((1 - s) * ν - t + w) ≤ 0 ∧
    -s * ((1 - s) * R - t * ν) + (1 - t) * ((1 - s) * ν - t) ≤ 0 := by
  have h := M.hD.hOB
  simp only [OB6, frv_edge M.L, S.nonpos] at h
  num_simp at h
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩

/-- `⟪B, P⟫ < 0`. -/
theorem BP (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) : 0 < (s - 1) * p + t * w := by
  have h := (Exchange.signsP N M.hD.hOB).1
  rw [frv_edge M.L, frv_edge M.L, S.neg] at h
  num_simp at h; linarith

/-- The exchange of 3 and 4 at `P`: `⟪C, P⟫ ≤ 0`, `0 ≤ ⟪E, P⟫` and `0 ≤ ⟪x0 - x2, P⟫`. -/
theorem rowsP (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) :
    (1 - t) * w ≤ s * p ∧ (a - h) * p + (1 - b) * w ≤ h * q ∧ (k - h) * q + (a + k - h - c) * p ≤ (b + e) * w := by
  have h := Exchange.exchange2 N M.hN M.hD.hOB (by linarith [M.L.ha, M.L.hh, M.hah])
    (by have := M.hHM; rw [M.L.ha, M.L.hb, M.L.hh, M.L.hc, M.L.he, M.L.hk] at this; linarith)
  simp only [frv_edge M.L, S.nonneg, S.nonpos] at h
  num_simp at h
  have hBP := M.BP S
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exfalso
    have hw : 0 < w := pos_of_mul_pos_right (a := s + t - 1) (by linarith [mul_pos M.H.hs hBP, mul_nonneg (sub_pos.2 M.hs).le h1]) (by linarith [M.H.hst])
    linarith [mul_pos (sub_pos.2 M.ord) hw, mul_nonneg M.H.hs.le (mul_nonneg (sub_pos.2 M.hhk).le (neg_nonneg.2 h2)),
      mul_nonneg M.H.hs.le (mul_nonneg M.H.hh.le (neg_nonneg.2 h3)), mul_nonneg M.H.x0F4.le h1]
  · exact ⟨by linarith, by linarith, by linarith⟩

/-- `0 ≤ ⟪A, C⟫`. -/
theorem AC (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) :
    0 ≤ -s * ((k - c) * R - e * ν + k * p) + (1 - t) * ((k - c) * ν - e + k * w) := by
  have h := (rowsC N M.hN M.hD.ha2 M.hD.hb0 M.L M.H M.ht1 M.hg M.hL M.f2).1
  rw [frv_edge M.L, frv_edge M.L, S.nonneg] at h
  num_simp at h; linarith

/-- `⟪Q, D⟫ ≥ 0`: the endgame. -/
theorem DQ (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) :
    0 ≤ (k * b + h * e) * ((k - 1) * w - ((1 + c - k) * ν + e)) - (k * a - h * c) * ((k - 1) * p - ((1 + c - k) * R + e * ν)) := by
  have h : 0 ≤ ⟪x 2 - x 3, QQ x h k⟫ := not_lt.1 fun h => EndgameTie.endgame N M.hN M.hD.hOB M.hD.ha2 M.hD.hb0 M.L M.H
    (add_pos (mul_pos M.H.ht M.H.x0F4) (mul_pos (sub_pos.2 M.hs) M.hH)) M.ht1 M.hg M.hhk M.hL h M.f2
  rw [frv_edge M.L, QQ_frv M.L, S.nonneg] at h
  num_simp at h; linarith

/-- `m₁ > 0`: otherwise the rim 0143 at `T` puts `D` below `Q`. -/
theorem m1 (M : MainSide N a b h c e k s t) : 0 < (1 + c - k) * (1 - b) - e * (a - h) := by
  by_contra! hm
  obtain ⟨h0, h4, h34⟩ := rowsT N M.hN M.hD.ha2 M.hD.hb0 M.L M.H M.toGuardT (by linarith)
  exact EndgameTie.endgame N M.hN M.hD.hOB M.hD.ha2 M.hD.hb0 M.L M.H (add_pos (mul_pos M.H.ht M.H.x0F4) (mul_pos (sub_pos.2 M.hs) M.hH)) M.ht1 M.hg M.hhk M.hL
    (below N M.L M.toGuardT (qP_pos N M.hN M.hD.hOB M.L M.H M.toGuardT M.hL h34) (qT_of N M.L M.H M.toGuardT h0 h4 h34)) M.f2

/-- The rim 1435 at `T`: `⟪Y, T⟫ ≤ 0 ≤ ⟪P, T⟫`. -/
theorem rowsT (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) :
    h * (1 + c - k) * w ≤ (a - h) * ((1 + c - k) * ν + e) ∧ (a - h) * ((1 + c - k) * p + e * w) ≤ h * (1 + c - k) * q := by
  have h := (rowsT' N M.hN M.hD.ha2 M.hD.hb0 M.L M.H M.toGuardT (by linarith [M.m1])).2
  rw [frv_edge M.L, frv_edge M.L, TT_frv, S.nonneg, S.nonpos] at h
  num_simp at h; exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- `⟪Q, P⟫ > 0`. -/
theorem QP (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) : (k * a - h * c) * p < (k * b + h * e) * w := by
  have h := qP_pos N M.hN M.hD.hOB M.L M.H M.toGuardT M.hL (rowsT' N M.hN M.hD.ha2 M.hD.hb0 M.L M.H M.toGuardT (by linarith [M.m1])).2.2
  rw [frv_edge M.L, QQ_frv M.L, S.lt] at h
  num_simp at h; linarith

theorem w_pos (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) : 0 < w := by
  by_contra! hw
  have hp := pos_of_mul_pos_right (a := k * a - h * c) (b := -p) (by linarith [M.QP S, mul_nonneg M.hH.le (neg_nonneg.2 hw)]) M.H.x0F4.le
  linarith [M.BP S, mul_pos (sub_pos.2 M.hs) hp, mul_nonneg M.H.ht.le (neg_nonneg.2 hw)]

theorem p_pos (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) : 0 < p :=
  pos_of_mul_pos_right ((mul_pos (sub_pos.2 M.ht1) (M.w_pos S)).trans_le (M.rowsP S).1) M.H.hs.le

theorem f_pos (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) : 0 < (1 + c - k) * ν + e :=
  pos_of_mul_pos_right ((mul_pos (mul_pos M.H.hh M.hg) (M.w_pos S)).trans_le (M.rowsT S).1) (sub_pos.2 M.hah).le

/-- `⟪D, Y⟫ < 0`. -/
theorem DY (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) : (k - 1) * w < (1 + c - k) * ν + e :=
  sub_pos.1 (pos_of_mul_pos_right (a := a - h) (by linarith [M.rowsT S, mul_pos M.hal (M.w_pos S)]) (sub_pos.2 M.hah).le)

/-- `⟪D, X⟫ < 0`. -/
theorem DX (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) : (k - 1) * p < (1 + c - k) * R + e * ν :=
  sub_pos.1 (pos_of_mul_pos_right (a := k * a - h * c) (by linarith [M.DQ S, mul_pos M.hH (sub_pos.2 (M.DY S))]) M.H.x0F4.le)

/-- `⟪C, Y⟫ > 0`. -/
theorem CY (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) : s * ν < 1 - t := by
  have h := S.sq_pos N M.L (i := 5) (j := 6) (by decide)
  num_simp at h
  exact sub_pos.1 (pos_of_mul_pos_right (a := s + t - 1) (by linarith [mul_pos (sub_pos.2 M.hs) h, mul_nonneg M.H.hs.le (neg_nonneg.2 (M.corner S).2.2)])
    (by linarith [M.H.hst]))

/-- `⟪U, Y⟫ ≥ 0`. -/
theorem UY (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) : (s - 1) * ν + t ≤ w := by
  have h := row_UY N M.hN M.L (sub_pos.2 M.hs) M.hg M.hq
  simp only [frv_edge M.L, S.nonneg, S.lt, S.neg] at h
  num_simp at h
  linarith [h (by linarith [M.CY S]) (by linarith [M.DY S])]

/-- `⟪C, U⟫ < 0`: at the view `-C`, tilted by `U` and `B`, the rim is 12364. -/
theorem UC (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) :
    -s * ((1 - s) * R - t * ν + p) + (1 - t) * ((1 - s) * ν - t + w) < 0 := by
  obtain ⟨h1, h2, h3⟩ := M.corner S
  refine h2.lt_of_ne fun h2 => ?_
  have h4 := (M.rowsP S).1
  have hC := S.sq_pos N M.L (i := 5) (j := 6) (by decide)
  num_simp at hC
  have hUB : (1 - s) * ((1 - s) * R - t * ν + p) - t * ((1 - s) * ν - t + w) < 0 := by
    refine h1.lt_of_ne fun h1 => M.hD.hZ ?_
    simp only [Z29, frv_edge M.L, S.inner, mul_eq_zero, S.pos.ne', false_or]
    num_simp
    exact ⟨by linarith, by linarith, by linarith⟩
  have H := M.H
  have h5 := M.CY S
  have hX : 0 < s * R - (1 - t) * ν := pos_of_mul_pos_right (a := s - 1) (by linarith [mul_pos H.ht (sub_pos.2 h5)]) (sub_pos.2 M.hs).le
  exact S.rim M.L M.hn 5 [1, 4, 6] [3, 2] {4, 6, 7} {0, 1, 2, 3, 5, 8} (s, t - 1, 0) (1 - s, -t, 1) (1 - s, -t, 0)
    (by num_lex [mul_pos (sub_pos.2 M.ht1) H.hk, mul_pos H.hs H.he, mul_pos (sub_pos.2 M.ht1) M.hg, H.hst])
    (by num_lex [mul_pos H.hs H.hh, M.hL, M.f2, H.x0F8, H.hst])
    (by num_lex []) (by num_lex [M.AC S])

/-- `⟪U, B⟫ < 0`. -/
theorem UB (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) : (1 - s) * ((1 - s) * R - t * ν + p) - t * ((1 - s) * ν - t + w) < 0 := by
  refine neg_of_mul_neg_right (a := s) ?_ M.H.hs.le
  linarith [mul_pos (sub_pos.2 M.hs) (neg_pos.2 (M.UC S)), mul_nonneg (a := s + t - 1) (by linarith [M.H.hst]) (sub_nonneg.2 (M.UY S))]

/-- `h s < a`. -/
theorem hsa (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) : h * s < a := by
  refine M.has.lt_of_ne fun h0 => ?_
  have h1 := (M.rowsT S).1
  rw [← h0] at h1
  linarith [mul_pos M.H.hh M.H.x2F7, mul_nonneg (mul_pos M.H.hh M.hg).le (sub_nonneg.2 (M.UY S))]

/-- `X` and `Y` are independent. -/
theorem _root_.Minimality.H29.Nums.det (N : NF29 x) (S : Nums x δ R ν p w q) : ν ^ 2 < R := by
  have h := (Gram.det_pos N (R := δ * R) (u := δ * ν) (d := δ) (n := ⟪x 4 - x 1, x 3 - x 1⟫) (m := ⟪x 5 - x 1, x 3 - x 1⟫) ⟨S.XX, S.XY, S.YY, rfl, rfl, rfl⟩).2
  exact sub_pos.1 (pos_of_mul_pos_right (a := δ * δ) (by linarith) (mul_pos S.pos S.pos).le)

/-- The view `ν⁺ Y - X`: `A` isn't below. -/
theorem rowA (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) :
    (ν ≤ 0 → (k - c) * R - e * ν + k * p ≤ 0) ∧ (0 ≤ ν → (k - c) * R - e * ν + k * p ≤ ν * ((k - c) * ν - e + k * w)) := by
  have hR := S.det N
  have key : ∀ b' : ℝ, 0 ≤ b' → s * b' < 1 - t → 0 ≤ b' - ν → b' * ν - R < 0 → b' * (ν + w) - (R + p) < 0 →
      0 ≤ b' * ((k - c) * ν - e + k * w) - ((k - c) * R - e * ν + k * p) := by
    intro b' h0 h1 h2 h3 h4
    have h := MoveRegion.rowW N M.hN M.L M.H M.hs M.hg M.h1 M.hq M.hL one_pos h0 (by linarith)
    have e1 : b' • (x 5 - x 1) - (1 : ℝ) • (x 4 - x 1) = frv x (-1, b', 0) := by simp only [frv]; module
    rw [e1] at h
    simp only [frv_edge M.L, S.nonneg, S.neg] at h
    num_simp at h
    linarith [h (by linarith) (by linarith) (by linarith)]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · linarith [key 0 le_rfl (by linarith [M.ht1]) (by linarith) (by linarith [sq_nonneg ν]) (by linarith [sq_nonneg ν, M.p_pos S])]
  · refine sub_nonneg.1 (key ν h0 (M.CY S) (by linarith) (by linarith) (neg_of_mul_neg_right (a := s) ?_ M.H.hs.le))
    linarith [M.UC S, mul_nonneg (sub_pos.2 (M.CY S)).le (sub_nonneg.2 (M.UY S)), mul_pos (mul_pos M.H.hs M.H.hs) (sub_pos.2 hR)]

/-- `Y · T ≤ 0` and the facet 234: `z = ⟪O, Y⟫ < 1`. -/
theorem z_lt (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) : h * w - (a - h) * ν + b < 1 :=
  sub_pos.1 (pos_of_mul_pos_right (a := 1 + c - k) (by linarith [M.m1, (M.rowsT S).1]) M.hg.le)

/-- `⟪X, V⟫ < 0` for the part `V` of `O` that is perpendicular to `Y`. -/
theorem XV (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) : h * (p - ν * w) < (a - h) * (R - ν ^ 2) := by
  have h1 : 0 < k * b + h * e - (k * a - h * c) * ν :=
    pos_of_mul_pos_right (a := s) (by linarith [M.hL, mul_pos M.H.x0F4 (sub_pos.2 (M.CY S))]) M.H.hs.le
  refine sub_pos.1 (pos_of_mul_pos_right (a := (k * a - h * c) * (1 + c - k)) ?_ (mul_pos M.H.x0F4 M.hg).le)
  linarith [mul_nonneg (sub_pos.2 M.hah).le (M.DQ S), mul_nonneg (sub_nonneg.2 (M.rowsT S).1) h1.le, mul_pos M.hal (sub_pos.2 (M.QP S))]

theorem hKh (M : MainSide N a b h c e k s t) : h ≤ k * a - h * c := by linarith [M.h4]

/-- `H' < k`: the facet 124 is up at `E`. -/
theorem hHk (M : MainSide N a b h c e k s t) : k * b + h * e < k :=
  sub_pos.1 (pos_of_mul_pos_right (a := 1 + c - k) (by linarith [mul_pos M.H.hk M.m1, mul_nonneg M.H.he.le (sub_nonneg.2 M.hKh)]) M.hg.le)

/-- The view `E`, tilted by `x4 - x0`: the rims 0143 and 01463 give `0 ≤ ⟪a X - b Y, E⟫`. -/
theorem rowE (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) :
    a * ((a - h) * (R - ν ^ 2) - h * (p - ν * w)) ≤ (1 - (h * w - (a - h) * ν + b)) * (b - a * ν) := by
  by_contra! hc
  have hz := M.z_lt S
  have H := M.H
  have i1 : (h - a) * R + (b - 1) * ν + h * p < 0 := by
    refine neg_of_mul_neg_right (a := a) ?_ H.ha.le
    linarith [mul_pos H.hb (sub_pos.2 hz)]
  have q1 := mul_pos (sub_pos.2 M.hs) (neg_pos.2 i1)
  have q2 := mul_pos H.ht (sub_pos.2 hz)
  have q3 := M.hHk
  have q4 := M.m1
  have q5 := H.x0F4
  have q6 := H.x5F2
  have q7 := H.x0F8
  have q8 := H.x0F7
  have q9 := H.hh
  have q10 := H.ha
  have q11 := M.han
  have q12 := H.x24
  rcases lt_or_ge 0 (gr R ν p w q (h - a, b, h) (h - a, b - 1, h)) with h0 | h0
  · num_simp at h0
    rcases lt_or_ge ((1 - b) * (s - 1)) ((a - h) * t) with h7 | h7
    · exact S.rim M.L M.hn 4 [3] [0, 1, 4] {0, 2, 4, 6} {1, 3, 5, 7, 8} (h - a, b - 1, h) (1 + a - h, -b, -h) (0, 0, 0)
        (by num_lex []) (by num_lex []) (by num_lex []) (by num_lex [])
    · exact S.rim M.L M.hn 5 [3] [0, 1, 4, 6] {0, 2, 4, 6, 7} {1, 3, 5, 8} (h - a, b - 1, h) (1 + a - h, -b, -h) (0, 0, 0)
        (by num_lex []) (by num_lex []) (by num_lex []) (by num_lex [])
  · have h3 : 0 < gr R ν p w q (h - a - 1, b, h - 1) (h - a, b - 1, h) := by
      refine pos_of_mul_pos_right (a := h) ?_ H.hh.le
      have := mul_nonneg (sub_nonneg.2 M.h1) (neg_nonneg.2 h0)
      num_simp at this ⊢; linarith
    num_simp at h3
    rcases lt_or_ge ((1 - b) * (s - 1)) ((a - h) * t) with h7 | h7
    · exact S.rim M.L M.hn 4 [3, 0] [1, 4] {0, 2, 4, 6} {1, 3, 5, 7, 8} (h - a, b - 1, h) (1 + a - h, -b, -h) (0, 0, 0)
        (by num_lex []) (by num_lex []) (by num_lex []) (by num_lex [])
    · exact S.rim M.L M.hn 5 [3, 0] [1, 4, 6] {0, 2, 4, 6, 7} {1, 3, 5, 8} (h - a, b - 1, h) (1 + a - h, -b, -h) (0, 0, 0)
        (by num_lex []) (by num_lex []) (by num_lex []) (by num_lex [])

/-- `⟪x3 - x1, V⟫ ≤ 0`: at the view `-V`, tilted by `-Y` and `X`, the rims are 14235 and 1235. -/
theorem ZV (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) :
    h * (p - ν * w) - (a - h) * (R - ν ^ 2) + h * (q - w ^ 2) - (a - h) * (p - ν * w) ≤ 0 := by
  by_contra! hc
  have H := M.H
  have h1 := M.XV S
  have h2 := M.z_lt S
  have h3 := (M.rowsT S).1
  have h4 : a * ν < b := by
    refine sub_pos.1 (pos_of_mul_pos_right (a := 1 - (h * w - (a - h) * ν + b)) ?_ (sub_pos.2 h2).le)
    linarith [M.rowE S, mul_pos H.ha (sub_pos.2 h1)]
  have h5 : 0 < h * w - (a - h) * ν + b := by
    rcases le_or_gt ν 0 with h | h
    · linarith [mul_pos H.hh (M.w_pos S), mul_nonneg (sub_pos.2 M.hah).le (neg_nonneg.2 h), H.hb]
    · linarith [mul_pos H.hh (M.w_pos S), mul_pos H.hh h]
  obtain ⟨z, hz⟩ : ∃ z, z = h * w - (a - h) * ν + b := ⟨_, rfl⟩
  rw [← hz] at h2 h5
  have f0 := mul_pos H.x0F4 h5
  have f2 : 0 < (a * e + b * c) + (a * (1 - k) - c * (1 - h)) * z := by
    linarith [mul_pos (sub_pos.2 h2) (add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)), mul_pos h5 H.x5F2]
  have f3 := mul_pos H.ha (sub_pos.2 h2)
  have f7 : 0 < (b - z) * (s - 1) + (a - h) * t := by
    refine pos_of_mul_pos_right (a := 1 + c - k) ?_ M.hg.le
    rw [hz]; linarith [mul_nonneg (sub_pos.2 M.hs).le (sub_nonneg.2 h3), mul_pos (sub_pos.2 M.hah) H.x2F7]
  have f6 : 0 ≤ (b - z) * (1 + c - k) + (a - h) * e := by rw [hz]; linarith
  have f8 : 0 < a * (1 - t) - (b - z + h) * s := by
    rw [hz]; linarith [mul_nonneg (mul_pos H.hs H.hh).le (sub_nonneg.2 (M.UY S)), mul_pos (sub_pos.2 (M.hsa S)) (sub_pos.2 (M.CY S))]
  have e1 := congrArg (· * ν) hz
  have e2 := congrArg (· * w) hz
  beta_reduce at e1 e2
  have hg := M.hg
  have hh := H.hh
  have hk := H.hk
  rcases lt_or_ge ((b - z) * k + h * e) 0 with f4 | f4
  · exact S.rim M.L M.hn 5 [3, 5, 1, 4] [2] {5, 6, 7, 8} {0, 1, 2, 3, 4} (a - h, z - b, -h) (0, -1, 0) (1, 0, 0)
      (by num_lex []) (by num_lex []) (by num_lex []) (by num_lex [])
  · exact S.rim M.L M.hn 4 [3, 5, 1] [2] {4, 5, 6, 7, 8} {0, 1, 2, 3} (a - h, z - b, -h) (0, -1, 0) (1, 0, 0)
      (by num_lex []) (by num_lex []) (by num_lex []) (by num_lex [])

/-- `v = ν + w ≤ b / a`. -/
theorem v_le (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) : a * (ν + w) ≤ b := by
  refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := 1 - (h * w - (a - h) * ν + b)) ?_ (sub_pos.2 (M.z_lt S)))
  linarith [M.rowE S, mul_nonneg M.H.ha.le (sub_nonneg.2 (M.ZV S)), mul_nonneg M.H.ha.le (sub_nonneg.2 (M.rowsP S).2.1)]

/-- The far rows: at `D` if `k < 1`, and at `-F = D - (k - 1) P` if `1 ≤ k`, the rim is 20564. -/
theorem far (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) :
    (k < 1 → k * (k - 1) * q + ((1 + c - k) * ((1 + c - k) * R + e * ν) + e * ((1 + c - k) * ν + e)) ≤ (2 * k - 1) * ((1 + c - k) * p + e * w)) ∧
    (1 ≤ k → (1 + c - k) * ((1 + c - k) * R + e * ν) + e * ((1 + c - k) * ν + e) ≤ k * ((1 + c - k) * p + e * w)) := by
  have H := M.H
  have hg := M.hg
  have dX := M.DX S
  have dY := M.DY S
  have dBX := mul_pos (sub_pos.2 M.hs) (sub_pos.2 dX)
  have dBY := mul_pos H.ht (sub_pos.2 dY)
  have dC : 0 < s * ((1 + c - k) * R + e * ν - (k - 1) * p) - (1 - t) * ((1 + c - k) * ν + e - (k - 1) * w) := by
    refine pos_of_mul_pos_right (a := k * a - h * c) ?_ H.x0F4.le
    linarith [mul_nonneg H.hs.le (M.DQ S), mul_pos M.hL (sub_pos.2 dY)]
  have hM := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hE := mul_nonneg (sub_nonneg.2 M.hKh) (sub_pos.2 dX).le
  have hE' := mul_pos (sub_pos.2 M.hHk) (sub_pos.2 dY)
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · by_contra! hc
    have hh := mul_pos H.hh (sub_pos.2 hc)
    have h5 : 0 < (h - a) * (-(1 + c - k) * R - e * ν + (k - 1) * p) + (b - 1) * (-(1 + c - k) * ν - e + (k - 1) * w) + h * (-(1 + c - k) * p - e * w + (k - 1) * q) := by
      refine pos_of_mul_pos_right (a := k) ?_ H.hk.le
      linarith
    exact S.rim M.L M.hn 5 [6, 5, 0] [2, 4] {0, 1, 4, 5} {2, 3, 6, 7, 8} (-(1 + c - k), -e, k - 1) (0, 0, -1) (0, 1, 0)
      (by num_lex [hM, M.hal, H.he]) (by num_lex [H.x4F2, H.x2F3, H.x2F7, H.x2F8])
      (by num_lex []) (by num_lex [])
  · by_contra! hc
    have hk' := sub_nonneg.2 hk
    have hh := mul_pos H.hh (sub_pos.2 hc)
    have hPX := mul_nonneg hk' (M.p_pos S).le
    have hPY := mul_nonneg hk' (M.w_pos S).le
    have h1 := mul_nonneg (sub_nonneg.2 M.hKh) hPX
    have h2 := mul_nonneg (sub_pos.2 M.hHk).le hPY
    have h5 : 0 < (h - a) * (-(1 + c - k) * R - e * ν) + (b - 1) * (-(1 + c - k) * ν - e) + h * (-(1 + c - k) * p - e * w) := by
      refine pos_of_mul_pos_right (a := k) ?_ H.hk.le
      linarith
    exact S.rim M.L M.hn 5 [6, 5, 0] [2, 4] {0, 1, 4, 5} {2, 3, 6, 7, 8} (-(1 + c - k), -e, 0) (0, 0, -1) (0, 1, 0)
      (by num_lex [mul_pos hg M.hH, mul_pos H.he H.x0F4, mul_pos hg H.hh, mul_pos H.he H.hk])
      (by num_lex [mul_nonneg hk' (add_pos (mul_pos H.hb hg) (mul_pos H.ha H.he)).le, mul_nonneg hk' (mul_nonneg H.he.le (sub_nonneg.2 M.h1)), H.x4F2, H.x2F3, H.x2F7,
        mul_nonneg hk' M.han.le, mul_pos hg (sub_pos.2 M.ht1), mul_pos H.he H.hs])
      (by num_lex [mul_nonneg hk' (M.BP S).le, mul_nonneg hk' (sub_nonneg.2 (M.rowsP S).1)]) (by num_lex [])

/-- The view `W = r X + π Y` on the line of the facets 023 and 1456, for `k < 1`: `⟪x0 - x3, W⟫ ≤ 0`, by the rims 036415 and 03415. -/
theorem row18 (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) (hk1 : k < 1) :
    (c * (1 - h) - a * (1 - k)) * ((h - 1) * p + b * ν - (1 + a - h) * R) + (b * (1 - k) + e * (1 - h)) * ((h - 1) * w + b - (1 + a - h) * ν) ≤ 0 := by
  by_contra! hcon
  have H := M.H
  have hg := M.hg
  have hk := sub_pos.2 hk1
  have h1 := sub_pos.2 (M.hhk.trans hk1)
  have hM := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hs1 := sub_pos.2 M.hs
  have ht1 := sub_pos.2 M.ht1
  obtain ⟨π, hπ⟩ : ∃ π, π = b * (1 - k) + e * (1 - h) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = c * (1 - h) - a * (1 - k) := ⟨_, rfl⟩
  have hp : 0 < π := by rw [hπ]; exact add_pos (mul_pos H.hb hk) (mul_pos H.he h1)
  have hr0 : 0 ≤ r := by linarith [M.hq]
  have f0 := add_pos_of_nonneg_of_pos (mul_nonneg hr0 M.hH.le) (mul_pos hp H.x0F4)
  have f1 := mul_nonneg hr0 H.hh.le
  have f2 : r * (b * (1 - k) + e * (1 - h)) - π * (c * (1 - h) - a * (1 - k)) = 0 := by rw [hπ, hr]; ring
  have f2' : 0 < b * (1 - k) + e * (1 - h) := hπ ▸ hp
  have f3 : 0 < a * π - (1 - b - h) * r := by rw [hπ, hr]; linarith [mul_pos h1 H.x5F2]
  have f4 := mul_pos hp H.hk
  have f6 : 0 < (1 + c - k) * π - e * r := by rw [hπ, hr]; linarith [mul_pos hk (add_pos hM f2')]
  have f8 := add_pos_of_nonneg_of_pos (mul_nonneg hr0 ht1.le) (mul_pos hp H.hs)
  rw [← hπ, ← hr] at hcon
  have d15 : 0 < r * ν + π := pos_of_mul_pos_right (a := 1 + c - k) (by linarith [mul_nonneg hr0 (M.f_pos S).le]) hg.le
  have hh := H.hh
  have ht := H.ht
  rcases lt_or_ge (r * t) (π * (s - 1)) with h7 | h7
  · obtain ⟨o1, o2, o3⟩ := M.corner S
    have hS : 0 < s + t - 1 := by linarith [H.hst]
    have hBB := S.sq_pos N M.L (i := 4) (j := 6) (by decide)
    num_simp at hBB
    have hBY : (1 - s) * ν - t < 0 := neg_of_mul_neg_right (a := s + t - 1) (by linarith [mul_pos H.hs hBB, mul_nonneg hs1.le (neg_nonneg.2 o3)]) hS.le
    have hBW : (1 - s) * (r * R + π * ν) - t * (r * ν + π) < 0 := by
      refine neg_of_mul_neg_right (a := s - 1) ?_ hs1.le
      linarith [mul_nonneg hr0 hBB.le, mul_pos (sub_pos.2 h7) (neg_pos.2 hBY)]
    have hUX : 0 < (1 - s) * R - t * ν + p := pos_of_mul_pos_right (a := s + t - 1) (by linarith [mul_pos ht1 (neg_pos.2 (M.UB S)), mul_pos ht (neg_pos.2 (M.UC S))]) hS.le
    exact S.rim M.L M.hn 6 [0, 3, 6, 4] [1, 5] {0, 1, 2, 4, 6, 7} {3, 5, 8} (-r, -π, 0) (-1, 0, 0) (1, 0, 1)
      (by num_lex []) (by num_lex []) (by num_lex [mul_nonneg hr0 hUX.le, mul_nonneg hp.le (sub_nonneg.2 (M.UY S))]) (by num_lex [])
  · exact S.rim M.L M.hn 5 [0, 3, 4] [1, 5] {0, 1, 2, 4, 6} {3, 5, 7, 8} (-r, -π, 0) (-1, 0, 0) (1, 0, 1)
      (by num_lex []) (by num_lex []) (by num_lex [mul_nonneg hr0 (M.p_pos S).le, mul_pos hp (M.w_pos S)]) (by num_lex [])

/-- `G = t (c - k) - (s - 1) e > 0`. -/
theorem G_pos (M : MainSide N a b h c e k s t) (S : Nums x δ R ν p w q) : 0 < t * (c - k) - (s - 1) * e := by
  have hC := S.sq_pos N M.L (i := 5) (j := 6) (by decide)
  num_simp at hC
  obtain ⟨-, -, o3⟩ := M.corner S
  have hS : 0 < s + t - 1 := by linarith [M.H.hst]
  have h1 := mul_nonneg hS.le (M.AC S)
  have h2 := M.UC S
  have h3 := (M.rowsP S).1
  refine pos_of_mul_pos_left (b := s * s * R - 2 * s * (1 - t) * ν + (1 - t) * (1 - t)) ?_ (by linarith)
  rcases le_or_gt (s * k - (1 - t) * c - s * e) 0 with h | h
  · linarith [mul_pos (mul_pos hS M.H.hk) (neg_pos.2 h2), mul_nonneg (neg_nonneg.2 h) (neg_nonneg.2 o3)]
  · linarith [mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.2 M.ht1).le (sub_nonneg.2 M.hck)) (mul_pos M.H.hs M.H.he)) (neg_pos.2 h2),
      mul_nonneg h.le (sub_nonneg.2 h3)]

end MainSide

end Minimality.H29
