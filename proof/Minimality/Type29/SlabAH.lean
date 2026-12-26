module

public import Minimality.Type29.Edge34
public import Minimality.Type29.EdgeStrata
public import Minimality.Type29.Rim

/-!
# Type 29: `k ≤ 1 + c`

Suppose `1 + c ≤ k`, and write `X`, `Y`, `Z` for `x 4 - x 1`, `x 5 - x 1`, `x 3 - x 1`.  Then `s < 1`, `h < k`, and one view direction is enough up to a tie:

* At `Y` the facets 015 and 1456 are edge-on.  Tilted so that both face the viewer, the rim is `0 1 4 2`; tilted the other way it is `0 2 4 6 5`.
  If both fail, then `x 0`, `x 2`, `x 4` are equally deep along `Y` (`rims_fail`): each other order of the depths contradicts one shape inequality (a facet, `V < 0`,
  or an edge view that is not live).
* In that tie, `x 5 - x 6` with the rim `1 2 3 5` works if `1 + c < k` (`tie_lt`, the corner at `x 6` is used here).
* If `1 + c = k` the facet 234 is edge-on at `Y` too.  The first tilt exists for `h < a`, and the tie is closed by `-Y` with the rim `0 5 6 4 2`, or by the
  part of `-X` orthogonal to `Y` with the rim `1 2 3 5` or `1 2 3 6 5` (`tie_eq`).
-/

@[expose] public section

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.LexCell Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView
open Minimality.H29.StageG Minimality.EdgeTie Minimality.H29K1 Minimality.H29S Minimality.H29.Edge34

namespace Minimality.SlabAH

variable {a b h c e k s t p q r R u d n m z : ℝ}

/-! ### The order of the depths along `Y` -/

/-- `5 ≤ 0` and `2 ≤ 0` along `y`. -/
private theorem key_V (hh : 0 < h) (hkh : h < k) (h50 : q ≤ -a * p + b * q + h * r)
    (h20 : -c * p - e * q + k * r ≤ -a * p + b * q + h * r) :
    p * (a * k - c * h) ≤ q * (h * (1 + e) - k * (1 - b)) := by
  nlinarith [mul_nonneg (sub_pos.2 hkh).le (sub_nonneg.2 h50), mul_nonneg hh.le (sub_nonneg.2 h20)]

/-- `{0, 4} ≤ {1, 2}` contradicts facet 012. -/
private theorem no_04_12 (hh : 0 < h) (hkh : h < k) (hQ : 0 < a * k - c * h) (hP : 0 < k * b + h * e) (hq : 0 < q)
    (h01 : -a * p + b * q + h * r ≤ 0) (h41 : p ≤ 0)
    (h02 : -a * p + b * q + h * r ≤ -c * p - e * q + k * r) : False := by
  have k1 : q * (k * b + h * e) ≤ p * (a * k - c * h) := by
    linarith only [mul_nonneg (sub_pos.2 hkh).le (neg_nonneg.2 h01),
      mul_nonneg hh.le (sub_nonneg.2 h02), hkh, h01, hh, h02]
  nlinarith [mul_pos hq hP, mul_nonneg (neg_nonneg.2 h41) hQ.le]

/-- `{2, 5} ≤ {0, 4}` contradicts `V < 0`. -/
private theorem no_25_04 (hh : 0 < h) (hkh : h < k) (hQ : 0 < a * k - c * h) (hV : h * (1 + c + e) < k * (1 + a - b))
    (hq : 0 < q) (h54 : q ≤ p) (h50 : q ≤ -a * p + b * q + h * r)
    (h20 : -c * p - e * q + k * r ≤ -a * p + b * q + h * r) : False := by
  have k1 := key_V hh hkh h50 h20
  linarith only [mul_nonneg hQ.le (sub_nonneg.2 h54), mul_pos hq (sub_pos.2 hV), k1, hQ, h54, hq,
    hV]

/-- `{2, 5} ≤ {0, 6}` with `2 ≤ 4` contradicts `V < 0` if `a k ≤ h (1 + c)`, and the edge view `x 2 - x 4`
(with facet 356 at `0`) otherwise. -/
private theorem no_25_06 (hh : 0 < h) (hkh : h < k) (ha : 0 < a) (hs : 0 < s)
    (hQ : 0 < a * k - c * h) (hV : h * (1 + c + e) < k * (1 + a - b))
    (h0 : 0 < s * (1 - b - h) + a * (1 - t))
    (h24 : 0 < a * k - h * (1 + c) → (1 + c) * (b + h - 1) ≤ a * (k - e))
    (hq : 0 < q) (h50 : q ≤ -a * p + b * q + h * r) (h56 : q ≤ s * p + t * q)
    (h24' : -c * p - e * q + k * r ≤ p)
    (h20 : -c * p - e * q + k * r ≤ -a * p + b * q + h * r) : False := by
  have k1 : p * (a * k - h * (1 + c)) ≤ q * (h * e - k * (1 - b)) := by
    linarith only [mul_nonneg (hh.trans hkh).le (sub_nonneg.2 h50),
      mul_nonneg hh.le (sub_nonneg.2 h24'), hh, hkh, h50, h24']
  have k2 := key_V hh hkh h50 h20
  rcases le_or_gt (a * k - h * (1 + c)) 0 with hA | hA
  · have k3 : 0 ≤ q * h * (h * (1 + c + e) - k * (1 + a - b)) := by
      linarith only [mul_nonneg hQ.le (sub_nonneg.2 k1),
        mul_nonneg (neg_nonneg.2 hA) (sub_nonneg.2 k2), hQ, k1, hA, k2]
    linarith only [mul_pos (mul_pos hq hh) (sub_pos.2 hV), k3, hq, hh, hV]
  · have h3 := h24 hA
    have k4 : (a * p - q * (b + h - 1)) * (a * k - h * (1 + c)) ≤ 0 := by
      linarith only [mul_nonneg ha.le (sub_nonneg.2 k1),
        mul_nonneg (mul_pos hq hh).le (sub_nonneg.2 h3), ha, k1, hq, hh, h3]
    have k5 : a * p ≤ q * (b + h - 1) := by
      by_contra hc
      push Not at hc
      linarith only [mul_pos (sub_pos.2 hc) hA, k4, hc, hA]
    linarith only [mul_nonneg hs.le (sub_nonneg.2 k5), mul_nonneg ha.le (sub_nonneg.2 h56),
      mul_pos hq h0, hs, k5, ha, h56, hq, h0]

/-- Facet 346 at `0`, and the edge view `x 0 - x 2` is not live. -/
private theorem shape_346 (hh : 0 < h) (hkh : h < k) (h7 : (1 - s) * b < t * (1 + a - h))
    (h02 : (c - a) * t + (1 - s) * (b + e) + (h - k) * t ≤ 0) :
    (1 - s) * (k * b + h * e) < t * (k - h) + t * (a * k - c * h) := by
  linarith only [mul_nonneg hh.le (neg_nonneg.2 h02), mul_pos (sub_pos.2 hkh) (sub_pos.2 h7), hh,
    h02, hkh, h7]

/-- `{2, 6} ≤ {0, 4}` is impossible. -/
private theorem no_26_04 (hh : 0 < h) (hkh : h < k) (hs : 0 < s) (hs1 : s < 1) (hQ : 0 < a * k - c * h)
    (h7 : (1 - s) * b < t * (1 + a - h)) (h02 : (c - a) * t + (1 - s) * (b + e) + (h - k) * t ≤ 0)
    (hq : 0 < q) (h64 : s * p + t * q ≤ p) (h60 : s * p + t * q ≤ -a * p + b * q + h * r)
    (h20 : -c * p - e * q + k * r ≤ -a * p + b * q + h * r) : False := by
  have g := shape_346 hh hkh h7 h02
  have k1 : p * ((k - h) * s + (a * k - c * h)) ≤ q * (k * b + h * e - (k - h) * t) := by
    linarith only [mul_nonneg (sub_pos.2 hkh).le (sub_nonneg.2 h60),
      mul_nonneg hh.le (sub_nonneg.2 h20), hkh, h60, hh, h20]
  have hX : 0 < (k - h) * s + (a * k - c * h) := add_pos (mul_pos (sub_pos.2 hkh) hs) hQ
  linarith only [mul_nonneg (sub_pos.2 hs1).le (sub_nonneg.2 k1),
    mul_nonneg hX.le (sub_nonneg.2 h64), mul_pos hq (sub_pos.2 g), hs1, k1, hX, h64, hq, g]

/-- `6` is not below both `4` and `5`. -/
private theorem no_6_45 (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hp : 0 ≤ p) (hq : 0 < q)
    (h64 : s * p + t * q ≤ p) (h65 : s * p + t * q ≤ q) : False := by
  rcases le_total p q with hpq | hpq
  · rcases hp.lt_or_eq with hp | hp
    · nlinarith [mul_nonneg ht.le (sub_nonneg.2 hpq), mul_pos (sub_pos.2 hst) hp]
    · nlinarith [mul_pos ht hq]
  · nlinarith [mul_nonneg hs.le (sub_nonneg.2 hpq), mul_pos (sub_pos.2 hst) hq]

variable {x : Fin 7 → ℝ³} {N : NF29 x}

/-- **Both rims fail only if `x 0`, `x 2`, `x 4` are equally deep along `Y`.**  `hw`: there is a tilt that turns the facets 015 and 1456 to the viewer and keeps 234. -/
private theorem rims_fail (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (G : Gram x R u d n m z) (hd : 0 < d)
    (hV : h * (1 + c + e) < k * (1 + a - b)) (h1 : h ≤ 1) (hk : 1 + c ≤ k) (hs : s < 1) (hw : 1 + c < k ∨ h < a)
    (h02 : (c - a) * t + (1 - s) * (b + e) + (h - k) * t ≤ 0) (h24 : 0 < a * k - h * (1 + c) → (1 + c) * (b + h - 1) ≤ a * (k - e)) :
    -a * u + b * d + h * m = u ∧ -c * u - e * d + k * m = u := by
  have hh := H.hh; have hc := H.hc; have he := H.he; have ha := H.ha; have hs0 := H.hs; have ht := H.ht
  have hkh : h < k := by linarith
  have hQ : 0 < a * k - c * h := by linarith [H.x0F4]
  have p1 := mul_pos ha (by linarith : 0 < k - 1)
  have p2 := mul_nonneg hc.le (sub_nonneg.2 h1)
  obtain ⟨v, w, y, hU1, hD1⟩ : ∃ v w y : ℝ, (∀ i ∈ ({1, 2, 3, 5, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 (ffp a b h c e k s t 0 (-1) 0 i) (ffp a b h c e k s t v 0 w i) (ffp a b h c e k s t 0 0 y i)) ∧ ∀ i ∈ ({0, 4} : Finset (Fin 9)),
      LexPos3 (-ffp a b h c e k s t 0 (-1) 0 i) (-ffp a b h c e k s t v 0 w i) (-ffp a b h c e k s t 0 0 y i) := by
    rcases hw with hw | hw
    · exact ⟨1, 0, 1, by rim_lex [], by rim_lex []⟩
    · refine ⟨-((a + h) / (2 * h)), 1, 0, ?_, by rim_lex []⟩
      have l1 : (a + h) / (2 * h) * h < a := by field_simp; linarith
      have l2 : 0 < e * ((a + h) / (2 * h) - 1) := mul_pos he (by rw [sub_pos, lt_div_iff₀ (by linarith)]; linarith)
      rcases hk.lt_or_eq with hk | hk <;> rim_lex []
  have first : 0 ≤ u ∧ -c * u - e * d + k * m ≤ -a * u + b * d + h * m ∧ -c * u - e * d + k * m ≤ u := by
    have no := no_04_12 (b := b) (e := e) (p := u) (q := d) (r := m) hh hkh hQ (add_pos (mul_pos H.hk H.hb) (mul_pos hh he)) hd
    rcases lt_or_ge (-a * u + b * d + h * m) (-c * u - e * d + k * m) with g1 | g1
    · exfalso
      rcases lt_or_ge 0 (-a * u + b * d + h * m) with g2 | g2
      · exact rimG hn L G (0, -1, 0) (v, 0, w) (0, 0, y) 4 [4] [2, 0, 1] _ _ hU1 hD1 (by rim_lex []) (by rim_lex [])
      · have g3 : 0 < u := not_le.1 fun g3 => no g2 g3 g1.le
        exact rimG hn L G (0, -1, 0) (v, 0, w) (0, 0, y) 4 [1, 4] [2, 0] _ _ hU1 hD1 (by rim_lex []) (by rim_lex [])
    rcases lt_or_ge u 0 with g2 | g2
    · exfalso
      rcases g1.lt_or_eq with g1 | g1
      · exact rimG hn L G (0, -1, 0) (v, 0, w) (0, 0, y) 4 [2, 0] [1, 4] _ _ hU1 hD1 (by rim_lex []) (by rim_lex [])
      · have g3 : 0 < -a * u + b * d + h * m := not_le.1 fun g3 => no g3 g2.le g1.ge
        exact rimG hn L G (0, -1, 0) (v, 0, w) (0, 0, y) 4 [2] [0, 1, 4] _ _ hU1 hD1 (by rim_lex []) (by rim_lex [])
    · refine ⟨g2, g1, not_lt.1 fun g3 => ?_⟩
      exact rimG hn L G (0, -1, 0) (v, 0, w) (0, 0, y) 4 [4, 2] [0, 1] _ _ hU1 hD1 (by rim_lex []) (by rim_lex [])
  obtain ⟨g0, g20, g24⟩ := first
  have hU : ∀ i ∈ ({2, 3, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 (ffp a b h c e k s t 0 (-1) 0 i) (ffp a b h c e k s t 0 0 (-1) i) (ffp a b h c e k s t 0 0 0 i) := by
    rcases hk.lt_or_eq with hk | hk <;> rim_lex []
  have hD : ∀ i ∈ ({0, 1, 4, 5} : Finset (Fin 9)),
      LexPos3 (-ffp a b h c e k s t 0 (-1) 0 i) (-ffp a b h c e k s t 0 0 (-1) i) (-ffp a b h c e k s t 0 0 0 i) := by rim_lex []
  have no1 := no_26_04 (p := u) (q := d) (r := m) hh hkh hs0 hs hQ (by linarith [H.x0F7]) h02 hd
  have no2 := no_25_04 (p := u) (q := d) (r := m) hh hkh hQ hV hd
  have no3 := no_25_06 (t := t) (p := u) (q := d) (r := m) hh hkh ha hs0 hQ hV (by linarith [H.x0F8]) h24 hd
  have no4 := no_6_45 hs0 ht H.hst g0 hd
  rcases le_or_gt (s * u + t * d) u with g64 | g64
  · have g56 : d < s * u + t * d := not_le.1 (no4 g64)
    have g05 : -a * u + b * d + h * m < d := not_le.1 fun g => no2 (by linarith) g g20
    have g24' : -c * u - e * d + k * m < u := by linarith
    exact (rimG hn L G (0, -1, 0) (0, 0, -1) (0, 0, 0) 5 [2, 4] [6, 5, 0] _ _ hU hD (by rim_lex []) (by rim_lex [])).elim
  rcases g24.lt_or_eq with g24' | g24'
  · exfalso
    rcases lt_or_ge (-a * u + b * d + h * m) d with g05 | g05
    · exact rimG hn L G (0, -1, 0) (0, 0, -1) (0, 0, 0) 5 [2, 4, 6] [5, 0] _ _ hU hD (by rim_lex []) (by rim_lex [])
    · have g56 := not_le.1 fun g => no3 g05 g g24 g20
      exact rimG hn L G (0, -1, 0) (0, 0, -1) (0, 0, 0) 5 [2, 4, 6, 5] [0] _ _ hU hD (by rim_lex []) (by rim_lex [])
  refine ⟨le_antisymm (not_lt.1 fun g40 => ?_) (by linarith), g24'⟩
  rcases lt_or_ge (-a * u + b * d + h * m) d with g05 | g05
  · exact rimG hn L G (0, -1, 0) (0, 0, -1) (0, 0, 0) 5 [4, 6] [5, 0, 2] _ _ hU hD (by rim_lex []) (by rim_lex [])
  · have g56 := not_le.1 fun g => no3 g05 g g24 g20
    exact rimG hn L G (0, -1, 0) (0, 0, -1) (0, 0, 0) 5 [4, 6, 5] [0, 2] _ _ hU hD (by rim_lex []) (by rim_lex [])

/-! ### The tie -/

/-- The tie for `1 + c < k`: the view `x 5 - x 6` with the rim `1 2 3 5`.  `hE`: the edge view `x 1 - x 5` is not live. -/
private theorem tie_lt (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (G : Gram x R u d n m z) (hd : 0 < d)
    (hdet : 0 < R * d - u * u) (h1 : h ≤ 1) (hk : 1 + c < k) (hke : k < 1 + c + e) (ht : t < 1) (hE : k * (s * (1 - b) + (1 - t) * a) ≤ h * (s * (1 + e) + (1 - t) * c))
    (hUC : -s * (n - s * R - t * u) + (1 - t) * (m - s * u - t * d) ≤ 0)
    (h04 : -a * u + b * d + h * m = u) (h24 : -c * u - e * d + k * m = u) : False := by
  have hc := H.hc
  have hkh : h < k := by linarith
  have d0 : 0 < s * (1 - b - h) + a * (1 - t) := by linarith [H.x0F8]
  have hW : 0 < (a * k - c * h) + (k - h) := by linarith [H.x0F4]
  have g51 : 0 < s * u - (1 - t) * d := by
    refine pos_of_mul_pos_left (b := (a * k - c * h) + (k - h)) ?_ hW.le
    linarith [mul_nonneg hd.le (sub_nonneg.2 hE), mul_pos hd (mul_pos (sub_pos.2 H.hst) (sub_pos.2 hkh)), congrArg (s * h * ·) h24, congrArg (s * k * ·) h04]
  have hCC : 0 < (1 - t) * ((1 - t) * d - s * u) - s * ((1 - t) * u - s * R) :=
    pos_of_mul_pos_right (by linarith [sq_nonneg ((1 - t) * d - s * u), mul_pos (mul_pos H.hs H.hs) hdet] : 0 < d * _) hd.le
  have k1 : 0 ≤ (s * e + (1 - t) * c) - (k - 1) * s :=
    nonneg_of_mul_nonneg_right (by linarith [mul_pos H.hk d0] : 0 ≤ h * ((s * e + (1 - t) * c) - (k - 1) * s)) H.hh
  have k2 := mul_nonneg (sub_nonneg.2 h1) k1
  have k3 := mul_pos (by linarith : 0 < k - 1) d0
  have k4 := mul_pos (sub_pos.2 ht) (sub_pos.2 hke)
  have k5 := mul_pos H.he (sub_pos.2 H.hst)
  have k6 := mul_pos (sub_pos.2 H.hst) (sub_pos.2 hkh)
  have k7 := mul_pos H.hs (sub_pos.2 hkh)
  have k8 := mul_pos H.hk (sub_pos.2 ht)
  have k9 := mul_pos H.hs H.hh
  have k10 := H.hst
  exact rimG hn L G (s, t - 1, 0) (0, 1, 0) (0, 0, -1) 4 [3, 5, 1] [2] {0, 1, 2, 3} {4, 5, 6, 7, 8} (by rim_lex []) (by rim_lex []) (by rim_lex []) (by rim_lex [])

/-- The tie for `1 + c = k`. -/
private theorem tie_eq (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (G : Gram x R u d n m z)
    (hd : 0 < d) (hdet : 0 < R * d - u * u) (hV : h * (1 + c + e) < k * (1 + a - b)) (h1 : h ≤ 1) (hk : 1 + c = k) (hs : s < 1)
    (h04 : -a * u + b * d + h * m = u) (h24 : -c * u - e * d + k * m = u) : False := by
  obtain rfl := hk
  have hh := H.hh; have hc := H.hc; have he := H.he; have ha := H.ha; have hs0 := H.hs; have hst := H.hst
  have hA : 0 < 1 + a - h := by linarith
  have hmu : 0 < m - u := pos_of_mul_pos_right (by linarith [mul_pos he hd] : 0 < (1 + c) * (m - u)) H.hk.le
  have hu : 0 < u := pos_of_mul_pos_right (by linarith [mul_pos H.hb hd, mul_pos hh hmu] : 0 < (1 + a - h) * u) hA.le
  have hud : 0 < d - u := by
    have h3 : 0 < (1 + c) * ((1 + a - h) * (d - u)) := by linarith [mul_pos hd (sub_pos.2 hV), congrArg ((1 + c) * ·) h04, congrArg (h * ·) h24]
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h3 H.hk.le) hA.le
  have p1 := mul_pos hc ha
  have p2 := mul_nonneg hc.le (sub_nonneg.2 h1)
  have p3 := mul_pos (sub_pos.2 hs) hud
  have p4 := mul_pos (sub_pos.2 hst) hd
  rcases lt_or_ge ((1 + c) * (n - R)) (e * u) with hX | hX
  · exact rimG hn L G (0, 1, 0) (1, 0, 0) (0, 0, 1) 5 [6, 4, 2] [0, 5] {0, 1, 4, 5} {2, 3, 6, 7, 8} (by rim_lex [H.x0F4]) (by rim_lex []) (by rim_lex []) (by rim_lex [])
  have hT : 0 ≤ (d * n - u * m) - (R * d - u * u) := by
    refine nonneg_of_mul_nonneg_right (?_ : 0 ≤ (1 + c) * _) H.hk
    linarith [mul_nonneg hd.le (sub_nonneg.2 hX), congrArg (u * ·) h24]
  have q1 := mul_pos (by linarith : 0 < 1 + c - h) hu
  have q2 := mul_pos (by linarith : 0 < 1 + c - h) hmu
  have q3 := mul_nonneg (sub_nonneg.2 h1) hud.le
  have q4 := mul_pos hh hmu
  have q5 := mul_pos hh hd
  have q6 := mul_pos he hd
  have q7 := mul_pos hc hu
  have q8 := congrArg ((1 + c) * ·) h04
  have q9 := congrArg (h * ·) h24
  have q10 := mul_nonneg hc.le hT
  have q11 := mul_pos (sub_pos.2 hs) hdet
  have q12 := mul_pos hs0 hdet
  rcases lt_or_ge (d * (t - 1) + u * s) 0 with h8 | h8
  · exact rimG hn L G (d, -u, 0) (0, 0, -1) (0, 0, 0) 4 [3, 5] [1, 2] {0, 1, 2, 3} {4, 5, 6, 7, 8} (by rim_lex []) (by rim_lex []) (by rim_lex []) (by rim_lex [])
  · exact rimG hn L G (d, -u, 0) (0, 0, -1) (0, 0, 0) 5 [3, 6, 5] [1, 2] {0, 1, 2, 3, 8} {4, 5, 6, 7} (by rcases h8.lt_or_eq with h8 | h8 <;> rim_lex []) (by rim_lex [])
      (by rim_lex []) (by rim_lex [])

/-! ### The wall -/

private theorem planeSide_eq : PL29.PlaneSide x 2 5 6 0 1 = -(N.D ^ 2) * (N.s * N.h2) *
    (N.h0 * (N.s * (1 + -N.b2) + (1 - N.t) * -N.a2) - N.h2 * (N.s * (1 - N.b0) + (1 - N.t) * -N.a0)) := by
  unfold PL29.PlaneSide NF29.D
  rw [N.x0, N.x1, N.x2, N.x5, N.x6]
  simp only [nfP_sub, det3_nfV, det3c]
  ring

/-- `1 + c ≤ k` gives `s < 1`. -/
private theorem s_lt_one (H : Cvx a b h c e k s t) (hk : 1 + c ≤ k) : s < 1 := by
  by_contra! hs
  linarith [H.x2F7, mul_nonneg H.he.le (sub_nonneg.2 hs), mul_nonneg H.ht.le (sub_nonneg.2 hk)]

/-- **`1 + c < k` is impossible, and for `h < a` so is `1 + c = k`.** -/
theorem slab (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) : N.a2 + N.h2 ≤ 1 ∧ (N.h0 < -N.a0 → N.a2 + N.h2 < 1) := by
  have key : 1 + -N.a2 ≤ N.h2 → 1 + -N.a2 < N.h2 ∨ N.h0 < -N.a0 → False := by
    intro hk hw
    have hn : ¬ LexAny29 (s0x_fac29 N.facets) := fun h => hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj h)
    have H := cvx_of N hD.ha2 hD.hb0
    have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have G : Gram x _ _ _ _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hd, hdet⟩ := G.det_pos N
    have h1 := Minimality.SlabH0.h0_le_one N hN hD
    have hs := s_lt_one H hk
    have hD2 := stageG_D2pos N
    have hV : N.h0 * (1 + -N.a2 + -N.b2) < N.h2 * (1 + -N.a0 - N.b0) := by have := hD.hV; unfold NF29.V at this; linarith
    obtain ⟨-, -, e24, e02, -, e15, -⟩ := Minimality.EdgeStrata.no_edge_cell_live N hD.ha2 hD.hb0 hD.hV hn
    have h02 : (-N.a2 - -N.a0) * N.t + (1 - N.s) * (N.b0 + -N.b2) + (N.h0 - N.h2) * N.t ≤ 0 := by
      by_contra! hc
      refine e02 ⟨?_, ?_⟩
      · rw [facing_eq, slk_1456, slk_1456]; exact mul_pos hD2 (by simp; linarith [H.hc])
      · rw [facing_eq, slk_346, slk_346]; exact mul_pos hD2 (by simp; linarith)
    have h24 : 0 < -N.a0 * N.h2 - N.h0 * (1 + -N.a2) → (1 + -N.a2) * (N.b0 + N.h0 - 1) ≤ -N.a0 * (N.h2 - -N.b2) := by
      intro hA
      by_contra! hc
      refine e24 ⟨?_, ?_⟩
      · rw [facing_eq, slk_015, slk_015]; exact mul_neg_of_pos_of_neg hD2 (by simp; linarith)
      · rw [facing_eq, slk_035, slk_035]; exact mul_neg_of_pos_of_neg hD2 (by simp; linarith)
    obtain ⟨h04, h24⟩ := rims_fail hn L H G hd hV h1 hk hs hw h02 h24
    rcases hk.lt_or_eq with hk | hk
    · have hc := H.hc
      refine tie_lt hn L H G hd hdet h1 hk (by linarith [N.t345_2]) (t_lt_one N hN hD) ?_ ((G.corner L).2.1 ▸ hD.hOB.2.1) h04 h24
      by_contra! hE
      refine e15 ⟨?_, ?_, ?_, ?_⟩
      · rw [facing_eq, slk_023, slk_023]
        exact mul_neg_of_pos_of_neg hD2 (by simp; linarith [mul_pos H.ha (by linarith : 0 < N.h2 - 1), mul_nonneg hc.le (sub_nonneg.2 h1)])
      · rw [facing_eq, slk_234, slk_234]; exact mul_neg_of_pos_of_neg hD2 (by simp; linarith)
      · rw [facing_eq, slk_346, slk_346]; exact mul_neg_of_pos_of_neg hD2 (by simp; linarith)
      · rw [planeSide_eq]; linarith [mul_pos (mul_pos hD2 (mul_pos N.hs N.hh2)) (sub_pos.2 hE)]
    · exact tie_eq hn L H G hd hdet hV h1 hk hs h04 h24
  exact ⟨not_lt.1 fun h => key (by linarith) (Or.inl (by linarith)), fun h => not_le.1 fun h' => key (by linarith) (Or.inr h)⟩

end Minimality.SlabAH
