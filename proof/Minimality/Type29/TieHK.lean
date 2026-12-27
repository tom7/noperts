module

public import MathlibSubset
public import Minimality.Type29.Edge34
public import Minimality.Type29.Rim
public import Minimality.Type29.EdgeStrata

/-!
# Type 29: the tie `h = k = 1`, and `h < k`

At `h = k = 1` the facets 1456 and 023 are parallel.  Write `X`, `Y`, `Z` for `x 4 - x 1`, `x 5 - x 1`, `x 3 - x 1` and `V = a X - b Y = x 3 - x 0`.

* `-V` on the rim 1235, then on 021465, gives `⟪Y, V⟫ ≤ 0 < ⟪X, V⟫`, `⟪x 2 - x 1, V⟫ = 0` and `⟪x 2 - x 1, Y⟫ ≥ 0` (`signs`).
* `-Y` on the rims 0143, 056432, 01463 and 05632 gives `1 ≤ s` and `⟪x 3 - x 6, Y⟫ = 0` (`perpY`).
* The rest is closed by `-V` if `a ≤ s`, by `-Y` if `s = 1 < a`, and for `1 < s < a` by `-Y` or `-V` if `⟪x 3 - x 6, X⟫ > 0` and by
  `x 6 - x 3` if it is zero (`tie_false`).

So `h < k` where the facets 1456 and 023 meet on the main side (`hk_lt`).
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG
open Minimality.H29.Edge34 Minimality.EdgeTie Minimality.LexCell

namespace Minimality.H29.TieHK

variable {x : Fin 7 → ℝ³} {a b c e s t R u d n m z : ℝ} {N : NF29 x}

/-- The products of the letters that decide the facings. -/
private theorem prods (H : Cvx a b 1 c e 1 s t) :
    0 < a - c ∧ 0 < a * e ∧ 0 < b * c ∧ 0 < (1 - t) * a - s * b ∧ 0 < t * a + (s - 1) * b := by
  refine ⟨?_, mul_pos H.ha H.he, mul_pos H.hb H.hc, ?_, ?_⟩ <;> linarith [H.x0F4, H.x0F8, H.x0F7]

/-- The signs at `V`. -/
private theorem signs (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (L : Lt N a b 1 c e 1 s t) (H : Cvx a b 1 c e 1 s t) (G : Gram x R u d n m z)
    (ht : t < 1) (hV : 0 < a * (a * R - b * u) - b * (a * u - b * d)) :
    a * u - b * d ≤ 0 ∧ 0 < a * R - b * u ∧ (a * n - b * m) - c * (a * R - b * u) - e * (a * u - b * d) = 0 ∧ 0 ≤ m - c * u - e * d := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := prods H
  have hU : ∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 9)), LexPos3 (ffp a b 1 c e 1 s t a (-b) 0 i) (ffp a b 1 c e 1 s t 0 0 (-1) i) (ffp a b 1 c e 1 s t 0 0 0 i) := by
    rim_lex [p1, p2, p3, H.ha]
  have hD : ∀ i ∈ ({4, 5, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 (-ffp a b 1 c e 1 s t a (-b) 0 i) (-ffp a b 1 c e 1 s t 0 0 (-1) i) (-ffp a b 1 c e 1 s t 0 0 0 i) := by
    rim_lex [p1, p2, p3, p4, p5, H.hb]
  have h1 : a * u - b * d ≤ 0 := by
    by_contra! h1
    have hA := pos_of_mul_pos_right (by linarith [mul_pos H.hb h1] : 0 < a * (a * R - b * u)) H.ha.le
    exact rimG hn L G (a, -b, 0) (0, 0, -1) (0, 0, 0) 4 [5, 1] [2, 3] _ _ hU hD (by rim_lex []) (by rim_lex [mul_pos H.hc hA, mul_pos H.he h1])
  have h0 : 0 ≤ a * u - b * d → 0 < a * R - b * u := fun h =>
    pos_of_mul_pos_right (by linarith [mul_nonneg H.hb.le h] : 0 < a * (a * R - b * u)) H.ha.le
  have h2 : (a * n - b * m) - c * (a * R - b * u) - e * (a * u - b * d) ≤ 0 := by
    by_contra! h2
    rcases h1.lt_or_eq with h | h
    · exact rimG hn L G (a, -b, 0) (0, 0, -1) (0, 0, 0) 4 [3] [5, 1, 2] _ _ hU hD (by rim_lex []) (by rim_lex [])
    · exact rimG hn L G (a, -b, 0) (0, 0, -1) (0, 0, 0) 4 [5] [1, 2, 3] _ _ hU hD (by rim_lex []) (by rim_lex [mul_pos H.hc (h0 h.ge), congrArg (e * ·) h])
  have h3 : 0 ≤ c * (a * R - b * u) + e * (a * u - b * d) := by
    by_contra! h3
    rcases h1.lt_or_eq with h | h
    · exact rimG hn L G (a, -b, 0) (0, 0, -1) (0, 0, 0) 4 [2, 3] [5, 1] _ _ hU hD (by rim_lex []) (by rim_lex [])
    · linarith [mul_pos H.hc (h0 h.ge), congrArg (e * ·) h]
  have hA : 0 < a * R - b * u := by
    rcases h1.lt_or_eq with h | h
    · exact pos_of_mul_pos_right (by linarith [mul_neg_of_pos_of_neg H.he h] : 0 < c * (a * R - b * u)) H.hc.le
    · exact h0 h.ge
  have hU' : ∀ i ∈ ({0, 1, 5} : Finset (Fin 9)), LexPos3 (ffp a b 1 c e 1 s t a (-b) 0 i) (ffp a b 1 c e 1 s t 0 1 0 i) (ffp a b 1 c e 1 s t 0 0 1 i) := by
    rim_lex [p1, p2, p3, H.ha]
  have hD' : ∀ i ∈ ({2, 3, 4, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 (-ffp a b 1 c e 1 s t a (-b) 0 i) (-ffp a b 1 c e 1 s t 0 1 0 i) (-ffp a b 1 c e 1 s t 0 0 1 i) := by
    rim_lex [p1, p2, p3, p4, p5, H.ha, H.hb]
  have view' := rimG hn L G (a, -b, 0) (0, 1, 0) (0, 0, 1) 6 [6, 5] [0, 2, 1, 4] _ _ hU' hD'
    (by rim_lex [mul_pos H.hs hA, mul_nonneg (sub_pos.2 ht).le (neg_nonneg.2 h1)])
  have f1 := mul_pos p1 hA
  have f2 := mul_nonneg (add_pos H.hb H.he).le (neg_nonneg.2 h1)
  have h4 : 0 ≤ (a * n - b * m) - c * (a * R - b * u) - e * (a * u - b * d) := by
    by_contra! h4
    exact view' (by rim_lex [f1, f2])
  refine ⟨h1, hA, h2.antisymm h4, ?_⟩
  by_contra! h5
  exact view' (by rim_lex [f1, f2])

/-- `⟪x 2, Y⟫ < ⟪x 0, Y⟫` and `⟪x 6, Y⟫ < ⟪x 5, Y⟫`. -/
private theorem depthY (H : Cvx a b 1 c e 1 s t) (hd : 0 < d) (hB : a * u - b * d ≤ 0) :
    0 < (b + e) * d - (a - c) * u ∧ 0 < (1 - t) * d - s * u := by
  obtain ⟨p1, p2, p3, p4, -⟩ := prods H
  constructor <;> refine pos_of_mul_pos_right (a := a) ?_ H.ha.le
  · linarith [mul_nonneg p1.le (neg_nonneg.2 hB), mul_pos (add_pos p2 p3) hd]
  · linarith [mul_pos p4 hd, mul_nonneg H.hs.le (neg_nonneg.2 hB)]

/-- `x 3 - x 6 ⊥ Y`, and `1 ≤ s`. -/
private theorem perpY (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (L : Lt N a b 1 c e 1 s t) (H : Cvx a b 1 c e 1 s t) (G : Gram x R u d n m z)
    (hd : 0 < d) (hB : a * u - b * d ≤ 0) (hr : 0 ≤ m - c * u - e * d) (hUB : (1 - s) * (n - s * R - t * u) - t * (m - s * u - t * d) ≤ 0)
    (hBB : 0 < (1 - s) * ((1 - s) * R - t * u) - t * ((1 - s) * u - t * d)) : 1 ≤ s ∧ m - s * u - t * d = 0 := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := prods H
  have pt := mul_pos H.ht hd
  obtain ⟨q1, q2⟩ := depthY H hd hB
  rcases lt_or_ge s 1 with hs | hs
  · exfalso
    have q3 : 0 < t * d - (1 - s) * u := by
      refine pos_of_mul_pos_right (a := a) ?_ H.ha.le
      linarith [mul_pos p5 hd, mul_nonneg (sub_pos.2 hs).le (neg_nonneg.2 hB)]
    have hU : ∀ i ∈ ({0, 2, 4, 6} : Finset (Fin 9)), LexPos3 (ffp a b 1 c e 1 s t 0 1 0 i) (ffp a b 1 c e 1 s t 0 0 (-1) i) (ffp a b 1 c e 1 s t 0 0 0 i) := by
      rim_lex [p1, p2, p3, H.hc]
    have hD : ∀ i ∈ ({1, 3, 5, 7, 8} : Finset (Fin 9)),
        LexPos3 (-ffp a b 1 c e 1 s t 0 1 0 i) (-ffp a b 1 c e 1 s t 0 0 (-1) i) (-ffp a b 1 c e 1 s t 0 0 0 i) := by
      rim_lex [H.ha, H.hs]
    rcases lt_or_ge u 0 with h | h
    · exact rimG hn L G (0, 1, 0) (0, 0, -1) (0, 0, 0) 4 [0, 1, 4] [3] _ _ hU hD (by rim_lex []) (by rim_lex [])
    rcases lt_trichotomy u m with h' | h' | h'
    · exact rimG hn L G (0, 1, 0) (0, 0, -1) (0, 0, 0) 4 [0, 1] [4, 3] _ _ hU hD (by rim_lex []) (by rim_lex [])
    · have hRn : 0 < R - n := pos_of_mul_pos_right (by linarith [congrArg (t * ·) h'] : 0 < (1 - s) * (R - n)) (sub_pos.2 hs).le
      exact rimG hn L G (0, 1, 0) (-1, 0, 0) (0, 0, -1) 4 [0, 1] [4, 3] {0, 2, 4, 6} {1, 3, 5, 7, 8}
        (by rim_lex [p1, p2, p3, H.hc]) (by rim_lex [H.ha, H.hs]) (by rim_lex []) (by rim_lex [])
    · exact rimG hn L G (0, 1, 0) (0, 0, 1) (0, 0, 0) 6 [5, 6, 4, 3] [2, 0] {0, 1, 4, 5, 6} {2, 3, 7, 8}
        (by rim_lex [p1, H.ha, H.hc]) (by rim_lex [p2, p3, H.ha, H.hs]) (by rim_lex []) (by rim_lex [])
  refine ⟨hs, ?_⟩
  rcases lt_trichotomy (m - s * u - t * d) 0 with h | h | h
  · exfalso
    rcases hs.lt_or_eq with hs1 | rfl
    · exact rimG hn L G (0, 1, 0) (0, 0, 1) (0, 0, 0) 5 [5, 6, 3] [2, 0] {0, 1, 4, 5, 6, 7} {2, 3, 8}
        (by rim_lex [p1, H.ha, H.hc]) (by rim_lex [p2, p3, H.ha, H.hs]) (by rim_lex []) (by rim_lex [])
    · linarith [mul_neg_of_pos_of_neg H.ht h]
  · exact h
  · exfalso
    have hU : ∀ i ∈ ({0, 2, 4, 6, 7} : Finset (Fin 9)), LexPos3 (ffp a b 1 c e 1 s t 0 1 0 i) (ffp a b 1 c e 1 s t 0 0 (-1) i) (ffp a b 1 c e 1 s t 0 0 0 i) := by
      rcases hs.lt_or_eq with h1 | h1 <;> rim_lex [p1, p2, p3, H.hc, H.ht]
    have hD : ∀ i ∈ ({1, 3, 5, 8} : Finset (Fin 9)),
        LexPos3 (-ffp a b 1 c e 1 s t 0 1 0 i) (-ffp a b 1 c e 1 s t 0 0 (-1) i) (-ffp a b 1 c e 1 s t 0 0 0 i) := by
      rim_lex [H.ha, H.hs]
    rcases lt_or_ge u 0 with h' | h'
    · exact rimG hn L G (0, 1, 0) (0, 0, -1) (0, 0, 0) 5 [0, 1, 4] [6, 3] _ _ hU hD (by rim_lex []) (by rim_lex [])
    · exact rimG hn L G (0, 1, 0) (0, 0, -1) (0, 0, 0) 5 [0, 1] [4, 6, 3] _ _ hU hD (by rim_lex []) (by rim_lex [mul_nonneg (sub_nonneg.2 hs) h'])

/-- **The tie `h = k = 1` is impossible.**  The hypotheses on the Gram matrix: `x 0 ≠ x 3`, `X` and `Y` are independent, and the corner at `x 6`. -/
private theorem tie_false (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (L : Lt N a b 1 c e 1 s t) (H : Cvx a b 1 c e 1 s t) (G : Gram x R u d n m z)
    (ht : t < 1) (hd : 0 < d) (hdet : 0 < R * d - u * u) (hV : 0 < a * (a * R - b * u) - b * (a * u - b * d))
    (hUB : (1 - s) * (n - s * R - t * u) - t * (m - s * u - t * d) ≤ 0) (hUC : -s * (n - s * R - t * u) + (1 - t) * (m - s * u - t * d) ≤ 0)
    (hBB : 0 < (1 - s) * ((1 - s) * R - t * u) - t * ((1 - s) * u - t * d))
    (hBC : (1 - s) * ((1 - t) * u - s * R) - t * ((1 - t) * d - s * u) ≤ 0)
    (hZ : n - s * R - t * u = 0 → m - s * u - t * d = 0 →
      0 < z - s * n - t * m ∧ (1 - s) * ((1 - t) * u - s * R) - t * ((1 - t) * d - s * u) ≠ 0) : False := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := prods H
  obtain ⟨hB, hA, hS, hr⟩ := signs hn L H G ht hV
  obtain ⟨hs, hUY⟩ := perpY hn L H G hd hB hr hUB hBB
  have pt := mul_pos H.ht hd
  have hUX : 0 ≤ n - s * R - t * u := nonneg_of_mul_nonneg_right (by rw [hUY] at hUC; linarith : 0 ≤ s * (n - s * R - t * u)) H.hs
  obtain ⟨q1, q2⟩ := depthY H hd hB
  rcases le_or_gt a s with has | has
  · have hcs : 0 < s - c := by linarith
    rcases hr.lt_or_eq with hr | hr
    · have hB' : a * u - b * d < 0 := hB.lt_of_ne fun h => by
        linarith [mul_nonneg H.ha.le hUX, mul_pos hcs hA, congrArg (b * ·) hUY, congrArg ((e - t) * ·) h]
      exact rimG hn L G (a, -b, 0) (0, 1, 0) (0, 0, -1) 5 [3, 0] [5, 1, 2] {0, 1, 2} {3, 4, 5, 6, 7, 8}
        (by rim_lex [p2, p3, H.ha]) (by rim_lex [p2, p3, p4, p5, H.ha, H.hb]) (by rim_lex []) (by rim_lex [])
    · have h1 : n - c * R - e * u = 0 := (mul_eq_zero.1 (by linarith [congrArg (b * ·) hr] : a * (n - c * R - e * u) = 0)).resolve_left H.ha.ne'
      linarith [mul_nonneg hd.le hUX, mul_pos hcs hdet, congrArg (d * ·) h1, congrArg (u * ·) hr, congrArg (u * ·) hUY]
  rcases hs.lt_or_eq with hs1 | rfl
  swap
  · exact rimG hn L G (0, 1, 0) ((1 + a) / 2, 0, -1) (0, 0, 0) 4 [0, 1] [4, 3] {0, 2, 4, 6} {1, 3, 5, 7, 8}
      (by rim_lex [p1, p2, p3, H.hc]) (by rim_lex [H.ha, mul_pos H.ht (sub_pos.2 has)])
      (by rim_lex []) (by rim_lex [])
  rcases hUX.lt_or_eq with hUX | hUX
  · rcases hB.lt_or_eq with hB | hB
    · have hU : ∀ i ∈ ({0, 1, 2, 4, 6, 7} : Finset (Fin 9)),
          LexPos3 (ffp a b 1 c e 1 s t 0 1 0 i) (ffp a b 1 c e 1 s t 1 0 0 i) (ffp a b 1 c e 1 s t 0 0 (-1) i) := by rim_lex [p1, p2, p3, H.hc]
      have hD : ∀ i ∈ ({3, 5, 8} : Finset (Fin 9)),
          LexPos3 (-ffp a b 1 c e 1 s t 0 1 0 i) (-ffp a b 1 c e 1 s t 1 0 0 i) (-ffp a b 1 c e 1 s t 0 0 (-1) i) := by rim_lex [H.ha, H.hs]
      rcases lt_or_ge u 0 with h | h
      · exact rimG hn L G (0, 1, 0) (1, 0, 0) (0, 0, -1) 6 [5, 1, 4] [6, 3, 0] _ _ hU hD (by rim_lex []) (by rim_lex [])
      · exact rimG hn L G (0, 1, 0) (1, 0, 0) (0, 0, -1) 6 [5, 1] [4, 6, 3, 0] _ _ hU hD (by rim_lex []) (by rim_lex [mul_nonneg (sub_pos.2 hs1).le h])
    · exact rimG hn L G (a, -b, 0) (0, 1, -1) (0, 0, -1) 4 [3, 5, 1] [2] {0, 1, 2, 3} {4, 5, 6, 7, 8}
        (by rim_lex [p1, p2, p3, H.ha]) (by rim_lex [p2, p3, p4, p5, H.hb]) (by rim_lex [mul_pos H.hc hA, congrArg (e * ·) hB]) (by rim_lex [])
  · obtain ⟨hUU, hBC'⟩ := hZ hUX.symm hUY
    replace hBC := hBC.lt_of_ne hBC'
    have hsc : (s - c) * (a * R - b * u) = (e - t) * (a * u - b * d) := by linarith [congrArg (a * ·) hUX, congrArg (b * ·) hUY]
    have q4 : 0 < (s - 1) * (b + e) + t * (a - c) := add_pos (mul_pos (sub_pos.2 hs1) (add_pos H.hb H.he)) (mul_pos H.ht p1)
    have q5 := H.x2F7
    have q7 := H.hst
    have q8 := H.ht
    have r1 := congrArg (s * ·) hUX
    have r2 := congrArg (t * ·) hUY
    have hd1 : [4, 6, 5, 0].IsChain fun i j : Fin 7 =>
        LexPos3 (dp a b 1 c e 1 s t R u d n m z (-s) (-t) 1 i - dp a b 1 c e 1 s t R u d n m z (-s) (-t) 1 j)
          (dp a b 1 c e 1 s t R u d n m z (s - 1) t 0 i - dp a b 1 c e 1 s t R u d n m z (s - 1) t 0 j)
          (dp a b 1 c e 1 s t R u d n m z s (t - 1) 0 i - dp a b 1 c e 1 s t R u d n m z s (t - 1) 0 j) := by
      rim_lex [congrArg (a * ·) hUX, congrArg (b * ·) hUY]
    rcases le_or_gt t e with h | h
    · have hsc' : s - c ≤ 0 := nonpos_of_mul_nonpos_left (hsc ▸ mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h) hB) hA
      have h0 : 0 ≤ (a - s) * (e - t) - (b + t) * (s - c) := by
        linarith [mul_nonneg (sub_pos.2 has).le (sub_nonneg.2 h), mul_nonneg (add_pos H.hb H.ht).le (neg_nonneg.2 hsc')]
      exact rimG hn L G (-s, -t, 1) (s - 1, t, 0) (s, t - 1, 0) 5 [2] [4, 6, 5, 0] {0, 1, 4, 5} {2, 3, 6, 7, 8}
        (by rcases h0.lt_or_eq with h0 | h0 <;> rcases h.lt_or_eq with h | h <;> rim_lex []) (by rim_lex [p2, p3, p4]) (by rim_lex []) hd1
    · rcases le_or_gt 0 ((a - s) * (e - t) - (b + t) * (s - c)) with h0 | h0
      · exact rimG hn L G (-s, -t, 1) (s - 1, t, 0) (s, t - 1, 0) 6 [2, 1] [4, 6, 5, 0] {0, 1, 5} {2, 3, 4, 6, 7, 8}
          (by rcases h0.lt_or_eq with h0 | h0 <;> rim_lex []) (by rim_lex [p2, p3, p4])
          (by rim_lex [congrArg (c * ·) hUX, congrArg (e * ·) hUY]) hd1
      · exact rimG hn L G (-s, -t, 1) (s - 1, t, 0) (s, t - 1, 0) 5 [1] [4, 6, 5, 0] {1, 5} {0, 2, 3, 4, 6, 7, 8}
          (by rim_lex []) (by rim_lex [p2, p3, p4]) (by rim_lex []) hd1

/-- **`h < k` where the facets 1456 and 023 meet on the main side.** -/
theorem hk_lt (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N)
    (hq : -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) ≤ 0) : N.h0 < N.h2 := by
  have H := cvx_of N hD.ha2 hD.hb0
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 := Minimality.EdgeStrata.h0_le_one N hN hD
  rcases h1.lt_or_eq with h1 | h1
  · by_contra! hk
    have k1 := mul_le_mul_of_nonneg_left (sub_le_sub_left hk 1) H.ha.le
    have hac : -N.a0 ≤ -N.a2 := le_of_mul_le_mul_right (by linarith) (sub_pos.2 h1)
    linarith [H.x0F4, mul_le_mul_of_nonneg_right hk H.ha.le, mul_le_mul_of_nonneg_left hac H.hh.le]
  rw [h1] at hq ⊢
  have := nonpos_of_mul_nonpos_right (by linarith : -N.a0 * (1 - N.h2) ≤ 0) H.ha
  refine lt_of_le_of_ne (by linarith) fun hk => ?_
  have L' : Lt N (-N.a0) N.b0 1 (-N.a2) (-N.b2) 1 N.s N.t := ⟨rfl, rfl, h1.symm, rfl, rfl, hk, rfl, rfl⟩
  rw [h1, ← hk] at H
  have G : Gram x _ _ _ _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := G.corner L'
  obtain ⟨hd, hdet⟩ := G.det_pos N
  have hZ := hD.hZ
  have hpos : ∀ i j, i ≠ j → 0 < ⟪x i - x j, x i - x j⟫ := fun i j h => real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne h))
  have hV := hpos 3 0 (by decide)
  have eV : x 3 - x 0 = -N.a0 • (x 4 - x 1) - N.b0 • (x 5 - x 1) := by
    rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP, h1]; module
  rw [eV, inner_sub_left, inner_sub_right (_ • _), inner_sub_right (_ • _)] at hV
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm (x 4 - x 1) (x 5 - x 1)] at hV
  refine tie_false (fun h => hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj h)) L' H G (t_lt_one N hN hD) hd hdet (by linarith)
    (e1 ▸ hD.hOB.1) (e2 ▸ hD.hOB.2.1) (e4 ▸ hpos 4 6 (by decide)) (e3 ▸ hD.hOB.2.2) fun hX hY => ⟨?_, fun h => hZ ⟨?_, ?_, e3.trans h⟩⟩
  · have := hpos 3 6 (by decide); rw [e5, hX, hY] at this; linarith
  · rw [e1, hX, hY]; ring
  · rw [e2, hX, hY]; ring

end Minimality.H29.TieHK
