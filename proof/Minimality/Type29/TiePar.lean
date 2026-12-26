module

public import Minimality.Type29.ChamberMH
public import Minimality.Type29.Rim

/-!
# Type 29: the tie with parallel facets 012 and 346

`s < 1`, `t (a - h) = (1 - s) b` and `t (k - c) = (1 - s) e`.  With `l = (1 - s) / t` in `(0, 1)`, `X = x 4 - x 1`, `P = x 3 - x 4` and `W = l X - (x 5 - x 1)` the
vertices are, over `x 1`,

`x 0 = h P - b W`,  `x 2 = k P + e W`,  `x 4 = X`,  `x 3 = X + P`,  `x 6 = X - t W`,  `x 5 = l X - W`.

* `⟪P + t W, W⟫ < 0`: the rim 12364 at `-W`.
* `⟪P + t W, W⟫ = 0`: the rims 0143 and 12364 at `x 2 - x 0 = (k - h) (P + t W) + m W`, `m = b + e - t (k - h) > 0`, leave `X` orthogonal to `x 2 - x 0` and
  `0 ≤ ⟪X, W⟫`.  The corner at `x 6` gives `0 ≤ ⟪X, P + t W⟫`, so `X` is orthogonal to `P` and `W`, and the view `P + t W = x 3 - x 6` works.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG
open Minimality.H29.Edge34 Minimality.EdgeTie Minimality.LexCell

namespace Minimality.H29.TiePar

variable {x : Fin 7 → ℝ³} {N : NF29 x} {b h e k t l R o f w r p : ℝ}

/-- `m > 0`. -/
private theorem m_pos (H : Cvx (h + l * b) b h (k - l * e) e k (1 - l * t) t) (hl0 : 0 < l) (hl : l < 1) : 0 < b + e - t * (k - h) := by
  have hl' := sub_pos.2 hl
  have h1 : t * (l + (1 - l) * h) < 1 - (1 - l) * b := by linarith [H.x0F8]
  have h2 : 0 < t * (l + (1 - l) * h) := mul_pos H.ht (by linarith [mul_pos hl' H.hh])
  have h3 : (k - h) * (1 - (1 - l) * b) < (b + e) * (l + (1 - l) * h) := by linarith [H.x2F3]
  refine pos_of_mul_pos_right (a := 1 - (1 - l) * b) ?_ (h2.trans h1).le
  linarith [mul_lt_mul_of_pos_left h3 H.ht, mul_lt_mul_of_pos_left h1 (add_pos H.hb H.he)]

/-- The tie is impossible.  `o = ⟪X, P⟫`, `f = ⟪X, W⟫`, `r = ⟪P, W⟫`. -/
private theorem scalar_false (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (L : Lt N (h + l * b) b h (k - l * e) e k (1 - l * t) t)
    (H : Cvx (h + l * b) b h (k - l * e) e k (1 - l * t) t)
    (G : Gram x R (l * R - f) (l * l * R - 2 * l * f + w) (R + o) (l * R + l * o - f - r) (R + 2 * o + p))
    (hl0 : 0 < l) (hl : l < 1) (ht : t < 1) (hkh : h < k) (hte : e ≤ t * k) (hw : 0 < w) (hU : 0 < p + 2 * t * r + t * t * w)
    (hUB : r + t * w ≤ 0) (hUC : 0 ≤ (1 - l) * (o + t * f) + (1 - t) * (r + t * w)) : False := by
  have hm := m_pos H hl0 hl
  have hl' := sub_pos.2 hl
  have g0 := mul_pos H.hk H.hb
  have g1 := mul_pos H.hh H.he
  have g2 := mul_pos hl0 H.hh
  have g3 := mul_pos hl0 H.hb
  have g4 := mul_pos hl' H.hh
  have g5 := mul_pos hl0 g0
  have g6 := mul_pos hl0 g1
  have g7 := mul_pos H.ht g4
  have hb := H.hb; have hh := H.hh; have he := H.he; have hk := H.hk; have ht0 := H.ht
  rcases hUB.lt_or_eq with hUB | hUB
  · exact rimG hn L G (l, -1, 0) (0, 0, 1) (0, 0, 0) 5 [1, 2] [3, 6, 4] {0, 1, 2, 3, 5, 8} {4, 6, 7} (by rim_lex []) (by rim_lex [])
      (by rim_lex [mul_neg_of_pos_of_neg H.hk hUB, mul_nonneg (sub_nonneg.2 hte) hw.le]) (by rim_lex [mul_pos H.ht hw])
  -- the view `x 2 - x 0`, with `r = -t w`; `T = ⟪P, x 2 - x 0⟫` and `o' = ⟪X, x 2 - x 0⟫`
  obtain rfl : r = -(t * w) := by linarith
  have hs1 : 0 < (k - h) * (p - t * t * w) := mul_pos (sub_pos.2 hkh) (by linarith)
  have hs2 := mul_pos hm hw
  have f3 : 0 < (b + e) * (l + (1 - l) * h) - (k - h) * (1 - (1 - l) * b) := by linarith [H.x2F3]
  have hmt := mul_pos hm hl'
  have hT : ∀ T : ℝ, T = (k - h) * p - (b + e) * (t * w) → 0 ≤ T ∧ (k - h) * o + (b + e) * f ≤ 0 := by
    rintro T rfl
    have hU' : ∀ i ∈ ({0, 2, 4, 6} : Finset (Fin 9)), LexPos3 (ffp (h + l * b) b h (k - l * e) e k (1 - l * t) t (k - h - l * (b + e)) (b + e) (h - k) i)
        (ffp (h + l * b) b h (k - l * e) e k (1 - l * t) t (k - l * e + 1) e (-k) i) (ffp (h + l * b) b h (k - l * e) e k (1 - l * t) t 0 0 0 i) := by
      rim_lex []
    have hD' : ∀ i ∈ ({1, 3, 5, 7, 8} : Finset (Fin 9)), LexPos3 (-ffp (h + l * b) b h (k - l * e) e k (1 - l * t) t (k - h - l * (b + e)) (b + e) (h - k) i)
        (-ffp (h + l * b) b h (k - l * e) e k (1 - l * t) t (k - l * e + 1) e (-k) i) (-ffp (h + l * b) b h (k - l * e) e k (1 - l * t) t 0 0 0 i) := by
      rim_lex [g5, g6]
    by_contra! hA
    have hbw := mul_pos hb hs2
    rcases lt_trichotomy ((k - h) * p - (b + e) * (t * w)) 0 with h' | h' | h'
    · exact rimG hn L G (k - h - l * (b + e), b + e, h - k) (k - l * e + 1, e, -k) (0, 0, 0) 4 [0, 1] [4, 3] _ _ hU' hD'
        (by rim_lex [mul_neg_of_pos_of_neg hh h']) (by rim_lex [])
    · exact rimG hn L G (k - h - l * (b + e), b + e, h - k) (k - l * e + 1, e, -k) (0, 0, 0) 4 [0, 1, 4] [3] _ _ hU' hD'
        (by rim_lex [congrArg (h * ·) h', hA h'.ge]) (by rim_lex [])
    · exact rimG hn L G (k - h - l * (b + e), b + e, h - k) (k - l * e + 1, e, -k) (0, 0, 0) 4 [1, 4, 3] [0] _ _ hU' hD'
        (by rim_lex [hA h'.le]) (by rim_lex [])
  obtain ⟨hT, ho⟩ := hT _ rfl
  have hbw := mul_pos H.ht hs2
  have hf : (k - h) * o + (b + e) * f = 0 ∧ 0 ≤ f := by
    by_contra! hA
    have hU' : ∀ i ∈ ({4, 6, 7} : Finset (Fin 9)), LexPos3 (ffp (h + l * b) b h (k - l * e) e k (1 - l * t) t (k - h - l * (b + e)) (b + e) (h - k) i)
        (ffp (h + l * b) b h (k - l * e) e k (1 - l * t) t (-l) 1 0 i) (ffp (h + l * b) b h (k - l * e) e k (1 - l * t) t 0 0 (-1) i) := by
      rim_lex []
    have hD' : ∀ i ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 9)), LexPos3 (-ffp (h + l * b) b h (k - l * e) e k (1 - l * t) t (k - h - l * (b + e)) (b + e) (h - k) i)
        (-ffp (h + l * b) b h (k - l * e) e k (1 - l * t) t (-l) 1 0 i) (-ffp (h + l * b) b h (k - l * e) e k (1 - l * t) t 0 0 (-1) i) := by
      rim_lex [g5, g6]
    refine rimG hn L G (k - h - l * (b + e), b + e, h - k) (-l, 1, 0) (0, 0, -1) 5 [4, 1, 2] [3, 6] _ _ hU' hD' ?_ (by rim_lex [])
    rcases ho.lt_or_eq with ho | ho
    · rim_lex [mul_nonneg hk.le hT, mul_pos he hs2]
    · rim_lex [mul_nonneg hk.le hT, mul_pos he hs2, hA ho]
  have hof : 0 ≤ o + t * f := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (1 - l) * (o + t * f)) hl'
  have h1 := mul_nonneg (sub_pos.2 hkh).le hof
  have h2 := mul_nonneg hm.le hf.2
  obtain rfl : f = 0 := (mul_eq_zero.1 (by linarith : (b + e - t * (k - h)) * f = 0)).resolve_left hm.ne'
  obtain rfl : o = 0 := (mul_eq_zero.1 (by linarith : (k - h) * o = 0)).resolve_left (sub_pos.2 hkh).ne'
  -- the view `x 3 - x 6`
  have hσ : 0 < p - t * t * w := by linarith
  rcases hte.lt_or_eq with hte | hte
  · exact rimG hn L G (1 - l * t, t, -1) (l, -1, 0) (-1, 0, 0) 6 [4, 6, 5, 0] [2, 1] {2, 3, 4, 6, 7, 8} {0, 1, 5} (by rim_lex [H.x0F8]) (by rim_lex [g3, g7, mul_pos ht0 g2])
      (by rim_lex [mul_pos hh hσ, mul_pos ht0 hw, mul_pos (sub_pos.2 ht) hw]) (by rim_lex [mul_pos hk hσ])
  · exact rimG hn L G (1 - l * t, t, -1) (l, -1, 0) (-1, 0, 0) 5 [4, 6, 5, 0] [2] {2, 3, 6, 7, 8} {0, 1, 4, 5} (by rim_lex [H.x0F8]) (by rim_lex [g3, g7, mul_pos ht0 g2])
      (by rim_lex [mul_pos hh hσ, mul_pos ht0 hw, mul_pos (sub_pos.2 ht) hw]) (by rim_lex [])

/-- **The facets 012 and 346 are not parallel** for `s < 1`, `h < k` on the side `P1456N` of the facet 1456. -/
theorem par_false {a c s : ℝ} (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht : t < 1) (hs : s < 1)
    (hkh : h < k) (hP : c ≤ k * s → s * e ≤ t * c) (hX : t * (a - h) = (1 - s) * b) (hZ : t * (k - c) = (1 - s) * e) : False := by
  obtain ⟨l, rfl⟩ : ∃ l, s = 1 - l * t := ⟨(1 - s) / t, by rw [div_mul_cancel₀ _ H.ht.ne']; ring⟩
  obtain rfl : a = h + l * b := mul_left_cancel₀ H.ht.ne' (by linarith)
  obtain rfl : c = k - l * e := mul_left_cancel₀ H.ht.ne' (by linarith)
  have hl0 : 0 < l := pos_of_mul_pos_left (by linarith : 0 < l * t) H.ht.le
  have hl : l < 1 := lt_of_mul_lt_mul_right (by linarith [H.hst] : l * t < 1 * t) H.ht.le
  have hte : e ≤ t * k := by
    by_contra! h'
    linarith [hP (by linarith [mul_lt_mul_of_pos_left h' hl0])]
  obtain ⟨X, hXd⟩ : ∃ X, X = x 4 - x 1 := ⟨_, rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P, P = x 3 - x 4 := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W, W = l • (x 4 - x 1) - (x 5 - x 1) := ⟨_, rfl⟩
  have e5 : x 5 - x 1 = l • X - W := by rw [hWd, hXd]; module
  have e3 : x 3 - x 1 = X + P := by rw [hPd, hXd]; module
  have G : Gram x ⟪X, X⟫ (l * ⟪X, X⟫ - ⟪X, W⟫) (l * l * ⟪X, X⟫ - 2 * l * ⟪X, W⟫ + ⟪W, W⟫) (⟪X, X⟫ + ⟪X, P⟫)
      (l * ⟪X, X⟫ + l * ⟪X, P⟫ - ⟪X, W⟫ - ⟪P, W⟫) (⟪X, X⟫ + 2 * ⟪X, P⟫ + ⟪P, P⟫) := by
    constructor <;> simp only [e5, e3, ← hXd, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm X, real_inner_comm P W] <;> ring
  obtain ⟨c1, c2, -, c4, c5⟩ := G.corner L
  have hpos : ∀ i j, i ≠ j → 0 < ⟪x i - x j, x i - x j⟫ := fun i j h => real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne h))
  have hB := hpos 4 6 (by decide)
  have hU := hpos 3 6 (by decide)
  rw [c4] at hB
  rw [c5] at hU
  have hUB := c1 ▸ hOB.1
  have hUC := c2 ▸ hOB.2.1
  exact scalar_false (fun h => hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj h)) L H G hl0 hl ht hkh hte
    (pos_of_mul_pos_right (by linarith : 0 < t * (t * ⟪W, W⟫)) H.ht.le |> fun h => pos_of_mul_pos_right h H.ht.le) (by linarith)
    (nonpos_of_mul_nonpos_right (by linarith : t * (⟪P, W⟫ + t * ⟪W, W⟫) ≤ 0) H.ht) (by linarith)

end Minimality.H29.TiePar
