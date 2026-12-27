module

public import Minimality.Type29.Edge34
public import Minimality.Type29.Rim
public import Minimality.Type29.EdgeStrata

/-!
# Type 29: `q ≤ 0` at `s = 1`

Write `X`, `Y`, `Z` for `x 4 - x 1`, `x 5 - x 1`, `x 3 - x 1` and `U = x 3 - x 6`.  At `s = 1` three facets are edge-on along `Y`: 015, 1456 and 346.  If `q > 0`, then the
sign of the others is the same everywhere, and the tilt decides the rim of the view `-Y`.  The corner at `x 6` gives `0 ≤ ⟪U, Y⟫`.

* `h < a`: a tilt with the rim `0 1 4 3`.
* `a ≤ h` and `0 < ⟪U, Y⟫`, or `⟪x 0 - x 3, Y⟫ < 0`: the rim `0 1 4 6 3`.
* `⟪U, Y⟫ = 0 ≤ ⟪x 0 - x 3, Y⟫`: the rim `0 3 4 1 5`, unless also `h = 1`, `⟪x 0 - x 3, Y⟫ = 0` and `U` is orthogonal to `X`.  Then the view `b Y - a X` has the
  rim `1 2 3 5`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG
open Minimality.H29.Edge34 Minimality.EdgeTie Minimality.LexCell

namespace Minimality.H29.TieS1

variable {x : Fin 7 → ℝ³} {N : NF29 x} {a b h c e k t R u d n m z : ℝ}

private theorem scalar_false (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (L : Lt N a b h c e k 1 t) (H : Cvx a b h c e k 1 t) (G : Gram x R u d n m z)
    (hd : 0 < d) (hdet : 0 < R * d - u * u) (h1 : h ≤ 1) (hq : c * (1 - h) < a * (1 - k)) (hUB : 0 ≤ m - u - t * d)
    (hUC : -(n - R - t * u) + (1 - t) * (m - u - t * d) ≤ 0)
    (hUU : m - u - t * d = 0 → 0 < z - n - (n - R - t * u) - t * m) : False := by
  have hh := H.hh; have hc := H.hc; have ha := H.ha; have ht := H.ht; have hk := H.hk; have hb := H.hb; have h4 := H.x0F4
  have hk1 : k < 1 := sub_pos.1 (pos_of_mul_pos_right (by linarith [mul_nonneg hc.le (sub_nonneg.2 h1)] : 0 < a * (1 - k)) ha.le)
  have p1 := mul_pos hb hd
  have p2 := mul_pos ht hd
  have p3 := mul_nonneg hh.le hUB
  have p4 := mul_pos hh p2
  rcases lt_or_ge h a with hL | hL
  · have hU : ∀ i ∈ ({0, 2, 4, 6} : Finset (Fin 9)),
        LexPos3 (ffp a b h c e k 1 t 0 1 0 i) (ffp a b h c e k 1 t (2 * a) 0 (-(a + h)) i) (ffp a b h c e k 1 t 0 0 0 i) := by rim_lex []
    have hD : ∀ i ∈ ({1, 3, 5, 7, 8} : Finset (Fin 9)),
        LexPos3 (-ffp a b h c e k 1 t 0 1 0 i) (-ffp a b h c e k 1 t (2 * a) 0 (-(a + h)) i) (-ffp a b h c e k 1 t 0 0 0 i) := by
      rim_lex [mul_pos (sub_pos.2 hL) ha, mul_pos (sub_pos.2 hL) hh, mul_pos (sub_pos.2 hL) ht]
    rcases lt_or_ge (a * u) (b * d + h * m) with g | g
    · exact rimG hn L G (0, 1, 0) (2 * a, 0, -(a + h)) (0, 0, 0) 4 [0, 1] [4, 3] _ _ hU hD (by rim_lex []) (by rim_lex [])
    · have hu : 0 < u := pos_of_mul_pos_right (by linarith : 0 < (a - h) * u) (sub_pos.2 hL).le
      exact rimG hn L G (0, 1, 0) (2 * a, 0, -(a + h)) (0, 0, 0) 4 [3, 0] [1, 4] _ _ hU hD (by rim_lex []) (by rim_lex [])
  -- `⟪x 1, Y⟫ ≥ ⟪x 0, Y⟫` only below `x 3`
  have h03 : b * d + h * m ≤ a * u → u < 0 ∧ a * u - b * d - h * m < -m := fun g => by
    have hu : u < 0 := by by_contra! hu; linarith [mul_nonneg (sub_nonneg.2 hL) hu]
    have hm : m < 0 := by by_contra! hm; linarith [mul_nonneg hh.le hm, mul_neg_of_pos_of_neg ha hu]
    exact ⟨hu, by linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) hm.le, mul_neg_of_pos_of_neg ha hu]⟩
  have hU : ∀ i ∈ ({0, 2, 4, 6, 7} : Finset (Fin 9)),
      LexPos3 (ffp a b h c e k 1 t 0 1 0 i) (ffp a b h c e k 1 t 0 0 (-1) i) (ffp a b h c e k 1 t 0 0 0 i) := by rim_lex []
  have hD : ∀ i ∈ ({1, 3, 5, 8} : Finset (Fin 9)),
      LexPos3 (-ffp a b h c e k 1 t 0 1 0 i) (-ffp a b h c e k 1 t 0 0 (-1) i) (-ffp a b h c e k 1 t 0 0 0 i) := by rim_lex []
  rcases hUB.lt_or_eq with hUB | hUB
  · rcases lt_or_ge (a * u) (b * d + h * m) with g | g
    · exact rimG hn L G (0, 1, 0) (0, 0, -1) (0, 0, 0) 5 [0, 1] [4, 6, 3] _ _ hU hD (by rim_lex []) (by rim_lex [])
    · obtain ⟨hu, h03⟩ := h03 g
      exact rimG hn L G (0, 1, 0) (0, 0, -1) (0, 0, 0) 5 [1, 4] [6, 3, 0] _ _ hU hD (by rim_lex []) (by rim_lex [])
  rcases lt_or_ge (-a * u + b * d + h * m) m with g0 | g0
  · have g : a * u < b * d + h * m := not_le.1 fun g => by linarith [(h03 g).2]
    exact rimG hn L G (0, 1, 0) (0, 0, -1) (0, 0, 0) 5 [3, 0, 1] [4, 6] _ _ hU hD (by rim_lex []) (by rim_lex [])
  have hUU := hUU hUB.symm
  have hU : ∀ i ∈ ({0, 1, 2, 4, 6} : Finset (Fin 9)),
      LexPos3 (ffp a b h c e k 1 t 0 1 0 i) (ffp a b h c e k 1 t 1 t (-1) i) (ffp a b h c e k 1 t 1 (t - 1) 0 i) := by
    rcases hL.lt_or_eq with hL | hL <;> rim_lex []
  have hD : ∀ i ∈ ({3, 5, 7, 8} : Finset (Fin 9)),
      LexPos3 (-ffp a b h c e k 1 t 0 1 0 i) (-ffp a b h c e k 1 t 1 t (-1) i) (-ffp a b h c e k 1 t 1 (t - 1) 0 i) := by rim_lex []
  rcases g0.lt_or_eq with g0 | g0
  · exact rimG hn L G (0, 1, 0) (1, t, -1) (1, t - 1, 0) 5 [0, 3, 4] [1, 5] _ _ hU hD (by rim_lex []) (by rim_lex [])
  have q1 := mul_nonneg (sub_nonneg.2 h1) hUU.le
  have q2 := mul_nonneg (by linarith : 0 ≤ 1 + a - h) (by linarith [congrArg ((1 - t) * ·) hUB] : 0 ≤ n - R - t * u)
  by_cases hw : 0 < (1 - h) * (z - n - (n - R - t * u) - t * m) + (1 + a - h) * (n - R - t * u)
  · exact rimG hn L G (0, 1, 0) (1, t, -1) (1, t - 1, 0) 5 [0, 3, 4] [1, 5] _ _ hU hD (by rim_lex [congrArg (b * ·) hUB, congrArg (t * ·) hUB]) (by rim_lex [])
  obtain rfl : h = 1 := by
    have := (mul_eq_zero.1 (by linarith : (1 - h) * (z - n - (n - R - t * u) - t * m) = 0)).resolve_right hUU.ne'
    linarith
  have hUX := (mul_eq_zero.1 (by linarith : (1 + a - 1) * (n - R - t * u) = 0)).resolve_left (by linarith)
  have hW : 0 < a * R - b * u := pos_of_mul_pos_right (by linarith [mul_pos ha hdet, congrArg (u * ·) g0] : 0 < d * (a * R - b * u)) hd.le
  have q3 := mul_pos (sub_pos.2 hk1) ha
  have q4 : 0 < (k - c) * (a * R - b * u) := mul_pos (by linarith [mul_nonneg hk.le (sub_nonneg.2 hL)]) hW
  have q5 : a * n - b * m = a * R - b * u := by linarith [congrArg (a * ·) hUX, congrArg (b * ·) hUB, congrArg (t * ·) g0]
  exact rimG hn L G (a, -b, 0) (0, 0, -1) (0, 0, 0) 4 [3, 5] [1, 2] {0, 1, 2, 3} {4, 5, 6, 7, 8} (by rim_lex [mul_pos ha H.he, mul_pos hb hc])
    (by rim_lex [mul_pos hb hk, mul_pos hb hc, mul_pos ha H.he, mul_pos hb (sub_pos.2 hk1), mul_pos ha ht, H.x0F8]) (by rim_lex []) (by rim_lex [congrArg (k * ·) q5, congrArg (e * ·) g0])

/-- **Wall Q1**: `q ≤ 0` at `s = 1`. -/
def WallQ1N (N : NF29 x) : Prop := N.s = 1 → -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0)

theorem wallQ1_of (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) : WallQ1N N := by
  intro hs
  by_contra! hq
  have H := cvx_of N hD.ha2 hD.hb0
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 1 N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, hs.symm, rfl⟩
  have G : Gram x _ _ _ _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hs] at H
  obtain ⟨hd, hdet⟩ := G.det_pos N
  obtain ⟨c1, c2, -, -, c5⟩ := G.corner L
  have hUB := c1 ▸ hD.hOB.1
  have hUC := c2 ▸ hD.hOB.2.1
  have hU : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  rw [c5] at hU
  exact scalar_false (fun h => hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj h)) L H G hd hdet (Minimality.EdgeStrata.h0_le_one N hN hD) hq
    (nonneg_of_mul_nonneg_right (by linarith) H.ht) (by linarith) fun h => by linarith [congrArg (N.t * ·) h]

end Minimality.H29.TieS1
