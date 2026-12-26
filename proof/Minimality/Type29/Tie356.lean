module

public import Minimality.Type29.Rim
public import Minimality.Type29.Edge34

/-!
# Type 29: `h (1 + c) ≤ k a` where the facet 356 is parallel to `x 2 - x 4`

Suppose `(1 - t) (1 + c) + s e = s k`.  Then `1 + c = s g` and `k = e + (1 - t) g` for a `g > 0`, and with `U = x 3 - x 6`, `C = x 5 - x 6`

`x 2 - x 4 = k U + (t g - e) C`.

The rim `1 4 3 5` at `x 2 - x 4`, tilted by `-C`, has one peak because of the obtuse corner at `x 6`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG
open Minimality.H29.Edge34 Minimality.EdgeTie Minimality.LexCell

namespace Minimality.H29.Tie356

variable {x : Fin 7 → ℝ³} {N : NF29 x} {a b h e g s t R u d n m z : ℝ}

private theorem scalar_false (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (L : Lt N a b h (s * g - 1) e (e + (1 - t) * g) s t)
    (H : Cvx a b h (s * g - 1) e (e + (1 - t) * g) s t) (G : Gram x R u d n m z) (ht : t < 1) (hs : 1 < s) (hha : h < a) (hg : 0 < g)
    (h4 : (e + (1 - t) * g) * a < h * (s * g))
    (hUB : (1 - s) * (n - s * R - t * u) - t * (m - s * u - t * d) ≤ 0) (hBC : (1 - s) * ((1 - t) * u - s * R) - t * ((1 - t) * d - s * u) ≤ 0)
    (hCC : 0 < (1 - t) * ((1 - t) * d - s * u) - s * ((1 - t) * u - s * R))
    (hYY : 0 < dp a b h (s * g - 1) e (e + (1 - t) * g) s t R u d n m z (s * g) e (-(e + (1 - t) * g)) 2 -
      dp a b h (s * g - 1) e (e + (1 - t) * g) s t R u d n m z (s * g) e (-(e + (1 - t) * g)) 4) : False := by
  have ht0 := H.ht; have hs0 := H.hs; have he := H.he; have hk := H.hk; have hb := H.hb; have hh := H.hh
  have hS : 0 < s + t - 1 := by linarith
  have hr : 0 < t * g - e := pos_of_mul_pos_right (by linarith [H.x2F7] : 0 < (s + t - 1) * (t * g - e)) hS.le
  have p1 := mul_pos hk hb
  have p2 := mul_pos hh he
  have p3 := mul_pos hb (by linarith [mul_pos (sub_pos.2 hs) hg] : 0 < (s + t - 1) * g - e)
  have p4 := mul_pos he (sub_pos.2 hha)
  have p5 := mul_pos hg H.x0F8
  have p6 := mul_pos (sub_pos.2 ht) hk
  have p7 := mul_pos hs0 he
  have p8 := mul_pos (sub_pos.2 ht) (by linarith [mul_pos (sub_pos.2 hs) hg] : 0 < (s + t - 1) * g - e)
  have p9 := mul_pos hS hr
  have hU : ∀ i ∈ ({0, 1, 2, 3, 4, 6} : Finset (Fin 9)), LexPos3 (ffp a b h (s * g - 1) e (e + (1 - t) * g) s t (s * g) e (-(e + (1 - t) * g)) i)
      (ffp a b h (s * g - 1) e (e + (1 - t) * g) s t (-s) (1 - t) 0 i) (ffp a b h (s * g - 1) e (e + (1 - t) * g) s t 0 1 0 i) := by rim_lex []
  have hD : ∀ i ∈ ({5, 7, 8} : Finset (Fin 9)), LexPos3 (-ffp a b h (s * g - 1) e (e + (1 - t) * g) s t (s * g) e (-(e + (1 - t) * g)) i)
      (-ffp a b h (s * g - 1) e (e + (1 - t) * g) s t (-s) (1 - t) 0 i) (-ffp a b h (s * g - 1) e (e + (1 - t) * g) s t 0 1 0 i) := by rim_lex []
  -- `B = ⟪x 4 - x 6, x 2 - x 4⟫` and `C = ⟪x 5 - x 6, x 2 - x 4⟫`
  obtain ⟨z3, z4, z5, e3, e4, e5⟩ : ∃ z3 z4 z5, z3 = dp a b h (s * g - 1) e (e + (1 - t) * g) s t R u d n m z (s * g) e (-(e + (1 - t) * g)) 3 ∧
    z4 = dp a b h (s * g - 1) e (e + (1 - t) * g) s t R u d n m z (s * g) e (-(e + (1 - t) * g)) 4 ∧
    z5 = dp a b h (s * g - 1) e (e + (1 - t) * g) s t R u d n m z (s * g) e (-(e + (1 - t) * g)) 5 := ⟨_, _, _, rfl, rfl, rfl⟩
  simp only [dp, dpA, Matrix.cons_val, Fin.isValue] at e3 e4 e5 hYY
  have hB : (1 - s) * z4 - t * z5 ≤ 0 := by rw [e4, e5]; linarith [mul_nonneg hk.le (neg_nonneg.2 hUB), mul_nonneg hr.le (neg_nonneg.2 hBC)]
  -- `t |x 2 - x 4|² < 0` if `x 4` is not below `x 1` and not above `x 3`
  have h43 : 0 ≤ z4 → z4 < z3 := fun h => by
    by_contra! h3
    have i1 : 0 < t * ((e + (1 - t) * g) * z3 - e * z5 - (s * g) * z4) := mul_pos ht0 (by rw [e3, e4, e5]; linarith)
    linarith [mul_nonneg (mul_pos ht0 hk).le (sub_nonneg.2 h3), mul_nonneg he.le (neg_nonneg.2 hB), mul_nonneg p7.le h, mul_nonneg hr.le h, mul_nonneg p9.le h, mul_nonneg hg.le h]
  have h51 : z4 ≤ 0 → z5 ≤ 0 → z4 = 0 ∧ z5 = 0 := fun h h' => by
    have i1 : z5 = 0 := le_antisymm h' (nonneg_of_mul_nonneg_right (by linarith [mul_nonneg (sub_pos.2 hs).le (neg_nonneg.2 h)]) ht0)
    exact ⟨le_antisymm h (nonneg_of_mul_nonneg_right (by linarith [congrArg (t * ·) i1]) (sub_pos.2 hs)), i1⟩
  rcases lt_trichotomy z4 0 with h | h | h
  · have h5 : 0 < z5 := not_le.1 fun h' => h.ne (h51 h.le h').1
    exact rimG hn L G (s * g, e, -(e + (1 - t) * g)) (-s, 1 - t, 0) (0, 1, 0) 4 [3] [5, 1, 4] _ _ hU hD (by rim_lex []) (by rim_lex [])
  · have h3 := h43 h.ge
    rcases lt_or_ge 0 z5 with h5 | h5
    · exact rimG hn L G (s * g, e, -(e + (1 - t) * g)) (-s, 1 - t, 0) (0, 1, 0) 4 [4, 3] [5, 1] _ _ hU hD (by rim_lex []) (by rim_lex [])
    · have h5 := (h51 h.le h5).2
      have hBC : (1 - s) * ((1 - t) * u - s * R) - t * ((1 - t) * d - s * u) = 0 := by
        refine le_antisymm hBC (nonneg_of_mul_nonneg_right (?_ : 0 ≤ (t * g - e) * _) hr)
        rw [e4] at h
        rw [e5] at h5
        linarith [mul_nonneg hk.le (neg_nonneg.2 hUB), congrArg ((1 - s) * ·) h, congrArg (t * ·) h5]
      have hT : 0 < s * R - (1 - t) * u := pos_of_mul_pos_right (by linarith [mul_pos ht0 hCC, congrArg ((1 - t) * ·) hBC] : 0 < (s + t - 1) * _) hS.le
      exact rimG hn L G (s * g, e, -(e + (1 - t) * g)) (-s, 1 - t, 0) (0, 1, 0) 4 [1, 4, 3] [5] _ _ hU hD (by rim_lex []) (by rim_lex [])
  · have h3 := h43 h.le
    exact rimG hn L G (s * g, e, -(e + (1 - t) * g)) (-s, 1 - t, 0) (0, 1, 0) 4 [1, 4, 3] [5] _ _ hU hD (by rim_lex []) (by rim_lex [])

/-- `h (1 + c) ≤ k a` on the tie. -/
theorem h4_le (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1) (hs : 1 < N.s) (hha : N.h0 < -N.a0)
    (h356 : (1 - N.t) * (1 + -N.a2) + N.s * -N.b2 = N.s * N.h2) : N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0 := by
  by_contra! h4
  have H := cvx_of N hD.ha2 hD.hb0
  have ht1 := sub_pos.2 ht
  obtain ⟨g, hg⟩ : ∃ g, 1 + -N.a2 = N.s * g := ⟨(1 + -N.a2) / N.s, by rw [mul_div_cancel₀ _ H.hs.ne']⟩
  have hk : N.h2 = -N.b2 + (1 - N.t) * g := mul_left_cancel₀ H.hs.ne' (by rw [← h356, hg]; ring)
  have L : Lt N (-N.a0) N.b0 N.h0 (N.s * g - 1) (-N.b2) (-N.b2 + (1 - N.t) * g) N.s N.t := ⟨rfl, rfl, rfl, by linarith, rfl, hk.symm, rfl, rfl⟩
  have G : Gram x _ _ _ _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hd, hdet⟩ := G.det_pos N
  obtain ⟨c1, -, c3, -, -⟩ := G.corner L
  have hY : x 2 - x 4 = Y N (N.s * g) (-N.b2) (-(-N.b2 + (1 - N.t) * g)) := by
    rw [← hg, ← hk, N.x2, N.x4]; simp only [Y, N.x1, N.x3, N.x4, N.x5, nfP]; module
  have hYY : 0 < ⟪x 2 - x 4, x 2 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  nth_rw 2 [hY] at hYY
  rw [inner_sub_left, depth L G _ _ _ 2, depth L G _ _ _ 4, add_sub_add_left_eq_sub] at hYY
  rw [show -N.a2 = N.s * g - 1 by linarith, hk] at H
  rw [hg, hk] at h4
  exact scalar_false (fun h => hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj h)) L H G ht hs hha
    (pos_of_mul_pos_right (by linarith [H.hc]) H.hs.le) h4 (c1 ▸ hD.hOB.1) (c3 ▸ hD.hOB.2.2)
    (pos_of_mul_pos_right (by linarith [sq_nonneg ((1 - N.t) * ⟪x 5 - x 1, x 5 - x 1⟫ - N.s * ⟪x 4 - x 1, x 5 - x 1⟫), mul_pos (mul_pos H.hs H.hs) hdet] : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ * _) hd.le) hYY

end Minimality.H29.Tie356
