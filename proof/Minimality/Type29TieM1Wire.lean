module

public import Minimality.Type29Transport
public import Minimality.Type29TieM1

/-!
# Type 29: `m1 = 0` wiring lemmas for `PlanarRegion.planar_false` (`HT480d`)

Proves the exact three pieces where `PlanarRegion.planar_false`
(`Type29PlanarRegion.lean`) references `R.hm : 0 < m1`, generalized to `m1 = 0`:

1. `planar_m1_eq_zero`: exact counterpart of `PlanarRegion.planar` with `hm` dropped
   (it is unused in the original proof).
2. `rowsT_m1_eq_zero`: replaces `Transport.rowsT'` using `Transport.rowsT` at `m1 = 0`;
   returns `⟪x 4 - x 1, T⟫ ≤ 0 ∧ ⟪x 5 - x 1, T⟫ < 0 ∧ 0 ≤ ⟪x 3 - x 4, T⟫`
   (the strict `⟪x 5 - x 1, T⟫ < 0` follows from `T = (1 + c - k) • (x 0 - x 5)`).
3. `rowE_m1_eq_zero`: replaces `PlanarRegion.rowE` with `g4 : h * e ≤ k * (1 - b)`
   and `g6 : 0 ≤ (1 + c - k) * (1 - b) - e * (a - h)` (both nonstrict!),
   using the tie-breaker `v1 = x 4 - x 0` on facets `4` (`124`) and `6` (`234`).

Also note: `g4 : h * e ≤ k * (1 - b)` follows immediately from `m1 = 0` and
`h4 : h * (1 + c) ≤ k * a`, since `g * (k * (1 - b) - h * e) = e * (k * a - h * (1 + c))`.

No `sorry`, no `native_decide`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.TieM1Wire

/-- Exact counterpart of `PlanarRegion.planar` without `hm` (which is unused). -/
theorem planar_m1_eq_zero {a b h c e k s t ν v A ξ : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hc : 0 < c) (hk : 0 < k)
    (hg : 0 < 1 + c - k) (hK : 0 < k * a - h * c) (hal : 0 < h * c + a * (1 - k))
    (hm0 : (1 + c - k) * (1 - b) = e * (a - h))
    (hξ : 0 < ξ)
    (E : a * (a * ξ - h * A) ≤ (1 - b - h * v + a * ν) * (b - a * ν))
    (DQ : (k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v) ≤
      (k * a - h * c) * (c * ξ - (k - 1) * A))
    (S1 : 0 < ν → k * A ≤ c * ξ)
    (S2 : ν ≤ 0 → k * A ≤ c * ξ + ν * (e + c * ν - k * v))
    (UY : s * ν + t ≤ v)
    (YT : (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h))
    (pos : ∀ ν v : ℝ, 0 ≤ ν → a * ν < b → s * ν + t ≤ v →
      (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) →
      c * ((1 - b - h * v + a * ν) * (b - a * ν)) <
        a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v)))
    (neg : ∀ ν v : ℝ, ν ≤ 0 → s * ν + t ≤ v →
      (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) →
      c * ((1 - b - h * v + a * ν) * (b - a * ν)) +
          a * (h * c + a * (1 - k)) * (ν * (e + c * ν - k * v)) <
        a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v))) : False := by
  have i1 := mul_le_mul_of_nonneg_left E hc.le
  have i2 := mul_le_mul_of_nonneg_left DQ ha.le
  have haa := mul_pos ha hal
  rcases lt_or_ge 0 ν with hν | hν
  · have s1 := S1 hν
    have hy : 0 < 1 - b - h * v + a * ν := by
      have hy_nn : 0 ≤ 1 - b - h * v + a * ν :=
        nonneg_of_mul_nonneg_right (by linarith only [YT, hm0]) hg
      rcases hy_nn.lt_or_eq with hlt | heq
      · exact hlt
      · have hE0 : a * (a * ξ - h * A) ≤ 0 := by
          rw [← heq, zero_mul] at E; exact E
        have hax : a * ξ - h * A ≤ 0 := nonpos_of_mul_nonpos_right hE0 ha
        have hKx : (k * a - h * c) * ξ ≤ 0 := by
          linarith [mul_le_mul_of_nonneg_left hax hk.le, mul_le_mul_of_nonneg_left s1 hh.le]
        exact absurd hKx (not_le_of_gt (mul_pos hK hξ))
    have hp : 0 < a * ξ - h * A := by
      refine pos_of_mul_pos_right (a := k) ?_ hk.le
      linarith [mul_pos hK hξ, mul_le_mul_of_nonneg_left s1 hh.le]
    have hb : 0 < b - a * ν := pos_of_mul_pos_right ((mul_pos ha hp).trans_le E) hy.le
    linarith [pos ν v hν.le (by linarith) UY YT, mul_le_mul_of_nonneg_left s1 haa.le]
  · linarith [neg ν v hν UY YT, mul_le_mul_of_nonneg_left (S2 hν) haa.le]

/-- At `m1 = 0`, `Transport.rowsT` supplies all three conclusions of `Transport.rowsT'`
    (with `⟪x 5 - x 1, T⟫ < 0` strict). -/
theorem rowsT_m1_eq_zero {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}
    (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (G : GuardT a b h c e k s t)
    (hm0 : (1 + c - k) * (1 - b) = e * (a - h)) :
    ⟪x 4 - x 1, TT x a h c e k⟫ ≤ 0 ∧
      ⟪x 5 - x 1, TT x a h c e k⟫ < 0 ∧
      0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫ := by
  obtain ⟨h01, h41, h34⟩ := rowsT N hN ha2 hb0 L H G (by linarith [hm0])
  have hT_eq : (1 + c - k) • (x 0 - x 5) = TT x a h c e k := by
    have ha_ : N.a0 = -a := by linarith only [L.ha]
    have hb_ : N.b0 = b := L.hb.symm
    have hh_ : N.h0 = h := L.hh.symm
    simp only [TT, N.x0, N.x1, N.x3, N.x4, N.x5, nfP, ha_, hb_, hh_]
    ext i
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]
    fin_cases i <;> simp <;> linear_combination -N.E₂.ofLp _ * hm0
  have h05_pos : 0 < ⟪x 0 - x 5, x 0 - x 5⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have h51 : ⟪x 5 - x 1, TT x a h c e k⟫ < 0 := by
    have hsub : x 5 - x 1 = (x 0 - x 1) - (x 0 - x 5) := by abel
    have hT_pos : 0 < ⟪x 0 - x 5, TT x a h c e k⟫ := by
      rw [← hT_eq, real_inner_smul_right]; exact mul_pos G.hg h05_pos
    rw [hsub, inner_sub_left]
    linarith [h01, hT_pos]
  exact ⟨h41, h51, h34⟩

/-- At `m1 = 0`, `h * e ≤ k * (1 - b)` follows from `h4 : h * (1 + c) ≤ k * a`. -/
lemma g4_of_m1_eq_zero {a b h c e k : ℝ}
    (he : 0 < e) (hg : 0 < 1 + c - k)
    (hm0 : (1 + c - k) * (1 - b) = e * (a - h))
    (h4 : h * (1 + c) ≤ k * a) :
    h * e ≤ k * (1 - b) := by
  have hid : (1 + c - k) * (k * (1 - b) - h * e) = e * (k * a - h * (1 + c)) := by
    linear_combination k * hm0
  have hnn : 0 ≤ (1 + c - k) * (k * (1 - b) - h * e) := by
    rw [hid]; exact mul_nonneg he.le (by linarith only [h4])
  linarith [nonneg_of_mul_nonneg_right hnn hg]

/-- The rim 0143 with `x4` below `x1`, and `x1` or `x3` below `x0`
    (verbatim copy of `PlanarRegion.rimM0143` for standalone verification). -/
private theorem rimM0143 {x : Fin 7 → ℝ³} (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets))
    {v0 v1 : ℝ³}
    (hU : ∀ t ∈ ({0, 2, 4, 6} : Finset (Fin 9)), 0 < ⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      ⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, v1⟫)
    (hDn : ∀ t ∈ ({1, 3, 5, 7, 8} : Finset (Fin 9)), 0 < -⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      -⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N t, v1⟫)
    (z41 : ⟪x 4, v0⟫ < ⟪x 1, v0⟫)
    (hz : ⟪x 1, v0⟫ < ⟪x 0, v0⟫ ∨ ⟪x 3, v0⟫ < ⟪x 0, v0⟫) : False := by
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 4) (by norm_num)
    (c := (![0, 1, 4, 3] : ZMod 4 → Fin 7))
    (by have h : Function.Injective (![0, 1, 4, 3] : Fin 4 → Fin 7) := by decide
        exact h) (U := {0, 2, 4, 6}) (Dn := {1, 3, 5, 7, 8})
    (by unfold S0xCycUD; decide) v0 v1 0 (fun t ht => (hU t ht).imp id fun h => ⟨h.1, Or.inl h.2⟩)
    (fun t ht => (hDn t ht).imp id fun h => ⟨h.1, Or.inl h.2⟩)
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) := by omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hcase
  rcases hc with hc | hc <;>
  · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
    have m1 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m1
    have m2 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m2
    have m3 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m3
    have m4 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m4
    simp at m1 m2 m3 m4
    rcases hz with hz | hz <;> linarith

/-- **`PlanarRegion.rowE` generalized to `0 ≤ m1` and `h * e ≤ k * (1 - b)`**,
    using the tie-breaker `v1 = x 4 - x 0` on facets `4` (`124`) and `6` (`234`). -/
theorem rowE_m1_eq_zero {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}
    (N : NF29 x) (hN : IsNopert (univ.image x)) (L : Lt N a b h c e k s t)
    (g4 : h * e ≤ k * (1 - b))
    (g6 : 0 ≤ (1 + c - k) * (1 - b) - e * (a - h))
    (g7 : (s - 1) * (1 - b) < t * (a - h)) :
    0 ≤ ⟪x 4 - x 1, x 0 - x 5⟫ ∨ ⟪x 0 - x 1, x 0 - x 5⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 0, x 0 - x 5⟫ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h4, h03⟩ := hcon
  have hn : ¬ LexAny29 (s0x_fac29 N.facets) := fun hlex => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj hlex)
  have hD := stageG_D2pos N
  have eW : x 0 - x 5 = Y N a (1 - b) (-h) := by
    simp only [Y]
    rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have F := fun i => inner_N_Y L a (1 - b) (-h) i
  rw [← eW] at F
  have p4_nn : 0 ≤ ⟪(s0x_fac29 N.facets).N 4, x 0 - x 5⟫ := by
    rw [F 4]; refine mul_nonneg hD.le ?_; simp [ffp]; linarith
  have p6_nn : 0 ≤ ⟪(s0x_fac29 N.facets).N 6, x 0 - x 5⟫ := by
    rw [F 6]; refine mul_nonneg hD.le ?_; simp [ffp]; linarith
  have n7 : ⟪(s0x_fac29 N.facets).N 7, x 0 - x 5⟫ < 0 := by
    rw [F 7]; refine mul_neg_of_pos_of_neg hD ?_; simp [ffp]; linarith
  refine rimM0143 N hn (v0 := x 0 - x 5) (v1 := x 4 - x 0)
    (fun i hi => by
      fin_cases i <;> first
        | exact absurd hi (by decide)
        | exact p4_nn.lt_or_eq'.imp id fun h => ⟨h, edge_pos _ _ (by decide) (by decide)⟩
        | exact p6_nn.lt_or_eq'.imp id fun h => ⟨h, edge_pos _ _ (by decide) (by decide)⟩
        | exact Or.inl (edge_pos _ _ (by decide) (by decide)))
    (fun i hi => by
      fin_cases i <;> first
        | exact absurd hi (by decide)
        | exact Or.inl (neg_pos.2 n7)
        | exact Or.inl (neg_pos.2 (edge_neg _ _ (by decide) (by decide)))
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact edge_zero _ _ (by decide) (by decide),
            neg_pos.2 (edge_neg _ _ (by decide) (by decide))⟩) ?_ ?_
  · rw [inner_sub_left] at h4; linarith
  · simp only [inner_sub_left (x _) (x _) (x 0 - x 5)] at h03
    rcases le_or_gt ⟪x 0, x 0 - x 5⟫ ⟪x 1, x 0 - x 5⟫ with h' | h'
    · right; linarith [h03 (by linarith)]
    · exact Or.inl h'

end Minimality.H29.TieM1Wire
