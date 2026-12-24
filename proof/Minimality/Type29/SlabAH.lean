module

public import Minimality.Type29.EdgeTies
public import Minimality.Type29.SlabH2
public import Minimality.Type29.EdgeStrata

/-!
# Type 29: the slab `1 ≤ a2 + h2`

One view direction closes the slab: `y = x 5 - x 1`, with two tilts.

* Letters: `a = -a0`, `b = b0`, `h = h0`, `c = -a2`, `e = -b2`, `k = h2`; `p = ⟪x 4 - x 1, y⟫`, `q = ⟪y, y⟫`,
  `r = ⟪x 3 - x 1, y⟫`.  All depths along `y` are linear in `p, q, r`.
* Facets 015 and 1456 are edge-on at `y`.  Tilted so that both face the viewer, the rim is `0 1 4 2`; tilted the
  other way it is `0 2 4 6 5`.  If both rims fail, then `0`, `2`, `4` are equally deep (`rims_fail`).  No `OB6` here:
  each pair of failing quadruples contradicts one shape inequality (a facet, `V < 0`, or an edge view that is not live).
* On that tie stratum the view `x 5 - x 6` has the rim `1 2 3 5` with `5` strictly below `1` and strictly above `3`
  (here `OB6` is used once).
-/

@[expose] public section

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.SVC Minimality.SVCC Minimality.LexCell Minimality.H29
open Minimality.H29.StageG Minimality.EdgeTie Minimality.H29K1 Minimality.H29S

namespace Minimality.SlabAH

/-! ### Pure algebra -/

section Algebra

variable {a b h c e k s t p q r : ℝ}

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

/-- On the tie stratum `0, 2, 4` (equally deep along `y`), vertex 5 is strictly below vertex 1 along `x 5 - x 6`. -/
private theorem tie_five (hkh : h < k) (hst : 1 < s + t) (hQ : 0 < a * k - c * h) (hq : 0 < q)
    (hE : k * (s * (1 - b) + (1 - t) * a) ≤ h * (s * (1 + e) + (1 - t) * c))
    (h04 : -a * p + b * q + h * r = p) (h24 : -c * p - e * q + k * r = p) : (1 - t) * q < s * p := by
  have k1 : p * ((a * k - c * h) + (k - h)) = q * (k * b + h * e) := by
    linear_combination h * h24 - k * h04
  have hW : 0 < (a * k - c * h) + (k - h) := by linarith
  have k2 : 0 < (s * p - (1 - t) * q) * ((a * k - c * h) + (k - h)) := by
    have e1 : (s * p - (1 - t) * q) * ((a * k - c * h) + (k - h)) =
        q * (s * (k * b + h * e) - (1 - t) * ((a * k - c * h) + (k - h))) := by linear_combination s * k1
    rw [e1]
    linarith only [mul_nonneg hq.le (sub_nonneg.2 hE),
      mul_pos hq (mul_pos (sub_pos.2 hst) (sub_pos.2 hkh)), hq, hE, hst, hkh]
  linarith [(mul_pos_iff_of_pos_right hW).1 k2]

/-- Facet 023 faces the view `x 5 - x 6`. -/
private theorem facet_023 (hh : 0 < h) (hh1 : h ≤ 1) (hk : 1 < k)
    (h0 : 0 < s * (1 - b - h) + a * (1 - t))
    (hE : k * (s * (1 - b) + (1 - t) * a) ≤ h * (s * (1 + e) + (1 - t) * c)) :
    0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) := by
  have k1 : 0 ≤ h * ((s * e + (1 - t) * c) - (k - 1) * s) := by
    linarith only [mul_pos (one_pos.trans hk) h0, hE, hk, h0]
  have k2 := (mul_nonneg_iff_of_pos_left hh).1 k1
  linarith only [mul_nonneg (sub_nonneg.2 hh1) k2, mul_pos (sub_pos.2 hk) h0, hh1, k2, hk, h0]

end Algebra

variable {x : Fin 7 → ℝ³}

local macro "ev_simp2" : tactic =>
  `(tactic| (
    try simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]))

/-! ### Shape facts on the slab -/

section Shape

variable (N : NF29 x)

theorem s_lt_one (hk : 1 ≤ N.a2 + N.h2) : N.s < 1 := by
  by_contra hc
  push Not at hc
  nlinarith [N.d234, mul_nonneg (neg_pos.2 N.hb2).le (sub_nonneg.2 hc), mul_nonneg N.ht.le (sub_nonneg.2 hk)]

private theorem g5_neg (ha2 : N.a2 < 0) (h0 : N.h0 ≤ 1) (hk : 1 ≤ N.a2 + N.h2) : g5 N < 0 := by
  unfold g5
  nlinarith [mul_pos (neg_pos.2 N.ha0) (by linarith : 0 < N.h2 - 1), mul_nonneg (neg_pos.2 ha2).le (sub_nonneg.2 h0)]

private theorem facet346_zero : (1 - N.s) * N.b0 < N.t * (1 + -N.a0 - N.h0) := by
  have h1 := edge_neg (s0x_fac29 N.facets) 7 (i := 0) (j := 3) (by decide) (by decide)
  rw [facing_eq, slk_346, slk_346] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val, Fin.isValue] at h1
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg (stageG_D2pos N).le (sub_nonneg.2 hc)]

private theorem e02_not_live (hk : N.h0 < N.h2) (hl : ¬ LiveE02a N) :
    (-N.a2 - -N.a0) * N.t + (1 - N.s) * (N.b0 + -N.b2) + (N.h0 - N.h2) * N.t ≤ 0 := by
  by_contra hc
  push Not at hc
  refine hl ⟨?_, ?_⟩
  · rw [facing_eq, slk_1456, slk_1456]
    ev_simp2
    exact mul_pos (stageG_D2pos N) (by linarith)
  · rw [facing_eq, slk_346, slk_346]
    ev_simp2
    exact mul_pos (stageG_D2pos N) (by linarith)

private theorem e24_not_live (hl : ¬ LiveE24 N) (hA : 0 < -N.a0 * N.h2 - N.h0 * (1 + -N.a2)) :
    (1 + -N.a2) * (N.b0 + N.h0 - 1) ≤ -N.a0 * (N.h2 - -N.b2) := by
  by_contra hc
  push Not at hc
  refine hl ⟨?_, ?_⟩
  · rw [facing_eq, slk_015, slk_015]
    ev_simp2
    exact mul_neg_of_pos_of_neg (stageG_D2pos N) (by linarith)
  · rw [facing_eq, slk_035, slk_035]
    ev_simp2
    exact mul_neg_of_pos_of_neg (stageG_D2pos N) (by linarith)

private theorem planeSide_eq : PL29.PlaneSide x 2 5 6 0 1 = -(N.D ^ 2) * (N.s * N.h2) *
    (N.h0 * (N.s * (1 + -N.b2) + (1 - N.t) * -N.a2) - N.h2 * (N.s * (1 - N.b0) + (1 - N.t) * -N.a0)) := by
  unfold PL29.PlaneSide NF29.D
  rw [N.x0, N.x1, N.x2, N.x5, N.x6]
  simp only [nfP_sub, det3_nfV, det3c]
  ring

private theorem n6_y : ⟪(s0x_fac29 N.facets).N 6, x 5 - x 1⟫ = N.D ^ 2 * (N.a2 + N.h2 - 1) := by
  rw [facing_eq, slk_234, slk_234]; ev_simp2; ring

private theorem n2_y : ⟪(s0x_fac29 N.facets).N 2, x 5 - x 1⟫ = N.D ^ 2 * -g5 N := by
  rw [facing_eq, ← slk15_2]; ring

private theorem n7_y : ⟪(s0x_fac29 N.facets).N 7, x 5 - x 1⟫ = N.D ^ 2 * (1 - N.s) := by
  rw [facing_eq, ← neg_sub N.s 1, ← slk15_7]; ring

private theorem e15a_not_live (ha2 : N.a2 < 0) (h0 : N.h0 ≤ 1) (hk : 1 < N.a2 + N.h2) (hl : ¬ LiveE15a N) :
    N.h2 * (N.s * (1 - N.b0) + (1 - N.t) * -N.a0) ≤ N.h0 * (N.s * (1 + -N.b2) + (1 - N.t) * -N.a2) := by
  have hD := stageG_D2pos N
  by_contra hc
  push Not at hc
  refine hl ⟨?_, ?_, ?_, ?_⟩
  · rw [facing_rev, n2_y]; nlinarith [mul_pos hD (neg_pos.2 (g5_neg N ha2 h0 hk.le))]
  · rw [facing_rev, n6_y]; nlinarith [mul_pos hD (sub_pos.2 hk)]
  · rw [facing_rev, n7_y]; nlinarith [mul_pos hD (sub_pos.2 (s_lt_one N hk.le))]
  · rw [planeSide_eq]
    nlinarith [mul_pos (mul_pos hD (mul_pos N.hs N.hh2)) (sub_pos.2 hc)]

end Shape

/-! ### Depths -/

/-- Depths along any `v`, relative to vertex 1. -/
private theorem depth_rel (N : NF29 x) (v : ℝ³) :
    ⟪x 0, v⟫ = ⟪x 1, v⟫ + (- -N.a0 * ⟪x 4 - x 1, v⟫ + N.b0 * ⟪x 5 - x 1, v⟫ + N.h0 * ⟪x 3 - x 1, v⟫) ∧
    ⟪x 2, v⟫ = ⟪x 1, v⟫ + (- -N.a2 * ⟪x 4 - x 1, v⟫ - -N.b2 * ⟪x 5 - x 1, v⟫ + N.h2 * ⟪x 3 - x 1, v⟫) ∧
    ⟪x 4, v⟫ = ⟪x 1, v⟫ + ⟪x 4 - x 1, v⟫ ∧ ⟪x 5, v⟫ = ⟪x 1, v⟫ + ⟪x 5 - x 1, v⟫ ∧
    ⟪x 6, v⟫ = ⟪x 1, v⟫ + (N.s * ⟪x 4 - x 1, v⟫ + N.t * ⟪x 5 - x 1, v⟫) := by
  have r0 : x 0 = x 1 + (N.a0 • (x 4 - x 1) + N.b0 • (x 5 - x 1) + N.h0 • (x 3 - x 1)) := by
    rw [N.x0, N.x1, N.x4, N.x5, N.x3]; simp only [nfP]; module
  have r2 : x 2 = x 1 + (N.a2 • (x 4 - x 1) + N.b2 • (x 5 - x 1) + N.h2 • (x 3 - x 1)) := by
    rw [N.x2, N.x1, N.x4, N.x5, N.x3]; simp only [nfP]; module
  have r6 : x 6 = x 1 + (N.s • (x 4 - x 1) + N.t • (x 5 - x 1)) := by
    rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg (fun z => ⟪z, v⟫) r0
    simp only [inner_add_left, real_inner_smul_left] at this
    linarith
  · have := congrArg (fun z => ⟪z, v⟫) r2
    simp only [inner_add_left, real_inner_smul_left] at this
    linarith
  · rw [inner_sub_left]; ring
  · rw [inner_sub_left]; ring
  · have := congrArg (fun z => ⟪z, v⟫) r6
    simp only [inner_add_left, real_inner_smul_left] at this
    linarith

private theorem lexNeg {A B C : ℝ} (h1 : A < 0) : LexPos3 (-A) (-B) (-C) := Or.inl (neg_pos.2 h1)

/-! ### The view `x 5 - x 1` -/

/-- **Both rims fail only if `0`, `2`, `4` are equally deep along `x 5 - x 1`.**  `w` is the tilt of the first rim: facet 015
turned to the viewer, 1456 too, and 234 kept facing the viewer. -/
theorem rims_fail (N : NF29 x) (ha2 : N.a2 < 0) (hV : N.V < 0) (h0 : N.h0 ≤ 1)
    (hk : 1 ≤ N.a2 + N.h2) (hE02 : ¬ LiveE02a N) (hE24 : ¬ LiveE24 N) (hn : ¬ LexAny29 (s0x_fac29 N.facets))
    (w d : ℝ³) (hw1 : 0 < ⟪(s0x_fac29 N.facets).N 1, w⟫)
    (hw5 : LexPos3 ⟪(s0x_fac29 N.facets).N 5, x 5 - x 1⟫ ⟪(s0x_fac29 N.facets).N 5, w⟫ ⟪(s0x_fac29 N.facets).N 5, d⟫)
    (hw6 : LexPos3 ⟪(s0x_fac29 N.facets).N 6, x 5 - x 1⟫ ⟪(s0x_fac29 N.facets).N 6, w⟫ ⟪(s0x_fac29 N.facets).N 6, d⟫) :
    ⟪x 0, x 5 - x 1⟫ = ⟪x 4, x 5 - x 1⟫ ∧ ⟪x 2, x 5 - x 1⟫ = ⟪x 4, x 5 - x 1⟫ := by
  have hD := stageG_D2pos N
  have hs1 := s_lt_one N hk
  have hg := g5_neg N ha2 h0 hk
  have f0 : ⟪(s0x_fac29 N.facets).N 0, x 5 - x 1⟫ < 0 := edge_neg _ 0 (by decide) (by decide)
  have f1 : ⟪(s0x_fac29 N.facets).N 1, x 5 - x 1⟫ = 0 := edge_zero _ 1 (by decide) (by decide)
  have f2 : 0 < ⟪(s0x_fac29 N.facets).N 2, x 5 - x 1⟫ := by
    rw [n2_y]; exact mul_pos hD (neg_pos.2 hg)
  have f3 : 0 < ⟪(s0x_fac29 N.facets).N 3, x 5 - x 1⟫ := edge_pos _ 3 (by decide) (by decide)
  have f4 : ⟪(s0x_fac29 N.facets).N 4, x 5 - x 1⟫ < 0 := edge_neg _ 4 (by decide) (by decide)
  have f5 : ⟪(s0x_fac29 N.facets).N 5, x 5 - x 1⟫ = 0 := edge_zero _ 5 (by decide) (by decide)
  have f6 : 0 ≤ ⟪(s0x_fac29 N.facets).N 6, x 5 - x 1⟫ := by
    rw [n6_y]; exact mul_nonneg hD.le (by linarith)
  have f7 : 0 < ⟪(s0x_fac29 N.facets).N 7, x 5 - x 1⟫ := by
    rw [n7_y]; exact mul_pos hD (sub_pos.2 hs1)
  have f8 : 0 < ⟪(s0x_fac29 N.facets).N 8, x 5 - x 1⟫ := edge_pos _ 8 (by decide) (by decide)
  have hq : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have e02 := e02_not_live N (by linarith) hE02
  have e24 := e24_not_live N hE24
  have e7 := facet346_zero N
  obtain ⟨z0, z2, z4, z5, z6⟩ := depth_rel N (x 5 - x 1)
  have hh := N.hh0
  have hkh : N.h0 < N.h2 := by linarith
  have ha := neg_pos.2 N.ha0
  have hQ : 0 < -N.a0 * N.h2 - -N.a2 * N.h0 := by linarith [N.hF5]
  have hP : 0 < N.h2 * N.b0 + N.h0 * -N.b2 := by linarith [N.hF4]
  have hV' : N.h0 * (1 + -N.a2 + -N.b2) < N.h2 * (1 + -N.a0 - N.b0) := by
    unfold NF29.V at hV; linarith
  have d0 : 0 < N.s * (1 - N.b0 - N.h0) + -N.a0 * (1 - N.t) := by linarith [N.d035]
  generalize ⟪x 4 - x 1, x 5 - x 1⟫ = p at z0 z2 z4 z5 z6
  generalize ⟪x 3 - x 1, x 5 - x 1⟫ = r at z0 z2 z4 z5 z6
  generalize ⟪x 5 - x 1, x 5 - x 1⟫ = q at z0 z2 z4 z5 z6 hq
  -- first rim
  have first : 0 ≤ p ∧ ⟪x 2, x 5 - x 1⟫ ≤ ⟪x 0, x 5 - x 1⟫ ∧ ⟪x 2, x 5 - x 1⟫ ≤ ⟪x 4, x 5 - x 1⟫ := by
    have u1 : LexPos3 ⟪(s0x_fac29 N.facets).N 1, x 5 - x 1⟫ ⟪(s0x_fac29 N.facets).N 1, w⟫
        ⟪(s0x_fac29 N.facets).N 1, d⟫ := Or.inr ⟨f1, Or.inl hw1⟩
    have u2 : LexPos3 ⟪(s0x_fac29 N.facets).N 2, x 5 - x 1⟫ ⟪(s0x_fac29 N.facets).N 2, w⟫
        ⟪(s0x_fac29 N.facets).N 2, d⟫ := Or.inl f2
    have u3 : LexPos3 ⟪(s0x_fac29 N.facets).N 3, x 5 - x 1⟫ ⟪(s0x_fac29 N.facets).N 3, w⟫
        ⟪(s0x_fac29 N.facets).N 3, d⟫ := Or.inl f3
    have u7 : LexPos3 ⟪(s0x_fac29 N.facets).N 7, x 5 - x 1⟫ ⟪(s0x_fac29 N.facets).N 7, w⟫
        ⟪(s0x_fac29 N.facets).N 7, d⟫ := Or.inl f7
    have u8 : LexPos3 ⟪(s0x_fac29 N.facets).N 8, x 5 - x 1⟫ ⟪(s0x_fac29 N.facets).N 8, w⟫
        ⟪(s0x_fac29 N.facets).N 8, d⟫ := Or.inl f8
    have v0 := lexNeg (B := ⟪(s0x_fac29 N.facets).N 0, w⟫) (C := ⟪(s0x_fac29 N.facets).N 0, d⟫) f0
    have v4 := lexNeg (B := ⟪(s0x_fac29 N.facets).N 4, w⟫) (C := ⟪(s0x_fac29 N.facets).N 4, d⟫) f4
    obtain ⟨i, j, l, m, hij, hjl, hlm, hm, hc⟩ := exists_sep (s0x_fac29 N.facets) hn (k := 4) (le_refl 4)
      (c := (![0, 1, 4, 2] : ZMod 4 → Fin 7))
      (by have h : Function.Injective (![0, 1, 4, 2] : Fin 4 → Fin 7) := by decide
          exact h) (U := {1, 2, 3, 5, 6, 7, 8}) (Dn := {0, 4})
      (by unfold S0xCycUD; decide) (x 5 - x 1) w d
      (by intro t ht
          fin_cases t <;> first | exact absurd ht (by decide) | assumption)
      (by intro t ht
          fin_cases t <;> first | exact absurd ht (by decide) | assumption)
    obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 3 := by omega
    rcases hc with hc | hc
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have m2 : ⟪x 1, x 5 - x 1⟫ ≤ ⟪x 4, x 5 - x 1⟫ := key_base m2
      have m3 : ⟪x 2, x 5 - x 1⟫ ≤ ⟪x 0, x 5 - x 1⟫ := key_base m3
      have m4 : ⟪x 2, x 5 - x 1⟫ ≤ ⟪x 4, x 5 - x 1⟫ := key_base m4
      exact ⟨by linarith, m3, m4⟩
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have m1 : ⟪x 0, x 5 - x 1⟫ ≤ ⟪x 1, x 5 - x 1⟫ := key_base m1
      have m2 : ⟪x 0, x 5 - x 1⟫ ≤ ⟪x 2, x 5 - x 1⟫ := key_base m2
      have m3 : ⟪x 4, x 5 - x 1⟫ ≤ ⟪x 1, x 5 - x 1⟫ := key_base m3
      exact (no_04_12 (p := p) (r := r) hh hkh hQ hP hq (by linarith) (by linarith) (by linarith)).elim
  obtain ⟨hp, l20, l24⟩ := first
  -- second rim, tilt `x 3 - x 1`
  have g1 : ⟪(s0x_fac29 N.facets).N 1, x 3 - x 1⟫ < 0 := edge_neg _ 1 (by decide) (by decide)
  have g5' : ⟪(s0x_fac29 N.facets).N 5, x 3 - x 1⟫ < 0 := edge_neg _ 5 (by decide) (by decide)
  have g6 : 0 < ⟪(s0x_fac29 N.facets).N 6, x 3 - x 1⟫ := edge_pos _ 6 (by decide) (by decide)
  have u2 : LexPos3 ⟪(s0x_fac29 N.facets).N 2, x 5 - x 1⟫ ⟪(s0x_fac29 N.facets).N 2, x 3 - x 1⟫
      ⟪(s0x_fac29 N.facets).N 2, (0 : ℝ³)⟫ := Or.inl f2
  have u3 : LexPos3 ⟪(s0x_fac29 N.facets).N 3, x 5 - x 1⟫ ⟪(s0x_fac29 N.facets).N 3, x 3 - x 1⟫
      ⟪(s0x_fac29 N.facets).N 3, (0 : ℝ³)⟫ := Or.inl f3
  have u6 : LexPos3 ⟪(s0x_fac29 N.facets).N 6, x 5 - x 1⟫ ⟪(s0x_fac29 N.facets).N 6, x 3 - x 1⟫
      ⟪(s0x_fac29 N.facets).N 6, (0 : ℝ³)⟫ := by
    rcases f6.lt_or_eq with f6 | f6
    · exact Or.inl f6
    · exact Or.inr ⟨f6.symm, Or.inl g6⟩
  have u7 : LexPos3 ⟪(s0x_fac29 N.facets).N 7, x 5 - x 1⟫ ⟪(s0x_fac29 N.facets).N 7, x 3 - x 1⟫
      ⟪(s0x_fac29 N.facets).N 7, (0 : ℝ³)⟫ := Or.inl f7
  have u8 : LexPos3 ⟪(s0x_fac29 N.facets).N 8, x 5 - x 1⟫ ⟪(s0x_fac29 N.facets).N 8, x 3 - x 1⟫
      ⟪(s0x_fac29 N.facets).N 8, (0 : ℝ³)⟫ := Or.inl f8
  have v0 := lexNeg (B := ⟪(s0x_fac29 N.facets).N 0, x 3 - x 1⟫) (C := ⟪(s0x_fac29 N.facets).N 0, (0 : ℝ³)⟫) f0
  have v4 := lexNeg (B := ⟪(s0x_fac29 N.facets).N 4, x 3 - x 1⟫) (C := ⟪(s0x_fac29 N.facets).N 4, (0 : ℝ³)⟫) f4
  have v1 : LexPos3 (-⟪(s0x_fac29 N.facets).N 1, x 5 - x 1⟫) (-⟪(s0x_fac29 N.facets).N 1, x 3 - x 1⟫)
      (-⟪(s0x_fac29 N.facets).N 1, (0 : ℝ³)⟫) := Or.inr ⟨by rw [f1, neg_zero], Or.inl (neg_pos.2 g1)⟩
  have v5 : LexPos3 (-⟪(s0x_fac29 N.facets).N 5, x 5 - x 1⟫) (-⟪(s0x_fac29 N.facets).N 5, x 3 - x 1⟫)
      (-⟪(s0x_fac29 N.facets).N 5, (0 : ℝ³)⟫) := Or.inr ⟨by rw [f5, neg_zero], Or.inl (neg_pos.2 g5')⟩
  obtain ⟨i, j, l, m, hij, hjl, hlm, hm, hc⟩ := exists_sep (s0x_fac29 N.facets) hn (k := 5) (by norm_num)
    (c := (![0, 2, 4, 6, 5] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![0, 2, 4, 6, 5] : Fin 5 → Fin 7) := by decide
        exact h) (U := {2, 3, 6, 7, 8}) (Dn := {0, 1, 4, 5})
    (by unfold S0xCycUD; decide) (x 5 - x 1) (x 3 - x 1) 0
    (by intro t ht
        fin_cases t <;> first | exact absurd ht (by decide) | assumption)
    (by intro t ht
        fin_cases t <;> first | exact absurd ht (by decide) | assumption)
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ m = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ m = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ m = 4) := by omega
  have c25_06 : ⟪x 5, x 5 - x 1⟫ ≤ ⟪x 0, x 5 - x 1⟫ → ⟪x 5, x 5 - x 1⟫ ≤ ⟪x 6, x 5 - x 1⟫ → False := fun m1 m2 =>
    no_25_06 (p := p) (r := r) hh hkh ha N.hs hQ hV' d0 e24 hq (by linarith only [z0, z5, m1, z6, m2, z4, z2, l24, l20]) (by linarith only [z0, z5, m1, z6, m2, z4, z2, l24, l20]) (by linarith only [z0, z5, m1, z6, m2, z4, z2, l24, l20]) (by linarith only [z0, z5, m1, z6, m2, z4, z2, l24, l20])
  have c25_04 : ⟪x 5, x 5 - x 1⟫ ≤ ⟪x 0, x 5 - x 1⟫ → ⟪x 5, x 5 - x 1⟫ ≤ ⟪x 4, x 5 - x 1⟫ → False := fun m1 m2 =>
    no_25_04 (p := p) (r := r) hh hkh hQ hV' hq (by linarith only [z4, z5, m2, z0, m1, z2, l20]) (by linarith only [z4, z5, m2, z0, m1, z2, l20]) (by linarith only [z4, z5, m2, z0, m1, z2, l20])
  have c6_45 : ⟪x 6, x 5 - x 1⟫ ≤ ⟪x 4, x 5 - x 1⟫ → ⟪x 6, x 5 - x 1⟫ ≤ ⟪x 5, x 5 - x 1⟫ → False := fun m1 m2 =>
    no_6_45 N.hs N.ht N.hst hp hq (by linarith) (by linarith)
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rcases hc with hc | hc <;>
    obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc <;>
    replace m1 := key_base m1 <;> replace m2 := key_base m2 <;> replace m3 := key_base m3 <;>
    replace m4 := key_base m4
  · -- `{2, 6} ≤ {0, 4}`
    change ⟪x 6, x 5 - x 1⟫ ≤ ⟪x 0, x 5 - x 1⟫ at m3
    change ⟪x 6, x 5 - x 1⟫ ≤ ⟪x 4, x 5 - x 1⟫ at m4
    exact (no_26_04 (p := p) (r := r) hh hkh N.hs hs1 hQ e7 e02 hq (by linarith only [z4, z6, m4, z0, m3, z2, l20]) (by linarith only [z4, z6, m4, z0, m3, z2, l20]) (by linarith only [z4, z6, m4, z0, m3, z2, l20])).elim
  · change ⟪x 0, x 5 - x 1⟫ ≤ ⟪x 2, x 5 - x 1⟫ at m1
    change ⟪x 4, x 5 - x 1⟫ ≤ ⟪x 2, x 5 - x 1⟫ at m3
    exact ⟨by linarith only [l20, m3, l24, m1], by linarith only [l20, m3, l24, m1]⟩
  · exact (c25_04 m3 m4).elim
  · change ⟪x 0, x 5 - x 1⟫ ≤ ⟪x 2, x 5 - x 1⟫ at m1
    change ⟪x 4, x 5 - x 1⟫ ≤ ⟪x 2, x 5 - x 1⟫ at m3
    exact ⟨by linarith only [l20, m3, l24, m1], by linarith only [l20, m3, l24, m1]⟩
  · exact (c25_06 m3 m4).elim
  · change ⟪x 6, x 5 - x 1⟫ ≤ ⟪x 2, x 5 - x 1⟫ at m3
    exact (c6_45 (m3.trans l24) m4).elim
  · exact (c25_06 m3 m4).elim
  · exact (c6_45 m3 m4).elim
  · change ⟪x 5, x 5 - x 1⟫ ≤ ⟪x 2, x 5 - x 1⟫ at m3
    exact (c25_04 (m3.trans l20) (m3.trans l24)).elim
  · exact (c6_45 m3 m4).elim

/-! ### The tie stratum: the view `x 5 - x 6` -/

/-- The tie stratum `0, 2, 4` is closed by the view `x 5 - x 6`, rim `1 2 3 5`. -/
private theorem tie_closed (N : NF29 x) (hOB : OB6 x) (h0 : N.h0 ≤ 1) (hk : 1 < N.h2) (hg : N.a2 + N.h2 < 1 - N.b2) (ht1 : N.t < 1)
    (hE : N.h2 * (N.s * (1 - N.b0) + (1 - N.t) * -N.a0) ≤ N.h0 * (N.s * (1 + -N.b2) + (1 - N.t) * -N.a2))
    (h04 : ⟪x 0, x 5 - x 1⟫ = ⟪x 4, x 5 - x 1⟫) (h24 : ⟪x 2, x 5 - x 1⟫ = ⟪x 4, x 5 - x 1⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  have hD := stageG_D2pos N
  have hkh : N.h0 < N.h2 := by linarith
  have hst := N.hst
  have hQ : 0 < -N.a0 * N.h2 - -N.a2 * N.h0 := by linarith [N.hF5]
  have hq : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have d0 : 0 < N.s * (1 - N.b0 - N.h0) + -N.a0 * (1 - N.t) := by linarith [N.d035]
  obtain ⟨z0, z2, z4, -, -⟩ := depth_rel N (x 5 - x 1)
  have k5 := tie_five hkh N.hst hQ hq hE (p := ⟪x 4 - x 1, x 5 - x 1⟫) (r := ⟪x 3 - x 1, x 5 - x 1⟫)
    (by linarith) (by linarith)
  have hC : x 5 - x 6 = (1 - N.t) • (x 5 - x 1) - N.s • (x 4 - x 1) := by
    rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
  have l51 : ⟪x 5, x 5 - x 6⟫ < ⟪x 1, x 5 - x 6⟫ := by
    have e1 : ⟪x 5 - x 1, x 5 - x 6⟫ = (1 - N.t) * ⟪x 5 - x 1, x 5 - x 1⟫ - N.s * ⟪x 4 - x 1, x 5 - x 1⟫ := by
      rw [hC, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 4 - x 1)]
    rw [inner_sub_left] at e1; linarith
  have l35 : ⟪x 3, x 5 - x 6⟫ < ⟪x 5, x 5 - x 6⟫ := by
    have e1 := hOB.2.1
    have e2 : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
    rw [inner_sub_left] at e1 e2; linarith
  have u0 : LexPos3 ⟪(s0x_fac29 N.facets).N 0, x 5 - x 6⟫ ⟪(s0x_fac29 N.facets).N 0, x 2 - x 5⟫
      ⟪(s0x_fac29 N.facets).N 0, (0 : ℝ³)⟫ := by
    refine Or.inl ?_
    rw [facing_eq, slk_012, slk_012]
    ev_simp2
    refine mul_pos hD ?_
    linarith only [mul_pos (sub_pos.2 hst) (sub_pos.2 hkh), mul_pos N.hs (sub_pos.2 hkh), hE, hkh]
  have u1 : LexPos3 ⟪(s0x_fac29 N.facets).N 1, x 5 - x 6⟫ ⟪(s0x_fac29 N.facets).N 1, x 2 - x 5⟫
      ⟪(s0x_fac29 N.facets).N 1, (0 : ℝ³)⟫ := Or.inl (edge_pos _ 1 (by decide) (by decide))
  have u2 : LexPos3 ⟪(s0x_fac29 N.facets).N 2, x 5 - x 6⟫ ⟪(s0x_fac29 N.facets).N 2, x 2 - x 5⟫
      ⟪(s0x_fac29 N.facets).N 2, (0 : ℝ³)⟫ := by
    refine Or.inl ?_
    rw [facing_eq, slk_023, slk_023]
    ev_simp2
    exact mul_pos hD (by linarith [facet_023 N.hh0 h0 hk d0 hE])
  have u3 : LexPos3 ⟪(s0x_fac29 N.facets).N 3, x 5 - x 6⟫ ⟪(s0x_fac29 N.facets).N 3, x 2 - x 5⟫
      ⟪(s0x_fac29 N.facets).N 3, (0 : ℝ³)⟫ := Or.inl (edge_pos _ 3 (by decide) (by decide))
  have v4 := lexNeg (A := ⟪(s0x_fac29 N.facets).N 4, x 5 - x 6⟫) (B := ⟪(s0x_fac29 N.facets).N 4, x 2 - x 5⟫)
    (C := ⟪(s0x_fac29 N.facets).N 4, (0 : ℝ³)⟫) (by
      rw [facing_eq, slk_124, slk_124]
      ev_simp2
      exact mul_neg_of_pos_of_neg hD (by linarith only [mul_pos N.hh2 (sub_pos.2 ht1), ht1]))
  have v6 := lexNeg (A := ⟪(s0x_fac29 N.facets).N 6, x 5 - x 6⟫) (B := ⟪(s0x_fac29 N.facets).N 6, x 2 - x 5⟫)
    (C := ⟪(s0x_fac29 N.facets).N 6, (0 : ℝ³)⟫) (by
      rw [facing_eq, slk_234, slk_234]
      ev_simp2
      refine mul_neg_of_pos_of_neg hD ?_
      linarith only [mul_pos (sub_pos.2 ht1) (sub_pos.2 hg),
        mul_pos (neg_pos.2 N.hb2) (sub_pos.2 hst), ht1, hg, hst])
  have v7 := lexNeg (A := ⟪(s0x_fac29 N.facets).N 7, x 5 - x 6⟫) (B := ⟪(s0x_fac29 N.facets).N 7, x 2 - x 5⟫)
    (C := ⟪(s0x_fac29 N.facets).N 7, (0 : ℝ³)⟫) (edge_neg _ 7 (by decide) (by decide))
  have f5 : ⟪(s0x_fac29 N.facets).N 5, x 5 - x 6⟫ = 0 := edge_zero _ 5 (by decide) (by decide)
  have f8 : ⟪(s0x_fac29 N.facets).N 8, x 5 - x 6⟫ = 0 := edge_zero _ 8 (by decide) (by decide)
  have g5 : ⟪(s0x_fac29 N.facets).N 5, x 2 - x 5⟫ < 0 := edge_neg _ 5 (by decide) (by decide)
  have g8 : ⟪(s0x_fac29 N.facets).N 8, x 2 - x 5⟫ < 0 := edge_neg _ 8 (by decide) (by decide)
  have v5 : LexPos3 (-⟪(s0x_fac29 N.facets).N 5, x 5 - x 6⟫) (-⟪(s0x_fac29 N.facets).N 5, x 2 - x 5⟫)
      (-⟪(s0x_fac29 N.facets).N 5, (0 : ℝ³)⟫) := Or.inr ⟨by rw [f5, neg_zero], Or.inl (neg_pos.2 g5)⟩
  have v8 : LexPos3 (-⟪(s0x_fac29 N.facets).N 8, x 5 - x 6⟫) (-⟪(s0x_fac29 N.facets).N 8, x 2 - x 5⟫)
      (-⟪(s0x_fac29 N.facets).N 8, (0 : ℝ³)⟫) := Or.inr ⟨by rw [f8, neg_zero], Or.inl (neg_pos.2 g8)⟩
  obtain ⟨i, j, l, m, hij, hjl, hlm, hm, hc⟩ := exists_sep (s0x_fac29 N.facets) hn (k := 4) (le_refl 4)
    (c := (![1, 2, 3, 5] : ZMod 4 → Fin 7))
    (by have h : Function.Injective (![1, 2, 3, 5] : Fin 4 → Fin 7) := by decide
        exact h) (U := {0, 1, 2, 3}) (Dn := {4, 5, 6, 7, 8})
    (by unfold S0xCycUD; decide) (x 5 - x 6) (x 2 - x 5) 0
    (by intro t ht
        fin_cases t <;> first | exact absurd ht (by decide) | assumption)
    (by intro t ht
        fin_cases t <;> first | exact absurd ht (by decide) | assumption)
  obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 3 := by omega
  rcases hc with hc | hc
  · exact absurd (key_base (key_of_not_clause hc).2.2.2) (not_le.2 l35)
  · exact absurd (key_base (key_of_not_clause hc).2.1) (not_le.2 l51)

/-! ### The slab -/

/-- **The slab `1 < a2 + h2` is closed** (shapes with `t < 1`). -/
private theorem slab_ah_noLex (N : NF29 x) (hD : StageGDomain N) (ht1 : N.t < 1) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    N.a2 + N.h2 ≤ 1 := by
  by_contra hk
  push Not at hk
  have ha2 := hD.ha2
  have h0 := Minimality.SlabH0.h0_le_one_of_noLex N hD hn
  have hE := e15a_not_live N ha2 h0 hk (Minimality.EdgeStrata.not_liveE15a N hD.hV hn)
  obtain ⟨t1, t2⟩ := rims_fail N ha2 hD.hV h0 hk.le (Minimality.EdgeStrata.not_liveE02a N hD.hb0 hn)
    (Minimality.EdgeStrata.not_liveE24 N hD.hb0 hn) hn (x 1 - x 4) (x 1 - x 3) (edge_pos _ 1 (by decide) (by decide))
    (Or.inr ⟨edge_zero _ 5 (by decide) (by decide), Or.inr ⟨edge_zero _ 5 (by decide) (by decide),
      edge_pos _ 5 (by decide) (by decide)⟩⟩)
    (Or.inl (by rw [n6_y]; exact mul_pos (stageG_D2pos N) (sub_pos.2 hk)))
  exact hn (tie_closed N hD.hOB h0 (by linarith) (by linarith [N.t345_2]) ht1 hE t1 t2)

/-- **On the boundary `a2 + h2 = 1`** only two thin sets are left: `a ≤ h`, or the tie stratum `0, 2, 4`. -/
theorem slab_ah_boundary (N : NF29 x) (hD : StageGDomain N) (hn : ¬ LexAny29 (s0x_fac29 N.facets))
    (hk : N.a2 + N.h2 = 1) : -N.a0 ≤ N.h0 ∨
      (⟪x 0, x 5 - x 1⟫ = ⟪x 4, x 5 - x 1⟫ ∧ ⟪x 2, x 5 - x 1⟫ = ⟪x 4, x 5 - x 1⟫) := by
  rw [or_iff_not_imp_left]
  intro ha
  push Not at ha
  have hDp := stageG_D2pos N
  have hh := N.hh0
  -- tilt `w = lam (x 4 - x 1) - (x 3 - x 1)`, `lam = (a + h) / (2 h)`
  set lam : ℝ := (-N.a0 + N.h0) / (2 * N.h0) with hlam
  have l1 : lam * N.h0 < -N.a0 := by rw [hlam]; field_simp; linarith
  have l2 : 1 < lam := by rw [hlam, lt_div_iff₀ (by linarith)]; linarith
  have e : ∀ t : Fin 9, ⟪(s0x_fac29 N.facets).N t, lam • (x 4 - x 1) - (x 3 - x 1)⟫ =
      N.D ^ 2 * (lam * (slk N t 1 - slk N t 4) - (slk N t 1 - slk N t 3)) := by
    intro t
    rw [inner_sub_right, real_inner_smul_right, facing_eq, facing_eq]; ring
  refine rims_fail N hD.ha2 hD.hV (Minimality.SlabH0.h0_le_one_of_noLex N hD hn) hk.ge
    (Minimality.EdgeStrata.not_liveE02a N hD.hb0 hn) (Minimality.EdgeStrata.not_liveE24 N hD.hb0 hn) hn
    (lam • (x 4 - x 1) - (x 3 - x 1)) 0 ?_ (Or.inr ⟨edge_zero _ 5 (by decide) (by decide), Or.inl ?_⟩)
    (Or.inr ⟨by rw [n6_y, hk]; ring, Or.inl ?_⟩)
  · rw [e, slk_015, slk_015, slk_015]
    ev_simp2
    exact mul_pos hDp (by linarith)
  · rw [e, slk_1456, slk_1456, slk_1456]
    ev_simp2
    exact mul_pos hDp (by linarith)
  · rw [e, slk_234, slk_234, slk_234]
    ev_simp2
    exact mul_pos hDp (by nlinarith [mul_pos (neg_pos.2 N.hb2) (sub_pos.2 l2)])

/-- **`a2 + h2 ≤ 1` is a hypothesis of type 29** (once `t < 1` is). -/
theorem a2_add_h2_le_one (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (ht1 : N.t < 1) :
    N.a2 + N.h2 ≤ 1 :=
  slab_ah_noLex N hD ht1 fun h => hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj h)

end Minimality.SlabAH
