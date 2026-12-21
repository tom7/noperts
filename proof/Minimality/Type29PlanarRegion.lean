module

public import Minimality.Type29MoveRegion
public import Minimality.Type29TieM1Wire

/-!
# Type 29: the planar region (`m < 1`)

Letters as in `Type29FarRegion`; `X = x4 - x1`, `Y = x5 - x1`, `Z = x3 - x1`.  Suppose `0 ≤ ⟪D, Q⟫`.
* `rowE`: the rim 0143 or 01463 at the edge direction `x0 - x5`.  If it fails, then `0 ≤ ⟪a X - b Y, x0 - x5⟫`, in both patterns of failure;
  the height of `x3` over the plane of 1456 is no longer in this inequality.
* `rowUY`: `0 ≤ ⟪x3 - x6, Y⟫`, the pentagon 02365 at `Y`.
* `MoveRegion.rowW`: the foot of `x2` is beyond the line `x1 x5`.
With `ν = ⟪X, Y⟫ / |Y|²` and `v = ⟪Z, Y⟫ / |Y|²` these rows, `0 ≤ ⟪D, Q⟫` and `⟪Y, T⟫ ≤ 0` leave one inequality in `(ν, v)` for each sign of `ν` (`planar`).
The region asks that it is false on the whole strip of `(ν, v)`; for each `ν` it is affine in `v`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.PlanarRegion
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

open Minimality.H29.ChamberJ Minimality.H29.FarRegion Minimality.H29.MoveRegion

section scalar
variable {a b h c e k s t ν v A ξ : ℝ}

/-- The elimination in the base plane: `|X|² = (ν² + ξ) |Y|²`, `⟪Z, X⟫ = (ν v + A) |Y|²`. -/
theorem planar (ha : 0 < a) (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hg : 0 < 1 + c - k) (hK : 0 < k * a - h * c) (hal : 0 < h * c + a * (1 - k))
    (hm : 0 < (1 + c - k) * (1 - b) - e * (a - h)) (hξ : 0 < ξ)
    (E : a * (a * ξ - h * A) ≤ (1 - b - h * v + a * ν) * (b - a * ν))
    (DQ : (k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v) ≤ (k * a - h * c) * (c * ξ - (k - 1) * A))
    (S1 : 0 < ν → k * A ≤ c * ξ) (S2 : ν ≤ 0 → k * A ≤ c * ξ + ν * (e + c * ν - k * v))
    (UY : s * ν + t ≤ v) (YT : (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h))
    (pos : ∀ ν v : ℝ, 0 ≤ ν → a * ν < b → s * ν + t ≤ v → (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) →
      c * ((1 - b - h * v + a * ν) * (b - a * ν)) < a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v)))
    (neg : ∀ ν v : ℝ, ν ≤ 0 → s * ν + t ≤ v → (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) →
      c * ((1 - b - h * v + a * ν) * (b - a * ν)) + a * (h * c + a * (1 - k)) * (ν * (e + c * ν - k * v)) <
        a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v))) : False := by
  have i1 := mul_le_mul_of_nonneg_left E hc.le
  have i2 := mul_le_mul_of_nonneg_left DQ ha.le
  have haa := mul_pos ha hal
  rcases lt_or_ge 0 ν with hν | hν
  · have s1 := S1 hν
    have hy : 0 < 1 - b - h * v + a * ν := pos_of_mul_pos_right (a := 1 + c - k) (by linarith) hg.le
    have hp : 0 < a * ξ - h * A := by
      refine pos_of_mul_pos_right (a := k) ?_ hk.le
      linarith [mul_pos hK hξ, mul_le_mul_of_nonneg_left s1 hh.le]
    have hb : 0 < b - a * ν := pos_of_mul_pos_right ((mul_pos ha hp).trans_le E) hy.le
    linarith [pos ν v hν.le (by linarith) UY YT, mul_le_mul_of_nonneg_left s1 haa.le]
  · linarith [neg ν v hν UY YT, mul_le_mul_of_nonneg_left (S2 hν) haa.le]

/-- The region. -/
structure RegionPlanar (a b h c e k s t : ℝ) : Prop extends GuardT a b h c e k s t where
  hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hm : 0 < (1 + c - k) * (1 - b) - e * (a - h)
  hq : a * (1 - k) - c * (1 - h) < 0
  h1 : h ≤ 1
  hne : t * c ≠ s * e
  hka : 0 < h * (1 + e) - k * (1 - b)
  pos : ∀ ν v : ℝ, 0 ≤ ν → a * ν < b → s * ν + t ≤ v → (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) →
    c * ((1 - b - h * v + a * ν) * (b - a * ν)) < a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v))
  neg : ∀ ν v : ℝ, ν ≤ 0 → s * ν + t ≤ v → (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) →
    c * ((1 - b - h * v + a * ν) * (b - a * ν)) + a * (h * c + a * (1 - k)) * (ν * (e + c * ν - k * v)) <
      a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v))

/-- `RegionPlanar` with `m1 ≥ 0` (the case `m1 = 0` uses Hydrogen's `TieM1Wire` lemmas, HT480d). -/
structure RegionPlanar0 (a b h c e k s t : ℝ) : Prop extends GuardT a b h c e k s t where
  hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hm : 0 ≤ (1 + c - k) * (1 - b) - e * (a - h)
  hq : a * (1 - k) - c * (1 - h) < 0
  h1 : h ≤ 1
  hne : t * c ≠ s * e
  hka : 0 < h * (1 + e) - k * (1 - b)
  pos : ∀ ν v : ℝ, 0 ≤ ν → a * ν < b → s * ν + t ≤ v → (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) →
    c * ((1 - b - h * v + a * ν) * (b - a * ν)) < a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v))
  neg : ∀ ν v : ℝ, ν ≤ 0 → s * ν + t ≤ v → (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) →
    c * ((1 - b - h * v + a * ν) * (b - a * ν)) + a * (h * c + a * (1 - k)) * (ν * (e + c * ν - k * v)) <
      a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v))

/-- `RegionPlanar` is the part `m1 > 0` of `RegionPlanar0`. -/
theorem RegionPlanar.toP0 {a b h c e k s t : ℝ} (R : RegionPlanar a b h c e k s t) : RegionPlanar0 a b h c e k s t :=
  { R.toGuardT with hL := R.hL, hm := R.hm.le, hq := R.hq, h1 := R.h1, hne := R.hne, hka := R.hka, pos := R.pos, neg := R.neg }

end scalar

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- The rim 0143 with `x4` below `x1`, and `x1` or `x3` below `x0`. -/
theorem rimM0143 (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) {v0 v1 : ℝ³}
    (hU : ∀ t ∈ ({0, 2, 4, 6} : Finset (Fin 9)), 0 < ⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      ⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, v1⟫)
    (hDn : ∀ t ∈ ({1, 3, 5, 7, 8} : Finset (Fin 9)), 0 < -⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      -⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N t, v1⟫)
    (z41 : ⟪x 4, v0⟫ < ⟪x 1, v0⟫) (hz : ⟪x 1, v0⟫ < ⟪x 0, v0⟫ ∨ ⟪x 3, v0⟫ < ⟪x 0, v0⟫) : False := by
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 4) (by norm_num)
    (c := (![0, 1, 4, 3] : ZMod 4 → Fin 7))
    (by have h : Function.Injective (![0, 1, 4, 3] : Fin 4 → Fin 7) := by decide
        exact h) (U := {0, 2, 4, 6}) (Dn := {1, 3, 5, 7, 8})
    (by unfold S0xCycUD; decide) v0 v1 0 (fun t ht => (hU t ht).imp id fun h => ⟨h.1, Or.inl h.2⟩)
    (fun t ht => (hDn t ht).imp id fun h => ⟨h.1, Or.inl h.2⟩)
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) := by omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hcase
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have m1 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m1
      have m2 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m2
      have m3 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m3
      have m4 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m4
      simp at m1 m2 m3 m4
      rcases hz with hz | hz <;> linarith

/-- The rim 01463 with `x6` below `x4` below `x1`, and `x1` or `x3` below `x0`. -/
theorem rimM01463 (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) {v0 v1 : ℝ³}
    (hU : ∀ t ∈ ({0, 2, 4, 6, 7} : Finset (Fin 9)), 0 < ⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      ⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, v1⟫)
    (hDn : ∀ t ∈ ({1, 3, 5, 8} : Finset (Fin 9)), 0 < -⟪(s0x_fac29 N.facets).N t, v0⟫ ∨
      -⟪(s0x_fac29 N.facets).N t, v0⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N t, v1⟫)
    (z41 : ⟪x 4, v0⟫ < ⟪x 1, v0⟫) (z64 : ⟪x 6, v0⟫ < ⟪x 4, v0⟫) (hz : ⟪x 1, v0⟫ < ⟪x 0, v0⟫ ∨ ⟪x 3, v0⟫ < ⟪x 0, v0⟫) : False := by
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![0, 1, 4, 6, 3] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![0, 1, 4, 6, 3] : Fin 5 → Fin 7) := by decide
        exact h) (U := {0, 2, 4, 6, 7}) (Dn := {1, 3, 5, 8})
    (by unfold S0xCycUD; decide) v0 v1 0 (fun t ht => (hU t ht).imp id fun h => ⟨h.1, Or.inl h.2⟩)
    (fun t ht => (hDn t ht).imp id fun h => ⟨h.1, Or.inl h.2⟩)
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨ (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨ (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have m1 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m1
      have m2 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m2
      have m3 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m3
      have m4 : ⟪x _, v0⟫ ≤ ⟪x _, v0⟫ := key_base m4
      simp at m1 m2 m3 m4
      rcases hz with hz | hz <;> linarith

/-- **The rims 0143 and 01463 at the edge direction `x0 - x5`**: how they can fail. -/
theorem rowE (N : NF29 x) (hN : IsNopert (univ.image x)) (L : Lt N a b h c e k s t) (hs : 0 ≤ s - 1) (ht : 0 < t)
    (g4 : h * e < k * (1 - b)) (g6 : 0 < (1 + c - k) * (1 - b) - e * (a - h)) (h5 : ⟪x 5 - x 1, x 0 - x 5⟫ < 0) :
    0 ≤ ⟪x 4 - x 1, x 0 - x 5⟫ ∨ ⟪x 0 - x 1, x 0 - x 5⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 0, x 0 - x 5⟫ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h4, h03⟩ := hcon
  have hn : ¬ LexAny29 (s0x_fac29 N.facets) := fun hlex => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj hlex)
  have hD := stageG_D2pos N
  have eW : x 0 - x 5 = Y N a (1 - b) (-h) := by
    simp only [Y]
    rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have F := fun i => inner_N_Y N L a (1 - b) (-h) i
  rw [← eW] at F
  have p4 : 0 < ⟪(s0x_fac29 N.facets).N 4, x 0 - x 5⟫ := by
    rw [F 4]; refine mul_pos hD ?_; simp [ffp]; linarith
  have p6 : 0 < ⟪(s0x_fac29 N.facets).N 6, x 0 - x 5⟫ := by
    rw [F 6]; refine mul_pos hD ?_; simp [ffp]; linarith
  have z41 : ⟪x 4, x 0 - x 5⟫ < ⟪x 1, x 0 - x 5⟫ := by rw [inner_sub_left] at h4; linarith
  have hz : ⟪x 1, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫ ∨ ⟪x 3, x 0 - x 5⟫ < ⟪x 0, x 0 - x 5⟫ := by
    simp only [inner_sub_left (x _) (x _) (x 0 - x 5)] at h03
    rcases le_or_gt ⟪x 0, x 0 - x 5⟫ ⟪x 1, x 0 - x 5⟫ with h' | h'
    · right; linarith [h03 (by linarith)]
    · exact Or.inl h'
  rcases lt_or_ge ⟪(s0x_fac29 N.facets).N 7, x 0 - x 5⟫ 0 with n7 | p7
  · exact rimM0143 N hn (v0 := x 0 - x 5) (v1 := x 4 - x 0)
      (fun i hi => by
        fin_cases i <;> first
          | exact absurd hi (by decide)
          | exact Or.inl p4
          | exact Or.inl p6
          | exact Or.inl (edge_pos _ _ (by decide) (by decide)))
      (fun i hi => by
        fin_cases i <;> first
          | exact absurd hi (by decide)
          | exact Or.inl (neg_pos.2 n7)
          | exact Or.inl (neg_pos.2 (edge_neg _ _ (by decide) (by decide)))
          | exact Or.inr ⟨by rw [neg_eq_zero]; exact edge_zero _ _ (by decide) (by decide), neg_pos.2 (edge_neg _ _ (by decide) (by decide))⟩) z41 hz
  · have z64 : ⟪x 6, x 0 - x 5⟫ < ⟪x 4, x 0 - x 5⟫ := by
      have e6 : x 6 - x 4 = (s - 1) • (x 4 - x 1) + t • (x 5 - x 1) := by
        rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      have f := congrArg (fun y => ⟪y, x 0 - x 5⟫) e6
      simp only [inner_add_left, real_inner_smul_left] at f
      rw [inner_sub_left (x 6) (x 4)] at f
      linarith [mul_nonneg hs (neg_pos.2 h4).le, mul_pos ht (neg_pos.2 h5)]
    exact rimM01463 N hn (v0 := x 0 - x 5) (v1 := x 4 - x 0)
      (fun i hi => by
        fin_cases i <;> first
          | exact absurd hi (by decide)
          | exact Or.inl p4
          | exact Or.inl p6
          | exact p7.lt_or_eq.imp id fun h => ⟨h.symm, edge_pos _ _ (by decide) (by decide)⟩
          | exact Or.inl (edge_pos _ _ (by decide) (by decide)))
      (fun i hi => by
        fin_cases i <;> first
          | exact absurd hi (by decide)
          | exact Or.inl (neg_pos.2 (edge_neg _ _ (by decide) (by decide)))
          | exact Or.inr ⟨by rw [neg_eq_zero]; exact edge_zero _ _ (by decide) (by decide), neg_pos.2 (edge_neg _ _ (by decide) (by decide))⟩) z41 z64 hz

/-- `0 ≤ ⟪x3 - x6, x5 - x1⟫`: the pentagon 02365 at `x5 - x1`. -/
theorem rowUY (N : NF29 x) (hN : IsNopert (univ.image x)) (L : Lt N a b h c e k s t) (hs1 : 0 < s - 1) (hg : 0 < 1 + c - k)
    (hq : a * (1 - k) - c * (1 - h) < 0) (hCY : 0 < ⟪x 5 - x 6, x 5 - x 1⟫) (hDY : ⟪x 2 - x 3, x 5 - x 1⟫ < 0) :
    0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫ := by
  by_contra hu
  push Not at hu
  have hD := stageG_D2pos N
  simp only [inner_sub_left (x _) (x _) (x 5 - x 1)] at hu hCY hDY
  refine hN.2 (Minimality.Gen.lexAny_isRupert (s0x_fac29 N.facets) N.inj (rim02365 N (q := x 5 - x 1) (edge_neg _ 0 (by decide) (by decide))
    (edge_zero _ 1 (by decide) (by decide)) ?_ (edge_pos _ 3 (by decide) (by decide)) (edge_neg _ 4 (by decide) (by decide))
    (edge_zero _ 5 (by decide) (by decide)) ?_ ?_ (edge_pos _ 8 (by decide) (by decide)) (by linarith) (by linarith) (by linarith)))
  · rw [facing_eq, slk_023, slk_023]
    refine lt_of_lt_of_eq (mul_pos hD (neg_pos.2 hq)) ?_
    rw [L.ha, L.hh, L.hc, L.hk]; simp; left; ring
  · rw [facing_eq, slk_234, slk_234]
    refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos hD hg))
    rw [L.hc, L.hk]; simp; ring
  · rw [facing_eq, slk_346, slk_346]
    refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos hD hs1))
    rw [L.hs]; simp; ring

set_option maxHeartbeats 800000 in
/-- **`x2` is below `x3` at `Q`** in the region. -/
theorem belowP (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionPlanar0 a b h c e k s t) : ⟪x 2 - x 3, QQ x h k⟫ < 0 := by
  have G := R.toGuardT
  obtain ⟨-, h5, h34⟩ : ⟪x 4 - x 1, TT x a h c e k⟫ ≤ 0 ∧ ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫ := by
    rcases R.hm.lt_or_eq with hm' | hm'
    · exact rowsT' N hN ha2 hb0 L H G (by linarith)
    · obtain ⟨r1, r2, r3⟩ := TieM1Wire.rowsT_m1_eq_zero N hN ha2 hb0 L H G (by linarith)
      exact ⟨r1, r2.le, r3⟩
  have hqP := qP_pos N hN hOB L H G R.hL h34
  have hs1 := sub_pos.2 G.hs
  have hK := H.x0F4
  have hah := sub_pos.2 G.hah
  have hH : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have hg := G.hg
  have hal := G.hal
  have hkh := sub_pos.2 G.hhk
  obtain ⟨hbp, -⟩ := signsP N hOB
  have eB : x 4 - x 6 = (1 - s) • (x 4 - x 1) - t • (x 5 - x 1) := by rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have eC : x 5 - x 6 = (1 - t) • (x 5 - x 1) - s • (x 4 - x 1) := by rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have eV := D_V N L
  have eT := TT_V (a := a) (h := h) (c := c) (e := e) (k := k) N
  have e0 := g_x0 N L
  have e2 := hg_x2 N L
  have eQ := QQ_eq N L
  by_contra hd
  push Not at hd
  set X := x 4 - x 1 with hX
  set Yv := x 5 - x 1 with hYv
  set P := x 3 - x 4 with hP
  set D := x 2 - x 3 with hD
  set T := TT x a h c e k with hT
  have e14 : x 1 - x 4 = -X := by rw [hX]; abel
  have e24 : x 2 - x 4 = D + P := by rw [hD, hP]; abel
  have e20 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 5) - Yv := by rw [hYv]; abel
  have e50 : x 5 - x 0 = -(x 0 - x 5) := by abel
  have e02 : x 0 - x 2 = -(x 2 - x 0) := by abel
  have aYT : ⟪Yv, T⟫ = (h * c + a * (1 - k)) * ⟪Yv, P⟫ + (a - h) * ⟪Yv, D⟫ := by
    rw [hT, TT_eq N L, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have aQ : ⟪D, QQ x h k⟫ = -((k * a - h * c) * ⟪X, D⟫) + (k * b + h * e) * ⟪Yv, D⟫ := by
    rw [eQ, e14, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right, real_inner_comm X D, real_inner_comm Yv D]; ring
  have aQP : ⟪QQ x h k, P⟫ = -((k * a - h * c) * ⟪X, P⟫) + (k * b + h * e) * ⟪Yv, P⟫ := by
    rw [eQ, e14, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_neg_left]; ring
  have aBP : ⟪x 4 - x 6, P⟫ = (1 - s) * ⟪X, P⟫ - t * ⟪Yv, P⟫ := by rw [eB, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have aCP : ⟪x 5 - x 6, P⟫ = (1 - t) * ⟪Yv, P⟫ - s * ⟪X, P⟫ := by rw [eC, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have aBD : ⟪x 4 - x 6, D⟫ = (1 - s) * ⟪X, D⟫ - t * ⟪Yv, D⟫ := by rw [eB, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have aCD : ⟪x 5 - x 6, D⟫ = (1 - t) * ⟪Yv, D⟫ - s * ⟪X, D⟫ := by rw [eC, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have aPT : ⟪P, T⟫ = h * (1 + c - k) * ⟪P, P⟫ - (a - h) * ((1 + c - k) * ⟪X, P⟫ + e * ⟪Yv, P⟫) := by
    rw [eT, inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm X P, real_inner_comm Yv P]
  have aPD : ⟪P, D⟫ = (k - 1) * ⟪P, P⟫ - ((1 + c - k) * ⟪X, P⟫ + e * ⟪Yv, P⟫) := by
    rw [eV, inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm X P, real_inner_comm Yv P]
  have aDD : ⟪D, D⟫ = (k - 1) * ⟪P, D⟫ - ((1 + c - k) * ⟪X, D⟫ + e * ⟪Yv, D⟫) := by
    nth_rewrite 1 [eV]
    rw [inner_sub_left, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have a0 : ∀ z, (1 + c - k) * ⟪x 0 - x 5, z⟫ = ⟪T, z⟫ - ((1 + c - k) * (1 - b) - e * (a - h)) * ⟪Yv, z⟫ := by
    intro z; rw [← real_inner_smul_left, e0, inner_sub_left, real_inner_smul_left]
  have a2 : ∀ z, h * (1 + c - k) * ⟪x 2 - x 1, z⟫ =
      k * ⟪T, z⟫ + (1 + c - k) * (k * a - h * c) * ⟪X, z⟫ + e * (k * a - h * (1 + c)) * ⟪Yv, z⟫ := by
    intro z; rw [← real_inner_smul_left, e2, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  -- the sign of `⟪Y, P⟫`
  have hYP : 0 < ⟪Yv, P⟫ := by
    by_contra hn
    push Not at hn
    have i1 : 0 < (k * a - h * c) * -⟪X, P⟫ := by linarith [mul_nonneg hH.le (neg_nonneg.2 hn)]
    have i2 := pos_of_mul_pos_right i1 hK.le
    linarith [mul_pos hs1 i2, mul_nonneg H.ht.le (neg_nonneg.2 hn)]
  have f1 : (h * c + a * (1 - k)) * ⟪Yv, P⟫ ≤ (a - h) * -⟪Yv, D⟫ := by linarith
  have hdY : 0 < -⟪Yv, D⟫ := pos_of_mul_pos_right ((mul_pos hal hYP).trans_le f1) hah.le
  have f2 : (k * b + h * e) * -⟪Yv, D⟫ ≤ (k * a - h * c) * -⟪X, D⟫ := by linarith
  have hdX : 0 < -⟪X, D⟫ := pos_of_mul_pos_right ((mul_pos hH hdY).trans_le f2) hK.le
  have hBD : 0 < ⟪x 4 - x 6, D⟫ := by rw [aBD]; linarith [mul_pos hs1 hdX, mul_pos H.ht hdY]
  have hCD' : (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) * -⟪Yv, D⟫ ≤ (k * a - h * c) * ⟪x 5 - x 6, D⟫ := by
    rw [aCD]; linarith [mul_le_mul_of_nonneg_left f2 H.hs.le]
  have hCD : 0 < ⟪x 5 - x 6, D⟫ := pos_of_mul_pos_right ((mul_pos R.hL hdY).trans_le hCD') hK.le
  -- the exchange at `P`
  have ex := PRows.exchange2 N hN hOB (by linarith [L.ha, L.hh, G.hah])
    (by have := G.hHM; rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk] at this; linarith)
  rw [← hP] at ex
  have b0 := a0 P
  have b2 := a2 P
  have b20 : ⟪x 2 - x 0, P⟫ = ⟪x 2 - x 1, P⟫ - ⟪x 0 - x 5, P⟫ - ⟪Yv, P⟫ := by rw [e20, inner_sub_left, inner_sub_left]
  rw [e02, e50, inner_neg_left, inner_neg_left] at ex
  rw [real_inner_comm P T] at b0 b2
  have hhg := mul_pos H.hh hg
  have hm := R.hm
  set yP := ⟪Yv, P⟫
  set xP := ⟪X, P⟫
  set yD := ⟪Yv, D⟫ with hyD
  set xD := ⟪X, D⟫ with hxD
  set tP := ⟪P, T⟫
  set K := k * a - h * c with hKd
  set Hh := k * b + h * e with hHd
  set g := 1 + c - k with hgd
  set al := h * c + a * (1 - k) with hald
  set m1 := g * (1 - b) - e * (a - h) with hm1
  set ka := h * (1 + e) - k * (1 - b) with hka
  have hW : (g * Hh + e * K) * (al * yP) ≤ K * (a - h) * (g * -xD + e * -yD) := by
    have i1 := mul_le_mul_of_nonneg_left f2 (mul_pos hah hg).le
    have i2 := mul_le_mul_of_nonneg_left f1 (add_pos (mul_pos hg hH) (mul_pos H.he hK)).le
    linarith
  have cas : ((1 - t) * K ≤ s * ka ∧ ⟪x 5 - x 6, P⟫ ≤ 0 ∧ m1 * yP ≤ tP ∧ (k - h) * tP + g * K * xP ≤ (g * ka + (k - h) * m1) * yP) ∨
      (s * ka ≤ (1 - t) * K ∧ tP ≤ m1 * yP ∧ s * xP ≤ (1 - t) * yP ∧ ka * yP ≤ K * xP) := by
    have idk : h * (g - m1) - e * (k * a - h * (1 + c)) = g * ka + (k - h) * m1 := by rw [hm1, hka, hgd]; ring
    rcases ex with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
    · right
      have i1 : tP ≤ m1 * yP := by linarith [mul_nonneg hg.le (neg_nonneg.2 x2)]
      have i2 : s * xP ≤ (1 - t) * yP := by linarith
      have i3 : g * (ka * yP) ≤ g * (K * xP) := by
        have j1 := mul_nonneg hhg.le (show 0 ≤ ⟪x 2 - x 0, P⟫ by linarith)
        rw [b20] at j1
        linarith [mul_le_mul_of_nonneg_left i1 hkh.le, congrArg (fun z => z * yP) idk, congrArg (fun z => h * z) b0]
      have i4 := le_of_mul_le_mul_left i3 hg
      refine ⟨?_, i1, i2, i4⟩
      refine le_of_mul_le_mul_right (a := yP) ?_ hYP
      linarith [mul_le_mul_of_nonneg_left i4 H.hs.le, mul_le_mul_of_nonneg_left i2 hK.le]
    · left
      have i1 : m1 * yP ≤ tP := by linarith [mul_nonneg hg.le (show 0 ≤ ⟪x 0 - x 5, P⟫ by linarith)]
      have i2 : (1 - t) * yP ≤ s * xP := by linarith
      have i5 : (k - h) * tP + g * K * xP ≤ (g * ka + (k - h) * m1) * yP := by
        have j1 := mul_nonneg hhg.le (neg_nonneg.2 x2)
        rw [b20] at j1
        linarith [congrArg (fun z => z * yP) idk, congrArg (fun z => h * z) b0]
      have i3 : g * (K * xP) ≤ g * (ka * yP) := by linarith [mul_le_mul_of_nonneg_left i1 hkh.le]
      have i4 := le_of_mul_le_mul_left i3 hg
      refine ⟨?_, x1, i1, i5⟩
      refine le_of_mul_le_mul_right (a := yP) ?_ hYP
      linarith [mul_le_mul_of_nonneg_left i4 H.hs.le, mul_le_mul_of_nonneg_left i2 hK.le]
  -- `0 < ⟪X, P⟫` in both cases of the exchange
  have hxP : 0 < xP := by
    rcases cas with ⟨-, o1, -, -⟩ | ⟨-, -, -, o1⟩
    · exact pos_of_mul_pos_right ((mul_pos (sub_pos.2 G.ht1) hYP).trans_le (show (1 - t) * yP ≤ s * xP by linarith)) H.hs.le
    · exact pos_of_mul_pos_right ((mul_pos R.hka hYP).trans_le o1) hK.le
  have hyy : 0 < ⟪Yv, Yv⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hdet : 0 < ⟪X, X⟫ * ⟪Yv, Yv⟫ - ⟪X, Yv⟫ ^ 2 := by
    by_contra hcon
    push Not at hcon
    have hZ : ⟪⟪Yv, Yv⟫ • X - ⟪X, Yv⟫ • Yv, ⟪Yv, Yv⟫ • X - ⟪X, Yv⟫ • Yv⟫ = ⟪Yv, Yv⟫ * (⟪X, X⟫ * ⟪Yv, Yv⟫ - ⟪X, Yv⟫ ^ 2) := by
      simp only [inner_sub_left (_ • _) (_ • _), inner_sub_right _ (_ • _) (_ • _), real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm X Yv]; ring
    have hZ0 : ⟪Yv, Yv⟫ • X - ⟪X, Yv⟫ • Yv = 0 := by
      rw [← real_inner_self_nonpos, hZ]; exact mul_nonpos_of_nonneg_of_nonpos hyy.le hcon
    have q0 : ⟪(s0x_fac29 N.facets).N 1, Yv⟫ = 0 := edge_zero (s0x_fac29 N.facets) 1 (by decide) (by decide)
    have q1 : ⟪(s0x_fac29 N.facets).N 1, X⟫ < 0 := edge_neg (s0x_fac29 N.facets) 1 (by decide) (by decide)
    have q2 := congrArg (fun y => ⟪(s0x_fac29 N.facets).N 1, y⟫) hZ0
    simp only [inner_sub_right _ (_ • _) (_ • _), real_inner_smul_right, inner_zero_right, q0] at q2
    linarith [mul_neg_of_pos_of_neg hyy q1]
  have hCY : 0 < ⟪x 5 - x 6, Yv⟫ := by
    have hcc : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
    have eSY : (s + t - 1) • Yv = (s - 1) • (x 5 - x 6) - s • (x 4 - x 6) := by rw [eB, eC]; module
    have f := congrArg (fun y => ⟪x 5 - x 6, y⟫) eSY
    simp only [inner_sub_right _ (_ • _) (_ • _), real_inner_smul_right] at f
    refine pos_of_mul_pos_right (a := s + t - 1) ?_ (by linarith [H.hst])
    rw [f, real_inner_comm (x 4 - x 6) (x 5 - x 6)]
    linarith [mul_pos hs1 hcc, mul_nonneg H.hs.le (neg_nonneg.2 hOB.2.2)]
  have uy := rowUY N hN L hs1 hg R.hq hCY (by rw [← hD, ← hYv, real_inner_comm Yv D]; linarith)
  -- the normalised letters
  set Z := x 3 - x 1 with hZd
  have eP : P = Z - X := by rw [hP, hZd, hX]; abel
  have hy0 := hyy.ne'
  obtain ⟨ν, hν⟩ : ∃ z, ⟪X, Yv⟫ = ⟪Yv, Yv⟫ * z := ⟨_, (mul_div_cancel₀ _ hy0).symm⟩
  obtain ⟨v, hv⟩ : ∃ z, ⟪Z, Yv⟫ = ⟪Yv, Yv⟫ * z := ⟨_, (mul_div_cancel₀ _ hy0).symm⟩
  obtain ⟨xx, hxx⟩ : ∃ z, ⟪X, X⟫ = ⟪Yv, Yv⟫ * z := ⟨_, (mul_div_cancel₀ _ hy0).symm⟩
  obtain ⟨zx, hzx⟩ : ∃ z, ⟪Z, X⟫ = ⟪Yv, Yv⟫ * z := ⟨_, (mul_div_cancel₀ _ hy0).symm⟩
  obtain ⟨ξ, hξ⟩ : ∃ z, xx = ν ^ 2 + z := ⟨xx - ν ^ 2, by ring⟩
  obtain ⟨A, hA⟩ : ∃ z, zx = ν * v + z := ⟨zx - ν * v, by ring⟩
  rw [hξ] at hxx
  rw [hA] at hzx
  have hν' : ⟪Yv, X⟫ = ⟪Yv, Yv⟫ * ν := by rw [real_inner_comm]; exact hν
  have hξ0 : 0 < ξ := by
    refine pos_of_mul_pos_right (a := ⟪Yv, Yv⟫ * ⟪Yv, Yv⟫) ?_ (mul_pos hyy hyy).le
    rw [hxx, hν] at hdet; linarith
  set yy := ⟪Yv, Yv⟫ with hyyd
  have sc : ∀ {p q : ℝ}, yy * p ≤ yy * q → p ≤ q := fun h => le_of_mul_le_mul_left h hyy
  have kYP : yP = yy * (v - ν) := by
    rw [show yP = ⟪P, Yv⟫ from real_inner_comm P Yv, eP, inner_sub_left, hv, hν]; ring
  have kXP : xP = yy * (ν * v + A - (ν ^ 2 + ξ)) := by
    rw [show xP = ⟪P, X⟫ from real_inner_comm P X, eP, inner_sub_left, hzx, hxx]; ring
  have kYD : yD = -(yy * (e + c * ν + (1 - k) * v)) := by
    rw [hyD, eV, inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hν',
      show ⟪Yv, P⟫ = yy * (v - ν) from kYP, ← hyyd]; ring
  have kXD : xD = -(yy * (ν * (e + c * ν + (1 - k) * v) + (c * ξ - (k - 1) * A))) := by
    rw [hxD, eV, inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hν, hxx,
      show ⟪X, P⟫ = yy * (ν * v + A - (ν ^ 2 + ξ)) from kXP]; ring
  have YT : (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) := by
    refine sc ?_
    rw [kYP, kYD] at f1; linarith
  have DQ : (k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v) ≤ (k * a - h * c) * (c * ξ - (k - 1) * A) := by
    refine sc ?_
    rw [kYD, kXD] at f2; linarith
  have UY : s * ν + t ≤ v := by
    refine sc ?_
    have e6 : x 3 - x 6 = Z - s • X - t • Yv := by rw [hZd, hX, hYv, L.hs, L.ht, N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
    rw [e6, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hv, hν, ← hyyd] at uy; linarith
  have hy1 : 0 ≤ 1 - b - h * v + a * ν := nonneg_of_mul_nonneg_right (a := 1 + c - k) (by linarith) hg
  -- the view at `x0 - x5`
  have E : a * (a * ξ - h * A) ≤ (1 - b - h * v + a * ν) * (b - a * ν) := by
    have e05 : x 0 - x 5 = h • Z - a • X - (1 - b) • Yv := by
      rw [hZd, hX, hYv, L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have e01 : x 0 - x 1 = (x 0 - x 5) + Yv := by rw [hYv]; abel
    have e30 : x 3 - x 0 = Z - (x 0 - x 5) - Yv := by rw [hZd, hYv]; abel
    have wX : ⟪X, x 0 - x 5⟫ = yy * (h * (ν * v + A) - a * (ν ^ 2 + ξ) - (1 - b) * ν) := by
      rw [e05, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm Z X, hzx, hxx, hν]; ring
    have wY : ⟪Yv, x 0 - x 5⟫ = -(yy * (1 - b - h * v + a * ν)) := by
      rw [e05, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm Z Yv, hv, hν', ← hyyd]; ring
    have r : 0 ≤ ⟪x 4 - x 1, x 0 - x 5⟫ ∨ ⟪x 0 - x 1, x 0 - x 5⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 0, x 0 - x 5⟫ := by
      rcases hm.lt_or_eq with hm' | hm'
      · have g4 : h * e < k * (1 - b) := by
          refine lt_of_mul_lt_mul_left (a := g) ?_ hg.le
          linarith [mul_pos H.hk hm', mul_nonneg H.he.le (sub_nonneg.2 G.h4)]
        have hy1s : 0 < 1 - b - h * v + a * ν := pos_of_mul_pos_right (a := 1 + c - k) (by linarith) hg.le
        exact rowE N hN L hs1.le H.ht g4 hm' (by rw [← hYv, wY]; linarith [mul_pos hyy hy1s])
      · have hgb : g * (1 - b) = e * (a - h) := by linarith
        have id4 : g * (k * (1 - b) - h * e) = k * (g * (1 - b) - e * (a - h)) + e * (k * a - h * (1 + c)) := by
          rw [hgd]; ring
        have g4 : h * e ≤ k * (1 - b) := by
          have h0 : 0 ≤ g * (k * (1 - b) - h * e) := by
            rw [id4, hgb, sub_self, mul_zero, zero_add]; exact mul_nonneg H.he.le (sub_nonneg.2 G.h4)
          linarith [nonneg_of_mul_nonneg_right h0 hg]
        have k7 : (s - 1) * e < t * g := by rw [hgd]; linarith [H.x2F7]
        have g7 : (s - 1) * (1 - b) < t * (a - h) := by
          have i1 : (s - 1) * (1 - b) * g = (s - 1) * e * (a - h) := by rw [mul_assoc (s - 1), mul_comm (1 - b), hgb]; ring
          have i2 := mul_lt_mul_of_pos_right k7 (sub_pos.2 G.hah)
          have i3 : (s - 1) * (1 - b) * g < t * (a - h) * g := by rw [i1]; linarith
          exact lt_of_mul_lt_mul_right i3 hg.le
        exact TieM1Wire.rowE_m1_eq_zero N hN L g4 hm g7
    have key : 0 ≤ a * ⟪X, x 0 - x 5⟫ - b * ⟪Yv, x 0 - x 5⟫ := by
      rcases r with r | ⟨r1, r2⟩
      · rw [wY]; linarith [mul_nonneg H.ha.le r, mul_nonneg H.hb.le (mul_nonneg hyy.le hy1)]
      · have e' := congrArg (fun y => ⟪y, x 0 - x 5⟫) e05
        simp only [inner_sub_left (_ • _) (_ • _), inner_sub_left (_ - _) (_ • _), real_inner_smul_left] at e'
        rw [e01, inner_add_left] at r1
        rw [e30, inner_sub_left, inner_sub_left] at r2
        linarith [mul_nonneg H.hh.le r2, mul_nonneg (sub_nonneg.2 R.h1) (neg_nonneg.2 r1)]
    rw [wX, wY] at key
    refine sc ?_; linarith
  -- the moving view
  have a21 : ∀ z, ⟪x 2 - x 1, z⟫ = k * ⟪Z, z⟫ - c * ⟪X, z⟫ - e * ⟪Yv, z⟫ := by
    intro z
    rw [show x 2 - x 1 = k • Z - c • X - e • Yv by rw [hZd, hX, hYv, L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module,
      inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  have S1 : 0 < ν → k * A ≤ c * ξ := by
    intro h0
    by_contra hcon
    push Not at hcon
    have hA0 : 0 < A := pos_of_mul_pos_right ((mul_pos H.hc hξ0).trans hcon) H.hk.le
    have aW : ∀ z, ⟪z, ν • Yv - (1 : ℝ) • X⟫ = ν * ⟪z, Yv⟫ - ⟪z, X⟫ := by
      intro z; rw [inner_sub_right, real_inner_smul_right, one_smul]
    have hsν : s * ν < (1 - t) * 1 := by
      have e5 : x 5 - x 6 = (1 - t) • Yv - s • X := eC
      rw [e5, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hν, ← hyyd] at hCY
      refine lt_of_mul_lt_mul_left (a := yy) ?_ hyy.le; linarith
    have := rowW N hN L H G.hs hg R.h1 R.hq.le R.hL one_pos h0.le hsν (by rw [aW, hν', ← hyyd]; linarith)
      (by rw [aW, hν, hxx]; linarith [mul_pos hyy hξ0]) (by rw [aW, hv, hzx]; linarith [mul_pos hyy hA0])
    rw [a21, aW, aW, aW, hv, hzx, hν, hxx, hν', ← hyyd] at this
    linarith [mul_lt_mul_of_pos_left hcon hyy]
  have S2 : ν ≤ 0 → k * A ≤ c * ξ + ν * (e + c * ν - k * v) := by
    intro h0
    have aW : ∀ z, ⟪z, (0 : ℝ) • Yv - (1 : ℝ) • X⟫ = -⟪z, X⟫ := by
      intro z; rw [zero_smul, one_smul, zero_sub, inner_neg_right]
    have := rowW N hN L H G.hs hg R.h1 R.hq.le R.hL (a' := 1) (b' := 0) one_pos le_rfl (by linarith [G.ht1])
      (by rw [aW, hν']; linarith [mul_nonneg hyy.le (neg_nonneg.2 h0)])
      (by rw [aW, hxx]; linarith [mul_pos hyy hξ0, mul_nonneg hyy.le (sq_nonneg ν)])
      (by rw [aW, hzx]; linarith [mul_pos hyy hξ0, mul_nonneg hyy.le (sq_nonneg ν)])
    rw [a21, aW, aW, aW, hzx, hxx, hν'] at this
    refine sc ?_; linarith
  rcases R.hm.lt_or_eq with hm' | hm'
  · exact planar H.ha H.hh H.hc H.hk G.hg H.x0F4 G.hal hm' hξ0 E DQ S1 S2 UY YT R.pos R.neg
  · exact TieM1Wire.planar_m1_eq_zero H.ha H.hh H.hc H.hk G.hg H.x0F4 G.hal (by linarith) hξ0 E DQ S1 S2 UY YT R.pos R.neg

/-- **No Nopert in the region `RegionPlanar`.** -/
theorem planar0_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionPlanar0 a b h c e k s t) : False :=
  endgame N hN hOB ha2 hb0 L H (add_pos (mul_pos H.ht H.x0F4) (mul_pos (sub_pos.2 R.hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he))))
    R.ht1 R.hg R.hhk R.hL (belowP N hN hOB ha2 hb0 L H R) (Or.inr ⟨R.hne, hF0_of H R.h1 R.hhk R.hq.le⟩)

/-- **No Nopert in the region `RegionPlanar`.** -/
theorem planar_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionPlanar a b h c e k s t) : False :=
  endgame N hN hOB ha2 hb0 L H (add_pos (mul_pos H.ht H.x0F4) (mul_pos (sub_pos.2 R.hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he))))
    R.ht1 R.hg R.hhk R.hL (belowP N hN hOB ha2 hb0 L H R.toP0) (Or.inr ⟨R.hne, hF0_of H R.h1 R.hhk R.hq.le⟩)

/-- `RegionPlanar` in the letters of the normal form. -/
def RegionPlanarN (N : NF29 x) : Prop := RegionPlanar (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionPlanar_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) : ¬ RegionPlanarN N :=
  fun R => planar_false N hN hOB ha2 hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N ha2 hb0) R


end geom

/-- The open statement `MoveRegion.StageGOpen29Q34` with one more hypothesis, the shape is not in `RegionPlanarN`. -/
def StageGOpen29Q35 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ RegionPlanarN N → False

theorem stageGOpen29Q34_of_Q35 (hQ : StageGOpen29Q35) : MoveRegion.StageGOpen29Q34 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR
    (regionPlanar_false N hI hD.hOB hD.ha2 hD.hb0)

end Minimality.H29.PlanarRegion
