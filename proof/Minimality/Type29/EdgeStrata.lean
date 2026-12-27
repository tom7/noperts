module

public import Minimality.Type29.EdgeTies

@[expose] public section

/-!
# Type 29: every edge-tie stratum is closed

One view closes the strata of all seven edge cells, for a reason that does not depend on the type.  On
`Stratum x u v p q m` the vertices `p, q, m` have equal depth along `x u - x v`, strictly between `u` and `v`.  Take the
normal `w` of the plane `u v m`.  The cone of metrics puts the projections of `p` and `q` strictly inside the triangle
`u v m` (`half_view`), on opposite sides of the plane.  So (`normal_view`) `p` and `q` are not on the rim, every facet at `p`
faces `w` and every facet at `q` faces away.  The rim consists of `u v m` (equal depth) and at most the two other
vertices; if `u, v, m` are consecutive, one tilt makes it unimodal (`exists_uni_tilt`).
* `E24, E02a, E01, E03a, E15a`: this is the whole proof.
* `E24a2`: rim `2 4 6 5 0`, `m = 5` is between the two others, which are on opposite sides of the plane by `V < 0`.
* `E15a2`: the order of `2, 4` on the rim varies; if the edge `24` is normal to the plane `153`, a second view
  (`e15a2_view`) is needed (`e15a2_tie`).
`OB6` is not used.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.SVC Minimality.SVCC Minimality.LexCell Minimality.H29
open Minimality.H29.StageG Minimality.EdgeTie

namespace Minimality.EdgeStrata

theorem key_third {y z b e d : ℝ³} (h : lexKey y b e d ≤ lexKey z b e d) (h0 : ⟪y, b⟫ = ⟪z, b⟫)
    (h1 : ⟪y, e⟫ = ⟪z, e⟫) : ⟪y, d⟫ ≤ ⟪z, d⟫ := by
  unfold lexKey at h
  rw [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨-, h | h⟩
  · exact absurd h (by rw [h0]; exact lt_irrefl _)
  · exact absurd h (by rw [h1]; exact lt_irrefl _)
  · exact h.2

/-! ### The view normal to the plane `u v m` (any facet family) -/

section General

variable {m' n : ℕ} {S : Fin m' → Finset (Fin n)} {x : Fin n → ℝ³}

/-- On the stratum, the projection of `p` to the plane `u v m` is strictly inside the triangle `u v m`. -/
theorem half_view (F : S0xFac m' S x) {u v p m : Fin n} (t : Fin m')
    (ht : u ∈ S t ∧ v ∈ S t ∧ p ∉ S t) (hpm : x p ≠ x m)
    (h0 : ⟪x p - x m, x u - x v⟫ = 0) (h1 : ⟪x p - x m, x p - x v⟫ ≤ 0)
    (hu : 0 < ⟪x u - x m, x u - x v⟫) (hv : ⟪x v - x m, x u - x v⟫ < 0) :
    ∃ (a b r : ℝ) (w : ℝ³), 0 < a ∧ 0 < b ∧ 0 < r ∧ a + b + r = 1 ∧
      w = x p - (a • x u + b • x v + r • x m) ∧ ⟪x u - x m, w⟫ = 0 ∧ ⟪x v - x m, w⟫ = 0 := by
  obtain ⟨α, hα⟩ : ∃ α, α = ⟪x u - x m, x u - x v⟫ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = -⟪x v - x m, x u - x v⟫ := ⟨_, rfl⟩
  have hα0 : 0 < α := hα ▸ hu
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hL : 0 < α + β := by linarith
  have hLe : ⟪x u - x v, x u - x v⟫ = α + β := by
    have : x u - x v = (x u - x m) - (x v - x m) := by abel
    nth_rw 1 [this]; rw [inner_sub_left, hα, hβ]; ring
  -- the foot of `m` on the line `u v`
  obtain ⟨c, hc⟩ : ∃ c, c = β / (α + β) := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = α / (α + β) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ div_pos hβ0 hL
  have hc0' : 0 < c' := hc' ▸ div_pos hα0 hL
  have hcc : c + c' = 1 := by rw [hc, hc']; field_simp; ring
  have hcab : c * α = c' * β := by rw [hc, hc']; ring
  obtain ⟨P, hP⟩ : ∃ P, P = c • x u + c' • x v := ⟨_, rfl⟩
  have eu : x u - P = c' • (x u - x v) := by
    rw [hP, show c' = 1 - c by linarith]; module
  have ev : x v - P = (-c) • (x u - x v) := by
    rw [hP, show c' = 1 - c by linarith]; module
  have eP : P - x m = c • (x u - x m) + c' • (x v - x m) := by
    rw [hP, show c' = 1 - c by linarith]; module
  have hMf : ⟪x m - P, x u - x v⟫ = 0 := by
    rw [← neg_sub, inner_neg_left, eP, inner_add_left, real_inner_smul_left, real_inner_smul_left, ← hα,
      show ⟪x v - x m, x u - x v⟫ = -β by linarith]
    linarith
  obtain ⟨M, hM⟩ : ∃ M, M = x m - P := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = x p - P := ⟨_, rfl⟩
  rw [← hM] at hMf
  have hym : x p - x m = y - M := by rw [hy, hM]; abel
  have hyf : ⟪y, x u - x v⟫ = 0 := by
    rw [hym, inner_sub_left, hMf] at h0; linarith
  have hyM : ⟪y, y⟫ ≤ ⟪y, M⟫ := by
    have e : x p - x v = y + c • (x u - x v) := by
      rw [show x p - x v = (x p - P) - (x v - P) by abel, ev, hy]; module
    rw [hym, e, inner_add_right, real_inner_smul_right, inner_sub_left, inner_sub_left, hyf, hMf,
      real_inner_comm y M] at h1
    linarith
  have hy0 : y ≠ 0 := by
    intro h
    have e : x p - x v = c • (x u - x v) := by
      rw [show x p - x v = (x p - P) - (x v - P) by abel, ev, ← hy, h]; module
    have h2 := edge_neg F t ht.2.2 ht.2.1
    rw [e, real_inner_smul_right, edge_zero F t ht.1 ht.2.1] at h2
    linarith
  have hyy : 0 < ⟪y, y⟫ := real_inner_self_pos.2 hy0
  have hM0 : M ≠ 0 := by
    intro h; rw [h, inner_zero_right] at hyM; linarith
  have hMM : 0 < ⟪M, M⟫ := real_inner_self_pos.2 hM0
  have hlt : ⟪y, M⟫ < ⟪M, M⟫ := by
    have h3 : 0 < ⟪y - M, y - M⟫ := real_inner_self_pos.2 (by rw [← hym]; exact sub_ne_zero.2 hpm)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y M] at h3
    linarith
  obtain ⟨r, hr⟩ : ∃ r, r = ⟪y, M⟫ / ⟪M, M⟫ := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ div_pos (by linarith) hMM
  have hr1 : r < 1 := by rw [hr, div_lt_one hMM]; exact hlt
  have hrM : r * ⟪M, M⟫ = ⟪y, M⟫ := by rw [hr]; field_simp
  have hw : x p - (((1 - r) * c) • x u + ((1 - r) * c') • x v + r • x m) = y - r • M := by
    rw [hy, hM, hP]; module
  have hfw : ⟪x u - x v, y - r • M⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm, hyf, real_inner_comm, hMf]; ring
  have hMw : ⟪M, y - r • M⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, hrM, real_inner_comm]; ring
  refine ⟨(1 - r) * c, (1 - r) * c', r, y - r • M, mul_pos (by linarith) hc0, mul_pos (by linarith) hc0', hr0,
    by linear_combination (1 - r) * hcc, hw.symm, ?_, ?_⟩
  · rw [show x u - x m = (x u - P) - (x m - P) by abel, eu, ← hM, inner_sub_left, real_inner_smul_left, hfw, hMw]
    ring
  · rw [show x v - x m = (x v - P) - (x m - P) by abel, ev, ← hM, inner_sub_left, real_inner_smul_left, hfw, hMw]
    ring

/-- A point strictly above the triangle `u v m`: every facet at `p` faces `w`. -/
private theorem facet_up (F : S0xFac m' S x) {u v p m : Fin n} {a b r : ℝ} {w : ℝ³} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hs : a + b + r = 1) (hw : w = x p - (a • x u + b • x v + r • x m)) (t : Fin m')
    (hp : p ∈ S t) (h : ¬ (u ∈ S t ∧ v ∈ S t ∧ m ∈ S t)) : 0 < ⟪F.N t, w⟫ := by
  have e : w = a • (x p - x u) + b • (x p - x v) + r • (x p - x m) := by
    rw [hw, show r = 1 - a - b by linarith]; module
  have k : ∀ i, 0 ≤ ⟪F.N t, x p - x i⟫ := fun i => by
    rw [edge_inner, F.zero t p hp]; linarith [F.le t i]
  rw [e, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
  have k1 := mul_nonneg ha.le (k u)
  have k2 := mul_nonneg hb.le (k v)
  have k3 := mul_nonneg hr.le (k m)
  by_cases hu : u ∈ S t
  · by_cases hv : v ∈ S t
    · have := mul_pos hr (edge_pos F t hp (fun hm => h ⟨hu, hv, hm⟩)); linarith
    · have := mul_pos hb (edge_pos F t hp hv); linarith
  · have := mul_pos ha (edge_pos F t hp hu); linarith

/-- **The normal view.**  On the stratum, along the normal `w` of the plane `u v m`, oriented towards `p`, all
facets at `p` face `w`, all facets at `q` face away, and `u, v, m` have equal depth.  So `p` and `q` are not on the rim. -/
theorem normal_view (F : S0xFac m' S x) {u v p q m : Fin n} (t1 t2 : Fin m')
    (hS : u ∈ S t1 ∧ v ∈ S t1 ∧ p ∈ S t1 ∧ q ∉ S t1 ∧ u ∈ S t2 ∧ v ∈ S t2 ∧ q ∈ S t2 ∧ p ∉ S t2)
    (hm : m ∉ S t1) (hC : Circ5 x p q u m v) (h : Stratum x u v p q m) (hpm : x p ≠ x m) (hqm : x q ≠ x m) :
    ∃ w : ℝ³, ⟪x u, w⟫ = ⟪x m, w⟫ ∧ ⟪x v, w⟫ = ⟪x m, w⟫ ∧ ⟪x m, w⟫ < ⟪x p, w⟫ ∧ ⟪x q, w⟫ < ⟪x m, w⟫ ∧
      (∀ t, p ∈ S t → ¬ (u ∈ S t ∧ v ∈ S t ∧ m ∈ S t) → 0 < ⟪F.N t, w⟫) ∧
      (∀ t, q ∈ S t → ¬ (u ∈ S t ∧ v ∈ S t ∧ m ∈ S t) → ⟪F.N t, w⟫ < 0) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hS
  obtain ⟨e1, e2, c1, -, -, c4, hu, hv⟩ := h
  obtain ⟨a, b, r, w, ha, hb, hr, hs, hw, wu, wv⟩ := half_view F t2 ⟨a5, a6, a8⟩ hpm e1 c1 hu hv
  obtain ⟨a', b', r', w', ha', hb', hr', hs', hw', wu', wv'⟩ := half_view F t1 ⟨a1, a2, a4⟩ hqm e2 c4 hu hv
  obtain ⟨A, B, C, D, E, hA, hB, -, -, -, hABs, hAB⟩ := hC
  have up := fun t => facet_up F ha hb hr hs hw t
  have up' := fun t => facet_up F ha' hb' hr' hs' hw' t
  have hsum : A • w + B • w' = (C - A * a - B * a') • (x u - x m) + (E - A * b - B * b') • (x v - x m) := by
    rw [hw, hw', show r = 1 - a - b by linarith, show r' = 1 - a' - b' by linarith]
    have : A • x p + B • x q = C • x u + (A + B - C - E) • x m + E • x v := by
      rw [hAB]; congr 2; congr 1; linarith
    rw [← sub_eq_zero] at this ⊢
    rw [← this]; module
  have h0 : A • w + B • w' = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    nth_rw 1 [hsum]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, wu, wv, wu', wv']
    ring
  have hw0 : w ≠ 0 := by
    intro hh
    have := up t1 a3 (fun k => hm k.2.2)
    rw [hh, inner_zero_right] at this
    exact lt_irrefl _ this
  have hww : 0 < ⟪w, w⟫ := real_inner_self_pos.2 hw0
  have hp : 0 < ⟪x p - x m, w⟫ := by
    have e : x p - x m = w + a • (x u - x m) + b • (x v - x m) := by
      rw [hw, show r = 1 - a - b by linarith]; module
    rw [e, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, wu, wv]; linarith
  have hq : ⟪x q - x m, w⟫ < 0 := by
    have e : A • (x p - x m) + B • (x q - x m) = C • (x u - x m) + E • (x v - x m) := by
      have : A • x p + B • x q = C • x u + (A + B - C - E) • x m + E • x v := by
        rw [hAB]; congr 2; congr 1; linarith
      rw [← sub_eq_zero] at this ⊢
      rw [← this]; module
    have e' := congrArg (fun z => ⟪z, w⟫) e
    simp only [inner_add_left, real_inner_smul_left, wu, wv] at e'
    by_contra hh
    push Not at hh
    linarith only [e', mul_pos hA hp, mul_nonneg hB.le hh]
  rw [inner_sub_left] at wu wv hp hq
  refine ⟨w, by linarith, by linarith, by linarith, by linarith, up, fun t h1 h2 => ?_⟩
  have k := up' t h1 h2
  have e' := congrArg (fun z => ⟪F.N t, z⟫) h0
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at e'
  by_contra hh
  push Not at hh
  linarith only [e', mul_pos hB k, mul_nonneg hA.le hh]

/-! ### Unimodal rims -/

/-- No alternation in a cyclic quadruple of keys. -/
def Uni4 {K : Type*} [LE K] (a b c d : K) : Prop :=
  ¬ (a ≤ b ∧ a ≤ d ∧ c ≤ b ∧ c ≤ d) ∧ ¬ (b ≤ a ∧ b ≤ c ∧ d ≤ a ∧ d ≤ c)

/-- No alternation in a cyclic quintuple of keys. -/
def Uni5 {K : Type*} [LE K] (a b c d e : K) : Prop :=
  Uni4 a b c d ∧ Uni4 a b c e ∧ Uni4 a b d e ∧ Uni4 a c d e ∧ Uni4 b c d e

private theorem close4 (F : S0xFac m' S x) (hn : ¬ Gen.LexAny F) {c0 c1 c2 c3 : Fin n} {U Dn : Finset (Fin m')}
    {b e d : ℝ³} (h : Uni4 (lexKey (x c0) b e d) (lexKey (x c1) b e d) (lexKey (x c2) b e d) (lexKey (x c3) b e d))
    (hc : Function.Injective (![c0, c1, c2, c3] : ZMod 4 → Fin n))
    (hcyc : S0xCycUD (k := 4) S (![c0, c1, c2, c3] : ZMod 4 → Fin n) U Dn)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, b⟫ ⟪F.N t, e⟫ ⟪F.N t, d⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, e⟫) (-⟪F.N t, d⟫)) : False := by
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr, hq⟩ := exists_sep F hn (le_refl 4) hc hcyc b e d hU hD
  obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3 := by omega
  rcases hq with hq | hq
  · obtain ⟨k1, k2, k3, k4⟩ := key_of_not_clause hq
    exact h.2 ⟨k1, k2, k3, k4⟩
  · exact h.1 (key_of_not_clause hq)

private theorem close5 (F : S0xFac m' S x) (hn : ¬ Gen.LexAny F) {c0 c1 c2 c3 c4 : Fin n} {U Dn : Finset (Fin m')}
    {b e d : ℝ³} (h : Uni5 (lexKey (x c0) b e d) (lexKey (x c1) b e d) (lexKey (x c2) b e d)
      (lexKey (x c3) b e d) (lexKey (x c4) b e d))
    (hc : Function.Injective (![c0, c1, c2, c3, c4] : ZMod 5 → Fin n))
    (hcyc : S0xCycUD (k := 5) S (![c0, c1, c2, c3, c4] : ZMod 5 → Fin n) U Dn)
    (hU : ∀ t ∈ U, LexPos3 ⟪F.N t, b⟫ ⟪F.N t, e⟫ ⟪F.N t, d⟫)
    (hD : ∀ t ∈ Dn, LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, e⟫) (-⟪F.N t, d⟫)) : False := by
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr, hq⟩ := exists_sep F hn (by norm_num) hc hcyc b e d hU hD
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rcases hq with hq | hq
  · exact h1.2 (key_of_not_clause hq)
  · exact h1.1 (key_of_not_clause hq)
  · exact h2.2 (key_of_not_clause hq)
  · exact h2.1 (key_of_not_clause hq)
  · exact h3.2 (key_of_not_clause hq)
  · exact h3.1 (key_of_not_clause hq)
  · exact h4.2 (key_of_not_clause hq)
  · exact h4.1 (key_of_not_clause hq)
  · exact h5.2 (key_of_not_clause hq)
  · exact h5.1 (key_of_not_clause hq)

/-! ### Choice of the tilt -/

private theorem not_key {y z b e d : ℝ³} (h : ⟪z, b⟫ < ⟪y, b⟫) : ¬ lexKey y b e d ≤ lexKey z b e d :=
  fun hk => absurd (key_base hk) (not_le.2 h)

private theorem not_key' {y z b e d : ℝ³} (h0 : ⟪y, b⟫ = ⟪z, b⟫) (h : ⟪z, e⟫ < ⟪y, e⟫) :
    ¬ lexKey y b e d ≤ lexKey z b e d :=
  fun hk => absurd (key_tilt hk h0) (not_le.2 h)

/-- A direction along which `m` is above `v`, `v` above `u`. -/
private theorem exists_mono (F : S0xFac m' S x) {u v m : Fin n} (t : Fin m') (ht : u ∈ S t ∧ v ∈ S t ∧ m ∉ S t)
    (huv : x u ≠ x v) : ∃ e : ℝ³, ⟪x u, e⟫ < ⟪x v, e⟫ ∧ ⟪x v, e⟫ < ⟪x m, e⟫ := by
  have hs := edge_pos F t ht.2.1 ht.2.2
  have hs' : ⟪F.N t, x m - x v⟫ = -⟪F.N t, x v - x m⟫ := by rw [← inner_neg_right, neg_sub]
  obtain ⟨δ, hδ, hδs⟩ := exists_pos_mul_lt hs (⟪x m - x v, x u - x v⟫)
  have hf : 0 < ⟪x u - x v, x u - x v⟫ := real_inner_self_pos.2 (sub_ne_zero.2 huv)
  have h0 := edge_zero F t ht.1 ht.2.1
  refine ⟨-F.N t - δ • (x u - x v), ?_, ?_⟩
  · have : ⟪x u - x v, -F.N t - δ • (x u - x v)⟫ < 0 := by
      rw [inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_comm, h0]
      linarith only [mul_pos hδ hf]
    rw [inner_sub_left] at this; linarith
  · have : 0 < ⟪x m - x v, -F.N t - δ • (x u - x v)⟫ := by
      rw [inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_comm, hs']
      linarith
    rw [inner_sub_left] at this; linarith

/-- **The tilt.**  `u, v, m` have equal depth along `w`, `a` and `b` do not both have this depth.  There is a tilt `e` that
makes the cyclic sequence `u v m a b` unimodal, whatever the second tilt is. -/
theorem exists_uni_tilt (F : S0xFac m' S x) {u v m a b : Fin n} {w : ℝ³} (t1 t2 : Fin m') (huv : x u ≠ x v)
    (h1 : u ∈ S t1 ∧ v ∈ S t1 ∧ m ∉ S t1 ∧ a ∉ S t1 ∧ b ∉ S t1) (h2 : v ∈ S t2 ∧ m ∈ S t2 ∧ u ∉ S t2 ∧ a ∉ S t2)
    (wu : ⟪x u, w⟫ = ⟪x m, w⟫) (wv : ⟪x v, w⟫ = ⟪x m, w⟫) (hab : ¬ (⟪x a, w⟫ = ⟪x m, w⟫ ∧ ⟪x b, w⟫ = ⟪x m, w⟫)) :
    ∃ e : ℝ³, ∀ d : ℝ³, Uni5 (lexKey (x u) w e d) (lexKey (x v) w e d) (lexKey (x m) w e d)
      (lexKey (x a) w e d) (lexKey (x b) w e d) := by
  have z1 := edge_zero F t1 h1.1 h1.2.1
  have p1 := edge_pos F t1 h1.2.1 h1.2.2.1
  have p2 := edge_pos F t1 h1.2.1 h1.2.2.2.1
  have p3 := edge_pos F t1 h1.2.1 h1.2.2.2.2
  have z2 := edge_zero F t2 h2.1 h2.2.1
  have p4 := edge_pos F t2 h2.1 h2.2.2.1
  have p5 := edge_pos F t2 h2.1 h2.2.2.2
  rw [inner_sub_right] at z1 p1 p2 p3 z2 p4 p5
  have neg : ∀ i t, ⟪x i, -F.N t⟫ = -⟪F.N t, x i⟫ := fun i t => by rw [inner_neg_right, real_inner_comm]
  have pos : ∀ i t, ⟪x i, F.N t⟫ = ⟪F.N t, x i⟫ := fun i t => real_inner_comm _ _
  obtain ⟨e0, k1, k2⟩ := exists_mono F t1 ⟨h1.1, h1.2.1, h1.2.2.1⟩ huv
  have k1' : ⟪x v, -e0⟫ < ⟪x u, -e0⟫ := by rw [inner_neg_right, inner_neg_right]; linarith
  have k2' : ⟪x m, -e0⟫ < ⟪x v, -e0⟫ := by rw [inner_neg_right, inner_neg_right]; linarith
  have H : ∀ (i j : Fin n) (e : ℝ³), (⟪x j, w⟫ < ⟪x i, w⟫ ∨ (⟪x i, w⟫ = ⟪x j, w⟫ ∧ ⟪x j, e⟫ < ⟪x i, e⟫)) →
      ∀ d, (lexKey (x i) w e d ≤ lexKey (x j) w e d) = False := fun i j e h d =>
    eq_false (h.elim not_key fun h => not_key' h.1 h.2)
  rcases lt_trichotomy ⟪x a, w⟫ ⟪x m, w⟫ with ha | ha | ha
  · rcases lt_or_ge ⟪x m, w⟫ ⟪x b, w⟫ with hb | hb
    · refine ⟨-e0, fun d => ?_⟩
      simp only [Uni5, Uni4, H u v (-e0) (Or.inr ⟨by linarith, k1'⟩), H v m (-e0) (Or.inr ⟨by linarith, k2'⟩),
        H m a (-e0) (Or.inl ha), H u a (-e0) (Or.inl (by linarith)), H v a (-e0) (Or.inl (by linarith)),
        H b u (-e0) (Or.inl (by linarith)), H b v (-e0) (Or.inl (by linarith)), H b m (-e0) (Or.inl (by linarith)),
        H u m (-e0) (Or.inr ⟨by linarith, k2'.trans k1'⟩), H b a (-e0) (Or.inl (by linarith)),
        false_and, and_false, not_false_eq_true, and_self]
    · refine ⟨F.N t1, fun d => ?_⟩
      have kb : ∀ i, ⟪x i, w⟫ = ⟪x m, w⟫ → ⟪x b, F.N t1⟫ < ⟪x i, F.N t1⟫ →
          ⟪x b, w⟫ < ⟪x i, w⟫ ∨ (⟪x i, w⟫ = ⟪x b, w⟫ ∧ ⟪x b, F.N t1⟫ < ⟪x i, F.N t1⟫) := fun i h h' => by
        rcases lt_or_eq_of_le hb with h3 | h3
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨by linarith, h'⟩
      simp only [Uni5, Uni4, H v m (F.N t1) (Or.inr ⟨by linarith, by rw [pos, pos]; linarith⟩),
        H u m (F.N t1) (Or.inr ⟨by linarith, by rw [pos, pos]; linarith⟩),
        H m a (F.N t1) (Or.inl ha), H u a (F.N t1) (Or.inl (by linarith)), H v a (F.N t1) (Or.inl (by linarith)),
        H u b (F.N t1) (kb u wu (by rw [pos, pos]; linarith)), H v b (F.N t1) (kb v wv (by rw [pos, pos]; linarith)),
        false_and, and_false, not_false_eq_true, and_self]
  · rcases lt_trichotomy ⟪x b, w⟫ ⟪x m, w⟫ with hb | hb | hb
    · refine ⟨F.N t2, fun d => ?_⟩
      simp only [Uni5, Uni4, H v u (F.N t2) (Or.inr ⟨by linarith, by rw [pos, pos]; linarith⟩),
        H m u (F.N t2) (Or.inr ⟨by linarith, by rw [pos, pos]; linarith⟩),
        H m a (F.N t2) (Or.inr ⟨by linarith, by rw [pos, pos]; linarith⟩),
        H v a (F.N t2) (Or.inr ⟨by linarith, by rw [pos, pos]; linarith⟩),
        H u b (F.N t2) (Or.inl (by linarith)), H v b (F.N t2) (Or.inl (by linarith)), H m b (F.N t2) (Or.inl (by linarith)),
        H a b (F.N t2) (Or.inl (by linarith)), false_and, and_false, not_false_eq_true, and_self]
    · exact absurd ⟨ha, hb⟩ hab
    · refine ⟨-F.N t2, fun d => ?_⟩
      simp only [Uni5, Uni4, H u v (-F.N t2) (Or.inr ⟨by linarith, by rw [neg, neg]; linarith⟩),
        H u m (-F.N t2) (Or.inr ⟨by linarith, by rw [neg, neg]; linarith⟩),
        H a m (-F.N t2) (Or.inr ⟨by linarith, by rw [neg, neg]; linarith⟩),
        H a v (-F.N t2) (Or.inr ⟨by linarith, by rw [neg, neg]; linarith⟩),
        H b u (-F.N t2) (Or.inl (by linarith)), H b v (-F.N t2) (Or.inl (by linarith)), H b m (-F.N t2) (Or.inl (by linarith)),
        H b a (-F.N t2) (Or.inl (by linarith)), false_and, and_false, not_false_eq_true, and_self]
  · rcases lt_or_ge ⟪x b, w⟫ ⟪x m, w⟫ with hb | hb
    · refine ⟨e0, fun d => ?_⟩
      simp only [Uni5, Uni4, H v u (e0) (Or.inr ⟨by linarith, k1⟩), H m v (e0) (Or.inr ⟨by linarith, k2⟩),
        H a m (e0) (Or.inl ha), H a u (e0) (Or.inl (by linarith)), H a v (e0) (Or.inl (by linarith)),
        H u b (e0) (Or.inl (by linarith)), H v b (e0) (Or.inl (by linarith)), H m b (e0) (Or.inl (by linarith)),
        H m u (e0) (Or.inr ⟨by linarith, k1.trans k2⟩), H a b (e0) (Or.inl (by linarith)),
        false_and, and_false, not_false_eq_true, and_self]
    · refine ⟨-F.N t1, fun d => ?_⟩
      have kb : ∀ i, ⟪x i, w⟫ = ⟪x m, w⟫ → ⟪x i, -F.N t1⟫ < ⟪x b, -F.N t1⟫ →
          ⟪x i, w⟫ < ⟪x b, w⟫ ∨ (⟪x b, w⟫ = ⟪x i, w⟫ ∧ ⟪x i, -F.N t1⟫ < ⟪x b, -F.N t1⟫) := fun i h h' => by
        rcases lt_or_eq_of_le hb with h3 | h3
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨by linarith, h'⟩
      simp only [Uni5, Uni4, H m v (-F.N t1) (Or.inr ⟨by linarith, by rw [neg, neg]; linarith⟩),
        H m u (-F.N t1) (Or.inr ⟨by linarith, by rw [neg, neg]; linarith⟩),
        H a m (-F.N t1) (Or.inl ha), H a u (-F.N t1) (Or.inl (by linarith)), H a v (-F.N t1) (Or.inl (by linarith)),
        H b u (-F.N t1) (kb u wu (by rw [neg, neg]; linarith)), H b v (-F.N t1) (kb v wv (by rw [neg, neg]; linarith)),
        false_and, and_false, not_false_eq_true, and_self]

private theorem lexPos3_or_not {N w e d : ℝ³} (h : ⟪N, d⟫ ≠ 0) : LexPos3 ⟪N, w⟫ ⟪N, e⟫ ⟪N, d⟫ ∨
    LexPos3 (-⟪N, w⟫) (-⟪N, e⟫) (-⟪N, d⟫) := by
  unfold LexPos3
  simp only [neg_pos, neg_eq_zero]
  rcases lt_trichotomy ⟪N, w⟫ 0 with h1 | h1 | h1
  · exact Or.inr (Or.inl h1)
  · rcases lt_trichotomy ⟪N, e⟫ 0 with h2 | h2 | h2
    · exact Or.inr (Or.inr ⟨h1, Or.inl h2⟩)
    · rcases lt_or_gt_of_ne h with h3 | h3
      · exact Or.inr (Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩)
      · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, h3⟩⟩)
    · exact Or.inl (Or.inr ⟨h1, Or.inl h2⟩)
  · exact Or.inl (Or.inl h1)

end General

/-! ### The type-29 cells -/

variable {x : Fin 7 → ℝ³}

/-- Depths of the coplanar vertices `1 4 6 5`. -/
private theorem depth_six (N : NF29 x) (w : ℝ³) :
    ⟪x 6, w⟫ - ⟪x 1, w⟫ = N.s * (⟪x 4, w⟫ - ⟪x 1, w⟫) + N.t * (⟪x 5, w⟫ - ⟪x 1, w⟫) := by
  have r : x 6 - x 1 = N.s • (x 4 - x 1) + N.t • (x 5 - x 1) := by
    rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
  have := congrArg (fun z => ⟪z, w⟫) r
  simpa only [inner_add_left, inner_sub_left, real_inner_smul_left] using this

/-- Facings at the normal view: from a facet of `p` (`hp`), of `q` (`hq`), or in context. -/
local macro "nface" hp:ident hq:ident : tactic =>
  `(tactic| (intro t ht; fin_cases t <;> first
    | exact absurd ht (by decide)
    | exact Or.inl ($hp _ (by decide) (by decide))
    | exact Or.inl (neg_pos.2 ($hq _ (by decide) (by decide)))
    | assumption))

/-- **Stratum E24 is closed.** -/
private theorem e24_closed (N : NF29 x) (hb0 : 0 < N.b0) (h : Stratum x 2 4 1 3 0) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  obtain ⟨w, wu, wv, wp, -, hp, hq⟩ := normal_view (s0x_fac29 N.facets) 4 6 (by decide) (by decide)
    (circ_13_204 N hb0) h (N.inj.ne (by decide)) (N.inj.ne (by decide))
  obtain ⟨e, he⟩ := exists_uni_tilt (s0x_fac29 N.facets) (u := 4) (v := 2) (m := 0) (a := 5) (b := 6) (w := w) 4 0
    (N.inj.ne (by decide)) (by decide) (by decide) wv wu (fun hh => by
      have := depth_six N w
      rw [hh.1, hh.2, wv] at this
      linarith only [this, mul_pos (sub_pos.2 wp) (sub_pos.2 N.hst)])
  exact close5 (s0x_fac29 N.facets) hn (he 0) (by decide) (U := {0, 1, 4, 5}) (Dn := {2, 3, 6, 7, 8})
    (by unfold S0xCycUD; decide) (by nface hp hq) (by nface hp hq)

/-- **Stratum E02a is closed.** -/
private theorem e02a_closed (N : NF29 x) (hb0 : 0 < N.b0) (h : Stratum x 0 2 1 3 4) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  obtain ⟨w, wu, wv, wp, -, hp, hq⟩ := normal_view (s0x_fac29 N.facets) 0 2 (by decide) (by decide)
    (circ_13_042 N hb0) h (N.inj.ne (by decide)) (N.inj.ne (by decide))
  obtain ⟨e, he⟩ := exists_uni_tilt (s0x_fac29 N.facets) (u := 0) (v := 2) (m := 4) (a := 6) (b := 5) (w := w) 0 4
    (N.inj.ne (by decide)) (by decide) (by decide) wu wv (fun hh => by
      have := depth_six N w
      rw [hh.1, hh.2] at this
      linarith only [this, mul_pos (sub_pos.2 wp) (sub_pos.2 N.hst)])
  exact close5 (s0x_fac29 N.facets) hn (he 0) (by decide) (U := {0, 1, 4, 5}) (Dn := {2, 3, 6, 7, 8})
    (by unfold S0xCycUD; decide) (by nface hp hq) (by nface hp hq)

/-- **Stratum E01 is closed.** -/
private theorem e01_closed (N : NF29 x) (ha2 : N.a2 < 0) (h : Stratum x 0 1 2 5 3) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  obtain ⟨w, wu, wv, -, wq, hp, hq⟩ := normal_view (s0x_fac29 N.facets) 0 1 (by decide) (by decide)
    (circ_25_031 N ha2) h (N.inj.ne (by decide)) (N.inj.ne (by decide))
  obtain ⟨e, he⟩ := exists_uni_tilt (s0x_fac29 N.facets) (u := 1) (v := 0) (m := 3) (a := 6) (b := 4) (w := w) 0 2
    (N.inj.ne (by decide)) (by decide) (by decide) wv wu (fun hh => by
      have := depth_six N w
      rw [hh.1, hh.2, wv] at this
      linarith only [this, mul_pos (sub_pos.2 wq) N.ht])
  have he := he (x 0 - x 3)
  rcases lexPos3_or_not (N := (s0x_fac29 N.facets).N 7) (w := w) (e := e) (edge_neg _ 7 (by decide) (by decide) :
    ⟪(s0x_fac29 N.facets).N 7, x 0 - x 3⟫ < 0).ne with l7 | l7
  · exact close5 (s0x_fac29 N.facets) hn he (by decide) (U := {0, 2, 4, 6, 7}) (Dn := {1, 3, 5, 8})
      (by unfold S0xCycUD; decide) (by nface hp hq) (by nface hp hq)
  · exact close4 (s0x_fac29 N.facets) hn he.2.1 (by decide) (U := {0, 2, 4, 6}) (Dn := {1, 3, 5, 7, 8})
      (by unfold S0xCycUD; decide) (by nface hp hq) (by nface hp hq)

/-- **Stratum E03a is closed** (no bound on `h0`). -/
private theorem e03a_closed (N : NF29 x) (ha2 : N.a2 < 0) (h : Stratum x 0 3 2 5 1) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  obtain ⟨w, wu, wv, -, wq, hp, hq⟩ := normal_view (s0x_fac29 N.facets) 2 3 (by decide) (by decide)
    (circ_25_013 N ha2) h (N.inj.ne (by decide)) (N.inj.ne (by decide))
  obtain ⟨e, he⟩ := exists_uni_tilt (s0x_fac29 N.facets) (u := 3) (v := 0) (m := 1) (a := 4) (b := 6) (w := w) 2 0
    (N.inj.ne (by decide)) (by decide) (by decide) wv wu (fun hh => by
      have := depth_six N w
      rw [hh.1, hh.2] at this
      linarith only [this, mul_pos (sub_pos.2 wq) N.ht])
  have he := he (x 0 - x 3)
  rcases lexPos3_or_not (N := (s0x_fac29 N.facets).N 7) (w := w) (e := e) (edge_neg _ 7 (by decide) (by decide) :
    ⟪(s0x_fac29 N.facets).N 7, x 0 - x 3⟫ < 0).ne with l7 | l7
  · exact close5 (s0x_fac29 N.facets) hn he (by decide) (U := {0, 2, 4, 6, 7}) (Dn := {1, 3, 5, 8})
      (by unfold S0xCycUD; decide) (by nface hp hq) (by nface hp hq)
  · exact close4 (s0x_fac29 N.facets) hn he.1 (by decide) (U := {0, 2, 4, 6}) (Dn := {1, 3, 5, 7, 8})
      (by unfold S0xCycUD; decide) (by nface hp hq) (by nface hp hq)

/-- **Stratum E15a is closed.** -/
private theorem e15a_closed (N : NF29 x) (hV : N.V < 0) (h : Stratum x 5 1 0 4 2) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  obtain ⟨w, wu, wv, -, wq, hp, hq⟩ := normal_view (s0x_fac29 N.facets) 1 5 (by decide) (by decide)
    (circ_04_521 N hV) h (N.inj.ne (by decide)) (N.inj.ne (by decide))
  obtain ⟨e, he⟩ := exists_uni_tilt (s0x_fac29 N.facets) (u := 5) (v := 1) (m := 2) (a := 3) (b := 6) (w := w) 1 0
    (N.inj.ne (by decide)) (by decide) (by decide) wu wv (fun hh => by
      have := depth_six N w
      rw [hh.2, wu, wv] at this
      linarith only [this, mul_pos (sub_pos.2 wq) N.hs])
  have he := he (x 0 - x 3)
  rcases lexPos3_or_not (N := (s0x_fac29 N.facets).N 8) (w := w) (e := e) (edge_neg _ 8 (by decide) (by decide) :
    ⟪(s0x_fac29 N.facets).N 8, x 0 - x 3⟫ < 0).ne with l8 | l8
  · exact close5 (s0x_fac29 N.facets) hn he (by decide) (U := {0, 1, 2, 3, 8}) (Dn := {4, 5, 6, 7})
      (by unfold S0xCycUD; decide) (by nface hp hq) (by nface hp hq)
  · exact close4 (s0x_fac29 N.facets) hn he.1 (by decide) (U := {0, 1, 2, 3}) (Dn := {4, 5, 6, 7, 8})
      (by unfold S0xCycUD; decide) (by nface hp hq) (by nface hp hq)

/-- The depth of `2` along a direction in which `1, 5, 3` are tied. -/
private theorem depth_two (N : NF29 x) {w : ℝ³} (h5 : ⟪x 5, w⟫ = ⟪x 3, w⟫) (h1 : ⟪x 1, w⟫ = ⟪x 3, w⟫) :
    ⟪x 2, w⟫ - ⟪x 3, w⟫ = N.a2 * (⟪x 4, w⟫ - ⟪x 3, w⟫) := by
  have r : x 2 - x 1 = N.a2 • (x 4 - x 1) + N.b2 • (x 5 - x 1) + N.h2 • (x 3 - x 1) := by
    rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have := congrArg (fun z => ⟪z, w⟫) r
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at this
  rw [h5, h1] at this
  linear_combination this

/-- A view in the planes of the facets `124` and `234` is parallel to the edge `24`. -/
private theorem par24 (N : NF29 x) {w : ℝ³} (hw : w ≠ 0) (h4 : ⟪(s0x_fac29 N.facets).N 4, w⟫ = 0)
    (h6 : ⟪(s0x_fac29 N.facets).N 6, w⟫ = 0) {z : ℝ³} (hz : ⟪z, w⟫ = 0) : ⟪x 2 - x 4, z⟫ = 0 := by
  have hD : det3 (x 2 - x 4) (x 1 - x 4) (x 3 - x 4) ≠ 0 := by
    have e : det3 (x 2 - x 4) (x 1 - x 4) (x 3 - x 4) = -N.b2 * det3 N.E₁ N.E₂ N.E₃ := by
      rw [N.x1, N.x2, N.x3, N.x4]; simp only [nfP_sub, det3_nfV, det3c]; ring
    rw [e]; exact mul_ne_zero (neg_ne_zero.2 N.hb2.ne) N.hD
  have hc := Minimality.det3_cramer (x 2 - x 4) (x 1 - x 4) (x 3 - x 4) w
  have k4 := congrArg (fun y => ⟪(s0x_fac29 N.facets).N 4, y⟫) hc
  have k6 := congrArg (fun y => ⟪(s0x_fac29 N.facets).N 6, y⟫) hc
  have a1 := edge_zero (s0x_fac29 N.facets) 4 (i := 2) (j := 4) (by decide) (by decide)
  have a2 := edge_zero (s0x_fac29 N.facets) 4 (i := 1) (j := 4) (by decide) (by decide)
  have a3 := edge_neg (s0x_fac29 N.facets) 4 (i := 3) (j := 4) (by decide) (by decide)
  have b1 := edge_zero (s0x_fac29 N.facets) 6 (i := 2) (j := 4) (by decide) (by decide)
  have b2 := edge_zero (s0x_fac29 N.facets) 6 (i := 3) (j := 4) (by decide) (by decide)
  have b3 := edge_neg (s0x_fac29 N.facets) 6 (i := 1) (j := 4) (by decide) (by decide)
  simp only [inner_add_right, inner_sub_right (𝕜 := ℝ) _ (_ • _), real_inner_smul_right, h4, h6, a1, a2, b1, b2,
    mul_zero, zero_add, add_zero, zero_sub, sub_self, neg_eq_zero] at k4 k6
  have k4 := (mul_eq_zero.1 k4).resolve_right a3.ne
  have k6 := (mul_eq_zero.1 k6).resolve_right b3.ne
  rw [k4, k6, zero_smul, zero_smul, sub_zero, add_zero] at hc
  have hz' := congrArg (fun y => ⟪z, y⟫) hc
  simp only [real_inner_smul_right, hz, mul_zero] at hz'
  rcases mul_eq_zero.1 hz' with h | h
  · rw [h, zero_smul] at hc
    exact absurd (smul_eq_zero.1 hc.symm) (not_or.2 ⟨hD, hw⟩)
  · rw [real_inner_comm]; exact h

/-- **The second view** for `E15a2`, when the edge `24` is normal to the plane `153`: `M` is the direction from the foot of
`3` on the line `15` to `3` (scaled). -/
private theorem e15a2_view (N : NF29 x) (ha2 : N.a2 < 0) (hV : N.V < 0) (hs1 : 1 < N.s)
    (z1 : ⟪x 2 - x 4, x 1 - x 5⟫ = 0) (z2 : ⟪x 2 - x 4, x 5 - x 3⟫ = 0)
    (hα : 0 < ⟪x 1 - x 3, x 1 - x 5⟫) (hβ : ⟪x 5 - x 3, x 1 - x 5⟫ < 0) :
    ∃ M : ℝ³,
      (∀ t, (3 : Fin 7) ∈ s0x_S29 t → (1 : Fin 7) ∉ s0x_S29 t → 0 < ⟪(s0x_fac29 N.facets).N t, M⟫) ∧
      (∀ t, (3 : Fin 7) ∉ s0x_S29 t → (1 : Fin 7) ∈ s0x_S29 t → (5 : Fin 7) ∈ s0x_S29 t →
        ⟪(s0x_fac29 N.facets).N t, M⟫ < 0) ∧
      (⟪x 4 - x 1, x 1 - x 5⟫ < 0 → 0 < ⟪(s0x_fac29 N.facets).N 4, M⟫) ∧
      (0 ≤ ⟪x 4 - x 1, x 1 - x 5⟫ →
        ⟪(s0x_fac29 N.facets).N 4, M⟫ ≤ 0 ∧ ⟪(s0x_fac29 N.facets).N 0, M⟫ < 0) ∧
      ⟪x 5, M⟫ = ⟪x 1, M⟫ ∧ ⟪x 2, M⟫ = ⟪x 4, M⟫ ∧ ⟪x 1, M⟫ < ⟪x 4, M⟫ ∧ ⟪x 0, M⟫ < ⟪x 4, M⟫ ∧
      ⟪x 4, M⟫ < ⟪x 6, M⟫ := by
  obtain ⟨α, eα⟩ : ∃ α, α = ⟪x 1 - x 3, x 1 - x 5⟫ := ⟨_, rfl⟩
  obtain ⟨β, eβ⟩ : ∃ β, β = -⟪x 5 - x 3, x 1 - x 5⟫ := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ z, z = ⟪x 4 - x 1, x 1 - x 5⟫ := ⟨_, rfl⟩
  have hα0 : 0 < α := eα ▸ hα
  have hβ0 : 0 < β := by rw [eβ]; linarith
  have hL : 0 < α + β := by linarith
  have hLf : ⟪x 1 - x 5, x 1 - x 5⟫ = α + β := by
    have : x 1 - x 5 = (x 1 - x 3) - (x 5 - x 3) := by abel
    nth_rw 1 [this]; rw [inner_sub_left, eα, eβ]; ring
  obtain ⟨M, eM'⟩ : ∃ M, M = β • (x 3 - x 1) + α • (x 3 - x 5) := ⟨_, rfl⟩
  have hMf : ⟪M, x 1 - x 5⟫ = 0 := by
    rw [eM', inner_add_left, real_inner_smul_left, real_inner_smul_left, ← neg_sub (x 1) (x 3),
      ← neg_sub (x 5) (x 3), inner_neg_left, inner_neg_left, ← eα, show ⟪x 5 - x 3, x 1 - x 5⟫ = -β by linarith]
    ring
  have ha : 0 < 1 - N.a2 := by linarith
  have e3 : (α + β) • (x 3 - x 1) = M - α • (x 1 - x 5) := by rw [eM']; module
  have e24 : (1 - N.a2) • (x 4 - x 1) = N.h2 • (x 3 - x 1) - N.b2 • (x 1 - x 5) - (x 2 - x 4) := by
    rw [N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have key0 : (1 - N.a2) * z = -(N.h2 * α) - N.b2 * (α + β) := by
    have k := congrArg (fun y => ⟪y, x 1 - x 5⟫) e24
    simp only [inner_sub_left _ (x 2 - x 4), inner_sub_left (N.h2 • _), real_inner_smul_left, z1, hLf, ← ez] at k
    rw [← neg_sub (x 1) (x 3), inner_neg_left, ← eα] at k
    linear_combination k
  have star : ((1 - N.a2) * (α + β)) • (x 4 - x 1) =
      N.h2 • M + ((1 - N.a2) * z) • (x 1 - x 5) - (α + β) • (x 2 - x 4) := by
    have : M = (α + β) • (x 3 - x 1) + α • (x 1 - x 5) := by rw [e3]; module
    rw [key0, this, show ((1 - N.a2) * (α + β)) • (x 4 - x 1) = (α + β) • ((1 - N.a2) • (x 4 - x 1)) by module, e24]
    module
  -- facings at `M`
  have up3 : ∀ t, (3 : Fin 7) ∈ s0x_S29 t → (1 : Fin 7) ∉ s0x_S29 t → 0 < ⟪(s0x_fac29 N.facets).N t, M⟫ := by
    intro t ht1 ht2
    have k1 := edge_pos (s0x_fac29 N.facets) t ht1 ht2
    have k2 : 0 ≤ ⟪(s0x_fac29 N.facets).N t, x 3 - x 5⟫ := by
      rw [edge_inner, (s0x_fac29 N.facets).zero t 3 ht1]; linarith [(s0x_fac29 N.facets).le t 5]
    rw [eM', inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith [mul_pos hβ0 k1, mul_nonneg hα0.le k2]
  have dn15 : ∀ t, (3 : Fin 7) ∉ s0x_S29 t → (1 : Fin 7) ∈ s0x_S29 t → (5 : Fin 7) ∈ s0x_S29 t →
      ⟪(s0x_fac29 N.facets).N t, M⟫ < 0 := by
    intro t ht1 ht2 ht3
    rw [eM', inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith [mul_neg_of_pos_of_neg hβ0 (edge_neg (s0x_fac29 N.facets) t ht1 ht2),
      mul_neg_of_pos_of_neg hα0 (edge_neg (s0x_fac29 N.facets) t ht1 ht3)]
  have f4 := edge_pos (s0x_fac29 N.facets) 4 (i := 1) (j := 5) (by decide) (by decide)
  have g4 : N.h2 * ⟪(s0x_fac29 N.facets).N 4, M⟫ =
      -((1 - N.a2) * z * ⟪(s0x_fac29 N.facets).N 4, x 1 - x 5⟫) := by
    have k := congrArg (fun y => ⟪(s0x_fac29 N.facets).N 4, y⟫) star
    simp only [inner_sub_right _ (_ + _), inner_add_right, real_inner_smul_right,
      edge_zero (s0x_fac29 N.facets) 4 (i := 4) (j := 1) (by decide) (by decide),
      edge_zero (s0x_fac29 N.facets) 4 (i := 2) (j := 4) (by decide) (by decide)] at k
    linear_combination -k
  have hM0 : M ≠ 0 := by
    intro h
    have := up3 6 (by decide) (by decide)
    rw [h, inner_zero_right] at this
    exact lt_irrefl _ this
  have hμ : 0 < ⟪M, M⟫ := real_inner_self_pos.2 hM0
  have m5 : ⟪x 5 - x 1, M⟫ = 0 := by rw [real_inner_comm, ← neg_sub, inner_neg_right, hMf, neg_zero]
  have m24 : ⟪x 2 - x 4, M⟫ = 0 := by
    rw [eM', show β • (x 3 - x 1) + α • (x 3 - x 5) = (-(α + β)) • (x 5 - x 3) + (-β) • (x 1 - x 5) by module,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, z1, z2]; ring
  have m3 : (α + β) * ⟪x 3 - x 1, M⟫ = ⟪M, M⟫ := by
    have k := congrArg (fun y => ⟪y, M⟫) e3
    simp only [inner_sub_left M, real_inner_smul_left] at k
    rw [real_inner_comm M (x 1 - x 5), hMf] at k; linarith
  have m3' : 0 < ⟪x 3 - x 1, M⟫ := by
    by_contra hh
    push Not at hh
    linarith [mul_nonneg hL.le (neg_nonneg.2 hh)]
  have m4 : (1 - N.a2) * ⟪x 4 - x 1, M⟫ = N.h2 * ⟪x 3 - x 1, M⟫ := by
    have k := congrArg (fun y => ⟪y, M⟫) e24
    simp only [inner_sub_left _ (x 2 - x 4), inner_sub_left (N.h2 • _), real_inner_smul_left, m24] at k
    rw [real_inner_comm M (x 1 - x 5), hMf] at k; linarith
  have m4' : 0 < ⟪x 4 - x 1, M⟫ := by
    have := mul_pos N.hh2 m3'
    by_contra hh
    push Not at hh
    linarith [mul_nonneg ha.le (neg_nonneg.2 hh)]
  have m6 : ⟪x 6 - x 1, M⟫ = N.s * ⟪x 4 - x 1, M⟫ := by
    have k := depth_six N M
    rw [inner_sub_left] at m5
    rw [inner_sub_left, inner_sub_left, k, m5]; ring
  have m6' : ⟪x 4 - x 1, M⟫ < ⟪x 6 - x 1, M⟫ := by rw [m6]; exact lt_mul_of_one_lt_left m4' hs1
  have m0 : ⟪x 0 - x 1, M⟫ = N.a0 * ⟪x 4 - x 1, M⟫ + N.h0 * ⟪x 3 - x 1, M⟫ := by
    have r : x 0 - x 1 = N.a0 • (x 4 - x 1) + N.b0 • (x 5 - x 1) + N.h0 • (x 3 - x 1) := by
      rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
    rw [r, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, m5]
    ring
  have m0' : ⟪x 0 - x 1, M⟫ < ⟪x 4 - x 1, M⟫ := by
    have hc : 0 < N.h2 * (1 - N.a0) - N.h0 * (1 - N.a2) := by
      have := hV; unfold NF29.V at this; linarith [N.hF4]
    have e : (1 - N.a2) * (⟪x 4 - x 1, M⟫ - ⟪x 0 - x 1, M⟫) =
        (N.h2 * (1 - N.a0) - N.h0 * (1 - N.a2)) * ⟪x 3 - x 1, M⟫ := by
      rw [m0]; linear_combination (1 - N.a0) * m4
    have := mul_pos hc m3'
    by_contra hh
    push Not at hh
    linarith [mul_nonneg ha.le (sub_nonneg.2 hh)]
  rw [inner_sub_left] at m5 m24
  rw [inner_sub_left, inner_sub_left] at m6' m0'
  rw [inner_sub_left] at m4'
  refine ⟨M, up3, dn15, ?_, ?_, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rw [← ez]
    intro hz
    have g4' : 0 < ⟪(s0x_fac29 N.facets).N 4, M⟫ := by
      have := mul_pos (mul_pos ha (neg_pos.2 hz)) f4
      by_contra hh
      push Not at hh
      linarith [mul_nonneg N.hh2.le (neg_nonneg.2 hh)]
    exact g4'
  · rw [← ez]
    intro hz
    have g0 : ⟪(s0x_fac29 N.facets).N 0, M⟫ < 0 := by
      have k := congrArg (fun y => ⟪(s0x_fac29 N.facets).N 0, y⟫) star
      have n1 := edge_neg (s0x_fac29 N.facets) 0 (i := 4) (j := 1) (by decide) (by decide)
      have n2 := edge_zero (s0x_fac29 N.facets) 0 (i := 2) (j := 1) (by decide) (by decide)
      have n3 := edge_pos (s0x_fac29 N.facets) 0 (i := 1) (j := 5) (by decide) (by decide)
      rw [show x 2 - x 4 = (x 2 - x 1) - (x 4 - x 1) by abel] at k
      simp only [inner_sub_right _ (_ + _), inner_sub_right _ (x 2 - x 1), inner_add_right, real_inner_smul_right, n2] at k
      have k1 := mul_pos (mul_pos (neg_pos.2 ha2) hL) (neg_pos.2 n1)
      have k2 := mul_nonneg (mul_nonneg ha.le hz) n3.le
      by_contra hh
      push Not at hh
      linarith [mul_nonneg N.hh2.le hh]
    have g4' : ⟪(s0x_fac29 N.facets).N 4, M⟫ ≤ 0 := by
      have := mul_nonneg (mul_nonneg ha.le hz) f4.le
      by_contra hh
      push Not at hh
      linarith [mul_pos N.hh2 hh]
    exact ⟨g4', g0⟩

/-- The edge `24` is normal to the plane `153`: two further views close the stratum, according to the sign of
`⟪x 4 - x 1, x 1 - x 5⟫`. -/
private theorem e15a2_tie (N : NF29 x) (ha2 : N.a2 < 0) (hV : N.V < 0) (hs1 : 1 < N.s)
    (z1 : ⟪x 2 - x 4, x 1 - x 5⟫ = 0) (z2 : ⟪x 2 - x 4, x 5 - x 3⟫ = 0)
    (hα : 0 < ⟪x 1 - x 3, x 1 - x 5⟫) (hβ : ⟪x 5 - x 3, x 1 - x 5⟫ < 0) {w : ℝ³}
    (wu : ⟪x 1, w⟫ = ⟪x 3, w⟫) (wv : ⟪x 5, w⟫ = ⟪x 3, w⟫) (y4 : ⟪x 4, w⟫ < ⟪x 3, w⟫)
    (h4 : ⟪(s0x_fac29 N.facets).N 4, w⟫ = 0) (h6 : ⟪(s0x_fac29 N.facets).N 6, w⟫ = 0)
    (hp : ∀ t, (0 : Fin 7) ∈ s0x_S29 t → ¬ ((1 : Fin 7) ∈ s0x_S29 t ∧ (5 : Fin 7) ∈ s0x_S29 t ∧ (3 : Fin 7) ∈ s0x_S29 t) →
      0 < ⟪(s0x_fac29 N.facets).N t, w⟫)
    (hq : ∀ t, (6 : Fin 7) ∈ s0x_S29 t → ¬ ((1 : Fin 7) ∈ s0x_S29 t ∧ (5 : Fin 7) ∈ s0x_S29 t ∧ (3 : Fin 7) ∈ s0x_S29 t) →
      ⟪(s0x_fac29 N.facets).N t, w⟫ < 0) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  obtain ⟨M, up3, dn15, hneg, hpos, m5, m24, m4', m0', m6'⟩ := e15a2_view N ha2 hV hs1 z1 z2 hα hβ
  have d4 : ⟪(s0x_fac29 N.facets).N 4, x 5 - x 1⟫ < 0 := edge_neg _ 4 (by decide) (by decide)
  rcases lt_or_ge ⟪x 4 - x 1, x 1 - x 5⟫ 0 with hz | hz
  · -- the normal view, tilt `M`: rim `1 5 3 4`
    have g4' := hneg hz
    have l4 : LexPos3 ⟪(s0x_fac29 N.facets).N 4, w⟫ ⟪(s0x_fac29 N.facets).N 4, M⟫
      ⟪(s0x_fac29 N.facets).N 4, x 5 - x 1⟫ := Or.inr ⟨h4, Or.inl g4'⟩
    have l6 : LexPos3 ⟪(s0x_fac29 N.facets).N 6, w⟫ ⟪(s0x_fac29 N.facets).N 6, M⟫
      ⟪(s0x_fac29 N.facets).N 6, x 5 - x 1⟫ := Or.inr ⟨h6, Or.inl (up3 6 (by decide) (by decide))⟩
    have h15 : ⟪x 1, M⟫ = ⟪x 5, M⟫ := m5.symm
    have hf : ⟪x 1, x 5 - x 1⟫ < ⟪x 5, x 5 - x 1⟫ := forced_edge (N.inj.ne (by decide))
    refine close4 (s0x_fac29 N.facets) hn (c0 := 1) (c1 := 5) (c2 := 3) (c3 := 4) (b := w) (e := M) (d := x 5 - x 1)
      ⟨fun k => not_key (by linarith) k.2.1, fun k => ?_⟩ (by decide) (U := {0, 1, 2, 3, 4, 6}) (Dn := {5, 7, 8})
      (by unfold S0xCycUD; decide) (by nface hp hq) (by nface hp hq)
    exact absurd (key_third k.1 (by linarith only [wu, wv]) h15.symm) (not_le.2 hf)
  · -- the view `M`: rim `5 0 2 4 6`
    obtain ⟨g4', g0⟩ := hpos hz
    have e42 : ⟪x 2, x 4 - x 2⟫ < ⟪x 4, x 4 - x 2⟫ := forced_edge (N.inj.ne (by decide))
    have l0 : LexPos3 (-⟪(s0x_fac29 N.facets).N 0, M⟫) (-⟪(s0x_fac29 N.facets).N 0, x 4 - x 2⟫)
      (-⟪(s0x_fac29 N.facets).N 0, x 5 - x 1⟫) := Or.inl (neg_pos.2 g0)
    have l4 : LexPos3 (-⟪(s0x_fac29 N.facets).N 4, M⟫) (-⟪(s0x_fac29 N.facets).N 4, x 4 - x 2⟫)
        (-⟪(s0x_fac29 N.facets).N 4, x 5 - x 1⟫) := by
      rcases lt_or_eq_of_le g4' with k | k
      · exact Or.inl (neg_pos.2 k)
      · exact Or.inr ⟨by rw [k, neg_zero], Or.inr ⟨by
          rw [edge_zero (s0x_fac29 N.facets) 4 (by decide) (by decide), neg_zero], neg_pos.2 d4⟩⟩
    refine close5 (s0x_fac29 N.facets) hn (c0 := 5) (c1 := 0) (c2 := 2) (c3 := 4) (c4 := 6) (b := M) (e := x 4 - x 2)
      (d := x 5 - x 1) ?_ (by decide) (U := {2, 3, 6, 7, 8}) (Dn := {0, 1, 4, 5}) (by unfold S0xCycUD; decide) ?_ ?_
    · have k42 := eq_false (not_key' (d := x 5 - x 1) (show ⟪x 4, M⟫ = ⟪x 2, M⟫ by linarith) e42)
      have K : ∀ i j : Fin 7, ⟪x j, M⟫ < ⟪x i, M⟫ →
          (lexKey (x i) M (x 4 - x 2) (x 5 - x 1) ≤ lexKey (x j) M (x 4 - x 2) (x 5 - x 1)) = False :=
        fun i j h => eq_false (not_key h)
      simp only [Uni5, Uni4, k42, K 2 0 (by linarith), K 4 0 (by linarith), K 4 5 (by linarith), K 6 5 (by linarith),
        K 2 5 (by linarith), false_and, and_false, not_false_eq_true, and_self]
    · intro t ht
      fin_cases t <;> first | exact absurd ht (by decide) | exact Or.inl (up3 _ (by decide) (by decide))
    · intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide) | exact Or.inl (neg_pos.2 (dn15 _ (by decide) (by decide) (by decide)))
        | assumption

/-- **Stratum E15a2 is closed** for `1 < s` (a facing of the cell). -/
private theorem e15a2_closed (N : NF29 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hV : N.V < 0) (hs1 : 1 < N.s)
    (h : Stratum x 1 5 0 6 3) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  obtain ⟨w, wu, wv, -, wq, hp, hq⟩ := normal_view (s0x_fac29 N.facets) 1 5 (by decide) (by decide)
    (circ_06_135 N hb0) h (N.inj.ne (by decide)) (N.inj.ne (by decide))
  have y4 : ⟪x 4, w⟫ < ⟪x 3, w⟫ := by
    have := depth_six N w
    rw [wu, wv] at this
    by_contra hh
    push Not at hh
    linarith only [wq, this, mul_nonneg N.hs.le (sub_nonneg.2 hh)]
  have y2 : ⟪x 3, w⟫ < ⟪x 2, w⟫ := by
    have := depth_two N wv wu
    linarith only [this, mul_pos (neg_pos.2 ha2) (sub_pos.2 y4)]
  have d4 : ⟪(s0x_fac29 N.facets).N 4, x 3 - x 1⟫ ≠ 0 := (edge_neg _ 4 (by decide) (by decide)).ne
  have d6 : ⟪(s0x_fac29 N.facets).N 6, x 3 - x 1⟫ ≠ 0 := (edge_pos _ 6 (by decide) (by decide)).ne'
  have anti' : ∀ {a b c : ℝ}, a < 0 → ¬ LexPos3 a b c := fun h hl =>
    hl.elim (fun k => lt_asymm h k) (fun k => h.ne k.1)
  have anti : ∀ {a b c : ℝ}, 0 < a → ¬ LexPos3 (-a) b c := fun h => anti' (neg_neg_of_pos h)
  by_cases hA : 0 < ⟪(s0x_fac29 N.facets).N 4, w⟫ ∨ ⟪(s0x_fac29 N.facets).N 6, w⟫ < 0
  · obtain ⟨e, he⟩ := exists_uni_tilt (s0x_fac29 N.facets) (u := 1) (v := 5) (m := 3) (a := 2) (b := 4) (w := w) 1 3
      (N.inj.ne (by decide)) (by decide) (by decide) wu wv (fun hh => y4.ne hh.2)
    have he := he (x 3 - x 1)
    rcases lexPos3_or_not (w := w) (e := e) d4 with l4 | l4 <;>
      rcases lexPos3_or_not (w := w) (e := e) d6 with l6 | l6
    · exact close4 (s0x_fac29 N.facets) hn he.2.1 (by decide) (U := {0, 1, 2, 3, 4, 6}) (Dn := {5, 7, 8})
        (by unfold S0xCycUD; decide) (by nface hp hq) (by nface hp hq)
    · exact close5 (s0x_fac29 N.facets) hn he (by decide) (U := {0, 1, 2, 3, 4}) (Dn := {5, 6, 7, 8})
        (by unfold S0xCycUD; decide) (by nface hp hq) (by nface hp hq)
    · exact hA.elim (fun k => anti k l4) (fun k => anti' k l6)
    · exact close4 (s0x_fac29 N.facets) hn he.1 (by decide) (U := {0, 1, 2, 3}) (Dn := {4, 5, 6, 7, 8})
        (by unfold S0xCycUD; decide) (by nface hp hq) (by nface hp hq)
  · by_cases hB : ⟪(s0x_fac29 N.facets).N 4, w⟫ < 0 ∨ 0 < ⟪(s0x_fac29 N.facets).N 6, w⟫
    · obtain ⟨e, he⟩ := exists_uni_tilt (s0x_fac29 N.facets) (u := 1) (v := 5) (m := 3) (a := 4) (b := 2) (w := w) 1 3
        (N.inj.ne (by decide)) (by decide) (by decide) wu wv (fun hh => y4.ne hh.1)
      have he := he (x 3 - x 1)
      rcases lexPos3_or_not (w := w) (e := e) d4 with l4 | l4 <;>
        rcases lexPos3_or_not (w := w) (e := e) d6 with l6 | l6
      · exact close4 (s0x_fac29 N.facets) hn he.1 (by decide) (U := {0, 1, 2, 3, 4, 6}) (Dn := {5, 7, 8})
          (by unfold S0xCycUD; decide) (by nface hp hq) (by nface hp hq)
      · exact hB.elim (fun k => anti' k l4) (fun k => anti k l6)
      · exact close5 (s0x_fac29 N.facets) hn he (by decide) (U := {0, 1, 2, 3, 6}) (Dn := {4, 5, 7, 8})
          (by unfold S0xCycUD; decide) (by nface hp hq) (by nface hp hq)
      · exact close4 (s0x_fac29 N.facets) hn he.2.1 (by decide) (U := {0, 1, 2, 3}) (Dn := {4, 5, 6, 7, 8})
          (by unfold S0xCycUD; decide) (by nface hp hq) (by nface hp hq)
    · push Not at hA hB
      have hw : w ≠ 0 := fun h0 => by rw [h0] at y4; simp at y4
      have h4 := le_antisymm hA.1 hB.1
      have h6 := le_antisymm hB.2 hA.2
      exact hn (e15a2_tie N ha2 hV hs1 (par24 N hw h4 h6 (by rw [inner_sub_left]; linarith))
        (par24 N hw h4 h6 (by rw [inner_sub_left]; linarith)) h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2 wu wv y4 h4 h6 hp hq)

/-- `V < 0`: `0` and `1` are on the same side of the plane `245`. -/
private theorem depth_zero (N : NF29 x) (hV : N.V < 0) {w : ℝ³} (h2 : ⟪x 2, w⟫ = ⟪x 5, w⟫) (h4 : ⟪x 4, w⟫ = ⟪x 5, w⟫)
    (h1 : ⟪x 5, w⟫ < ⟪x 1, w⟫) : ⟪x 5, w⟫ < ⟪x 0, w⟫ := by
  have r : N.h2 • (x 0 - x 5) = N.h0 • (x 2 - x 5) + (N.h2 * N.a0 - N.h0 * N.a2) • (x 4 - x 5) +
      (N.h2 * (1 - N.a0 - N.b0) - N.h0 * (1 - N.a2 - N.b2)) • (x 1 - x 5) := by
    rw [N.x0, N.x1, N.x2, N.x4, N.x5]; simp only [nfP]; module
  have k := congrArg (fun z => ⟪z, w⟫) r
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, h2, h4, sub_self, mul_zero, zero_add] at k
  have hc : 0 < N.h2 * (1 - N.a0 - N.b0) - N.h0 * (1 - N.a2 - N.b2) := by
    have := hV; unfold NF29.V at this; linarith
  have := mul_pos hc (sub_pos.2 h1)
  rw [← k] at this
  linarith [(mul_pos_iff_of_pos_left N.hh2).1 this]

/-- **Stratum E24a2 is closed.** -/
private theorem e24a2_closed (N : NF29 x) (ha2 : N.a2 < 0) (hV : N.V < 0) (h : Stratum x 2 4 1 3 5) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  obtain ⟨w, wu, wv, wp, -, hp, hq⟩ := normal_view (s0x_fac29 N.facets) 4 6 (by decide) (by decide)
    (circ_13_254 N ha2) h (N.inj.ne (by decide)) (N.inj.ne (by decide))
  have y0 := depth_zero N hV wu wv wp
  have y6 : ⟪x 6, w⟫ < ⟪x 5, w⟫ := by
    have := depth_six N w
    rw [wv] at this
    linarith only [this, mul_pos (sub_pos.2 wp) (sub_pos.2 N.hst)]
  have z := edge_zero (s0x_fac29 N.facets) 0 (i := 2) (j := 0) (by decide) (by decide)
  have p4 := edge_pos (s0x_fac29 N.facets) 0 (i := 0) (j := 4) (by decide) (by decide)
  have p5 := edge_pos (s0x_fac29 N.facets) 0 (i := 0) (j := 5) (by decide) (by decide)
  rw [inner_sub_right] at z p4 p5
  have pos : ∀ i, ⟪x i, (s0x_fac29 N.facets).N 0⟫ = ⟪(s0x_fac29 N.facets).N 0, x i⟫ := fun i => real_inner_comm _ _
  -- `2` and `0` are above `4` and `5` in the tilted order, `6` is lowest
  have k : ∀ i j : Fin 7, ⟪x j, w⟫ ≤ ⟪x i, w⟫ →
      ⟪x j, (s0x_fac29 N.facets).N 0⟫ < ⟪x i, (s0x_fac29 N.facets).N 0⟫ →
      (lexKey (x i) w ((s0x_fac29 N.facets).N 0) 0 ≤ lexKey (x j) w ((s0x_fac29 N.facets).N 0) 0) = False :=
    fun i j h1 h2 => eq_false (by
      rcases lt_or_eq_of_le h1 with h1 | h1
      · exact not_key h1
      · exact not_key' h1.symm h2)
  have k' : ∀ i j : Fin 7, ⟪x j, w⟫ < ⟪x i, w⟫ →
      (lexKey (x i) w ((s0x_fac29 N.facets).N 0) 0 ≤ lexKey (x j) w ((s0x_fac29 N.facets).N 0) 0) = False :=
    fun i j h1 => eq_false (not_key h1)
  have hu : Uni5 (lexKey (x 2) w ((s0x_fac29 N.facets).N 0) 0) (lexKey (x 4) w ((s0x_fac29 N.facets).N 0) 0)
      (lexKey (x 6) w ((s0x_fac29 N.facets).N 0) 0) (lexKey (x 5) w ((s0x_fac29 N.facets).N 0) 0)
      (lexKey (x 0) w ((s0x_fac29 N.facets).N 0) 0) := by
    simp only [Uni5, Uni4, k 2 4 (by linarith) (by rw [pos, pos]; linarith),
      k 2 5 (by linarith) (by rw [pos, pos]; linarith), k 0 4 (by linarith) (by rw [pos, pos]; linarith),
      k 0 5 (by linarith) (by rw [pos, pos]; linarith), k' 2 6 (by linarith), k' 4 6 (by linarith),
      k' 5 6 (by linarith), k' 0 6 (by linarith), false_and, and_false, not_false_eq_true, and_self]
  exact close5 (s0x_fac29 N.facets) hn hu (by decide) (U := {0, 1, 4, 5}) (Dn := {2, 3, 6, 7, 8})
    (by unfold S0xCycUD; decide) (by nface hp hq) (by nface hp hq)

/-! ### The right angles at `t = 1`

`U = x3 - x6` and `x4 - x6` are orthogonal to `C = x5 - x6`, which is parallel to the edge `14` at `t = 1`.  The view is `-C`,
tilted to `U`, then to `x0 - x3`.  The keys of `1, 4, 6, 3` increase, so that the rim is unimodal wherever `2` is. -/

/-- **No Nopert on the stratum `t = 1`, `x3 - x6` and `x4 - x6` both perpendicular to `x5 - x6`** (for every `s`). -/
theorem rightAngles_false (N : NF29 x) (hN : IsFirstOrderNopert (Finset.univ.image x)) (hD : StageGDomain N)
    (hp1 : N.b0 + N.h0 < 1) (ht : N.t = 1) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0) (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ = 0) : False := by
  have hD2 := stageG_D2pos N
  have hs := N.hs
  have ha := N.ha0
  have hUB : ⟪x 3 - x 6, x 4 - x 6⟫ < 0 := lt_of_le_of_ne hD.hOB.1 fun h => hD.hZ ⟨h, hUC, hBC⟩
  have gU : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have gC : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have rC : x 5 - x 6 = N.s • (x 1 - x 4) := by
    rw [N.x1, N.x4, N.x5, N.x6, ht]; simp only [nfP]; module
  have e1 : ⟪x 5 - x 6, x 5 - x 6⟫ = N.s * ⟪x 1 - x 6, x 5 - x 6⟫ := by
    have h := congrArg (fun y => ⟪y, x 5 - x 6⟫) rC
    simp only [real_inner_smul_left] at h
    rw [h, show x 1 - x 4 = (x 1 - x 6) - (x 4 - x 6) by abel, inner_sub_left, hBC, sub_zero]
  have g1 : 0 < ⟪x 1 - x 6, x 5 - x 6⟫ := pos_of_mul_pos_right (by rw [← e1]; exact gC) hs.le
  -- facings along `C`
  have fC : ∀ t, ⟪(s0x_fac29 N.facets).N t, -(x 5 - x 6)⟫ = N.s * ⟪(s0x_fac29 N.facets).N t, x 4 - x 1⟫ := fun t => by
    rw [rC, ← smul_neg, neg_sub, real_inner_smul_right]
  have up : ∀ t, (4 : Fin 7) ∈ s0x_S29 t → (1 : Fin 7) ∉ s0x_S29 t → 0 < ⟪(s0x_fac29 N.facets).N t, -(x 5 - x 6)⟫ :=
    fun t h4 h1 => by rw [fC]; exact mul_pos hs (edge_pos _ t h4 h1)
  have dn : ∀ t, (1 : Fin 7) ∈ s0x_S29 t → (4 : Fin 7) ∉ s0x_S29 t → 0 < -⟪(s0x_fac29 N.facets).N t, -(x 5 - x 6)⟫ :=
    fun t h1 h4 => by rw [fC, neg_pos]; exact mul_neg_of_pos_of_neg hs (edge_neg _ t h4 h1)
  have hq : N.b2 + N.h2 < 1 := by
    by_contra h
    push Not at h
    linarith only [mul_nonneg (neg_pos.2 ha).le (sub_nonneg.2 h), mul_pos (neg_pos.2 hD.ha2) (sub_pos.2 hp1), N.hE35]
  have f2 : 0 < -⟪(s0x_fac29 N.facets).N 2, -(x 5 - x 6)⟫ := by
    have h : 0 < N.D ^ 2 * (N.b0 * (1 - N.h2 - N.b2) + -N.b2 * (1 - N.b0 - N.h0)) :=
      mul_pos hD2 (add_pos (mul_pos hD.hb0 (by linarith)) (mul_pos (neg_pos.2 N.hb2) (by linarith)))
    rw [fC, facing_eq, slk_023, slk_023]
    simp only [Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero, Fin.isValue]
    linarith only [mul_pos hs h]
  have f3 : 0 < -⟪(s0x_fac29 N.facets).N 3, -(x 5 - x 6)⟫ := by
    have h : 0 < N.D ^ 2 * (1 - N.b0 - N.h0) := mul_pos hD2 (by linarith)
    rw [fC, facing_eq, slk_035, slk_035]
    simp only [Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero, Fin.isValue]
    linarith only [mul_pos hs h]
  have z4 : ⟪(s0x_fac29 N.facets).N 4, -(x 5 - x 6)⟫ = 0 := by
    rw [fC, edge_zero _ 4 (by decide) (by decide), mul_zero]
  have z5 : ⟪(s0x_fac29 N.facets).N 5, -(x 5 - x 6)⟫ = 0 := by
    rw [fC, edge_zero _ 5 (by decide) (by decide), mul_zero]
  have z8 : ⟪(s0x_fac29 N.facets).N 8, -(x 5 - x 6)⟫ = 0 := by
    rw [inner_neg_right, edge_zero _ 8 (by decide) (by decide), neg_zero]
  have l8 : LexPos3 (-⟪(s0x_fac29 N.facets).N 8, -(x 5 - x 6)⟫) (-⟪(s0x_fac29 N.facets).N 8, x 3 - x 6⟫)
      (-⟪(s0x_fac29 N.facets).N 8, x 0 - x 3⟫) :=
    Or.inr ⟨by rw [z8, neg_zero], Or.inr ⟨by rw [edge_zero _ 8 (by decide) (by decide), neg_zero],
      neg_pos.2 (edge_neg _ 8 (by decide) (by decide))⟩⟩
  have l5 : LexPos3 (-⟪(s0x_fac29 N.facets).N 5, -(x 5 - x 6)⟫) (-⟪(s0x_fac29 N.facets).N 5, x 3 - x 6⟫)
      (-⟪(s0x_fac29 N.facets).N 5, x 0 - x 3⟫) :=
    Or.inr ⟨by rw [z5, neg_zero], Or.inl (neg_pos.2 (edge_neg _ 5 (by decide) (by decide)))⟩
  -- the rim
  have key : ∀ i j : Fin 7, (⟪x j - x 6, x 5 - x 6⟫ > ⟪x i - x 6, x 5 - x 6⟫ ∨
      ⟪x j - x 6, x 5 - x 6⟫ = ⟪x i - x 6, x 5 - x 6⟫ ∧ ⟪x j - x 6, x 3 - x 6⟫ < ⟪x i - x 6, x 3 - x 6⟫) →
      (lexKey (x i) (-(x 5 - x 6)) (x 3 - x 6) (x 0 - x 3) ≤ lexKey (x j) (-(x 5 - x 6)) (x 3 - x 6) (x 0 - x 3)) = False := by
    intro i j h
    simp only [inner_sub_left] at h
    rcases h with h | ⟨h, h'⟩
    · exact eq_false (not_key (by rw [inner_neg_right, inner_neg_right]; linarith))
    · exact eq_false (not_key' (by rw [inner_neg_right, inner_neg_right]; linarith) (by linarith))
  have z66 : ∀ y : ℝ³, ⟪x 6 - x 6, y⟫ = 0 := fun y => by rw [sub_self, inner_zero_left]
  have hBU : ⟪x 4 - x 6, x 3 - x 6⟫ < 0 := by rw [real_inner_comm]; exact hUB
  have k14 := key 4 1 (Or.inl (by rw [hBC]; exact g1))
  have k16 := key 6 1 (Or.inl (by rw [z66]; exact g1))
  have k13 := key 3 1 (Or.inl (by rw [hUC]; exact g1))
  have k46 := key 6 4 (Or.inr ⟨by rw [hBC, z66], by rw [z66]; exact hBU⟩)
  have k43 := key 3 4 (Or.inr ⟨by rw [hBC, hUC], hBU.trans gU⟩)
  have k63 := key 3 6 (Or.inr ⟨by rw [z66, hUC], by rw [z66]; exact gU⟩)
  have hn : ¬ LexAny29 (s0x_fac29 N.facets) := fun h => hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj h)
  have f4 : ⟪(s0x_fac29 N.facets).N 4, x 3 - x 6⟫ = N.D ^ 2 * (N.b2 + N.h2) := by
    rw [facing_eq, slk_124, slk_124, ht]
    simp only [Matrix.cons_val, Fin.isValue]; ring
  rcases lt_or_ge (N.b2 + N.h2) 0 with h4 | h4
  · have l4 : LexPos3 (-⟪(s0x_fac29 N.facets).N 4, -(x 5 - x 6)⟫) (-⟪(s0x_fac29 N.facets).N 4, x 3 - x 6⟫)
        (-⟪(s0x_fac29 N.facets).N 4, x 0 - x 3⟫) :=
      Or.inr ⟨by rw [z4, neg_zero], Or.inl (neg_pos.2 (by rw [f4]; exact mul_neg_of_pos_of_neg hD2 h4))⟩
    exact close4 (s0x_fac29 N.facets) hn (c0 := 2) (c1 := 3) (c2 := 6) (c3 := 4) (b := -(x 5 - x 6)) (e := x 3 - x 6)
      (d := x 0 - x 3) (by simp only [Uni4, k46, k63, and_false, false_and, not_false_eq_true, and_self]) (by decide)
      (U := {6, 7}) (Dn := {0, 1, 2, 3, 4, 5, 8}) (by unfold S0xCycUD; decide)
      (by
        intro t ht
        fin_cases t <;> first
          | exact absurd ht (by decide)
          | exact Or.inl (up _ (by decide) (by decide)))
      (by
        intro t ht
        fin_cases t <;> first
          | exact absurd ht (by decide)
          | exact Or.inl (dn _ (by decide) (by decide))
          | exact Or.inl f2
          | exact Or.inl f3
          | assumption)
  · have l4 : LexPos3 ⟪(s0x_fac29 N.facets).N 4, -(x 5 - x 6)⟫ ⟪(s0x_fac29 N.facets).N 4, x 3 - x 6⟫
        ⟪(s0x_fac29 N.facets).N 4, x 0 - x 3⟫ := by
      refine Or.inr ⟨z4, h4.lt_or_eq.imp (fun h => by rw [f4]; exact mul_pos hD2 h) fun h => ⟨by rw [f4, ← h, mul_zero], ?_⟩⟩
      have h1 : 0 < N.D ^ 2 * (-N.b2 * (1 - N.b0 - N.h0)) := mul_pos hD2 (mul_pos (neg_pos.2 N.hb2) (by linarith))
      rw [facing_eq, slk_124, slk_124, show N.h2 = -N.b2 by linarith]
      simp only [Matrix.cons_val, Fin.isValue]
      linarith only [h1]
    exact close5 (s0x_fac29 N.facets) hn (c0 := 2) (c1 := 3) (c2 := 6) (c3 := 4) (c4 := 1) (b := -(x 5 - x 6)) (e := x 3 - x 6)
      (d := x 0 - x 3)
      (by simp only [Uni5, Uni4, k14, k16, k13, k46, k43, k63, and_false, false_and, not_false_eq_true, and_self]) (by decide)
      (U := {4, 6, 7}) (Dn := {0, 1, 2, 3, 5, 8}) (by unfold S0xCycUD; decide)
      (by
        intro t ht
        fin_cases t <;> first
          | exact absurd ht (by decide)
          | exact Or.inl (up _ (by decide) (by decide))
          | assumption)
      (by
        intro t ht
        fin_cases t <;> first
          | exact absurd ht (by decide)
          | exact Or.inl (dn _ (by decide) (by decide))
          | exact Or.inl f2
          | exact Or.inl f3
          | assumption)

/-! ### No edge cell is live -/

theorem not_liveE01 (N : NF29 x) (ha2 : N.a2 < 0) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) : ¬ LiveE01 N :=
  fun h => hn (e01_closed N ha2 (e01_stratum N hn ha2 h.1 h.2))

theorem not_liveE03a (N : NF29 x) (ha2 : N.a2 < 0) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) : ¬ LiveE03a N :=
  fun h => hn (e03a_closed N ha2 (e03a_stratum N hn ha2 h.1 h.2))

theorem not_liveE24 (N : NF29 x) (hb0 : 0 < N.b0) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) : ¬ LiveE24 N :=
  fun h => hn (e24_closed N hb0 (e24_stratum N hn hb0 h.1 h.2))

theorem not_liveE02a (N : NF29 x) (hb0 : 0 < N.b0) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) : ¬ LiveE02a N :=
  fun h => hn (e02a_closed N hb0 (e02a_stratum N hn hb0 h.1 h.2))

theorem not_liveE24a2 (N : NF29 x) (ha2 : N.a2 < 0) (hV : N.V < 0) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    ¬ LiveE24a2 N :=
  fun h => hn (e24a2_closed N ha2 hV (e24a2_stratum N hn ha2 h.1 h.2.1 h.2.2))

theorem not_liveE15a (N : NF29 x) (hV : N.V < 0) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) : ¬ LiveE15a N :=
  fun h => hn (e15a_closed N hV (e15a_stratum N hn hV h.1 h.2.1 h.2.2.1 h.2.2.2))

theorem not_liveE15a2 (N : NF29 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hV : N.V < 0)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) : ¬ LiveE15a2 N := by
  intro h
  refine hn (e15a2_closed N ha2 hb0 hV ?_ (e15a2_stratum N hn hb0 h.1 h.2))
  have h7 := h.2
  rw [facing_eq, slk15_7] at h7
  linarith [(mul_pos_iff_of_pos_left (stageG_D2pos N)).1 h7]

/-- **No edge cell is live** on the class `a2 < 0 < b0`, `V < 0` without a lexicographic leaf. -/
theorem no_edge_cell_live (N : NF29 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hV : N.V < 0)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    ¬ LiveE01 N ∧ ¬ LiveE03a N ∧ ¬ LiveE24 N ∧ ¬ LiveE02a N ∧ ¬ LiveE24a2 N ∧ ¬ LiveE15a N ∧ ¬ LiveE15a2 N :=
  ⟨not_liveE01 N ha2 hn, not_liveE03a N ha2 hn, not_liveE24 N hb0 hn, not_liveE02a N hb0 hn,
    not_liveE24a2 N ha2 hV hn, not_liveE15a N hV hn, not_liveE15a2 N ha2 hb0 hV hn⟩

/-- The Nopert form on the Stage G domain. -/
theorem no_edge_cell_live_of_nopert (N : NF29 x) (hN : IsFirstOrderNopert (Finset.univ.image x)) (hD : StageGDomain N) :
    ¬ LiveE01 N ∧ ¬ LiveE03a N ∧ ¬ LiveE24 N ∧ ¬ LiveE02a N ∧ ¬ LiveE24a2 N ∧ ¬ LiveE15a N ∧ ¬ LiveE15a2 N :=
  no_edge_cell_live N hD.ha2 hD.hb0 hD.hV fun h => hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj h)

/-! ### Slabs -/

/-- `1 < h0` are the facings of `E03a`. -/
theorem h0_le_one (N : NF29 x) (hN : IsFirstOrderNopert (Finset.univ.image x)) (hD : StageGDomain N) : N.h0 ≤ 1 :=
  not_lt.1 fun h => (no_edge_cell_live_of_nopert N hN hD).2.1 ((liveE03a_iff N hD.hb0).2 h)

/-- The cells W (`s < 1`) and `E15a2` (`1 < s`) together. -/
theorem s_eq_one (N : NF29 x) (hN : IsFirstOrderNopert (Finset.univ.image x)) (hD : StageGDomain N) (hg : 0 < g5 N)
    (hH : N.a2 + N.h2 < 1) : N.s = 1 :=
  le_antisymm
    (not_lt.1 fun h => (no_edge_cell_live_of_nopert N hN hD).2.2.2.2.2.2 ((liveE15a2_iff N).2 ⟨hg, h⟩))
    (not_lt.1 (cellW_closed N hD.hOB (fun h => hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj h)) hD.hb0 hg hH))

/-- The slab `h2 ≤ h0`.  Vertex 5 is strictly below facet 012: `a0 h2 < a2 h0`.  With `h2 ≤ h0 ≤ 1` this forces `0 < g5`,
except when `h0 = h2 = 1`. -/
theorem slab_h2 (N : NF29 x) (hN : IsFirstOrderNopert (Finset.univ.image x)) (hD : StageGDomain N) (h : N.h2 ≤ N.h0) :
    (0 < g5 N ∧ N.s = 1) ∨ (N.h0 = 1 ∧ N.h2 = 1) := by
  have h0 := h0_le_one N hN hD
  have ha2 := hD.ha2
  have hac : N.a0 < N.a2 := by nlinarith only [mul_nonneg (neg_pos.2 ha2).le (sub_nonneg.2 h), N.hF5, N.hh2]
  rcases lt_or_eq_of_le (h.trans h0) with hk | hk
  · have hg : 0 < g5 N := by
      unfold g5
      linarith only [mul_pos (sub_pos.2 hac) (sub_pos.2 hk), mul_nonneg (neg_pos.2 ha2).le (sub_nonneg.2 h)]
    exact Or.inl ⟨hg, s_eq_one N hN hD hg (by linarith)⟩
  · exact Or.inr ⟨le_antisymm h0 (hk ▸ h), hk⟩

end Minimality.EdgeStrata
