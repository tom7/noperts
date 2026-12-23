module

public import Minimality.Type29.Arc6

/-!
# A169, first claim: at the metric perpendicular, `z3 <= 0`

At a view `V = -Y(-A,-w,1)` on the facet-015 plane with `z5 = z1`, the 5-rim `4 1 5 3 2` is a lex cell unless
`z3(V) <= 0` (`z4 < 0`: increasing 4,1,5,3; `z4 >= 0`: 1 is the only minimum because `z2 > z4`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM Minimality.LexCell Minimality.GenQuad
open Minimality.ArcView

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

namespace QuadView

/-- 5-cycle without alternating quadruple: `k1 < k2 < k3`, `k0 < k4`, `k1 < k4` (valley 4 or 1, peak 3 or 2). -/
theorem noAlt5b {α : Type*} [LinearOrder α] (k : ZMod 5 → α)
    (h12 : k 1 < k 2) (h23 : k 2 < k 3) (h04 : k 0 < k 4)
    (B : ZMod 5) (b c d : ℕ) (hb : 0 < b) (hbc : b < c) (hcd : c < d) (hd : d < 5) :
    k B < k (B + b) ∨ k (B + c) < k (B + b) ∨ k B < k (B + d) ∨ k (B + c) < k (B + d) := by
  obtain ⟨t11, t12, t13, t14, t21, t22, t23, t24, t31, t32, t33, t34, t41, t42, t43, t44⟩ :=
    Minimality.HeadAltitude.z5_table
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨ (b = 1 ∧ c = 3 ∧ d = 4) ∨
      (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  by_contra hcon
  simp only [not_or, not_lt] at hcon
  obtain ⟨g1w, g2w, g3, g4⟩ := hcon
  rcases Minimality.HeadAltitude.z5_cases B with rfl | rfl | rfl | rfl | rfl <;>
  rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  simp only [Nat.cast_one, Nat.cast_ofNat, zero_add, t11, t12, t13, t14, t21, t22, t23, t24,
    t31, t32, t33, t34, t41, t42, t43, t44] at g1w g2w g3 g4 <;>
  order

theorem robUniLex5b (z : ZMod 5 → ℝ × ℝ × ℝ)
    (h12 : LexLt3 (z 1) (z 2)) (h23 : LexLt3 (z 2) (z 3)) (h04 : LexLt3 (z 0) (z 4)) :
    RobUniLex z := by
  intro B b c d hb hbc hcd hd
  simp only [Minimality.HeadAltitude.lexLt3_iff_key] at h12 h23 h04 ⊢
  exact noAlt5b (fun i => Minimality.HeadAltitude.lexKey3 (z i)) h12 h23 h04 B b c d hb hbc hcd hd

theorem lt0 {p q : ℝ × ℝ × ℝ} (h : p.1 < q.1) : LexLt3 p q := Or.inl (sub_pos.2 h)
theorem lt1 {p q : ℝ × ℝ × ℝ} (h0 : p.1 = q.1) (h : p.2.1 < q.2.1) : LexLt3 p q :=
  Or.inr ⟨sub_eq_zero.2 h0.symm, Or.inl (sub_pos.2 h)⟩

theorem inner_N_Y {N : NF29 x} {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (v1 v2 v3 : ℝ) (i : Fin 9) :
    ⟪(s0x_fac29 N.facets).N i, Y N v1 v2 v3⟫ = N.D ^ 2 * ffp a b h c e k s t v1 v2 v3 i := by
  rw [inner_Y, ff_eq L]

theorem inner_N_x5 {N : NF29 x} {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (i : Fin 9) :
    ⟪(s0x_fac29 N.facets).N i, x 5 - x 1⟫ = -(N.D ^ 2 * ffp a b h c e k s t 0 1 0 i) := by
  have := inner_N_Y L 0 1 0 i
  have hY : Y N 0 1 0 = -(x 5 - x 1) := by simp [Y]
  rw [hY, inner_neg_right] at this
  linarith

theorem x2_rel {N : NF29 x} {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (v : ℝ³) :
    ⟪x 2, v⟫ - ⟪x 1, v⟫ = -c * (⟪x 4, v⟫ - ⟪x 1, v⟫) - e * (⟪x 5, v⟫ - ⟪x 1, v⟫) + k * (⟪x 3, v⟫ - ⟪x 1, v⟫) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L
  have hr : x 2 - x 1 = N.a2 • (x 4 - x 1) + N.b2 • (x 5 - x 1) + N.h2 • (x 3 - x 1) := by nf29_vec N
  have hz := congrArg (fun y => ⟪y, v⟫) hr
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at hz
  linarith

/-- **First claim of A169.**  At `v = (-A, -w, 1)` with the signs below and `z5 = z1`, depth `z3 <= z1` along
`V = -Y` (stated along `Y`: `0 <= <x3 - x1, Y>`). -/
theorem perp_z3_nonpos (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {A w : ℝ} (hA : a = A * h) (hh : 0 < h) (hapos : 0 < a) (hk : 0 < k)
    (hL : 0 < 1 + c - k) (hkA : 1 + c < k * A)
    (f2 : ffp a b h c e k s t (-A) (-w) 1 2 < 0)
    (f3 : ffp a b h c e k s t (-A) (-w) 1 3 < 0) (f4 : ffp a b h c e k s t (-A) (-w) 1 4 < 0)
    (f6 : 0 ≤ ffp a b h c e k s t (-A) (-w) 1 6)
    (f8 : 0 < ffp a b h c e k s t (-A) (-w) 1 8)
    (h5 : ⟪x 5 - x 1, Y N (-A) (-w) 1⟫ = 0) : 0 ≤ ⟪x 3 - x 1, Y N (-A) (-w) 1⟫ := by
  by_contra hcon
  push Not at hcon
  have hA0 : 0 < A := by
    by_contra hn; push Not at hn; nlinarith [mul_nonneg (neg_nonneg.2 hn) hh.le]
  have hself := Y_self N (v1 := -A) (v2 := -w) (v3 := 1) one_pos
  have h2r := x2_rel L (Y N (-A) (-w) 1)
  simp only [inner_sub_left] at h5 hcon
  have hD := stageG_D2pos N
  have hN1 : (s0x_fac29 N.facets).N 1 ≠ 0 := facetN_ne_zero_av _ 1 0 2 (by decide) (by decide)
  have hpos : 0 < ⟪(s0x_fac29 N.facets).N 1, (s0x_fac29 N.facets).N 1⟫ := real_inner_self_pos.2 hN1
  -- the view `b = -Y`, tilts `x5 - x1`, `N 1`
  set Yv := Y N (-A) (-w) 1 with hYv
  have ib : ∀ i, ⟪x i, -Yv⟫ = -⟪x i, Yv⟫ := fun i => inner_neg_right _ _
  have iN : ∀ i, ⟪(s0x_fac29 N.facets).N i, -Yv⟫ = -(N.D ^ 2 * ffp a b h c e k s t (-A) (-w) 1 i) := fun i => by
    rw [inner_neg_right, hYv, inner_N_Y L]
  have iD : ∀ i, ⟪(s0x_fac29 N.facets).N i, x 5 - x 1⟫ = -(N.D ^ 2 * ffp a b h c e k s t 0 1 0 i) :=
    fun i => inner_N_x5 L i
  have hU : ∀ t ∈ ({1, 2, 3, 4} : Finset (Fin 9)), LexPos3 ⟪(s0x_fac29 N.facets).N t, -Yv⟫
      ⟪(s0x_fac29 N.facets).N t, x 5 - x 1⟫ ⟪(s0x_fac29 N.facets).N t, (s0x_fac29 N.facets).N 1⟫ := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine Or.inr ⟨?_, Or.inr ⟨?_, hpos⟩⟩
      · rw [iN, ffp_1]; have : -A * h - 1 * (-a) = 0 := by rw [hA]; ring
        rw [this]; ring
      · rw [iD, ffp_1]; ring
    · left; rw [iN]; nlinarith
    · left; rw [iN]; nlinarith
    · left; rw [iN]; nlinarith
  have hDn : ∀ t ∈ ({5, 6, 8} : Finset (Fin 9)), LexPos3 (-⟪(s0x_fac29 N.facets).N t, -Yv⟫)
      (-⟪(s0x_fac29 N.facets).N t, x 5 - x 1⟫) (-⟪(s0x_fac29 N.facets).N t, (s0x_fac29 N.facets).N 1⟫) := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · left; rw [iN, ffp_5]; nlinarith
    · rcases f6.lt_or_eq with h6 | h6
      · left; rw [iN]; nlinarith
      · right; refine ⟨?_, Or.inl ?_⟩
        · rw [iN, ← h6]; ring
        · rw [iD, ffp_6]; nlinarith
    · left; rw [iN]; nlinarith
  -- depths
  have hy5 : ⟪x 5, Yv⟫ = ⟪x 1, Yv⟫ := by linarith
  have hu3 : 0 < ⟪x 1, Yv⟫ - ⟪x 3, Yv⟫ := by linarith
  have hu4 : (⟪x 1, Yv⟫ - ⟪x 4, Yv⟫) * A < ⟪x 1, Yv⟫ - ⟪x 3, Yv⟫ := by
    rw [hy5] at hself; nlinarith
  have hu2 : ⟪x 1, Yv⟫ - ⟪x 2, Yv⟫ = -c * (⟪x 1, Yv⟫ - ⟪x 4, Yv⟫) + k * (⟪x 1, Yv⟫ - ⟪x 3, Yv⟫) := by
    rw [hy5] at h2r; linarith
  have hd1 : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ := by
    have : x 5 ≠ x 1 := fun h => by
      have := N.inj h; exact absurd this (by decide)
    exact real_inner_self_pos.2 (sub_ne_zero.2 this)
  -- the cell
  have hrob : RobUniLex (fun i : ZMod 5 => (⟪x (c29 i), -Yv⟫, ⟪x (c29 i), x 5 - x 1⟫,
      ⟪x (c29 i), (s0x_fac29 N.facets).N 1⟫)) := by
    have l15 : LexLt3 (⟪x 1, -Yv⟫, ⟪x 1, x 5 - x 1⟫, ⟪x 1, (s0x_fac29 N.facets).N 1⟫)
        (⟪x 5, -Yv⟫, ⟪x 5, x 5 - x 1⟫, ⟪x 5, (s0x_fac29 N.facets).N 1⟫) := by
      refine lt1 ?_ ?_
      · show ⟪x 1, -Yv⟫ = ⟪x 5, -Yv⟫; rw [ib, ib, hy5]
      · show ⟪x 1, x 5 - x 1⟫ < ⟪x 5, x 5 - x 1⟫
        have : ⟪x 5 - x 1, x 5 - x 1⟫ = ⟪x 5, x 5 - x 1⟫ - ⟪x 1, x 5 - x 1⟫ := inner_sub_left _ _ _
        linarith
    have l53 : LexLt3 (⟪x 5, -Yv⟫, ⟪x 5, x 5 - x 1⟫, ⟪x 5, (s0x_fac29 N.facets).N 1⟫)
        (⟪x 3, -Yv⟫, ⟪x 3, x 5 - x 1⟫, ⟪x 3, (s0x_fac29 N.facets).N 1⟫) :=
      lt0 (by show ⟪x 5, -Yv⟫ < ⟪x 3, -Yv⟫; rw [ib, ib, hy5]; linarith)
    rcases lt_or_ge (⟪x 1, Yv⟫ - ⟪x 4, Yv⟫) 0 with hz | hz
    · have l41 : LexLt3 (⟪x 4, -Yv⟫, ⟪x 4, x 5 - x 1⟫, ⟪x 4, (s0x_fac29 N.facets).N 1⟫)
          (⟪x 1, -Yv⟫, ⟪x 1, x 5 - x 1⟫, ⟪x 1, (s0x_fac29 N.facets).N 1⟫) :=
        lt0 (by show ⟪x 4, -Yv⟫ < ⟪x 1, -Yv⟫; rw [ib, ib]; linarith)
      have l45 : LexLt3 (⟪x 4, -Yv⟫, ⟪x 4, x 5 - x 1⟫, ⟪x 4, (s0x_fac29 N.facets).N 1⟫)
          (⟪x 5, -Yv⟫, ⟪x 5, x 5 - x 1⟫, ⟪x 5, (s0x_fac29 N.facets).N 1⟫) :=
        lt0 (by show ⟪x 4, -Yv⟫ < ⟪x 5, -Yv⟫; rw [ib, ib, hy5]; linarith)
      exact Minimality.HeadAltitude.robUniLex5 _ l15 l53 l45 (Or.inl l41)
    · have hk2 : 0 < k * (⟪x 1, Yv⟫ - ⟪x 3, Yv⟫) - (1 + c) * (⟪x 1, Yv⟫ - ⟪x 4, Yv⟫) := by
        nlinarith [mul_nonneg hz (sub_nonneg.2 hkA.le), mul_pos hk (sub_pos.2 hu4), mul_pos hk hu3]
      have l42 : LexLt3 (⟪x 4, -Yv⟫, ⟪x 4, x 5 - x 1⟫, ⟪x 4, (s0x_fac29 N.facets).N 1⟫)
          (⟪x 2, -Yv⟫, ⟪x 2, x 5 - x 1⟫, ⟪x 2, (s0x_fac29 N.facets).N 1⟫) :=
        lt0 (by show ⟪x 4, -Yv⟫ < ⟪x 2, -Yv⟫; rw [ib, ib]; linarith)
      exact robUniLex5b _ l15 l53 l42
  exact hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj
    ⟨5, inferInstance, c29, ({1, 2, 3, 4} : Finset (Fin 9)), ({5, 6, 8} : Finset (Fin 9)), -Yv, x 5 - x 1,
      (s0x_fac29 N.facets).N 1, by norm_num, c29_inj, c29_cyc, hU, hDn, hrob⟩)

end QuadView

end Minimality.H29
