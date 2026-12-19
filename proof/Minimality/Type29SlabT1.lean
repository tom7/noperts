module

public import Minimality.Type29StageGOneLeafB
public import Minimality.GenQuad

/-!
# Type 29, slab `t >= 1`, part O: the line view of facets 015 and 346, rim 1435

On the cell `CellT1Slab` the view `VT3 N` (perpendicular to the normals of facets 015 and 346) has the facing
signs `012 -, 023 -, 035 -, 124 -, 1456 +, 234 -, 356 +`.  The generic line leaf (rim 1435) closes unless the exact
tie `d4 = d1` (and `d5 = d1` if `t > 1`) holds.  In the tie case the lexicographic tilt `w` closes, except on the
metric stratum `ResidueT1`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM Minimality.LexCell Minimality.GenQuad

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

open StageG StageGL5

/-! ### The cell -/

/-- **Cell `T1Slab`**: `1 < s`, `1 <= t`, `a > h s` (`a = -a0`, `h = h0`), and the facing polynomials of
facets 023, 035, 124 at the view `VT3 N` (`E2 > 0`, `E3 < 0`, `E4 > 0`). -/
def CellT1Slab (N : NF29 x) : Prop :=
  1 < N.s ∧ 1 ≤ N.t ∧ N.a0 + N.h0 * N.s < 0 ∧
    0 < t3E2r N.a0 N.b0 N.h0 N.a2 N.b2 N.h2 N.s N.t ∧ t3E3r N.a0 N.b0 N.h0 N.s N.t < 0 ∧
    0 < t3E4r N.a0 N.h0 N.b2 N.h2 N.s N.t

/-- The tie: at the view, `x4` has the depth of `x1`, and so has `x5` when `t > 1`. -/
def TieT1 (N : NF29 x) : Prop :=
  ⟪x 4 - x 1, VT3 N⟫ = 0 ∧ (N.t - 1) * ⟪x 5 - x 1, VT3 N⟫ = 0

/-- The metric stratum on which the tie case is not closed by the tilt of this file:
`t = 1`, `d4 = d1`, `<x4 - x1, x4 - x3> <= 0`, `<x4 - x1, x5 - x1> <= 0`, and the two right angles
`<x3 - x6, x5 - x6> = 0 = <x4 - x6, x5 - x6>` (the obtuse-corner inequalities of `OB6` are equalities there). -/
def ResidueT1 (N : NF29 x) : Prop :=
  N.t = 1 ∧ ⟪x 4 - x 1, VT3 N⟫ = 0 ∧ ⟪x 4 - x 1, x 4 - x 3⟫ ≤ 0 ∧ ⟪x 4 - x 1, x 5 - x 1⟫ ≤ 0 ∧
    ⟪x 3 - x 6, x 5 - x 6⟫ = 0 ∧ ⟪x 4 - x 6, x 5 - x 6⟫ = 0

/-! ### Facings -/

theorem slab_ha (N : NF29 x) (hC : CellT1Slab N) : N.a0 + N.h0 < 0 := by
  obtain ⟨hs1, -, ha, -⟩ := hC
  nlinarith [N.hh0]

theorem V8_ne (N : NF29 x) (hC : CellT1Slab N) : VT3 N ≠ 0 := by
  intro h0
  have := inner_V3 N 5
  rw [h0, inner_zero_right, faceT3_5] at this
  have := mul_pos (mul_pos N.hh0 (sub_pos.2 hC.1)) (stageG_D2pos N)
  nlinarith

theorem V8_facings (N : NF29 x) (hb0 : 0 < N.b0) (hC : CellT1Slab N) :
    ∀ t : Fin 9, t ≠ 1 → t ≠ 7 →
    (patT0 t = true → 0 < ⟪(s0x_fac29 N.facets).N t, VT3 N⟫) ∧
    (patT0 t = false → ⟪(s0x_fac29 N.facets).N t, VT3 N⟫ < 0) := by
  obtain ⟨hs1, ht1, ha, hE2, hE3, hE4⟩ := hC
  have hD := stageG_D2pos N
  have hQ : 0 < Q N := N.hF5
  have hS : 0 < S N := by unfold S; linarith [N.hst]
  have hd234 := N.d234
  have ha0 : N.a0 + N.h0 < 0 := by nlinarith [N.hh0]
  have hE0 : 0 < t3E3r N.a0 N.b0 N.h0 N.s N.t + (N.s - 1) := by
    unfold t3E3r
    nlinarith [mul_pos hb0 (sub_pos.2 hs1), mul_pos (neg_pos.2 ha0) (by linarith : (0:ℝ) < N.t)]
  intro t
  fin_cases t <;> intro h1 h7 <;> try simp only [Fin.isValue] at h1 h7 ⊢
  · rw [inner_V3, show faceT3 N ⟨0, by decide⟩ = _ from faceT3_0 N]
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD (mul_pos hQ hE0)]⟩
  · exact absurd rfl h1
  · rw [inner_V3, show faceT3 N ⟨2, by decide⟩ = _ from faceT3_2 N]
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD hE2]⟩
  · rw [inner_V3, show faceT3 N ⟨3, by decide⟩ = _ from faceT3_3 N]
    exact ⟨fun h => absurd h (by decide), fun _ => by
      nlinarith [mul_pos hD (mul_pos (neg_pos.2 N.ha0) (neg_pos.2 hE3))]⟩
  · rw [inner_V3, show faceT3 N ⟨4, by decide⟩ = _ from faceT3_4 N]
    exact ⟨fun h => absurd h (by decide), fun _ => by nlinarith [mul_pos hD hE4]⟩
  · rw [inner_V3, show faceT3 N ⟨5, by decide⟩ = _ from faceT3_5 N]
    exact ⟨fun _ => mul_pos hD (mul_pos N.hh0 (sub_pos.2 hs1)), fun h => absurd h (by decide)⟩
  · rw [inner_V3, show faceT3 N ⟨6, by decide⟩ = _ from faceT3_6 N]
    exact ⟨fun h => absurd h (by decide), fun _ => by
      nlinarith [mul_pos hD (mul_pos (neg_pos.2 ha0) hd234)]⟩
  · exact absurd rfl h7
  · rw [inner_V3, show faceT3 N ⟨8, by decide⟩ = _ from faceT3_8 N]
    exact ⟨fun _ => by nlinarith [mul_pos hD (mul_pos (neg_pos.2 ha) hS)],
      fun h => absurd h (by decide)⟩

/-! ### Pure algebra -/

/-- `4, 5` weakly below `1, 3` is impossible: `p, q > 0`, `(p + q) s > q`, `1 <= t`; `hv`: `|V|^2 > 0`. -/
theorem slab_first (p q s t d3 d4 d5 : ℝ) (hp : 0 < p) (hq : 0 < q) (hs : 1 < s) (ht : 1 ≤ t)
    (hpq : q < (p + q) * s)
    (hv : 0 < p * (s * d4 + t * d5 - d3) + q * (s * d4 + t * d5 - d4)) :
    ¬ (d4 ≤ 0 ∧ d4 ≤ d3 ∧ d5 ≤ 0 ∧ d5 ≤ d3) := by
  rintro ⟨e1, e2, e3, e4⟩
  rcases le_total d5 d4 with h | h
  · have h6 : s * d4 + t * d5 ≤ d4 := by nlinarith
    nlinarith [mul_nonneg hp.le (sub_nonneg.2 e2), mul_nonneg hp.le (sub_nonneg.2 h6),
      mul_nonneg hq.le (sub_nonneg.2 h6)]
  · nlinarith [mul_nonneg hp.le (sub_nonneg.2 e4), mul_nonneg (sub_nonneg.2 hpq.le) (neg_nonneg.2 e1),
      mul_nonneg (by nlinarith : 0 ≤ p * (t - 1) + q * t) (neg_nonneg.2 e3)]

/-- `1, 3` weakly below `4, 5` forces the tie `d4 = 0`, `(t - 1) d5 = 0`. -/
theorem slab_second (s t d4 d5 : ℝ) (hs : 1 < s) (ht : 1 ≤ t)
    (hC : 0 ≤ d5 - (s * d4 + t * d5)) (e3 : 0 ≤ d4) (e4 : 0 ≤ d5) :
    d4 = 0 ∧ (t - 1) * d5 = 0 := by
  have h1 : 0 ≤ s * d4 := mul_nonneg (by linarith) e3
  have h2 : 0 ≤ (t - 1) * d5 := mul_nonneg (by linarith) e4
  constructor
  · have : s * d4 = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  · nlinarith

/-! ### The base view: robust unimodality unless the tie -/

theorem V8_vec (N : NF29 x) :
    VT3 N = -(((N.s - 1) * N.h0) • (x 3 - x 6) + (-N.a0 - N.s * N.h0) • (x 4 - x 6)) := rfl

/-- The depth identities at `V = VT3 N`: `d_i = <x_i - x_1, V>`. -/
theorem V8_depths (N : NF29 x) :
    ⟪x 3 - x 6, VT3 N⟫ = ⟪x 3 - x 1, VT3 N⟫ - (N.s * ⟪x 4 - x 1, VT3 N⟫ + N.t * ⟪x 5 - x 1, VT3 N⟫) ∧
    ⟪x 4 - x 6, VT3 N⟫ = ⟪x 4 - x 1, VT3 N⟫ - (N.s * ⟪x 4 - x 1, VT3 N⟫ + N.t * ⟪x 5 - x 1, VT3 N⟫) ∧
    ⟪x 5 - x 6, VT3 N⟫ = ⟪x 5 - x 1, VT3 N⟫ - (N.s * ⟪x 4 - x 1, VT3 N⟫ + N.t * ⟪x 5 - x 1, VT3 N⟫) := by
  have hx6 : x 6 - x 1 = N.s • (x 4 - x 1) + N.t • (x 5 - x 1) := by nf29_vec N
  have key : ∀ i : Fin 7, ⟪x i - x 6, VT3 N⟫ = ⟪x i - x 1, VT3 N⟫ -
      (N.s * ⟪x 4 - x 1, VT3 N⟫ + N.t * ⟪x 5 - x 1, VT3 N⟫) := by
    intro i
    have : x i - x 6 = (x i - x 1) - (x 6 - x 1) := by abel
    rw [this, inner_sub_left, hx6]; simp only [inner_add_left, real_inner_smul_left]
  exact ⟨key 3, key 4, key 5⟩

theorem V8_vv (N : NF29 x) :
    ⟪VT3 N, VT3 N⟫ = -(((N.s - 1) * N.h0) * ⟪x 3 - x 6, VT3 N⟫ +
      (-N.a0 - N.s * N.h0) * ⟪x 4 - x 6, VT3 N⟫) := by
  have h := congrArg (fun y => ⟪y, VT3 N⟫) (V8_vec N)
  simpa only [inner_neg_left, inner_add_left, real_inner_smul_left] using h

theorem V8_hv (N : NF29 x) (hC : CellT1Slab N) :
    0 < ((N.s - 1) * N.h0) * (N.s * ⟪x 4 - x 1, VT3 N⟫ + N.t * ⟪x 5 - x 1, VT3 N⟫ - ⟪x 3 - x 1, VT3 N⟫) +
      (-N.a0 - N.s * N.h0) * (N.s * ⟪x 4 - x 1, VT3 N⟫ + N.t * ⟪x 5 - x 1, VT3 N⟫ - ⟪x 4 - x 1, VT3 N⟫) := by
  have hvv : 0 < ⟪VT3 N, VT3 N⟫ := real_inner_self_pos.2 (V8_ne N hC)
  obtain ⟨e3, e4, -⟩ := V8_depths N
  rw [V8_vv, e3, e4] at hvv
  nlinarith

/-- `4, 5` weakly below `1, 3` never happens at the view (no tie needed). -/
theorem V8_first (N : NF29 x) (hC : CellT1Slab N) :
    ¬ (⟪x 4 - x 1, VT3 N⟫ ≤ 0 ∧ ⟪x 4 - x 1, VT3 N⟫ ≤ ⟪x 3 - x 1, VT3 N⟫ ∧
      ⟪x 5 - x 1, VT3 N⟫ ≤ 0 ∧ ⟪x 5 - x 1, VT3 N⟫ ≤ ⟪x 3 - x 1, VT3 N⟫) := by
  have h := hC
  obtain ⟨hs1, ht1, ha, hE2, hE3, hE4⟩ := hC
  refine slab_first _ _ N.s N.t ⟪x 3 - x 1, VT3 N⟫ _ _ (mul_pos (sub_pos.2 hs1) N.hh0) (by nlinarith [N.hh0]) hs1 ht1 ?_
    (V8_hv N h)
  nlinarith [mul_pos (neg_pos.2 N.ha0) (sub_pos.2 hs1)]

theorem V8_second (N : NF29 x) (hOB : OB6 x) (hC : CellT1Slab N)
    (h4 : 0 ≤ ⟪x 4 - x 1, VT3 N⟫)
    (h5 : 0 ≤ ⟪x 5 - x 1, VT3 N⟫) : TieT1 N := by
  obtain ⟨hs1, ht1, ha, hE2, hE3, hE4⟩ := hC
  have hCv : 0 ≤ ⟪x 5 - x 6, VT3 N⟫ := by
    have : ⟪x 5 - x 6, VT3 N⟫ = -(((N.s - 1) * N.h0) * ⟪x 5 - x 6, x 3 - x 6⟫ +
        (-N.a0 - N.s * N.h0) * ⟪x 5 - x 6, x 4 - x 6⟫) := by
      simp only [VT3, inner_neg_right, inner_add_right, real_inner_smul_right]
    rw [this, real_inner_comm (x 3 - x 6), real_inner_comm (x 4 - x 6)]
    have h1 : 0 ≤ ((N.s - 1) * N.h0) * (-⟪x 3 - x 6, x 5 - x 6⟫) :=
      mul_nonneg (mul_nonneg (by linarith) N.hh0.le) (neg_nonneg.2 hOB.2.1)
    have h2 : 0 ≤ (-N.a0 - N.s * N.h0) * (-⟪x 4 - x 6, x 5 - x 6⟫) :=
      mul_nonneg (by linarith) (neg_nonneg.2 hOB.2.2)
    nlinarith
  obtain ⟨-, -, e5⟩ := V8_depths N
  rw [e5] at hCv
  exact slab_second N.s N.t _ _ hs1 ht1 hCv h4 h5

theorem V8_rob (N : NF29 x) (hOB : OB6 x) (hC : CellT1Slab N) (hnt : ¬ TieT1 N) :
    RobUni (fun a : ZMod 4 => ⟪x ((![1, 4, 3, 5] : ZMod 4 → Fin 7) a), VT3 N⟫) := by
  have e : tmZ4 ⟪x 1 - x 1, VT3 N⟫ ⟪x 4 - x 1, VT3 N⟫ ⟪x 3 - x 1, VT3 N⟫ ⟪x 5 - x 1, VT3 N⟫ =
      fun i : ZMod 4 => ⟪x ((![1, 4, 3, 5] : ZMod 4 → Fin 7) i) - x 1, VT3 N⟫ := by
    funext i; fin_cases i <;> rfl
  have hR : RobUni (tmZ4 ⟪x 1 - x 1, VT3 N⟫ ⟪x 4 - x 1, VT3 N⟫ ⟪x 3 - x 1, VT3 N⟫ ⟪x 5 - x 1, VT3 N⟫) := by
    rw [robUni4_iff]
    simp only [sub_self, inner_zero_left]
    exact ⟨fun h => V8_first N hC h, fun ⟨e1, e2, e3, e4⟩ => hnt (V8_second N hOB hC e3 e4)⟩
  rw [e] at hR
  exact CornerSnap.robUni_of_sub_eq (fun i j => by simp only [inner_sub_left]; ring) hR

/-! ### The generic leaf -/

theorem goodSlab_17 : (h29g_lin 1 7 patT0).Good s0x_S29 := by decide
theorem goodSlab_71 : (h29g_lin 7 1 patT0).Good s0x_S29 := by decide

theorem V8_leaf (N : NF29 x) (hb0 : 0 < N.b0) (hOB : OB6 x) (hC : CellT1Slab N) (hnt : ¬ TieT1 N) :
    H29GLinLeaf N.facets 1 7 patT0 ∨ H29GLinLeaf N.facets 7 1 patT0 := by
  have hD := stageG_D2pos N
  have hs1 := hC.1
  refine lin_leaf_pair N 1 7 patT0 (k := 4) (by decide) ![1, 4, 3, 5]
    (by intro i; fin_cases i <;> decide) (VT3 N) (V8_ne N hC) ?_ ?_ ?_ goodSlab_17 goodSlab_71
    (V8_facings N hb0 hC) (V8_rob N hOB hC hnt)
  · rw [inner_V3, faceT3_1, mul_zero]
  · rw [inner_V3, faceT3_7, mul_zero]
  · refine cross_ne_zero_of _ _ (x 5 - x 1) (facetN_ne N 1 0 2 (by decide) (by decide)) ?_ ?_
    · rw [(s0x_fac29 N.facets).inner_sub, (s0x_fac29 N.facets).zero 1 5 (by decide),
        (s0x_fac29 N.facets).zero 1 1 (by decide), sub_self]
    · rw [(s0x_fac29 N.facets).inner_sub, fdiffB, slk15_7]
      intro h
      nlinarith [mul_pos hD (sub_pos.2 hs1)]

/-- **The generic leaf closes on the cell, or the exact tie holds.** -/
theorem cellT1Slab_leaf_or_tie (N : NF29 x) (hb0 : 0 < N.b0) (hOB : OB6 x) (hC : CellT1Slab N) :
    TieT1 N ∨ H29GLinLeaf N.facets 1 7 patT0 ∨ H29GLinLeaf N.facets 7 1 patT0 := by
  by_cases h : TieT1 N
  · exact Or.inl h
  · exact Or.inr (V8_leaf N hb0 hOB hC h)

/-! ### The tie: a lexicographic tilt -/

private theorem seg_zero (N : NF29 x) (t : Fin 9) (i j : Fin 7) (hi : i ∈ s0x_S29 t)
    (hj : j ∈ s0x_S29 t) : ⟪(s0x_fac29 N.facets).N t, x i - x j⟫ = 0 := by
  rw [(s0x_fac29 N.facets).inner_sub, (s0x_fac29 N.facets).zero t i hi,
    (s0x_fac29 N.facets).zero t j hj, sub_self]

private theorem seg_neg (N : NF29 x) (t : Fin 9) (i j : Fin 7) (hi : i ∈ s0x_S29 t)
    (hj : j ∉ s0x_S29 t) : 0 < ⟪(s0x_fac29 N.facets).N t, x i - x j⟫ := by
  rw [(s0x_fac29 N.facets).inner_sub, (s0x_fac29 N.facets).zero t i hi]
  linarith [(s0x_fac29 N.facets).neg t j hj]

private theorem seg_neg' (N : NF29 x) (t : Fin 9) (i j : Fin 7) (hi : i ∉ s0x_S29 t)
    (hj : j ∈ s0x_S29 t) : ⟪(s0x_fac29 N.facets).N t, x i - x j⟫ < 0 := by
  rw [(s0x_fac29 N.facets).inner_sub, (s0x_fac29 N.facets).zero t j hj]
  linarith [(s0x_fac29 N.facets).neg t i hi]

/-- The rim 1435. -/
def cycSlab : ZMod 4 → Fin 7 := ![1, 4, 3, 5]

theorem cycSlab_inj : Function.Injective cycSlab := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

theorem cycSlab_ud : S0xCycUD s0x_S29 cycSlab ({5, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 3, 4, 6} : Finset (Fin 9)) := by
  unfold S0xCycUD
  intro i
  fin_cases i <;> decide

/-- **LexAny from a tilt.** -/
theorem lexAny_of_tilt_slabT1 (N : NF29 x) (hb0 : 0 < N.b0) (hC : CellT1Slab N) (w : ℝ³)
    (hw1 : ⟪(s0x_fac29 N.facets).N 1, w⟫ < 0) (hw7 : 0 < ⟪(s0x_fac29 N.facets).N 7, w⟫)
    (hlt : (⟪x 4 - x 1, VT3 N⟫ = 0 ∧ ⟪x 4 - x 1, w⟫ < 0) ∨
      (⟪x 5 - x 1, VT3 N⟫ = 0 ∧ ⟪x 5 - x 1, w⟫ < 0)) :
    LexAny29 (s0x_fac29 N.facets) := by
  have hF := V8_facings N hb0 hC
  have hz1 : ⟪(s0x_fac29 N.facets).N 1, VT3 N⟫ = 0 := by rw [inner_V3, faceT3_1, mul_zero]
  have hz7 : ⟪(s0x_fac29 N.facets).N 7, VT3 N⟫ = 0 := by rw [inner_V3, faceT3_7, mul_zero]
  have h5 : 0 < ⟪(s0x_fac29 N.facets).N 5, VT3 N⟫ := (hF 5 (by decide) (by decide)).1 (by decide)
  have h8 : 0 < ⟪(s0x_fac29 N.facets).N 8, VT3 N⟫ := (hF 8 (by decide) (by decide)).1 (by decide)
  have hlt' : LexLt3 (⟪x 4, VT3 N⟫, ⟪x 4, w⟫, ⟪x 4, (0 : ℝ³)⟫) (⟪x 1, VT3 N⟫, ⟪x 1, w⟫, ⟪x 1, (0 : ℝ³)⟫) ∨
      LexLt3 (⟪x 5, VT3 N⟫, ⟪x 5, w⟫, ⟪x 5, (0 : ℝ³)⟫) (⟪x 1, VT3 N⟫, ⟪x 1, w⟫, ⟪x 1, (0 : ℝ³)⟫) := by
    unfold LexLt3 LexPos3
    simp only [inner_sub_left] at hlt
    rcases hlt with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl (Or.inr ⟨by linarith, Or.inl (by linarith)⟩)
    · exact Or.inr (Or.inr ⟨by linarith, Or.inl (by linarith)⟩)
  have hfirst : ¬ (⟪x 4, VT3 N⟫ ≤ ⟪x 1, VT3 N⟫ ∧ ⟪x 4, VT3 N⟫ ≤ ⟪x 3, VT3 N⟫ ∧
      ⟪x 5, VT3 N⟫ ≤ ⟪x 1, VT3 N⟫ ∧ ⟪x 5, VT3 N⟫ ≤ ⟪x 3, VT3 N⟫) := by
    rintro ⟨a1, a2, a3, a4⟩
    refine V8_first N hC ⟨?_, ?_, ?_, ?_⟩ <;> simp only [inner_sub_left] <;> linarith
  refine GenQuad.lexAny_of_clauses (s0x_fac29 N.facets) (k := 4) (le_refl 4)
    (c := cycSlab) cycSlab_inj (U := {5, 7, 8}) (Dn := {0, 1, 2, 3, 4, 6}) cycSlab_ud
    (VT3 N) w 0 ?_ ?_ ?_
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Or.inl h5
    · exact Or.inr ⟨hz7, Or.inl hw7⟩
    · exact Or.inl h8
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    have hn : ∀ j : Fin 9, j ≠ 1 → j ≠ 7 → patT0 j = false →
        LexPos3 (-⟪(s0x_fac29 N.facets).N j, VT3 N⟫) (-⟪(s0x_fac29 N.facets).N j, w⟫)
          (-⟪(s0x_fac29 N.facets).N j, (0 : ℝ³)⟫) := fun j h1 h7 hp =>
      Or.inl (neg_pos.2 ((hF j h1 h7).2 hp))
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hn _ (by decide) (by decide) (by decide)
    · exact Or.inr ⟨by rw [hz1, neg_zero], Or.inl (neg_pos.2 hw1)⟩
    · exact hn _ (by decide) (by decide) (by decide)
    · exact hn _ (by decide) (by decide) (by decide)
    · exact hn _ (by decide) (by decide) (by decide)
    · exact hn _ (by decide) (by decide) (by decide)
  · intro B b' c' d' hb hbc hcd hd
    have e1 : b' = 1 := by omega
    have e2 : c' = 2 := by omega
    have e3 : d' = 3 := by omega
    subst e1 e2 e3
    fin_cases B
    · exact lexClause_of_notM (fun h => hfirst h)
    · rcases hlt' with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · exact lexClause_of_notM (fun ⟨a1, a2, a3, a4⟩ => hfirst ⟨a4, a3, a2, a1⟩)
    · rcases hlt' with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h

/-- At `t = 1` the tie forces two right angles at vertex 6 (`<x5 - x6, V> = (1 - t) d5 - s d4 = 0`). -/
theorem tie_right_angles (N : NF29 x) (hOB : OB6 x) (hC : CellT1Slab N) (hT : TieT1 N) (ht : N.t = 1) :
    ⟪x 3 - x 6, x 5 - x 6⟫ = 0 ∧ ⟪x 4 - x 6, x 5 - x 6⟫ = 0 := by
  obtain ⟨-, -, e5⟩ := V8_depths N
  have h0 : ⟪x 5 - x 6, VT3 N⟫ = 0 := by rw [e5, ht, hT.1]; ring
  have h1 : ⟪x 5 - x 6, VT3 N⟫ = -(((N.s - 1) * N.h0) * ⟪x 5 - x 6, x 3 - x 6⟫ +
      (-N.a0 - N.s * N.h0) * ⟪x 5 - x 6, x 4 - x 6⟫) := by
    simp only [VT3, inner_neg_right, inner_add_right, real_inner_smul_right]
  rw [real_inner_comm (x 3 - x 6), real_inner_comm (x 4 - x 6)] at h1
  have hs1 := hC.1
  have hp : 0 < (N.s - 1) * N.h0 := mul_pos (sub_pos.2 hs1) N.hh0
  have hq : 0 < -N.a0 - N.s * N.h0 := by linarith [hC.2.2.1]
  have a1 := hOB.2.1
  have a2 := hOB.2.2
  constructor <;> nlinarith [mul_nonneg hp.le (neg_nonneg.2 a1), mul_nonneg hq.le (neg_nonneg.2 a2)]

/-! ### The three tilts -/

theorem tilt_n4 (N : NF29 x) : ⟪(s0x_fac29 N.facets).N 1, x 4 - x 1⟫ < 0 :=
  seg_neg' N 1 4 1 (by decide) (by decide)

theorem tilt_n5 (N : NF29 x) : ⟪(s0x_fac29 N.facets).N 1, x 5 - x 1⟫ = 0 :=
  seg_zero N 1 5 1 (by decide) (by decide)

theorem tilt_m4 (N : NF29 x) : 0 < ⟪(s0x_fac29 N.facets).N 7, x 4 - x 1⟫ :=
  seg_neg N 7 4 1 (by decide) (by decide)

/-- `t <N7, x5 - x1> = (1 - s) <N7, x4 - x1>` (vertices 4 and 6 lie on facet 346). -/
theorem tilt_m5 (N : NF29 x) :
    N.t * ⟪(s0x_fac29 N.facets).N 7, x 5 - x 1⟫ = (1 - N.s) * ⟪(s0x_fac29 N.facets).N 7, x 4 - x 1⟫ := by
  have hx6 : x 6 - x 1 = N.s • (x 4 - x 1) + N.t • (x 5 - x 1) := by nf29_vec N
  have h46 : ⟪(s0x_fac29 N.facets).N 7, x 6 - x 1⟫ = ⟪(s0x_fac29 N.facets).N 7, x 4 - x 1⟫ := by
    rw [(s0x_fac29 N.facets).inner_sub, (s0x_fac29 N.facets).inner_sub,
      (s0x_fac29 N.facets).zero 7 6 (by decide), (s0x_fac29 N.facets).zero 7 4 (by decide)]
  rw [hx6] at h46
  simp only [inner_add_right, real_inner_smul_right] at h46
  linarith

theorem tilt_K (N : NF29 x) (hC : CellT1Slab N) (K : ℝ) (hK : 0 ≤ K) :
    ⟪(s0x_fac29 N.facets).N 1, (x 4 - x 1) - K • (x 5 - x 1)⟫ < 0 ∧
    0 < ⟪(s0x_fac29 N.facets).N 7, (x 4 - x 1) - K • (x 5 - x 1)⟫ := by
  have hs1 := hC.1
  have h4 := tilt_m4 N
  have h5 := tilt_m5 N
  have ht : 0 < N.t := N.ht
  constructor
  · rw [inner_sub_right, real_inner_smul_right, tilt_n5]
    linarith [tilt_n4 N]
  · rw [inner_sub_right, real_inner_smul_right]
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg ht.le (neg_nonneg.2 hneg), mul_nonneg hK (mul_nonneg (sub_nonneg.2 hs1.le) h4.le),
      mul_nonneg ht.le h4.le]

/-- Tie with `t > 1`: tilt `w = (x4 - x1) - K (x5 - x1)`, `x5` strictly below `x1`. -/
theorem lexAny_tie_t_gt (N : NF29 x) (hb0 : 0 < N.b0) (hC : CellT1Slab N) (ht1 : 1 < N.t)
    (hT : TieT1 N) : LexAny29 (s0x_fac29 N.facets) := by
  have h5 : ⟪x 5 - x 1, VT3 N⟫ = 0 := by
    rcases mul_eq_zero.1 hT.2 with h | h
    · linarith
    · exact h
  have hv : x 5 - x 1 ≠ 0 := sub_ne_zero.2 (N.inj.ne (by decide))
  have hpos : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ := real_inner_self_pos.2 hv
  set g : ℝ := ⟪x 4 - x 1, x 5 - x 1⟫ with hg
  set K : ℝ := (|g| + 1) / ⟪x 5 - x 1, x 5 - x 1⟫ with hK
  have hK0 : 0 ≤ K := div_nonneg (by positivity) hpos.le
  obtain ⟨hw1, hw7⟩ := tilt_K N hC K hK0
  refine lexAny_of_tilt_slabT1 N hb0 hC _ hw1 hw7 (Or.inr ⟨h5, ?_⟩)
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm (x 4 - x 1) (x 5 - x 1), ← hg]
  have : K * ⟪x 5 - x 1, x 5 - x 1⟫ = |g| + 1 := by rw [hK]; field_simp
  rw [this]
  linarith [le_abs_self g]

/-- Tie with `<x4 - x1, x5 - x1> > 0`: tilt `(x4 - x1) - K (x5 - x1)`, `x4` strictly below `x1`. -/
theorem lexAny_tie_g45 (N : NF29 x) (hb0 : 0 < N.b0) (hC : CellT1Slab N)
    (h4 : ⟪x 4 - x 1, VT3 N⟫ = 0) (hg : 0 < ⟪x 4 - x 1, x 5 - x 1⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  have hv : x 4 - x 1 ≠ 0 := sub_ne_zero.2 (N.inj.ne (by decide))
  have hpos : 0 < ⟪x 4 - x 1, x 4 - x 1⟫ := real_inner_self_pos.2 hv
  set K : ℝ := (⟪x 4 - x 1, x 4 - x 1⟫ + 1) / ⟪x 4 - x 1, x 5 - x 1⟫ with hK
  have hK0 : 0 ≤ K := div_nonneg (by linarith) hg.le
  obtain ⟨hw1, hw7⟩ := tilt_K N hC K hK0
  refine lexAny_of_tilt_slabT1 N hb0 hC _ hw1 hw7 (Or.inl ⟨h4, ?_⟩)
  rw [inner_sub_right, real_inner_smul_right]
  have : K * ⟪x 4 - x 1, x 5 - x 1⟫ = ⟪x 4 - x 1, x 4 - x 1⟫ + 1 := by rw [hK]; field_simp
  rw [this]
  linarith

/-- Tie with `<x4 - x1, x4 - x3> > 0`: tilt `(x3 - x4) + e (x4 - x1)`. -/
theorem lexAny_tie_g43 (N : NF29 x) (hb0 : 0 < N.b0) (hC : CellT1Slab N)
    (h4 : ⟪x 4 - x 1, VT3 N⟫ = 0) (hg : 0 < ⟪x 4 - x 1, x 4 - x 3⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  have ha := slab_ha N hC
  have hv : x 4 - x 1 ≠ 0 := sub_ne_zero.2 (N.inj.ne (by decide))
  have hpos : 0 < ⟪x 4 - x 1, x 4 - x 1⟫ := real_inner_self_pos.2 hv
  have hxx : x 4 - x 3 = (x 4 - x 1) - (x 3 - x 1) := by abel
  rw [hxx, inner_sub_right] at hg
  set ε : ℝ := (⟪x 4 - x 1, x 4 - x 1⟫ - ⟪x 4 - x 1, x 3 - x 1⟫) / (2 * ⟪x 4 - x 1, x 4 - x 1⟫) with hε
  have hε0 : 0 < ε := div_pos hg (by linarith)
  have hx0 : x 0 - x 1 = N.a0 • (x 4 - x 1) + N.b0 • (x 5 - x 1) + N.h0 • (x 3 - x 1) := by nf29_vec N
  have h01 : ⟪(s0x_fac29 N.facets).N 1, x 0 - x 1⟫ = 0 := seg_zero N 1 0 1 (by decide) (by decide)
  rw [hx0] at h01
  simp only [inner_add_right, real_inner_smul_right, tilt_n5] at h01
  have hw : x 3 - x 4 + ε • (x 4 - x 1) = (x 3 - x 1) - (1 - ε) • (x 4 - x 1) := by module
  have hn4 := tilt_n4 N
  have hw1 : ⟪(s0x_fac29 N.facets).N 1, x 3 - x 4 + ε • (x 4 - x 1)⟫ < 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right]
    have hh := N.hh0
    have hp : 0 < -(N.a0 + N.h0) + ε * N.h0 := by nlinarith [mul_pos hε0 hh]
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg hh.le hneg, mul_pos (neg_pos.2 hn4) hp]
  have hw7 : 0 < ⟪(s0x_fac29 N.facets).N 7, x 3 - x 4 + ε • (x 4 - x 1)⟫ := by
    rw [inner_add_right, real_inner_smul_right, seg_zero N 7 3 4 (by decide) (by decide), zero_add]
    exact mul_pos hε0 (tilt_m4 N)
  refine lexAny_of_tilt_slabT1 N hb0 hC _ hw1 hw7 (Or.inl ⟨h4, ?_⟩)
  have hx34 : x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) := by abel
  rw [inner_add_right, real_inner_smul_right, hx34, inner_sub_right]
  have : ε * ⟪x 4 - x 1, x 4 - x 1⟫ = (⟪x 4 - x 1, x 4 - x 1⟫ - ⟪x 4 - x 1, x 3 - x 1⟫) / 2 := by
    rw [hε]; field_simp
  linarith

/-! ### The cell closes, off the residue stratum -/

theorem residueT1_of_cellT1Slab (N : NF29 x) (hN : IsNopert (univ.image x)) (hb0 : 0 < N.b0)
    (hOB : OB6 x) (hC : CellT1Slab N) : ResidueT1 N := by
  by_cases hT : TieT1 N
  · by_cases ht1 : 1 < N.t
    · exact absurd (Minimality.Gen.lexAny_isRupert _ N.inj (lexAny_tie_t_gt N hb0 hC ht1 hT)) hN.2
    · have ht : N.t = 1 := le_antisymm (not_lt.1 ht1) hC.2.1
      refine ⟨ht, hT.1, ?_, ?_, (tie_right_angles N hOB hC hT ht).1, (tie_right_angles N hOB hC hT ht).2⟩
      · by_contra hneg
        exact hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj
          (lexAny_tie_g43 N hb0 hC hT.1 (not_le.1 hneg)))
      · by_contra hneg
        exact hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj
          (lexAny_tie_g45 N hb0 hC hT.1 (not_le.1 hneg)))
  · rcases V8_leaf N hb0 hOB hC hT with h | h
    · exact absurd (h29g_lin_isRupert N.facets h) hN.2
    · exact absurd (h29g_lin_isRupert N.facets h) hN.2

/-! ### Satisfiability (raw shape coordinates `(a0, b0, h0, a2, b2, h2, s, t)`) -/

theorem sat_cellT1Slab : ∃ a0 b0 h0 a2 b2 h2 s t : ℝ, NFShape h0 h2 a0 b2 a2 b0 s t ∧ 0 < b0 ∧ a2 < 0 ∧
    1 < s ∧ 1 ≤ t ∧ a0 + h0 * s < 0 ∧ 0 < t3E2r a0 b0 h0 a2 b2 h2 s t ∧ t3E3r a0 b0 h0 s t < 0 ∧
    0 < t3E4r a0 h0 b2 h2 s t :=
  ⟨-853/4096, 2425/4096, 283/2048, -715/4096, -2603/4096, 103/128, 2629/2048, 6535/4096, by
    unfold NFShape t3E2r t3E3r t3E4r; norm_num⟩

end Minimality.H29
