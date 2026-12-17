module

public import Minimality.A38b
public import Minimality.A36b
public import Minimality.O38SubC

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.O38SubC
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9

namespace Minimality.A41f

variable {x : Fin 7 → ℝ³}

/-! ## (1) the 0345 sweep rim closers (Astra A41 sec. 3a, test B) -/

def swA : ZMod 4 → Fin 7 := ![2, 5, 3, 6]
def swB : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
def swC : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
def swD : ZMod 6 → Fin 7 := ![0, 4, 3, 6, 2, 5]
theorem swA_inj : Function.Injective swA := by decide
theorem swB_inj : Function.Injective swB := by decide
theorem swC_inj : Function.Injective swC := by decide
theorem swD_inj : Function.Injective swD := by decide
theorem swA_cyc : S0xCycUD s0x_S24 swA {6, 7} {0, 1, 2, 3, 4, 5, 8} := by decide +kernel
theorem swB_cyc : S0xCycUD s0x_S24 swB {6, 7, 8} {0, 1, 2, 3, 4, 5} := by decide +kernel
theorem swC_cyc : S0xCycUD s0x_S24 swC {3, 6, 7, 8} {0, 1, 2, 4, 5} := by decide +kernel
theorem swD_cyc : S0xCycUD s0x_S24 swD {3, 6, 7} {0, 1, 2, 4, 5, 8} := by decide +kernel

example : pairsRU 4 [(0, 1), (1, 2)] = true := by decide
example : pairsRU 5 [(0, 1), (1, 2), (4, 0)] = true := by decide
example : pairsRU 5 [(0, 1), (1, 2), (4, 3)] = true := by decide
example : pairsRU 5 [(0, 4), (4, 3), (3, 2)] = true := by decide
example : pairsRU 5 [(0, 4), (4, 3), (1, 2)] = true := by decide
example : pairsRU 6 [(0, 5), (5, 4), (4, 3), (1, 2)] = true := by decide

/-- sweep rim (8): `y.V < 0`, 8 down, 3 down; `2 < 5 < 3`. -/
theorem sweepA (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g2 : FD F b d e 2) (g3 : FD F b d e 3)
    (g4 : FD F b d e 4) (g5 : FD F b d e 5) (g8 : FD F b d e 8) (f6 : FU F b d e 6) (f7 : FU F b d e 7)
    (h25 : LL x b d e 2 5) (h53 : LL x b d e 5 3) : Gen.LexAny F := by
  refine gen_closer F swA (by norm_num) swA_inj _ _ swA_cyc b d e ?_ ?_ [(0, 1), (1, 2)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact h25
    · exact h53

/-- sweep rim (8): `y.V < 0`, 8 up, 3 down; `2 < 5 < 3` and (`6 < 2` or `6 < 4`). -/
theorem sweepB (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g2 : FD F b d e 2) (g3 : FD F b d e 3)
    (g4 : FD F b d e 4) (g5 : FD F b d e 5) (f6 : FU F b d e 6) (f7 : FU F b d e 7) (f8 : FU F b d e 8)
    (h25 : LL x b d e 2 5) (h53 : LL x b d e 5 3) (h6 : LL x b d e 6 2 ∨ LL x b d e 6 4) :
    Gen.LexAny F := by
  have hU : ∀ t ∈ ({6, 7, 8} : Finset (Fin 9)), FU F b d e t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have hD : ∀ t ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 9)), FD F b d e t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  rcases h6 with h6 | h6
  · refine gen_closer F swB (by norm_num) swB_inj _ _ swB_cyc b d e hU hD [(0, 1), (1, 2), (4, 0)] ?_ (by decide)
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h25
    · exact h53
    · exact h6
  · refine gen_closer F swB (by norm_num) swB_inj _ _ swB_cyc b d e hU hD [(0, 1), (1, 2), (4, 3)] ?_ (by decide)
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h25
    · exact h53
    · exact h6

/-- sweep rim (9): `y.V > 0`, 8 up, 3 up; `0 < 5 < 2` and (`2 < 6` or `4 < 6`). -/
theorem sweepC (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g2 : FD F b d e 2) (g4 : FD F b d e 4) (g5 : FD F b d e 5)
    (f3 : FU F b d e 3) (f6 : FU F b d e 6) (f7 : FU F b d e 7) (f8 : FU F b d e 8)
    (h05 : LL x b d e 0 5) (h52 : LL x b d e 5 2) (h6 : LL x b d e 2 6 ∨ LL x b d e 4 6) :
    Gen.LexAny F := by
  have hU : ∀ t ∈ ({3, 6, 7, 8} : Finset (Fin 9)), FU F b d e t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have hD : ∀ t ∈ ({0, 1, 2, 4, 5} : Finset (Fin 9)), FD F b d e t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
  rcases h6 with h6 | h6
  · refine gen_closer F swC (by norm_num) swC_inj _ _ swC_cyc b d e hU hD [(0, 4), (4, 3), (3, 2)] ?_ (by decide)
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h05
    · exact h52
    · exact h6
  · refine gen_closer F swC (by norm_num) swC_inj _ _ swC_cyc b d e hU hD [(0, 4), (4, 3), (1, 2)] ?_ (by decide)
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h05
    · exact h52
    · exact h6

/-- sweep rim (9): `y.V > 0`, 8 down, 3 up; `0 < 5 < 2 < 6` and `4 < 3`. -/
theorem sweepD (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g2 : FD F b d e 2) (g4 : FD F b d e 4) (g5 : FD F b d e 5)
    (g8 : FD F b d e 8) (f3 : FU F b d e 3) (f6 : FU F b d e 6) (f7 : FU F b d e 7)
    (h05 : LL x b d e 0 5) (h52 : LL x b d e 5 2) (h26 : LL x b d e 2 6) (h43 : LL x b d e 4 3) :
    Gen.LexAny F := by
  refine gen_closer F swD (by norm_num) swD_inj _ _ swD_cyc b d e ?_ ?_ [(0, 5), (5, 4), (4, 3), (1, 2)] ?_
    (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h05
    · exact h52
    · exact h26
    · exact h43


/-! ## (1b) sweep sign rules (8), (9) -/

theorem li38 (F : S0xFac 9 s0x_S24 x) : LinearIndependent ℝ ![F.N 3, F.N 8] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg (fun v => ⟪v, x 5 - x 3⟫) h
  have h2 := congrArg (fun v => ⟪v, x 6 - x 3⟫) h
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h1 h2
  rw [F.inner_sub, F.inner_sub, F.zero 3 5 (by decide), F.zero 3 3 (by decide), F.zero 8 3 (by decide)] at h1
  rw [F.inner_sub, F.inner_sub, F.zero 3 3 (by decide), F.zero 8 6 (by decide), F.zero 8 3 (by decide)] at h2
  have a5 := F.neg 8 5 (by decide)
  have a6 := F.neg 3 6 (by decide)
  have ht : t = 0 := by
    have : t * F.f 8 (x 5) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h a5.ne
  subst ht
  refine ⟨?_, rfl⟩
  have : s * F.f 3 (x 6) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd h a6.ne

/-- the signs of the sweep directions `V_h = u + h N` (sec. 3a). -/
def SweepSigns (F : S0xFac 9 s0x_S24 x) (V : ℝ³) : Prop :=
  ⟪F.N 0, V⟫ < 0 ∧ ⟪F.N 1, V⟫ < 0 ∧ ⟪F.N 2, V⟫ < 0 ∧ ⟪F.N 4, V⟫ < 0 ∧ ⟪F.N 5, V⟫ < 0 ∧
    ⟪F.N 3, V⟫ = 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 7, V⟫

/-- rule (8): `y.V < 0` (with `5 < 3`) forces `n8(V) >= 0`, `D.V <= 0`, `T.V <= 0`. -/
theorem rule8 (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (V : ℝ³) (hS : SweepSigns F V)
    (hy : ⟪x 2 - x 5, V⟫ < 0) (h53 : ⟪x 5, V⟫ < ⟪x 3, V⟫) :
    0 ≤ ⟪F.N 8, V⟫ ∧ ⟪x 4 - x 6, V⟫ ≤ 0 ∧ ⟪x 2 - x 6, V⟫ ≤ 0 := by
  obtain ⟨s0, s1, s2, s4, s5, s3, s6, s7⟩ := hS
  have hy' : ⟪x 2, V⟫ < ⟪x 5, V⟫ := by rw [inner_sub_left] at hy; linarith
  obtain ⟨dn, hdn3, hdn8⟩ := tilt_exists_dot _ _ (li38 F) (-1) (-1)
  obtain ⟨du, hdu3, hdu8⟩ := tilt_exists_dot _ _ (li38 F) (-1) 1
  have f3 : ∀ d : ℝ³, ⟪F.N 3, d⟫ = -1 → FD F V d d 3 := fun d hd =>
    lp_tie (by rw [s3]; ring) (by rw [hd]; norm_num)
  have g0 : ∀ d : ℝ³, FD F V d d 0 := fun d => lp_neg s0
  have g1 : ∀ d : ℝ³, FD F V d d 1 := fun d => lp_neg s1
  have g2 : ∀ d : ℝ³, FD F V d d 2 := fun d => lp_neg s2
  have g4 : ∀ d : ℝ³, FD F V d d 4 := fun d => lp_neg s4
  have g5 : ∀ d : ℝ³, FD F V d d 5 := fun d => lp_neg s5
  have u6 : ∀ d : ℝ³, FU F V d d 6 := fun d => lp_pos s6
  have u7 : ∀ d : ℝ³, FU F V d d 7 := fun d => lp_pos s7
  have h25 : ∀ d : ℝ³, LL x V d d 2 5 := fun d => ll_of_lt hy'
  have h53' : ∀ d : ℝ³, LL x V d d 5 3 := fun d => ll_of_lt h53
  have h8 : 0 ≤ ⟪F.N 8, V⟫ := by
    by_contra hn; push Not at hn
    exact hL (sweepA F V dn dn (g0 dn) (g1 dn) (g2 dn) (f3 dn hdn3) (g4 dn) (g5 dn) (lp_neg hn) (u6 dn) (u7 dn)
      (h25 dn) (h53' dn))
  have f8 : FU F V du du 8 := by
    rcases h8.lt_or_eq with h | h
    · exact lp_pos h
    · exact lp_tie h.symm (by rw [hdu8]; norm_num)
  refine ⟨h8, ?_, ?_⟩
  · by_contra hn; push Not at hn
    rw [inner_sub_left] at hn
    exact hL (sweepB F V du du (g0 du) (g1 du) (g2 du) (f3 du hdu3) (g4 du) (g5 du) (u6 du) (u7 du) f8
      (h25 du) (h53' du) (Or.inr (ll_of_lt (by linarith))))
  · by_contra hn; push Not at hn
    rw [inner_sub_left] at hn
    exact hL (sweepB F V du du (g0 du) (g1 du) (g2 du) (f3 du hdu3) (g4 du) (g5 du) (u6 du) (u7 du) f8
      (h25 du) (h53' du) (Or.inl (ll_of_lt (by linarith))))

/-- rule (9): `y.V > 0`, `n8(V) > 0` (with `0 < 5`) force `D.V >= 0`, `T.V >= 0`. -/
theorem rule9 (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (V : ℝ³) (hS : SweepSigns F V)
    (hy : 0 < ⟪x 2 - x 5, V⟫) (h8 : 0 < ⟪F.N 8, V⟫) (h05 : ⟪x 0, V⟫ < ⟪x 5, V⟫) :
    0 ≤ ⟪x 4 - x 6, V⟫ ∧ 0 ≤ ⟪x 2 - x 6, V⟫ := by
  obtain ⟨s0, s1, s2, s4, s5, s3, s6, s7⟩ := hS
  have hy' : ⟪x 5, V⟫ < ⟪x 2, V⟫ := by rw [inner_sub_left] at hy; linarith
  obtain ⟨d, hd3, hd8⟩ := tilt_exists_dot _ _ (li38 F) 1 (-1)
  have f3 : FU F V d d 3 := lp_tie s3 (by rw [hd3]; norm_num)
  have g0 : FD F V d d 0 := lp_neg s0
  have g1 : FD F V d d 1 := lp_neg s1
  have g2 : FD F V d d 2 := lp_neg s2
  have g4 : FD F V d d 4 := lp_neg s4
  have g5 : FD F V d d 5 := lp_neg s5
  have u6 : FU F V d d 6 := lp_pos s6
  have u7 : FU F V d d 7 := lp_pos s7
  have h05' : LL x V d d 0 5 := ll_of_lt h05
  have h52 : LL x V d d 5 2 := ll_of_lt hy'
  refine ⟨?_, ?_⟩
  · by_contra hn; push Not at hn
    rw [inner_sub_left] at hn
    exact hL (sweepC F V d d g0 g1 g2 g4 g5 f3 u6 u7 (lp_pos h8) h05' h52 (Or.inr (ll_of_lt (by linarith))))
  · by_contra hn; push Not at hn
    rw [inner_sub_left] at hn
    exact hL (sweepC F V d d g0 g1 g2 g4 g5 f3 u6 u7 (lp_pos h8) h05' h52 (Or.inl (ll_of_lt (by linarith))))


/-! ## (1c) the endpoint of the sweep (sec. 3d), pure real algebra -/

theorem aff_nonneg_of_small (c k δ : ℝ) (hδ : 0 < δ) (H : ∀ h : ℝ, 0 < h → h < δ → 0 ≤ c + k * h) :
    0 ≤ c := by
  by_contra hc; push Not at hc
  have hk : 0 < |k| + 1 := by positivity
  set h := min (δ / 2) (-c / (2 * (|k| + 1))) with hh
  have h1 : 0 < h := lt_min (by linarith) (by apply div_pos <;> linarith)
  have h2 : h < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h3 : h ≤ -c / (2 * (|k| + 1)) := min_le_right _ _
  have h4 : h * (2 * (|k| + 1)) ≤ -c := by rwa [le_div_iff₀ (by positivity)] at h3
  have := H h h1 h2
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self k) h1.le, abs_nonneg k, mul_nonneg h1.le (abs_nonneg k)]

theorem aff_pos_near (c k : ℝ) (hc : 0 < c) : ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ → 0 < c + k * h := by
  refine ⟨c / (|k| + 1), by positivity, fun h hh hδ => ?_⟩
  have h1 : h * |k| ≤ c / (|k| + 1) * |k| := mul_le_mul_of_nonneg_right hδ.le (abs_nonneg _)
  have h2 : c / (|k| + 1) * |k| < c := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [abs_nonneg k]
  nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le k) hh.le]

/-- the endpoint `h* = -yu/B*` of the sweep: `y(h) = yu + B h`, `B > 0 > yu`; affine data `n8, D, T`.
Rules (8), (9) and the facet-8-tie input `T(h*) >= 0 (n8(h*) = 0)` give (12), (13). -/
theorem endpoint_real (yu B n8u n8N Du DN Tu TN : ℝ) (hB : 0 < B) (hyu : yu < 0)
    (H8 : ∀ h : ℝ, 0 < h → yu + B * h < 0 → 0 ≤ n8u + n8N * h ∧ Du + DN * h ≤ 0 ∧ Tu + TN * h ≤ 0)
    (H9 : ∀ h : ℝ, 0 < h → 0 < yu + B * h → 0 < n8u + n8N * h → 0 ≤ Du + DN * h ∧ 0 ≤ Tu + TN * h)
    (Htie : n8u + n8N * (-yu / B) = 0 → 0 ≤ Tu + TN * (-yu / B)) :
    0 < -yu / B ∧ 0 ≤ n8u + n8N * (-yu / B) ∧ Du + DN * (-yu / B) ≤ 0 ∧ Tu + TN * (-yu / B) = 0 ∧
      (Du + DN * (-yu / B) = 0 ∨ n8u + n8N * (-yu / B) = 0) := by
  set hs := -yu / B with hhs
  have hs0 : 0 < hs := div_pos (by linarith) hB
  have hyh : yu + B * hs = 0 := by rw [hhs]; field_simp; ring
  -- limits from below
  have below : ∀ (c k : ℝ), (∀ h : ℝ, 0 < h → h < hs → 0 ≤ c + k * h) → 0 ≤ c + k * hs := by
    intro c k H
    have := aff_nonneg_of_small (c + k * hs) (-k) hs hs0 (fun h hh hl => by
      have := H (hs - h) (by linarith) (by linarith); linarith)
    exact this
  have hneg : ∀ h : ℝ, 0 < h → h < hs → yu + B * h < 0 := fun h hh hl => by nlinarith
  have b8 := below n8u n8N (fun h hh hl => by
    have := (H8 h hh (hneg h hh hl)).1; linarith)
  have bD := below (-Du) (-DN) (fun h hh hl => by
    have := (H8 h hh (hneg h hh hl)).2.1; linarith)
  have bT := below (-Tu) (-TN) (fun h hh hl => by
    have := (H8 h hh (hneg h hh hl)).2.2; linarith)
  refine ⟨hs0, by linarith, by linarith, ?_⟩
  rcases (show 0 ≤ n8u + n8N * hs by linarith).lt_or_eq with hp | he
  · obtain ⟨δ, hδ, hH⟩ := aff_pos_near _ n8N hp
    have hpos : ∀ h : ℝ, 0 < h → h < δ → 0 < yu + B * (hs + h) := fun h hh _ => by nlinarith
    have aD := aff_nonneg_of_small (Du + DN * hs) DN δ hδ (fun h hh hl => by
      have := (H9 (hs + h) (by linarith) (hpos h hh hl) (by have := hH h hh hl; linarith)).1; linarith)
    have aT := aff_nonneg_of_small (Tu + TN * hs) TN δ hδ (fun h hh hl => by
      have := (H9 (hs + h) (by linarith) (hpos h hh hl) (by have := hH h hh hl; linarith)).2; linarith)
    refine ⟨by linarith, Or.inl (by linarith)⟩
  · have := Htie he.symm
    refine ⟨by linarith, Or.inr he.symm⟩


/-! ## (2) the strata and the physical endpoint -/

/-- stratum `Copl2456`: `x2, x4, x5, x6` lie on a common plane. -/
def Copl2456 (x : Fin 7 → ℝ³) : Prop :=
  ∃ (n : ℝ³) (c : ℝ), n ≠ 0 ∧ ⟪n, x 2⟫ = c ∧ ⟪n, x 4⟫ = c ∧ ⟪n, x 5⟫ = c ∧ ⟪n, x 6⟫ = c

/-- stratum `Perp34_256`: `x3 - x4` is perpendicular to the plane of `x2, x5, x6`. -/
def Perp34_256 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 3 - x 4, x 2 - x 5⟫ = 0 ∧ ⟪x 3 - x 4, x 2 - x 6⟫ = 0

/-- The hand-proved facts of the sweep (Astra A41 sec. 2-3c, NOT formalized here): along
`V_h = u + h N`, `u = x3 - x5`, `N = x5 - x0`, the signs of 3a, the depths `0 < 5 < 3`, `B* > 0`,
`y.u < 0`, `N.u >= 0`, and the facet-8 tie input of (13). -/
def SweepFacts (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  (∀ h : ℝ, 0 < h → SweepSigns F ((x 3 - x 5) + h • (x 5 - x 0))) ∧
  (∀ h : ℝ, 0 < h → ⟪x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ < ⟪x 3, (x 3 - x 5) + h • (x 5 - x 0)⟫) ∧
  (∀ h : ℝ, 0 < h → ⟪x 0, (x 3 - x 5) + h • (x 5 - x 0)⟫ < ⟪x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫) ∧
  0 < ⟪x 2 - x 5, x 5 - x 0⟫ ∧ ⟪x 2 - x 5, x 3 - x 5⟫ < 0 ∧ 0 ≤ ⟪x 5 - x 0, x 3 - x 5⟫ ∧
  x 5 - x 0 ≠ 0 ∧
  (∀ h : ℝ, 0 < h → ⟪x 2 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 →
    ⟪F.N 8, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 → 0 ≤ ⟪x 2 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫)

theorem inner_aff (a V W : ℝ³) (h : ℝ) : ⟪a, V + h • W⟫ = ⟪a, V⟫ + ⟪a, W⟫ * h := by
  rw [inner_add_right, real_inner_smul_right]; ring

/-- (12), (13): the endpoint `Z* = u + h* N` of the sweep. -/
theorem sweep_endpoint (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (hS : SweepFacts x F) :
    ∃ Z : ℝ³, Z ≠ 0 ∧ ⟪F.N 3, Z⟫ = 0 ∧ ⟪x 2 - x 5, Z⟫ = 0 ∧ ⟪x 2 - x 6, Z⟫ = 0 ∧
      ⟪x 4 - x 6, Z⟫ ≤ 0 ∧ 0 ≤ ⟪F.N 8, Z⟫ ∧ (⟪x 4 - x 6, Z⟫ = 0 ∨ ⟪F.N 8, Z⟫ = 0) := by
  obtain ⟨hsg, hd53, hd05, hB, hyu, hNu, hN, htie⟩ := hS
  set u := x 3 - x 5 with hu
  set N := x 5 - x 0 with hNdef
  set y := x 2 - x 5 with hy
  have hyN : ⟪y, N⟫ = ⟪y, N⟫ := rfl
  obtain ⟨h0, hn8, hD, hT, hor⟩ := endpoint_real ⟪y, u⟫ ⟪y, N⟫ ⟪F.N 8, u⟫ ⟪F.N 8, N⟫ ⟪x 4 - x 6, u⟫
    ⟪x 4 - x 6, N⟫ ⟪x 2 - x 6, u⟫ ⟪x 2 - x 6, N⟫ hB hyu
    (fun h hh hy' => by
      have hyV : ⟪y, u + h • N⟫ < 0 := by rw [inner_aff]; linarith
      have := rule8 F hL _ (hsg h hh) hyV (hd53 h hh)
      simp only [inner_aff] at this; exact this)
    (fun h hh hy' h8 => by
      have hyV : 0 < ⟪y, u + h • N⟫ := by rw [inner_aff]; linarith
      have h8' : 0 < ⟪F.N 8, u + h • N⟫ := by rw [inner_aff]; linarith
      have := rule9 F hL _ (hsg h hh) hyV h8' (hd05 h hh)
      simp only [inner_aff] at this; exact this)
    (fun he => by
      have := htie (-⟪y, u⟫ / ⟪y, N⟫) (div_pos (by linarith) hB) (by
        have : ⟪y, N⟫ * (-⟪y, u⟫ / ⟪y, N⟫) = -⟪y, u⟫ := by field_simp
        rw [inner_aff]; linarith) (by rw [inner_aff]; exact he)
      rw [inner_aff] at this; exact this)
  set hs := -⟪y, u⟫ / ⟪y, N⟫ with hhs
  refine ⟨u + hs • N, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hz
    have h1 : 0 < ⟪N, u + hs • N⟫ := by
      rw [inner_aff]
      have hNN := real_inner_self_pos.2 hN
      nlinarith [mul_pos hNN h0]
    rw [hz] at h1; simp at h1
  · exact (hsg hs h0).2.2.2.2.2.1
  · have : ⟪y, N⟫ * hs = -⟪y, u⟫ := by rw [hhs]; field_simp
    rw [inner_aff]; linarith
  · rw [inner_aff]; exact hT
  · rw [inner_aff]; exact hD
  · rw [inner_aff]; exact hn8
  · simp only [inner_aff]; exact hor

/-- a `Z*` of the endpoint gives one of the two nonorthogonal strata. -/
theorem strata_of_Z (F : S0xFac 9 s0x_S24 x) {Z : ℝ³} (hZ : Z ≠ 0) (h3 : ⟪F.N 3, Z⟫ = 0)
    (hy : ⟪x 2 - x 5, Z⟫ = 0) (hT : ⟪x 2 - x 6, Z⟫ = 0)
    (hor : ⟪x 4 - x 6, Z⟫ = 0 ∨ ⟪F.N 8, Z⟫ = 0) : Copl2456 x ∨ Perp34_256 x := by
  have c : ∀ v : ℝ³, ⟪v, Z⟫ = ⟪Z, v⟫ := fun v => real_inner_comm Z v
  rcases hor with hD | h8
  · left
    simp only [inner_sub_left] at hD hy hT
    refine ⟨Z, ⟪Z, x 2⟫, hZ, rfl, ?_, ?_, ?_⟩
    · linarith [c (x 2), c (x 4), c (x 5), c (x 6)]
    · linarith [c (x 2), c (x 4), c (x 5), c (x 6)]
    · linarith [c (x 2), c (x 4), c (x 5), c (x 6)]
  · right
    have h3' : ⟪F.N 3, Z⟫ = 0 := h3
    have z3 : ⟪F.N 3, x 3 - x 4⟫ = 0 := by
      rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 4 (by decide)]; ring
    have z8 : ⟪F.N 8, x 3 - x 4⟫ = 0 := by
      rw [F.inner_sub, F.zero 8 3 (by decide), F.zero 8 4 (by decide)]; ring
    have key : ∀ Q : ℝ³, ⟪Q, Z⟫ = 0 → ⟪x 3 - x 4, Q⟫ = 0 := by
      intro Q hQ
      obtain ⟨a, b, hab⟩ := span_of_perp Z (F.N 3) (F.N 8) Q hZ h3 h8 hQ (li38 F)
      rw [hab, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm,
        real_inner_comm (F.N 8), z3, z8]; ring
    exact ⟨key _ hy, key _ hT⟩


/-! ## (3) the reduction -/

/-- the hand-proved residue (Astra A41 sec. 2-3c): on `FEnd`, `Orth235` or the sweep facts. -/
def FEndSweep : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), C2Asm.C2Ctx x F s t →
    0 < ⟪F.N 3, C2E9.bE9 x⟫ → C2CrownA.Cell2TieRes x → A38.FEnd x F t →
      A36b.Orth235 x F ∨ SweepFacts x F

theorem fend_reduce (hR : FEndSweep) (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ)
    (C : C2Asm.C2Ctx x F s t) (hk : 0 < ⟪F.N 3, C2E9.bE9 x⟫) (hres : C2CrownA.Cell2TieRes x)
    (hE : A38.FEnd x F t) : A36b.Orth235 x F ∨ Copl2456 x ∨ Perp34_256 x := by
  rcases hR x F s t C hk hres hE with h | hS
  · exact Or.inl h
  · have hL : ¬ Gen.LexAny F := C.1.2.1.1.2.2.2.1
    obtain ⟨Z, hZ, h3, hy, hT, -, -, hor⟩ := sweep_endpoint F hL hS
    exact Or.inr (strata_of_Z F hZ h3 hy hT hor)

theorem fEndEmpty_of (hR : FEndSweep)
    (hS : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), C2Asm.C2Ctx x F s t →
      0 < ⟪F.N 3, C2E9.bE9 x⟫ → C2CrownA.Cell2TieRes x → A38.FEnd x F t →
      A36b.Orth235 x F ∨ Copl2456 x ∨ Perp34_256 x → False) : A38.FEndEmpty :=
  fun x F s t C hk hres hE => hS x F s t C hk hres hE (fend_reduce hR x F s t C hk hres hE)

end Minimality.A41f
