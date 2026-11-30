module

public import Minimality.Type24OffOB1R25bbB57

/-!
# Type 24 off-`OB1`, R25bb corner: B5 on its arc and the view `u8` on circle `346` (job R25BB-ARC-U8)

nopert229 notes/R25BBL-SPEC.md, section 17 (c), (d).
* `r25bbl_helly1` / `r25bbl_helly_vec`: one-dimensional Helly for finitely many affine letters `A k + tau * B k`;
  `r25bbl_B5_arc_fcv`: the B5 view at some `u = (x2 - x0) + tau (x1 - x0)` on its arc (named: the Helly conditions,
  `hf5`, `hf6`, `hoff`, `R25bbOrdNe`, and `hU` = UniOrSep at every good tau, SAMPLED: depth-separated branch on the gaps);
* `r25bbl_u8_fcv`: the view `u8 = N8 × (x1 + x3 - 2 x6)` (balanced depth on circle `346`), rim certificate `cert_U8`;
  the facet signs and far-vertex letters of `R25bbLetAt_u8` are named (SAMPLED).
-/

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.OSpec
open Minimality.T24.Mer
variable {x : Fin 7 → ℝ³}

/-- 1-D Helly: a finite family of affine functions `A k + tau * B k` which are pairwise compatible
(each lower root below each upper root, constants positive) has a common point where all are positive. -/
theorem r25bbl_helly1 {ι : Type*} [Fintype ι] (A B : ι → ℝ) (hc : ∀ k, B k = 0 → 0 < A k)
    (hp : ∀ k l, 0 < B k → B l < 0 → -A k / B k < -A l / B l) :
    ∃ tau : ℝ, ∀ k, 0 < A k + tau * B k := by
  classical
  have key : ∃ tau : ℝ, (∀ k, 0 < B k → -A k / B k < tau) ∧ (∀ l, B l < 0 → tau < -A l / B l) := by
    by_cases hP : (univ.filter fun k => 0 < B k).Nonempty
    · obtain ⟨k0, hk0, hmax⟩ := Finset.exists_max_image _ (fun k => -A k / B k) hP
      have hk0' : 0 < B k0 := (Finset.mem_filter.mp hk0).2
      have hmaxk : ∀ k, 0 < B k → -A k / B k ≤ -A k0 / B k0 :=
        fun k hk => hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      by_cases hM : (univ.filter fun k => B k < 0).Nonempty
      · obtain ⟨l0, hl0, hmin⟩ := Finset.exists_min_image _ (fun k => -A k / B k) hM
        have hl0' : B l0 < 0 := (Finset.mem_filter.mp hl0).2
        have hmink : ∀ l, B l < 0 → -A l0 / B l0 ≤ -A l / B l :=
          fun l hl => hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
        have h0 := hp k0 l0 hk0' hl0'
        refine ⟨(-A k0 / B k0 + -A l0 / B l0) / 2, fun k hk => ?_, fun l hl => ?_⟩
        · linarith [hmaxk k hk]
        · linarith [hmink l hl]
      · refine ⟨-A k0 / B k0 + 1, fun k hk => by linarith [hmaxk k hk], fun l hl => ?_⟩
        exact absurd ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩ hM
    · by_cases hM : (univ.filter fun k => B k < 0).Nonempty
      · obtain ⟨l0, hl0, hmin⟩ := Finset.exists_min_image _ (fun k => -A k / B k) hM
        have hmink : ∀ l, B l < 0 → -A l0 / B l0 ≤ -A l / B l :=
          fun l hl => hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
        refine ⟨-A l0 / B l0 - 1, fun k hk => ?_, fun l hl => by linarith [hmink l hl]⟩
        exact absurd ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩ hP
      · refine ⟨0, fun k hk => ?_, fun l hl => ?_⟩
        · exact absurd ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩ hP
        · exact absurd ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩ hM
  obtain ⟨tau, hlo, hup⟩ := key
  refine ⟨tau, fun k => ?_⟩
  rcases lt_trichotomy (B k) 0 with h | h | h
  · have := hup k h
    rw [lt_div_iff_of_neg h] at this; linarith
  · rw [h]; simpa using hc k h
  · have := hlo k h
    rw [div_lt_iff₀ h] at this; linarith

/-- Linear family version: vectors `w k` with `0 < <w k, u>` along `u = a + tau b`. -/
theorem r25bbl_helly_vec {ι : Type*} [Fintype ι] (w : ι → ℝ³) (a b : ℝ³)
    (hc : ∀ k, ⟪w k, b⟫ = 0 → 0 < ⟪w k, a⟫)
    (hp : ∀ k l, 0 < ⟪w k, b⟫ → ⟪w l, b⟫ < 0 → -⟪w k, a⟫ / ⟪w k, b⟫ < -⟪w l, a⟫ / ⟪w l, b⟫) :
    ∃ tau : ℝ, ∀ k, 0 < ⟪w k, a + tau • b⟫ := by
  obtain ⟨tau, h⟩ := r25bbl_helly1 (fun k => ⟪w k, a⟫) (fun k => ⟪w k, b⟫) hc hp
  exact ⟨tau, fun k => by simpa [inner_add_right, real_inner_smul_right] using h k⟩

/-- The two extra order letters `v1, v2` (a chain `z_a < z_b < z_c` of the depths of `1, 2, 6`) make the
three depths pairwise distinct (so the rim depths are injective). -/
def R25bbOrdNe (x : Fin 7 → ℝ³) (v1 v2 : ℝ³) : Prop :=
  ∀ u : ℝ³, 0 < ⟪v1, u⟫ → 0 < ⟪v2, u⟫ →
    ⟪x 1, u⟫ ≠ ⟪x 2, u⟫ ∧ ⟪x 1, u⟫ ≠ ⟪x 6, u⟫ ∧ ⟪x 2, u⟫ ≠ ⟪x 6, u⟫

/-- Order `z1 < z6 < z2` (the order seen on h47_3682, h48_3986). -/
theorem r25bbOrdNe_162 (x : Fin 7 → ℝ³) : R25bbOrdNe x (x 6 - x 1) (x 2 - x 6) := by
  intro u h1 h2; rw [inner_sub_left] at h1 h2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> linarith

/-- Order `z1 < z2 < z6`. -/
theorem r25bbOrdNe_126 (x : Fin 7 → ℝ³) : R25bbOrdNe x (x 2 - x 1) (x 6 - x 2) := by
  intro u h1 h2; rw [inner_sub_left] at h1 h2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> linarith

theorem r25bbOrdNe_216 (x : Fin 7 → ℝ³) : R25bbOrdNe x (x 1 - x 2) (x 6 - x 1) := by
  intro u h1 h2; rw [inner_sub_left] at h1 h2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> linarith

theorem r25bbOrdNe_261 (x : Fin 7 → ℝ³) : R25bbOrdNe x (x 6 - x 2) (x 1 - x 6) := by
  intro u h1 h2; rw [inner_sub_left] at h1 h2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> linarith

theorem r25bbOrdNe_612 (x : Fin 7 → ℝ³) : R25bbOrdNe x (x 1 - x 6) (x 2 - x 1) := by
  intro u h1 h2; rw [inner_sub_left] at h1 h2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> linarith

theorem r25bbOrdNe_621 (x : Fin 7 → ℝ³) : R25bbOrdNe x (x 2 - x 6) (x 1 - x 2) := by
  intro u h1 h2; rw [inner_sub_left] at h1 h2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> linarith

/-- The 13 vectors whose pairing with `u` must be positive in the B5 arc. -/
noncomputable def r25bbB5W (F : S0xFac 9 s0x_S24 x) (v1 v2 : ℝ³) : Fin 13 → ℝ³ :=
  ![-F.N 1, -F.N 2, -F.N 3, F.N 5, F.N 6, F.N 7, -F.N 8, x 3 - x 5, x 1 - x 3, x 2 - x 3, x 6 - x 3, v1, v2]

/-- **B5 arc**: if the 13 affine letters along `u(tau) = (x2 - x0) + tau (x1 - x0)` are pairwise
compatible (`hpair`, `hconst`; SAMPLED), there is a `tau` with `R25bbLetAt_B5` (so a `FaceChordView F 0`).
The order letters `v1, v2` (`R25bbOrdNe`) give injectivity of the rim depths; `UniOrSep` of the rim
(`hU`, SAMPLED: the depth-separated branch is needed on h47_3682 / h48_3986) is a named hypothesis on the chamber. -/
theorem r25bbl_B5_arc (F : S0xFac 9 s0x_S24 x) (v1 v2 : ℝ³) (hord : R25bbOrdNe x v1 v2)
    (hU : ∀ tau : ℝ, (∀ k, 0 < ⟪r25bbB5W F v1 v2 k, r25bbl_uB5 x tau⟫) →
      UniOrSep (fun i : ZMod 5 => x (rimB5 i)) (r25bbl_uB5 x tau))
    (hf5 : F.f 0 (x 3) < F.f 0 (x 5)) (hf6 : F.f 0 (x 3) < F.f 0 (x 6)) (hoff : r25bbl_hoff F 0 1 2 3)
    (hconst : ∀ k, ⟪r25bbB5W F v1 v2 k, x 1 - x 0⟫ = 0 → 0 < ⟪r25bbB5W F v1 v2 k, x 2 - x 0⟫)
    (hpair : ∀ k l, 0 < ⟪r25bbB5W F v1 v2 k, x 1 - x 0⟫ → ⟪r25bbB5W F v1 v2 l, x 1 - x 0⟫ < 0 →
      -⟪r25bbB5W F v1 v2 k, x 2 - x 0⟫ / ⟪r25bbB5W F v1 v2 k, x 1 - x 0⟫ <
        -⟪r25bbB5W F v1 v2 l, x 2 - x 0⟫ / ⟪r25bbB5W F v1 v2 l, x 1 - x 0⟫) :
    ∃ tau : ℝ, ⟪F.N 0, r25bbl_uB5 x tau⟫ = 0 ∧ R25bbLetAt_B5 F (r25bbl_uB5 x tau) := by
  obtain ⟨tau, h⟩ := r25bbl_helly_vec (r25bbB5W F v1 v2) (x 2 - x 0) (x 1 - x 0) hconst hpair
  have g : ∀ k, 0 < ⟪r25bbB5W F v1 v2 k, r25bbl_uB5 x tau⟫ := h
  have g0 := g 0; have g1 := g 1; have g2 := g 2; have g3 := g 3; have g4 := g 4; have g5 := g 5
  have g6 := g 6; have g7 := g 7; have g8 := g 8; have g9 := g 9; have g10 := g 10
  have g11 := g 11; have g12 := g 12
  simp only [r25bbB5W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_neg_left,
    inner_sub_left] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12
  have hN0 : ⟪F.N 0, r25bbl_uB5 x tau⟫ = 0 := by
    simp only [r25bbl_uB5, inner_add_right, real_inner_smul_right, F.inner_sub,
      F.zero 0 2 (by decide), F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; ring
  obtain ⟨o12, o16, o26⟩ := hord _ g11 g12
  have hz53 : ⟪x 5, r25bbl_uB5 x tau⟫ < ⟪x 3, r25bbl_uB5 x tau⟫ := by linarith
  have e31 : ⟪x 3, r25bbl_uB5 x tau⟫ < ⟪x 1, r25bbl_uB5 x tau⟫ := by linarith
  have e32 : ⟪x 3, r25bbl_uB5 x tau⟫ < ⟪x 2, r25bbl_uB5 x tau⟫ := by linarith
  have e36 : ⟪x 3, r25bbl_uB5 x tau⟫ < ⟪x 6, r25bbl_uB5 x tau⟫ := by linarith
  refine ⟨tau, hN0, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, hz53, e31, e32, e36, ?_, ?_, hf5, hf6, hoff⟩
  · exact r25bbl_inj5 (fun i : ZMod 5 => ⟪x (rimB5 i), r25bbl_uB5 x tau⟫) hz53 e36 e32 e31 o12 o16 o26
  · exact hU tau h

theorem r25bbl_B5_arc_fcv (F : S0xFac 9 s0x_S24 x) (v1 v2 : ℝ³) (hord : R25bbOrdNe x v1 v2)
    (hU : ∀ tau : ℝ, (∀ k, 0 < ⟪r25bbB5W F v1 v2 k, r25bbl_uB5 x tau⟫) →
      UniOrSep (fun i : ZMod 5 => x (rimB5 i)) (r25bbl_uB5 x tau))
    (hf5 : F.f 0 (x 3) < F.f 0 (x 5)) (hf6 : F.f 0 (x 3) < F.f 0 (x 6)) (hoff : r25bbl_hoff F 0 1 2 3)
    (hconst : ∀ k, ⟪r25bbB5W F v1 v2 k, x 1 - x 0⟫ = 0 → 0 < ⟪r25bbB5W F v1 v2 k, x 2 - x 0⟫)
    (hpair : ∀ k l, 0 < ⟪r25bbB5W F v1 v2 k, x 1 - x 0⟫ → ⟪r25bbB5W F v1 v2 l, x 1 - x 0⟫ < 0 →
      -⟪r25bbB5W F v1 v2 k, x 2 - x 0⟫ / ⟪r25bbB5W F v1 v2 k, x 1 - x 0⟫ <
        -⟪r25bbB5W F v1 v2 l, x 2 - x 0⟫ / ⟪r25bbB5W F v1 v2 l, x 1 - x 0⟫) :
    FaceChordView F 0 := by
  obtain ⟨tau, hnu, hL⟩ := r25bbl_B5_arc F v1 v2 hord hU hf5 hf6 hoff hconst hpair
  exact r25bbl_fcv_B5_at F _ hnu hL


/-! ### u8: facet 346 circle, view `N8 x (x1 + x3 - 2 x6)`, rim `0 1 6 3 5`, chord 6-3 -/

/-- Strict unimodality of a strictly decreasing 5-cycle `z0 > z1 > z2 > z3 > z4`. -/
theorem r25bbl_su5_dec (z : ZMod 5 → ℝ) (h01 : z 1 < z 0) (h12 : z 2 < z 1) (h23 : z 3 < z 2)
    (h34 : z 4 < z 3) : StrictUnimodal z := by
  have c1 : (0 : ZMod 5) - 1 = 4 := by decide
  have c2 : (1 : ZMod 5) - 1 = 0 := by decide
  have c3 : (2 : ZMod 5) - 1 = 1 := by decide
  have c4 : (3 : ZMod 5) - 1 = 2 := by decide
  have c5 : (4 : ZMod 5) - 1 = 3 := by decide
  have d1 : (0 : ZMod 5) + 1 = 1 := by decide
  have d2 : (1 : ZMod 5) + 1 = 2 := by decide
  have d3 : (2 : ZMod 5) + 1 = 3 := by decide
  have d4 : (3 : ZMod 5) + 1 = 4 := by decide
  have d5 : (4 : ZMod 5) + 1 = 0 := by decide
  refine ⟨fun i => ?_, ?_⟩
  · rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [d1, d2, d3, d4, d5] <;> intro h <;> linarith
  · rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [c1, c2, c3, c4, c5, d1, d2, d3, d4, d5] <;>
      first
      | exact ⟨fun _ => by decide, fun _ => ⟨by linarith, by linarith⟩⟩
      | exact ⟨fun ⟨a, b⟩ => by exfalso; linarith, fun h => absurd h (by decide)⟩

def rimU8 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
def tnU8 : ZMod 5 → Fin 9 := ![0, 5, 7, 6, 2]
def tpU8 : ZMod 5 → Fin 9 := ![1, 1, 8, 3, 3]
def spU8 : ZMod 5 → Fin 9 := ![2, 0, 4, 8, 6]

set_option synthInstance.maxSize 1024 in
theorem cert_U8 : Minimality.T24.Mer.RimCert 8 rimU8 2 tnU8 tpU8 spU8 := by decide

/-- u8 letters at a view `u` (T = 346, rim 0 1 6 3 5, chord 6-3, far vertex 0).  The facet signs are the
engine-found sign vector (SAMPLED); `hf1`, `hf5` (far vertex `0`) and `hoff` are named too. -/
def R25bbLetAt_u8 (F : S0xFac 9 s0x_S24 x) (u : ℝ³) : Prop :=
  ⟪F.N 0, u⟫ < 0 ∧ 0 < ⟪F.N 1, u⟫ ∧ ⟪F.N 2, u⟫ < 0 ∧ 0 < ⟪F.N 3, u⟫ ∧ ⟪F.N 5, u⟫ < 0 ∧
  ⟪F.N 6, u⟫ < 0 ∧ ⟪F.N 7, u⟫ < 0 ∧ 0 < ⟪F.N 4, u⟫ ∧
  ⟪x 5, u⟫ < ⟪x 3, u⟫ ∧ ⟪x 3, u⟫ < ⟪x 6, u⟫ ∧ ⟪x 6, u⟫ < ⟪x 1, u⟫ ∧ ⟪x 1, u⟫ < ⟪x 0, u⟫ ∧
  F.f 8 (x 0) < F.f 8 (x 1) ∧ F.f 8 (x 0) < F.f 8 (x 5) ∧ r25bbl_hoff F 8 6 3 0

theorem r25bbl_fcv_u8_at (F : S0xFac 9 s0x_S24 x) (u : ℝ³) (hnu : ⟪F.N 8, u⟫ = 0)
    (hL : R25bbLetAt_u8 F u) : FaceChordView F 8 := by
  obtain ⟨n0, n1, n2, n3, n5, n6, n7, n4, d53, d36, d61, d10, hf1, hf5, hoff⟩ := hL
  have dp : 0 < ⟪F.N 4, u⟫ * ⟪F.N 3, u⟫ := mul_pos n4 n3
  have hmid := (chord_middle_iff_facet_signs F u 8 4 3 6 3 4 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hnu).2 dp
  have hdec : StrictUnimodal (fun i : ZMod 5 => ⟪x (rimU8 i), u⟫) :=
    r25bbl_su5_dec _ d10 d61 d36 d53
  have hinj : Function.Injective fun i : ZMod 5 => ⟪x (rimU8 i), u⟫ := by
    intro i j hij
    simp only at hij
    have e0 : rimU8 0 = 0 := rfl
    have e1 : rimU8 1 = 1 := rfl
    have e2 : rimU8 2 = 6 := rfl
    have e3 : rimU8 3 = 3 := rfl
    have e4 : rimU8 4 = 5 := rfl
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [e0, e1, e2, e3, e4] at hij ⊢) <;>
      first | rfl | (exfalso; linarith)
  refine faceChordView_of_rimCert (k := 5) (by norm_num) F 8 u rimU8 2 tnU8 tpU8 spU8 cert_U8 hnu ?_
    n7.ne ?_ hinj (Or.inl hdec) ?_
  · intro i hi
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact ⟨n0, n1⟩
    · exact ⟨n5, n1⟩
    · exact absurd rfl hi
    · exact ⟨n6, n3⟩
    · exact ⟨n2, n3⟩
  · intro q hq hqr
    have hq1 : q = 4 := by
      fin_cases q <;> first | rfl | exact absurd hq (by decide) | exact (hqr 0 rfl).elim | exact (hqr 1 rfl).elim | exact (hqr 2 rfl).elim | exact (hqr 3 rfl).elim | exact (hqr 4 rfl).elim
    subst hq1
    exact hmid
  · refine ⟨0, by decide, fun m hm hmr => ?_, hoff⟩
    fin_cases m <;> first | exact absurd rfl hm | exact absurd hmr (by decide) | exact hf1 | exact hf5

/-- The view `u8 = N8 x (x1 + x3 - 2 x6)` (Euclidean frame): on the circle of facet 346, balanced
depth `z1 + z3 = 2 z6`. -/
noncomputable def r25bbl_u8 (F : S0xFac 9 s0x_S24 x) : ℝ³ := cross (F.N 8) (x 1 + x 3 - (2:ℝ) • x 6)

theorem r25bbl_u8_N8 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, r25bbl_u8 F⟫ = 0 := by
  unfold r25bbl_u8; simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem r25bbl_u8_bal (F : S0xFac 9 s0x_S24 x) : ⟪x 1 + x 3 - (2:ℝ) • x 6, r25bbl_u8 F⟫ = 0 := by
  unfold r25bbl_u8; simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- **u8 view**: letters at `u8` or at `-u8` (the key is symmetric in `+-u`) give a face-chord view. -/
theorem r25bbl_u8_fcv (F : S0xFac 9 s0x_S24 x)
    (hL : R25bbLetAt_u8 F (r25bbl_u8 F) ∨ R25bbLetAt_u8 F (-r25bbl_u8 F)) : FaceChordView F 8 := by
  rcases hL with h | h
  · exact r25bbl_fcv_u8_at F _ (r25bbl_u8_N8 F) h
  · refine r25bbl_fcv_u8_at F _ ?_ h
    rw [inner_neg_right, r25bbl_u8_N8, neg_zero]

end Minimality.T24.OSpec
