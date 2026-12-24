module

public import Minimality.OpenSeven
public import Minimality.RimCellClosed

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.SeamT1Closed

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame
  Minimality.T24.M4 Minimality.MidG0SeamS Minimality.SeamGeCert Minimality.SeamGeBase
  Minimality.SeamT1Neg Minimality.SeamT1Wire Minimality.OpenSeven Minimality.MidG0SeamT1

/-- affine sign transfer to frame coordinates (copy of a private lemma). -/
private theorem aff_frameY {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) = F.f t (x 1) +
      frameY x 1 0 2 6 i 0 * (F.f t (x 0) - F.f t (x 1)) +
      frameY x 1 0 2 6 i 1 * (F.f t (x 2) - F.f t (x 1)) +
      frameY x 1 0 2 6 i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have hmul : Matrix.mulVec (frameE x 1 0 2 6) (frameY x 1 0 2 6 i) = (x i - x 1).ofLp := by
    simp only [frameY, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hE), Matrix.one_mulVec]
  have hx : x i - x 1 =
      frameY x 1 0 2 6 i 0 • (x 0 - x 1) +
      frameY x 1 0 2 6 i 1 • (x 2 - x 1) +
      frameY x 1 0 2 6 i 2 • (x 6 - x 1) := by
    ext c
    have hc := congr_fun hmul c
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hfn := F.hN t (x i) (x 1)
  have h0 := F.hN t (x 0) (x 1)
  have h2 := F.hN t (x 2) (x 1)
  have h6 := F.hN t (x 6) (x 1)
  rw [hx, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right] at hfn
  rw [← h0, ← h2, ← h6] at hfn
  linarith

/-- small perturbations keep the strict signs of finitely many functionals. -/
private theorem ev_signs {m : ℕ} (N : Fin m → ℝ³) (K : Finset (Fin m)) (v w : ℝ³) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∀ k ∈ K, (0 < ⟪N k, v⟫ → 0 < ⟪N k, v + e • w⟫) ∧
      (⟪N k, v⟫ < 0 → ⟪N k, v + e • w⟫ < 0) := by
  refine (Filter.eventually_all_finset K).2 fun k _ => ?_
  have hc : Continuous (fun e : ℝ => ⟪N k, v + e • w⟫) := by fun_prop
  have ht : Filter.Tendsto (fun e : ℝ => ⟪N k, v + e • w⟫) (𝓝 0) (𝓝 ⟪N k, v⟫) := by
    simpa using hc.tendsto 0
  refine Filter.Eventually.and ?_ ?_
  · by_cases h : 0 < ⟪N k, v⟫
    · exact (ht.eventually (lt_mem_nhds h)).mono fun e he _ => he
    · exact Filter.Eventually.of_forall fun e he => absurd he h
  · by_cases h : ⟪N k, v⟫ < 0
    · exact (ht.eventually (gt_mem_nhds h)).mono fun e he _ => he
    · exact Filter.Eventually.of_forall fun e he => absurd he h

/-- the rim `0, 2, 6, 4`. -/
abbrev c4 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]

private theorem isLocallyRupert_t1_s_lt_one {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (ctx : T1Ctx x F s t) (hs1 : s < 1) : IsLocallyRupert (univ.image x) := by
  obtain ⟨_, _, _, _, hs, ht0, hx3, _⟩ := id ctx.hM.1
  have ht : t = 1 := t_eq_one F hs ht0 hx3 ctx.hg ctx.hγ
  subst ht
  obtain ⟨B, A, C, hB, hA0, hA1⟩ := seam_base0 F hs ht0 hx3 ctx.hg
  have g23 := g23_zero C rfl hA0 hs ctx.h5 ctx.ha5 ctx.ha56
  have g23' : ⟪x 0 - x 6, x 5 - x 0⟫ = 0 := by simpa [gm, vb] using g23
  have g13 : ⟪x 3 - x 2, x 5 - x 0⟫ = 0 := by
    rw [real_inner_comm, inner_sub_left, ctx.h5, sub_self]
  have i40 : ⟪x 4 - x 0, x 5 - x 0⟫ = 0 := by
    rw [C.h4, inner_sub_left, real_inner_smul_left, real_inner_smul_left, g13, g23']; simp
  have hv3 : x 5 - x 0 = (x 3 - x 0) - s • (x 4 - x 0) := by
    linear_combination (norm := module) -hx3
  have e02 : x 0 - x 2 = (x 3 - x 2) - s • (x 4 - x 0) - (x 5 - x 0) := by
    linear_combination (norm := module) -hx3
  have hne40 : x 4 - x 0 ≠ 0 := sub_ne_zero.2 fun h => absurd (EdgeViewLink.inj_of_fac24 F h) (by decide)
  have hne50 : x 5 - x 0 ≠ 0 := sub_ne_zero.2 fun h => absurd (EdgeViewLink.inj_of_fac24 F h) (by decide)
  have n4 : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.2 hne40
  have n5 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 hne50
  have i02 : ⟪x 0 - x 2, x 5 - x 0⟫ < 0 := by
    rw [e02, inner_sub_left, inner_sub_left, real_inner_smul_left, g13, i40]; linarith
  -- facet signs at v = x5 - x0
  have d0 : ⟪F.N 0, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 5 (by decide)]
  have d1 : ⟪F.N 1, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 5 (by decide)]
  have d4 : ⟪F.N 4, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
  have d6 : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
    rw [F.inner_sub, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]
  have d2 : ⟪F.N 2, x 5 - x 0⟫ = 0 := perp24 F 2 5 0 (by decide) (by decide)
  have d3 : ⟪F.N 3, x 5 - x 0⟫ = 0 := perp24 F 3 5 0 (by decide) (by decide)
  have d5 : ⟪F.N 5, x 5 - x 0⟫ < 0 := by
    have hE := frameE_det_ne F
    have h5 := aff_frameY F hE 5 5
    rw [F.inner_sub, h5, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
    have := F.neg 5 0 (by decide)
    have h1 := ctx.h1
    nlinarith only [this, h1]
  have d7 : 0 < ⟪F.N 7, x 5 - x 0⟫ := by
    rw [hv3, inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 7 3 (by decide)]
    have := F.neg 7 0 (by decide)
    have := F.neg 7 4 (by decide)
    nlinarith
  have d8 : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
    rw [hv3, inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 8 3 (by decide), F.zero 8 4 (by decide)]
    have := F.neg 8 0 (by decide)
    nlinarith only [hs1, this]
  -- tilt facts
  have p2 : ⟪F.N 2, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
  have q2 : ⟪F.N 2, x 2 - x 5⟫ = 0 := perp24 F 2 2 5 (by decide) (by decide)
  have p3 : ⟪F.N 3, x 4 - x 0⟫ = 0 := perp24 F 3 4 0 (by decide) (by decide)
  have q3 : ⟪F.N 3, x 2 - x 5⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide)]; linarith [F.neg 3 2 (by decide)]
  -- epsilon
  have h1 := ev_signs F.N ({0, 1, 4, 5, 6, 7, 8} : Finset (Fin 9)) (x 5 - x 0)
    (-(x 4 - x 0) - (x 2 - x 5))
  have h2 := ev_signs F.N ({0, 1, 4, 5, 6, 7, 8} : Finset (Fin 9)) (x 5 - x 0) (-(x 4 - x 0))
  have hpos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e, he, ha, hg'⟩ :=
    (hpos.and ((h1.filter_mono nhdsWithin_le_nhds).and (h2.filter_mono nhdsWithin_le_nhds))).exists
  have hc : Function.Injective c4 := by decide
  have hcyc : S0xCycUD s0x_S24 c4 ({2, 3, 6, 7, 8} : Finset (Fin 9))
      ({0, 1, 4, 5} : Finset (Fin 9)) := by decide
  have ex : ∀ (k : Fin 9) (w : ℝ³), ⟪F.N k, x 5 - x 0 + e • w⟫ = ⟪F.N k, x 5 - x 0⟫ + e * ⟪F.N k, w⟫ := by
    intro k w; rw [inner_add_right, real_inner_smul_right]
  have exw : ∀ k : Fin 9, ⟪F.N k, -(x 4 - x 0) - (x 2 - x 5)⟫ =
      -⟪F.N k, x 4 - x 0⟫ - ⟪F.N k, x 2 - x 5⟫ := by
    intro k; rw [inner_sub_right, inner_neg_right]
  refine isLocallyRupert_of_closedCell_q4 F (EdgeViewLink.inj_of_fac24 F) hc hcyc
    (a := x 5 - x 0 + e • (-(x 4 - x 0) - (x 2 - x 5))) (g := x 5 - x 0)
    (g' := x 5 - x 0 + e • (-(x 4 - x 0))) ?_ ?_ ?_ ?_ ?_
  · constructor
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · rw [ex, exw 2, d2, q2]; nlinarith only [p2, he]
      · rw [ex, exw 3, d3, p3]; nlinarith
      · exact (ha 6 (by decide)).1 d6
      · exact (ha 7 (by decide)).1 d7
      · exact (ha 8 (by decide)).1 d8
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · exact (ha 0 (by decide)).2 d0
      · exact (ha 1 (by decide)).2 d1
      · exact (ha 4 (by decide)).2 d4
      · exact (ha 5 (by decide)).2 d5
  · constructor
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · rw [d2]
      · rw [d3]
      · exact d6.le
      · exact d7.le
      · exact d8.le
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> linarith
  · constructor
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · rw [ex, inner_neg_right]; nlinarith only [d2, hs1, hs, p2, he]
      · rw [ex, inner_neg_right, d3, p3]; nlinarith
      · exact ((hg' 6 (by decide)).1 d6).le
      · exact ((hg' 7 (by decide)).1 d7).le
      · exact ((hg' 8 (by decide)).1 d8).le
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · exact ((hg' 0 (by decide)).2 d0).le
      · exact ((hg' 1 (by decide)).2 d1).le
      · exact ((hg' 4 (by decide)).2 d4).le
      · exact ((hg' 5 (by decide)).2 d5).le
  · exact ⟨(0, 1), by decide, by show ⟪x 0 - x 2, x 5 - x 0⟫ < 0; exact i02⟩
  · refine ⟨(0, 3), by decide, ?_⟩
    show 0 < ⟪x 0 - x 4, x 5 - x 0 + e • (-(x 4 - x 0))⟫
    have : x 0 - x 4 = -(x 4 - x 0) := by abel
    rw [this, inner_add_right, real_inner_smul_right, inner_neg_left, inner_neg_left, inner_neg_right,
      neg_neg, i40]
    nlinarith only [n4, he]

/-- The seam stratum `T1` (`t = 1`) closes: `s < 1` by one view (`isLocallyRupert_t1_s_lt_one`), `s = 1` by symmetry,
`s > 1` by the sign of `kappa = 1 - A - s B`. -/
theorem seamT1R6'_closed : SeamT1R6' := by
  intro x F s t ctx
  rcases lt_or_ge s 1 with hs1 | hs1
  · exact isLocallyRupert_t1_s_lt_one ctx hs1
  obtain ⟨_, _, _, _, hs, ht0, hx3, _⟩ := id ctx.hM.1
  have ht : t = 1 := t_eq_one F hs ht0 hx3 ctx.hg ctx.hγ
  rcases hs1.eq_or_lt with hs1 | hs1
  · exact SeamT1Strata.isLocallyRupert_seam_t1_s_one F hs1.symm ht hx3 ctx.hg
  obtain ⟨B0, A0, C0, -, -, -⟩ := seam_base0 F hs ht0 hx3 ctx.hg
  have key : ∀ {B A : ℝ}, Coord x B A s t → 1 - A - s * B = 1 - A0 - s * B0 := fun C => by
    obtain ⟨rfl, rfl⟩ := coord_unique (Dv_ne F hs ht0 hx3) C C0; rfl
  rcases lt_or_ge 0 (1 - A0 - s * B0) with hk | hk
  · exact pos_any F hs ht hx3 ctx.hg ctx.h60 ctx.h5 (fun B A C => by rw [key C]; exact hk)
  · exact SeamT1Strata.isLocallyRupert_seam_t1_s_gt_one' F hs1 ht hx3 ctx.hg ctx.h5 ctx.ha5 ctx.ha56 ctx.h40
      ctx.h40' ctx.h43 (fun B A C => by rw [key C]; exact hk) ctx.hS

end Minimality.SeamT1Closed
