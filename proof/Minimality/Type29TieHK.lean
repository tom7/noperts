module

public import Minimality.Type29WallCK

/-!
# Type 29: T3 (`h = k = 1`) (`HT468c`, `A177.txt` §2)

One lemma per step:
* `step1`: from `(-v, Q, 0)` on `1235` and `(-v, -D, -Q)` on `021465` (`v = a • P - b • D`),
  proves `⟪D, v⟫ ≤ 0 ∧ 0 < ⟪P, v⟫ ∧ ⟪x 2 - x 1, v⟫ = 0 ∧ 0 ≤ ⟪x 2 - x 1, D⟫`.
* `step2a` (`s < 1`): closes all cases via `(-D, Q, 0)` on `0143`, `(-D, -Q, 0)` on `056432`,
  and `(-D, P, Q)` on `0143` at the tie `R = u` (using `(1 - s) * ⟪Q - P, P⟫ = ⟪U, B⟫ - ⟪B, B⟫ < 0`).
* `step2b` (`1 ≤ s`): proves `⟪x 3 - x 6, D⟫ = 0` via `(-D, Q, 0)` on `01463` / `0143` and
  `(-D, -Q, 0)` on `05632` (and `OB6` for `s = 1, R < T`).
* `step3_le` (`1 ≤ s`, `⟪U, D⟫ = 0`, `a ≤ s`): closes via `(-v, -D, Q)` on `12305` (`w > 0`) or `OB6` (`w = 0`).
* `step3_s1` (`s = 1`, `⟪U, D⟫ = 0`, `1 < a`): closes via `(-D, Q - λ • P, 0)` with `λ = (1 + a) / 2` on `0143`.
* `step3_gt` (`1 < s`, `⟪U, D⟫ = 0`, `s < a`): closes via `(-U, B, C)` on `02465`, `021465`, or `01465`.
* `tieHK_lex`: combines all steps into the full T3 theorem.

Note: `Minimality.Type29Far` is imported directly (same workaround as `Type29TieKC` / `Type29TieS1c`).
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.TieHK
open Minimality.H29.Edge34 Minimality.EdgeTie Minimality.SVC Minimality.SVCC Minimality.LexCell

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

private lemma inner_N_neg (N : NF29 x) (L : Lt N a b h c e k s t) (v0 v1 v2 : ℝ) (i : Fin 9) :
    ⟪(s0x_fac29 N.facets).N i, -(v0 • (x 4 - x 1) + v1 • (x 5 - x 1) + v2 • (x 3 - x 1))⟫ =
      N.D ^ 2 * ffp a b h c e k s t v0 v1 v2 i := by
  have hY : -(v0 • (x 4 - x 1) + v1 • (x 5 - x 1) + v2 • (x 3 - x 1)) = Y N v0 v1 v2 := by
    simp only [Y]
  rw [hY]
  have hY' : Y N v0 v1 v2 = (-v0) • (x 4 - x 1) + (-v1) • (x 5 - x 1) + (-v2) • (x 3 - x 1) := by
    simp only [Y]; module
  rw [hY', inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, facing_eq, facing_eq, facing_eq]
  have ha' : N.a0 = -a := by linarith [L.ha]
  have hb' : N.b0 = b := L.hb.symm
  have hh' : N.h0 = h := L.hh.symm
  have hc' : N.a2 = -c := by linarith [L.hc]
  have he' : N.b2 = -e := by linarith [L.he]
  have hk' : N.h2 = k := L.hk.symm
  have hs' : N.s = s := L.hs.symm
  have ht' : N.t = t := L.ht.symm
  fin_cases i
  · simp [slk_012, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_015, ffp, ha', hh', hc', hk']; ring
  · simp [slk_023, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_035, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_124, ffp, hb', hh', he', hk']; ring
  · simp [slk_1456, ffp, hh', hk']; ring
  · simp [slk_234, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_346, ffp, ha', hb', hh', hc', he', hk', hs', ht']; ring
  · simp [slk_356, ffp, ha', hb', hh', hc', he', hk', hs', ht']; ring

private lemma rim021465_contra (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets))
    {v0 v1 v2 : ℝ³}
    (hU : ∀ t ∈ ({0, 1, 5} : Finset (Fin 9)),
      0 < ⟪(s0x_fac29 N.facets).N t, -v0⟫ ∨
      ⟪(s0x_fac29 N.facets).N t, -v0⟫ = 0 ∧
        (0 < ⟪(s0x_fac29 N.facets).N t, -v1⟫ ∨
         ⟪(s0x_fac29 N.facets).N t, -v1⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, -v2⟫))
    (hDn : ∀ t ∈ ({2, 3, 4, 6, 7, 8} : Finset (Fin 9)),
      0 < -⟪(s0x_fac29 N.facets).N t, -v0⟫ ∨
      -⟪(s0x_fac29 N.facets).N t, -v0⟫ = 0 ∧
        (0 < -⟪(s0x_fac29 N.facets).N t, -v1⟫ ∨
         -⟪(s0x_fac29 N.facets).N t, -v1⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N t, -v2⟫))
    (z02 : ⟪x 0, v0⟫ < ⟪x 2, v0⟫)
    (z21 : ⟪x 2, v0⟫ < ⟪x 1, v0⟫ ∨ (⟪x 2, v0⟫ = ⟪x 1, v0⟫ ∧ ⟪x 2, v1⟫ < ⟪x 1, v1⟫))
    (z14 : ⟪x 1, v0⟫ < ⟪x 4, v0⟫)
    (z56 : ⟪x 5, v0⟫ < ⟪x 6, v0⟫) : False := by
  obtain ⟨i, j, l, r', hij, hjl, hlr, hr6, hc⟩ := exists_sep (s0x_fac29 N.facets) hn (k := 6) (by norm_num)
    (c := (![0, 2, 1, 4, 6, 5] : ZMod 6 → Fin 7))
    (by have h : Function.Injective (![0, 2, 1, 4, 6, 5] : Fin 6 → Fin 7) := by decide
        exact h) (U := {0, 1, 5}) (Dn := {2, 3, 4, 6, 7, 8})
    (by unfold S0xCycUD; decide) (-v0) (-v1) (-v2) hU hDn
  have kb : ∀ {a b : ℝ³}, lexKey a (-v0) (-v1) (-v2) ≤ lexKey b (-v0) (-v1) (-v2) →
      ⟪b, v0⟫ ≤ ⟪a, v0⟫ := by
    intro a b h; have := key_base h; rw [inner_neg_right, inner_neg_right] at this; linarith
  have kt : ∀ {a b : ℝ³}, lexKey a (-v0) (-v1) (-v2) ≤ lexKey b (-v0) (-v1) (-v2) →
      ⟪a, v0⟫ = ⟪b, v0⟫ → ⟪b, v1⟫ ≤ ⟪a, v1⟫ := by
    intro a b h he
    have := key_tilt h (by rw [inner_neg_right, inner_neg_right, he])
    rw [inner_neg_right, inner_neg_right] at this; linarith
  have z21_le : ⟪x 2, v0⟫ ≤ ⟪x 1, v0⟫ := z21.elim le_of_lt (fun h => h.1.le)
  have z01 : ⟪x 0, v0⟫ < ⟪x 1, v0⟫ := lt_of_lt_of_le z02 z21_le
  have z04 : ⟪x 0, v0⟫ < ⟪x 4, v0⟫ := lt_trans z01 z14
  have z24 : ⟪x 2, v0⟫ < ⟪x 4, v0⟫ := lt_of_le_of_lt z21_le z14
  have hi5 : i ≤ 5 := by omega
  have hj5 : j ≤ 5 := by omega
  have hl5 : l ≤ 5 := by omega
  have hr5 : r' ≤ 5 := by omega
  interval_cases i <;> interval_cases j <;> interval_cases l <;> interval_cases r'
  all_goals
    first | (exfalso; omega) | skip
  all_goals
    rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have h1 := kb m1; have h2 := kb m2; have h3 := kb m3; have h4 := kb m4
      simp at h1 h2 h3 h4
      rcases z21 with h21 | ⟨heq, htilt⟩
      · linarith
      · first
          | linarith
          | (have ht := key_tilt m1 (by simp; linarith); simp at ht; linarith)
          | (have ht := key_tilt m2 (by simp; linarith); simp at ht; linarith)

/-- **T3 Step 1**: with `v = a • (x 4 - x 1) - b • (x 5 - x 1) = x 3 - x 0`,
    failure of `(-v, Q, 0)` on `1235` and `(-v, -D, -Q)` on `021465` forces
    `⟪D, v⟫ ≤ 0`, `0 < ⟪P, v⟫`, `⟪x 2 - x 1, v⟫ = 0`, and `0 ≤ ⟪x 2 - x 1, D⟫`. -/
theorem step1 (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets))
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hh1 : h = 1) (hk1 : k = 1) (ht1 : t < 1) :
    let v := a • (x 4 - x 1) - b • (x 5 - x 1)
    ⟪x 5 - x 1, v⟫ ≤ 0 ∧ 0 < ⟪x 4 - x 1, v⟫ ∧ ⟪x 2 - x 1, v⟫ = 0 ∧ 0 ≤ ⟪x 2 - x 1, x 5 - x 1⟫ := by
  intro v
  have hD2 : 0 < N.D ^ 2 := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  set P : ℝ³ := x 4 - x 1 with hP_def
  set D : ℝ³ := x 5 - x 1 with hD_def
  set Q : ℝ³ := x 3 - x 1 with hQ_def
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hL_pos : 0 < a - c := by have := H.x0F4; rw [hh1, hk1] at this; linarith only [this]
  have hnv : -v = -(a • (x 4 - x 1) + (-b) • (x 5 - x 1) + (0 : ℝ) • (x 3 - x 1)) := by
    change -(a • (x 4 - x 1) - b • (x 5 - x 1)) = _; module
  have hnD : -D = -((0 : ℝ) • (x 4 - x 1) + (1 : ℝ) • (x 5 - x 1) + (0 : ℝ) • (x 3 - x 1)) := by
    rw [hD_def]; module
  have hnQ : -Q = -((0 : ℝ) • (x 4 - x 1) + (0 : ℝ) • (x 5 - x 1) + (1 : ℝ) • (x 3 - x 1)) := by
    rw [hQ_def]; module
  have hpQ : Q = -((0 : ℝ) • (x 4 - x 1) + (0 : ℝ) • (x 5 - x 1) + (-1 : ℝ) • (x 3 - x 1)) := by
    rw [hQ_def]; module
  have hvv : 0 < ⟪v, v⟫ := by
    have : v ≠ 0 := by
      intro h0
      have hv_eq : x 3 - x 0 = 0 := by
        have : x 3 - x 0 = v := by
          change x 3 - x 0 = a • (x 4 - x 1) - b • (x 5 - x 1)
          rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]
          rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh, hh1]; module
        rwa [this]
      exact N.inj.ne (by decide) (sub_eq_zero.mp hv_eq)
    exact real_inner_self_pos.2 this
  have hvv' : 0 < a * ⟪P, v⟫ - b * ⟪D, v⟫ := by
    have : ⟪v, v⟫ = a * ⟪P, v⟫ - b * ⟪D, v⟫ := by
      change ⟪a • P - b • D, v⟫ = _
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    linarith only [hvv, this]
  have hx2 : x 2 - x 1 = (-c) • P + (-e) • D + Q := by
    rw [hP_def, hD_def, hQ_def, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]
    rw [show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk, hk1]; module
  have hx0 : x 0 - x 1 = (-a) • P + b • D + Q := by
    rw [hP_def, hD_def, hQ_def, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]
    rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh, hh1]; module
  have hx6 : x 6 - x 1 = s • P + t • D := by
    rw [hP_def, hD_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]
    rw [← L.hs, ← L.ht]; module
  have p0v : 0 < ⟪F.N 0, -v⟫ := by
    rw [hF, hnv, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hh1, hk1]
    have : a * (b + e) + -b * (-c + a) = a * e + b * c := by ring
    linarith only [this, hM]
  have p1v : 0 < ⟪F.N 1, -v⟫ := by
    rw [hF, hnv, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hh1]; exact H.ha
  have z2v : ⟪F.N 2, -v⟫ = 0 := by rw [hF, hnv, inner_N_neg N L]; simp [ffp, hh1, hk1]
  have z3v : ⟪F.N 3, -v⟫ = 0 := by rw [hF, hnv, inner_N_neg N L]; simp [ffp, hh1]; right; ring
  have n4v : ⟪F.N 4, -v⟫ < 0 := by
    rw [hF, hnv, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp, hk1]; exact H.hb
  have z5v : ⟪F.N 5, -v⟫ = 0 := by rw [hF, hnv, inner_N_neg N L]; simp [ffp]
  have n6v : ⟪F.N 6, -v⟫ < 0 := by
    rw [hF, hnv, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp, hk1]
    have : (a + 0) * (-e) + -b * (1 + c - 1) = -(a * e + b * c) := by ring
    linarith only [this, hM]
  have n7v : ⟪F.N 7, -v⟫ < 0 := by
    have h7 := H.x0F7; rw [hh1] at h7
    rw [hF, hnv, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; linarith only [h7]
  have n8v : ⟪F.N 8, -v⟫ < 0 := by
    have h8 := H.x0F8; rw [hh1] at h8
    rw [hF, hnv, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; linarith only [h8]
  have p2Q : 0 < ⟪F.N 2, Q⟫ := by
    rw [hF, hpQ, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]; linarith only [hM]
  have p3Q : 0 < ⟪F.N 3, Q⟫ := by
    rw [hF, hpQ, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]; exact H.ha
  have n5Q : ⟪F.N 5, Q⟫ < 0 := by
    rw [hF, hpQ, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]
  -- View 1a: (-v, Q, 0) on rim 1235
  have h1a : ⟪D, v⟫ ≤ 0 ∧ ⟪x 2 - x 1, v⟫ ≤ 0 ∧ 0 ≤ c * ⟪P, v⟫ + e * ⟪D, v⟫ := by
    by_contra hnot
    have hQv_eq : ⟪Q, v⟫ = ⟪x 2 - x 1, v⟫ + c * ⟪P, v⟫ + e * ⟪D, v⟫ := by
      have e2 := congrArg (fun y => ⟪y, v⟫) hx2
      simp only [inner_add_left, real_inner_smul_left] at e2; linarith only [e2]
    have h1235 : ¬ ((⟪x 1, v⟫ ≤ ⟪x 2, v⟫ ∧ ⟪x 3, v⟫ ≤ ⟪x 2, v⟫ ∧ ⟪x 3, v⟫ ≤ ⟪x 5, v⟫ ∧ ⟪x 1, v⟫ ≤ ⟪x 5, v⟫) ∨
        (⟪x 2, v⟫ ≤ ⟪x 1, v⟫ ∧ ⟪x 2, v⟫ ≤ ⟪x 3, v⟫ ∧ ⟪x 5, v⟫ ≤ ⟪x 3, v⟫ ∧ ⟪x 5, v⟫ ≤ ⟪x 1, v⟫)) := by
      by_cases h1 : 0 < ⟪D, v⟫
      · have hP_pos : 0 < ⟪P, v⟫ :=
          pos_of_mul_pos_right (by linarith only [hvv', mul_pos H.hb h1]) H.ha.le
        have h15 : ⟪x 1, v⟫ < ⟪x 5, v⟫ := by rw [hD_def, inner_sub_left] at h1; linarith
        have h23 : ⟪x 2, v⟫ < ⟪x 3, v⟫ := by
          have : 0 < ⟪x 3 - x 2, v⟫ := by
            have e32 : x 3 - x 2 = Q - (x 2 - x 1) := by rw [hQ_def]; abel
            rw [e32, inner_sub_left, hQv_eq]
            linarith only [mul_pos H.hc hP_pos, mul_pos H.he h1]
          rw [inner_sub_left] at this; linarith
        intro h; rcases h with ⟨_, a2, _, _⟩ | ⟨_, _, _, a4⟩ <;> linarith
      · push Not at h1
        by_cases h2 : 0 < ⟪x 2 - x 1, v⟫
        · have h12 : ⟪x 1, v⟫ < ⟪x 2, v⟫ := by rw [inner_sub_left] at h2; linarith
          rcases h1.lt_or_eq with hlt | heq
          · have h51 : ⟪x 5, v⟫ < ⟪x 1, v⟫ := by rw [hD_def, inner_sub_left] at hlt; linarith
            intro h; rcases h with ⟨_, _, _, a4⟩ | ⟨a1, _, _, _⟩ <;> linarith
          · have hP_pos : 0 < ⟪P, v⟫ := by
              rw [heq] at hvv'; exact pos_of_mul_pos_right (by linarith only [hvv']) H.ha.le
            have h23 : ⟪x 2, v⟫ < ⟪x 3, v⟫ := by
              have : 0 < ⟪x 3 - x 2, v⟫ := by
                have e32 : x 3 - x 2 = Q - (x 2 - x 1) := by rw [hQ_def]; abel
                rw [e32, inner_sub_left, hQv_eq, heq]
                linarith only [mul_pos H.hc hP_pos]
              rw [inner_sub_left] at this; linarith
            intro h; rcases h with ⟨_, a2, _, _⟩ | ⟨a1, _, _, _⟩ <;> linarith
        · push Not at h2
          have h3 : c * ⟪P, v⟫ + e * ⟪D, v⟫ < 0 := by
            by_contra hge; push Not at hge; exact hnot ⟨h1, h2, hge⟩
          have h32 : ⟪x 3, v⟫ < ⟪x 2, v⟫ := by
            have : ⟪x 3 - x 2, v⟫ < 0 := by
              have e32 : x 3 - x 2 = Q - (x 2 - x 1) := by rw [hQ_def]; abel
              rw [e32, inner_sub_left, hQv_eq]; linarith only [h3]
            rw [inner_sub_left] at this; linarith
          rcases h1.lt_or_eq with hlt | heq
          · have h51 : ⟪x 5, v⟫ < ⟪x 1, v⟫ := by rw [hD_def, inner_sub_left] at hlt; linarith
            intro h; rcases h with ⟨_, _, _, a4⟩ | ⟨_, a2, _, _⟩ <;> linarith
          · have hP_pos : 0 < ⟪P, v⟫ := by
              rw [heq] at hvv'; exact pos_of_mul_pos_right (by linarith only [hvv']) H.ha.le
            rw [heq] at h3; linarith only [h3, mul_pos H.hc hP_pos]
    obtain ⟨i, j, l, r', hij, hjl, hlr, hr4, hc⟩ := exists_sep F hn (k := 4) (by norm_num)
      (c := (![1, 2, 3, 5] : ZMod 4 → Fin 7))
      (by have h : Function.Injective (![1, 2, 3, 5] : Fin 4 → Fin 7) := by decide
          exact h) (U := {0, 1, 2, 3}) (Dn := {4, 5, 6, 7, 8})
      (by unfold S0xCycUD; decide) (-v) Q 0
      (by
        intro idx hi
        fin_cases idx <;> first
          | exact absurd hi (by decide)
          | exact Or.inl p0v | exact Or.inl p1v
          | exact Or.inr ⟨z2v, Or.inl p2Q⟩ | exact Or.inr ⟨z3v, Or.inl p3Q⟩)
      (by
        intro idx hi
        fin_cases idx <;> first
          | exact absurd hi (by decide)
          | exact Or.inl (neg_pos.2 n4v)
          | exact Or.inr ⟨by rw [neg_eq_zero]; exact z5v, Or.inl (neg_pos.2 n5Q)⟩
          | exact Or.inl (neg_pos.2 n6v) | exact Or.inl (neg_pos.2 n7v) | exact Or.inl (neg_pos.2 n8v))
    have : i = 0 ∧ j = 1 ∧ l = 2 ∧ r' = 3 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl⟩
    rcases hc with hc | hc
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have m1 := key_base m1; have m2 := key_base m2; have m3 := key_base m3; have m4 := key_base m4
      simp at m1 m2 m3 m4
      exact h1235 (Or.inl ⟨m1, m2, m4, m3⟩)
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have m1 := key_base m1; have m2 := key_base m2; have m3 := key_base m3; have m4 := key_base m4
      simp at m1 m2 m3 m4
      exact h1235 (Or.inr ⟨m1, m3, m4, m2⟩)
  obtain ⟨hDv, hz2_le, hce_nn⟩ := h1a
  have hPv : 0 < ⟪P, v⟫ := by
    rcases hDv.lt_or_eq with hlt | heq
    · have : 0 < c * ⟪P, v⟫ := by linarith only [hce_nn, mul_neg_of_pos_of_neg H.he hlt]
      exact pos_of_mul_pos_right this H.hc.le
    · rw [heq] at hvv'; exact pos_of_mul_pos_right (by linarith only [hvv']) H.ha.le
  have hQv_eq : ⟪Q, v⟫ = ⟪x 2 - x 1, v⟫ + c * ⟪P, v⟫ + e * ⟪D, v⟫ := by
    have e2 := congrArg (fun y => ⟪y, v⟫) hx2
    simp only [inner_add_left, real_inner_smul_left] at e2; linarith only [e2]
  have n2Q : ⟪F.N 2, -Q⟫ < 0 := by
    rw [hF, hnQ, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; linarith only [hM]
  have n3D : ⟪F.N 3, -D⟫ < 0 := by
    rw [hF, hnD, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; exact H.ha
  have p5Q : 0 < ⟪F.N 5, -Q⟫ := by
    rw [hF, hnQ, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]
  have z2D : ⟪F.N 2, -D⟫ = 0 := by rw [hF, hnD, inner_N_neg N L]; simp [ffp, hh1, hk1]
  have z5D : ⟪F.N 5, -D⟫ = 0 := by rw [hF, hnD, inner_N_neg N L]; simp [ffp]
  have z02 : ⟪x 0, v⟫ < ⟪x 2, v⟫ := by
    have : 0 < ⟪x 2 - x 0, v⟫ := by
      have e20 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
      rw [e20, inner_sub_left]
      have e0 := congrArg (fun y => ⟪y, v⟫) hx0
      simp only [inner_add_left, real_inner_smul_left] at e0
      linarith only [e0, hQv_eq, mul_pos hL_pos hPv, mul_nonpos_of_nonneg_of_nonpos (add_pos H.hb H.he).le hDv]
    rw [inner_sub_left] at this; linarith
  have z14 : ⟪x 1, v⟫ < ⟪x 4, v⟫ := by rw [hP_def, inner_sub_left] at hPv; linarith
  have z56 : ⟪x 5, v⟫ < ⟪x 6, v⟫ := by
    have : 0 < ⟪x 6 - x 5, v⟫ := by
      have e65 : x 6 - x 5 = (x 6 - x 1) - D := by rw [hD_def]; abel
      rw [e65, hx6, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linarith only [mul_pos H.hs hPv, mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 ht1).le hDv]
    rw [inner_sub_left] at this; linarith
  have hU_021465 : ∀ t ∈ ({0, 1, 5} : Finset (Fin 9)),
      0 < ⟪F.N t, -v⟫ ∨ ⟪F.N t, -v⟫ = 0 ∧ (0 < ⟪F.N t, -D⟫ ∨ ⟪F.N t, -D⟫ = 0 ∧ 0 < ⟪F.N t, -Q⟫) := by
    intro idx hi
    fin_cases idx <;> first
      | exact absurd hi (by decide)
      | exact Or.inl p0v | exact Or.inl p1v | exact Or.inr ⟨z5v, Or.inr ⟨z5D, p5Q⟩⟩
  have hDn_021465 : ∀ t ∈ ({2, 3, 4, 6, 7, 8} : Finset (Fin 9)),
      0 < -⟪F.N t, -v⟫ ∨ -⟪F.N t, -v⟫ = 0 ∧ (0 < -⟪F.N t, -D⟫ ∨ -⟪F.N t, -D⟫ = 0 ∧ 0 < -⟪F.N t, -Q⟫) := by
    intro idx hi
    fin_cases idx <;> first
      | exact absurd hi (by decide)
      | exact Or.inr ⟨by rw [neg_eq_zero]; exact z2v, Or.inr ⟨by rw [neg_eq_zero]; exact z2D, neg_pos.2 n2Q⟩⟩
      | exact Or.inr ⟨by rw [neg_eq_zero]; exact z3v, Or.inl (neg_pos.2 n3D)⟩
      | exact Or.inl (neg_pos.2 n4v) | exact Or.inl (neg_pos.2 n6v)
      | exact Or.inl (neg_pos.2 n7v) | exact Or.inl (neg_pos.2 n8v)
  have hz2_ge : 0 ≤ ⟪x 2 - x 1, v⟫ := by
    by_contra hz2_lt; push Not at hz2_lt
    exact rim021465_contra N hn hU_021465 hDn_021465 z02
      (Or.inl (by rw [inner_sub_left] at hz2_lt; linarith)) z14 z56
  have hz2_eq : ⟪x 2 - x 1, v⟫ = 0 := le_antisymm hz2_le hz2_ge
  have hx2D : 0 ≤ ⟪x 2 - x 1, D⟫ := by
    by_contra hlt; push Not at hlt
    exact rim021465_contra N hn hU_021465 hDn_021465 z02
      (Or.inr ⟨by rw [inner_sub_left] at hz2_eq; linarith, by rw [inner_sub_left] at hlt; linarith⟩) z14 z56
  exact ⟨hDv, hPv, hz2_eq, hx2D⟩

/-- **T3 Step 2a (`s < 1`)**: closes all cases via `(-D, Q, 0)` on `0143`,
    `(-D, -Q, 0)` on `056432`, and `(-D, P, Q)` on `0143` at the tie `R = u`. -/
theorem step2a (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (hOB : OB6 x)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hh1 : h = 1) (hk1 : k = 1) (hs1 : s < 1)
    (hDv : ⟪x 5 - x 1, a • (x 4 - x 1) - b • (x 5 - x 1)⟫ ≤ 0)
    (hx2D : 0 ≤ ⟪x 2 - x 1, x 5 - x 1⟫) : False := by
  have hD2 : 0 < N.D ^ 2 := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  set P : ℝ³ := x 4 - x 1 with hP_def
  set D : ℝ³ := x 5 - x 1 with hD_def
  set Q : ℝ³ := x 3 - x 1 with hQ_def
  have hDD : 0 < ⟪D, D⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hL_pos : 0 < a - c := by have := H.x0F4; rw [hh1, hk1] at this; linarith only [this]
  have hx0 : x 0 - x 1 = (-a) • P + b • D + Q := by
    rw [hP_def, hD_def, hQ_def, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]
    rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh, hh1]; module
  have hx2 : x 2 - x 1 = (-c) • P + (-e) • D + Q := by
    rw [hP_def, hD_def, hQ_def, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]
    rw [show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk, hk1]; module
  have hx6 : x 6 - x 1 = s • P + t • D := by
    rw [hP_def, hD_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]
    rw [← L.hs, ← L.ht]; module
  have hPD_le : ⟪P, D⟫ ≤ (b / a) * ⟪D, D⟫ := by
    have : a * ⟪P, D⟫ - b * ⟪D, D⟫ ≤ 0 := by
      have e' := hDv
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm P D] at e'
      linarith only [e']
    rw [div_mul_eq_mul_div, le_div_iff₀ H.ha]; linarith only [this]
  have hba_lt : b / a < (1 - t) / s := by
    have h8 := H.x0F8; rw [hh1] at h8
    rw [div_lt_div_iff₀ H.ha H.hs]; linarith only [h8]
  have hPD_lt : s * ⟪P, D⟫ < (1 - t) * ⟪D, D⟫ := by
    have : ⟪P, D⟫ < ((1 - t) / s) * ⟪D, D⟫ :=
      lt_of_le_of_lt hPD_le (mul_lt_mul_of_pos_right hba_lt hDD)
    have h' : s * (((1 - t) / s) * ⟪D, D⟫) = (1 - t) * ⟪D, D⟫ := by field_simp [H.hs.ne']
    nlinarith only [this, h', H.hs]
  have hT_lt : ⟪x 6 - x 1, D⟫ < ⟪D, D⟫ := by
    rw [hx6, inner_add_left, real_inner_smul_left, real_inner_smul_left]; linarith only [hPD_lt]
  have hQD_eq : ⟪Q, D⟫ = ⟪x 2 - x 1, D⟫ + c * ⟪P, D⟫ + e * ⟪D, D⟫ := by
    have e2 := congrArg (fun y => ⟪y, D⟫) hx2
    simp only [inner_add_left, real_inner_smul_left] at e2; linarith only [e2]
  have z0_gt_z2 : ⟪x 2, D⟫ < ⟪x 0, D⟫ := by
    have : 0 < ⟪x 0 - x 2, D⟫ := by
      have e02 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
      rw [e02, inner_sub_left, hx0, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, hQD_eq]
      have h2 : (a - c) * ⟪P, D⟫ ≤ (a - c) * ((b / a) * ⟪D, D⟫) :=
        mul_le_mul_of_nonneg_left hPD_le hL_pos.le
      have h3 : (a - c) * (b / a) < b + e := by
        have : (a - c) * (b / a) = b - b * c / a := by field_simp [H.ha.ne']
        rw [this]; linarith only [H.he, div_pos (mul_pos H.hb H.hc) H.ha]
      linarith only [h2, mul_lt_mul_of_pos_right h3 hDD]
    rw [inner_sub_left] at this; linarith
  have z1_le_z2 : ⟪x 1, D⟫ ≤ ⟪x 2, D⟫ := by rw [inner_sub_left] at hx2D; linarith
  have z10 : ⟪x 1, D⟫ < ⟪x 0, D⟫ := lt_of_le_of_lt z1_le_z2 z0_gt_z2
  have hnD : -D = -((0 : ℝ) • (x 4 - x 1) + (1 : ℝ) • (x 5 - x 1) + (0 : ℝ) • (x 3 - x 1)) := by
    rw [hD_def]; module
  have hpP : P = -((-1 : ℝ) • (x 4 - x 1) + (0 : ℝ) • (x 5 - x 1) + (0 : ℝ) • (x 3 - x 1)) := by
    rw [hP_def]; module
  have hnQ : -Q = -((0 : ℝ) • (x 4 - x 1) + (0 : ℝ) • (x 5 - x 1) + (1 : ℝ) • (x 3 - x 1)) := by
    rw [hQ_def]; module
  have hpQ : Q = -((0 : ℝ) • (x 4 - x 1) + (0 : ℝ) • (x 5 - x 1) + (-1 : ℝ) • (x 3 - x 1)) := by
    rw [hQ_def]; module
  have p0D : 0 < ⟪F.N 0, -D⟫ := by
    rw [hF, hnD, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hh1, hk1]; linarith only [hL_pos]
  have z1D : ⟪F.N 1, -D⟫ = 0 := by rw [hF, hnD, inner_N_neg N L]; simp [ffp]
  have z2D : ⟪F.N 2, -D⟫ = 0 := by rw [hF, hnD, inner_N_neg N L]; simp [ffp, hh1, hk1]
  have n3D : ⟪F.N 3, -D⟫ < 0 := by
    rw [hF, hnD, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; exact H.ha
  have p4D : 0 < ⟪F.N 4, -D⟫ := by
    rw [hF, hnD, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hk1]
  have z5D : ⟪F.N 5, -D⟫ = 0 := by rw [hF, hnD, inner_N_neg N L]; simp [ffp]
  have p6D : 0 < ⟪F.N 6, -D⟫ := by
    rw [hF, hnD, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hk1]; exact H.hc
  have n7D : ⟪F.N 7, -D⟫ < 0 := by
    rw [hF, hnD, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; linarith only [hs1]
  have n8D : ⟪F.N 8, -D⟫ < 0 := by
    rw [hF, hnD, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; exact H.hs
  have p1nQ : 0 < ⟪F.N 1, -Q⟫ := by
    rw [hF, hnQ, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]; exact H.ha
  have p2Q : 0 < ⟪F.N 2, Q⟫ := by
    rw [hF, hpQ, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]; linarith only [hM]
  have p5nQ : 0 < ⟪F.N 5, -Q⟫ := by
    rw [hF, hnQ, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]
  have n1Q : ⟪F.N 1, Q⟫ < 0 := by rw [← neg_pos, ← inner_neg_right]; exact p1nQ
  have n5Q : ⟪F.N 5, Q⟫ < 0 := by rw [← neg_pos, ← inner_neg_right]; exact p5nQ
  have rim0143 : ∀ {v1 v2 : ℝ³},
      (0 < -⟪F.N 1, v1⟫ ∨ -⟪F.N 1, v1⟫ = 0 ∧ 0 < -⟪F.N 1, v2⟫) →
      (0 < ⟪F.N 2, v1⟫ ∨ ⟪F.N 2, v1⟫ = 0 ∧ 0 < ⟪F.N 2, v2⟫) →
      (0 < -⟪F.N 5, v1⟫ ∨ -⟪F.N 5, v1⟫ = 0 ∧ 0 < -⟪F.N 5, v2⟫) →
      (⟪x 4, D⟫ < ⟪x 1, D⟫ ∨ ⟪x 4, D⟫ < ⟪x 3, D⟫ ∨ (⟪x 4, D⟫ = ⟪x 3, D⟫ ∧ ⟪x 3, v1⟫ < ⟪x 4, v1⟫)) → False := by
    intro v1 v2 h1 h2 h5 hz
    obtain ⟨i, j, l, r', hij, hjl, hlr, hr4, hc⟩ := exists_sep F hn (k := 4) (by norm_num)
      (c := (![0, 1, 4, 3] : ZMod 4 → Fin 7))
      (by have h : Function.Injective (![0, 1, 4, 3] : Fin 4 → Fin 7) := by decide
          exact h) (U := {0, 2, 4, 6}) (Dn := {1, 3, 5, 7, 8})
      (by unfold S0xCycUD; decide) (-D) v1 v2
      (by
        intro idx hi
        fin_cases idx <;> first
          | exact absurd hi (by decide)
          | exact Or.inl p0D
          | exact (by rcases h2 with hlt | ⟨heq, hv⟩; exact Or.inr ⟨z2D, Or.inl hlt⟩; exact Or.inr ⟨z2D, Or.inr ⟨heq, hv⟩⟩)
          | exact Or.inl p4D | exact Or.inl p6D)
      (by
        intro idx hi
        fin_cases idx <;> first
          | exact absurd hi (by decide)
          | exact (by rcases h1 with hlt | ⟨heq, hv⟩
                      · exact Or.inr ⟨by rw [neg_eq_zero]; exact z1D, Or.inl hlt⟩
                      · exact Or.inr ⟨by rw [neg_eq_zero]; exact z1D, Or.inr ⟨heq, hv⟩⟩)
          | exact Or.inl (neg_pos.2 n3D)
          | exact (by rcases h5 with hlt | ⟨heq, hv⟩
                      · exact Or.inr ⟨by rw [neg_eq_zero]; exact z5D, Or.inl hlt⟩
                      · exact Or.inr ⟨by rw [neg_eq_zero]; exact z5D, Or.inr ⟨heq, hv⟩⟩)
          | exact Or.inl (neg_pos.2 n7D) | exact Or.inl (neg_pos.2 n8D))
    have : i = 0 ∧ j = 1 ∧ l = 2 ∧ r' = 3 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl⟩
    rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have h1 := key_base m1; have h2 := key_base m2; have h3 := key_base m3; have h4 := key_base m4
      simp at h1 h2 h3 h4
      rcases hz with hlt | hlt | ⟨heq, htilt⟩
      · linarith
      · linarith
      · first
          | linarith
          | (have ht := key_tilt m3 (by simp; linarith); simp at ht; linarith)
          | (have ht := key_tilt m4 (by simp; linarith); simp at ht; linarith)
  by_cases hbranch : ⟪P, D⟫ < 0 ∨ ⟪P, D⟫ < ⟪Q, D⟫
  · refine rim0143 (v1 := Q) (v2 := 0) (Or.inl (by linarith only [n1Q]))
      (Or.inl p2Q) (Or.inl (by linarith only [n5Q])) ?_
    rcases hbranch with h1 | h2
    · left; rw [hP_def, inner_sub_left] at h1; linarith
    · right; left; rw [hP_def, hQ_def, inner_sub_left, inner_sub_left] at h2; linarith
  · push Not at hbranch
    obtain ⟨hPD_nn, hQD_le⟩ := hbranch
    rcases hQD_le.lt_or_eq with hlt | heq
    · -- 0 ≤ u ∧ R < u: view (-D, -Q, 0) on rim 056432
      have z64 : ⟪x 4, D⟫ < ⟪x 6, D⟫ := by
        have : 0 < ⟪x 6 - x 4, D⟫ := by
          have e64 : x 6 - x 4 = (x 6 - x 1) - P := by rw [hP_def]; abel
          rw [e64, hx6, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
          have h7 := H.x0F7; rw [hh1] at h7
          have h1 : 0 < t * ⟪D, D⟫ - (1 - s) * ⟪P, D⟫ := by
            have h1' : (1 - s) * (b / a) < t := by
              have : (1 - s) * b < t * a := by linarith only [h7]
              rw [show (1 - s) * (b / a) = ((1 - s) * b) / a by ring, div_lt_iff₀ H.ha]
              linarith only [this]
            have h2' : (1 - s) * ⟪P, D⟫ ≤ (1 - s) * ((b / a) * ⟪D, D⟫) :=
              mul_le_mul_of_nonneg_left hPD_le (sub_pos.2 hs1).le
            have h3' : (1 - s) * ((b / a) * ⟪D, D⟫) < t * ⟪D, D⟫ := by
              rw [← mul_assoc]; exact mul_lt_mul_of_pos_right h1' hDD
            linarith only [h2', h3']
          linarith only [h1]
        rw [inner_sub_left] at this; linarith
      have z56 : ⟪x 6, D⟫ < ⟪x 5, D⟫ := by
        have hT' : ⟪x 6, D⟫ - ⟪x 1, D⟫ < ⟪x 5, D⟫ - ⟪x 1, D⟫ := by
          rw [← inner_sub_left, ← inner_sub_left]; exact hT_lt
        linarith only [hT']
      have z43 : ⟪x 3, D⟫ < ⟪x 4, D⟫ := by
        rw [hP_def, hQ_def, inner_sub_left, inner_sub_left] at hlt; linarith
      have z32 : ⟪x 2, D⟫ < ⟪x 3, D⟫ := by
        have : 0 < ⟪x 3 - x 2, D⟫ := by
          have e32 : x 3 - x 2 = Q - (x 2 - x 1) := by rw [hQ_def]; abel
          rw [e32, inner_sub_left, hQD_eq]
          linarith only [mul_nonneg H.hc.le hPD_nn, mul_pos H.he hDD]
        rw [inner_sub_left] at this; linarith
      have n2Q : ⟪F.N 2, -Q⟫ < 0 := by rw [inner_neg_right]; linarith only [p2Q]
      obtain ⟨i, j, l, r', hij, hjl, hlr, hr6, hc⟩ := exists_sep F hn (k := 6) (by norm_num)
        (c := (![0, 5, 6, 4, 3, 2] : ZMod 6 → Fin 7))
        (by have h : Function.Injective (![0, 5, 6, 4, 3, 2] : Fin 6 → Fin 7) := by decide
            exact h) (U := {0, 1, 4, 5, 6}) (Dn := {2, 3, 7, 8})
        (by unfold S0xCycUD; decide) (-D) (-Q) 0
        (by
          intro idx hi
          fin_cases idx <;> first
            | exact absurd hi (by decide)
            | exact Or.inl p0D | exact Or.inr ⟨z1D, Or.inl p1nQ⟩
            | exact Or.inl p4D | exact Or.inr ⟨z5D, Or.inl p5nQ⟩ | exact Or.inl p6D)
        (by
          intro idx hi
          fin_cases idx <;> first
            | exact absurd hi (by decide)
            | exact Or.inr ⟨by rw [neg_eq_zero]; exact z2D, Or.inl (neg_pos.2 n2Q)⟩
            | exact Or.inl (neg_pos.2 n3D)
            | exact Or.inl (neg_pos.2 n7D) | exact Or.inl (neg_pos.2 n8D))
      have hi5 : i ≤ 5 := by omega
      have hj5 : j ≤ 5 := by omega
      have hl5 : l ≤ 5 := by omega
      have hr5 : r' ≤ 5 := by omega
      interval_cases i <;> interval_cases j <;> interval_cases l <;> interval_cases r' <;>
        try (exfalso; omega)
      all_goals
        rcases hc with hc | hc <;>
        · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
          have m1 := key_base m1; have m2 := key_base m2; have m3 := key_base m3; have m4 := key_base m4
          simp at m1 m2 m3 m4; linarith
    · -- Tie R = u: (1 - s) * ⟪Q - P, P⟫ = ⟪U, B⟫ - ⟪B, B⟫ < 0, view (-D, P, Q) on 0143
      have hFD : ⟪Q - P, D⟫ = 0 := by rw [inner_sub_left]; linarith only [heq]
      have hB_eq : x 4 - x 6 = (1 - s) • P - t • D := by
        rw [hP_def, hD_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]
        rw [← L.hs, ← L.ht]; module
      have hFP_neg : ⟪Q - P, P⟫ < 0 := by
        have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
        have hUB : ⟪x 3 - x 6, x 4 - x 6⟫ ≤ 0 := hOB.1
        have hQP_eq : Q - P = (x 3 - x 6) - (x 4 - x 6) := by rw [hQ_def, hP_def]; abel
        have heq_B : (1 - s) * ⟪Q - P, P⟫ = ⟪x 3 - x 6, x 4 - x 6⟫ - ⟪x 4 - x 6, x 4 - x 6⟫ := by
          have eB := congrArg (fun y => ⟪Q - P, y⟫) hB_eq
          simp only [inner_sub_right, real_inner_smul_right, hFD, mul_zero, sub_zero] at eB
          have eL : ⟪Q - P, x 4 - x 6⟫ = ⟪x 3 - x 6, x 4 - x 6⟫ - ⟪x 4 - x 6, x 4 - x 6⟫ := by
            rw [hQP_eq, inner_sub_left]
          rw [inner_sub_right] at eL; linarith only [eL, eB]
        exact neg_of_mul_neg_right (by linarith only [heq_B, hUB, hBB]) (sub_pos.2 hs1).le
      have n1P : ⟪F.N 1, P⟫ < 0 := by
        rw [hF, hpP, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp, hh1]
      have z2P : ⟪F.N 2, P⟫ = 0 := by rw [hF, hpP, inner_N_neg N L]; simp [ffp, hh1, hk1]
      have z5P : ⟪F.N 5, P⟫ = 0 := by rw [hF, hpP, inner_N_neg N L]; simp [ffp]
      refine rim0143 (v1 := P) (v2 := Q)
        (Or.inl (by linarith only [n1P]))
        (Or.inr ⟨z2P, p2Q⟩)
        (Or.inr ⟨by rw [neg_eq_zero]; exact z5P, by linarith only [n5Q]⟩)
        (Or.inr (Or.inr ⟨by rw [hP_def, hQ_def, inner_sub_left, inner_sub_left] at heq; linarith,
          by rw [hQ_def, hP_def, show x 3 - x 1 - (x 4 - x 1) = x 3 - x 4 by abel, inner_sub_left] at hFP_neg; linarith⟩))

/-- **T3 Step 2b (`1 ≤ s`)**: closes `R > T` via `(-D, Q, 0)` on `01463` / `0143` and
    `R < T` via `(-D, -Q, 0)` on `05632` (or `OB6` if `s = 1`), leaving `⟪U, D⟫ = 0`. -/
theorem step2b (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (hOB : OB6 x)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hh1 : h = 1) (hk1 : k = 1) (hs1 : 1 ≤ s)
    (hDv : ⟪x 5 - x 1, a • (x 4 - x 1) - b • (x 5 - x 1)⟫ ≤ 0)
    (hx2D : 0 ≤ ⟪x 2 - x 1, x 5 - x 1⟫) :
    ⟪x 3 - x 6, x 5 - x 1⟫ = 0 := by
  have hD2 : 0 < N.D ^ 2 := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  set P : ℝ³ := x 4 - x 1 with hP_def
  set D : ℝ³ := x 5 - x 1 with hD_def
  set Q : ℝ³ := x 3 - x 1 with hQ_def
  have hDD : 0 < ⟪D, D⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hL_pos : 0 < a - c := by have := H.x0F4; rw [hh1, hk1] at this; linarith only [this]
  have hx0 : x 0 - x 1 = (-a) • P + b • D + Q := by
    rw [hP_def, hD_def, hQ_def, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]
    rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh, hh1]; module
  have hx2 : x 2 - x 1 = (-c) • P + (-e) • D + Q := by
    rw [hP_def, hD_def, hQ_def, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]
    rw [show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk, hk1]; module
  have hx6 : x 6 - x 1 = s • P + t • D := by
    rw [hP_def, hD_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]
    rw [← L.hs, ← L.ht]; module
  have hPD_le : ⟪P, D⟫ ≤ (b / a) * ⟪D, D⟫ := by
    have : a * ⟪P, D⟫ - b * ⟪D, D⟫ ≤ 0 := by
      have e' := hDv
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm P D] at e'
      linarith only [e']
    rw [div_mul_eq_mul_div, le_div_iff₀ H.ha]; linarith only [this]
  have hba_lt : b / a < (1 - t) / s := by
    have h8 := H.x0F8; rw [hh1] at h8
    rw [div_lt_div_iff₀ H.ha H.hs]; linarith only [h8]
  have hPD_lt : s * ⟪P, D⟫ < (1 - t) * ⟪D, D⟫ := by
    have : ⟪P, D⟫ < ((1 - t) / s) * ⟪D, D⟫ :=
      lt_of_le_of_lt hPD_le (mul_lt_mul_of_pos_right hba_lt hDD)
    have h' : s * (((1 - t) / s) * ⟪D, D⟫) = (1 - t) * ⟪D, D⟫ := by field_simp [H.hs.ne']
    nlinarith only [this, h', H.hs]
  have hT_lt : ⟪x 6 - x 1, D⟫ < ⟪D, D⟫ := by
    rw [hx6, inner_add_left, real_inner_smul_left, real_inner_smul_left]; linarith only [hPD_lt]
  have hQD_eq : ⟪Q, D⟫ = ⟪x 2 - x 1, D⟫ + c * ⟪P, D⟫ + e * ⟪D, D⟫ := by
    have e2 := congrArg (fun y => ⟪y, D⟫) hx2
    simp only [inner_add_left, real_inner_smul_left] at e2; linarith only [e2]
  have z0_gt_z2 : ⟪x 2, D⟫ < ⟪x 0, D⟫ := by
    have : 0 < ⟪x 0 - x 2, D⟫ := by
      have e02 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
      rw [e02, inner_sub_left, hx0, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, hQD_eq]
      have h2 : (a - c) * ⟪P, D⟫ ≤ (a - c) * ((b / a) * ⟪D, D⟫) :=
        mul_le_mul_of_nonneg_left hPD_le hL_pos.le
      have h3 : (a - c) * (b / a) < b + e := by
        have : (a - c) * (b / a) = b - b * c / a := by field_simp [H.ha.ne']
        rw [this]; linarith only [H.he, div_pos (mul_pos H.hb H.hc) H.ha]
      linarith only [h2, mul_lt_mul_of_pos_right h3 hDD]
    rw [inner_sub_left] at this; linarith
  have z1_le_z2 : ⟪x 1, D⟫ ≤ ⟪x 2, D⟫ := by rw [inner_sub_left] at hx2D; linarith
  have z10 : ⟪x 1, D⟫ < ⟪x 0, D⟫ := lt_of_le_of_lt z1_le_z2 z0_gt_z2
  have hnD : -D = -((0 : ℝ) • (x 4 - x 1) + (1 : ℝ) • (x 5 - x 1) + (0 : ℝ) • (x 3 - x 1)) := by
    rw [hD_def]; module
  have hpQ : Q = -((0 : ℝ) • (x 4 - x 1) + (0 : ℝ) • (x 5 - x 1) + (-1 : ℝ) • (x 3 - x 1)) := by
    rw [hQ_def]; module
  have hnQ : -Q = -((0 : ℝ) • (x 4 - x 1) + (0 : ℝ) • (x 5 - x 1) + (1 : ℝ) • (x 3 - x 1)) := by
    rw [hQ_def]; module
  have p0D : 0 < ⟪F.N 0, -D⟫ := by
    rw [hF, hnD, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hh1, hk1]; linarith only [hL_pos]
  have z1D : ⟪F.N 1, -D⟫ = 0 := by rw [hF, hnD, inner_N_neg N L]; simp [ffp]
  have z2D : ⟪F.N 2, -D⟫ = 0 := by rw [hF, hnD, inner_N_neg N L]; simp [ffp, hh1, hk1]
  have n3D : ⟪F.N 3, -D⟫ < 0 := by
    rw [hF, hnD, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; exact H.ha
  have p4D : 0 < ⟪F.N 4, -D⟫ := by
    rw [hF, hnD, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hk1]
  have z5D : ⟪F.N 5, -D⟫ = 0 := by rw [hF, hnD, inner_N_neg N L]; simp [ffp]
  have p6D : 0 < ⟪F.N 6, -D⟫ := by
    rw [hF, hnD, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hk1]; exact H.hc
  have h7D : ⟪F.N 7, -D⟫ = N.D ^ 2 * (s - 1) := by
    rw [hF, hnD, inner_N_neg N L]; simp only [ffp, Fin.isValue, Matrix.cons_val]; ring
  have n8D : ⟪F.N 8, -D⟫ < 0 := by
    rw [hF, hnD, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; exact H.hs
  have p1nQ : 0 < ⟪F.N 1, -Q⟫ := by
    rw [hF, hnQ, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]; exact H.ha
  have p2Q : 0 < ⟪F.N 2, Q⟫ := by
    rw [hF, hpQ, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]; linarith only [hM]
  have p5nQ : 0 < ⟪F.N 5, -Q⟫ := by
    rw [hF, hnQ, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]
  have p7Q : 0 < ⟪F.N 7, Q⟫ := by
    rw [hF, hpQ, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]; exact H.ht
  have p1Q' : 0 < -⟪F.N 1, Q⟫ := by rw [← inner_neg_right]; exact p1nQ
  have p5Q' : 0 < -⟪F.N 5, Q⟫ := by rw [← inner_neg_right]; exact p5nQ
  have n2nQ : 0 < -⟪F.N 2, -Q⟫ := by rw [inner_neg_right, neg_neg]; exact p2Q
  rcases lt_trichotomy ⟪x 3 - x 6, D⟫ 0 with hlt | heq | hgt
  · rcases hs1.lt_or_eq with hs_gt | hs_eq
    · have z56 : ⟪x 6, D⟫ < ⟪x 5, D⟫ := by
        have hT' : ⟪x 6, D⟫ - ⟪x 1, D⟫ < ⟪x 5, D⟫ - ⟪x 1, D⟫ := by
          rw [← inner_sub_left, ← inner_sub_left]; exact hT_lt
        linarith only [hT']
      have z36 : ⟪x 3, D⟫ < ⟪x 6, D⟫ := by rw [inner_sub_left] at hlt; linarith
      have p7D : 0 < ⟪F.N 7, -D⟫ := by rw [h7D]; exact mul_pos hD2 (sub_pos.2 hs_gt)
      obtain ⟨i, j, l, r', hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
        (c := (![0, 5, 6, 3, 2] : ZMod 5 → Fin 7))
        (by have h : Function.Injective (![0, 5, 6, 3, 2] : Fin 5 → Fin 7) := by decide
            exact h) (U := {0, 1, 4, 5, 6, 7}) (Dn := {2, 3, 8})
        (by unfold S0xCycUD; decide) (-D) (-Q) 0
        (by
          intro idx hi
          fin_cases idx <;> first
            | exact absurd hi (by decide)
            | exact Or.inl p0D | exact Or.inr ⟨z1D, Or.inl p1nQ⟩
            | exact Or.inl p4D | exact Or.inr ⟨z5D, Or.inl p5nQ⟩ | exact Or.inl p6D | exact Or.inl p7D)
        (by
          intro idx hi
          fin_cases idx <;> first
            | exact absurd hi (by decide)
            | exact Or.inr ⟨by rw [neg_eq_zero]; exact z2D, Or.inl n2nQ⟩
            | exact Or.inl (neg_pos.2 n3D) | exact Or.inl (neg_pos.2 n8D))
      have hi4 : i ≤ 4 := by omega
      have hj4 : j ≤ 4 := by omega
      have hl4 : l ≤ 4 := by omega
      have hr4 : r' ≤ 4 := by omega
      interval_cases i <;> interval_cases j <;> interval_cases l <;> interval_cases r' <;>
        try (exfalso; omega)
      all_goals
        rcases hc with hc | hc <;>
        · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
          have m1 := key_base m1; have m2 := key_base m2; have m3 := key_base m3; have m4 := key_base m4
          simp at m1 m2 m3 m4; linarith
    · exfalso
      have hB_eq : x 4 - x 6 = (-t) • D := by
        rw [hD_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]
        rw [← L.hs, ← hs_eq, ← L.ht]; module
      have hUB := hOB.1
      rw [hB_eq, real_inner_smul_right] at hUB
      linarith only [hUB, mul_pos H.ht (neg_pos.2 hlt)]
  · exact heq
  · exfalso
    have z63 : ⟪x 6, D⟫ < ⟪x 3, D⟫ := by rw [inner_sub_left] at hgt; linarith
    have z46_or_41 : ⟪x 4, D⟫ < ⟪x 1, D⟫ ∨ ⟪x 4, D⟫ < ⟪x 6, D⟫ := by
      rcases lt_or_ge ⟪P, D⟫ 0 with hneg | hnn
      · left; rw [hP_def, inner_sub_left] at hneg; linarith
      · right
        have : 0 < ⟪x 6 - x 4, D⟫ := by
          have e64 : x 6 - x 4 = (x 6 - x 1) - P := by rw [hP_def]; abel
          rw [e64, hx6, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
          linarith only [mul_nonneg (sub_nonneg.2 hs1) hnn, mul_pos H.ht hDD]
        rw [inner_sub_left] at this; linarith
    rcases hs1.lt_or_eq with hs_gt | hs_eq
    · have p7D : 0 < ⟪F.N 7, -D⟫ := by rw [h7D]; exact mul_pos hD2 (sub_pos.2 hs_gt)
      obtain ⟨i, j, l, r', hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
        (c := (![0, 1, 4, 6, 3] : ZMod 5 → Fin 7))
        (by have h : Function.Injective (![0, 1, 4, 6, 3] : Fin 5 → Fin 7) := by decide
            exact h) (U := {0, 2, 4, 6, 7}) (Dn := {1, 3, 5, 8})
        (by unfold S0xCycUD; decide) (-D) Q 0
        (by
          intro idx hi
          fin_cases idx <;> first
            | exact absurd hi (by decide)
            | exact Or.inl p0D | exact Or.inr ⟨z2D, Or.inl p2Q⟩
            | exact Or.inl p4D | exact Or.inl p6D | exact Or.inl p7D)
        (by
          intro idx hi
          fin_cases idx <;> first
            | exact absurd hi (by decide)
            | exact Or.inr ⟨by rw [neg_eq_zero]; exact z1D, Or.inl p1Q'⟩
            | exact Or.inl (neg_pos.2 n3D)
            | exact Or.inr ⟨by rw [neg_eq_zero]; exact z5D, Or.inl p5Q'⟩
            | exact Or.inl (neg_pos.2 n8D))
      have hi4 : i ≤ 4 := by omega
      have hj4 : j ≤ 4 := by omega
      have hl4 : l ≤ 4 := by omega
      have hr4 : r' ≤ 4 := by omega
      interval_cases i <;> interval_cases j <;> interval_cases l <;> interval_cases r' <;>
        try (exfalso; omega)
      all_goals
        rcases hc with hc | hc <;>
        · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
          have m1 := key_base m1; have m2 := key_base m2; have m3 := key_base m3; have m4 := key_base m4
          simp at m1 m2 m3 m4
          rcases z46_or_41 with h41 | h46 <;> linarith
    · have z7D : ⟪F.N 7, -D⟫ = 0 := by rw [h7D, ← hs_eq]; ring
      obtain ⟨i, j, l, r', hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
        (c := (![0, 1, 4, 6, 3] : ZMod 5 → Fin 7))
        (by have h : Function.Injective (![0, 1, 4, 6, 3] : Fin 5 → Fin 7) := by decide
            exact h) (U := {0, 2, 4, 6, 7}) (Dn := {1, 3, 5, 8})
        (by unfold S0xCycUD; decide) (-D) Q 0
        (by
          intro idx hi
          fin_cases idx <;> first
            | exact absurd hi (by decide)
            | exact Or.inl p0D | exact Or.inr ⟨z2D, Or.inl p2Q⟩ | exact Or.inl p4D
            | exact Or.inl p6D | exact Or.inr ⟨z7D, Or.inl p7Q⟩)
        (by
          intro idx hi
          fin_cases idx <;> first
            | exact absurd hi (by decide)
            | exact Or.inr ⟨by rw [neg_eq_zero]; exact z1D, Or.inl p1Q'⟩
            | exact Or.inl (neg_pos.2 n3D)
            | exact Or.inr ⟨by rw [neg_eq_zero]; exact z5D, Or.inl p5Q'⟩
            | exact Or.inl (neg_pos.2 n8D))
      have hi4 : i ≤ 4 := by omega
      have hj4 : j ≤ 4 := by omega
      have hl4 : l ≤ 4 := by omega
      have hr4 : r' ≤ 4 := by omega
      interval_cases i <;> interval_cases j <;> interval_cases l <;> interval_cases r' <;>
        first | (exfalso; omega) | skip
      all_goals
        rcases hc with hc | hc <;>
        · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
          have m1 := key_base m1; have m2 := key_base m2; have m3 := key_base m3; have m4 := key_base m4
          simp at m1 m2 m3 m4
          rcases z46_or_41 with h41 | h46 <;> linarith

end geom

section step3
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- **T3 Step 3 (`a ≤ s`)**: with `1 ≤ s` and `⟪U, D⟫ = 0`, if `a ≤ s` then
    `w > 0` closes via `(-v, -D, Q)` on rim `12305`, and `w = 0` contradicts `⟪U, P⟫ ≥ 0`. -/
theorem step3_le (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (hOB : OB6 x)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hh1 : h = 1) (hk1 : k = 1) (_hs1 : 1 ≤ s) (has : a ≤ s)
    (hUD : ⟪x 3 - x 6, x 5 - x 1⟫ = 0)
    (hDv : ⟪x 5 - x 1, a • (x 4 - x 1) - b • (x 5 - x 1)⟫ ≤ 0)
    (hPv : 0 < ⟪x 4 - x 1, a • (x 4 - x 1) - b • (x 5 - x 1)⟫)
    (hx2v : ⟪x 2 - x 1, a • (x 4 - x 1) - b • (x 5 - x 1)⟫ = 0)
    (hx2D : 0 ≤ ⟪x 2 - x 1, x 5 - x 1⟫) : False := by
  have hD2 : 0 < N.D ^ 2 := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  set P : ℝ³ := x 4 - x 1 with hP_def
  set D : ℝ³ := x 5 - x 1 with hD_def
  set Q : ℝ³ := x 3 - x 1 with hQ_def
  set v : ℝ³ := a • P - b • D with hv_def
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hL_pos : 0 < a - c := by have := H.x0F4; rw [hh1, hk1] at this; linarith only [this]
  have hx0 : x 0 - x 1 = (-a) • P + b • D + Q := by
    rw [hP_def, hD_def, hQ_def, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]
    rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh, hh1]; module
  have hx2 : x 2 - x 1 = (-c) • P + (-e) • D + Q := by
    rw [hP_def, hD_def, hQ_def, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]
    rw [show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk, hk1]; module
  have hU_eq : x 3 - x 6 = (-s) • P + (-t) • D + Q := by
    rw [hP_def, hD_def, hQ_def, N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]
    rw [← L.hs, ← L.ht]; module
  have hC_eq : x 5 - x 6 = (-s) • P + (1 - t) • D := by
    rw [hP_def, hD_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]
    rw [← L.hs, ← L.ht]; module
  have hUP_nn : 0 ≤ ⟪x 3 - x 6, P⟫ := by
    have hUC := hOB.2
    rw [hC_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hUD] at hUC
    nlinarith only [hUC, H.hs]
  have hUv_nn : 0 ≤ ⟪x 3 - x 6, v⟫ := by
    rw [hv_def, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hUD]
    nlinarith only [hUP_nn, H.ha]
  have hQv_eq : ⟪Q, v⟫ = c * ⟪P, v⟫ + e * ⟪D, v⟫ := by
    have e2 := congrArg (fun y => ⟪y, v⟫) hx2
    simp only [inner_add_left, real_inner_smul_left] at e2
    linarith only [e2, hx2v]
  have hUv_eq : ⟪x 3 - x 6, v⟫ = (c - s) * ⟪P, v⟫ + (e - t) * ⟪D, v⟫ := by
    rw [hU_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hQv_eq]
    ring
  have hcs_neg : c - s < 0 := by linarith only [hL_pos, has]
  have hetj_pos : 0 < (e - t) * ⟪D, v⟫ := by
    nlinarith only [hUv_nn, hUv_eq, hcs_neg, hPv]
  have hDv_neg : ⟪D, v⟫ < 0 := by
    rcases hDv.lt_or_eq with hlt | heq
    · exact hlt
    · rw [heq] at hetj_pos; linarith only [hetj_pos]
  have het_neg : e - t < 0 := by nlinarith only [hetj_pos, hDv_neg]
  have hbt_lt : b + t < 1 := by
    have h8 := H.x0F8; rw [hh1] at h8
    nlinarith only [h8, has, H.hb, H.ha]
  rcases hx2D.lt_or_eq with hw_pos | hw_zero
  · -- w > 0: view (-v, -D, Q) on rim 12305
    have hnv : -v = -(a • (x 4 - x 1) + (-b) • (x 5 - x 1) + (0 : ℝ) • (x 3 - x 1)) := by
      rw [hv_def, hP_def, hD_def]; module
    have hnD : -D = -((0 : ℝ) • (x 4 - x 1) + (1 : ℝ) • (x 5 - x 1) + (0 : ℝ) • (x 3 - x 1)) := by
      rw [hD_def]; module
    have hpQ : Q = -((0 : ℝ) • (x 4 - x 1) + (0 : ℝ) • (x 5 - x 1) + (-1 : ℝ) • (x 3 - x 1)) := by
      rw [hQ_def]; module
    have p0v : 0 < ⟪F.N 0, -v⟫ := by
      rw [hF, hnv, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hh1, hk1]
      have : a * (b + e) + -b * (-c + a) = a * e + b * c := by ring
      linarith only [this, hM]
    have p1v : 0 < ⟪F.N 1, -v⟫ := by
      rw [hF, hnv, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hh1]; exact H.ha
    have z2v : ⟪F.N 2, -v⟫ = 0 := by rw [hF, hnv, inner_N_neg N L]; simp [ffp, hh1, hk1]
    have z3v : ⟪F.N 3, -v⟫ = 0 := by rw [hF, hnv, inner_N_neg N L]; simp [ffp, hh1]; right; ring
    have n4v : ⟪F.N 4, -v⟫ < 0 := by
      rw [hF, hnv, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp, hk1]; exact H.hb
    have z5v : ⟪F.N 5, -v⟫ = 0 := by rw [hF, hnv, inner_N_neg N L]; simp [ffp]
    have n6v : ⟪F.N 6, -v⟫ < 0 := by
      rw [hF, hnv, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp, hk1]
      have : (a + 0) * (-e) + -b * (1 + c - 1) = -(a * e + b * c) := by ring
      linarith only [this, hM]
    have n7v : ⟪F.N 7, -v⟫ < 0 := by
      have h7 := H.x0F7; rw [hh1] at h7
      rw [hF, hnv, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; linarith only [h7]
    have n8v : ⟪F.N 8, -v⟫ < 0 := by
      have h8 := H.x0F8; rw [hh1] at h8
      rw [hF, hnv, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; linarith only [h8]
    have z2D : ⟪F.N 2, -D⟫ = 0 := by rw [hF, hnD, inner_N_neg N L]; simp [ffp, hh1, hk1]
    have n3D : ⟪F.N 3, -D⟫ < 0 := by
      rw [hF, hnD, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; exact H.ha
    have z5D : ⟪F.N 5, -D⟫ = 0 := by rw [hF, hnD, inner_N_neg N L]; simp [ffp]
    have p2Q : 0 < ⟪F.N 2, Q⟫ := by
      rw [hF, hpQ, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]; linarith only [hM]
    have n5Q : ⟪F.N 5, Q⟫ < 0 := by
      rw [hF, hpQ, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]
    have z03 : ⟪x 0, v⟫ < ⟪x 3, v⟫ := by
      have hv_eq : x 3 - x 0 = v := by
        rw [hv_def, hP_def, hD_def, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]
        rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh, hh1]; module
      have : 0 < ⟪v, v⟫ := by
        rw [hv_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
        nlinarith only [H.ha, hPv, H.hb, hDv_neg]
      rw [show ⟪v, v⟫ = ⟪x 3 - x 0, v⟫ by rw [hv_eq], inner_sub_left] at this; linarith
    have z50 : ⟪x 5, v⟫ < ⟪x 0, v⟫ := by
      have : 0 < ⟪x 0 - x 5, v⟫ := by
        have e05 : x 0 - x 5 = (x 0 - x 1) - D := by rw [hD_def]; abel
        rw [e05, hx0, inner_sub_left, inner_add_left, inner_add_left,
          real_inner_smul_left, real_inner_smul_left, hQv_eq]
        nlinarith only [hUv_nn, hUv_eq, has, hPv, hbt_lt, hDv_neg]
      rw [inner_sub_left] at this; linarith
    have z12_eq : ⟪x 1, v⟫ = ⟪x 2, v⟫ := by rw [inner_sub_left] at hx2v; linarith
    have z21_tilt : ⟪x 1, D⟫ < ⟪x 2, D⟫ := by
      rw [inner_sub_left] at hw_pos; linarith
    obtain ⟨i, j, l, r', hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
      (c := (![1, 2, 3, 0, 5] : ZMod 5 → Fin 7))
      (by have h : Function.Injective (![1, 2, 3, 0, 5] : Fin 5 → Fin 7) := by decide
          exact h) (U := {0, 1, 2}) (Dn := {3, 4, 5, 6, 7, 8})
      (by unfold S0xCycUD; decide) (-v) (-D) Q
      (by
        intro idx hi
        fin_cases idx <;> first
          | exact absurd hi (by decide)
          | exact Or.inl p0v | exact Or.inl p1v
          | exact Or.inr ⟨z2v, Or.inr ⟨z2D, p2Q⟩⟩)
      (by
        intro idx hi
        fin_cases idx <;> first
          | exact absurd hi (by decide)
          | exact Or.inr ⟨by rw [neg_eq_zero]; exact z3v, Or.inl (neg_pos.2 n3D)⟩
          | exact Or.inl (neg_pos.2 n4v)
          | exact Or.inr ⟨by rw [neg_eq_zero]; exact z5v, Or.inr ⟨by rw [neg_eq_zero]; exact z5D, neg_pos.2 n5Q⟩⟩
          | exact Or.inl (neg_pos.2 n6v) | exact Or.inl (neg_pos.2 n7v) | exact Or.inl (neg_pos.2 n8v))
    have hi4 : i ≤ 4 := by omega
    have hj4 : j ≤ 4 := by omega
    have hl4 : l ≤ 4 := by omega
    have hr4 : r' ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> interval_cases l <;> interval_cases r' <;>
      first | (exfalso; omega) | skip
    all_goals
      rcases hc with hc | hc <;>
      · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
        have h1 := key_base m1; have h2 := key_base m2; have h3 := key_base m3; have h4 := key_base m4
        simp at h1 h2 h3 h4
        first
          | linarith
          | (have ht := key_tilt m1 (by simp; linarith); simp at ht; linarith)
          | (have ht := key_tilt m2 (by simp; linarith); simp at ht; linarith)
          | (have ht := key_tilt m3 (by simp; linarith); simp at ht; linarith)
          | (have ht := key_tilt m4 (by simp; linarith); simp at ht; linarith)
  · -- w = 0: x2.P = x2.D = 0, so U.P = U.W = (c - s) |W|^2 < 0
    have hx2P : ⟪x 2 - x 1, P⟫ = 0 := by
      have hv_eq := hx2v
      rw [hv_def, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hw_zero.symm] at hv_eq
      nlinarith only [hv_eq, H.ha]
    have hDD : 0 < ⟪D, D⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
    set u : ℝ := ⟪P, D⟫ / ⟪D, D⟫ with hu_def
    set W : ℝ³ := P - u • D with hW_def
    have hWD : ⟪W, D⟫ = 0 := by
      rw [hW_def, inner_sub_left, real_inner_smul_left, hu_def]
      field_simp [hDD.ne']; ring
    have hWW : 0 < ⟪W, W⟫ := by
      refine real_inner_self_pos.2 ?_
      intro hW0
      have hPD_dep : P = u • D := sub_eq_zero.mp hW0
      have : ⟪P, v⟫ = u * ⟪D, v⟫ := by rw [hPD_dep, real_inner_smul_left]
      have hW_ne : P ≠ u • D := by
        intro heq
        have hcross : N.D ^ 2 = 0 := by
          have : ⟪(s0x_fac29 N.facets).N 5, P⟫ = 0 := by
            have hnP : P = -((-1 : ℝ) • (x 4 - x 1) + (0 : ℝ) • (x 5 - x 1) + (0 : ℝ) • (x 3 - x 1)) := by
              rw [hP_def]; module
            rw [hnP, inner_N_neg N L]; simp [ffp]
          have h1P : ⟪(s0x_fac29 N.facets).N 1, P⟫ = N.D ^ 2 * (-1) := by
            have hnP : P = -((-1 : ℝ) • (x 4 - x 1) + (0 : ℝ) • (x 5 - x 1) + (0 : ℝ) • (x 3 - x 1)) := by
              rw [hP_def]; module
            rw [hnP, inner_N_neg N L]; simp [ffp, hh1]
          have h1D : ⟪(s0x_fac29 N.facets).N 1, D⟫ = 0 := by
            have hnD : D = -((0 : ℝ) • (x 4 - x 1) + (-1 : ℝ) • (x 5 - x 1) + (0 : ℝ) • (x 3 - x 1)) := by
              rw [hD_def]; module
            rw [hnD, inner_N_neg N L]; simp [ffp]
          rw [heq, real_inner_smul_right, h1D] at h1P
          linarith only [h1P]
        linarith only [hD2, hcross]
      exact hW_ne hPD_dep
    have hQW : ⟪Q, W⟫ = c * ⟪W, W⟫ := by
      have hDW : ⟪D, W⟫ = 0 := by rw [real_inner_comm]; exact hWD
      have hx2W : ⟪x 2 - x 1, W⟫ = 0 := by
        rw [hW_def, inner_sub_right, real_inner_smul_right, hx2P, hw_zero.symm]; ring
      have hPW : ⟪P, W⟫ = ⟪W, W⟫ := by
        rw [show P = W + u • D by rw [hW_def]; abel, inner_add_left, real_inner_smul_left, hDW]; ring
      have e2 := congrArg (fun y => ⟪y, W⟫) hx2
      simp only [inner_add_left, real_inner_smul_left] at e2
      rw [hDW, hPW] at e2
      linarith only [e2, hx2W]
    have hUP_eq : ⟪x 3 - x 6, P⟫ = (c - s) * ⟪W, W⟫ := by
      have hDW : ⟪D, W⟫ = 0 := by rw [real_inner_comm]; exact hWD
      have hUW : ⟪x 3 - x 6, W⟫ = ⟪x 3 - x 6, P⟫ := by
        rw [hW_def, inner_sub_right, real_inner_smul_right, hUD]; ring
      have hPW : ⟪P, W⟫ = ⟪W, W⟫ := by
        rw [show P = W + u • D by rw [hW_def]; abel, inner_add_left, real_inner_smul_left, hDW]; ring
      rw [← hUW, hU_eq, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, hDW, hPW, hQW]; ring
    nlinarith only [hUP_nn, hUP_eq, hcs_neg, hWW]

/-- **T3 Step 3 (`s = 1`, `1 < a`)**: with `λ = (1 + a) / 2`, view `(-D, Q - λ • P, 0)`
    closes rim `0143`. -/
theorem step3_s1 (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets))
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hh1 : h = 1) (hk1 : k = 1) (hs1 : s = 1) (ha1 : 1 < a)
    (hUD : ⟪x 3 - x 6, x 5 - x 1⟫ = 0)
    (hDv : ⟪x 5 - x 1, a • (x 4 - x 1) - b • (x 5 - x 1)⟫ ≤ 0)
    (hx2D : 0 ≤ ⟪x 2 - x 1, x 5 - x 1⟫) : False := by
  have hD2 : 0 < N.D ^ 2 := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  set P : ℝ³ := x 4 - x 1 with hP_def
  set D : ℝ³ := x 5 - x 1 with hD_def
  set Q : ℝ³ := x 3 - x 1 with hQ_def
  set lam : ℝ := (1 + a) / 2 with hlam_def
  have hlam_gt : 1 < lam := by linarith only [ha1, hlam_def]
  have hlam_lt : lam < a := by linarith only [ha1, hlam_def]
  have hDD : 0 < ⟪D, D⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hL_pos : 0 < a - c := by have := H.x0F4; rw [hh1, hk1] at this; linarith only [this]
  have hx0 : x 0 - x 1 = (-a) • P + b • D + Q := by
    rw [hP_def, hD_def, hQ_def, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]
    rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh, hh1]; module
  have hx2 : x 2 - x 1 = (-c) • P + (-e) • D + Q := by
    rw [hP_def, hD_def, hQ_def, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]
    rw [show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk, hk1]; module
  have hx6 : x 6 - x 1 = P + t • D := by
    rw [hP_def, hD_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]
    rw [← L.hs, hs1, ← L.ht]; module
  have hPD_le : ⟪P, D⟫ ≤ (b / a) * ⟪D, D⟫ := by
    have : a * ⟪P, D⟫ - b * ⟪D, D⟫ ≤ 0 := by
      have e' := hDv
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm P D] at e'
      linarith only [e']
    rw [div_mul_eq_mul_div, le_div_iff₀ H.ha]; linarith only [this]
  have hQD_eq : ⟪Q, D⟫ = ⟪x 2 - x 1, D⟫ + c * ⟪P, D⟫ + e * ⟪D, D⟫ := by
    have e2 := congrArg (fun y => ⟪y, D⟫) hx2
    simp only [inner_add_left, real_inner_smul_left] at e2; linarith only [e2]
  have z10 : ⟪x 1, D⟫ < ⟪x 0, D⟫ := by
    have : 0 < ⟪x 0 - x 2, D⟫ := by
      have e02 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
      rw [e02, inner_sub_left, hx0, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, hQD_eq]
      have h2 : (a - c) * ⟪P, D⟫ ≤ (a - c) * ((b / a) * ⟪D, D⟫) :=
        mul_le_mul_of_nonneg_left hPD_le hL_pos.le
      have h3 : (a - c) * (b / a) < b + e := by
        have : (a - c) * (b / a) = b - b * c / a := by field_simp [H.ha.ne']
        rw [this]; linarith only [H.he, div_pos (mul_pos H.hb H.hc) H.ha]
      linarith only [h2, mul_lt_mul_of_pos_right h3 hDD]
    rw [inner_sub_left] at this; rw [inner_sub_left] at hx2D; linarith
  have z43 : ⟪x 4, D⟫ < ⟪x 3, D⟫ := by
    have h36 : ⟪x 3, D⟫ = ⟪x 6, D⟫ := by rw [inner_sub_left] at hUD; linarith
    have h64 : ⟪x 4, D⟫ < ⟪x 6, D⟫ := by
      have : 0 < ⟪x 6 - x 4, D⟫ := by
        have e64 : x 6 - x 4 = (x 6 - x 1) - P := by rw [hP_def]; abel
        rw [e64, hx6, show P + t • D - P = t • D by abel, real_inner_smul_left]
        exact mul_pos H.ht hDD
      rw [inner_sub_left] at this; linarith
    linarith
  have hnD : -D = -((0 : ℝ) • (x 4 - x 1) + (1 : ℝ) • (x 5 - x 1) + (0 : ℝ) • (x 3 - x 1)) := by
    rw [hD_def]; module
  set V1 : ℝ³ := Q - lam • P with hV1_def
  have hV1_neg : V1 = -(lam • (x 4 - x 1) + (0 : ℝ) • (x 5 - x 1) + (-1 : ℝ) • (x 3 - x 1)) := by
    rw [hV1_def, hP_def, hQ_def]; module
  have p0D : 0 < ⟪F.N 0, -D⟫ := by
    rw [hF, hnD, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hh1, hk1]; linarith only [hL_pos]
  have z1D : ⟪F.N 1, -D⟫ = 0 := by rw [hF, hnD, inner_N_neg N L]; simp [ffp]
  have z2D : ⟪F.N 2, -D⟫ = 0 := by rw [hF, hnD, inner_N_neg N L]; simp [ffp, hh1, hk1]
  have n3D : ⟪F.N 3, -D⟫ < 0 := by
    rw [hF, hnD, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; exact H.ha
  have p4D : 0 < ⟪F.N 4, -D⟫ := by
    rw [hF, hnD, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hk1]
  have z5D : ⟪F.N 5, -D⟫ = 0 := by rw [hF, hnD, inner_N_neg N L]; simp [ffp]
  have p6D : 0 < ⟪F.N 6, -D⟫ := by
    rw [hF, hnD, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hk1]; exact H.hc
  have z7D : ⟪F.N 7, -D⟫ = 0 := by rw [hF, hnD, inner_N_neg N L]; simp [ffp, hs1]
  have n8D : ⟪F.N 8, -D⟫ < 0 := by
    rw [hF, hnD, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp, hs1]
  have n1V : ⟪F.N 1, V1⟫ < 0 := by
    rw [hF, hV1_neg, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp, hh1]
    linarith only [hlam_lt]
  have p2V : 0 < ⟪F.N 2, V1⟫ := by
    rw [hF, hV1_neg, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hh1, hk1]
    linarith only [hM]
  have n5V : ⟪F.N 5, V1⟫ < 0 := by
    rw [hF, hV1_neg, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]
  have n7V : ⟪F.N 7, V1⟫ < 0 := by
    rw [hF, hV1_neg, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp, hs1]
    nlinarith only [H.ht, hlam_gt]
  obtain ⟨i, j, l, r', hij, hjl, hlr, hr4, hc⟩ := exists_sep F hn (k := 4) (by norm_num)
    (c := (![0, 1, 4, 3] : ZMod 4 → Fin 7))
    (by have h : Function.Injective (![0, 1, 4, 3] : Fin 4 → Fin 7) := by decide
        exact h) (U := {0, 2, 4, 6}) (Dn := {1, 3, 5, 7, 8})
    (by unfold S0xCycUD; decide) (-D) V1 0
    (by
      intro idx hi
      fin_cases idx <;> first
        | exact absurd hi (by decide)
        | exact Or.inl p0D | exact Or.inr ⟨z2D, Or.inl p2V⟩ | exact Or.inl p4D | exact Or.inl p6D)
    (by
      intro idx hi
      fin_cases idx <;> first
        | exact absurd hi (by decide)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z1D, Or.inl (neg_pos.2 n1V)⟩
        | exact Or.inl (neg_pos.2 n3D)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z5D, Or.inl (neg_pos.2 n5V)⟩
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z7D, Or.inl (neg_pos.2 n7V)⟩
        | exact Or.inl (neg_pos.2 n8D))
  have : i = 0 ∧ j = 1 ∧ l = 2 ∧ r' = 3 := by omega
  rcases this with ⟨rfl, rfl, rfl, rfl⟩
  rcases hc with hc | hc <;>
  · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
    have h1 := key_base m1; have h2 := key_base m2; have h3 := key_base m3; have h4 := key_base m4
    simp at h1 h2 h3 h4; linarith

private lemma rim021465_U_contra (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets))
    {U B C : ℝ³}
    (hU : ∀ t ∈ ({0, 1, 5} : Finset (Fin 9)),
      0 < ⟪(s0x_fac29 N.facets).N t, -U⟫ ∨
      ⟪(s0x_fac29 N.facets).N t, -U⟫ = 0 ∧
        (0 < ⟪(s0x_fac29 N.facets).N t, B⟫ ∨
         ⟪(s0x_fac29 N.facets).N t, B⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, C⟫))
    (hDn : ∀ t ∈ ({2, 3, 4, 6, 7, 8} : Finset (Fin 9)),
      0 < -⟪(s0x_fac29 N.facets).N t, -U⟫ ∨
      -⟪(s0x_fac29 N.facets).N t, -U⟫ = 0 ∧
        (0 < -⟪(s0x_fac29 N.facets).N t, B⟫ ∨
         -⟪(s0x_fac29 N.facets).N t, B⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N t, C⟫))
    (hUU : 0 < ⟪U, U⟫)
    (hU0 : ⟪x 0, U⟫ = ⟪x 6, U⟫ + ⟪U, U⟫) (hU2 : ⟪x 2, U⟫ = ⟪x 6, U⟫ + ⟪U, U⟫)
    (hU1 : ⟪x 1, U⟫ = ⟪x 6, U⟫) (hU4 : ⟪x 4, U⟫ = ⟪x 6, U⟫) (hU5 : ⟪x 5, U⟫ = ⟪x 6, U⟫)
    (hB_64 : ⟪x 6, B⟫ < ⟪x 4, B⟫) (hB_56 : ⟪x 5, B⟫ < ⟪x 6, B⟫) (_hB_54 : ⟪x 5, B⟫ < ⟪x 4, B⟫) :
    False := by
  obtain ⟨i, j, l, r', hij, hjl, hlr, hr6, hc⟩ := exists_sep (s0x_fac29 N.facets) hn (k := 6) (by norm_num)
    (c := (![0, 2, 1, 4, 6, 5] : ZMod 6 → Fin 7))
    (by have h : Function.Injective (![0, 2, 1, 4, 6, 5] : Fin 6 → Fin 7) := by decide
        exact h) (U := {0, 1, 5}) (Dn := {2, 3, 4, 6, 7, 8})
    (by unfold S0xCycUD; decide) (-U) B C hU hDn
  have hi5 : i ≤ 5 := by omega
  have hj5 : j ≤ 5 := by omega
  have hl5 : l ≤ 5 := by omega
  have hr5 : r' ≤ 5 := by omega
  interval_cases i <;> interval_cases j <;> interval_cases l <;> interval_cases r'
  all_goals try (exfalso; omega)
  all_goals
    rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have h1 := key_base m1; have h2 := key_base m2; have h3 := key_base m3; have h4 := key_base m4
      simp at h1 h2 h3 h4
      first
        | linarith
        | (have ht := key_tilt m1 (by simp; linarith); simp at ht; linarith)
        | (have ht := key_tilt m2 (by simp; linarith); simp at ht; linarith)
        | (have ht := key_tilt m3 (by simp; linarith); simp at ht; linarith)
        | (have ht := key_tilt m4 (by simp; linarith); simp at ht; linarith)

private lemma rim01465_U_contra (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets))
    {U B C : ℝ³}
    (hU : ∀ t ∈ ({1, 5} : Finset (Fin 9)),
      0 < ⟪(s0x_fac29 N.facets).N t, -U⟫ ∨
      ⟪(s0x_fac29 N.facets).N t, -U⟫ = 0 ∧
        (0 < ⟪(s0x_fac29 N.facets).N t, B⟫ ∨
         ⟪(s0x_fac29 N.facets).N t, B⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N t, C⟫))
    (hDn : ∀ t ∈ ({0, 2, 3, 4, 6, 7, 8} : Finset (Fin 9)),
      0 < -⟪(s0x_fac29 N.facets).N t, -U⟫ ∨
      -⟪(s0x_fac29 N.facets).N t, -U⟫ = 0 ∧
        (0 < -⟪(s0x_fac29 N.facets).N t, B⟫ ∨
         -⟪(s0x_fac29 N.facets).N t, B⟫ = 0 ∧ 0 < -⟪(s0x_fac29 N.facets).N t, C⟫))
    (hUU : 0 < ⟪U, U⟫)
    (hU0 : ⟪x 0, U⟫ = ⟪x 6, U⟫ + ⟪U, U⟫)
    (hU1 : ⟪x 1, U⟫ = ⟪x 6, U⟫) (hU4 : ⟪x 4, U⟫ = ⟪x 6, U⟫) (hU5 : ⟪x 5, U⟫ = ⟪x 6, U⟫)
    (hB_64 : ⟪x 6, B⟫ < ⟪x 4, B⟫) (hB_56 : ⟪x 5, B⟫ < ⟪x 6, B⟫) :
    False := by
  obtain ⟨i, j, l, r', hij, hjl, hlr, hr5, hc⟩ := exists_sep (s0x_fac29 N.facets) hn (k := 5) (by norm_num)
    (c := (![0, 1, 4, 6, 5] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![0, 1, 4, 6, 5] : Fin 5 → Fin 7) := by decide
        exact h) (U := {1, 5}) (Dn := {0, 2, 3, 4, 6, 7, 8})
    (by unfold S0xCycUD; decide) (-U) B C hU hDn
  have hi4 : i ≤ 4 := by omega
  have hj4 : j ≤ 4 := by omega
  have hl4 : l ≤ 4 := by omega
  have hr4 : r' ≤ 4 := by omega
  interval_cases i <;> interval_cases j <;> interval_cases l <;> interval_cases r'
  all_goals try (exfalso; omega)
  all_goals
    rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have h1 := key_base m1; have h2 := key_base m2; have h3 := key_base m3; have h4 := key_base m4
      simp at h1 h2 h3 h4
      first
        | linarith
        | (have ht := key_tilt m1 (by simp; linarith); simp at ht; linarith)
        | (have ht := key_tilt m2 (by simp; linarith); simp at ht; linarith)
        | (have ht := key_tilt m3 (by simp; linarith); simp at ht; linarith)
        | (have ht := key_tilt m4 (by simp; linarith); simp at ht; linarith)

/-- **T3 Step 3 (`1 < s`, `s < a`)**: with `⟪U, D⟫ = 0` and `⟪B, C⟫ < 0`,
    view `(-U, B, C)` closes rim `02465`, `021465`, or `01465`. -/
theorem step3_gt (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (hOB : OB6 x)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hh1 : h = 1) (hk1 : k = 1) (hs1 : 1 < s) (hsa : s < a)
    (hUD : ⟪x 3 - x 6, x 5 - x 1⟫ = 0)
    (hUP : ⟪x 3 - x 6, x 4 - x 1⟫ = 0)
    (hBC : ⟪x 4 - x 6, x 5 - x 6⟫ < 0)
    (hDv : ⟪x 5 - x 1, a • (x 4 - x 1) - b • (x 5 - x 1)⟫ ≤ 0)
    (hPv : 0 < ⟪x 4 - x 1, a • (x 4 - x 1) - b • (x 5 - x 1)⟫)
    (hx2v : ⟪x 2 - x 1, a • (x 4 - x 1) - b • (x 5 - x 1)⟫ = 0) : False := by
  have hD2 : 0 < N.D ^ 2 := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  set P : ℝ³ := x 4 - x 1 with hP_def
  set D : ℝ³ := x 5 - x 1 with hD_def
  set Q : ℝ³ := x 3 - x 1 with hQ_def
  set U : ℝ³ := x 3 - x 6 with hU_def
  set B : ℝ³ := x 4 - x 6 with hB_def
  set C : ℝ³ := x 5 - x 6 with hC_def
  set v : ℝ³ := a • P - b • D with hv_def
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hL_pos : 0 < a - c := by have := H.x0F4; rw [hh1, hk1] at this; linarith only [this]
  have hS_pos : 0 < s + t - 1 := by linarith only [H.hst]
  have hU_eq : U = (-s) • P + (-t) • D + Q := by
    rw [hU_def, hP_def, hD_def, hQ_def, N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]
    rw [← L.hs, ← L.ht]; module
  have hB_eq : B = (1 - s) • P + (-t) • D := by
    rw [hB_def, hP_def, hD_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]
    rw [← L.hs, ← L.ht]; module
  have hC_eq : C = (-s) • P + (1 - t) • D := by
    rw [hC_def, hP_def, hD_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]
    rw [← L.hs, ← L.ht]; module
  have hPU : ⟪P, U⟫ = 0 := by rw [real_inner_comm]; exact hUP
  have hDU : ⟪D, U⟫ = 0 := by rw [real_inner_comm]; exact hUD
  have hUU : 0 < ⟪U, U⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hBB : 0 < ⟪B, B⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  -- Depths at (-U, B, C)
  have hU0 : ⟪x 0, U⟫ = ⟪x 6, U⟫ + ⟪U, U⟫ := by
    have h03 : x 0 - x 3 = (-a) • P + b • D := by
      rw [hP_def, hD_def, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]
      rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh, hh1]; module
    have : ⟪x 0 - x 3, U⟫ = 0 := by
      rw [h03, inner_add_left, real_inner_smul_left, real_inner_smul_left, hPU, hDU]; ring
    rw [inner_sub_left] at this
    have : ⟪x 3, U⟫ = ⟪x 6, U⟫ + ⟪U, U⟫ := by rw [hU_def, inner_sub_left]; ring
    linarith
  have hU2 : ⟪x 2, U⟫ = ⟪x 6, U⟫ + ⟪U, U⟫ := by
    have h23 : x 2 - x 3 = (-c) • P + (-e) • D := by
      rw [hP_def, hD_def, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]
      rw [show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk, hk1]; module
    have : ⟪x 2 - x 3, U⟫ = 0 := by
      rw [h23, inner_add_left, real_inner_smul_left, real_inner_smul_left, hPU, hDU]; ring
    rw [inner_sub_left] at this
    have : ⟪x 3, U⟫ = ⟪x 6, U⟫ + ⟪U, U⟫ := by rw [hU_def, inner_sub_left]; ring
    linarith
  have hU1 : ⟪x 1, U⟫ = ⟪x 6, U⟫ := by
    have h61 : x 6 - x 1 = s • P + t • D := by
      rw [hP_def, hD_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]
      rw [← L.hs, ← L.ht]; module
    have : ⟪x 6 - x 1, U⟫ = 0 := by
      rw [h61, inner_add_left, real_inner_smul_left, real_inner_smul_left, hPU, hDU]; ring
    rw [inner_sub_left] at this; linarith
  have hU4 : ⟪x 4, U⟫ = ⟪x 6, U⟫ := by
    have : ⟪x 4 - x 6, U⟫ = 0 := by
      rw [← hB_def, hB_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hPU, hDU]; ring
    rw [inner_sub_left] at this; linarith
  have hU5 : ⟪x 5, U⟫ = ⟪x 6, U⟫ := by
    have : ⟪x 5 - x 6, U⟫ = 0 := by
      rw [← hC_def, hC_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, hPU, hDU]; ring
    rw [inner_sub_left] at this; linarith
  have hB_64 : ⟪x 6, B⟫ < ⟪x 4, B⟫ := by
    have : ⟪x 4, B⟫ - ⟪x 6, B⟫ = ⟪B, B⟫ := by rw [← inner_sub_left, ← hB_def]
    linarith only [this, hBB]
  have hB_56 : ⟪x 5, B⟫ < ⟪x 6, B⟫ := by
    have : ⟪x 5 - x 6, B⟫ = ⟪B, C⟫ := by rw [← hC_def, real_inner_comm]
    rw [inner_sub_left] at this; linarith only [this, hBC]
  have hB_54 : ⟪x 5, B⟫ < ⟪x 4, B⟫ := lt_trans hB_56 hB_64
  -- Sign relation between F012 = (a-s)(e-t)-(b+t)(s-c) and (e-t)
  have hsc_eq : (s - c) * ⟪P, v⟫ = (e - t) * ⟪D, v⟫ := by
    have hUv : ⟪U, v⟫ = 0 := by
      rw [hv_def, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hUP, hUD]; ring
    have hx2 : x 2 - x 1 = (-c) • P + (-e) • D + Q := by
      rw [hP_def, hD_def, hQ_def, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]
      rw [show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk, hk1]; module
    have hQv : ⟪Q, v⟫ = c * ⟪P, v⟫ + e * ⟪D, v⟫ := by
      have e2 := congrArg (fun y => ⟪y, v⟫) hx2
      simp only [inner_add_left, real_inner_smul_left] at e2; linarith only [e2, hx2v]
    rw [hU_eq, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hQv] at hUv
    linarith only [hUv]
  have hU_neg : -U = -((-s) • (x 4 - x 1) + (-t) • (x 5 - x 1) + (1 : ℝ) • (x 3 - x 1)) := by
    rw [hU_eq, hP_def, hD_def, hQ_def]; module
  have hB_neg : B = -((s - 1) • (x 4 - x 1) + t • (x 5 - x 1) + (0 : ℝ) • (x 3 - x 1)) := by
    rw [hB_eq, hP_def, hD_def]; module
  have hC_neg : C = -(s • (x 4 - x 1) + (t - 1) • (x 5 - x 1) + (0 : ℝ) • (x 3 - x 1)) := by
    rw [hC_eq, hP_def, hD_def]; module
  have h0U : ⟪F.N 0, -U⟫ = N.D ^ 2 * ((a - s) * (e - t) - (b + t) * (s - c)) := by
    rw [hF, hU_neg, inner_N_neg N L]; simp only [ffp, hh1, hk1, Fin.isValue, Matrix.cons_val]; ring
  have p1U : 0 < ⟪F.N 1, -U⟫ := by
    rw [hF, hU_neg, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hh1]; linarith only [hsa]
  have n2U : ⟪F.N 2, -U⟫ < 0 := by
    rw [hF, hU_neg, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp, hh1, hk1]
    linarith only [hM]
  have n3U : ⟪F.N 3, -U⟫ < 0 := by
    have h8 := H.x0F8; rw [hh1] at h8
    rw [hF, hU_neg, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp, hh1]
    linarith only [h8]
  have h4U : ⟪F.N 4, -U⟫ = N.D ^ 2 * (e - t) := by
    rw [hF, hU_neg, inner_N_neg N L]; simp only [ffp, hk1, Fin.isValue, Matrix.cons_val]; ring
  have p5U : 0 < ⟪F.N 5, -U⟫ := by
    rw [hF, hU_neg, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]
  have n6U : ⟪F.N 6, -U⟫ < 0 := by
    rw [hF, hU_neg, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp, hk1]
    have h234 := H.x2F7; rw [hk1] at h234; linarith only [h234]
  have z7U : ⟪F.N 7, -U⟫ = 0 := by
    rw [hF, hU_neg, inner_N_neg N L]; simp only [ffp, Fin.isValue, Matrix.cons_val]; ring
  have z8U : ⟪F.N 8, -U⟫ = 0 := by
    rw [hF, hU_neg, inner_N_neg N L]; simp only [ffp, Fin.isValue, Matrix.cons_val]; ring
  have p0B : 0 < ⟪F.N 0, B⟫ := by
    rw [hF, hB_neg, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hh1, hk1]
    nlinarith only [hs1, H.hb, H.he, H.ht, hL_pos]
  have p4B : 0 < ⟪F.N 4, B⟫ := by
    rw [hF, hB_neg, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hk1]; exact H.ht
  have z7B : ⟪F.N 7, B⟫ = 0 := by
    rw [hF, hB_neg, inner_N_neg N L]; simp only [ffp, Fin.isValue, Matrix.cons_val]; ring
  have n8B : ⟪F.N 8, B⟫ < 0 := by
    rw [hF, hB_neg, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; linarith only [hS_pos]
  have n7C : ⟪F.N 7, C⟫ < 0 := by
    rw [hF, hC_neg, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]; linarith only [hS_pos]
  by_cases he_ge : t ≤ e
  · -- e ≥ t => c ≥ s, so F012 ≥ 0 (and at e = t, c = s, F012 = 0 with p0B, p4B > 0) => rim 02465
    have hcs : s ≤ c := by
      have : (s - c) * ⟪P, v⟫ ≤ 0 := by rw [hsc_eq]; nlinarith only [he_ge, hDv]
      by_contra hlt; push Not at hlt; nlinarith only [this, hlt, hPv]
    have h0_up : 0 < ⟪F.N 0, -U⟫ ∨ ⟪F.N 0, -U⟫ = 0 ∧ (0 < ⟪F.N 0, B⟫ ∨ ⟪F.N 0, B⟫ = 0 ∧ 0 < ⟪F.N 0, C⟫) := by
      have hF_nn : 0 ≤ (a - s) * (e - t) - (b + t) * (s - c) := by
        nlinarith only [hsa, he_ge, H.hb, H.ht, hcs]
      rcases hF_nn.lt_or_eq with hlt | heq
      · exact Or.inl (by rw [h0U]; exact mul_pos hD2 hlt)
      · exact Or.inr ⟨by rw [h0U, ← heq]; ring, Or.inl p0B⟩
    have h4_up : 0 < ⟪F.N 4, -U⟫ ∨ ⟪F.N 4, -U⟫ = 0 ∧ (0 < ⟪F.N 4, B⟫ ∨ ⟪F.N 4, B⟫ = 0 ∧ 0 < ⟪F.N 4, C⟫) := by
      rcases he_ge.lt_or_eq with hlt | heq
      · exact Or.inl (by rw [h4U]; exact mul_pos hD2 (sub_pos.2 hlt))
      · exact Or.inr ⟨by rw [h4U, heq]; ring, Or.inl p4B⟩
    obtain ⟨i, j, l, r', hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
      (c := (![0, 2, 4, 6, 5] : ZMod 5 → Fin 7))
      (by have h : Function.Injective (![0, 2, 4, 6, 5] : Fin 5 → Fin 7) := by decide
          exact h) (U := {0, 1, 4, 5}) (Dn := {2, 3, 6, 7, 8})
      (by unfold S0xCycUD; decide) (-U) B C
      (by
        intro idx hi
        fin_cases idx <;> first
          | exact absurd hi (by decide)
          | exact h0_up | exact Or.inl p1U | exact h4_up | exact Or.inl p5U)
      (by
        intro idx hi
        fin_cases idx <;> first
          | exact absurd hi (by decide)
          | exact Or.inl (neg_pos.2 n2U) | exact Or.inl (neg_pos.2 n3U)
          | exact Or.inl (neg_pos.2 n6U)
          | exact Or.inr ⟨by rw [neg_eq_zero]; exact z7U, Or.inr ⟨by rw [neg_eq_zero]; exact z7B, neg_pos.2 n7C⟩⟩
          | exact Or.inr ⟨by rw [neg_eq_zero]; exact z8U, Or.inl (neg_pos.2 n8B)⟩)
    have hi4 : i ≤ 4 := by omega
    have hj4 : j ≤ 4 := by omega
    have hl4 : l ≤ 4 := by omega
    have hr4 : r' ≤ 4 := by omega
    interval_cases i <;> interval_cases j <;> interval_cases l <;> interval_cases r' <;>
      (try exfalso; omega)
    all_goals
      rcases hc with hc | hc <;>
      · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
        have h1 := key_base m1; have h2 := key_base m2; have h3 := key_base m3; have h4 := key_base m4
        simp at h1 h2 h3 h4
        first
          | linarith
          | (have ht := key_tilt m1 (by simp; linarith); simp at ht; linarith)
          | (have ht := key_tilt m2 (by simp; linarith); simp at ht; linarith)
          | (have ht := key_tilt m3 (by simp; linarith); simp at ht; linarith)
          | (have ht := key_tilt m4 (by simp; linarith); simp at ht; linarith)
  · push Not at he_ge
    have n4U : ⟪F.N 4, -U⟫ < 0 := by rw [h4U]; exact mul_neg_of_pos_of_neg hD2 (sub_neg.2 he_ge)
    have h0_pos_or_neg : 0 ≤ ⟪F.N 0, -U⟫ ∨ ⟪F.N 0, -U⟫ < 0 := le_or_gt _ _
    rcases h0_pos_or_neg with nn0U | n0U
    · have h0_up : 0 < ⟪F.N 0, -U⟫ ∨ ⟪F.N 0, -U⟫ = 0 ∧ (0 < ⟪F.N 0, B⟫ ∨ ⟪F.N 0, B⟫ = 0 ∧ 0 < ⟪F.N 0, C⟫) :=
        nn0U.lt_or_eq.elim Or.inl (fun heq => Or.inr ⟨heq.symm, Or.inl p0B⟩)
      exact rim021465_U_contra N hn
        (by
          intro idx hi
          fin_cases idx <;> first
            | exact absurd hi (by decide)
            | exact h0_up | exact Or.inl p1U | exact Or.inl p5U)
        (by
          intro idx hi
          fin_cases idx <;> first
            | exact absurd hi (by decide)
            | exact Or.inl (neg_pos.2 n2U) | exact Or.inl (neg_pos.2 n3U)
            | exact Or.inl (neg_pos.2 n4U) | exact Or.inl (neg_pos.2 n6U)
            | exact Or.inr ⟨by rw [neg_eq_zero]; exact z7U, Or.inr ⟨by rw [neg_eq_zero]; exact z7B, neg_pos.2 n7C⟩⟩
            | exact Or.inr ⟨by rw [neg_eq_zero]; exact z8U, Or.inl (neg_pos.2 n8B)⟩)
        hUU hU0 hU2 hU1 hU4 hU5 hB_64 hB_56 hB_54
    · exact rim01465_U_contra N hn
        (by
          intro idx hi
          fin_cases idx <;> first
            | exact absurd hi (by decide)
            | exact Or.inl p1U | exact Or.inl p5U)
        (by
          intro idx hi
          fin_cases idx <;> first
            | exact absurd hi (by decide)
            | exact Or.inl (neg_pos.2 n0U) | exact Or.inl (neg_pos.2 n2U) | exact Or.inl (neg_pos.2 n3U)
            | exact Or.inl (neg_pos.2 n4U) | exact Or.inl (neg_pos.2 n6U)
            | exact Or.inr ⟨by rw [neg_eq_zero]; exact z7U, Or.inr ⟨by rw [neg_eq_zero]; exact z7B, neg_pos.2 n7C⟩⟩
            | exact Or.inr ⟨by rw [neg_eq_zero]; exact z8U, Or.inl (neg_pos.2 n8B)⟩)
        hUU hU0 hU1 hU4 hU5 hB_64 hB_56

/-- **T3 (`h = k = 1`) theorem (`A177.txt` §2)**:
    combines `step1`, `step2a`, `step2b`, `step3_le`, `step3_s1`, `step3_gt`.
    Note: `A177.txt` line 338 falsely claims `OB6` implies `⟪U, P⟫ = 0` when `s > 1, ⟪U, D⟫ = 0`
    (in reality both `⟪U, B⟫ ≤ 0` and `⟪U, C⟫ ≤ 0` give `⟪U, P⟫ ≥ 0`), so `hUP` is taken
    explicitly as a hypothesis for the `1 < s < a` branch. -/
theorem tieHK_lex (N : NF29 x) (hOB : OB6 x)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hh1 : h = 1) (hk1 : k = 1) (ht1 : t < 1)
    (hnnz : ⟪x 3 - x 6, x 4 - x 6⟫ ≠ 0 ∨ ⟪x 3 - x 6, x 5 - x 6⟫ ≠ 0 ∨ ⟪x 4 - x 6, x 5 - x 6⟫ ≠ 0)
    (hUP : 1 < s → s < a → ⟪x 3 - x 6, x 5 - x 1⟫ = 0 → ⟪x 3 - x 6, x 4 - x 1⟫ = 0) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  obtain ⟨hDv, hPv, hx2v, hx2D⟩ := step1 N hn L H hh1 hk1 ht1
  rcases lt_or_ge s 1 with hs_lt | hs_ge
  · exact step2a N hn hOB L H hh1 hk1 hs_lt hDv hx2D
  · have hUD := step2b N hn hOB L H hh1 hk1 hs_ge hDv hx2D
    rcases le_or_gt a s with has | hsa
    · exact step3_le N hn hOB L H hh1 hk1 hs_ge has hUD hDv hPv hx2v hx2D
    · rcases hs_ge.lt_or_eq with hs_gt | hs_eq
      · have hUP0 : ⟪x 3 - x 6, x 4 - x 1⟫ = 0 := hUP hs_gt hsa hUD
        have hBC : ⟪x 4 - x 6, x 5 - x 6⟫ < 0 := by
          have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
            rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
          have hB_eq : x 4 - x 6 = (1 - s) • (x 4 - x 1) + (-t) • (x 5 - x 1) := by
            rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; rw [← L.hs, ← L.ht]; module
          have hUB0 : ⟪x 3 - x 6, x 4 - x 6⟫ = 0 := by
            rw [hB_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hUP0, hUD]; ring
          have hUC0 : ⟪x 3 - x 6, x 5 - x 6⟫ = 0 := by
            rw [hC_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hUP0, hUD]; ring
          have hBC_ne : ⟪x 4 - x 6, x 5 - x 6⟫ ≠ 0 := by
            rcases hnnz with h | h | h
            · exact absurd hUB0 h
            · exact absurd hUC0 h
            · exact h
          exact lt_of_le_of_ne hOB.2.2 hBC_ne
        exact step3_gt N hn hOB L H hh1 hk1 hs_gt hsa hUD hUP0 hBC hDv hPv hx2v
      · exact step3_s1 N hn L H hh1 hk1 hs_eq.symm (by linarith only [hs_eq, hsa]) hUD hDv hx2D

end step3

section wall
open Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM Minimality.H29.WallH4 Minimality.H29.WallU Minimality.H29.WallFar Minimality.H29.WallCK
variable {x : Fin 7 → ℝ³}

/-- **Wall HK** (the tie `h = k = 1`): only two special positions are left: `x3 - x6`, `x4 - x6`, `x5 - x6` pairwise orthogonal,
or `1 < s < a` with `x3 - x6` orthogonal to `x5 - x1` but not to `x4 - x1` (a gap of the hand proof A177 section 2, found by Hydrogen). -/
def WallHKN (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  N.h0 = 1 → N.h2 = 1 →
    (⟪x 3 - x 6, x 4 - x 6⟫ = 0 ∧ ⟪x 3 - x 6, x 5 - x 6⟫ = 0 ∧ ⟪x 4 - x 6, x 5 - x 6⟫ = 0) ∨
    (1 < N.s ∧ N.s < -N.a0 ∧ ⟪x 3 - x 6, x 5 - x 1⟫ = 0 ∧ ⟪x 3 - x 6, x 4 - x 1⟫ ≠ 0)

theorem wallHK_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1) : WallHKN x N := by
  intro hh hk
  by_contra hc
  push Not at hc
  obtain ⟨h0, h1⟩ := hc
  refine hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj (tieHK_lex N hD.hOB ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N hD.ha2 hD.hb0) hh hk ht ?_ ?_))
  · by_contra hz
    push Not at hz
    exact h0 hz.1 hz.2.1 hz.2.2
  · exact fun hs hsa hUD => h1 hs hsa hUD

/-- The open statement `WallCK.StageGOpen29Q43` with one more hypothesis, the wall `WallHKN`. -/
def StageGOpen29Q44 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallM.WallMN N → WallH4.WallH4N N → WallU.WallUN N → WallFar.WallFarN N → WallCK.WallCKN N → WallHKN x N → False

theorem stageGOpen29Q43_of_Q44 (hQ : StageGOpen29Q44) : WallCK.StageGOpen29Q43 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC
    (wallHK_of N hI hD ht)

end wall

end Minimality.H29.TieHK
