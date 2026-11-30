module

public import Minimality.Type24OffOB1SpineA5j
public import Minimality.Type24ViewGen

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0a locus, part k (job SPINEA5P)

nopert229 notes/SPINEA5-SPEC.md, section SPINEA5P.
* `spa5m_hX_false`: the old 3-D crossing hypothesis of `spa5_v3a_notL_geom` is unsatisfiable on S3
  (so that lemma's `t < 1` branch was vacuous);
* `spa5_v3a_notL_geom'`: the same cell with the N3-offset crossing
  `x6 - x0 + lam (x2 - x6) = (1 - mu) e4 + mu e5 + h N3`;
* `spa5p_c1_le`: `c1 ≤ 1` in the x1 frame from `a4, a5 ≥ 1` and `omega3 > 0`;
* `spa5_E_cell'`, `spa5_Em_cell'`: the E / Em cells with `c1 ≤ 1` and `s > 0` derived.
-/

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4

open Minimality.T24.ViewGen Minimality.LexCell
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- The old hypothesis `hX` of `spa5_v3a_notL_geom` (a 3-D equality) is unsatisfiable on S3. -/
theorem spa5m_hX_false {F : S0xFac 9 s0x_S24 x} {α β lam mu : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hX : x 6 + lam • (x 2 - x 6) = (1 - mu) • x 4 + mu • x 5) : False := by
  have S := spa5n_S3 (F := F) hd
  have e6 : ⟪F.N 3, x 6 - x 0⟫ = F.f 3 (x 6) := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; ring
  have e4 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have e5 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have hX' : x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) := by
    calc x 6 - x 0 + lam • (x 2 - x 6) = (x 6 + lam • (x 2 - x 6)) - x 0 := by abel
      _ = ((1 - mu) • x 4 + mu • x 5) - x 0 := by rw [hX]
      _ = _ := by module
  have := congrArg (fun w => ⟪F.N 3, w⟫) hX'
  simp only [inner_add_right, real_inner_smul_right, S, e6, e4, e5] at this
  linarith [F.neg 3 6 (by decide)]

/-- `c1 ≤ 1` for the frame coefficient of `x 1 - x 0 = a e4 + b e5 + c1 e6`, from `a3 ≥ 1` and `ω3 > 0`. -/
theorem spa5p_c1_le {F : S0xFac 9 s0x_S24 x} {s t α β a b c1 : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) : c1 ≤ 1 := by
  have T := M4.type24OfFac F
  have a3 := obl3_a F hdec
  have ha3 : 1 ≤ oblX0 x 3 := by rw [a3]; nlinarith
  have hbc : 1 < oblX2 x 3 + oblX6 x 3 := by
    unfold omega3 at hω
    rcases div_pos_iff.1 hω with ⟨h, -⟩ | ⟨-, h⟩
    · linarith
    · linarith
  have S := spa5n_S3 (F := F) hd
  have n3 : ∀ i j : Fin 7, ⟪F.N 3, x i - x j⟫ = F.f 3 (x i) - F.f 3 (x j) := fun i j => F.inner_sub 3 i j
  have z0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have z3 : F.f 3 (x 3) = 0 := F.zero 3 3 (by decide)
  have h26 : F.f 3 (x 2) = F.f 3 (x 6) := by have := n3 2 6; linarith
  have f1 : F.f 3 (x 1) = c1 * F.f 3 (x 6) := by
    have := congrArg (fun w => ⟪F.N 3, w⟫) hx1
    simp only [inner_add_right, real_inner_smul_right] at this
    have e4 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by rw [n3, F.zero 3 4 (by decide), z0]; ring
    have e5 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by rw [n3, F.zero 3 5 (by decide), z0]; ring
    rw [e4, e5, n3, n3, z0] at this
    linarith
  have r3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    have := T.rep 3
    rw [← sub_eq_iff_eq_add'] at this
    rw [← this]; abel
  have := congrArg (fun w => ⟪F.N 3, w⟫) r3
  simp only [inner_add_right, real_inner_smul_right, n3] at this
  have h6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  rw [z3, z0, h26, f1] at this
  -- this : 0 - c1 F6 = a3 (0 - c1 F6) + b3 (F6 - c1 F6) + c3 (F6 - c1 F6)
  have key : c1 * (oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1) = oblX2 x 3 + oblX6 x 3 := by
    have : F.f 3 (x 6) * (c1 * (oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1) - (oblX2 x 3 + oblX6 x 3)) = 0 := by
      linear_combination this
    have := (mul_eq_zero.1 this).resolve_left h6.ne
    linarith
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.2 hc) (show 0 < oblX0 x 3 + oblX2 x 3 + oblX6 x 3 - 1 by linarith)]

theorem spa5_v3a_notL_geom' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (ht1 : t ≠ 1)
    (h126 : 0 < ⟪F.N 5, x 0 - x 4⟫)
    (hL4 : ⟪x 4, x 3 - x 6⟫ < ⟪x 0, x 3 - x 6⟫)
    (hS : ¬ (max ⟪x 4 - x 0, x 3 - x 0⟫ ⟪x 4 - x 0, x 6 - x 0⟫ ≤ min ⟪x 4 - x 0, x 4 - x 0⟫ ⟪x 4 - x 0, x 2 - x 0⟫ ∨
      max ⟪x 4 - x 0, x 4 - x 0⟫ ⟪x 4 - x 0, x 2 - x 0⟫ ≤ min ⟪x 4 - x 0, x 3 - x 0⟫ ⟪x 4 - x 0, x 6 - x 0⟫))
    (hX : t < 1 → ∃ lam mu h : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ 0 ≤ mu ∧ mu ≤ 1 ∧
      x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3) :
    Gen.LexAny F := by
  have hab := spa5_beta_ge_one' hT hn hNT hd
  obtain ⟨u, v, -, ha, -⟩ := spa5_u_geom hT hn hd
  obtain ⟨hs, f3, f4, f7, hr, p5, e6⟩ := spa5m_facets F ht (by linarith [hab.1]) (by linarith [hab.2]) hd hdec
  have T := type24OfFac F
  have hne : x 4 - x 0 ≠ 0 := sub_ne_zero.2 (fun h => absurd (T.inj h) (by decide))
  have hg : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.2 hne
  have c1 : ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := rfl
  have E3 : ⟪x 4 - x 0, x 3 - x 0⟫ = s * ⟪x 4 - x 0, x 4 - x 0⟫ + t * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have E2 : ⟪x 4 - x 0, x 2 - x 0⟫ = ⟪x 4 - x 0, x 6 - x 0⟫ + β * ⟪x 4 - x 0, x 5 - x 0⟫ -
      (-α) * ⟪x 4 - x 0, x 4 - x 0⟫ := by
    have : x 2 - x 0 = (α • (x 4 - x 0) + β • (x 5 - x 0)) + (x 6 - x 0) := by rw [← hd]; abel
    rw [this, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  have hLE : ⟪x 4 - x 0, x 3 - x 0⟫ < ⟪x 4 - x 0, x 6 - x 0⟫ := by
    have : ⟪x 4 - x 0, x 3 - x 6⟫ = ⟪x 4 - x 0, x 3 - x 0⟫ - ⟪x 4 - x 0, x 6 - x 0⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    have h2 : ⟪x 4 - x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫ - ⟪x 0, x 3 - x 6⟫ := inner_sub_left _ _ _
    linarith
  have hS' := spa5_v3a4 hS
  have hNS : spa5mNS ⟪x 4 - x 0, x 3 - x 0⟫ ⟪x 4 - x 0, x 6 - x 0⟫ ⟪x 4 - x 0, x 4 - x 0⟫ ⟪x 4 - x 0, x 2 - x 0⟫ :=
    ⟨hS'.2, hS'.1⟩
  rcases lt_or_gt_of_ne ht1 with hlt | hgt
  · -- t < 1: 5-cycle 2 5 3 4 6
    obtain ⟨lam, mu, h, hl, hl1, hm, hm1, hK⟩ := hX hlt
    have hK' : ⟪x 4 - x 0, x 6 - x 0⟫ + lam * (⟪x 4 - x 0, x 2 - x 0⟫ - ⟪x 4 - x 0, x 6 - x 0⟫) =
        (1 - mu) * ⟪x 4 - x 0, x 4 - x 0⟫ + mu * ⟪x 4 - x 0, x 5 - x 0⟫ := by
      have h4N : ⟪x 4 - x 0, F.N 3⟫ = 0 := by
        rw [real_inner_comm, F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
      have := congrArg (fun w => ⟪x 4 - x 0, w⟫) hK
      simp only [inner_add_right, real_inner_smul_right, h4N] at this
      have e : ⟪x 4 - x 0, x 2 - x 6⟫ = ⟪x 4 - x 0, x 2 - x 0⟫ - ⟪x 4 - x 0, x 6 - x 0⟫ := by
        rw [← inner_sub_right]; congr 1; abel
      rw [e] at this
      linear_combination this
    have hF := spa5m_F235_geom F hs hd hdec
    obtain ⟨n1, n2, n3, n4, n5⟩ := spa5m_five (g := ⟪x 4 - x 0, x 4 - x 0⟫) (c := ⟪x 4 - x 0, x 5 - x 0⟫)
      hg ht hlt hab.2 E3 E2 hF hLE hl hl1 hm hm1 hK' hNS
    have hz := spa5m_robUni5 (z := fun i : ZMod 5 => ⟪x (rimV3b i), x 0 - x 4⟫) (by
      show spa5mNS ⟪x 2, x 0 - x 4⟫ ⟪x 3, x 0 - x 4⟫ ⟪x 5, x 0 - x 4⟫ ⟪x 4, x 0 - x 4⟫
      rw [spa5m_z x 2, spa5m_z x 3, spa5m_z x 5, spa5m_z x 4]; exact spa5mNS_aff n1) (by
      show spa5mNS ⟪x 2, x 0 - x 4⟫ ⟪x 3, x 0 - x 4⟫ ⟪x 5, x 0 - x 4⟫ ⟪x 6, x 0 - x 4⟫
      rw [spa5m_z x 2, spa5m_z x 3, spa5m_z x 5, spa5m_z x 6]; exact spa5mNS_aff n2) (by
      show spa5mNS ⟪x 2, x 0 - x 4⟫ ⟪x 4, x 0 - x 4⟫ ⟪x 5, x 0 - x 4⟫ ⟪x 6, x 0 - x 4⟫
      rw [spa5m_z x 2, spa5m_z x 4, spa5m_z x 5, spa5m_z x 6]; exact spa5mNS_aff n3) (by
      show spa5mNS ⟪x 2, x 0 - x 4⟫ ⟪x 4, x 0 - x 4⟫ ⟪x 3, x 0 - x 4⟫ ⟪x 6, x 0 - x 4⟫
      rw [spa5m_z x 2, spa5m_z x 4, spa5m_z x 3, spa5m_z x 6]; exact spa5mNS_aff n4) (by
      show spa5mNS ⟪x 5, x 0 - x 4⟫ ⟪x 4, x 0 - x 4⟫ ⟪x 3, x 0 - x 4⟫ ⟪x 6, x 0 - x 4⟫
      rw [spa5m_z x 5, spa5m_z x 4, spa5m_z x 3, spa5m_z x 6]; exact spa5mNS_aff n5)
    have f6 : ⟪F.N 6, x 0 - x 4⟫ < 0 := by
      rw [e6]
      have h1 : 0 < s * ⟪F.N 6, x 4 - x 0⟫ := by rw [hr]; exact mul_pos (by linarith) p5
      have := (mul_pos_iff_of_pos_left hs).1 h1
      linarith
    exact lexAny_of_view_R F levV3a (fun _ => 0) rimV3b UV3b DnV3b
      [(3, 1, .pos), (4, 1, .pos), (5, 0, .pos), (6, 0, .neg), (7, 0, .neg)] ⟨f3, f4, h126, f6, f7⟩ []
      trivial (by decide) (robUniLex_of_robUni_fst hz)
  · -- t > 1: 4-cycle 3 4 6 2
    have f6 : 0 < ⟪F.N 6, x 0 - x 4⟫ := by
      rw [e6]
      have h1 : s * ⟪F.N 6, x 4 - x 0⟫ < 0 := by rw [hr]; nlinarith
      by_contra hh
      push Not at hh
      nlinarith [mul_nonneg hs.le (show 0 ≤ ⟪F.N 6, x 4 - x 0⟫ by linarith)]
    have hz := spa5m_robUni4 (z := fun i : ZMod 4 => ⟪x (rimV3a i), x 0 - x 4⟫) (by
      show spa5mNS ⟪x 3, x 0 - x 4⟫ ⟪x 6, x 0 - x 4⟫ ⟪x 4, x 0 - x 4⟫ ⟪x 2, x 0 - x 4⟫
      rw [spa5m_z x 3, spa5m_z x 6, spa5m_z x 4, spa5m_z x 2]; exact spa5mNS_aff hNS)
    exact lexAny_of_view_R F levV3a (fun _ => 0) rimV3a UV3a DnV3a
      [(3, 1, .pos), (4, 1, .pos), (5, 0, .pos), (6, 0, .pos), (7, 0, .neg)] ⟨f3, f4, h126, f6, f7⟩ []
      trivial (by decide) (robUniLex_of_robUni_fst hz)


/-- E cell without the hypothesis `c1 ≤ 1`.  `c1 ≤ 1` is derived (`spa5p_c1_le`) from `a4, a5 ≥ 1` and `ω3 > 0`. -/
theorem spa5_E_cell' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hst : 1 < s + t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0))
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    {lam mu h : ℝ} (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hX : x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3)
    (hwB : 0 < ⟪x 5 - x 0, x 2 - x 6⟫)
    (hTn : ⟪x 1 - x 0, x 2 - x 6⟫ < 0) : Gen.LexAny F := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  have hs := (spa5m_facets F ht (by linarith) (by linarith) hd hdec).1
  exact spa5_E_cell hT hn hNT hd hdec ht hst hx1 (spa5p_c1_le (F := F) hd hdec hs ht h4 h5 hω hx1) hm hm1 hX hwB hTn

/-- Em cell without the hypothesis `c1 ≤ 1`.  `c1 ≤ 1` is derived (`spa5p_c1_le`) from `a4, a5 ≥ 1` and `ω3 > 0`. -/
theorem spa5_Em_cell' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hst : 1 < s + t) {a b c1 : ℝ}
    (hx1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0))
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    {lam mu h : ℝ} (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (hX : x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3)
    (hwB : 0 < ⟪x 5 - x 0, x 2 - x 6⟫)
    (hTp : 0 < ⟪x 1 - x 0, x 2 - x 6⟫) (hz : 0 < ⟪x 2 - x 1, x 5 - x 0⟫) : Gen.LexAny F := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  have hs := (spa5m_facets F ht (by linarith) (by linarith) hd hdec).1
  exact spa5_Em_cell hT hn hNT hd hdec ht hst hx1 (spa5p_c1_le (F := F) hd hdec hs ht h4 h5 hω hx1) hm hm1 hX hwB hTp hz

end Minimality.T24.OSpec
