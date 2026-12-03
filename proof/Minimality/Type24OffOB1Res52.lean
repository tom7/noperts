module

public import Minimality.Type24OffOB1Res51
public import Minimality.LevelCorner2

/-!
# Type24OffOB1Res52

All52: the c1 = 1 residue of the G1 branch (K0G1Nar6, hence K0G1Nar7 / K0RestRA14) closed by the Level Corner Slide Lemma with several level points at corner x4 (c, J, M, P, W) = (4, 6, 3, 2, 5), g = x0 - x4 (k0g1_lcsl2: x1 level with slope a1 q - b1 p > 0, x2 = mu x5 + e6 on the ray of W). resW_dispatch_all52 leaves no residue; openSpecialAll51_proved : OpenSpecialAll51; open24Rupert_of_OpenOB1 (h1 : OpenOB1) : Open24Rupert.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.K0fc

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Level Corner Slide Lemma with several level points at the right-angle vertex `x 4` of the K0
frame, `g = 1`, `c1 = 1`: `x 1` and `x 2` are both level with `J = x 6`; `x 1` is no steeper than
`W = x 5` since `a1 q - b1 p > 0`, `x 2 = mu x 5 + e6` lies on the ray of `W`. -/
theorem k0g1_lcsl2 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hg : g = 1) (hc1 : c1 = 1) : IsRupert (univ.image x) := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨hα, hβ, -⟩ := k0fc_frame_facts F h3
  have hγ : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := (vm_ABC_pos F).2.2
  obtain ⟨hq1, -, -⟩ := k0ws_pq h3 hα hβ hx5 hdec hs ht ht1 hs1
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2, hb2⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  have h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2, hg]; module
  obtain ⟨-, -, -, -, -, -, -, -, hKB, -⟩ := k0g1f_facts F hx1 hx5 h2
  have I := k0vb_inner_all h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have hk : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ * ⟪x 3 - x 4, x 3 - x 4⟫ * (a1 * q - b1 * p) :=
    mul_pos (mul_pos hα hβ) hKB
  obtain ⟨h03, h06, h36⟩ := h3
  have ne : ∀ {u : ℝ³}, 0 < ⟪u, u⟫ → u ≠ 0 := fun h hu => by simp [hu] at h
  refine Minimality.Split.LevelCorner.level_corner_euclid2 x 4 6 3 2 5 (x 6 - x 4) (x 3 - x 4)
    (x 0 - x 4) rfl rfl (ne hγ) (ne hβ) (ne hα) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [real_inner_comm]; exact h36
  · rw [real_inner_comm]; exact h06
  · rw [real_inner_comm]; exact h03
  · intro i h4 h6 h3'
    rw [(I i).1]
    refine mul_pos ?_ hα
    fin_cases i <;> simp [k0fc_cA] at h4 h6 h3' ⊢ <;> assumption
  · intro i
    rw [(I i).2.2, (I i).2.1]
    refine ⟨mul_nonneg ?_ hγ.le, mul_nonneg ?_ hβ.le⟩
    · fin_cases i <;> simp [k0fc_cC, hg]
      linarith
    · fin_cases i <;> simp [k0fc_cB] <;> linarith
  · rw [(I 2).2.2]; simp [k0fc_cC, hg]
  · rw [(I 2).2.1]; exact mul_pos (by simpa [k0fc_cB] using pb2) hβ
  · intro i hiJ
    rw [(I i).2.2, (I i).2.1, (I i).1, (I 5).2.1, (I 5).1]
    generalize ⟪x 0 - x 4, x 0 - x 4⟫ = α at hα hk ⊢
    generalize ⟪x 3 - x 4, x 3 - x 4⟫ = β at hβ hk ⊢
    generalize ⟪x 6 - x 4, x 6 - x 4⟫ = γ at hγ ⊢
    fin_cases i
    · left; simp [k0fc_cC, hγ]
    · right
      refine ⟨by simp [k0fc_cC, hc1], mul_pos (by simpa [k0fc_cB] using pb1) hβ, ?_⟩
      simp only [k0fc_cA, k0fc_cB]
      simp
      nlinarith [hk]
    · right
      refine ⟨by simp [k0fc_cC, hg], mul_pos (by simpa [k0fc_cB] using pb2) hβ, ?_⟩
      simp only [k0fc_cA, k0fc_cB]
      simp [ha2, hb2]
      nlinarith [hk]
    · left; simp [k0fc_cC, hγ]
    · left; simp [k0fc_cC, hγ]
    · left; simp [k0fc_cC, hγ]
    · exact absurd rfl hiJ
  · rw [(I 5).2.2]; simp [k0fc_cC]
  · rw [(I 5).2.1]
    have : k0fc_cB b1 b2 q 5 = q := by simp [k0fc_cB]
    rw [this]; nlinarith
  · intro i hiW h0
    rw [(I i).2.2] at h0
    rw [(I i).2.1]
    have h0' : k0fc_cC c1 g i = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h hγ.ne'
    have : k0fc_cB b1 b2 q i ≤ 1 := by
      fin_cases i <;> simp [k0fc_cC, k0fc_cB, hg] at h0' hiW ⊢
      linarith
    nlinarith

/-- Nar6 (`c1 = 1`) is closed by `k0g1_lcsl2` (needs `hkJ` for `x 2 = mu x 5 + e6`). -/
theorem k0r52_nar6 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hN : K0G1Nar6 F) : IsRupert (univ.image x) := by
  obtain ⟨⟨hga, a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5, -⟩, hc1'⟩ := hN
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨-, -, hCp⟩ := vm_ABC_pos F
  obtain ⟨hGa, -⟩ := k0vb_vm F h3 a2 b2 g hx2
  have hg1 : g = 1 := by rw [← hGa]; exact hga
  have hc1 : c1 = 1 := by
    have I := k0vb_inner_all h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
    rw [(I 1).2.2] at hc1'
    simp only [k0fc_cC, vmC] at hc1'
    simp at hc1'
    have : c1 * vmC x = 1 * vmC x := by simpa [vmC] using hc1'
    exact mul_right_cancel₀ hCp.ne' this
  exact k0g1_lcsl2 F hc hRA hdec hs ht ht1 hs1 hkJ a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hg1 hc1

/-- The All51 residue `K0RestRA14` is Rupert in the K0OpenRAr context (both frame orientations). -/
theorem k0r52_rest {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t)
    (r : K0RestRA14 F s t) : IsRupert (univ.image x) := by
  rcases r with ⟨h1, h2, ht1, hs1, -, -, n⟩ | ⟨h1, h2, ht1, hs1, -, -, n⟩
  · exact k0r52_nar6 F h1 h2 hdec hs ht ht1 hs1 hkJ n.1
  · obtain ⟨hkJ', hdec'⟩ := k0_sym_data hkJ hdec
    have hc' : K0Ch64 (x ∘ Sym.pi24) := by
      obtain ⟨a1, a2⟩ := h1
      simp only [K0Ch64, Function.comp_apply, Sym.pi24_6, Sym.pi24_4, Sym.pi24_5, Sym.pi24_0]
      exact ⟨by simpa using a1, by simpa using a2⟩
    have hRA' : ⟪(x ∘ Sym.pi24) 0 - (x ∘ Sym.pi24) 4, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 4⟫ = 0 := by
      simpa [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4] using h2
    exact isRupert_of_comp_pi24
      (k0r52_nar6 (Sym.sym24 F) hc' hRA' hdec' ht hs ht1 hs1 hkJ' n.1)

/-- The W-residue dispatch with nothing left: every All28 hole point off OB1 is Rupert. -/
theorem resW_dispatch_all52 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) : IsRupert (univ.image x) := by
  have hF := holeFull_of_hole24 h
  have hL : ¬ Gen.LexAny F := hF.1.2.2.2.1
  have hS : ¬ Gen.SplitAny F := hF.1.2.2.2.2.1
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  have hNW := noWall_of_all28 hR
  rcases resW_dispatch_all30 h hO hR with hr | ⟨s, t, hs, ht, hst, hd, hp⟩
  · exact hr
  rcases hp with p | p | p | p | p
  · rcases j0a_reduce h hO hd hs ht hst p with l | r
    · exact (hL l).elim
    rcases j0resA_to38 h hO hd r with l | r1
    · exact (hL l).elim
    rcases j0resA_to41 h hO hNW hd hs ht hst p r1 with l | r2
    · exact (hL l).elim
    exact (hL (j0resA_close42 h hO hNW hd hs ht hst p r2)).elim
  · rcases j0b_reduce h hO hd hs ht hst p with l | r
    · exact (hL l).elim
    rcases j0resB_to38 h hO hd hs ht hst p r with l | r1
    · exact (hL l).elim
    rcases j0resB_to41 h hO hNW hd hs ht hst p r1 with l | r2
    · exact (hL l).elim
    exact (hL (j0resB_close43 h hO hNW hd hs ht hst p r2)).elim
  · by_cases hc : K0CornerOK x
    · exact k0cornerOK_rupert hc
    obtain ⟨⟨⟨hkJ, -⟩, -⟩, -, -⟩ := id p
    rcases k0OpenRAr_reduce14 h hO hd hs ht hst hc p with l | l | l | r | r
    · exact (hL l).elim
    · exact (hS l).elim
    · exact (hA l).elim
    · exact k0r52_rest hkJ hd hs ht r
    · exact r
  · rcases j0c_reduce h hO hd hs ht hst p with l | r
    · exact (hL l).elim
    rcases j0resC_to38 h hO hd r with l | r1
    · exact (hL l).elim
    rcases j0resC_to41 h hO hNW hd hs ht hst p r1 with l | r2
    · exact (hL l).elim
    exact (hL (j0resC_close42 h hO hNW hd hs ht hst p r2)).elim
  · rcases j0d_reduce h hO hd hs ht hst p with l | r
    · exact (hL l).elim
    rcases j0resD_to39 h hO hd hs ht hst p r with l | r1
    · exact (hL l).elim
    rcases j0resD_to41 h hO hNW hd hs ht hst p r1 with l | r2
    · exact (hL l).elim
    exact (hL (j0resD_close43 h hO hNW hd hs ht hst p r2)).elim

/-- The All51 special residue is closed (it never needs its `Q45ResWG51` hypothesis). -/
theorem openSpecialAll51_proved : OpenSpecialAll51 :=
  fun _ _ hH hO hR _ => resW_dispatch_all52 hH hO hR

/-- Type 24 off OB1 is closed: only `OpenOB1` remains. -/
theorem open24Rupert_of_OpenOB1 (h1 : OpenOB1) : Open24Rupert :=
  open24Rupert_of_split_All51 h1 openSpecialAll51_proved

end Minimality.T24.OSpec
