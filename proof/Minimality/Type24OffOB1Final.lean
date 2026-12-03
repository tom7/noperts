module

public import Minimality.Type24OffOB1Res45
public import Minimality.Type24OffOB1K0G1Tie
public import Minimality.Type24OffOB1K0G1Face7
public import Minimality.Type24OffOB1K0R4Window
public import Minimality.Type24OffOB1K0R4Edge
public import Minimality.Type24OffOB1K0Q2Hz
public import Minimality.Type24OffOB1K0TieLE12
public import Minimality.LevelCorner
public import Minimality.LevelCorner2

/-!
# Type24OffOB1Final

The shortest path for type 24 off OB1.  In the K0 frame the G1 branch `vmGa x = 1` (with `t < 1`, `s <= 1`) is closed
directly by the Level Corner Slide Lemmas (`k0g1_lcsl` for `c1 < 1`, `k0g1_lcsl2` for `c1 = 1`, `c1 <= 1` by
`k0g1_c1_le_of_h4`); `vmGa x != 1` goes to `k0G1_tie`, R4 (`t > 1`) to `k0f_r4core`.  `k0OpenRAr_reduce_final` leaves no
residue; `open24Rupert_of_OpenOB1 (h1 : OpenOB1) : Open24Rupert`.  Replaces the chain Res46 - Res52 and the modules
K0G1T1, K0G1T1b, K0G1FC5, K0G1FC5a, K0G1C1, K0G1C1L (see TOOLBOX-LEAN, "Deleted with Type24OffOB1Final").
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.K0fc

namespace Minimality.T24.K0fc
open Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-! ### 1. h4 forces c1 <= 1 -/

/-- In the K0 frame at `g = 1`, `1 ≤ oblX0 x 4` forces `c1 ≤ 1` (`oblX0 x 4 - 1 = (c1 - 1) b2 / F06`-type identity,
`k0vb_A4`).  `mu`, `kJ`, `p`, `q` are not needed beyond the coordinates (`b2 > 0`). -/
theorem k0g1_c1_le_of_h4 (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) (hg : g = 1) (h4 : 1 ≤ oblX0 x 4) :
    c1 ≤ 1 := by
  have hA := k0vb_A4 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 h4
  obtain ⟨-, -, -, -, hb2, -⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  subst hg
  by_contra h; push Not at h
  nlinarith [mul_pos (sub_pos.2 h) hb2]


end Minimality.T24.K0fc

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Level Corner Slide Lemma at the right-angle vertex `x 4` of the K0 frame, `g = 1`, `c1 < 1`. -/
theorem k0g1_lcsl (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1)
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hg : g = 1) (hc1 : c1 < 1) : IsRupert (univ.image x) := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨hα, hβ, -⟩ := k0fc_frame_facts F h3
  have hγ : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := (vm_ABC_pos F).2.2
  obtain ⟨hq1, -, -⟩ := k0ws_pq h3 hα hβ hx5 hdec hs ht ht1 hs1
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have I := k0vb_inner_all h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨h03, h06, h36⟩ := h3
  have ne : ∀ {u : ℝ³}, 0 < ⟪u, u⟫ → u ≠ 0 := fun h hu => by simp [hu] at h
  refine Minimality.Split.LevelCorner.level_corner_euclid x 4 6 3 2 5 (x 6 - x 4) (x 3 - x 4) (x 0 - x 4)
    rfl rfl (ne hγ) (ne hβ) (ne hα) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
    · fin_cases i <;> simp [k0fc_cC, hg] <;> linarith
    · fin_cases i <;> simp [k0fc_cB] <;> linarith
  · rw [(I 2).2.2]; simp [k0fc_cC, hg]
  · rw [(I 2).2.1]; exact mul_pos (by simpa [k0fc_cB] using pb2) hβ
  · intro i hiJ hiP
    rw [(I i).2.2]
    refine mul_lt_of_lt_one_left hγ ?_
    fin_cases i <;> simp [k0fc_cC] at hiJ hiP ⊢ <;> linarith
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
      fin_cases i <;> simp [k0fc_cC, k0fc_cB, hg] at h0' hiW ⊢ <;> linarith
    nlinarith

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


theorem k0f_g1core (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1) (hst : 1 < s + t)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : 1 ≤ oblX0 x 4) (hDK : k0DK x ≤ 0)
    (hB1 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hcorner : ¬ K0CornerOK x) :
    Gen.LexAny F ∨ Gen.AnyFaceChord F ∨ IsRupert (univ.image x) := by
  by_cases hg : vmGa x = 1
  · obtain ⟨a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5⟩ := k0vb_coords F hc hRA hdec
    have h3 := k0Orth3_of_frame hc hRA hdec
    have hg1 : g = 1 := by rw [← (k0vb_vm F h3 a2 b2 g hx2).1]; exact hg
    have hle := k0g1_c1_le_of_h4 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hg1 h4
    rcases hle.lt_or_eq with h | h
    · exact Or.inr (Or.inr (k0g1_lcsl F hc hRA hdec hs ht ht1 hs1 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hg1 h))
    · exact Or.inr (Or.inr (k0g1_lcsl2 F hc hRA hdec hs ht ht1 hs1 hkJ a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hg1 h))
  by_cases hS : s = 1 ∧ k0DK x = 0
  · obtain ⟨hs', hD'⟩ := hS
    subst hs'
    exact Or.inl (k0S_e43 F (k0Orth3_of_frame hc hRA hdec) (by simpa using hdec) ht ht1 hkJ hD')
  rcases k0G1_tie F hc hRA hdec hs ht ht1 hs1 hst hkJ h4 hDK hB1 hB3 hcorner hg hS with l | l
  exacts [Or.inl l, Or.inr (Or.inl l)]

theorem k0f_r4core (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht1 : 1 < t) (hs1 : s ≤ 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hDK : k0DK x ≤ 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hA : ¬ K0CornA x) (hB : ¬ K0CornB x) (hC : ¬ K0CornC x) (hO : ¬ H24K.SAT.OB1 x) :
    Gen.LexAny F ∨ Gen.AnyFaceChord F := by
  rcases lt_or_eq_of_le hs1 with hlt | heq
  · rcases lt_trichotomy (oblX0 x 4) (t * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)) with h | h | h
    · exact Or.inr (k0R4_window_gen F hc hRA hdec hs ht1 hlt hkJ hDK hB2 hB3 h)
    · exact Or.inl (k0R4_b2_eq1 F hc hRA hdec hs ht1 hlt hkJ hB3 h)
    · exact Or.inl (k0R4_split_b2'' F hc hRA hdec hs ht1 hs1 hkJ hB2 hB3 h hA hB hO)
  · rcases lt_or_eq_of_le hDK with hd | hd
    · by_cases hb : oblX0 x 4 ≤ t * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
      · exact Or.inl (k0R4_Q2_all' F hc hRA hdec hs ht1 heq hkJ hB2 hB3 hd hb hC hO)
      · push Not at hb
        exact Or.inl (k0R4_split_b2'' F hc hRA hdec hs ht1 hs1 hkJ hB2 hB3 hb hA hB hO)
    · exact Or.inl (k0S_e52 F (k0Orth3_of_frame hc hRA hdec) (by simpa [heq] using hdec) ht1 hkJ hd)

theorem k0OpenRAr_reduce_final {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hcorner : ¬ K0CornerOK x)
    (p : K0OpenRAr F s t) : Gen.LexAny F ∨ Gen.SplitAny F ∨ Gen.AnyFaceChord F ∨ IsRupert (univ.image x) := by
  obtain ⟨⟨⟨hkJ, -⟩, hDK⟩, hc, hcm⟩ := id p
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.2.1 hO
  have b4 := resid24_b1245 h.2.2.1 hO
  rcases k0OpenRAr_reduce7 h hO hdec hs ht hst p with l | l | r
  · exact Or.inl l
  · exact Or.inr (Or.inl l)
  rcases r with ⟨h1, h2, r'⟩ | ⟨h1, h2, r'⟩
  · rcases r' with ⟨ht1, hs1, hW, hU⟩ | ⟨ht1, hs1, -⟩
    · rcases k0f_g1core F h1 h2 hdec hs ht ht1 hs1 hst hkJ h4 hDK b4 b3 hcorner with l | l | r
      · exact Or.inl l
      · exact Or.inr (Or.inr (Or.inl l))
      · exact Or.inr (Or.inr (Or.inr r))
    · have h3 := k0Orth3_of_frame h1 h2 hdec
      rcases k0f_r4core F h1 h2 hdec hs ht1 hs1 hkJ hDK b2 b3
          (fun hh => hcorner (Or.inl ⟨h3, Or.inl hh⟩)) (fun hh => hcorner (Or.inl ⟨h3, Or.inr (Or.inl hh)⟩))
          (fun hh => hcorner (Or.inl ⟨h3, Or.inr (Or.inr hh)⟩))
          hO with l | l
      · exact Or.inl l
      · exact Or.inr (Or.inr (Or.inl l))
  · obtain ⟨hkJ', hdec'⟩ := k0_sym_data hkJ hdec
    have hc' : K0Ch64 (x ∘ Sym.pi24) := by
      obtain ⟨a1, a2⟩ := h1
      simp only [K0Ch64, Function.comp_apply, Sym.pi24_6, Sym.pi24_4, Sym.pi24_5, Sym.pi24_0]
      exact ⟨by simpa using a1, by simpa using a2⟩
    have hRA' : ⟪(x ∘ Sym.pi24) 0 - (x ∘ Sym.pi24) 4, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 4⟫ = 0 := by
      simpa [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4] using h2
    have hDK' : k0DK (x ∘ Sym.pi24) ≤ 0 := by rw [k0DK_comp_pi24 F hkJ]; exact hDK
    have e4 : oblX0 (x ∘ Sym.pi24) 4 = oblX0 x 5 := by rw [Sym.oblX0_comp_pi24]; rfl
    have e5 : oblX0 (x ∘ Sym.pi24) 5 = oblX0 x 4 := by rw [Sym.oblX0_comp_pi24]; rfl
    have e3 : oblX0 (x ∘ Sym.pi24) 3 = oblX0 x 3 := by rw [Sym.oblX0_comp_pi24]; rfl
    have f34 : oblX6 (x ∘ Sym.pi24) 4 = oblX2 x 5 := by rw [Sym.oblX6_comp_pi24]; rfl
    have f35 : oblX6 (x ∘ Sym.pi24) 5 = oblX2 x 4 := by rw [Sym.oblX6_comp_pi24]; rfl
    have g4 : oblX2 (x ∘ Sym.pi24) 4 = oblX6 x 5 := by rw [Sym.oblX2_comp_pi24]; rfl
    have g5 : oblX2 (x ∘ Sym.pi24) 5 = oblX6 x 4 := by rw [Sym.oblX2_comp_pi24]; rfl
    have g3 : oblX2 (x ∘ Sym.pi24) 3 = oblX6 x 3 := by rw [Sym.oblX2_comp_pi24]; rfl
    have hB1' : 0 < oblX0 (x ∘ Sym.pi24) 5 * oblX6 (x ∘ Sym.pi24) 4
        - oblX0 (x ∘ Sym.pi24) 4 * oblX6 (x ∘ Sym.pi24) 5 := by rw [e5, f34, e4, f35]; exact b3
    have hB3' : 0 < oblX0 (x ∘ Sym.pi24) 4 * oblX2 (x ∘ Sym.pi24) 5
        - oblX0 (x ∘ Sym.pi24) 5 * oblX2 (x ∘ Sym.pi24) 4 := by rw [e4, g5, e5, g4]; exact b4
    have hB2' : 0 < oblX0 (x ∘ Sym.pi24) 3 * oblX2 (x ∘ Sym.pi24) 5
        - oblX0 (x ∘ Sym.pi24) 5 * oblX2 (x ∘ Sym.pi24) 3 := by
      rw [e3, g5, e5, g3]; linarith
    have h3' := k0Orth3_of_frame hc' hRA' hdec'
    rcases r' with ⟨ht1, hs1, hW, hU⟩ | ⟨ht1, hs1, -⟩
    · rcases k0f_g1core (Sym.sym24 F) hc' hRA' hdec' ht hs ht1 hs1 (by linarith) hkJ'
        (by rw [e4]; exact h5) hDK' hB1' hB3' (k0r45_corner_comp hcorner) with l | l | r
      · exact Or.inl (Sym.lexAny_sym F l)
      · exact Or.inr (Or.inr (Or.inl (anyFaceChord_of_sym F l)))
      · exact Or.inr (Or.inr (Or.inr (isRupert_of_comp_pi24 r)))
    · rcases k0f_r4core (Sym.sym24 F) hc' hRA' hdec' ht ht1 hs1 hkJ' hDK' hB2' hB3'
          (fun hh => hcorner (Or.inr ⟨h3', Or.inl hh⟩)) (fun hh => hcorner (Or.inr ⟨h3', Or.inr (Or.inl hh)⟩))
          (fun hh => hcorner (Or.inr ⟨h3', Or.inr (Or.inr hh)⟩))
          (fun hh => hO ((ob1_comp_pi24 x).1 hh)) with l | l
      · exact Or.inl (Sym.lexAny_sym F l)
      · exact Or.inr (Or.inr (Or.inl (anyFaceChord_of_sym F l)))

/-- Every All28 hole point off OB1 is Rupert. -/
theorem resW_dispatch_final {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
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
    rcases k0OpenRAr_reduce_final h hO hd hs ht hst hc p with l | l | l | r
    · exact (hL l).elim
    · exact (hS l).elim
    · exact (hA l).elim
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


/-- Type 24 off OB1 is closed: only `OpenOB1` remains. -/
theorem open24Rupert_of_OpenOB1 (h1 : OpenOB1) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  rcases all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  exact resW_dispatch_final hH hO hr

end Minimality.T24.OSpec
