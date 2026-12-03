module

public import Minimality.Type24OffOB1Res49
public import Minimality.Type24OffOB1K0G1C1
public import Minimality.LevelCorner

/-!
# Type24OffOB1Res50

All50: All49 with the c1 < 1 part of the G1 residue (Nar5) closed by the Level Corner Slide Lemma at corner x4 (c = 4, J = 6, M = 3, P = 2, W = 5, g = x0 - x4; k0g1_lcsl); the residue K0G1Nar6 is Nar5 with c1 = 1. open24Rupert_of_split_All50 (h1 : OpenOB1) (h2 : OpenSpecialAll50).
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

/-- Nar5 with `c1 = 1`: the part of the residue the Level Corner Slide Lemma does not reach. -/
def K0G1Nar6 (F : S0xFac 9 s0x_S24 x) : Prop :=
  K0G1Nar5 F ∧ ⟪x 1 - x 4, x 6 - x 4⟫ = vmC x

theorem k0g1_lcsl_nar5 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1) (h4 : 1 ≤ oblX0 x 4)
    (hN : K0G1Nar5 F) : IsRupert (univ.image x) ∨ K0G1Nar6 F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  have hN' := hN
  obtain ⟨hga, a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5, -⟩ := hN'
  have hg : g = 1 := by rw [← (k0vb_vm F h3 a2 b2 g hx2).1]; exact hga
  have hle := k0g1_c1_le_of_h4 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hg h4
  rcases hle.lt_or_eq with h | h
  · exact Or.inl (k0g1_lcsl F hc hRA hdec hs ht ht1 hs1 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hg h)
  · right
    refine ⟨hN, ?_⟩
    have I := k0vb_inner_all h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
    rw [(I 1).2.2]
    simp [k0fc_cC, h, vmC]

theorem k0r50_g1core (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1) (hst : 1 < s + t)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : 1 ≤ oblX0 x 4) (hDK : k0DK x ≤ 0)
    (hB1 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hcorner : ¬ K0CornerOK x) (hW : vmC x * wKap7 x ≤ vmA x) (hom : 0 < omega3 x) :
    Gen.LexAny F ∨ Gen.AnyFaceChord F ∨ IsRupert (univ.image x) ∨ K0G1Nar6 F := by
  rcases k0r49_g1core F hc hRA hdec hs ht ht1 hs1 hst hkJ h4 hDK hB1 hB3 hcorner hW hom with l | l | n
  · exact Or.inl l
  · exact Or.inr (Or.inl l)
  rcases k0g1_lcsl_nar5 F hc hRA hdec hs ht ht1 hs1 h4 n with r | r
  · exact Or.inr (Or.inr (Or.inl r))
  · exact Or.inr (Or.inr (Or.inr r))

def K0AsmRest13 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  t < 1 ∧ s ≤ 1 ∧ oblX2 x 3 ≤ 1 ∧ vmC x * wKap7 x ≤ vmA x ∧ K0G1Nar6 F

def K0RestRA13 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (K0Ch64 x ∧ ⟪x 0 - x 4, x 3 - x 4⟫ = 0 ∧ K0AsmRest13 F s t) ∨
  (K0Ch52 x ∧ ⟪x 0 - x 5, x 3 - x 5⟫ = 0 ∧ K0AsmRest13 (Sym.sym24 F) t s)

theorem k0OpenRAr_reduce13 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hcorner : ¬ K0CornerOK x)
    (p : K0OpenRAr F s t) : Gen.LexAny F ∨ Gen.SplitAny F ∨ Gen.AnyFaceChord F ∨ K0RestRA13 F s t ∨ IsRupert (univ.image x) := by
  obtain ⟨⟨⟨hkJ, -⟩, hDK⟩, hc, hcm⟩ := id p
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.2.1 hO
  have b4 := resid24_b1245 h.2.2.1 hO
  have hom : 0 < omega3 x := h.1.1.1
  rcases k0OpenRAr_reduce7 h hO hdec hs ht hst p with l | l | r
  · exact Or.inl l
  · exact Or.inr (Or.inl l)
  rcases r with ⟨h1, h2, r'⟩ | ⟨h1, h2, r'⟩
  · rcases r' with ⟨ht1, hs1, hW, hU⟩ | ⟨ht1, hs1, -⟩
    · rcases k0r50_g1core F h1 h2 hdec hs ht ht1 hs1 hst hkJ h4 hDK b4 b3 hcorner hU hom with l | l | r | g
      · exact Or.inl l
      · exact Or.inr (Or.inr (Or.inl l))
      · exact Or.inr (Or.inr (Or.inr (Or.inr r)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨h1, h2, ht1, hs1, hW, hU, g⟩))))
    · have h3 := k0Orth3_of_frame h1 h2 hdec
      rcases k0r48_r4core F h1 h2 hdec hs ht1 hs1 hkJ hDK b2 b3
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
    have hom' : 0 < omega3 (x ∘ Sym.pi24) := by rw [Sym.omega3_comp_pi24]; exact hom
    have h3' := k0Orth3_of_frame hc' hRA' hdec'
    rcases r' with ⟨ht1, hs1, hW, hU⟩ | ⟨ht1, hs1, -⟩
    · rcases k0r50_g1core (Sym.sym24 F) hc' hRA' hdec' ht hs ht1 hs1 (by linarith) hkJ'
        (by rw [e4]; exact h5) hDK' hB1' hB3' (k0r45_corner_comp hcorner) hU hom' with l | l | r | g
      · exact Or.inl (Sym.lexAny_sym F l)
      · exact Or.inr (Or.inr (Or.inl (anyFaceChord_of_sym F l)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (isRupert_of_comp_pi24 r))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨h1, h2, ht1, hs1, hW, hU, g⟩))))
    · rcases k0r48_r4core (Sym.sym24 F) hc' hRA' hdec' ht ht1 hs1 hkJ' hDK' hB2' hB3'
          (fun hh => hcorner (Or.inr ⟨h3', Or.inl hh⟩)) (fun hh => hcorner (Or.inr ⟨h3', Or.inr (Or.inl hh)⟩))
          (fun hh => hcorner (Or.inr ⟨h3', Or.inr (Or.inr hh)⟩))
          (fun hh => hO ((ob1_comp_pi24 x).1 hh)) with l | l
      · exact Or.inl (Sym.lexAny_sym F l)
      · exact Or.inr (Or.inr (Or.inl (anyFaceChord_of_sym F l)))

def Q45ResSTG50 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop := K0RestRA13 F s t ∧ ¬ K0CornerOK x

def Q45ResWG50 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTG50 F s t

theorem resW_dispatch_all50 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) : IsRupert (univ.image x) ∨ Q45ResWG50 F := by
  have hF := holeFull_of_hole24 h
  have hL : ¬ Gen.LexAny F := hF.1.2.2.2.1
  have hS : ¬ Gen.SplitAny F := hF.1.2.2.2.2.1
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  have hNW := noWall_of_all28 hR
  rcases resW_dispatch_all30 h hO hR with hr | ⟨s, t, hs, ht, hst, hd, hp⟩
  · exact Or.inl hr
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
    · exact Or.inl (k0cornerOK_rupert hc)
    rcases k0OpenRAr_reduce13 h hO hd hs ht hst hc p with l | l | l | r | r
    · exact (hL l).elim
    · exact (hS l).elim
    · exact (hA l).elim
    · exact Or.inr ⟨s, t, hs, ht, hst, hd, r, hc⟩
    · exact Or.inl r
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

def OpenSpecialAll50 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), Hole24 x F →
  ¬ H24K.SAT.OB1 x → Q45ResWAll28 F → Q45ResWG50 F → IsRupert (univ.image x)

theorem open24Rupert_of_split_All50 (h1 : OpenOB1) (h2 : OpenSpecialAll50) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  rcases all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  rcases resW_dispatch_all50 hH hO hr with r | g
  · exact r
  exact h2 x _ hH hO hr g




end Minimality.T24.OSpec
