module

public import Minimality.Type24OffOB1Res47
public import Minimality.Type24OffOB1K0Q2Hz
public import Minimality.Type24OffOB1K0G1T1b
public import Minimality.Type24OffOB1K0TieLE12

/-!
# Type24OffOB1Res48

All48: R4 closed (k0R4_split_b2'', k0R4_Q2_all'); G1 g = 1 narrowed to P01 = 0 with the T1 cell or T1' at Z05 = 0 / F1 < 0 (k0G1_P01neg, k0G1_T1, k0G1_T1p)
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

/-- The G1 residue of All48: `vmGa x = 1`, the window, `P01 = 0` and the T1 cell or the T1' strata. -/
def K0G1Nar4 (F : S0xFac 9 s0x_S24 x) : Prop := vmGa x = 1 ∧
  ∃ a1 b1 c1 a2 b2 g p q : ℝ,
    x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4) ∧
    x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4) ∧
    x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) ∧
    (a2 < 1 ∨ (1 ≤ a1 ∧ (oblX6 x 3 ≤ oblX6 x 4 ∨ oblX6 x 5 < oblX6 x 3))) ∧
    vmA x * p * (1 - a1) - vmB x * b1 * q = 0 ∧
    ((vmB x * b1 < vmC x * c1 ∧
        k0t1b_cell (vmA x) (vmB x) (vmC x) a1 b1 c1 a2 b2 p q ⟪x 0 - x 5, x 3 - x 2⟫) ∨
      (vmC x * c1 = vmB x * b1 ∧ (⟪x 0 - x 5, x 3 - x 2⟫ = 0 ∨ ⟪F.N 1, x 3 - x 2⟫ < 0)))

def K0AsmRest11 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  t < 1 ∧ s ≤ 1 ∧ oblX2 x 3 ≤ 1 ∧ vmC x * wKap7 x ≤ vmA x ∧ K0G1Nar4 F

def K0RestRA11 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (K0Ch64 x ∧ ⟪x 0 - x 4, x 3 - x 4⟫ = 0 ∧ K0AsmRest11 F s t) ∨
  (K0Ch52 x ∧ ⟪x 0 - x 5, x 3 - x 5⟫ = 0 ∧ K0AsmRest11 (Sym.sym24 F) t s)

theorem k0r48_g1core (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1) (hst : 1 < s + t)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : 1 ≤ oblX0 x 4) (hDK : k0DK x ≤ 0)
    (hB1 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hcorner : ¬ K0CornerOK x) (hW : vmC x * wKap7 x ≤ vmA x) (hom : 0 < omega3 x) :
    Gen.LexAny F ∨ Gen.AnyFaceChord F ∨ K0G1Nar4 F := by
  by_cases hS : s = 1 ∧ k0DK x = 0
  · obtain ⟨hs', hD'⟩ := hS
    subst hs'
    exact Or.inl (k0S_e43 F (k0Orth3_of_frame hc hRA hdec) (by simpa using hdec) ht ht1 hkJ hD')
  by_cases hg : vmGa x = 1
  · obtain ⟨a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5⟩ := k0vb_coords F hc hRA hdec
    by_cases hfirst : a2 < 1 ∨ (1 ≤ a1 ∧ (oblX6 x 3 ≤ oblX6 x 4 ∨ oblX6 x 5 < oblX6 x 3))
    · have hres : ¬ (vmA x * p * (1 - a1) - vmB x * b1 * q < 0) →
          (vmA x * p * (1 - a1) - vmB x * b1 * q ≠ 0 ∨ vmC x * c1 < vmB x * b1) →
          Gen.AnyFaceChord F := fun hv hT1 =>
        k0G1_g1_res F hc hRA hdec hs ht ht1 hs1 hkJ hDK hB3 hW hg
          a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 (fun _ => hom) hT1
          (fun hneg => absurd hneg hv) (fun hneg => absurd hneg hv)
      rcases lt_trichotomy (vmA x * p * (1 - a1) - vmB x * b1 * q) 0 with hP | hP | hP
      · exact Or.inl (k0G1_P01neg F hc hRA hdec hs ht ht1 hs1 hkJ hDK hB3 hg
          a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hP)
      · rcases lt_trichotomy (vmB x * b1) (vmC x * c1) with hT | hT | hT
        · by_cases hcell : k0t1b_cell (vmA x) (vmB x) (vmC x) a1 b1 c1 a2 b2 p q ⟪x 0 - x 5, x 3 - x 2⟫
          · exact Or.inr (Or.inr ⟨hg, a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5, hfirst, hP,
              Or.inl ⟨hT, hcell⟩⟩)
          · exact Or.inl (k0G1_T1 F hc hRA hdec hs ht ht1 hs1 hkJ hDK hB3 hW hg
              a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hP hT hcell)
        · by_cases hZ : ⟪x 0 - x 5, x 3 - x 2⟫ = 0 ∨ ⟪F.N 1, x 3 - x 2⟫ < 0
          · exact Or.inr (Or.inr ⟨hg, a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5, hfirst, hP,
              Or.inr ⟨hT.symm, hZ⟩⟩)
          · rw [not_or, not_lt] at hZ
            exact Or.inl (k0G1_T1p F hc hRA hdec hs ht ht1 hs1 hkJ hDK hB3 hW hg
              a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hP hT.symm hZ.1 hZ.2)
        · exact Or.inr (Or.inl (hres (by rw [hP]; exact lt_irrefl _) (Or.inr hT)))
      · exact Or.inr (Or.inl (hres (not_lt.2 hP.le) (Or.inl (ne_of_gt hP))))
    · have ha2 : 1 ≤ a2 := not_lt.1 (fun h => hfirst (Or.inl h))
      have hnw : ¬ (1 ≤ a1 ∧ (oblX6 x 3 ≤ oblX6 x 4 ∨ oblX6 x 5 < oblX6 x 3)) := fun h => hfirst (Or.inr h)
      exact Or.inl (k0G1_g1_cone F hc hRA hdec hs ht ht1 hs1 hst hkJ h4 hDK hB1 hB3 hcorner hS
        a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 ha2 hnw)
  · rcases k0G1_tie F hc hRA hdec hs ht ht1 hs1 hst hkJ h4 hDK hB1 hB3 hcorner hg hS with l | l
    exacts [Or.inl l, Or.inr (Or.inl l)]

theorem k0r48_r4core (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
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

theorem k0OpenRAr_reduce11 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hcorner : ¬ K0CornerOK x)
    (p : K0OpenRAr F s t) : Gen.LexAny F ∨ Gen.SplitAny F ∨ Gen.AnyFaceChord F ∨ K0RestRA11 F s t := by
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
    · rcases k0r48_g1core F h1 h2 hdec hs ht ht1 hs1 hst hkJ h4 hDK b4 b3 hcorner hU hom with l | l | g
      · exact Or.inl l
      · exact Or.inr (Or.inr (Or.inl l))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, ht1, hs1, hW, hU, g⟩)))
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
    · rcases k0r48_g1core (Sym.sym24 F) hc' hRA' hdec' ht hs ht1 hs1 (by linarith) hkJ'
        (by rw [e4]; exact h5) hDK' hB1' hB3' (k0r45_corner_comp hcorner) hU hom' with l | l | g
      · exact Or.inl (Sym.lexAny_sym F l)
      · exact Or.inr (Or.inr (Or.inl (anyFaceChord_of_sym F l)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, ht1, hs1, hW, hU, g⟩)))
    · rcases k0r48_r4core (Sym.sym24 F) hc' hRA' hdec' ht ht1 hs1 hkJ' hDK' hB2' hB3'
          (fun hh => hcorner (Or.inr ⟨h3', Or.inl hh⟩)) (fun hh => hcorner (Or.inr ⟨h3', Or.inr (Or.inl hh)⟩))
          (fun hh => hcorner (Or.inr ⟨h3', Or.inr (Or.inr hh)⟩))
          (fun hh => hO ((ob1_comp_pi24 x).1 hh)) with l | l
      · exact Or.inl (Sym.lexAny_sym F l)
      · exact Or.inr (Or.inr (Or.inl (anyFaceChord_of_sym F l)))

def Q45ResSTG48 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop := K0RestRA11 F s t ∧ ¬ K0CornerOK x

def Q45ResWG48 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTG48 F s t

theorem resW_dispatch_all48 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) : IsRupert (univ.image x) ∨ Q45ResWG48 F := by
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
    rcases k0OpenRAr_reduce11 h hO hd hs ht hst hc p with l | l | l | r
    · exact (hL l).elim
    · exact (hS l).elim
    · exact (hA l).elim
    · exact Or.inr ⟨s, t, hs, ht, hst, hd, r, hc⟩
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

def OpenSpecialAll48 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), Hole24 x F →
  ¬ H24K.SAT.OB1 x → Q45ResWAll28 F → Q45ResWG48 F → IsRupert (univ.image x)

theorem open24Rupert_of_split_All48 (h1 : OpenOB1) (h2 : OpenSpecialAll48) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  rcases all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  rcases resW_dispatch_all48 hH hO hr with r | g
  · exact r
  exact h2 x _ hH hO hr g



end Minimality.T24.OSpec
