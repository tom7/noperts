module

public import Minimality.Type24OffOB1K0TieS
public import Minimality.Type24OffOB1Res32

/-!
# Type24OffOB1Res33

Open statement All33: K0AsmRest reduced to K0AsmRest2 (G1, R4, G2 and the tie stratum t = 1, DK = 0, s = 1) by the tie letters k0tie_S1a / S1b / S2 (k0asm_rest2), on both chords (K0RestRA3; chord 52 via pi24 as in Res32). open24Rupert_of_split_All33 : OpenOB1 -> OpenSpecialAll33 -> Open24Rupert.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

def K0AsmRest2 (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  (t < 1 ∧ s ≤ 1 ∧ oblX2 x 3 ≤ 1 ∧ vmC x * wKap7 x ≤ vmA x) ∨
  (1 < t ∧ s ≤ 1) ∨
  (1 < t ∧ 1 < s ∧ vmA x ≤ wKap7 x * vmC x ∧ (s + t - 1) * wKap6 x t * vmA x ≤ (t - 1) * vmC x ∧
      (1 < oblX0 x 4 → vmC x * vmGa x * (1 - 1 / oblX0 x 4) ≤ vmA x * vmAl x)) ∨
  (t = 1 ∧ k0DK x = 0 ∧ s = 1)

theorem k0asm_rest2 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (r : K0AsmRest x s t) :
    Gen.LexAny F ∨ K0AsmRest2 x s t := by
  rcases r with a | a | a | ⟨ht1, hDK0, hn⟩ | ⟨ht1, hs1, hk0⟩
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr (Or.inl a))
  · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
  · rcases lt_trichotomy s 1 with h | h | h
    · exact Or.inl (k0tie_S1a F hkJ hc hRA hdec hs ht0 hst hB3 h4 ht1 hDK0 h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ht1, hDK0, h⟩)))
    · exact Or.inl (k0tie_S1b F hkJ hc hRA hdec ht0 hB3 h4 ht1 hDK0 h
        (by by_contra hh; exact hn ⟨h, by nlinarith [vm_ABC_pos F]⟩))
  · exact Or.inl (k0tie_S2 F hkJ hc hRA hdec hs ht0 hst hDK h4 h5 ht1 hk0)

def K0RestRA3 {x : Fin 7 → ℝ³} (_F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (K0Ch64 x ∧ ⟪x 0 - x 4, x 3 - x 4⟫ = 0 ∧ K0AsmRest2 x s t) ∨
  (K0Ch52 x ∧ ⟪x 0 - x 5, x 3 - x 5⟫ = 0 ∧ K0AsmRest2 (x ∘ Sym.pi24) t s)

theorem k0OpenRAr_reduce3 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : K0OpenRAr F s t) : Gen.LexAny F ∨ K0RestRA3 F s t := by
  obtain ⟨⟨⟨hkJ, hb⟩, hDK⟩, hc, hcm⟩ := p
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases k0asm_chord64 F h hO hkJ h1 h2 hdec hs ht hst hDK hc with r | r0
    · exact Or.inl r
    · obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
      obtain ⟨-, -, hB3⟩ := resid24_frame_signs h.2.2.1 hO
      rcases k0asm_rest2 F hkJ h1 h2 hdec hs ht hst hDK hB3 h4 h5 r0 with l | r
      · exact Or.inl l
      · exact Or.inr (Or.inl ⟨h1, h2, r⟩)
  · obtain ⟨hkJ', hdec'⟩ := k0_sym_data hkJ hdec
    obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
    obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.2.1 hO
    have b4 := resid24_b1245 h.2.2.1 hO
    have hΔ : 0 ≤ Delta24 x := h.1.1.2.2.2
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
    have f33 : oblX6 (x ∘ Sym.pi24) 3 = oblX2 x 3 := by rw [Sym.oblX6_comp_pi24]; rfl
    have f34 : oblX6 (x ∘ Sym.pi24) 4 = oblX2 x 5 := by rw [Sym.oblX6_comp_pi24]; rfl
    have g4 : oblX2 (x ∘ Sym.pi24) 4 = oblX6 x 5 := by rw [Sym.oblX2_comp_pi24]; rfl
    have g5 : oblX2 (x ∘ Sym.pi24) 5 = oblX6 x 4 := by rw [Sym.oblX2_comp_pi24]; rfl
    rcases k0asm_chord64_dat (Sym.sym24 F) hkJ' hc' hRA' hdec' ht hs (by linarith) hDK' hcm
      (by rw [e4, e3, f33, f34]; nlinarith) (by rw [e4, e5, g4, g5]; nlinarith) (by rw [e4]; exact h5)
      (by rw [e5]; exact h4) (by rw [Sym.Delta24_comp_pi24]; exact hΔ) with r | r0
    · exact Or.inl (Sym.lexAny_sym F r)
    · rcases k0asm_rest2 (Sym.sym24 F) hkJ' hc' hRA' hdec' ht hs (by linarith) hDK'
        (by rw [e4, e5, g4, g5]; nlinarith) (by rw [e4]; exact h5) (by rw [e5]; exact h4) r0 with l | r
      · exact Or.inl (Sym.lexAny_sym F l)
      · exact Or.inr (Or.inr ⟨h1, h2, r⟩)

def Q45ResSTG33 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ResJ0aF F s ∨ ResJ0bF F s ∨ K0RestRA3 F s t ∨ ResJ0cF F t ∨ ResJ0dF F t

def Q45ResWG33 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTG33 F s t

theorem resW_dispatch_all33 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) : IsRupert (univ.image x) ∨ Q45ResWG33 F := by
  have hF := holeFull_of_hole24 h
  rcases resW_dispatch_all30 h hO hR with hr | ⟨s, t, hs, ht, hst, hd, hp⟩
  · exact Or.inl hr
  · refine Or.inr ⟨s, t, hs, ht, hst, hd, ?_⟩
    rcases hp with p | p | p | p | p
    · exact Or.inl p
    · exact Or.inr (Or.inl p)
    · rcases k0OpenRAr_reduce3 h hO hd hs ht hst p with l | r
      · exact (hF.1.2.2.2.1 l).elim
      · exact Or.inr (Or.inr (Or.inl r))
    · exact Or.inr (Or.inr (Or.inr (Or.inl p)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr p)))

def OpenSpecialAll33 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), Hole24 x F →
  ¬ H24K.SAT.OB1 x → Q45ResWAll28 F → Q45ResWG33 F → IsRupert (univ.image x)

theorem open24Rupert_of_split_All33 (h1 : OpenOB1) (h2 : OpenSpecialAll33) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  rcases all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  rcases resW_dispatch_all33 hH hO hr with r | g
  · exact r
  exact h2 x _ hH hO hr g

end Minimality.T24.OSpec
