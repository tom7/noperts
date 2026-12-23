module

public import MathlibSubset
public import Minimality.Type24OffOB1K0G2D12
public import Minimality.Type24OffOB1Res38

/-!
# Type24OffOB1Res40

All40 split: open24Rupert_of_split_All40 (h1 : OpenOB1) (h2 : OpenSpecialAll40).  K0 regime G2 removed on both chords (k0asm_G2, Type24OffOB1K0G2D12; chord 52 via sym24 F, x o pi24, s t swapped).  K0AsmRest6 = G1 \/ R4 (minus s < 1, DK = 0); K0RestRA7; dispatch rebuilt from resW_dispatch_all30 through k0OpenRAr_reduce7.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- `K0AsmRest5` without the G2 disjunct (`1 < t`, `1 < s`). -/
def K0AsmRest6 (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  (t < 1 ∧ s ≤ 1 ∧ oblX2 x 3 ≤ 1 ∧ vmC x * wKap7 x ≤ vmA x) ∨
  (1 < t ∧ s ≤ 1 ∧ (s < 1 → k0DK x ≠ 0))

def K0RestRA7 {x : Fin 7 → ℝ³} (_F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (K0Ch64 x ∧ ⟪x 0 - x 4, x 3 - x 4⟫ = 0 ∧ K0AsmRest6 x s t) ∨
  (K0Ch52 x ∧ ⟪x 0 - x 5, x 3 - x 5⟫ = 0 ∧ K0AsmRest6 (x ∘ Sym.pi24) t s)

theorem k0OpenRAr_reduce7 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : K0OpenRAr F s t) : Gen.LexAny F ∨ Gen.SplitAny F ∨ K0RestRA7 F s t := by
  obtain ⟨⟨⟨hkJ, -⟩, hDK⟩, hc, hcm⟩ := id p
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.1 hO
  have b4 := resid24_b1245 h.2.1 hO
  rcases k0OpenRAr_reduce6 h hO hdec hs ht hst p with l | l | r
  · exact Or.inl l
  · exact Or.inr (Or.inl l)
  rcases r with ⟨h1, h2, r'⟩ | ⟨h1, h2, r'⟩
  · rcases r' with a | a | ⟨ht1, hs1, hW, hU, hM⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inl a⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inr a⟩))
    · exact Or.inl (k0asm_G2 F hO hkJ h1 h2 hdec hs ht hst hDK b1 b2 b3 h4 h5 hc ht1 hs1 hW hU hM)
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
    have f33 : oblX6 (x ∘ Sym.pi24) 3 = oblX2 x 3 := by rw [Sym.oblX6_comp_pi24]; rfl
    have f34 : oblX6 (x ∘ Sym.pi24) 4 = oblX2 x 5 := by rw [Sym.oblX6_comp_pi24]; rfl
    have g3 : oblX2 (x ∘ Sym.pi24) 3 = oblX6 x 3 := by rw [Sym.oblX2_comp_pi24]; rfl
    have g4 : oblX2 (x ∘ Sym.pi24) 4 = oblX6 x 5 := by rw [Sym.oblX2_comp_pi24]; rfl
    have g5 : oblX2 (x ∘ Sym.pi24) 5 = oblX6 x 4 := by rw [Sym.oblX2_comp_pi24]; rfl
    rcases r' with a | a | ⟨ht1, hs1, hW, hU, hM⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, Or.inl a⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, Or.inr a⟩))
    · refine Or.inl (Sym.lexAny_sym F (k0asm_G2 (Sym.sym24 F) (fun hc => hO ((Minimality.T24.A19.ob1_comp_pi24 x).1 hc)) hkJ' hc' hRA' hdec' ht hs (by linarith) hDK'
        (by rw [e4, e3, f33, f34]; linarith only [b2, b1]) (by rw [e3, e5, g5, g3]; linarith only [b2, b1])
        (by rw [e4, e5, g4, g5]; linarith only [b4]) (by rw [e4]; exact h5) (by rw [e5]; exact h4) hcm ht1 hs1 hW hU hM))

end Minimality.T24.OSpec
