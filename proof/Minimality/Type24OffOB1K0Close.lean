module

public import MathlibSubset
public import Minimality.Type24OffOB1All28
public import Minimality.Type24OffOB1K0C4le
public import Minimality.Type24OffOB1K0Regime
public import Minimality.Type24OffOB1K0Tie
public import Minimality.Type24OffOB1K0TieGap
public import Minimality.Type24OffOB1Res26

/-!
# Type24OffOB1K0Close

ResK0K closer resK0K_close_v1: ResK0K gives LexAny, the open right-angle stratum K0OpenRA, or named remainders (each with its sym24 mirror): K0RemC4 (c4 <= 1 with the B1 frame sign not strict; lexAny_of_v4603_c4le needs it), K0RemTieW (tie, t < 1, w3 <= w5; Carbon Q122), K0RemTieE (tie gap on the wall a4 = 1; lexAny_of_v4036_tiegap needs 1 < a4).  Built by the workflow k0-leaves-haiku-escalation (Haiku; verified by hand after a verifier false negative).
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


/-! ### Remainders (no landed leaf covers them) -/

/-- Remainder C4: Regime I, `Delta_K < 0`, `c4 ≤ 1`, and the sign `0 ≤ B` where `B` is the `hb1` of `lexAny_of_v4603_c4le`. -/
def K0RemC4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  K0RegI F ∧ k0DK x < 0 ∧ 1 ≤ oblX0 x 4 ∧ oblX6 x 4 ≤ 1 ∧
    0 ≤ oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4

/-- Remainder TW: Regime I tie with `t < 1` and `w3 ≤ w5` (no leaf). -/
def K0RemTieW {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  K0RegI F ∧ k0DK x = 0 ∧ t < 1 ∧ ⟪x 3, x 5 - x 4⟫ ≤ ⟪x 5, x 5 - x 4⟫

/-- Remainder TE: Regime I tie with `t < 1`, `w5 < w3` and the boundary `oblX0 x 4 = 1` (`lexAny_of_v4036_tiegap` needs `1 < oblX0 x 4`). -/
def K0RemTieE {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  K0RegI F ∧ k0DK x = 0 ∧ t < 1 ∧ oblX0 x 4 = 1 ∧ ⟪x 5, x 5 - x 4⟫ < ⟪x 3, x 5 - x 4⟫

/-! ### Regime I closer -/

/-- Regime I closer with the landed leaves M5 (`c4le`), M6 (`tie_t1`), M7 (`tiegap`) and the landed 2a leaf. -/
private theorem k0_regI_v1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hI : K0RegI F) {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (h4 : 1 ≤ oblX0 x 4) (hD : k0DK x ≤ 0) :
    Gen.LexAny F ∨ K0RemC4 F ∨ K0RemTieW F t ∨ K0RemTieE F t := by
  rcases hD.lt_or_eq with hD | hD
  · by_cases hc : 1 < oblX6 x 4
    · exact Or.inl (lexAny_of_v4603_2a_dec F hkJ hI.1 s t hdec hs ht hst hD hc hI.2.1 hI.2.2)
    · have hc' : oblX6 x 4 ≤ 1 := not_lt.mp hc
      by_cases hb : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0
      · exact Or.inl (lexAny_of_v4603_c4le F hkJ hI hdec hs ht hst h4 hD hc' hb)
      · exact Or.inr (Or.inl ⟨hI, hD, h4, hc', not_lt.mp hb⟩)
  · by_cases hT : 1 ≤ t
    · exact Or.inl (lexAny_of_v4603_tie_t1 F hkJ hI hdec hs ht hst hD hT)
    · have hT' : t < 1 := not_le.mp hT
      by_cases hw : ⟪x 5, x 5 - x 4⟫ < ⟪x 3, x 5 - x 4⟫
      · by_cases h4' : 1 < oblX0 x 4
        · exact Or.inl (lexAny_of_v4036_tiegap F hkJ hI hdec hs ht hst h4' hT' hw)
        · exact Or.inr (Or.inr (Or.inr ⟨hI, hD, hT', le_antisymm (not_lt.mp h4') h4, hw⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hI, hD, hT', not_lt.mp hw⟩))

/-! ### Mirror transport of the K0 data -/

/-- Mirror transport of the K0 data to `sym24 F` (decomposition `s ↔ t`). -/
theorem k0_sym_data {s t : ℝ} (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    det3 ((x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 6) ((x ∘ Sym.pi24) 2 - (x ∘ Sym.pi24) 6)
        ((x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 6) = 0 ∧
      (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 0 =
        t • ((x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0) + s • ((x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0) := by
  refine ⟨by rw [Reg.q45_det_comp_pi24]; exact hkJ, ?_⟩
  simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
  rw [hdec]; abel

/-! ### Assembly -/

/-- **`resK0K_close_v1`**: `ResK0K` is `LexAny`, or the open right-angle chord residue, or one of the four named remainders
(C4, TW, TE) in Regime I or its mirror. -/
theorem resK0K_close_v1 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hK : ResK0K F s t) :
    Gen.LexAny F ∨ K0OpenRA x ∨ K0RemC4 F ∨ K0RemC4 (Sym.sym24 F) ∨
      K0RemTieW F t ∨ K0RemTieW (Sym.sym24 F) s ∨ K0RemTieE F t ∨ K0RemTieE (Sym.sym24 F) s := by
  obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.1 hO
  have b4 := resid24_b1245 h.2.1 hO
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  have hR12 := all26_q45_to_all12 (all27_q45_to_all26 (all28_q45_to_all27 hR))
  obtain ⟨⟨hkJ, hLoc⟩, -⟩ := hK
  have hS3 : F.f 3 (x 2) ≠ F.f 3 (x 6) := fun e => hR12.2.1 ⟨hkJ, e⟩
  have hL : Q45S4LocusJ0 F ∨ Q45S2LocusJ0_e5 x := by
    rcases hLoc with e | h' | h'
    · exact absurd e hS3
    · exact Or.inl h'
    · exact Or.inr h'
  by_cases hA : Gen.LexAny F
  · exact Or.inl hA
  right
  rcases lt_or_ge 0 (k0DK x) with hD | hD
  · exact absurd (lexAny_of_v4603_pos F hkJ hdec hs ht hst hD) hA
  rcases k0_regime F hkJ b3 b4 hL hD with c | c | c | c
  · exact Or.inl ⟨hkJ, Or.inl ⟨c, j64_tie_right F hA h4 h5 b1 b2 b3 c.1 c.2⟩⟩
  · exact Or.inl ⟨hkJ, Or.inr ⟨c, j64_tie_right_sym F hA h4 h5 b1 b2 b4 c.1 c.2⟩⟩
  · rcases k0_regI_v1 F hkJ c hdec hs ht hst h4 hD with r | r | r | r
    · exact absurd r hA
    · exact Or.inr (Or.inl r)
    · exact Or.inr (Or.inr (Or.inr (Or.inl r)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl r)))))
  · obtain ⟨hkJ', hdec'⟩ := k0_sym_data hkJ hdec
    have h5' : 1 ≤ oblX0 (x ∘ Sym.pi24) 4 := by rw [Sym.oblX0_comp_pi24, Sym.pi24_4]; exact h5
    have hD' : k0DK (x ∘ Sym.pi24) ≤ 0 := by rw [k0DK_comp_pi24 F hkJ]; exact hD
    rcases k0_regI_v1 (Sym.sym24 F) hkJ' c hdec' ht hs (by linarith) h5' hD' with r | r | r | r
    · exact absurd (Sym.lexAny_sym F r) hA
    · exact Or.inr (Or.inr (Or.inl r))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl r))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr r)))))

end Minimality.T24.OSpec
