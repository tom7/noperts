module

public import Minimality.Type24OffOB1J0Asm4Id
public import Minimality.Type24OffOB1J0RAS1

/-!
# Type24OffOB1J0AsmI

J0 regime I (Delta_2 > 0, s <= 1) case tree: Gen.LexAny or the residue J0AsmRestI (RISK-OFFOB1-1201 J0 REGIMES I AND IV TREES; 0 leaf failures on 1485634 exact faces; eval4 on 342 residue faces: 341 cut, 1 RES). (workflow lean-tiered: haiku 1/1; sonnet r1 PROVED -> 1/1; Haiku proved j0asm_I).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! J0 REGIME I TREE (2026-12-02, scratch spec; nopert229/notes/RISK-OFFOB1-1201.md, section "J0 REGIMES I AND IV TREES").
Chord-64 frame (`J64RA64w`), x2 - x4 = (alpha, beta, gamma) = (vmAl, vmBe, vmGa), m = s + t - 1, Delta_2 = alpha - m beta.
Regime I = (Delta_2 > 0, s <= 1) (cell J0a x 64; the chord-52 cell J0c x 52 is the pi24 image).
GROUP 1 (identities, land first): j0asm4_hmid_s1, j0asm4_hm_lt.
GROUP 2 (regime): def J0AsmRestI, j0asm_I. -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Regime I residue after the tree: the pocket (`s <= 1`; `t <= 1 -> m <= alpha t`; `t < 1 -> s < 1`;
`1 < t -> 1 < beta + gamma`), where at `s = 1` neither s1_nov, LAC (`x < x7`) nor V_N7^A holds, at `s < 1` none of
W_tlt1 / W_t1 / W_tgt1 / D05 holds, and none of D15, D06m, D03p, VBCp_core, D36p, D36m, lac_core, D35p_w holds
(each the letter's literal hypotheses minus the common block and minus what the pocket implies). -/
def J0AsmRestI {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  s ≤ 1 ∧ (t ≤ 1 → s + t - 1 ≤ vmAl x * t) ∧ (t < 1 → s < 1) ∧ (1 < t → 1 < vmBe x + vmGa x) ∧
  (s = 1 →
    ¬ (1 < oblX0 x 5 ∧ (⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∨ ⟪x 3, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)) ∧
    vmAl x * vmA x ≤ vmC x * (vmBe x + vmGa x - 1) ∧
    ¬ (1 ≤ vmAl x ∧ 1 < vmBe x + vmGa x ∧
       vmC x / vmB x * (s + t - 1) * vmGa x <
          vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (t - 1) * vmGa x - a131nC6 x s t ∧
       oblX0 x 4 < vmC x / vmB x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) +
          vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (oblX0 x 4 - 1))) ∧
  (s < 1 →
    ¬ (t < 1 ∧ 1 < vmBe x + vmGa x ∧ a131nC6 x s t ≤ 0 ∧
       (0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x) ∧
       (a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x) ∧
       vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1)) ∧
    ¬ (t = 1 ∧ 1 < vmBe x + vmGa x ∧
       (0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x) ∧
       (a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x) ∧
       vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1)) ∧
    ¬ (1 < t ∧ (0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x) ∧
       (a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x) ∧
       (a131nC6 x s t < 0 → -a131nC6 x s t * vmA x < (t - 1) * vmGa x * vmC x) ∧
       vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1) ∧ (s + t - 1) ≤ t * (vmAl x + vmGa x)) ∧
    ¬ (a131nC2 x s < 0 ∧ (1 - s) * (1 - vmBe x - vmGa x) < vmAl x ∧
       vmBe x * vmB x < (1 - s) * vmAl x * vmA x)) ∧
  ¬ (t * a131Be1 x < 1 ∧ s + t - 1 < t * a131Al1 x ∧ ⟪F.N 7, x 1 - x 5⟫ < 0 ∧
     ⟪x 4, x 1 - x 5⟫ < ⟪x 0, x 1 - x 5⟫ ∧ ⟪x 4, x 1 - x 5⟫ < ⟪x 6, x 1 - x 5⟫ ∧
     ⟪x 4, x 1 - x 5⟫ < ⟪x 2, x 1 - x 5⟫ ∧
     (⟪x 0, x 1 - x 5⟫ < ⟪x 2, x 1 - x 5⟫ ∨ ⟪x 6, x 1 - x 5⟫ < ⟪x 2, x 1 - x 5⟫)) ∧
  ¬ (a131nC6 x s t < (t - 1) * vmGa x ∧ vmC x * vmGa x < vmAl x * vmA x ∧
     (1 < a131Al1 x - vmC x / vmA x * a131Ga1 x ∨
      vmAl x - vmC x / vmA x * vmGa x < a131Al1 x - vmC x / vmA x * a131Ga1 x)) ∧
  ¬ (1 < oblX0 x 3 ∧ 1 ≤ t ∧ vmAl x * vmA x < vmB x * vmBe x ∧
     vmB x * (t * vmBe x - 1) < (t * vmAl x - (s + t - 1)) * vmA x) ∧
  ¬ (t ≤ 1 ∧ (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) ∧
     oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) ∧
     oblX0 x 4 * vmB x < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) ∧
     -a131nC6 x s t * vmB x < vmC x * (s + t - 1) * vmGa x ∧
     vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s < 0) ∧
  ¬ (1 < vmBe x + vmGa x ∧ a131nC2 x s < (1 - s) * vmGa x ∧ 1 < oblX6 x 3 ∧ vmC x * vmGa x < vmBe x * vmB x) ∧
  ¬ (1 < vmBe x + vmGa x ∧ a131nC2 x s < (1 - s) * vmGa x ∧ 1 ≤ oblX6 x 3 ∧
     (vmBe x * vmB x < vmC x * vmGa x ∨ (vmC x * vmGa x = vmBe x * vmB x ∧ 1 < vmAl x))) ∧
  ¬ (vmC x * (vmBe x + vmGa x - 1) < vmAl x * vmA x ∧ vmGa x * vmC x + vmA x * a131nC2 x s < 0 ∧
     (t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t < 0 ∧
     (0 < oblX6 x 4 * vmC x + (oblX6 x 4 - 1) * vmA x ∨ oblX2 x 4 ≤ s * oblX2 x 4 + t * oblX2 x 5)) ∧
  ¬ ((1 < oblX0 x 4 ∨ 1 < oblX0 x 5) ∧ 1 < t ∧ a131nC6 x s t < 0 ∧
     (s + t - 1) * vmAl x * vmA x < (t - 1) * vmBe x * vmB x)

-- END BASE
theorem j0asm_I (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hD : (s + t - 1) * vmBe x < vmAl x) (hs1 : s ≤ 1) :
    Gen.LexAny F ∨ J0AsmRestI F s t
 := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hR : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hRA.2.2
  have hga : 0 < vmGa x := j0lc_ga_pos F hc hR hd
  have hal0 : 0 < vmAl x := vm_alpha_pos F hc hR hd
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  by_cases hI_a : t ≤ 1 ∧ vmAl x * t < s + t - 1
  · exact Or.inl (a132_EAm F hRA hd hs ht0 hst h4 h5 hI_a.1 (Or.inl hI_a.2))
  have pa : t ≤ 1 → s + t - 1 ≤ vmAl x * t := fun h => not_lt.1 (fun h' => hI_a ⟨h, h'⟩)
  by_cases hI_b : t < 1 ∧ 1 ≤ s
  · exact Or.inl (a131_EA F hRA hd hs ht0 hst h4 h5 (Or.inl ⟨hI_b.1, Or.inl hI_b.2⟩))
  have pb : t < 1 → s < 1 := fun h => not_le.1 (fun h' => hI_b ⟨h, h'⟩)
  by_cases hI_c : 1 < t ∧ vmBe x + vmGa x ≤ 1
  · exact Or.inl (a131_EA F hRA hd hs ht0 hst h4 h5 (Or.inr ⟨hI_c.1, hI_c.2⟩))
  have pc : 1 < t → 1 < vmBe x + vmGa x := fun h => not_le.1 (fun h' => hI_c ⟨h, h'⟩)
  by_cases hJ : t * a131Be1 x < 1 ∧ s + t - 1 < t * a131Al1 x ∧ ⟪F.N 7, x 1 - x 5⟫ < 0 ∧
      ⟪x 4, x 1 - x 5⟫ < ⟪x 0, x 1 - x 5⟫ ∧ ⟪x 4, x 1 - x 5⟫ < ⟪x 6, x 1 - x 5⟫ ∧
      ⟪x 4, x 1 - x 5⟫ < ⟪x 2, x 1 - x 5⟫ ∧
      (⟪x 0, x 1 - x 5⟫ < ⟪x 2, x 1 - x 5⟫ ∨ ⟪x 6, x 1 - x 5⟫ < ⟪x 2, x 1 - x 5⟫)
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hJ
    exact Or.inl (a131_D15 F hRA hd hs ht0 hst h4 h5 c1 c2 c3 c4 c5 c6 c7)
  by_cases hK : a131nC6 x s t < (t - 1) * vmGa x ∧ vmC x * vmGa x < vmAl x * vmA x ∧
      (1 < a131Al1 x - vmC x / vmA x * a131Ga1 x ∨
        vmAl x - vmC x / vmA x * vmGa x < a131Al1 x - vmC x / vmA x * a131Ga1 x)
  · exact Or.inl (a133_D06m F hRA hd hs ht0 hst hK.1 hK.2.1 hK.2.2)
  by_cases hL : 1 < oblX0 x 3 ∧ 1 ≤ t ∧ vmAl x * vmA x < vmB x * vmBe x ∧
      vmB x * (t * vmBe x - 1) < (t * vmAl x - (s + t - 1)) * vmA x
  · exact Or.inl (a133_D03p F hRA hd hs ht0 hst hL.1 hL.2.1 hL.2.2.1 hL.2.2.2)
  by_cases hM : t ≤ 1 ∧ (oblX6 x 4 - 1) * vmB x < vmC x * (s * oblX6 x 4 + t * oblX6 x 5 - oblX6 x 4) ∧
      oblX2 x 4 * vmB x < vmC x * (s * oblX2 x 4 + t * oblX2 x 5 - oblX2 x 4) ∧
      oblX0 x 4 * vmB x < vmC x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) ∧
      -a131nC6 x s t * vmB x < vmC x * (s + t - 1) * vmGa x ∧
      vmC x * vmGa x * (1 - s) + vmB x * a131nC2 x s < 0
  · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hM
    exact Or.inl (j0ld_VBCp_core F hRA hd hs ht0 hst m1 m2 m3 m4 m5 m6)
  by_cases hN : 1 < vmBe x + vmGa x ∧ a131nC2 x s < (1 - s) * vmGa x ∧ 1 < oblX6 x 3 ∧
      vmC x * vmGa x < vmBe x * vmB x
  · exact Or.inl (a133_D36p F hRA hd hs ht0 hst hN.1 hN.2.1 hN.2.2.1 hN.2.2.2)
  by_cases hO : 1 < vmBe x + vmGa x ∧ a131nC2 x s < (1 - s) * vmGa x ∧ 1 ≤ oblX6 x 3 ∧
      (vmBe x * vmB x < vmC x * vmGa x ∨ (vmC x * vmGa x = vmBe x * vmB x ∧ 1 < vmAl x))
  · exact Or.inl (a133_D36m F hRA hd hs ht0 hst hO.1 hO.2.1 hO.2.2.1 hO.2.2.2)
  by_cases hP : vmC x * (vmBe x + vmGa x - 1) < vmAl x * vmA x ∧ vmGa x * vmC x + vmA x * a131nC2 x s < 0 ∧
      (t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t < 0 ∧
      (0 < oblX6 x 4 * vmC x + (oblX6 x 4 - 1) * vmA x ∨ oblX2 x 4 ≤ s * oblX2 x 4 + t * oblX2 x 5)
  · exact Or.inl (j0ld_lac_core F hRA hd ht0 hst h4 hP.1 hP.2.1 hP.2.2.1 hP.2.2.2)
  by_cases hR' : (1 < oblX0 x 4 ∨ 1 < oblX0 x 5) ∧ 1 < t ∧ a131nC6 x s t < 0 ∧
      (s + t - 1) * vmAl x * vmA x < (t - 1) * vmBe x * vmB x
  · exact Or.inl (a132_D35p_w F hRA hd hs ht0 hst h4 h5 hR'.1 hR'.2.1 hR'.2.2.1 hR'.2.2.2)
  rcases hs1.lt_or_eq with hslt | hseq
  · by_cases hG : t < 1 ∧ 1 < vmBe x + vmGa x ∧ a131nC6 x s t ≤ 0 ∧
        (0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x) ∧
        (a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x) ∧
        vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1)
    · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hG
      exact Or.inl (a131_W_tlt1 F hRA hd hs ht0 hst h4 h5 hslt g1 g2 g3 g4 g5 g6
        (j0asm4_hm_lt ht0 hga (pa g1.le)))
    by_cases hH : t = 1 ∧ 1 < vmBe x + vmGa x ∧
        (0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x) ∧
        (a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x) ∧
        vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1)
    · obtain ⟨g1, g2, g3, g4, g5⟩ := hH
      exact Or.inl (a132_W_t1 F hRA hd hs ht0 hst h4 h5 hslt g1 g2 g3 g4 g5
        (Or.inr (by
          have h6 := pa g1.le
          rw [g1, mul_one] at h6
          rw [g1]
          linarith)))
    by_cases hI : 1 < t ∧
        (0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x) ∧
        (a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x) ∧
        (a131nC6 x s t < 0 → -a131nC6 x s t * vmA x < (t - 1) * vmGa x * vmC x) ∧
        vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1) ∧ (s + t - 1) ≤ t * (vmAl x + vmGa x)
    · obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hI
      exact Or.inl (a131_W_tgt1 F hRA hd hs ht0 hst h4 h5 hslt g1 (pc g1) g2 g3 g4 g5 g6)
    by_cases hQ : a131nC2 x s < 0 ∧ (1 - s) * (1 - vmBe x - vmGa x) < vmAl x ∧
        vmBe x * vmB x < (1 - s) * vmAl x * vmA x
    · obtain ⟨g1, g2, g3⟩ := hQ
      exact Or.inl (a131_D05 F hRA hd hs ht0 hst h4 h5 hslt g1 g2 g3)
    exact Or.inr ⟨hs1, pa, pb, pc, fun h => absurd h (ne_of_lt hslt), fun _ => ⟨hG, hH, hI, hQ⟩,
      hJ, hK, hL, hM, hN, hO, hP, hR'⟩
  · by_cases hD1 : 1 < oblX0 x 5 ∧
        (⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∨ ⟪x 3, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)
    · exact Or.inl (j0ra_s1_nov F hRA hd hseq ht0 hD1.1 hD1.2)
    by_cases hE : vmC x * (vmBe x + vmGa x - 1) < vmAl x * vmA x
    · exact Or.inl (a131_LAC F hRA hd hs ht0 hst h4 h5 hseq.ge hE
        (j0asm_band F hRA hd hs ht0 hst) (j0asm4_hmid_s1 ht0 hseq hD hga hA hC))
    by_cases hF : 1 ≤ vmAl x ∧ 1 < vmBe x + vmGa x ∧
        vmC x / vmB x * (s + t - 1) * vmGa x <
          vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (t - 1) * vmGa x - a131nC6 x s t ∧
        oblX0 x 4 < vmC x / vmB x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) +
          vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (oblX0 x 4 - 1)
    · obtain ⟨g1, g2, g3, g4⟩ := hF
      have hn2 : a131nC2 x s ≤ 0 := by
        unfold a131nC2
        rw [hseq]
        linarith
      exact Or.inl (a132_VN7A F hRA hd hs ht0 hst h4 h5 hseq.ge g2 hal0 hn2 (not_lt.1 hE) g3 g4)
    exact Or.inr ⟨hs1, pa, pb, pc, fun _ => ⟨hD1, not_lt.1 hE, hF⟩, fun h => absurd hseq (ne_of_lt h),
      hJ, hK, hL, hM, hN, hO, hP, hR'⟩

end Minimality.T24.OSpec
