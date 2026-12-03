module

public import Minimality.Type24OffOB1Res45
public import Minimality.Type24OffOB1K0G1Tie
public import Minimality.Type24OffOB1K0R4Window

/-!
# Type24OffOB1Res46

All46: All45 with G1 narrowed to the g = 1 residue (k0G1_tie, k0G1_g1_cone) and R4 narrowed by k0R4_window_gen / k0R4_window_S. K0G1Nar2, K0R4Hoff, K0R4Nar replace K0G1Nar and the R4 disjunct of K0AsmRest8; dispatch rebuilt as in Res45.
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

/-- The G1 residue: `vmGa x = 1` and, in the frame coordinates, `a2 < 1` or `1 ≤ a1` with the
window condition `hP6`. -/
def K0G1Nar2 (x : Fin 7 → ℝ³) : Prop := vmGa x = 1 ∧
  ∃ a1 b1 c1 a2 b2 g p q : ℝ,
    x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4) ∧
    x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4) ∧
    x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4) ∧
    (a2 < 1 ∨ (1 ≤ a1 ∧ (oblX6 x 3 ≤ oblX6 x 4 ∨ oblX6 x 5 < oblX6 x 3)))

/-- The hoff hypothesis of `k0R4_window_S`. -/
def K0R4Hoff (x : Fin 7 → ℝ³) : Prop :=
  ∀ a1 b1 c1 : ℝ, x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4) →
      b1 * (1 / ⟪x 0 - x 4, x 0 - x 4⟫ + 1 / ⟪x 6 - x 4, x 6 - x 4⟫) ≠
        (a1 + c1 - 1) / ⟪x 3 - x 4, x 3 - x 4⟫

/-- The R4 residue. -/
def K0R4Nar (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  (s < 1 ∧ k0DK x ≠ 0 ∧ t * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) ≤ oblX0 x 4) ∨
  (s = 1 ∧ k0DK x < 0) ∨
  (s = 1 ∧ k0DK x = 0 ∧ (oblX6 x 4 ≤ 1 ∨ ¬ K0R4Hoff x))

def K0AsmRest9 (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  (t < 1 ∧ s ≤ 1 ∧ oblX2 x 3 ≤ 1 ∧ vmC x * wKap7 x ≤ vmA x ∧ K0G1Nar2 x) ∨
  (1 < t ∧ s ≤ 1 ∧ K0R4Nar x s t)

def K0RestRA9 {x : Fin 7 → ℝ³} (_F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (K0Ch64 x ∧ ⟪x 0 - x 4, x 3 - x 4⟫ = 0 ∧ K0AsmRest9 x s t) ∨
  (K0Ch52 x ∧ ⟪x 0 - x 5, x 3 - x 5⟫ = 0 ∧ K0AsmRest9 (x ∘ Sym.pi24) t s)

theorem k0r46_g1core (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1) (hst : 1 < s + t)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : 1 ≤ oblX0 x 4) (hDK : k0DK x ≤ 0)
    (hB1 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hcorner : ¬ K0CornerOK x) :
    Gen.LexAny F ∨ Gen.AnyFaceChord F ∨ K0G1Nar2 x := by
  by_cases hS : s = 1 ∧ k0DK x = 0
  · obtain ⟨hs', hD'⟩ := hS
    subst hs'
    exact Or.inl (k0S_e43 F (k0Orth3_of_frame hc hRA hdec) (by simpa using hdec) ht ht1 hkJ hD')
  by_cases hg : vmGa x = 1
  · obtain ⟨a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5⟩ := k0vb_coords F hc hRA hdec
    by_cases ha2 : a2 < 1
    · exact Or.inr (Or.inr ⟨hg, a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5, Or.inl ha2⟩)
    by_cases hsub : 1 ≤ a1 ∧ (oblX6 x 3 ≤ oblX6 x 4 ∨ oblX6 x 5 < oblX6 x 3)
    · exact Or.inr (Or.inr ⟨hg, a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5, Or.inr hsub⟩)
    exact Or.inl (k0G1_g1_cone F hc hRA hdec hs ht ht1 hs1 hst hkJ h4 hDK hB1 hB3 hcorner hS
      a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 (not_lt.1 ha2) hsub)
  · rcases k0G1_tie F hc hRA hdec hs ht ht1 hs1 hst hkJ h4 hDK hB1 hB3 hcorner hg hS with l | l
    exacts [Or.inl l, Or.inr (Or.inl l)]

theorem k0r46_r4core (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht1 : 1 < t) (hs1 : s ≤ 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hDK : k0DK x ≤ 0)
    (hnz : s < 1 → k0DK x ≠ 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) :
    Gen.AnyFaceChord F ∨ K0R4Nar x s t := by
  rcases lt_or_eq_of_le hs1 with hlt | heq
  · by_cases hb2 : oblX0 x 4 < t * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    · exact Or.inl (k0R4_window_gen F hc hRA hdec hs ht1 hlt hkJ hDK hB2 hB3 hb2)
    · exact Or.inr (Or.inl ⟨hlt, hnz hlt, not_lt.1 hb2⟩)
  · rcases lt_or_eq_of_le hDK with hd | hd
    · exact Or.inr (Or.inr (Or.inl ⟨heq, hd⟩))
    by_cases hc4 : 1 < oblX6 x 4
    · by_cases hoff : K0R4Hoff x
      · exact Or.inl (k0R4_window_S F hc hRA hdec ht1 heq hkJ hd hB3 hc4 hoff)
      · exact Or.inr (Or.inr (Or.inr ⟨heq, hd, Or.inr hoff⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨heq, hd, Or.inl (not_lt.1 hc4)⟩))

theorem k0OpenRAr_reduce9 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hcorner : ¬ K0CornerOK x)
    (p : K0OpenRAr F s t) : Gen.LexAny F ∨ Gen.SplitAny F ∨ Gen.AnyFaceChord F ∨ K0RestRA9 F s t := by
  obtain ⟨⟨⟨hkJ, -⟩, hDK⟩, hc, hcm⟩ := id p
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.2.1 hO
  have b4 := resid24_b1245 h.2.2.1 hO
  rcases k0OpenRAr_reduce7 h hO hdec hs ht hst p with l | l | r
  · exact Or.inl l
  · exact Or.inr (Or.inl l)
  rcases r with ⟨h1, h2, r'⟩ | ⟨h1, h2, r'⟩
  · rcases r' with ⟨ht1, hs1, hW, hU⟩ | ⟨ht1, hs1, hnz⟩
    · rcases k0r46_g1core F h1 h2 hdec hs ht ht1 hs1 hst hkJ h4 hDK b4 b3 hcorner with l | l | g
      · exact Or.inl l
      · exact Or.inr (Or.inr (Or.inl l))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inl ⟨ht1, hs1, hW, hU, g⟩⟩)))
    · rcases k0r46_r4core F h1 h2 hdec hs ht1 hs1 hkJ hDK hnz b2 b3 with l | g
      · exact Or.inr (Or.inr (Or.inl l))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, Or.inr ⟨ht1, hs1, g⟩⟩)))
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
    rcases r' with ⟨ht1, hs1, hW, hU⟩ | ⟨ht1, hs1, hnz⟩
    · rcases k0r46_g1core (Sym.sym24 F) hc' hRA' hdec' ht hs ht1 hs1 (by linarith) hkJ'
        (by rw [e4]; exact h5) hDK' hB1' hB3' (k0r45_corner_comp hcorner) with l | l | g
      · exact Or.inl (Sym.lexAny_sym F l)
      · exact Or.inr (Or.inr (Or.inl (anyFaceChord_of_sym F l)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, Or.inl ⟨ht1, hs1, hW, hU, g⟩⟩)))
    · rcases k0r46_r4core (Sym.sym24 F) hc' hRA' hdec' ht ht1 hs1 hkJ' hDK' hnz hB2' hB3' with l | g
      · exact Or.inr (Or.inr (Or.inl (anyFaceChord_of_sym F l)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, Or.inr ⟨ht1, hs1, g⟩⟩)))

def Q45ResSTG46 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop := K0RestRA9 F s t ∧ ¬ K0CornerOK x

def Q45ResWG46 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTG46 F s t

theorem resW_dispatch_all46 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) : IsRupert (univ.image x) ∨ Q45ResWG46 F := by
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
    rcases k0OpenRAr_reduce9 h hO hd hs ht hst hc p with l | l | l | r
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

def OpenSpecialAll46 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), Hole24 x F →
  ¬ H24K.SAT.OB1 x → Q45ResWAll28 F → Q45ResWG46 F → IsRupert (univ.image x)

theorem open24Rupert_of_split_All46 (h1 : OpenOB1) (h2 : OpenSpecialAll46) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  rcases all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  rcases resW_dispatch_all46 hH hO hr with r | g
  · exact r
  exact h2 x _ hH hO hr g



end Minimality.T24.OSpec
