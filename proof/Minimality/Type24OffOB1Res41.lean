module

public import Minimality.Type24OffOB1Res40
public import Minimality.Type24OffOB1J0Disp

/-!
# Type24OffOB1Res41

All41 split: open24Rupert_of_split_All41 (h1 : OpenOB1) (h2 : OpenSpecialAll41).  J0 regime III removed on both chords (j0disp_III; hcor from NoWall45 via noWall_of_all28 / hcor_of_nw); J0 regime IV reduced to J0IVRest41 = J0AsmRestIV and (not hlam or the tie m al A = (t - 1) be B) (j0IV_close).  Open pieces: J0 regime I (both chords), J0IVRest41 (both chords), K0RestRA7.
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

/-- `NoWall45` from the residue hypothesis `Q45ResWAll28` (first component of `Q45ResWAll12`). -/
theorem noWall_of_all28 {F : S0xFac 9 s0x_S24 x} (h : Q45ResWAll28 F) : NoWall45 x := by
  have h27 := all28_q45_to_all27 h
  have h26 := all27_q45_to_all26 h27
  have h25 := all26_q45_to_all25 h26
  have h24 := all25_q45_to_all24 h25
  have h23 := all24_q45_to_all23 h24
  have h22 := all23_q45_to_all22 h23
  have h21 := all22_q45_to_all21 h22
  have h20 := all21_q45_to_all20 h21
  have h19 := all20_q45_to_all19 h20
  have h18 := all19_q45_to_all18 h19
  have h17 := all18_q45_to_all17 h18
  exact (all17_q45_to_all12 h17).1

theorem hcor_of_nw {y : Fin 7 → ℝ³} (hNW : NoWall45 y) (h4 : 1 ≤ oblX0 y 4) (h5 : 1 ≤ oblX0 y 5) :
    1 < oblX0 y 4 ∨ 1 < oblX0 y 5 := by
  by_contra h
  push Not at h
  exact hNW (le_antisymm h.1 h4) (le_antisymm h.2 h5)

/-- Regime IV after `j0disp_IV`: the residue with `m > al t` or the tie `m al A = (t-1) be B`. -/
def J0IVRest41 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  J0AsmRestIV F s t ∧ (¬ (s + t - 1 ≤ vmAl x * t) ∨ (s + t - 1) * vmAl x * vmA x = (t - 1) * vmBe x * vmB x)

theorem j0IV_close (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (hD : vmAl x < (s + t - 1) * vmBe x) (r : J0AsmRestIV F s t) :
    Gen.LexAny F ∨ J0IVRest41 F s t := by
  by_cases hl : s + t - 1 ≤ vmAl x * t
  · by_cases hz : (s + t - 1) * vmAl x * vmA x = (t - 1) * vmBe x * vmB x
    · exact Or.inr ⟨r, Or.inr hz⟩
    · exact Or.inl (j0disp_IV F hRA hd hs ht0 hst h4 h5 hcor hD hl r hz)
  · exact Or.inr ⟨r, Or.inl hl⟩

def J0ResA41 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop := J64RA64w x ∧ J0AsmRestI F s t
def J0ResB41 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  J64RA52 x ∧ J0IVRest41 (Sym.sym24 F) t s
def J0ResC41 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  J64RA52 x ∧ J0AsmRestI (Sym.sym24 F) t s
def J0ResD41 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop := J64RA64w x ∧ J0IVRest41 F s t

theorem j0resA_to41 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) (hNW : NoWall45 x)
    {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : ResJ0aF F s) (r : J0ResA38 F s t) : Gen.LexAny F ∨ J0ResA41 F s t := by
  rcases r with ⟨hRA, r⟩ | ⟨hRA, r⟩
  · exact Or.inr ⟨hRA, r⟩
  · obtain ⟨h4, h5, hc5, b1, b2⟩ := j0w_facts h hO
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := j0w_mirror_data F hRA hd h4 h5 b2
    have hK : kOm x < 0 := p.1.1.1.1.1
    have hs1 : s ≤ 1 := p.1.1.1.1.2.1
    have hK' : 0 < kOm (x ∘ Sym.pi24) := by rw [sp2_kOm_pi24]; linarith
    exact Or.inl (Sym.lexAny_sym F (j0disp_III (Sym.sym24 F) m1 m2 ht hs (by linarith) m3 m4
      (hcor_of_nw (comb_noWall_sym hNW) m3 m4) (j0w_delta_neg (Sym.sym24 F) m1 m2 hs hK') hs1 r.1))

theorem j0resC_to41 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) (hNW : NoWall45 x)
    {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : ResJ0cF F t) (r : J0ResC38 F s t) : Gen.LexAny F ∨ J0ResC41 F s t := by
  rcases r with ⟨hRA, r⟩ | ⟨hRA, r⟩
  · obtain ⟨h4, h5, hc5, b1, b2⟩ := j0w_facts h hO
    exact Or.inl (j0disp_III F hRA hd hs ht hst h4 h5 (hcor_of_nw hNW h4 h5)
      (j0w_delta_neg F hRA hd ht p.1.1.1.1.1) p.1.1.1.1.2.1 r.1)
  · exact Or.inr ⟨hRA, r⟩

theorem j0resB_to41 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) (hNW : NoWall45 x)
    {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : ResJ0bF F s) (r : J0ResB38 F s t) : Gen.LexAny F ∨ J0ResB41 F s t := by
  obtain ⟨hRA, r⟩ := r
  obtain ⟨h4, h5, hc5, b1, b2⟩ := j0w_facts h hO
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := j0w_mirror_data F hRA hd h4 h5 b2
  have hK : kOm x < 0 := p.1.1.1.1.1
  have hK' : 0 < kOm (x ∘ Sym.pi24) := by rw [sp2_kOm_pi24]; linarith
  rcases j0IV_close (Sym.sym24 F) m1 m2 ht hs (by linarith) m3 m4
    (hcor_of_nw (comb_noWall_sym hNW) m3 m4) (j0w_delta_neg (Sym.sym24 F) m1 m2 hs hK') r with l | r'
  · exact Or.inl (Sym.lexAny_sym F l)
  · exact Or.inr ⟨hRA, r'⟩

theorem j0resD_to41 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) (hNW : NoWall45 x)
    {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : ResJ0dF F t) (r : J0ResD39 F s t) : Gen.LexAny F ∨ J0ResD41 F s t := by
  obtain ⟨hRA, r⟩ := r
  obtain ⟨h4, h5, hc5, b1, b2⟩ := j0w_facts h hO
  rcases j0IV_close F hRA hd hs ht hst h4 h5 (hcor_of_nw hNW h4 h5)
    (j0w_delta_neg F hRA hd ht p.1.1.1.1.1) r with l | r'
  · exact Or.inl l
  · exact Or.inr ⟨hRA, r'⟩

def Q45ResSTG41 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (ResJ0aF F s ∧ J0ResA41 F s t) ∨ (ResJ0bF F s ∧ J0ResB41 F s t) ∨ K0RestRA7 F s t ∨
    (ResJ0cF F t ∧ J0ResC41 F s t) ∨ (ResJ0dF F t ∧ J0ResD41 F s t)

def Q45ResWG41 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTG41 F s t

theorem q45ResSTG41_of_40 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) (hNW : NoWall45 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (q : Q45ResSTG40 F s t) : Q45ResSTG41 F s t := by
  have hL : ¬ Gen.LexAny F := (holeFull_of_hole24 h).1.2.2.2.1
  rcases q with ⟨p, r⟩ | ⟨p, r⟩ | q | ⟨p, r⟩ | ⟨p, r⟩
  · rcases j0resA_to41 h hO hNW hd hs ht hst p r with l | r'
    exacts [(hL l).elim, Or.inl ⟨p, r'⟩]
  · rcases j0resB_to41 h hO hNW hd hs ht hst p r with l | r'
    exacts [(hL l).elim, Or.inr (Or.inl ⟨p, r'⟩)]
  · exact Or.inr (Or.inr (Or.inl q))
  · rcases j0resC_to41 h hO hNW hd hs ht hst p r with l | r'
    exacts [(hL l).elim, Or.inr (Or.inr (Or.inr (Or.inl ⟨p, r'⟩)))]
  · rcases j0resD_to41 h hO hNW hd hs ht hst p r with l | r'
    exacts [(hL l).elim, Or.inr (Or.inr (Or.inr (Or.inr ⟨p, r'⟩)))]

theorem resW_dispatch_all41 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) : IsRupert (univ.image x) ∨ Q45ResWG41 F := by
  rcases resW_dispatch_all40 h hO hR with hr | ⟨s, t, hs, ht, hst, hd, hp⟩
  · exact Or.inl hr
  · exact Or.inr ⟨s, t, hs, ht, hst, hd, q45ResSTG41_of_40 h hO (noWall_of_all28 hR) hs ht hst hd hp⟩

/-- **Open statement All41:** `OpenSpecialAll40` with J0 regimes III closed (`j0disp_III`) and IV reduced to
`J0IVRest41` (`j0disp_IV`). -/
def OpenSpecialAll41 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), Hole24 x F →
  ¬ H24K.SAT.OB1 x → Q45ResWAll28 F → Q45ResWG41 F → IsRupert (univ.image x)

theorem open24Rupert_of_split_All41 (h1 : OpenOB1) (h2 : OpenSpecialAll41) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  rcases all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  rcases resW_dispatch_all41 hH hO hr with r | g
  · exact r
  exact h2 x _ hH hO hr g

end Minimality.T24.OSpec
