module

public import Minimality.Type24OffOB1J0RegI
public import Minimality.Type24OffOB1SpineA5p

/-!
# Type24OffOB1Res42

Open statement All42: OpenSpecialAll41 with J0 regime I closed on both chords (piece A by j0I_close_res, the mirrored piece C by j0I_close on Sym.sym24 F with tilt_mirror).  Remaining off-OB1 pieces: J0b and J0d (regime IV rest J0IVRest41), K0RestRA7 (regimes G1, R4).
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

theorem j0resA_close42 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) (hNW : NoWall45 x)
    {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : ResJ0aF F s) (r : J0ResA41 F s t) : Gen.LexAny F := by
  obtain ⟨h4, h5, hc5, b1, b2⟩ := j0w_facts h hO
  exact j0I_close_res F r.1 hd hs ht hst h4 h5 (hcor_of_nw hNW h4 h5) p r.2

theorem j0resC_close42 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) (hNW : NoWall45 x)
    {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : ResJ0cF F t) (r : J0ResC41 F s t) : Gen.LexAny F := by
  obtain ⟨h4, h5, hc5, b1, b2⟩ := j0w_facts h hO
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := j0w_mirror_data F r.1 hd h4 h5 b2
  have hK : 0 < kOm x := p.1.1.1.1.1
  have ht1 : t ≤ 1 := p.1.1.1.1.2.1
  have hK' : kOm (x ∘ Sym.pi24) < 0 := by rw [sp2_kOm_pi24]; linarith
  have hnH : ⟪(x ∘ Sym.pi24) 6, (x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0⟫ <
      max ⟪(x ∘ Sym.pi24) 4, (x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0⟫
        ⟪(x ∘ Sym.pi24) 2, (x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0⟫ := by
    have := p.1.1.1.1.2.2.1
    simp only [Function.comp_apply]
    rw [max_comm]
    exact this
  exact Sym.lexAny_sym F (j0I_close (Sym.sym24 F) m1 m2 ht hs (by linarith) m3 m4
    (hcor_of_nw (comb_noWall_sym hNW) m3 m4) hK' ht1 hnH (tilt_mirror F p.1.1.2) r.2)

def Q45ResSTG42 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (ResJ0bF F s ∧ J0ResB41 F s t) ∨ K0RestRA7 F s t ∨ (ResJ0dF F t ∧ J0ResD41 F s t)

def Q45ResWG42 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTG42 F s t

theorem q45ResSTG42_of_41 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) (hNW : NoWall45 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (q : Q45ResSTG41 F s t) : Q45ResSTG42 F s t := by
  have hL : ¬ Gen.LexAny F := (holeFull_of_hole24 h).1.2.2.2.1
  rcases q with ⟨p, r⟩ | q | q | ⟨p, r⟩ | q
  · exact (hL (j0resA_close42 h hO hNW hd hs ht hst p r)).elim
  · exact Or.inl q
  · exact Or.inr (Or.inl q)
  · exact (hL (j0resC_close42 h hO hNW hd hs ht hst p r)).elim
  · exact Or.inr (Or.inr q)

theorem resW_dispatch_all42 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) : IsRupert (univ.image x) ∨ Q45ResWG42 F := by
  rcases resW_dispatch_all41 h hO hR with hr | ⟨s, t, hs, ht, hst, hd, hp⟩
  · exact Or.inl hr
  · exact Or.inr ⟨s, t, hs, ht, hst, hd, q45ResSTG42_of_41 h hO (noWall_of_all28 hR) hs ht hst hd hp⟩

/-- **Open statement All42:** `OpenSpecialAll41` with the J0 regime I pieces closed on both chords
(`j0I_close`, the mirror chord by `sym24`).  Open pieces: J0b regime IV rest (`J0ResB41`), `K0RestRA7`,
J0d regime IV rest (`J0ResD41`). -/
def OpenSpecialAll42 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), Hole24 x F →
  ¬ H24K.SAT.OB1 x → Q45ResWAll28 F → Q45ResWG42 F → IsRupert (univ.image x)

theorem open24Rupert_of_split_All42 (h1 : OpenOB1) (h2 : OpenSpecialAll42) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  rcases all28_or_rupert_of_hole hH hO with r | hr
  · exact r
  rcases resW_dispatch_all42 hH hO hr with r | g
  · exact r
  exact h2 x _ hH hO hr g

end Minimality.T24.OSpec
