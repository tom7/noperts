module

public import Minimality.Type24OffOB1Res37
public import Minimality.Type24OffOB1J0II2All
public import Minimality.Type24OffOB1K0R4W0
public import Minimality.Type24OffOB1J0R3EA11

/-!
# Type24OffOB1Res38

All38 split: open24Rupert_of_split_All38 (h1 : OpenOB1) (h2 : OpenSpecialAll38).  Removed from All37: J0 II2 chord 64 (j0close_II2; J0ResB38 keeps only the mirror IV disjunct), K0 R4 stratum s < 1, DK = 0 (k0gap_R4_W0, both chords; K0AsmRest5 / K0RestRA6), J0 III slice s = t = 1 with be > 1 (j0r3_EA11, both chords; J0AsmRestIII38).  Still open: ResJ0dF mirror II2 (no transport ResJ0dF F t -> ResJ0bF (sym24 F) t).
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

/-! ### K0: the R4 disjunct off the stratum `k0DK x = 0` -/

/-- `K0AsmRest4` with the regime R4 (`1 < t`, `s ≤ 1`) strengthened by `s < 1 → k0DK x ≠ 0`. -/
def K0AsmRest5 (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  (t < 1 ∧ s ≤ 1 ∧ oblX2 x 3 ≤ 1 ∧ vmC x * wKap7 x ≤ vmA x) ∨
  (1 < t ∧ s ≤ 1 ∧ (s < 1 → k0DK x ≠ 0)) ∨
  (1 < t ∧ 1 < s ∧ vmA x ≤ wKap7 x * vmC x ∧ (s + t - 1) * wKap6 x t * vmA x ≤ (t - 1) * vmC x ∧
      (1 < oblX0 x 4 → vmC x * vmGa x * (1 - 1 / oblX0 x 4) ≤ vmA x * vmAl x))

private theorem k0asm_rest5 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t)
    (h4 : 1 ≤ oblX0 x 4) (r : K0AsmRest4 x s t) : Gen.LexAny F ∨ K0AsmRest5 x s t := by
  rcases r with a | a | a
  · exact Or.inr (Or.inl a)
  · by_cases hs1 : s < 1 ∧ k0DK x = 0
    · exact Or.inl (k0gap_R4_W0 F hkJ hc hRA hdec hs ht h4 a.1 hs1.1 hs1.2)
    · exact Or.inr (Or.inr (Or.inl ⟨a.1, a.2, fun h hk => hs1 ⟨h, hk⟩⟩))
  · exact Or.inr (Or.inr (Or.inr a))

def K0RestRA6 {x : Fin 7 → ℝ³} (_F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (K0Ch64 x ∧ ⟪x 0 - x 4, x 3 - x 4⟫ = 0 ∧ K0AsmRest5 x s t) ∨
  (K0Ch52 x ∧ ⟪x 0 - x 5, x 3 - x 5⟫ = 0 ∧ K0AsmRest5 (x ∘ Sym.pi24) t s)

theorem k0OpenRAr_reduce6 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : K0OpenRAr F s t) : Gen.LexAny F ∨ Gen.SplitAny F ∨ K0RestRA6 F s t := by
  obtain ⟨⟨⟨hkJ, -⟩, -⟩, -, -⟩ := id p
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  rcases k0OpenRAr_reduce5 h hO hdec hs ht hst p with l | l | r
  · exact Or.inl l
  · exact Or.inr (Or.inl l)
  rcases r with ⟨h1, h2, r'⟩ | ⟨h1, h2, r'⟩
  · rcases k0asm_rest5 F hkJ h1 h2 hdec hs ht h4 r' with l | r''
    · exact Or.inl l
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, r''⟩))
  · obtain ⟨hkJ', hdec'⟩ := k0_sym_data hkJ hdec
    have hc' : K0Ch64 (x ∘ Sym.pi24) := by
      obtain ⟨a1, a2⟩ := h1
      simp only [K0Ch64, Function.comp_apply, Sym.pi24_6, Sym.pi24_4, Sym.pi24_5, Sym.pi24_0]
      exact ⟨by simpa using a1, by simpa using a2⟩
    have hRA' : ⟪(x ∘ Sym.pi24) 0 - (x ∘ Sym.pi24) 4, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 4⟫ = 0 := by
      simpa [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4] using h2
    have e4 : oblX0 (x ∘ Sym.pi24) 4 = oblX0 x 5 := by rw [Sym.oblX0_comp_pi24]; rfl
    rcases k0asm_rest5 (Sym.sym24 F) hkJ' hc' hRA' hdec' ht hs (by rw [e4]; exact h5) r' with l | r''
    · exact Or.inl (Sym.lexAny_sym F l)
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, r''⟩))

/-! ### J0 regime III at `s = t = 1` -/

/-- `J0AsmRestIII` with the slice `s = 1` (hence `t = 1`) cut to `vmBe x ≤ 1`. -/
def J0AsmRestIII38 (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  J0AsmRestIII x s t ∧ (s = 1 → vmBe x ≤ 1)

private theorem j0III_cut (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h4 : 1 ≤ oblX0 x 4)
    (r : J0AsmRestIII x s t) : Gen.LexAny F ∨ J0AsmRestIII38 x s t := by
  by_cases hb : s = 1 ∧ 1 < vmBe x
  · refine Or.inl (j0r3_EA11 F hRA hd hb.1 ?_ h4 hb.2)
    rcases r.2.2.1 with h | h
    · exact absurd hb.1 h.ne
    · exact h
  · exact Or.inr ⟨r, fun hs => not_lt.1 (fun h => hb ⟨hs, h⟩)⟩

/-! ### The cells -/

def J0ResA38 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (J64RA64w x ∧ J0AsmRestI F s t) ∨ (J64RA52 x ∧ J0AsmRestIII38 (x ∘ Sym.pi24) t s)
/-- `J0ResB` without the chord-64 regime II2 disjunct. -/
def J0ResB38 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  J64RA52 x ∧ J0AsmRestIV (Sym.sym24 F) t s
def J0ResC38 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (J64RA64w x ∧ J0AsmRestIII38 x s t) ∨ (J64RA52 x ∧ J0AsmRestI (Sym.sym24 F) t s)

theorem j0resA_to38 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (r : J0ResA F s t) :
    Gen.LexAny F ∨ J0ResA38 F s t := by
  obtain ⟨h4, h5, -, -, b2⟩ := j0w_facts h hO
  rcases r with ⟨hRA, r⟩ | ⟨hRA, r⟩
  · exact Or.inr (Or.inl ⟨hRA, r⟩)
  · obtain ⟨m1, m2, m3, -⟩ := j0w_mirror_data F hRA hd h4 h5 b2
    rcases j0III_cut (Sym.sym24 F) m1 m2 m3 r with l | r'
    · exact Or.inl (Sym.lexAny_sym F l)
    · exact Or.inr (Or.inr ⟨hRA, r'⟩)

theorem j0resC_to38 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (r : J0ResC F s t) :
    Gen.LexAny F ∨ J0ResC38 F s t := by
  obtain ⟨h4, h5, -⟩ := j0w_facts h hO
  rcases r with ⟨hRA, r⟩ | ⟨hRA, r⟩
  · rcases j0III_cut F hRA hd h4 r with l | r'
    · exact Or.inl l
    · exact Or.inr (Or.inl ⟨hRA, r'⟩)
  · exact Or.inr (Or.inr ⟨hRA, r⟩)

theorem j0resB_to38 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (p : ResJ0bF F s) (r : J0ResB F s t) : Gen.LexAny F ∨ J0ResB38 F s t := by
  obtain ⟨h4, h5, hc5, b1, -⟩ := j0w_facts h hO
  rcases r with ⟨hRA, r⟩ | ⟨hRA, r⟩
  · exact Or.inl (j0close_II2 F hRA hd hs ht hst h4 h5 hc5 b1 (holeFull_of_hole24 h).1.2.1 p r)
  · exact Or.inr ⟨hRA, r⟩

/-! ### The split -/

end Minimality.T24.OSpec
