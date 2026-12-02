module

public import Minimality.Type24OffOB1K0Close2
public import Minimality.Type24OffOB1K0TieW1
public import Minimality.Type24OffOB1K0RA4063

/-!
# Type24OffOB1K0Close3

ResK0K closer resK0K_close_v3 (workflow k0-leaves-v2): Wiring only. v2 gives 6 disjuncts. Kill the Branch 1 sign with lexAny_of_v4603_pos (k0DK > 0). Close the four tie disjuncts with lexAny_of_w1_tie, direct for F and via k0_sym_data plus Sym.lexAny_sym for the mirror; K0RemTieE just drops its extra conjuncts. Shrink K0OpenRA by the chord-64 cell (lexAny_of_v4063_ra) for F and its sym24 mirror.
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

/-- Chord-64 right-angle cell (A3): `kJ = 0`, chord 64 (`K0Ch64`), right angle at `x 4` with `x 3 - x 4`,
`1 < a4`, `1 < t`, and `f7 x4 < f7 x0`.  Closed by `lexAny_of_v4063_ra`. -/
def K0Cell64 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 ∧ K0Ch64 x ∧ ⟪x 0 - x 4, x 3 - x 4⟫ = 0 ∧
    1 < oblX0 x 4 ∧ 1 < t ∧ F.f 7 (x 4) < F.f 7 (x 0)

/-- `K0OpenRA x` with the Branch 1 sign `k0DK x ≤ 0` (the case `0 < k0DK x` is `lexAny_of_v4603_pos`). -/
def K0OpenRAn (x : Fin 7 → ℝ³) : Prop :=
  K0OpenRA x ∧ k0DK x ≤ 0

/-- `K0OpenRAr F s t`: the open remainder `K0OpenRAn x` with the chord-64 cell of `F` (parameter `t`)
and the chord-64 cell of the mirror `sym24 F` (parameter `s`) removed. -/
def K0OpenRAr {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  K0OpenRAn x ∧ ¬ K0Cell64 F t ∧ ¬ K0Cell64 (Sym.sym24 F) s

theorem a3_cell64 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hc : K0Cell64 F t) : Gen.LexAny F := by
  obtain ⟨hkJ, hK, hRA, h4, ht1, h7⟩ := hc
  exact lexAny_of_v4063_ra F hkJ hK hRA hdec hs ht hst h4 ht1 h7

theorem a3_cell64_sym {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hc : K0Cell64 (Sym.sym24 F) s) : Gen.LexAny F := by
  have hd := (k0_sym_data hkJ hdec).2
  exact Sym.lexAny_sym F (a3_cell64 (Sym.sym24 F) hd ht hs (by linarith) hc)

theorem a3_tieW {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (h : K0RemTieW F t) : Gen.LexAny F := by
  obtain ⟨hI, hD, ht1, -⟩ := h
  exact lexAny_of_w1_tie F hkJ hI hdec hs ht hst hD ht1.le

theorem a3_tieE {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (h : K0RemTieE F t) : Gen.LexAny F := by
  obtain ⟨hI, hD, ht1, -, -⟩ := h
  exact lexAny_of_w1_tie F hkJ hI hdec hs ht hst hD ht1.le

theorem a3_tieW_sym {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (h : K0RemTieW (Sym.sym24 F) s) : Gen.LexAny F := by
  obtain ⟨hI, hD, hs1, -⟩ := h
  obtain ⟨hkJ', hdec'⟩ := k0_sym_data hkJ hdec
  exact Sym.lexAny_sym F (lexAny_of_w1_tie (Sym.sym24 F) hkJ' hI hdec' ht hs (by linarith) hD hs1.le)

theorem a3_tieE_sym {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (h : K0RemTieE (Sym.sym24 F) s) : Gen.LexAny F := by
  obtain ⟨hI, hD, hs1, -, -⟩ := h
  obtain ⟨hkJ', hdec'⟩ := k0_sym_data hkJ hdec
  exact Sym.lexAny_sym F (lexAny_of_w1_tie (Sym.sym24 F) hkJ' hI hdec' ht hs (by linarith) hD hs1.le)

/-- **`resK0K_close_v3`** (A3): the closer of `resK0K_close_v2` with the four tie remainders removed
(T1, `lexAny_of_w1_tie`, and its mirror) and the open chord-64 cells removed (T2, `lexAny_of_v4063_ra`,
and its mirror); the Branch 1 sign `k0DK x > 0` is `lexAny_of_v4603_pos`. -/
theorem resK0K_close_v3 {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hR : Q45ResWAll28 F) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hK : ResK0K F s t) :
    Gen.LexAny F ∨ K0OpenRAr F s t := by
  have hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 := by
    obtain ⟨⟨h1, -⟩, -⟩ := hK
    exact h1
  rcases resK0K_close_v2 h hO hR hs ht hst hdec hK with r | r | r | r | r | r
  · exact Or.inl r
  · by_cases hD : 0 < k0DK x
    · exact Or.inl (lexAny_of_v4603_pos F hkJ hdec hs ht hst hD)
    · have hD' : k0DK x ≤ 0 := not_lt.mp hD
      by_cases c64 : K0Cell64 F t
      · exact Or.inl (a3_cell64 F hdec hs ht hst c64)
      by_cases cm : K0Cell64 (Sym.sym24 F) s
      · exact Or.inl (a3_cell64_sym F hkJ hdec hs ht hst cm)
      refine Or.inr ?_
      unfold K0OpenRAr K0OpenRAn
      exact ⟨⟨r, hD'⟩, c64, cm⟩
  · exact Or.inl (a3_tieW F hkJ hdec hs ht hst r)
  · exact Or.inl (a3_tieW_sym F hkJ hdec hs ht hst r)
  · exact Or.inl (a3_tieE F hkJ hdec hs ht hst r)
  · exact Or.inl (a3_tieE_sym F hkJ hdec hs ht hst r)

end Minimality.T24.OSpec

#print axioms Minimality.T24.OSpec.resK0K_close_v3
