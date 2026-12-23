module

public import Minimality.A97
public import Minimality.A86
public import Minimality.O38Pencil
public import Minimality.A92
public import Minimality.A76
public import Minimality.G13Assembly2
public import Minimality.G10DUWire

@[expose] public section

set_option autoImplicit false

/-!
# A100: leaf b, the weakened facet-025 normal certificate `Sig36` (Astra A97 sec. 1)
Layers: (1) generic tertiary direction, lex-sign dichotomies; (2) six rims 0125, 01625, 06125, 046125, 0625, 04625
(`cnfRU` with all unknown depth orders as clauses); (3) the view `(N2, tilt)`; (4) geometry inputs and assembly.
-/

namespace Minimality.A100g

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym
open Minimality.B17 Minimality.Res236K
open Minimality.A59 Minimality.A46 Minimality.A88 Minimality.A65 Minimality.A95 Minimality.T24.ViewGen
open Minimality.A97

variable {x : Fin 7 → ℝ³}

theorem cap5 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1) :
    0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ∧ 0 ≤ mu012 x ∧ 0 < Yf x 5 2 ∧
      1 < Yf x 5 0 + Yf x 5 1 - Yf x 5 2 * mu012 x := by
  obtain ⟨-, -, hM, hmu⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM.ne'
  have P := (A8.pkg2 hCR hr).2.2.2
  rw [h012_eq F hM22] at P
  refine ⟨hM, by rw [mu012_eq]; exact hmu, ?_, P⟩
  rw [(TailK1aClose.yf_obl F 5).2.2]; exact (M4.type24OfFac F).X6_pos (v := 5) (by decide)

theorem yf3_pos {F : S0xFac 9 s0x_S24 x} : 0 < Yf x 3 0 ∧ 0 < Yf x 3 1 ∧ 0 < Yf x 3 2 := by
  have hy := TailK1aClose.yf_obl F 3
  refine ⟨?_, ?_, ?_⟩
  · rw [hy.1]; exact (M4.type24OfFac F).X0_pos (v := 3) (by decide)
  · rw [hy.2.1]; exact (M4.type24OfFac F).X2_pos (v := 3) (by decide)
  · rw [hy.2.2]; exact (M4.type24OfFac F).X6_pos (v := 3) (by decide)

end Minimality.A100g

namespace Minimality.A100

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.B17
  Minimality.T24.ViewGen Minimality.O38Pencil
open Minimality.T24.HC Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.A65 Minimality.A66 Minimality.A70

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-! ### (1) generic direction and dichotomies -/

theorem lexpos3_dich {a b c : ℝ} (hc : c ≠ 0) : LexPos3 a b c ∨ LexPos3 (-a) (-b) (-c) := by
  unfold LexPos3
  rcases lt_trichotomy a 0 with h | h | h
  · right; exact Or.inl (by linarith)
  · rcases lt_trichotomy b 0 with h1 | h1 | h1
    · right; exact Or.inr ⟨by simp [h], Or.inl (by linarith)⟩
    · rcases lt_trichotomy c 0 with h2 | h2 | h2
      · right; exact Or.inr ⟨by simp [h], Or.inr ⟨by simp [h1], by linarith⟩⟩
      · exact absurd h2 hc
      · left; exact Or.inr ⟨h, Or.inr ⟨h1, h2⟩⟩
    · left; exact Or.inr ⟨h, Or.inl h1⟩
  · left; exact Or.inl h

theorem lexpos3_nonneg {a b c : ℝ} (h : LexPos3 a b c) : 0 ≤ a := by
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.ge

private theorem N_ne_zero100 (F : S0xFac 9 s0x_S24 x) (k : Fin 9) : F.N k ≠ 0 := by
  have hq : ∃ q : Fin 7, q ∉ s0x_S24 k := by revert k; decide
  have hp : ∃ p : Fin 7, p ∈ s0x_S24 k := by revert k; decide
  obtain ⟨q, hq⟩ := hq
  obtain ⟨p, hp⟩ := hp
  intro h
  have := F.inner_sub k q p
  rw [h, inner_zero_left, F.zero k p hp] at this
  have := F.neg k q hq
  linarith

theorem x_ne (F : S0xFac 9 s0x_S24 x) {v w : Fin 7} (h : v ≠ w) : x v - x w ≠ 0 := by
  have : ∃ a : Fin 9, v ∈ s0x_S24 a ∧ w ∉ s0x_S24 a := by revert v w h; decide
  obtain ⟨a, hv, hw⟩ := this
  intro h0
  have := F.inner_sub a v w
  rw [h0, inner_zero_right, F.zero a v hv] at this
  have := F.neg a w hw
  linarith

theorem generic_e (F : S0xFac 9 s0x_S24 x) :
    ∃ e : ℝ³, (∀ k : Fin 9, ⟪F.N k, e⟫ ≠ 0) ∧ ∀ v w : Fin 7, v ≠ w → ⟪x w - x v, e⟫ ≠ 0 := by
  let ι := Fin 9 ⊕ {p : Fin 7 × Fin 7 // p.1 ≠ p.2}
  let vec : ι → ℝ³ := Sum.elim (fun k => F.N k) (fun p => x p.1.2 - x p.1.1)
  obtain ⟨e, -, he⟩ := Minimality.exists_avoid_kernels (ι := ι) (fun i => innerₗ ℝ³ (vec i))
    (fun i hi => by
      have h1 := LinearMap.congr_fun hi (vec i)
      simp only [innerₗ_apply_apply, LinearMap.zero_apply, inner_self_eq_zero] at h1
      rcases i with k | p
      · exact N_ne_zero100 F k h1
      · exact x_ne F (Ne.symm p.2) h1) isOpen_univ Set.univ_nonempty
  refine ⟨e, fun k => ?_, fun v w hvw => ?_⟩
  · simpa [innerₗ_apply_apply, vec] using he (Sum.inl k)
  · exact he (Sum.inr ⟨(v, w), hvw⟩)

/-! ### (2) the six rims -/

def Q2a (a c : ℝ) : Prop := 0 < a ∨ (a = 0 ∧ 0 < c)
theorem Q2a.lex {a c : ℝ} (e' : ℝ) (h : Q2a a c) : LexPos3 a c e' :=
  h.imp id (fun h => ⟨h.1, Or.inl h.2⟩)

def Zl100 (x : Fin 7 → ℝ³) (b d e : ℝ³) (v w : Fin 7) : Prop := LexLt3 (zt x b d e v) (zt x b d e w)
/-- two-level depth comparison `z v < z w` -/
def DL (x : Fin 7 → ℝ³) (b d : ℝ³) (v w : Fin 7) : Prop :=
  Q2a (⟪x w, b⟫ - ⟪x v, b⟫) (⟪x w, d⟫ - ⟪x v, d⟫)
theorem DL.zl {b d : ℝ³} (e : ℝ³) {v w : Fin 7} (h : DL x b d v w) : Zl100 x b d e v w :=
  Q2a.lex _ h

def rm0125 : ZMod 4 → Fin 7 := ![0, 1, 2, 5]
theorem rm0125_inj : Function.Injective rm0125 := by decide
theorem rm0125_cyc : S0xCycUD s0x_S24 rm0125 ({0, 2} : Finset (Fin 9)) {1, 3, 5, 6} := by decide +kernel
theorem rm0125_ok : cnfRU 4 [[(1,0)], [(0,2), (2,0)], [(0,3), (3,0)], [(1,2)], [(1,3)], [(2,3), (3,2)], [(2,3), (0,3)]] = true := by decide +kernel

def rm06125 : ZMod 5 → Fin 7 := ![0, 6, 1, 2, 5]
theorem rm06125_inj : Function.Injective rm06125 := by decide
theorem rm06125_cyc : S0xCycUD s0x_S24 rm06125 ({0, 1, 2} : Finset (Fin 9)) {3, 4, 5, 6} := by decide +kernel
theorem rm06125_ok : cnfRU 5 [[(1,0)], [(2,0)], [(0,3), (3,0)], [(0,4), (4,0)], [(1,2)], [(1,3)], [(1,4)], [(2,3)], [(2,4)], [(3,4), (4,3)], [(3,4), (0,4)]] = true := by decide +kernel

/-! ### dispatcher over the lex signs of facets 1, 5, 4 -/

/-! ### (3) the view `(N2, tilt)` for `Sig36` -/

/-! ### (4) geometry inputs from the leaf hypotheses (Astra A97 sec. 1a, 1b) -/

def LeafHyp (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  T24.Corner.CoreRestDomain x F s t ∧ Yf x 3 1 ≤ 1 ∧ Yf x 3 2 ≤ 1 ∧ U36g.Residue236 F ∧ Res236K.P4 x ≤ 0 ∧
    Res236K.P5 x ≤ 0 ∧ 0 ≤ A59.J8 F ∧ 0 ≤ A59.J8 (Sym.sym24 F) ∧ s < 1 ∧ t < 1 ∧
    ¬ EdgeOrbitMirror.OrientA x s ∧ ¬ EdgeOrbitMirror.OrientB x t ∧
    oblX0 x 3 ≤ max (oblX0 x 4) (oblX0 x 5) ∧ oblX0 x 3 < 1 ∧ A65.tau x ≤ 0

/-! ### (5) the reciprocal side (A86.recipSplitWJ, Astra A100 sec. 1) -/

end Minimality.A100
