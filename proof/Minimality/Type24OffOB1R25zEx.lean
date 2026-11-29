module

public import Minimality.Type24OffOB1R25z
public import Minimality.Type24OffOB1All12

/-!
# Type 24 off-`OB1`: `R25z` reduces to thin strata (job R25ZEX)

nopert229 notes/RESMAP-OFFOB1.md section R25ZEX.  `¬ R25zLet` implies the disjunction `R25zThin` of ties, edge-on
facets and the two cross combinations.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- **`R25zThin`**: the thin strata left on `R25z` (`d = x 4 - x 5`, `Y = ⟪N3, x 6 - x 2⟫`): `Y = 0`, facet `012` or
`016` edge-on along `d`, `z1 = z0`; for `Y > 0` (`X = 2`) `z2 = z1`, `f3 x2 = f3 x1` or the cross combination
(`016` down); for `Y < 0` (`X = 6`) `f3 x6 = f3 x1` or the cross combination (`012` up). -/
def R25zThin {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 3, x 6 - x 2⟫ = 0 ∨ ⟪F.N 0, x 4 - x 5⟫ = 0 ∨ ⟪F.N 1, x 4 - x 5⟫ = 0 ∨
    ⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫ ∨
    (0 < ⟪F.N 3, x 6 - x 2⟫ ∧ (⟪x 2, x 4 - x 5⟫ = ⟪x 1, x 4 - x 5⟫ ∨ F.f 3 (x 2) = F.f 3 (x 1) ∨
      ⟪F.N 1, x 4 - x 5⟫ < 0)) ∨
    (⟪F.N 3, x 6 - x 2⟫ < 0 ∧ (F.f 3 (x 6) = F.f 3 (x 1) ∨ 0 < ⟪F.N 0, x 4 - x 5⟫))

/-- [PROVED] **Off `R25zThin`, `R25zLet` holds** (pure sign bookkeeping). -/
theorem r25z_thin_of_not_let {F : S0xFac 9 s0x_S24 x} (h : ¬ R25zLet F) : R25zThin F := by
  unfold R25zLet R25zLet4 at h
  unfold R25zThin
  by_contra hT
  simp only [not_or, not_and] at hT
  obtain ⟨hY0, ha0, hb0, hz, hP, hM⟩ := hT
  rcases lt_trichotomy ⟪F.N 3, x 6 - x 2⟫ 0 with hY | hY | hY
  · have hM' := hM hY
    simp only [not_lt] at hM'
    obtain ⟨hf, ha⟩ := hM'
    have hb : 0 < ⟪F.N 1, x 4 - x 5⟫ := lt_of_le_of_ne (by
      by_contra hc; push Not at hc; exact h (Or.inr (Or.inr ⟨hY, hc⟩))) (Ne.symm hb0)
    have ha' : ⟪F.N 0, x 4 - x 5⟫ < 0 := lt_of_le_of_ne ha ha0
    exact h (Or.inl ⟨ha', hb, hz, Or.inr ⟨hY, hf⟩⟩)
  · exact hY0 hY
  · have hP' := hP hY
    simp only [not_lt] at hP'
    obtain ⟨h21, hf, hb⟩ := hP'
    have ha : ⟪F.N 0, x 4 - x 5⟫ < 0 := lt_of_le_of_ne (by
      by_contra hc; push Not at hc; exact h (Or.inr (Or.inl ⟨hY, hc⟩))) ha0
    have hb' : 0 < ⟪F.N 1, x 4 - x 5⟫ := lt_of_le_of_ne hb (Ne.symm hb0)
    exact h (Or.inl ⟨ha, hb', hz, Or.inl ⟨hY, h21, hf⟩⟩)

/-- [PROVED] **Region statement at the `R25z` level**: on the hole, on its `R25z` premises, `R25zThin` holds. -/
theorem r25z_thin_of_hole {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) : R25zThin F :=
  r25z_thin_of_not_let ((r25zCut_of_hole hF).1 h4 h5 hv2 h25 h26)

/-- [PROVED] The same for `sym24 F` (premises on `x ∘ π24`). -/
theorem r25z_thin_of_hole_sym {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F)
    (h4 : ⟪(x ∘ Sym.pi24) 6 - (x ∘ Sym.pi24) 4, (x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0⟫ = 0)
    (h5 : ⟪(x ∘ Sym.pi24) 6 - (x ∘ Sym.pi24) 4, (x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0⟫ = 0)
    (hv2 : ⟪(x ∘ Sym.pi24) 5, (x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0⟫ ≤
      ⟪(x ∘ Sym.pi24) 2, (x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0⟫)
    (h25 : ⟪(x ∘ Sym.pi24) 2, (x ∘ Sym.pi24) 0 - (x ∘ Sym.pi24) 3⟫ =
      ⟪(x ∘ Sym.pi24) 5, (x ∘ Sym.pi24) 0 - (x ∘ Sym.pi24) 3⟫)
    (h26 : ⟪(x ∘ Sym.pi24) 2, (x ∘ Sym.pi24) 0 - (x ∘ Sym.pi24) 3⟫ =
      ⟪(x ∘ Sym.pi24) 6, (x ∘ Sym.pi24) 0 - (x ∘ Sym.pi24) 3⟫) : R25zThin (Sym.sym24 F) :=
  r25z_thin_of_not_let ((r25zCut_of_hole hF).2 h4 h5 hv2 h25 h26)

end Minimality.T24.OSpec
