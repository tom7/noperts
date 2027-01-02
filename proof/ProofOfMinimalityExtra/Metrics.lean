module

public import MinimalityExtra
public import ProofOfMinimalityExtra.Basics
public import MainTheorem

/-!
# Proofs and axiom checks: what holds at every metric

For statements of this subject: the theorem that proves each, and the axioms that it uses.
-/

@[expose] public section

namespace MinimalityExtra

section Core

open scoped RealInnerProductSpace

open Finset

open scoped RealInnerProductSpace

theorem FreeAt.isRupert {V : Finset ℝ³} {w : ℝ³} (hw : w ≠ 0) (h : FreeAt V w) : IsRupert V := by
  obtain ⟨ω, τ, hc⟩ := h
  exact HasFirstOrderPassage.isRupert ⟨w, ω, τ, hw, hc⟩

open scoped RealInnerProductSpace

open Finset

/--
info: 'MinimalityExtra.FreeAt.isRupert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms FreeAt.isRupert

end Core

end MinimalityExtra
