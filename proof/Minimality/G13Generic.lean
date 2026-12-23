module

public import Minimality.G13ViewA2
public import Minimality.G13Carbon
public import Minimality.W7Circle
public import Minimality.ChainTails13
public import Minimality.ChainTails3
public import Minimality.ChainAssembly
public import Minimality.Chamber24

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13Generic: generic (b1, LC012Fail) part of `ChainTailG13_leaf2` via view A
-/

namespace Minimality.G13Generic

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.ChainAssembly Minimality.ChainTails3 Minimality.ChainTails13
  Minimality.ViewA Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.W7Circle

/-- **Named open Prop (weak NoAlt):** at view A level 0 the 4-cycle `0,2,3,4` is not weakly alternating. -/
def G13WeakNoAlt (x : Fin 7 → ℝ³) : Prop :=
  ¬ (zA x 3 ≤ zA x 2 ∧ zA x 3 ≤ zA x 4 ∧ zA x 0 ≤ zA x 4)

/-- **Named open Prop (no two maxima, hypotheses of A349):** when `-N6` is lex positive at view A,
vertex 4 is not a lex local max, and `z5` is not below both `z2`, `z3` lexicographically. -/
def G13NoTwoMax5Hyp (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  LPA x (-F.N 6) →
    ((¬ LPA x (x 4 - x 5) ∨ ¬ LPA x (x 4 - x 0) ∨ ¬ LPA x (x 4 - x 3)) ∧
     (¬ LPA x (x 2 - x 5) ∨ ¬ LPA x (x 3 - x 5)))

/-- Target 2: `G13F2` from `b1`. -/
theorem g13F2_of_b1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hf4 : 0 < ⟪F.N 4, V012 x⟫) :
    G13F2 x := (g13F2_iff F).mp hf4

theorem noAlt_of_weak {x : Fin 7 → ℝ³} (h : G13WeakNoAlt x) : G13NoAlt x :=
  fun ⟨a, b, c⟩ => h ⟨a.le, b.le, c.le⟩

theorem tieNoAlt_of_weak {x : Fin 7 → ℝ³} (h : G13WeakNoAlt x) : G13TieNoAlt x := by
  intro _ ⟨a, b, c⟩
  have key : ∀ i j : Fin 7, LPA x (x i - x j) → zA x j ≤ zA x i := by
    intro i j hl
    have := LPv_nonneg hl
    unfold zA; rw [inner_sub_left] at this; linarith
  exact h ⟨key _ _ a, key _ _ b, key _ _ c⟩

end Minimality.G13Generic
