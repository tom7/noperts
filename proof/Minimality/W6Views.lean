module

public import Minimality.W6Circle
public import Minimality.RimBridge24

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# W6Views: the named views F7(-,-), F3(-,-), F8(-,-) on the facet-235 circle (A364 sec. 1)

Scratch file.  View `(w6 x u, x 1 - x 3, x 6 - x 1)`: level 1 `x1 - x3` puts every facet of `{235, 236, 346, 0345}`
(all contain `x3`, none contains `x1`) strictly DOWN, so the two facets that are edge-on at `w6 x u` can both be
tilted down.
-/

namespace Minimality.W6Views

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle

open Minimality.RimBridge24

variable {x : Fin 7 → ℝ³}

private theorem det3_rev (p q : ℝ³) (u v : ℝ³) :
    Minimality.det3 (p - q) u v = -Minimality.det3 (q - p) u v := by
  rw [← neg_sub q p, det3_neg_left]

macro "edgeTac " E:term : tactic => `(tactic|
  first
  | linarith [$E]
  | (rw [det3_perm23]; linarith [$E])
  | (rw [det3_rev]; linarith [$E])
  | (rw [det3_rev, det3_perm23]; linarith [$E]))

/-- Lex height of vertex `i` at the view `(w6 x u, x 1 - x 3, x 6 - x 1)`. -/
noncomputable abbrev zv (x : Fin 7 → ℝ³) (u : ℝ) (i : Fin 7) : Lex (ℝ × Lex (ℝ × ℝ)) :=
  zl (w6 x u) (x 1 - x 3) (x 6 - x 1) (x i)

/-- No two non-adjacent strict local maxima on a cycle (the hypothesis of `uni_of_noTwoMax`). -/
def NoTwoMaxC {α : Type*} [LinearOrder α] {n : ℕ} (f : ZMod n → α) : Prop :=
  ∀ i j : ZMod n, (f (i - 1) < f i ∧ f (i + 1) < f i) → (f (j - 1) < f j ∧ f (j + 1) < f j) →
    j = i ∨ j = i + 1 ∨ j = i - 1

/-- A 4-cycle with no alternation (`AltQuad`) has no two non-adjacent maxima. -/
theorem noTwoMaxC4 {α : Type*} [LinearOrder α] (f : ZMod 4 → α)
    (h : ¬ ((f 3 < f 0 ∧ f 1 < f 0 ∧ f 3 < f 2 ∧ f 1 < f 2) ∨
            (f 0 < f 1 ∧ f 2 < f 1 ∧ f 0 < f 3 ∧ f 2 < f 3))) : NoTwoMaxC f := by
  have t : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have e0 : (0 : ZMod 4) - 1 = 3 := by decide
  have e1 : (1 : ZMod 4) - 1 = 0 := by decide
  have e2 : (2 : ZMod 4) - 1 = 1 := by decide
  have e3 : (3 : ZMod 4) - 1 = 2 := by decide
  have f0 : (0 : ZMod 4) + 1 = 1 := by decide
  have f1 : (1 : ZMod 4) + 1 = 2 := by decide
  have f2 : (2 : ZMod 4) + 1 = 3 := by decide
  have f3 : (3 : ZMod 4) + 1 = 0 := by decide
  intro i j hi hj
  rcases t i with rfl | rfl | rfl | rfl <;> rcases t j with rfl | rfl | rfl | rfl <;>
    simp only [e0, e1, e2, e3, f0, f1, f2, f3] at hi hj ⊢ <;>
    first
    | decide
    | (exfalso; apply h; obtain ⟨a1, a2⟩ := hi; obtain ⟨b1, b2⟩ := hj; tauto)

end Minimality.W6Views
