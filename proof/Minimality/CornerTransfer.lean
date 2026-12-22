module

public import Mathlib
public import Minimality.CornerLift
public import Minimality.HiddenCapFree
public import Minimality.Type08S.P2RR0

/-!
# Lift transfer: a leaf at the lifted apex is a leaf at `x₆`

Source: `notes/LIFT-TRANSFER-DESIGN.md`.  Namespace `Minimality.CornerEQ`.

* `TiltWeak`, the closed version of `TiltSign`, with `TiltSign.add_weak`, `TiltWeak.add`, `TiltWeak.smul`.
* `lexCell_replace` (apex replacement): a lex cell of `insert p O` whose rim lies in `O` and avoids `p` is a
  lex cell of `insert q O` whenever `(1 + N) q = p + ∑ ν_a z_a`, `z_a ∈ O`, `ν ≥ 0`.  No cone and no
  obtuseness: each tilt row of `q` is a positive combination of the row of `p` (`TiltSign`) and rows of points
  of `O` (`TiltWeak`).  `lexCell_replace_ne` records that then the rim also avoids `q`.
* `CornerLeaf O z p`: a lex cell of `insert p O` with rim in `O` avoiding `p`, or a free view of `O` in the
  open cone of the edges `z a - p`.
* `cornerLeaf_lift`: `CornerLeaf O z x'` gives `CornerLeaf O z x₆` (`x' = liftPoint x₆ (z - x₆) ν`, `ν ≥ 0`).
* `isRupert_of_cornerLeaf`: `CornerLeaf O z x₆` and independent edges give `IsRupert (insert x₆ O)`.
* `cornerLeaf_of_freeAt`: the split-leaf adapter.
-/

set_option autoImplicit false

namespace Minimality.CornerEQ

open Finset Matrix
open scoped RealInnerProductSpace

@[expose] public section

/-- Weak lex sign: the closed version of `TiltSign`. -/
def _root_.Minimality.TiltWeak (a b u₀ v : ℝ³) : Prop := 0 < det3 a b u₀ ∨ (det3 a b u₀ = 0 ∧ 0 ≤ det3 a b v)

theorem _root_.Minimality.TiltWeak.zero (a u₀ v : ℝ³) : TiltWeak a 0 u₀ v := by
  have h : ∀ w : ℝ³, det3 a 0 w = 0 := fun w => by simpa using det3_smul_mid a 0 w 0
  exact Or.inr ⟨h u₀, (h v).ge⟩

theorem _root_.Minimality.TiltWeak.self (a u₀ v : ℝ³) : TiltWeak a a u₀ v :=
  Or.inr ⟨det3_self_left a u₀, (det3_self_left a v).ge⟩

theorem _root_.Minimality.TiltWeak.add {a b b' u₀ v : ℝ³} (h : TiltWeak a b u₀ v) (h' : TiltWeak a b' u₀ v) :
    TiltWeak a (b + b') u₀ v := by
  unfold TiltWeak at *
  rw [det3_add_mid, det3_add_mid]
  rcases h with h | ⟨h1, h2⟩ <;> rcases h' with h' | ⟨h1', h2'⟩
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, by linarith⟩

theorem _root_.Minimality.TiltWeak.smul {a b u₀ v : ℝ³} {t : ℝ} (ht : 0 ≤ t) (h : TiltWeak a b u₀ v) :
    TiltWeak a (t • b) u₀ v := by
  unfold TiltWeak at *
  rw [det3_smul_mid, det3_smul_mid]
  rcases ht.eq_or_lt with rfl | ht
  · exact Or.inr ⟨by simp, by simp⟩
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (mul_pos ht h)
  · exact Or.inr ⟨by rw [h1, mul_zero], mul_nonneg ht.le h2⟩

theorem _root_.Minimality.TiltSign.smul {a b u₀ v : ℝ³} {t : ℝ} (ht : 0 < t) (h : TiltSign a b u₀ v) :
    TiltSign a (t • b) u₀ v := by
  unfold TiltSign at *
  rw [det3_smul_mid, det3_smul_mid]
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (mul_pos ht h)
  · exact Or.inr ⟨by rw [h1, mul_zero], mul_pos ht h2⟩

end

end Minimality.CornerEQ
