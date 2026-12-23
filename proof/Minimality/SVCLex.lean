module

public import Minimality.SVC
public import Minimality.GenQuadCross

@[expose] public section

/-!
# Single-view closure with lexicographic depths (SVCLex), type-free

The finite `SVC.check` of `SVC.single_view_closure` (one rim, no dependencies), but the rim points
are ordered by the lexicographic order of their depth triples `(⟪y, w⟫, ⟪y, d1⟫, ⟪y, d2⟫)`, where
`d1` is the rim tilt. So depth ties at the view `w` need no hypothesis: when `w, d1, d2` is a basis
(`Split.det3 w d1 d2 ≠ 0`), distinct points have distinct triples (`GenQuad.depth_injective`), and
`d2` is otherwise free (the facings are decided by `w` and `d1`). Forced pairs are strict at `w`.
Use it in place of `single_view_closure` whenever the `hgen` (distinct depths) input is open.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.LexCell Minimality.H21

namespace Minimality.SVC

/-- The lexicographic depth key of `y` at `(w, d1, d2)`. -/
noncomputable def lexKey (y w d1 d2 : ℝ³) : Lex (ℝ × Lex (ℝ × ℝ)) :=
  toLex (⟪y, w⟫, toLex (⟪y, d1⟫, ⟪y, d2⟫))

theorem lexLt3_of_lexKey_lt {y z w d1 d2 : ℝ³} (h : lexKey y w d1 d2 < lexKey z w d1 d2) :
    LexLt3 (⟪y, w⟫, ⟪y, d1⟫, ⟪y, d2⟫) (⟪z, w⟫, ⟪z, d1⟫, ⟪z, d2⟫) := by
  unfold lexKey at h
  rw [Prod.Lex.toLex_lt_toLex] at h
  unfold LexLt3 LexPos3
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (sub_pos.mpr h)
  · refine Or.inr ⟨sub_eq_zero.mpr h1.symm, ?_⟩
    rw [Prod.Lex.toLex_lt_toLex] at h2
    rcases h2 with h | ⟨h1', h2'⟩
    · exact Or.inl (sub_pos.mpr h)
    · exact Or.inr ⟨sub_eq_zero.mpr h1'.symm, sub_pos.mpr h2'⟩

/-! ### Weak-order enumeration with allowed tie pairs `T` -/

/-! ### Multi-rim tie-tolerant SVC check and theorem -/

/-- Order exclusion for `SVC` (forced pairs and signed dependencies). -/
def exclOK_svc {p : ℕ} (forced : List (Fin p × Fin p)) (deps : List (Fin p → SignType))
    (L : List (Fin p)) : Bool :=
  forced.any (fun ij => Nat.blt (rk L ij.1) (rk L ij.2)) ||
    deps.any (fun s => sepR s L || sepR (fun i => -s i) L)

def fact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def lehmerAux {p : ℕ} : List (Fin p) → ℕ
  | [] => 0
  | x :: xs =>
    let cnt := xs.foldl (fun acc y => if y < x then acc + 1 else acc) 0
    cnt * fact xs.length + lehmerAux xs

end Minimality.SVC
