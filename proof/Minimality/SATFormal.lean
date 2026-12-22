module

public import Minimality.Type29SAT.Core

@[expose] public section

/-!
# Formal identities among P atoms as SAT rows

A *P atom* of face `X` is `P(X; d_ab, d_cd) = det3 (N_X) (G d_ab) (G d_cd)` with `d_ab = x_a - x_b`
and `G` a symmetric `3 x 3` matrix.  A *formal P identity* is a list of integer weighted P atoms
whose weighted sum vanishes identically in the points, the normals and `G`.  Then at a real
configuration the weighted values `w_i P_i` add to 0, so they are all `0` or some is `< 0` and some is
`> 0`: a clause on the three valued signs of the atoms (`zn_sound`).

* Real level: `sum_pos_neg`, `sum_neg_or_zero`.
* Sign level (the SAT clauses): `znPos`, `znNeg`, `zn_sound`, in the three valued `S3` of
  `Minimality.H29.SAT` (the layer of the `z4` relation lemma), with `scaleS` for integer weights.
* Semantics: `Cfg`, `pval`, `PTerm`, `FormalP`, and `formalP_sound` (the whole chain).
* Worked example `r646`: six literals, one face, proved by `ring`.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Minimality.H29.SAT

namespace Minimality.SAT.Formal

/-! ### Real level -/

/-! ### Sign level -/

/-- Integer weight on a three valued sign. -/
def scaleS (w : ℤ) (t : S3) : S3 := if 0 < w then t else if w < 0 then negS t else zeroS

/-- The weighted real has the weighted sign. -/
theorem Sg3_scaleS {ρ : V → Bool} (hP : Proper ρ) (w : ℤ) {t : S3} {p : ℝ} (h : Sg3 ρ t p) :
    Sg3 ρ (scaleS w t) ((w : ℝ) * p) := by
  unfold scaleS
  by_cases h1 : 0 < w
  · simp only [h1, ↓reduceIte]
    exact Sg3.scale (by exact_mod_cast h1) h
  · simp only [h1, ↓reduceIte]
    by_cases h2 : w < 0
    · simp only [h2, ↓reduceIte]
      have := (Sg3.neg h).scale (c := (-(w : ℝ))) (by have : (w : ℝ) < 0 := by exact_mod_cast h2
                                                      linarith)
      simpa using this
    · simp only [h2, ↓reduceIte]
      have : w = 0 := by omega
      subst this
      simpa using Sg3_zero hP

/-! ### Semantics of P atoms -/

/-- The real data of a P row: points, normals, a `3 x 3` matrix `G` (symmetric in the application). -/
structure Cfg where
  x : ℕ → ℝ³
  N : ℕ → ℝ³
  G : Matrix (Fin 3) (Fin 3) ℝ

/-- `G v`. -/
noncomputable def Gv (G : Matrix (Fin 3) (Fin 3) ℝ) (v : ℝ³) : ℝ³ :=
  !₂[G 0 0 * v 0 + G 0 1 * v 1 + G 0 2 * v 2, G 1 0 * v 0 + G 1 1 * v 1 + G 1 2 * v 2,
    G 2 0 * v 0 + G 2 1 * v 1 + G 2 2 * v 2]

/-- The difference `x_a - x_b`. -/
def Cfg.d (c : Cfg) (a b : ℕ) : ℝ³ := c.x a - c.x b

/-- The normal of a P atom: a stored facet normal `N_X`, or the canonical normal
`d_pq x d_rs` of two edges of the face (for rows that couple faces: `N_X` is a positive multiple of it, see `pval_scale`). -/
inductive Face where
  | ofN (X : ℕ)
  | ofEdges (p q r s : ℕ)

/-- The normal vector of a face. -/
noncomputable def Cfg.nrm (c : Cfg) : Face → ℝ³
  | .ofN X => c.N X
  | .ofEdges p q r s => Minimality.cross (c.d p q) (c.d r s)

/-- One weighted P atom: `w * P(face; d_{ab}, d_{cd})`. -/
structure PTerm where
  w : ℤ
  face : Face
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

/-- **The P atom** `det3 (N_X) (G d_ab) (G d_cd)`. -/
noncomputable def pval (c : Cfg) (f : Face) (a b p q : ℕ) : ℝ :=
  Minimality.det3 (c.nrm f) (Gv c.G (c.d a b)) (Gv c.G (c.d p q))

/-- The weighted value of a term. -/
noncomputable def PTerm.val (c : Cfg) (t : PTerm) : ℝ := (t.w : ℝ) * pval c t.face t.a t.b t.c t.d

/-! ### Coordinates and the example -/

end Minimality.SAT.Formal
