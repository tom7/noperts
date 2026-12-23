module

public import Minimality.GenQuad

@[expose] public section

/-!
# Single-view closure (SVC), type-free

Spec: nopert229 notes/GENERALIZE-1122B.md section 1. Fix a view `w`, a point list `P`
(indices of the rim vertices) and a list of rims around `w` (cycles with up/down facets and a
tilt signature for the facets edge-on at `w`). A strict depth order of `P` at `w` is excluded if
it violates a forced pair, or separates the positive from the negative support of a signed
affine dependency (`radon_no_sep`). If every order of `P` is excluded or passes every alternating
quadruple of some rim (a finite Bool check `check`, closed by `decide`), then `Gen.LexAny F`.

Geometry enters only through: the facing signature `sw` at `w` (`hsw`), one tilt `d1` per rim
realizing the rim's tilt signature on the edge-on facets (`hR`), the signed dependencies
(`hdeps`; signs e.g. from `dep_sign_of_facet`), and distinct depths (`hgen`).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.LexCell Minimality.H21

namespace Minimality.SVC

/-- A rim around the view: a cycle of indices into the point list, the up and down facets, and
the tilt signature `sd` (read only on the facets edge-on at the view). -/
structure Rim (m p : ℕ) where
  k : ℕ
  [nz : NeZero k]
  c : ZMod k → Fin p
  U : Finset (Fin m)
  Dn : Finset (Fin m)
  sd : Fin m → SignType

attribute [instance] Rim.nz

/-- Rank of `i` in the list `L` (lowest depth first). -/
def rk {p : ℕ} (L : List (Fin p)) (i : Fin p) : ℕ := L.idxOf i

/-- The clause of an alternating quadruple (valleys `v1 v2`, peaks `q1 q2`) holds at the order. -/
def clauseOK {p : ℕ} (L : List (Fin p)) (v1 v2 q1 q2 : Fin p) : Bool :=
  Nat.blt (rk L q1) (rk L v1) || Nat.blt (rk L q2) (rk L v1) ||
    Nat.blt (rk L q1) (rk L v2) || Nat.blt (rk L q2) (rk L v2)

/-- Every alternating quadruple of the rim passes at the order `L`. -/
def rimOK {m p : ℕ} (ρ : Rim m p) (L : List (Fin p)) : Bool :=
  (List.range ρ.k).all fun a => (List.range' (a + 1) (ρ.k - (a + 1))).all fun b =>
    (List.range' (b + 1) (ρ.k - (b + 1))).all fun c =>
      (List.range' (c + 1) (ρ.k - (c + 1))).all fun d =>
        clauseOK L (ρ.c b) (ρ.c d) (ρ.c a) (ρ.c c) && clauseOK L (ρ.c a) (ρ.c c) (ρ.c b) (ρ.c d)

/-- The order puts all positive points of `s` strictly above all negative ones (and `s` has a
positive entry). -/
def sepR {p : ℕ} (s : Fin p → SignType) (L : List (Fin p)) : Bool :=
  (List.finRange p).any (fun i => decide (s i = 1)) &&
    (List.finRange p).all fun i => (List.finRange p).all fun j =>
      !(decide (s i = 1) && decide (s j = -1)) || Nat.blt (rk L j) (rk L i)

/-- Static validity of a rim: length, injectivity, silhouette, facings at the view and tilt. -/
def rimValid {m n p : ℕ} (S : Fin m → Finset (Fin n)) (P : Fin p → Fin n)
    (sw : Fin m → SignType) (ρ : Rim m p) : Bool :=
  decide (4 ≤ ρ.k) && decide (Function.Injective (P ∘ ρ.c)) &&
    decide (S0xCycUD S (P ∘ ρ.c) ρ.U ρ.Dn) &&
    decide (∀ t ∈ ρ.U, sw t = 1 ∨ (sw t = 0 ∧ ρ.sd t = 1)) &&
    decide (∀ t ∈ ρ.Dn, sw t = -1 ∨ (sw t = 0 ∧ ρ.sd t = -1))

/-- The finite check: rims valid, and every order of `P` (a permutation list, lowest first) is
excluded by a forced pair `(i, j)` (meaning `z j < z i`) or a dependency, or passes some rim. -/
def check {m n p : ℕ} (S : Fin m → Finset (Fin n)) (P : Fin p → Fin n) (sw : Fin m → SignType)
    (forced : List (Fin p × Fin p)) (deps : List (Fin p → SignType)) (R : List (Rim m p)) : Bool :=
  R.all (rimValid S P sw) &&
    (List.finRange p).permutations'.all fun L =>
      forced.any (fun ij => Nat.blt (rk L ij.1) (rk L ij.2)) ||
        deps.any (fun s => sepR s L || sepR (fun i => -s i) L) ||
        R.any (fun ρ => rimOK ρ L)

/-! ### Support lemmas -/

/-- Depth form of a dependency. -/
theorem dep_depth {p : ℕ} (mu : Fin p → ℝ) (y : Fin p → ℝ³) (hdep : ∑ i, mu i • y i = 0)
    (w : ℝ³) : ∑ i, mu i * ⟪y i, w⟫ = 0 := by
  have h := congrArg (fun v => ⟪v, w⟫) hdep
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h
  exact h

/-! ### Soundness of the pieces -/

/-! ### Main theorem -/

end Minimality.SVC
