module

public import MathlibSubset
public import Minimality.Type29.Cert
public import Minimality.Type29Faces

@[expose] public section

/-!
# Type 29: the labelled closings and their limit (`FEWER-FACES-PROOFS.md` §22, §28)

The limit lemma of `Type29/Limit.lean` makes a type-29 shape of class K3a or K4a Rupert unless the
limit rim has a horizontal double normal (HDN) at its named view.  Theorem 28.10 replaces "no HDN
at every named view" by codimension-2 exceptions, closing by closing.  This file sets up the
finitely many closings and the limit lemma for the two-triangle views.

* `Lab29`, `Lab29.Ok`, `Lab29.view`, `CertAt29`, `cert29_iff`: the closings of the whitelists and
  the certificate of one of them.
* `CertAt29.quad_at`, `quint_at`, `tri_at`, `epair_at`: a labelled rim certificate with a sign.
* `isRupert_of_certL_seq29_or`: Lemma 18.2 with "no HDN, or `Sec29`" (two triangles).
* `RimCertAt.rev4`, `rev3`: a rim read backwards at the opposite view.
* `NF29.params_eq`, `Ex29.lim`, `Ex29.lim_of_freq`: the region facts of a certificate at the
  limit (the normal form of a point set is unique; the inequalities are closed).
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

variable {x : Fin 7 → ℝ³}

instance : Fintype Ex29 := ⟨{.none, .t1, .t1o, .t2, .t2o}, by intro e; cases e <;> decide⟩

/-- **A closing of the whitelists**: a four-corner rim (with its region tag), a five-corner rim, a
triangular rim, or an edge pair `(v, w, a, b, c)` of Lemma E. -/
abbrev Lab29 : Type :=
  (View29 × (Fin 7 × Fin 7 × Fin 7 × Fin 7) × Ex29) ⊕
    (View29 × (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7)) ⊕
    (View29 × (Fin 7 × Fin 7 × Fin 7) × Ex29) ⊕ (Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7)

/-- The named view of a closing (an edge pair lives at the segment `v w`). -/
def Lab29.view : Lab29 → View29
  | .inl q => q.1
  | .inr (.inl q) => q.1
  | .inr (.inr (.inl q)) => q.1
  | .inr (.inr (.inr q)) => .inl (q.1, q.2.1)

/-! ### Labelled rims with a sign -/

/-! ### Lemma 18.2 with a tilt alternative -/

/-! ### Reversing a rim -/

theorem IsRobustUnimodal.reflect {k : ℕ} {z : ZMod k → ℝ} (hz : IsRobustUnimodal z) :
    IsRobustUnimodal (fun i => z (-i)) where
  noPeaks B a b c d hab hbc hcd hdk h := by
    have e : ∀ x : ℕ, x ≤ d →
        -(B + (x : ZMod k)) = (-B - (d : ZMod k)) + ((d - x : ℕ) : ZMod k) := by
      intro x hx; rw [Nat.cast_sub hx]; ring
    have ea := e a (by omega)
    have eb := e b (by omega)
    have ec := e c (by omega)
    have ed := e d le_rfl
    simp only [Nat.sub_self, Nat.cast_zero, add_zero] at ed
    simp only [ea, eb, ec, ed] at h
    refine hz.noPeaks' (-B - (d : ZMod k)) (a := 0) (b := d - c) (c := d - b) (d := d - a)
      (by omega) (by omega) (by omega) (by omega) ?_
    simp only [Nat.cast_zero, add_zero]
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h4, h2, h3, h1⟩
  noTriple i j l hij hjl hil e1 e2 := hz.noTriple (-i) (-j) (-l) (neg_injective.ne hij)
    (neg_injective.ne hjl) (neg_injective.ne hil) e1 e2
  noLevelRun B a b c d hab hbc hcd hdk e := by
    have eq : ∀ x : ℕ, x ≤ d →
        -(B + (x : ZMod k)) = (-B - (d : ZMod k)) + ((d - x : ℕ) : ZMod k) := by
      intro x hx; rw [Nat.cast_sub hx]; ring
    have ea := eq a (by omega)
    have eb := eq b (by omega)
    have ec := eq c (by omega)
    have ed := eq d le_rfl
    simp only [Nat.sub_self, Nat.cast_zero, add_zero] at ed
    simp only [ea, eb, ec, ed] at e ⊢
    have := hz.noLevelRun (-B - (d : ZMod k)) 0 (d - c) (d - b) (d - a) (by omega) (by omega)
      (by omega) (by omega) e.symm
    simp only [Nat.cast_zero, add_zero] at this
    exact ⟨fun h => this.2 ⟨h.2, h.1⟩, fun h => this.1 ⟨h.2, h.1⟩⟩

/-! ### The region facts at the limit -/

end Minimality

end
