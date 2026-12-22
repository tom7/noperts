module

public import Mathlib
public import Minimality.PivotSpinOB1
public import Minimality.CornerEQCertOB1
public import Minimality.CornerFrame

set_option autoImplicit false

/-!
# Trace-CNF certificates over the OB1 cone (generalises `isRupert_of_pivot_spin_ob1`)

Abstract `isRupert_of_trace_cnf_ob1`; spin items and split keys are instances.
-/

namespace Minimality.CornerEQ

@[expose] public section

open Finset Matrix
open Minimality.RimCell

section SplitKey

open Minimality.H21 Minimality.Gen
open scoped RealInnerProductSpace

/-- A split key at a fixed frame view: rim `c`, facet pattern `pat`, view `u`, tilt `v`, split
edge `a`, corner `cc`, sign `σ` (data of `isRupert_of_splitRowsG_shape` without the rows). -/
structure SplitKey {m n : ℕ} (S : Fin m → Finset (Fin n)) (nf : Fin m → Fin 3 → ℝ) (k : ℕ)
    [NeZero k] where
  c : ZMod k → Fin n
  pat : Fin m → Bool
  u : Fin 3 → ℝ
  v : Fin 3 → ℝ
  a : ZMod k
  cc : ZMod k
  σ : ℝ
  hk : 3 ≤ k
  hc : Function.Injective c
  hcyc : S0xCycOK S c pat
  hfac : ∀ t, (pat t = true → h21b_LP (nf t ⬝ᵥ u) (nf t ⬝ᵥ v)) ∧
      (pat t = false → h21b_LP (-(nf t ⬝ᵥ u)) (-(nf t ⬝ᵥ v)))
  hca : cc ≠ a
  hca1 : cc ≠ a + 1

/-- the row options `(i, j)` of a split key -/
def SplitKey.Opt {m n : ℕ} {S : Fin m → Finset (Fin n)} {nf : Fin m → Fin 3 → ℝ} {k : ℕ}
    [NeZero k] (K : SplitKey S nf k) : Type :=
  {p : ZMod k × ZMod k // p.1 ≠ K.a ∧ (p.2 = p.1 ∨ p.2 = p.1 + 1) ∧ p.2 ≠ K.cc}

/-- the row matrix of a split key row -/
noncomputable def SplitKey.mat {m n : ℕ} {S : Fin m → Finset (Fin n)} {nf : Fin m → Fin 3 → ℝ}
    {k : ℕ} [NeZero k] (K : SplitKey S nf k) (X : Fin n → Fin 3 → ℝ) (o : K.Opt) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  splitRowMat (fun i => X (K.c i)) K.u K.a K.cc o.1.1 o.1.2 K.σ

/-- **Split item.**  If every row of a split key has positive trace pairing, `E Y` is Rupert. -/
theorem SplitKey.close {m n : ℕ} {S : Fin m → Finset (Fin n)}
    (hsep : ∀ i j : Fin n, j ≠ i → ∃ t : Fin m, i ∈ S t ∧ j ∉ S t)
    (X : Fin n → Fin 3 → ℝ) (hX : Function.Injective X)
    (nf : Fin m → Fin 3 → ℝ) (hf : Fin m → ℝ)
    (hzero : ∀ t, ∀ i ∈ S t, nf t ⬝ᵥ X i = hf t) (hneg : ∀ t, ∀ i ∉ S t, nf t ⬝ᵥ X i < hf t)
    {k : ℕ} [NeZero k] (K : SplitKey S nf k)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (h : ∀ o : K.Opt, 0 < ∑ p, ∑ q, (Eᵀ * E) p q * K.mat X o p q) :
    IsRupert ((Finset.univ.image X).image (emb E)) := by
  have hG : ∀ p q, (Eᵀ * E) p q = (Eᵀ * E) q p := fun p q => by
    simp [Matrix.mul_apply, mul_comm]
  have hrows : SplitRowsG (Eᵀ * E) (fun i => X (K.c i)) K.u K.a K.cc K.σ := by
    intro i j hi hj hjc
    have := h ⟨(i, j), hi, hj, hjc⟩
    refine lt_of_lt_of_eq ?_ (splitRow_eq_pairing _ hG (fun i => X (K.c i)) K.u K.a K.cc i j K.σ).symm
    simpa [SplitKey.mat, mul_comm] using this
  have := isRupert_of_splitRowsG_shape S hsep X hX nf hf hzero hneg K.hk K.c K.hc K.pat K.hcyc K.u
    K.v K.hfac K.a K.cc K.σ K.hca K.hca1 E hE hrows
  rwa [Finset.image_image]

end SplitKey

end

end Minimality.CornerEQ
