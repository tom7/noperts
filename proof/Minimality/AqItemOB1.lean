module

public import Minimality.TraceCnfOB1
public import Minimality.CornerFarkas

@[expose] public section

/-!
# AQ items for the trace-CNF theorem

An **AQ item** is a robust-unimodal closed-cell leaf (`isRupert_of_closedCell`, Lemma AQ) at a
shape-only view `d` (shape coordinates), packaged as an item of `isRupert_of_trace_cnf_ob1`:
options = `RobUni` failure patterns `(B; b₁ < b₂ < b₃)` of the rim `c`, rows = the four depth
comparisons of `patternPairs`, reversed.  The depth difference `z q − z p` at the view `E d` of the
image `E X` is `tr(G M)` with `G = Eᵀ E` and `M = sym((X q − X p) dᵀ)` (`tr_aqMat`).
-/

set_option autoImplicit false

namespace Minimality.CornerEQ

open Finset Matrix
open Minimality.RimCell Minimality.H21 Minimality.CornerSnap
open scoped RealInnerProductSpace

/-- A `RobUni` failure pattern `(B; b₁ < b₂ < b₃)` of a `k`-cycle: the options of an AQ item. -/
structure AQOpt (k : ℕ) where
  B : ZMod k
  b₁ : ℕ
  b₂ : ℕ
  b₃ : ℕ
  h1 : 0 < b₁
  h2 : b₁ < b₂
  h3 : b₂ < b₃
  h4 : b₃ < k

/-- `sym(W dᵀ)`: the trace-pairing matrix of the depth row `⟨G d, W⟩`. -/
noncomputable def aqMat (W d : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun a b => (W a * d b + W b * d a) / 2

/-- For symmetric `G`, `tr(G sym(W dᵀ)) = ⟨G d, W⟩`. -/
theorem tr_aqMat (G : Matrix (Fin 3) (Fin 3) ℝ) (hG : ∀ a b, G a b = G b a)
    (W d : Fin 3 → ℝ) : ∑ a, ∑ b, G a b * aqMat W d a b = (G *ᵥ d) ⬝ᵥ W := by
  have h10 := hG 1 0
  have h20 := hG 2 0
  have h21 := hG 2 1
  simp only [aqMat, Fin.sum_univ_three, mulVec, dotProduct]
  rw [h10, h20, h21]
  ring

/-- Row `r` of option `o`: `sym((X (c q) − X (c p)) dᵀ)` for `(p, q) = patternPairs o r`
(positive pairing = `z q > z p`, the negation of the pattern's inequality `z p ≥ z q`). -/
noncomputable def aqRow {n k : ℕ} (X : Fin n → Fin 3 → ℝ) (c : ZMod k → Fin n) (d : Fin 3 → ℝ)
    (o : AQOpt k) (r : Fin 4) : Fin 3 → Fin 3 → ℝ :=
  aqMat (X (c (patternPairs o.B o.b₁ o.b₂ o.b₃ r).2) - X (c (patternPairs o.B o.b₁ o.b₂ o.b₃ r).1)) d

/-- **AQ item close.**  Shape coordinates `X` with facet system `(nf, hf)` (facets `S`), a rim
cycle `c` of `k ≥ 4` vertices that is a silhouette of the up facets `U` / down facets `Dn`, a strict
cell point `a` and a weak (closed-cell) view `d`, all in shape coordinates.  If every `RobUni`
failure pattern has one of its four reversed depth rows with positive trace pairing against
`G = Eᵀ E`, the image `E X` is Rupert.  This is the `hclose j` shape of
`isRupert_of_trace_cnf_ob1`.  No sign condition on `G` and no facet separation are used. -/
theorem aq_item_close {m n k : ℕ} [NeZero k] (hk : 4 ≤ k) (S : Fin m → Finset (Fin n))
    (X : Fin n → Fin 3 → ℝ) (hX : Function.Injective X)
    (nf : Fin m → Fin 3 → ℝ) (hf : Fin m → ℝ)
    (hzero : ∀ t, ∀ i ∈ S t, nf t ⬝ᵥ X i = hf t) (hneg : ∀ t, ∀ i ∉ S t, nf t ⬝ᵥ X i < hf t)
    {c : ZMod k → Fin n} (hc : Function.Injective c)
    {U Dn : Finset (Fin m)} (hcyc : S0xCycUD S c U Dn)
    (a : Fin 3 → ℝ) (ha : (∀ t ∈ U, 0 < nf t ⬝ᵥ a) ∧ ∀ t ∈ Dn, nf t ⬝ᵥ a < 0)
    (d : Fin 3 → ℝ) (hd : (∀ t ∈ U, 0 ≤ nf t ⬝ᵥ d) ∧ ∀ t ∈ Dn, nf t ⬝ᵥ d ≤ 0)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : E.det ≠ 0)
    (h : ∀ o : AQOpt k, ∃ r : Fin 4, 0 < ∑ p, ∑ q, (Eᵀ * E) p q * aqRow X c d o r p q) :
    IsRupert ((Finset.univ.image X).image (emb E)) := by
  have hU : IsUnit E := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hE)
  have hinv : E⁻¹ * E = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hU)
  let N : Fin m → ℝ³ := fun t => WithLp.toLp 2 (E⁻¹ᵀ *ᵥ nf t)
  let f : Fin m → ℝ³ → ℝ := fun t z => ⟪N t, z⟫ - hf t
  have hinner : ∀ t (w : Fin 3 → ℝ), ⟪N t, emb E w⟫ = nf t ⬝ᵥ w := by
    intro t w
    have h1 : ⟪N t, emb E w⟫ = (E *ᵥ w) ⬝ᵥ (E⁻¹ᵀ *ᵥ nf t) := by
      simp [N, emb, PiLp.inner_apply, dotProduct]
    rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      Matrix.transpose_transpose, hinv, Matrix.one_mulVec, dotProduct_comm]
  let F : S0xFac m S (fun i => emb E (X i)) :=
    { f := f
      N := N
      hN := fun t y z => by simp [f, inner_sub_right]
      zero := fun t i hi => by simp only [f, hinner]; rw [hzero t i hi, sub_self]
      neg := fun t i hi => by simp only [f, hinner]; exact sub_neg.2 (hneg t i hi) }
  have ha' : CellAt F U Dn (emb E a) :=
    ⟨fun t ht => by simpa only [F, hinner] using ha.1 t ht,
      fun t ht => by simpa only [F, hinner] using ha.2 t ht⟩
  have hd' : CellLe F U Dn (emb E d) :=
    ⟨fun t ht => by simpa only [F, hinner] using hd.1 t ht,
      fun t ht => by simpa only [F, hinner] using hd.2 t ht⟩
  have hx' : Function.Injective (fun i => emb E (X i)) := (emb_injective hE).comp hX
  have hG : ∀ p q, (Eᵀ * E) p q = (Eᵀ * E) q p := fun p q => by
    simp [Matrix.mul_apply, mul_comm]
  have hz : ∀ i : ZMod k, ⟪emb E (X (c i)), emb E d⟫ = ((Eᵀ * E) *ᵥ d) ⬝ᵥ X (c i) :=
    fun i => inner_emb E _ _
  have hR : RobUni (fun i => ⟪(fun i => emb E (X i)) (c i), emb E d⟫) := by
    intro B b₁ b₂ b₃ h1 h2 h3 h4 ⟨e1, e2, e3, e4⟩
    obtain ⟨r, hr⟩ := h ⟨B, b₁, b₂, b₃, h1, h2, h3, h4⟩
    simp only [aqRow, tr_aqMat _ hG, dotProduct_sub] at hr
    simp only [hz] at e1 e2 e3 e4
    fin_cases r <;> simp only [patternPairs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_three] at hr <;> linarith
  have := isRupert_of_closedCell hk F hx' hc hcyc ha' hd' hR
  rwa [Finset.image_image]

/-- An AQ item: rim, cell and shape-only weak view (any rim size `k ≥ 4`). -/
structure AQItem {m n : ℕ} (S : Fin m → Finset (Fin n)) (nf : Fin m → Fin 3 → ℝ) where
  k : ℕ
  nz : NeZero k
  hk : 4 ≤ k
  c : ZMod k → Fin n
  hc : Function.Injective c
  U : Finset (Fin m)
  Dn : Finset (Fin m)
  hcyc : haveI := nz; S0xCycUD S c U Dn
  a : Fin 3 → ℝ
  ha : (∀ t ∈ U, 0 < nf t ⬝ᵥ a) ∧ ∀ t ∈ Dn, nf t ⬝ᵥ a < 0
  d : Fin 3 → ℝ
  hd : (∀ t ∈ U, 0 ≤ nf t ⬝ᵥ d) ∧ ∀ t ∈ Dn, nf t ⬝ᵥ d ≤ 0

/-- the options of an AQ item -/
abbrev AQItem.Opt {m n : ℕ} {S : Fin m → Finset (Fin n)} {nf : Fin m → Fin 3 → ℝ}
    (A : AQItem S nf) : Type := AQOpt A.k

/-- the row matrices of an AQ item -/
noncomputable def AQItem.mat {m n : ℕ} {S : Fin m → Finset (Fin n)} {nf : Fin m → Fin 3 → ℝ}
    (A : AQItem S nf) (X : Fin n → Fin 3 → ℝ) (o : A.Opt) (r : Fin 4) : Fin 3 → Fin 3 → ℝ :=
  aqRow X A.c A.d o r

/-- `aq_item_close` for a bundled item. -/
theorem AQItem.close {m n : ℕ} {S : Fin m → Finset (Fin n)} {nf : Fin m → Fin 3 → ℝ}
    (A : AQItem S nf) (X : Fin n → Fin 3 → ℝ) (hX : Function.Injective X) (hf : Fin m → ℝ)
    (hzero : ∀ t, ∀ i ∈ S t, nf t ⬝ᵥ X i = hf t) (hneg : ∀ t, ∀ i ∉ S t, nf t ⬝ᵥ X i < hf t)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : E.det ≠ 0)
    (h : ∀ o : A.Opt, ∃ r : Fin 4, 0 < ∑ p, ∑ q, (Eᵀ * E) p q * A.mat X o r p q) :
    IsRupert ((Finset.univ.image X).image (emb E)) :=
  haveI := A.nz
  aq_item_close A.hk S X hX nf hf hzero hneg A.hc A.hcyc A.a A.ha A.d A.hd E hE h

end Minimality.CornerEQ
