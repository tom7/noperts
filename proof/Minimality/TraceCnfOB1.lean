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

/-- **Trace-CNF certificate over the OB1 cone.**  Pivot triples plus finitely many items `j`; item `j`
has options `O j`, each option `o` finitely many rows `M j o r`; `hclose j`: if every option has a row
with positive trace pairing `tr(G M)` (`G = Eᵀ E`) then `E Y` is Rupert.  For every choice of one option per item, nonnegative weights give `S = pivM + ∑ μ M` in the OB1 dual cone. -/
theorem isRupert_of_trace_cnf_ob1 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : Finset (Fin 3 → ℝ)) (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hGo : ∀ a b, a ≠ b → (Eᵀ * E) a b ≤ 0)
    (ρ σ : ι → Fin 3 → ℝ)
    (htrip : ∀ t, ∃ (k : ℕ) (_ : NeZero k) (_ : 3 ≤ k) (y : ZMod k → Fin 3 → ℝ),
      Function.Injective y ∧ (∀ i, y i ∈ Y) ∧ ρ t ∈ closure (cellSet Y y) ∧
        σ t ∈ closure (convSet y))
    (O : κ → Type*) (Rw : ∀ j, O j → Type*) [∀ j o, Fintype (Rw j o)]
    (M : ∀ j o, Rw j o → Fin 3 → Fin 3 → ℝ)
    (hclose : ∀ j, (∀ o, ∃ r, 0 < ∑ a, ∑ b, (Eᵀ * E) a b * M j o r a b) →
      IsRupert (Y.image (emb E)))
    (hcert : ∀ e : ∀ j, O j, ∃ (α : ι → ℝ) (μ : ∀ j, Rw j (e j) → ℝ),
      (∀ t, 0 ≤ α t) ∧ (∀ j r, 0 ≤ μ j r) ∧
        (let S : Fin 3 → Fin 3 → ℝ := fun a b =>
            pivM α ρ σ a b + ∑ j, ∑ r, μ j r * M j (e j) r a b
         (∀ a, 0 ≤ S a a) ∧ (∃ a, 0 < S a a) ∧
          ∀ a b, a ≠ b → S a b ≤ Real.sqrt (S a a * S b b))) :
    IsRupert (Y.image (emb E)) := by
  classical
  by_contra hnot
  set G := Eᵀ * E with hGdef
  have hGs : ∀ a b, G a b = G b a := fun a b => by
    simp [hGdef, Matrix.mul_apply, mul_comm]
  have hquad : ∀ r : Fin 3 → ℝ, r ≠ 0 → 0 < ∑ a, ∑ b, r a * G a b * r b := fun r hr => by
    have h := gram_pos E hE hr
    have e : (G *ᵥ r) ⬝ᵥ r = ∑ a, ∑ b, r a * G a b * r b := by
      simp only [mulVec, dotProduct, Fin.sum_univ_three]; ring
    rwa [e] at h
  have hpiv : ∀ t, 0 ≤ (G *ᵥ σ t) ⬝ᵥ ρ t := fun t => by
    by_contra h
    push Not at h
    obtain ⟨k, hk0, hk, y, hy, hyY, hρ, hσ⟩ := htrip t
    exact hnot (isRupert_of_conv_pair_closure hk E hE y hy Y hyY hρ hσ h)
  have hitem : ∀ j, ∃ o, ∀ r, ∑ a, ∑ b, G a b * M j o r a b ≤ 0 := by
    intro j
    by_contra hcon
    push Not at hcon
    exact hnot (hclose j hcon)
  choose e he using hitem
  obtain ⟨α, μ, hα, hμ, hd, hex, hp⟩ := hcert e
  have hpos := trace_pos_sqrt G _ hquad hGo hd hex hp
  have e1 : ∑ a, ∑ b, G a b * (pivM α ρ σ a b + ∑ j, ∑ r, μ j r * M j (e j) r a b) =
      (∑ a, ∑ b, G a b * pivM α ρ σ a b) +
        ∑ j, ∑ r, μ j r * ∑ a, ∑ b, G a b * M j (e j) r a b := by
    have h : ∀ a b, G a b * (pivM α ρ σ a b + ∑ j, ∑ r, μ j r * M j (e j) r a b) =
        G a b * pivM α ρ σ a b + ∑ j, ∑ r, μ j r * (G a b * M j (e j) r a b) := fun a b => by
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    simp only [h, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    have inner : ∀ a : Fin 3, ∑ b, ∑ j, ∑ r, μ j r * (G a b * M j (e j) r a b) =
        ∑ j, ∑ r, ∑ b, μ j r * (G a b * M j (e j) r a b) := fun a => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
    simp_rw [inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  have e3 := sum_pivot_eq G hGs α ρ σ
  have h4 : 0 ≤ ∑ t, α t * ((G *ᵥ σ t) ⬝ᵥ ρ t) :=
    Finset.sum_nonneg fun t _ => mul_nonneg (hα t) (hpiv t)
  have h5 : ∑ j, ∑ r, μ j r * ∑ a, ∑ b, G a b * M j (e j) r a b ≤ 0 :=
    Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun r _ =>
      mul_nonpos_of_nonneg_of_nonpos (hμ j r) (he j r)
  rw [e1] at hpos
  linarith

/-- the item closing step of `isRupert_of_pivot_spin_ob1` -/
theorem spin_item_close (Y : Finset (Fin 3 → ℝ)) (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (v sg : Fin 3 → ℝ) (A : Fin 3 → Fin 6 → ℝ) (y0 y1 : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hv : v ≠ 0)
    (hview : ∀ y ∈ Y, SpinTri Y v y ∨ SpinCorner Y v (y0 y) (y1 y) y)
    (hpos : ∀ y ∈ Y, ∀ b : Bool, SpinCorner Y v (y0 y) (y1 y) y →
      0 < fdet (rowP (y0 y) (y1 y) y b) (uvec sg A (Eᵀ * E) y) v) :
    IsRupert (Y.image (emb E)) := by
  have hw : emb E v ≠ 0 := fun h => hv (emb_injective hE.ne' (by rw [h]; ext j; simp [emb_apply]))
  refine isRupert_of_tiltCert _ (emb E v) hw (WithLp.toLp 2 ((Eᵀ)⁻¹ *ᵥ sg))
    (emb E (E.det⁻¹ • Avec A (Eᵀ * E))) ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  rcases hview y hy with ⟨a, ha, b, hb, c, hc, h1, h2, h3, h4⟩ | ⟨h0, h1', hw'⟩
  · right
    refine ⟨emb E a, Finset.mem_image_of_mem _ ha, emb E b, Finset.mem_image_of_mem _ hb,
      emb E c, Finset.mem_image_of_mem _ hc, ?_, ?_, ?_, ?_⟩ <;>
      simp only [← emb_sub, det3_emb] <;> exact mul_pos hE ‹_›
  · left
    have hr1 := hpos y hy true ⟨h0, h1', hw'⟩
    have hr2 := hpos y hy false ⟨h0, h1', hw'⟩
    refine ⟨emb E (y0 y), Finset.mem_image_of_mem _ h0, emb E (y1 y),
      Finset.mem_image_of_mem _ h1', ?_, ?_, ?_⟩
    · simp only [← emb_sub, det3_emb]; exact mul_pos hE hw'
    · rw [← emb_sub, tilt_row E hE]; simpa [rowP] using hr1
    · rw [← emb_sub, tilt_row E hE]; simpa [rowP] using hr2

/-- `isRupert_of_pivot_spin_ob1` re-derived from `isRupert_of_trace_cnf_ob1`. -/
theorem isRupert_of_pivot_spin_ob1_of_cnf {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : Finset (Fin 3 → ℝ)) (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hGo : ∀ a b, a ≠ b → (Eᵀ * E) a b ≤ 0)
    (ρ σ : ι → Fin 3 → ℝ)
    (htrip : ∀ t, ∃ (k : ℕ) (_ : NeZero k) (_ : 3 ≤ k) (y : ZMod k → Fin 3 → ℝ),
      Function.Injective y ∧ (∀ i, y i ∈ Y) ∧ ρ t ∈ closure (cellSet Y y) ∧
        σ t ∈ closure (convSet y))
    (v sg : κ → Fin 3 → ℝ) (A : κ → Fin 3 → Fin 6 → ℝ)
    (y0 y1 : κ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hv : ∀ i, v i ≠ 0)
    (hview : ∀ i, ∀ y ∈ Y, SpinTri Y (v i) y ∨ SpinCorner Y (v i) (y0 i y) (y1 i y) y)
    (hcert : ∀ e : κ → (Fin 3 → ℝ) × Bool,
      (∀ i, (e i).1 ∈ Y ∧ SpinCorner Y (v i) (y0 i (e i).1) (y1 i (e i).1) (e i).1) →
      ∃ (α : ι → ℝ) (μ : κ → ℝ), (∀ t, 0 ≤ α t) ∧ (∀ i, 0 ≤ μ i) ∧
        (let S := spinS α ρ σ μ (fun i => spinM (sg i) (A i) (v i)
            (rowP (y0 i (e i).1) (y1 i (e i).1) (e i).1 (e i).2) (e i).1)
         (∀ a, 0 ≤ S a a) ∧ (∃ a, 0 < S a a) ∧
          ∀ a b, a ≠ b → S a b ≤ Real.sqrt (S a a * S b b))) :
    IsRupert (Y.image (emb E)) := by
  classical
  refine isRupert_of_trace_cnf_ob1 Y E hE hGo ρ σ htrip
    (fun i => {p : (Fin 3 → ℝ) × Bool // p.1 ∈ Y ∧ SpinCorner Y (v i) (y0 i p.1) (y1 i p.1) p.1})
    (fun _ _ => Unit)
    (fun i o _ => spinM (sg i) (A i) (v i) (rowP (y0 i o.1.1) (y1 i o.1.1) o.1.1 o.1.2) o.1.1)
    ?_ ?_
  · intro i h
    refine spin_item_close Y E hE (v i) (sg i) (A i) (y0 i) (y1 i) (hv i) (hview i) ?_
    intro y hy b hC
    obtain ⟨_, hr⟩ := h ⟨(y, b), hy, hC⟩
    rwa [tr_spinM _ _ _ _ _ _ (fun a b => by simp [Matrix.mul_apply, mul_comm])] at hr
  · intro e
    obtain ⟨α, μ, hα, hμ, hS⟩ := hcert (fun i => (e i).1) (fun i => (e i).2)
    refine ⟨α, fun i _ => μ i, hα, fun i _ => hμ i, ?_⟩
    simpa [spinS] using hS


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

/-- Pivot triples plus finitely many split keys (sharing the facet system and `k`). -/
theorem isRupert_of_pivot_splitkeys_ob1 {ι κ : Type*} [Fintype ι] [Fintype κ] {m n : ℕ}
    {S : Fin m → Finset (Fin n)}
    (hsep : ∀ i j : Fin n, j ≠ i → ∃ t : Fin m, i ∈ S t ∧ j ∉ S t)
    (X : Fin n → Fin 3 → ℝ) (hX : Function.Injective X)
    (nf : Fin m → Fin 3 → ℝ) (hf : Fin m → ℝ)
    (hzero : ∀ t, ∀ i ∈ S t, nf t ⬝ᵥ X i = hf t) (hneg : ∀ t, ∀ i ∉ S t, nf t ⬝ᵥ X i < hf t)
    {k : ℕ} [NeZero k] (K : κ → SplitKey S nf k)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hGo : ∀ a b, a ≠ b → (Eᵀ * E) a b ≤ 0)
    (ρ σ : ι → Fin 3 → ℝ)
    (htrip : ∀ t, ∃ (k : ℕ) (_ : NeZero k) (_ : 3 ≤ k) (y : ZMod k → Fin 3 → ℝ),
      Function.Injective y ∧ (∀ i, y i ∈ Finset.univ.image X) ∧
        ρ t ∈ closure (cellSet (Finset.univ.image X) y) ∧ σ t ∈ closure (convSet y))
    (hcert : ∀ e : ∀ j, (K j).Opt, ∃ (α : ι → ℝ) (μ : κ → ℝ), (∀ t, 0 ≤ α t) ∧ (∀ j, 0 ≤ μ j) ∧
        (let S' : Fin 3 → Fin 3 → ℝ := fun a b =>
            pivM α ρ σ a b + ∑ j, μ j * (K j).mat X (e j) a b
         (∀ a, 0 ≤ S' a a) ∧ (∃ a, 0 < S' a a) ∧
          ∀ a b, a ≠ b → S' a b ≤ Real.sqrt (S' a a * S' b b))) :
    IsRupert ((Finset.univ.image X).image (emb E)) := by
  classical
  refine isRupert_of_trace_cnf_ob1 (Finset.univ.image X) E hE hGo ρ σ htrip
    (fun j => (K j).Opt) (fun _ _ => Unit) (fun j o _ => (K j).mat X o) ?_ ?_
  · intro j h
    refine (K j).close hsep X hX nf hf hzero hneg E hE fun o => ?_
    obtain ⟨_, hr⟩ := h o
    simpa [mul_comm] using hr
  · intro e
    obtain ⟨α, μ, hα, hμ, hS⟩ := hcert e
    refine ⟨α, fun j _ => μ j, hα, fun j _ => hμ j, ?_⟩
    simpa using hS

/-- Frame bridge: pivot triples plus split keys in the corner frame `frameY x v p q r` give `IsRupert`
of the whole solid `x`, for every `x` whose frame Gram matrix has nonpositive off-diagonal. -/
theorem isRupert_of_frame_pivot_splitkeys {ι κ : Type*} [Fintype ι] [Fintype κ] {m N : ℕ}
    {S : Fin m → Finset (Fin N)}
    (hsep : ∀ i j : Fin N, j ≠ i → ∃ t : Fin m, i ∈ S t ∧ j ∉ S t)
    (x : Fin N → ℝ³) (v p q r : Fin N) (hE : (Minimality.Frame.frameE x v p q r).det ≠ 0)
    (hX : Function.Injective (Minimality.Frame.frameY x v p q r))
    (nf : Fin m → Fin 3 → ℝ) (hf : Fin m → ℝ)
    (hzero : ∀ t, ∀ i ∈ S t, nf t ⬝ᵥ Minimality.Frame.frameY x v p q r i = hf t)
    (hneg : ∀ t, ∀ i ∉ S t, nf t ⬝ᵥ Minimality.Frame.frameY x v p q r i < hf t)
    {k : ℕ} [NeZero k] (K : κ → SplitKey S nf k)
    (hGo : ∀ a b, a ≠ b →
      ((Minimality.Frame.frameE x v p q r)ᵀ * Minimality.Frame.frameE x v p q r) a b ≤ 0)
    (ρ σ : ι → Fin 3 → ℝ)
    (htrip : ∀ t, ∃ (k : ℕ) (_ : NeZero k) (_ : 3 ≤ k) (y : ZMod k → Fin 3 → ℝ),
      Function.Injective y ∧ (∀ i, y i ∈ Finset.univ.image (Minimality.Frame.frameY x v p q r)) ∧
        ρ t ∈ closure (cellSet (Finset.univ.image (Minimality.Frame.frameY x v p q r)) y) ∧
        σ t ∈ closure (convSet y))
    (hcert : ∀ e : ∀ j, (K j).Opt, ∃ (α : ι → ℝ) (μ : κ → ℝ), (∀ t, 0 ≤ α t) ∧ (∀ j, 0 ≤ μ j) ∧
        (let S' : Fin 3 → Fin 3 → ℝ := fun a b =>
            pivM α ρ σ a b +
              ∑ j, μ j * (K j).mat (Minimality.Frame.frameY x v p q r) (e j) a b
         (∀ a, 0 ≤ S' a a) ∧ (∃ a, 0 < S' a a) ∧
          ∀ a b, a ≠ b → S' a b ≤ Real.sqrt (S' a a * S' b b))) :
    IsRupert (Finset.univ.image x) := by
  refine Minimality.Frame.isRupert_of_frame x v p q r hE fun E' hE' hG => ?_
  exact isRupert_of_pivot_splitkeys_ob1 hsep _ hX nf hf hzero hneg K E' hE'
    (fun a b hab => hG ▸ hGo a b hab) ρ σ htrip hcert

end SplitKey

end

end Minimality.CornerEQ
