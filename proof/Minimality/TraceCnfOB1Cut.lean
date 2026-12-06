module

public import Mathlib
public import Minimality.TraceCnfOB1

set_option autoImplicit false

/-!
# Trace-CNF certificates on sub-cones of the OB1 cone

`isRupert_of_trace_cnf_ob1_cut`: the trace-CNF theorem `isRupert_of_trace_cnf_ob1` with cut rows `Lc i`
(`0 ≤ tr(G Lc i)` on the piece); the dual condition weakens to `pivM + ∑ μ M - ∑ λ Lc` in the OB1 dual
cone (Farkas).  Case-split wrappers: a cover by pieces (`_cover`) and the sign split by finitely many
rows `L i` (`_signs`, cover automatic: piece `s` uses `± L i`).  The same for the pivot + split-key
theorem and the corner frame bridge.  Design: nopert229 notes/OB1-METRIC-SPLIT.md section 3.
-/

namespace Minimality.CornerEQ

@[expose] public section

open Finset Matrix
open Minimality.RimCell

/-! ### Linear algebra of the trace pairing -/

theorem cut_pair_sum (G : Fin 3 → Fin 3 → ℝ) {T : Type*} (s : Finset T)
    (F : T → Fin 3 → Fin 3 → ℝ) :
    ∑ a, ∑ b, G a b * ∑ t ∈ s, F t a b = ∑ t ∈ s, ∑ a, ∑ b, G a b * F t a b := by
  simp only [Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem cut_pair_smul (G : Fin 3 → Fin 3 → ℝ) (c : ℝ) (F : Fin 3 → Fin 3 → ℝ) :
    ∑ a, ∑ b, G a b * (c * F a b) = c * ∑ a, ∑ b, G a b * F a b := by
  simp only [Fin.sum_univ_three]; ring

theorem cut_pair_add_sub (G P Q R : Fin 3 → Fin 3 → ℝ) :
    ∑ a, ∑ b, G a b * (P a b + Q a b - R a b) =
      ∑ a, ∑ b, G a b * P a b + ∑ a, ∑ b, G a b * Q a b - ∑ a, ∑ b, G a b * R a b := by
  simp only [Fin.sum_univ_three]; ring

/-- the sign-split cut row: `L` on the `true` side, `-L` on the `false` side -/
noncomputable def sgnRow (s : Bool) (L : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  (if s then 1 else -1) * L a b

/-- the sign pattern of a family of rows at `G` -/
noncomputable def sgnOf {ν : Type*} (G : Fin 3 → Fin 3 → ℝ) (L : ν → Fin 3 → Fin 3 → ℝ) (i : ν) :
    Bool :=
  by classical exact decide (0 ≤ ∑ a, ∑ b, G a b * L i a b)

/-- the sign split covers everything: at the pattern `sgnOf G L` every cut row pairs nonnegatively -/
theorem sgnOf_cut {ν : Type*} (G : Fin 3 → Fin 3 → ℝ) (L : ν → Fin 3 → Fin 3 → ℝ) (i : ν) :
    0 ≤ ∑ a, ∑ b, G a b * sgnRow (sgnOf G L i) (L i) a b := by
  classical
  unfold sgnRow
  rw [cut_pair_smul]
  unfold sgnOf
  by_cases h : 0 ≤ ∑ a, ∑ b, G a b * L i a b
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    linarith

/-! ### The cut theorem -/

/-- **Trace-CNF certificate on a sub-cone of the OB1 cone.**  As `isRupert_of_trace_cnf_ob1`, plus cut
rows `Lc i` with `0 ≤ tr(G Lc i)` (`G = Eᵀ E`); for every choice of options, nonnegative weights `α, μ, λ`
put `S = pivM + ∑ μ M - ∑ λ Lc` in the OB1 dual cone. -/
theorem isRupert_of_trace_cnf_ob1_cut {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (Y : Finset (Fin 3 → ℝ)) (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hGo : ∀ a b, a ≠ b → (Eᵀ * E) a b ≤ 0)
    (Lc : ν → Fin 3 → Fin 3 → ℝ) (hcut : ∀ i, 0 ≤ ∑ a, ∑ b, (Eᵀ * E) a b * Lc i a b)
    (ρ σ : ι → Fin 3 → ℝ)
    (htrip : ∀ t, ∃ (k : ℕ) (_ : NeZero k) (_ : 3 ≤ k) (y : ZMod k → Fin 3 → ℝ),
      Function.Injective y ∧ (∀ i, y i ∈ Y) ∧ ρ t ∈ closure (cellSet Y y) ∧
        σ t ∈ closure (convSet y))
    (O : κ → Type*) (Rw : ∀ j, O j → Type*) [∀ j o, Fintype (Rw j o)]
    (M : ∀ j o, Rw j o → Fin 3 → Fin 3 → ℝ)
    (hclose : ∀ j, (∀ o, ∃ r, 0 < ∑ a, ∑ b, (Eᵀ * E) a b * M j o r a b) →
      IsRupert (Y.image (emb E)))
    (hcert : ∀ e : ∀ j, O j, ∃ (α : ι → ℝ) (μ : ∀ j, Rw j (e j) → ℝ) (lam : ν → ℝ),
      (∀ t, 0 ≤ α t) ∧ (∀ j r, 0 ≤ μ j r) ∧ (∀ i, 0 ≤ lam i) ∧
        (let S : Fin 3 → Fin 3 → ℝ := fun a b =>
            pivM α ρ σ a b + ∑ j, ∑ r, μ j r * M j (e j) r a b - ∑ i, lam i * Lc i a b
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
  obtain ⟨α, μ, lam, hα, hμ, hlam, hd, hex, hp⟩ := hcert e
  have hpos := trace_pos_sqrt G _ hquad hGo hd hex hp
  have hQ : ∑ a, ∑ b, G a b * ∑ j, ∑ r, μ j r * M j (e j) r a b =
      ∑ j, ∑ r, μ j r * ∑ a, ∑ b, G a b * M j (e j) r a b := by
    refine (cut_pair_sum G Finset.univ (fun j a b => ∑ r, μ j r * M j (e j) r a b)).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (cut_pair_sum G Finset.univ (fun r a b => μ j r * M j (e j) r a b)).trans ?_
    exact Finset.sum_congr rfl fun r _ => cut_pair_smul G (μ j r) (M j (e j) r)
  have hR : ∑ a, ∑ b, G a b * ∑ i, lam i * Lc i a b =
      ∑ i, lam i * ∑ a, ∑ b, G a b * Lc i a b := by
    refine (cut_pair_sum G Finset.univ (fun i a b => lam i * Lc i a b)).trans ?_
    exact Finset.sum_congr rfl fun i _ => cut_pair_smul G (lam i) (Lc i)
  have e1 := cut_pair_add_sub G (pivM α ρ σ) (fun a b => ∑ j, ∑ r, μ j r * M j (e j) r a b)
    (fun a b => ∑ i, lam i * Lc i a b)

  rw [e1, hQ, hR] at hpos
  have e3 := sum_pivot_eq G hGs α ρ σ
  have h4 : 0 ≤ ∑ t, α t * ((G *ᵥ σ t) ⬝ᵥ ρ t) :=
    Finset.sum_nonneg fun t _ => mul_nonneg (hα t) (hpiv t)
  have h5 : ∑ j, ∑ r, μ j r * ∑ a, ∑ b, G a b * M j (e j) r a b ≤ 0 :=
    Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun r _ =>
      mul_nonpos_of_nonneg_of_nonpos (hμ j r) (he j r)
  have h6 : 0 ≤ ∑ i, lam i * ∑ a, ∑ b, G a b * Lc i a b :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (hcut i)
  linarith

/-- Sanity check: no cut rows (`ν = Empty`) gives back `isRupert_of_trace_cnf_ob1`. -/
theorem isRupert_of_trace_cnf_ob1_of_cut {ι κ : Type*} [Fintype ι] [Fintype κ]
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
  refine isRupert_of_trace_cnf_ob1_cut Y E hE hGo (ν := Empty) (fun i => i.elim)
    (fun i => i.elim) ρ σ htrip O Rw M hclose fun e => ?_
  obtain ⟨α, μ, hα, hμ, hS⟩ := hcert e
  refine ⟨α, μ, fun i => i.elim, hα, hμ, fun i => i.elim, ?_⟩
  simpa using hS

/-- **Cover wrapper.**  Pieces `p` with their own cut rows `Lc p` and certificates (shared pivot triples
and items; a piece puts weight 0 on what it does not use); some piece contains `Eᵀ E`. -/
theorem isRupert_of_trace_cnf_ob1_cover {ι κ P : Type*} [Fintype ι] [Fintype κ]
    (ν : P → Type*) [∀ p, Fintype (ν p)]
    (Y : Finset (Fin 3 → ℝ)) (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hGo : ∀ a b, a ≠ b → (Eᵀ * E) a b ≤ 0)
    (Lc : ∀ p, ν p → Fin 3 → Fin 3 → ℝ)
    (hcover : ∃ p, ∀ i, 0 ≤ ∑ a, ∑ b, (Eᵀ * E) a b * Lc p i a b)
    (ρ σ : ι → Fin 3 → ℝ)
    (htrip : ∀ t, ∃ (k : ℕ) (_ : NeZero k) (_ : 3 ≤ k) (y : ZMod k → Fin 3 → ℝ),
      Function.Injective y ∧ (∀ i, y i ∈ Y) ∧ ρ t ∈ closure (cellSet Y y) ∧
        σ t ∈ closure (convSet y))
    (O : κ → Type*) (Rw : ∀ j, O j → Type*) [∀ j o, Fintype (Rw j o)]
    (M : ∀ j o, Rw j o → Fin 3 → Fin 3 → ℝ)
    (hclose : ∀ j, (∀ o, ∃ r, 0 < ∑ a, ∑ b, (Eᵀ * E) a b * M j o r a b) →
      IsRupert (Y.image (emb E)))
    (hcert : ∀ p, ∀ e : ∀ j, O j, ∃ (α : ι → ℝ) (μ : ∀ j, Rw j (e j) → ℝ) (lam : ν p → ℝ),
      (∀ t, 0 ≤ α t) ∧ (∀ j r, 0 ≤ μ j r) ∧ (∀ i, 0 ≤ lam i) ∧
        (let S : Fin 3 → Fin 3 → ℝ := fun a b =>
            pivM α ρ σ a b + ∑ j, ∑ r, μ j r * M j (e j) r a b - ∑ i, lam i * Lc p i a b
         (∀ a, 0 ≤ S a a) ∧ (∃ a, 0 < S a a) ∧
          ∀ a b, a ≠ b → S a b ≤ Real.sqrt (S a a * S b b))) :
    IsRupert (Y.image (emb E)) := by
  obtain ⟨p, hp⟩ := hcover
  exact isRupert_of_trace_cnf_ob1_cut Y E hE hGo (Lc p) hp ρ σ htrip O Rw M hclose (hcert p)

/-- **Sign split** by rows `L i` (`i : ν`): piece `s : ν → Bool` uses the cut rows `± L i` (`sgnRow`);
the pieces cover every metric, so no cover hypothesis.  One row (`ν = Unit`) is the two-piece split. -/
theorem isRupert_of_trace_cnf_ob1_signs {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (Y : Finset (Fin 3 → ℝ)) (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hGo : ∀ a b, a ≠ b → (Eᵀ * E) a b ≤ 0)
    (L : ν → Fin 3 → Fin 3 → ℝ)
    (ρ σ : ι → Fin 3 → ℝ)
    (htrip : ∀ t, ∃ (k : ℕ) (_ : NeZero k) (_ : 3 ≤ k) (y : ZMod k → Fin 3 → ℝ),
      Function.Injective y ∧ (∀ i, y i ∈ Y) ∧ ρ t ∈ closure (cellSet Y y) ∧
        σ t ∈ closure (convSet y))
    (O : κ → Type*) (Rw : ∀ j, O j → Type*) [∀ j o, Fintype (Rw j o)]
    (M : ∀ j o, Rw j o → Fin 3 → Fin 3 → ℝ)
    (hclose : ∀ j, (∀ o, ∃ r, 0 < ∑ a, ∑ b, (Eᵀ * E) a b * M j o r a b) →
      IsRupert (Y.image (emb E)))
    (hcert : ∀ s : ν → Bool, ∀ e : ∀ j, O j, ∃ (α : ι → ℝ) (μ : ∀ j, Rw j (e j) → ℝ)
      (lam : ν → ℝ), (∀ t, 0 ≤ α t) ∧ (∀ j r, 0 ≤ μ j r) ∧ (∀ i, 0 ≤ lam i) ∧
        (let S : Fin 3 → Fin 3 → ℝ := fun a b =>
            pivM α ρ σ a b + ∑ j, ∑ r, μ j r * M j (e j) r a b -
              ∑ i, lam i * sgnRow (s i) (L i) a b
         (∀ a, 0 ≤ S a a) ∧ (∃ a, 0 < S a a) ∧
          ∀ a b, a ≠ b → S a b ≤ Real.sqrt (S a a * S b b))) :
    IsRupert (Y.image (emb E)) :=
  isRupert_of_trace_cnf_ob1_cut Y E hE hGo (fun i => sgnRow (sgnOf (Eᵀ * E) L i) (L i))
    (fun i => sgnOf_cut (Eᵀ * E) L i) ρ σ htrip O Rw M hclose (hcert (sgnOf (Eᵀ * E) L))

/-! ### Pivot + split keys, and the corner frame bridge -/

section SplitKey

open Minimality.H21 Minimality.Gen

/-- `isRupert_of_pivot_splitkeys_ob1` on a sub-cone: cut rows `Lc i` with `0 ≤ tr(G Lc i)`. -/
theorem isRupert_of_pivot_splitkeys_ob1_cut {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    {m n : ℕ} {S : Fin m → Finset (Fin n)}
    (hsep : ∀ i j : Fin n, j ≠ i → ∃ t : Fin m, i ∈ S t ∧ j ∉ S t)
    (X : Fin n → Fin 3 → ℝ) (hX : Function.Injective X)
    (nf : Fin m → Fin 3 → ℝ) (hf : Fin m → ℝ)
    (hzero : ∀ t, ∀ i ∈ S t, nf t ⬝ᵥ X i = hf t) (hneg : ∀ t, ∀ i ∉ S t, nf t ⬝ᵥ X i < hf t)
    {k : ℕ} [NeZero k] (K : κ → SplitKey S nf k)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hGo : ∀ a b, a ≠ b → (Eᵀ * E) a b ≤ 0)
    (Lc : ν → Fin 3 → Fin 3 → ℝ) (hcut : ∀ i, 0 ≤ ∑ a, ∑ b, (Eᵀ * E) a b * Lc i a b)
    (ρ σ : ι → Fin 3 → ℝ)
    (htrip : ∀ t, ∃ (k : ℕ) (_ : NeZero k) (_ : 3 ≤ k) (y : ZMod k → Fin 3 → ℝ),
      Function.Injective y ∧ (∀ i, y i ∈ Finset.univ.image X) ∧
        ρ t ∈ closure (cellSet (Finset.univ.image X) y) ∧ σ t ∈ closure (convSet y))
    (hcert : ∀ e : ∀ j, (K j).Opt, ∃ (α : ι → ℝ) (μ : κ → ℝ) (lam : ν → ℝ), (∀ t, 0 ≤ α t) ∧
        (∀ j, 0 ≤ μ j) ∧ (∀ i, 0 ≤ lam i) ∧
        (let S' : Fin 3 → Fin 3 → ℝ := fun a b =>
            pivM α ρ σ a b + ∑ j, μ j * (K j).mat X (e j) a b - ∑ i, lam i * Lc i a b
         (∀ a, 0 ≤ S' a a) ∧ (∃ a, 0 < S' a a) ∧
          ∀ a b, a ≠ b → S' a b ≤ Real.sqrt (S' a a * S' b b))) :
    IsRupert ((Finset.univ.image X).image (emb E)) := by
  classical
  refine isRupert_of_trace_cnf_ob1_cut (Finset.univ.image X) E hE hGo Lc hcut ρ σ htrip
    (fun j => (K j).Opt) (fun _ _ => Unit) (fun j o _ => (K j).mat X o) ?_ ?_
  · intro j h
    refine (K j).close hsep X hX nf hf hzero hneg E hE fun o => ?_
    obtain ⟨_, hr⟩ := h o
    simpa [mul_comm] using hr
  · intro e
    obtain ⟨α, μ, lam, hα, hμ, hlam, hS⟩ := hcert e
    refine ⟨α, fun j _ => μ j, lam, hα, fun j _ => hμ j, hlam, ?_⟩
    simpa using hS

/-- Frame bridge on a sub-cone: cut rows `Lc i` pairing nonnegatively with the frame Gram matrix. -/
theorem isRupert_of_frame_pivot_splitkeys_cut {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    {m N : ℕ} {S : Fin m → Finset (Fin N)}
    (hsep : ∀ i j : Fin N, j ≠ i → ∃ t : Fin m, i ∈ S t ∧ j ∉ S t)
    (x : Fin N → ℝ³) (v p q r : Fin N) (hE : (Minimality.Frame.frameE x v p q r).det ≠ 0)
    (hX : Function.Injective (Minimality.Frame.frameY x v p q r))
    (nf : Fin m → Fin 3 → ℝ) (hf : Fin m → ℝ)
    (hzero : ∀ t, ∀ i ∈ S t, nf t ⬝ᵥ Minimality.Frame.frameY x v p q r i = hf t)
    (hneg : ∀ t, ∀ i ∉ S t, nf t ⬝ᵥ Minimality.Frame.frameY x v p q r i < hf t)
    {k : ℕ} [NeZero k] (K : κ → SplitKey S nf k)
    (hGo : ∀ a b, a ≠ b →
      ((Minimality.Frame.frameE x v p q r)ᵀ * Minimality.Frame.frameE x v p q r) a b ≤ 0)
    (Lc : ν → Fin 3 → Fin 3 → ℝ)
    (hcut : ∀ i, 0 ≤ ∑ a, ∑ b,
      ((Minimality.Frame.frameE x v p q r)ᵀ * Minimality.Frame.frameE x v p q r) a b * Lc i a b)
    (ρ σ : ι → Fin 3 → ℝ)
    (htrip : ∀ t, ∃ (k : ℕ) (_ : NeZero k) (_ : 3 ≤ k) (y : ZMod k → Fin 3 → ℝ),
      Function.Injective y ∧ (∀ i, y i ∈ Finset.univ.image (Minimality.Frame.frameY x v p q r)) ∧
        ρ t ∈ closure (cellSet (Finset.univ.image (Minimality.Frame.frameY x v p q r)) y) ∧
        σ t ∈ closure (convSet y))
    (hcert : ∀ e : ∀ j, (K j).Opt, ∃ (α : ι → ℝ) (μ : κ → ℝ) (lam : ν → ℝ), (∀ t, 0 ≤ α t) ∧
        (∀ j, 0 ≤ μ j) ∧ (∀ i, 0 ≤ lam i) ∧
        (let S' : Fin 3 → Fin 3 → ℝ := fun a b =>
            pivM α ρ σ a b +
              ∑ j, μ j * (K j).mat (Minimality.Frame.frameY x v p q r) (e j) a b -
              ∑ i, lam i * Lc i a b
         (∀ a, 0 ≤ S' a a) ∧ (∃ a, 0 < S' a a) ∧
          ∀ a b, a ≠ b → S' a b ≤ Real.sqrt (S' a a * S' b b))) :
    IsRupert (Finset.univ.image x) := by
  refine Minimality.Frame.isRupert_of_frame x v p q r hE fun E' hE' hG => ?_
  exact isRupert_of_pivot_splitkeys_ob1_cut hsep _ hX nf hf hzero hneg K E' hE'
    (fun a b hab => hG ▸ hGo a b hab) Lc (fun i => hG ▸ hcut i) ρ σ htrip hcert

/-- Frame bridge, sign split by rows `L i`: piece `s : ν → Bool` certifies with cut rows `± L i`;
no cover hypothesis (one row = two pieces). -/
theorem isRupert_of_frame_pivot_splitkeys_signs {ι κ ν : Type*} [Fintype ι] [Fintype κ]
    [Fintype ν] {m N : ℕ} {S : Fin m → Finset (Fin N)}
    (hsep : ∀ i j : Fin N, j ≠ i → ∃ t : Fin m, i ∈ S t ∧ j ∉ S t)
    (x : Fin N → ℝ³) (v p q r : Fin N) (hE : (Minimality.Frame.frameE x v p q r).det ≠ 0)
    (hX : Function.Injective (Minimality.Frame.frameY x v p q r))
    (nf : Fin m → Fin 3 → ℝ) (hf : Fin m → ℝ)
    (hzero : ∀ t, ∀ i ∈ S t, nf t ⬝ᵥ Minimality.Frame.frameY x v p q r i = hf t)
    (hneg : ∀ t, ∀ i ∉ S t, nf t ⬝ᵥ Minimality.Frame.frameY x v p q r i < hf t)
    {k : ℕ} [NeZero k] (K : κ → SplitKey S nf k)
    (hGo : ∀ a b, a ≠ b →
      ((Minimality.Frame.frameE x v p q r)ᵀ * Minimality.Frame.frameE x v p q r) a b ≤ 0)
    (L : ν → Fin 3 → Fin 3 → ℝ)
    (ρ σ : ι → Fin 3 → ℝ)
    (htrip : ∀ t, ∃ (k : ℕ) (_ : NeZero k) (_ : 3 ≤ k) (y : ZMod k → Fin 3 → ℝ),
      Function.Injective y ∧ (∀ i, y i ∈ Finset.univ.image (Minimality.Frame.frameY x v p q r)) ∧
        ρ t ∈ closure (cellSet (Finset.univ.image (Minimality.Frame.frameY x v p q r)) y) ∧
        σ t ∈ closure (convSet y))
    (hcert : ∀ s : ν → Bool, ∀ e : ∀ j, (K j).Opt, ∃ (α : ι → ℝ) (μ : κ → ℝ) (lam : ν → ℝ),
        (∀ t, 0 ≤ α t) ∧ (∀ j, 0 ≤ μ j) ∧ (∀ i, 0 ≤ lam i) ∧
        (let S' : Fin 3 → Fin 3 → ℝ := fun a b =>
            pivM α ρ σ a b +
              ∑ j, μ j * (K j).mat (Minimality.Frame.frameY x v p q r) (e j) a b -
              ∑ i, lam i * sgnRow (s i) (L i) a b
         (∀ a, 0 ≤ S' a a) ∧ (∃ a, 0 < S' a a) ∧
          ∀ a b, a ≠ b → S' a b ≤ Real.sqrt (S' a a * S' b b))) :
    IsRupert (Finset.univ.image x) :=
  isRupert_of_frame_pivot_splitkeys_cut hsep x v p q r hE hX nf hf hzero hneg K hGo
    (fun i => sgnRow (sgnOf ((Minimality.Frame.frameE x v p q r)ᵀ *
      Minimality.Frame.frameE x v p q r) L i) (L i))
    (fun i => sgnOf_cut _ L i) ρ σ htrip
    (hcert (sgnOf ((Minimality.Frame.frameE x v p q r)ᵀ * Minimality.Frame.frameE x v p q r) L))

end SplitKey

end

end Minimality.CornerEQ
