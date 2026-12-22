module

public import Minimality.CornerFrame
public import Minimality.PivotSpinOB1
public import Minimality.Type24ViewGen
public import Minimality.Type24TieFighterAxis
public import Minimality.Type24EdgeInst

/-!
# OB1 cover certificates: a per-shape closure statement

`ob1_cover`: an OB1 metric `G` (positive definite, nonpositive off-diagonal entries), a finite family of
"pivot" rows `C t` (one-row leaves: `0 < ⟨G, C t⟩ → P`), a finite family of instance leaves `j`
(conjunctions of rows: `(∀ r, 0 < ⟨G, M j r⟩) → P`), optional cut rows `Lc i` with `0 ≤ ⟨G, Lc i⟩`
(a piece of a cover), and for every choice `e` of one row per instance (the row that fails) a Farkas
certificate: nonnegative weights with `∑ α C + ∑ μ M (e ·) - ∑ λ Lc` in the OB1 dual cone.  Then `P`.

`ob1_frame_cover`: the same at the Gram matrix of a corner frame of `x` (`frameGram`); `inner_frameGram`
turns every Euclidean depth row `⟪x i - x j, x k - x l⟫` into `⟨frameGram, outerM ..⟩`, and
`pivLeaf_frame` is the one-row PIV leaf for a pivot triple in frame coordinates.
Design note: nopert229 notes/OB1-COVER-LEAN.md.
-/

set_option autoImplicit false

namespace Minimality.CoverOB1

@[expose] public section

open Finset Matrix
open scoped RealInnerProductSpace
open Minimality.RimCell Minimality.Frame Minimality.CornerEQ

/-- the trace pairing `⟨G, M⟩ = ∑ G_ab M_ab` -/
def pairG (G M : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ a, ∑ b, G a b * M a b

/-- the OB1 dual-cone condition (sufficient for `0 < ⟨G, S⟩` on every OB1 metric `G`) -/
def DualOK (S : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ a, 0 ≤ S a a) ∧ (∃ a, 0 < S a a) ∧ ∀ a b, a ≠ b → S a b ≤ Real.sqrt (S a a * S b b)

/-- rational-friendly form of `DualOK` (no square root): each off-diagonal entry is `≤ 0` or its
square is at most the product of the two diagonal entries -/
theorem dualOK_of_sq (S : Fin 3 → Fin 3 → ℝ) (h1 : ∀ a, 0 ≤ S a a) (h2 : ∃ a, 0 < S a a)
    (h3 : ∀ a b, a ≠ b → S a b ≤ 0 ∨ S a b ^ 2 ≤ S a a * S b b) : DualOK S := by
  refine ⟨h1, h2, fun a b hab => ?_⟩
  rcases h3 a b hab with h | h
  · exact h.trans (Real.sqrt_nonneg _)
  · exact Real.le_sqrt_of_sq_le h

theorem pairG_add_sub (G P Q R : Fin 3 → Fin 3 → ℝ) :
    pairG G (fun a b => P a b + Q a b - R a b) = pairG G P + pairG G Q - pairG G R := by
  simp only [pairG, Fin.sum_univ_three]; ring

theorem pairG_sum {T : Type*} (G : Fin 3 → Fin 3 → ℝ) (s : Finset T) (c : T → ℝ)
    (F : T → Fin 3 → Fin 3 → ℝ) :
    pairG G (fun a b => ∑ t ∈ s, c t * F t a b) = ∑ t ∈ s, c t * pairG G (F t) := by
  simp only [pairG, Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **OB1 cover theorem (abstract form).**  Conclusion: any proposition `P` that every leaf proves. -/
theorem ob1_cover {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] (P : Prop)
    (G : Fin 3 → Fin 3 → ℝ)
    (hquad : ∀ r : Fin 3 → ℝ, r ≠ 0 → 0 < ∑ a, ∑ b, r a * G a b * r b)
    (hGo : ∀ a b, a ≠ b → G a b ≤ 0)
    (Lc : ν → Fin 3 → Fin 3 → ℝ) (hcut : ∀ i, 0 ≤ pairG G (Lc i))
    (C : ι → Fin 3 → Fin 3 → ℝ) (hpiv : ∀ t, 0 < pairG G (C t) → P)
    (Rw : κ → Type*) [∀ j, Fintype (Rw j)] (M : ∀ j, Rw j → Fin 3 → Fin 3 → ℝ)
    (hleaf : ∀ j, (∀ r, 0 < pairG G (M j r)) → P)
    (hcert : ∀ e : ∀ j, Rw j, ∃ (α : ι → ℝ) (μ : κ → ℝ) (lam : ν → ℝ),
      (∀ t, 0 ≤ α t) ∧ (∀ j, 0 ≤ μ j) ∧ (∀ i, 0 ≤ lam i) ∧
        DualOK (fun a b => ∑ t, α t * C t a b + ∑ j, μ j * M j (e j) a b - ∑ i, lam i * Lc i a b)) :
    P := by
  classical
  by_contra hP
  have hC : ∀ t, pairG G (C t) ≤ 0 := fun t => not_lt.1 fun h => hP (hpiv t h)
  have hM : ∀ j, ∃ r, pairG G (M j r) ≤ 0 := fun j => by
    by_contra h
    push Not at h
    exact hP (hleaf j h)
  choose e he using hM
  obtain ⟨α, μ, lam, hα, hμ, hlam, hd, hex, hp⟩ := hcert e
  have hpos := trace_pos_sqrt G _ hquad hGo hd hex hp
  have e1 : ∑ a, ∑ b, G a b *
      (∑ t, α t * C t a b + ∑ j, μ j * M j (e j) a b - ∑ i, lam i * Lc i a b) =
      ∑ t, α t * pairG G (C t) + ∑ j, μ j * pairG G (M j (e j)) - ∑ i, lam i * pairG G (Lc i) := by
    have := pairG_add_sub G (fun a b => ∑ t, α t * C t a b) (fun a b => ∑ j, μ j * M j (e j) a b)
      (fun a b => ∑ i, lam i * Lc i a b)
    rw [pairG_sum, pairG_sum, pairG_sum] at this
    exact this
  rw [e1] at hpos
  have h1 : ∑ t, α t * pairG G (C t) ≤ 0 :=
    Finset.sum_nonpos fun t _ => mul_nonpos_of_nonneg_of_nonpos (hα t) (hC t)
  have h2 : ∑ j, μ j * pairG G (M j (e j)) ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hμ j) (he j)
  have h3 : 0 ≤ ∑ i, lam i * pairG G (Lc i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (hcut i)
  linarith

/-! ### The frame Gram matrix of a corner -/

variable {n : ℕ}

/-- the Gram matrix of the corner frame `(x p - x v, x q - x v, x r - x v)` -/
noncomputable def frameGram (x : Fin n → ℝ³) (v p q r : Fin n) (a b : Fin 3) : ℝ :=
  ⟪x (![p, q, r] a) - x v, x (![p, q, r] b) - x v⟫

/-- the row matrix of a depth row `⟪U, W⟫` in frame coordinates -/
def outerM (u w : Fin 3 → ℝ) (a b : Fin 3) : ℝ := u a * w b

/-- the row matrix of a pivot triple: `⟨G, pivC ρ σ⟩ = -ρᵀ G σ` for symmetric `G` -/
noncomputable def pivC (ρ σ : Fin 3 → ℝ) (a b : Fin 3) : ℝ := -(ρ a * σ b + ρ b * σ a) / 2

theorem frameGram_eq (x : Fin n → ℝ³) (v p q r : Fin n) (a b : Fin 3) :
    frameGram x v p q r a b = ((frameE x v p q r)ᵀ * frameE x v p q r) a b :=
  (frame_gram x v p q r a b).symm

theorem frameGram_symm (x : Fin n → ℝ³) (v p q r : Fin n) (a b : Fin 3) :
    frameGram x v p q r a b = frameGram x v p q r b a := real_inner_comm _ _

theorem quad_eq (E : Matrix (Fin 3) (Fin 3) ℝ) (r : Fin 3 → ℝ) :
    ∑ a, ∑ b, r a * (Eᵀ * E) a b * r b = ((Eᵀ * E) *ᵥ r) ⬝ᵥ r := by
  simp only [mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- a nondegenerate frame has a positive definite Gram matrix -/
theorem frameGram_quad (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0)
    (w : Fin 3 → ℝ) (hw : w ≠ 0) : 0 < ∑ a, ∑ b, w a * frameGram x v p q r a b * w b := by
  simp only [frameGram_eq]
  rw [quad_eq]
  rcases lt_or_gt_of_ne hE with hneg | hpos
  · have hd : 0 < (-(frameE x v p q r)).det := by
      rw [Matrix.det_neg]; norm_num; linarith
    have := gram_pos _ hd hw
    simpa using this
  · exact gram_pos _ hpos hw

/-- **Depth rows in frame coordinates.**  Every Euclidean inner product of vertex differences is the
trace pairing of the frame Gram matrix with an outer product of frame-coordinate differences. -/
theorem inner_frameGram (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0)
    (i j k l : Fin n) :
    ⟪x i - x j, x k - x l⟫ = pairG (frameGram x v p q r)
      (outerM (frameY x v p q r i - frameY x v p q r j) (frameY x v p q r k - frameY x v p q r l)) := by
  have hsub : ∀ s t : Fin n, x s - x t = emb (frameE x v p q r)
      (frameY x v p q r s - frameY x v p q r t) := fun s t => by
    rw [frame_eq x v p q r hE s, frame_eq x v p q r hE t]
    simp only [emb, mulVec_sub, WithLp.toLp_sub]
    abel
  rw [hsub i j, hsub k l, inner_emb]
  simp only [pairG, outerM, frameGram_eq, mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- **PIV leaf in frame coordinates.**  A pivot triple `(ρ, σ)` of a rim cycle `y` of frame points with
`0 < ⟨frameGram, pivC ρ σ⟩` (i.e. `ρᵀ G σ < 0`) gives a Rupert solid. -/
theorem pivLeaf_frame (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (y : ZMod k → Fin 3 → ℝ) (hy : Function.Injective y)
    (hyY : ∀ i, y i ∈ univ.image (frameY x v p q r)) {ρ σ : Fin 3 → ℝ}
    (hρ : ρ ∈ closure (cellSet (univ.image (frameY x v p q r)) y)) (hσ : σ ∈ closure (convSet y))
    (h : 0 < pairG (frameGram x v p q r) (pivC ρ σ)) : IsRupert (univ.image x) := by
  refine isRupert_of_frame x v p q r hE fun E' hE' hG => ?_
  refine isRupert_of_conv_pair_closure hk E' hE' y hy _ hyY hρ hσ ?_
  have hG' : ∀ a b, (E'ᵀ * E') a b = frameGram x v p q r a b := fun a b => by
    rw [hG, frameGram_eq]
  have s10 := frameGram_symm x v p q r 1 0
  have s20 := frameGram_symm x v p q r 2 0
  have s21 := frameGram_symm x v p q r 2 1
  simp only [pairG, pivC, Fin.sum_univ_three] at h
  simp only [mulVec, dotProduct, Fin.sum_univ_three, hG']
  rw [s10, s20, s21] at h ⊢
  nlinarith [h]

/-- **OB1 cover theorem at a corner frame.**  `P` follows from every leaf at the frame Gram matrix of a
nondegenerate corner whose Gram matrix has nonpositive off-diagonal entries (OB1). -/
theorem ob1_frame_cover {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] (P : Prop)
    (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0)
    (hGo : ∀ a b, a ≠ b → frameGram x v p q r a b ≤ 0)
    (Lc : ν → Fin 3 → Fin 3 → ℝ) (hcut : ∀ i, 0 ≤ pairG (frameGram x v p q r) (Lc i))
    (C : ι → Fin 3 → Fin 3 → ℝ) (hpiv : ∀ t, 0 < pairG (frameGram x v p q r) (C t) → P)
    (Rw : κ → Type*) [∀ j, Fintype (Rw j)] (M : ∀ j, Rw j → Fin 3 → Fin 3 → ℝ)
    (hleaf : ∀ j, (∀ o, 0 < pairG (frameGram x v p q r) (M j o)) → P)
    (hcert : ∀ e : ∀ j, Rw j, ∃ (α : ι → ℝ) (μ : κ → ℝ) (lam : ν → ℝ),
      (∀ t, 0 ≤ α t) ∧ (∀ j, 0 ≤ μ j) ∧ (∀ i, 0 ≤ lam i) ∧
        DualOK (fun a b => ∑ t, α t * C t a b + ∑ j, μ j * M j (e j) a b - ∑ i, lam i * Lc i a b)) :
    P :=
  ob1_cover P _ (frameGram_quad x v p q r hE) hGo Lc hcut C hpiv Rw M hleaf hcert

/-! ### An edge-view instance as a cover leaf -/

section EdgeLeaf

open Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT

/-- the four depth rows of `edge_04625_62_4m_at04p5p2m` in frame coordinates -/
noncomputable def rows_04625_62 (x : Fin 7 → ℝ³) (v p q r : Fin 7) : Fin 4 → Fin 3 → Fin 3 → ℝ :=
  let Y := frameY x v p q r
  ![outerM (Y 4 - Y 0) (Y 4 - Y 0), outerM (Y 4 - Y 2) (Y 4 - Y 0), outerM (Y 4 - Y 5) (Y 4 - Y 0),
    outerM (Y 6 - Y 4) (Y 4 - Y 0)]

/-- **Edge-instance leaf** (label 04625/62/4-@04+5+2-, the top label of the F-covers): the metric-free
facet and rise signs of `edge_04625_62_4m_at04p5p2m` plus its four depth rows, positive at the frame Gram
matrix of any nondegenerate corner, give a Rupert solid.  This is the `hleaf` form of `ob1_frame_cover`. -/
theorem edgeLeaf_04625_62 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v p q r : Fin 7)
    (hE : (frameE x v p q r).det ≠ 0)
    (hF5 : 0 > ⟪F.N 5, x 4 - x 0⟫) (hF6 : 0 < ⟪F.N 6, x 4 - x 0⟫) (hF7 : 0 < ⟪F.N 7, x 4 - x 0⟫)
    (hR0 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 0) (x 2 - x 6) (x 5 - x 0))
    (hR1 : 0 > det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 2 - x 6) (x 4 - x 0))
    (hR3 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 2 - x 6) (x 4 - x 0))
    (hR4 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 5) (x 2 - x 6) (x 4 - x 0))
    (h : ∀ o, 0 < pairG (frameGram x v p q r) (rows_04625_62 x v p q r o)) :
    IsRupert (univ.image x) := by
  have flip : ∀ i j : Fin 7, ⟪x i - x j, x 4 - x 0⟫ = -⟪x j - x i, x 4 - x 0⟫ := fun i j => by
    rw [← inner_neg_left, neg_sub]
  have h0 : 0 < pairG (frameGram x v p q r) (outerM (frameY x v p q r 4 - frameY x v p q r 0)
      (frameY x v p q r 4 - frameY x v p q r 0)) := h 0
  have h1 : 0 < pairG (frameGram x v p q r) (outerM (frameY x v p q r 4 - frameY x v p q r 2)
      (frameY x v p q r 4 - frameY x v p q r 0)) := h 1
  have h2 : 0 < pairG (frameGram x v p q r) (outerM (frameY x v p q r 4 - frameY x v p q r 5)
      (frameY x v p q r 4 - frameY x v p q r 0)) := h 2
  have h3 : 0 < pairG (frameGram x v p q r) (outerM (frameY x v p q r 6 - frameY x v p q r 4)
      (frameY x v p q r 4 - frameY x v p q r 0)) := h 3
  rw [← inner_frameGram x v p q r hE] at h0 h1 h2 h3
  refine Gen.splitAny_isRupert F (EdgeViewLink.inj_of_fac24 F)
    (fun i j h => T24.ViewGen.s24_sep i j (Ne.symm h))
    (T24.TieFighter.edge_04625_62_4m_at04p5p2m F hF5 hF6 hF7 hR0 hR1 hR3 hR4 ?_ ?_ ?_ h3)
  · rw [flip]; linarith
  · rw [flip]; linarith
  · rw [flip]; linarith

end EdgeLeaf

/-! ### Satisfiability: an explicit instance of `ob1_cover` -/

/-- Toy instance at the identity metric: one pivot row `C = [[1,1,0],[1,0,0],[0,0,0]]`, one instance
with two rows; every choice of a failing row has a certificate (the first choice needs the square-root
form of the dual cone: `S_01 = 1 > 0`). -/
example : True := by
  let G : Fin 3 → Fin 3 → ℝ := fun a b => if a = b then 1 else 0
  let C : Unit → Fin 3 → Fin 3 → ℝ := fun _ => !![1, 1, 0; 1, 0, 0; 0, 0, 0]
  let M : Unit → Fin 2 → Fin 3 → Fin 3 → ℝ := fun _ r => if r = 0 then !![0, 0, 0; 0, 1, 0; 0, 0, 0]
    else !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  have := ob1_cover True G (fun w hw => by
      have : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 > 0 := by
        by_contra h
        apply hw
        funext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
      simp [G, Fin.sum_univ_three]; nlinarith)
    (by intro a b hab; simp [G, hab]) (ν := Empty) (fun i => i.elim) (fun i => i.elim)
    C (fun _ _ => trivial) (fun _ => Fin 2) M (fun _ _ => trivial) (fun e => by
      rcases Fin.exists_fin_two.mp ⟨e (), rfl⟩ with h | h
      · refine ⟨fun _ => 1, fun _ => 1, fun i => i.elim, fun _ => zero_le_one, fun _ => zero_le_one,
          fun i => i.elim, dualOK_of_sq _ ?_ ⟨0, ?_⟩ ?_⟩
        · intro a; fin_cases a <;> simp [C, M, h]
        · simp [C, M, h]
        · intro a b hab
          fin_cases a <;> fin_cases b <;> simp at hab <;> simp [C, M, h]
      · refine ⟨fun _ => 0, fun _ => 1, fun i => i.elim, fun _ => le_rfl, fun _ => zero_le_one,
          fun i => i.elim, dualOK_of_sq _ ?_ ⟨2, ?_⟩ ?_⟩
        · intro a; fin_cases a <;> simp [C, M, h]
        · simp [C, M, h]
        · intro a b hab
          fin_cases a <;> fin_cases b <;> simp at hab <;> simp [C, M, h])
  trivial

end

end Minimality.CoverOB1
