module

public import Minimality.TailK2Facts
public import Minimality.SeamUniform

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.TailK2Close

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.SeamRoute2 Minimality.MidG0SeamS Minimality.EdgeTieBridge Minimality.EdgeViewLink
  Minimality.TailK2Facts Minimality.SeamGeView32 Minimality.EdgeTieBridge.SeamInst

/-! ### F0 : `z1 < z0` at the view `u = x0 - x6` -/

/-- Frame level: `z0 - z1 = g00 - g02`. -/
theorem tailK2_f0_bil (g00 g02 : ℝ) (h00 : 0 < g00) (h02 : g02 ≤ 0) : 0 < g00 - g02 := by linarith

/-- (F0) `z1 < z0` at `u = x0 - x6`: `z0 - z1 = <x0-x1, x0-x6> = g00 - g02 = |E0|^2 + (-g02) > 0`.
Needs only `x0 ≠ x1` and OB02. -/
theorem tailK2_f0 {x : Fin 7 → ℝ³} (hne : x 0 ≠ x 1) (hGo : frameGram x 1 0 2 6 0 2 ≤ 0) :
    ⟪x 1, x 0 - x 6⟫ < ⟪x 0, x 0 - x 6⟫ := by
  have h00 : 0 < frameGram x 1 0 2 6 0 0 := by
    have : x 0 - x 1 ≠ 0 := sub_ne_zero.2 hne
    simpa [frameGram] using real_inner_self_pos.2 this
  have e : ⟪x 0, x 0 - x 6⟫ - ⟪x 1, x 0 - x 6⟫ =
      frameGram x 1 0 2 6 0 0 - frameGram x 1 0 2 6 0 2 := by
    have : ⟪x 0 - x 1, x 0 - x 6⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    simp only [frameGram]
    simpa [inner_sub_left] using this
  linarith [tailK2_f0_bil _ _ h00 hGo]

/-! ### Bridge frame / x level -/

noncomputable abbrev Yf (x : Fin 7 → ℝ³) (i : Fin 7) : Fin 3 → ℝ := frameY x 1 0 2 6 i

noncomputable def Gm (x : Fin 7 → ℝ³) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (frameGram x 1 0 2 6)

theorem Gm_symm (x : Fin 7 → ℝ³) : (Gm x)ᵀ = Gm x := by
  ext i j; simp [Gm, frameGram_symm x 1 0 2 6 j i]

theorem inner_z {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t) (hE : (frameE x 1 0 2 6).det ≠ 0)
    (a : Fin 7) :
    ⟪x a - x 1, x 0 - x 6⟫ = ((Gm x) *ᵥ (Yf x 0 - Yf x 6)) ⬝ᵥ Yf x a := by
  have := inner_frameGram x 1 0 2 6 hE a 1 0 6
  rw [this]
  have h1 : Yf x 1 = 0 := by rw [H.hY1]; ext i; fin_cases i <;> rfl
  simp only [pairG, outerM, Gm, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Yf] at h1 ⊢
  rw [h1]
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, Matrix.of_apply]
  ring

theorem z_lt_iff {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t) (hE : (frameE x 1 0 2 6).det ≠ 0)
    (a b : Fin 7) :
    ⟪x a, x 0 - x 6⟫ < ⟪x b, x 0 - x 6⟫ ↔
      ((Gm x) *ᵥ (Yf x 0 - Yf x 6)) ⬝ᵥ Yf x a < ((Gm x) *ᵥ (Yf x 0 - Yf x 6)) ⬝ᵥ Yf x b := by
  rw [← inner_z H hE a, ← inner_z H hE b, inner_sub_left, inner_sub_left]
  constructor <;> intro h <;> linarith

theorem Gm_pd {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (w : Fin 3 → ℝ) (hw : w ≠ 0) :
    0 < ((Gm x) *ᵥ w) ⬝ᵥ w := by
  have := frameGram_quad x 1 0 2 6 hE w hw
  simp only [Fin.sum_univ_three] at this
  simp only [Gm, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  nlinarith [this]

/-! ### Screen determinants at the view 60 -/

/-- Screen cross product in the frame: `(y1, y0 + y2)` is the screen position of `x0 - x6 = (1,0,-1)`. -/
def cr60 (e y : Fin 3 → ℝ) : ℝ := e 1 * (y 0 + y 2) - (e 0 + e 2) * y 1

theorem det3_view60 {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t) (hE : (frameE x 1 0 2 6).det ≠ 0)
    (i j k l : Fin 7) :
    det3 (x i - x j) (x k - x l) (x 0 - x 6) =
      Delta x * cr60 (Yf x i - Yf x j) (Yf x k - Yf x l) := by
  have := Minimality.SeamRoute2.det3_frame (x := x) (Yf x) (frame_decomp209 hE) i j k l 0 6
  rw [this]
  congr 1
  simp [cr60, H.hY0, H.hY6]
  ring

theorem Delta_ne60 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) : Delta x ≠ 0 := by
  have h : Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = Delta x := by
    simp [Delta, det3, Minimality.Split.det3, cross, PiLp.inner_apply, Fin.sum_univ_succ]; ring
  rw [← h, ← frame_det x 1 0 2 6]; exact hE

def cI60 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

theorem pp_gen {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t) (hE : (frameE x 1 0 2 6).det ≠ 0)
    (a b : ZMod 5)
    (hd0 : 0 < cr60 (Yf x (cI60 (a + 1)) - Yf x (cI60 a)) (Yf x (cI60 b) - Yf x (cI60 a)))
    (hdj : ∀ j : ZMod 5, j ≠ b →
      cr60 (Yf x (cI60 (a + 1)) - Yf x (cI60 a)) (Yf x (cI60 j) - Yf x (cI60 b)) < 0) :
    ParPairAt (fun i => x (cI60 i)) (x 0 - x 6) a b := by
  intro j hj
  rw [det3_view60 H hE, det3_view60 H hE]
  have hD := Delta_ne60 hE
  have h1 := mul_neg_of_neg_of_pos (hdj j hj) hd0
  have e : Delta x * cr60 (Yf x (cI60 (a + 1)) - Yf x (cI60 a)) (Yf x (cI60 j) - Yf x (cI60 b)) *
      (Delta x * cr60 (Yf x (cI60 (a + 1)) - Yf x (cI60 a)) (Yf x (cI60 b) - Yf x (cI60 a))) =
      Delta x ^ 2 * (cr60 (Yf x (cI60 (a + 1)) - Yf x (cI60 a)) (Yf x (cI60 j) - Yf x (cI60 b)) *
        cr60 (Yf x (cI60 (a + 1)) - Yf x (cI60 a)) (Yf x (cI60 b) - Yf x (cI60 a))) := by ring
  show _ * _ < 0
  rw [e]
  exact mul_neg_of_pos_of_neg (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hD))) h1

/-- The real inequalities (frame coordinates `x3 = (p,q,r)`, `x4 = (a,b,c)`) that make the screen
pentagon `0 1 2 3 4` carry the parallel pairs. -/
structure Lit (x : Fin 7 → ℝ³) : Prop where
  hq1 : 1 < Yf x 3 1
  hbq : Yf x 4 1 < Yf x 3 1
  hsum : Yf x 3 0 + Yf x 3 2 < Yf x 4 0 + Yf x 4 2
  hA4 : 0 < Yf x 4 0 + Yf x 4 2 - 1
  hg : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 - 1) < 0
  hb3 : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) - Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1) < 0

theorem zc5_60 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

theorem pp_A {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (L : Lit x) :
    ParPairAt (fun i => x (cI60 i)) (x 0 - x 6) 0 3 := by
  have p30 := H.p30; have p32 := H.p32; have p41 := H.p41
  have h1 := L.hq1; have h2 := L.hbq; have h3 := L.hsum; have h4 := L.hA4; have h5 := L.hg
  have h6 := L.hb3
  refine pp_gen H hE _ _ ?_ ?_
  · show 0 < cr60 (Yf x 1 - Yf x 0) (Yf x 3 - Yf x 0)
    simp [cr60, H.hY0, H.hY1, H.hY2]
    nlinarith
  · intro j hj
    rcases zc5_60 j with rfl | rfl | rfl | rfl | rfl
    · show cr60 (Yf x 1 - Yf x 0) (Yf x 0 - Yf x 3) < 0
      simp [cr60, H.hY0, H.hY1, H.hY2]
      nlinarith
    · show cr60 (Yf x 1 - Yf x 0) (Yf x 1 - Yf x 3) < 0
      simp [cr60, H.hY0, H.hY1, H.hY2]
      nlinarith
    · show cr60 (Yf x 1 - Yf x 0) (Yf x 2 - Yf x 3) < 0
      simp [cr60, H.hY0, H.hY1, H.hY2]
      nlinarith
    · exact absurd rfl hj
    · show cr60 (Yf x 1 - Yf x 0) (Yf x 4 - Yf x 3) < 0
      simp [cr60, H.hY0, H.hY1, H.hY2]
      nlinarith

theorem pp_Ap {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (L : Lit x) :
    ParPairAt (fun i => x (cI60 i)) (x 0 - x 6) 4 3 := by
  have p30 := H.p30; have p32 := H.p32; have p41 := H.p41
  have h1 := L.hq1; have h2 := L.hbq; have h3 := L.hsum; have h4 := L.hA4; have h5 := L.hg
  have h6 := L.hb3
  refine pp_gen H hE _ _ ?_ ?_
  · show 0 < cr60 (Yf x 0 - Yf x 4) (Yf x 3 - Yf x 4)
    simp [cr60, H.hY0, H.hY1, H.hY2]
    nlinarith
  · intro j hj
    rcases zc5_60 j with rfl | rfl | rfl | rfl | rfl
    · show cr60 (Yf x 0 - Yf x 4) (Yf x 0 - Yf x 3) < 0
      simp [cr60, H.hY0, H.hY1, H.hY2]
      nlinarith
    · show cr60 (Yf x 0 - Yf x 4) (Yf x 1 - Yf x 3) < 0
      simp [cr60, H.hY0, H.hY1, H.hY2]
      nlinarith
    · show cr60 (Yf x 0 - Yf x 4) (Yf x 2 - Yf x 3) < 0
      simp [cr60, H.hY0, H.hY1, H.hY2]
      nlinarith
    · exact absurd rfl hj
    · show cr60 (Yf x 0 - Yf x 4) (Yf x 4 - Yf x 3) < 0
      simp [cr60, H.hY0, H.hY1, H.hY2]
      nlinarith

theorem pp_B {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (L : Lit x) :
    ParPairAt (fun i => x (cI60 i)) (x 0 - x 6) 1 4 := by
  have p30 := H.p30; have p32 := H.p32; have p41 := H.p41
  have h1 := L.hq1; have h2 := L.hbq; have h3 := L.hsum; have h4 := L.hA4; have h5 := L.hg
  have h6 := L.hb3
  refine pp_gen H hE _ _ ?_ ?_
  · show 0 < cr60 (Yf x 2 - Yf x 1) (Yf x 4 - Yf x 1)
    simp [cr60, H.hY0, H.hY1, H.hY2]
    nlinarith
  · intro j hj
    rcases zc5_60 j with rfl | rfl | rfl | rfl | rfl
    · show cr60 (Yf x 2 - Yf x 1) (Yf x 0 - Yf x 4) < 0
      simp [cr60, H.hY0, H.hY1, H.hY2]
      nlinarith
    · show cr60 (Yf x 2 - Yf x 1) (Yf x 1 - Yf x 4) < 0
      simp [cr60, H.hY0, H.hY1, H.hY2]
      nlinarith
    · show cr60 (Yf x 2 - Yf x 1) (Yf x 2 - Yf x 4) < 0
      simp [cr60, H.hY0, H.hY1, H.hY2]
      nlinarith
    · show cr60 (Yf x 2 - Yf x 1) (Yf x 3 - Yf x 4) < 0
      simp [cr60, H.hY0, H.hY1, H.hY2]
      nlinarith
    · exact absurd rfl hj

theorem pp_C {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (L : Lit x) :
    ParPairAt (fun i => x (cI60 i)) (x 0 - x 6) 3 1 := by
  have p30 := H.p30; have p32 := H.p32; have p41 := H.p41
  have h1 := L.hq1; have h2 := L.hbq; have h3 := L.hsum; have h4 := L.hA4; have h5 := L.hg
  have h6 := L.hb3
  refine pp_gen H hE _ _ ?_ ?_
  · show 0 < cr60 (Yf x 4 - Yf x 3) (Yf x 1 - Yf x 3)
    simp [cr60, H.hY0, H.hY1, H.hY2]
    nlinarith
  · intro j hj
    rcases zc5_60 j with rfl | rfl | rfl | rfl | rfl
    · show cr60 (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 1) < 0
      simp [cr60, H.hY0, H.hY1, H.hY2]
      nlinarith
    · exact absurd rfl hj
    · show cr60 (Yf x 4 - Yf x 3) (Yf x 2 - Yf x 1) < 0
      simp [cr60, H.hY0, H.hY1, H.hY2]
      nlinarith
    · show cr60 (Yf x 4 - Yf x 3) (Yf x 3 - Yf x 1) < 0
      simp [cr60, H.hY0, H.hY1, H.hY2]
      nlinarith
    · show cr60 (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 1) < 0
      simp [cr60, H.hY0, H.hY1, H.hY2]
      nlinarith

/-! ### The four instances on the rim `0 1 2 3 4` at the view `x0 - x6` -/

/-- Rim `0 1 2 3 4` (edges: facets 0/1, 0/5, 6/7, 3/8, 3/4), `U = {0,3,6}`, `Dn = {1,4,5,7,8}`. -/
def mkI (a b : ZMod 5) : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := cI60
  hc := by decide
  U := {0, 3, 6}
  Dn := {1, 4, 5, 7, 8}
  a := a
  b := b

def IA : EdgeInst 9 7 s0x_S24 := mkI 0 3
def IAp : EdgeInst 9 7 s0x_S24 := mkI 4 3
def IB : EdgeInst 9 7 s0x_S24 := mkI 1 4
def IC : EdgeInst 9 7 s0x_S24 := mkI 3 1

theorem cyc60 : S0xCycUD s0x_S24 cI60 ({0, 3, 6} : Finset (Fin 9)) ({1, 4, 5, 7, 8} : Finset (Fin 9)) := by
  decide +kernel

theorem shapeA : InstShape IA 3 {1, 2} {0, 4} := by
  have hv : (IA.a - IA.b).val = 2 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem shapeAp : InstShape IAp 3 {0, 1, 2} {4} := by
  have hv : (IAp.a - IAp.b).val = 1 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s; decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem shapeB : InstShape IB 4 {2, 3} {0, 1} := by
  have hv : (IB.a - IB.b).val = 2 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem shapeC : InstShape IC 1 {2, 3} {0, 4} := by
  have hv : (IC.a - IC.b).val = 2 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1; interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

/-- **The depth cover at view 60 from three facts**: `z2 < z3 < z4` and `z1 < z0`. -/
theorem cover60 {m : ℕ} {S : Fin m → Finset (Fin 7)} {x : Fin 7 → ℝ³} (u : ℝ³)
    (IA IAp IB IC : EdgeInst m 7 S) (sA : InstShape IA 3 {1, 2} {0, 4})
    (sAp : InstShape IAp 3 {0, 1, 2} {4}) (sB : InstShape IB 4 {2, 3} {0, 1})
    (sC : InstShape IC 1 {2, 3} {0, 4})
    (f23 : 0 < ⟪x 3 - x 2, u⟫) (f34 : 0 < ⟪x 4 - x 3, u⟫) (f10 : 0 < ⟪x 0 - x 1, u⟫) :
    ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ ({IA, IAp, IB, IC} : Set (EdgeInst m 7 S)),
        DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g : ∀ a b, 0 < ⟪x b - x a, u⟫ → ⟪x a, w⟫ < ⟪x b, w⟫ := fun a b h => by
    have := hw a b h; rw [inner_sub_left] at this; linarith
  have w23 := g _ _ f23
  have w34 := g _ _ f34
  have w10 := g _ _ f10
  have n13 : ⟪x 1, w⟫ ≠ ⟪x 3, w⟫ := fun h => hne 1 3 (by decide) (by rw [inner_sub_left, h]; simp)
  have n14 : ⟪x 1, w⟫ ≠ ⟪x 4, w⟫ := fun h => hne 1 4 (by decide) (by rw [inner_sub_left, h]; simp)
  have n03 : ⟪x 0, w⟫ ≠ ⟪x 3, w⟫ := fun h => hne 0 3 (by decide) (by rw [inner_sub_left, h]; simp)
  rcases lt_or_gt_of_ne n13 with h | h
  · rcases lt_or_gt_of_ne n03 with h' | h'
    · refine ⟨IAp, by simp, depthSepZ_of_shape IAp sAp (fun v => ⟪x v, w⟫) ?_ ?_⟩
      · intro i hi; simp at hi; beta_reduce
        rcases hi with rfl | rfl | rfl <;> linarith
      · intro j hj; simp at hj; subst hj; beta_reduce; linarith
    · refine ⟨IA, by simp, depthSepZ_of_shape IA sA (fun v => ⟪x v, w⟫) ?_ ?_⟩
      · intro i hi; simp at hi; beta_reduce
        rcases hi with rfl | rfl <;> linarith
      · intro j hj; simp at hj; beta_reduce
        rcases hj with rfl | rfl <;> linarith
  · rcases lt_or_gt_of_ne n14 with h' | h'
    · refine ⟨IC, by simp, depthSepZ_of_shape IC sC (fun v => ⟪x v, w⟫) ?_ ?_⟩
      · intro i hi; simp at hi; beta_reduce
        rcases hi with rfl | rfl <;> linarith
      · intro j hj; simp at hj; beta_reduce
        rcases hj with rfl | rfl <;> linarith
    · refine ⟨IB, by simp, depthSepZ_of_shape IB sB (fun v => ⟪x v, w⟫) ?_ ?_⟩
      · intro i hi; simp at hi; beta_reduce
        rcases hi with rfl | rfl <;> linarith
      · intro j hj; simp at hj; beta_reduce
        rcases hj with rfl | rfl <;> linarith

/-! ### The closer (facts form) -/

/-- **K2 closer at view 60, depth facts form.**  `u = x0 - x6` is the edge `F1 ∩ F4` ({0,1,6}, {0,4,6});
facets 1, 4 edge-on (tilted down), facets 0, 3 up and 5, 7, 8 down by incidence, facet 6 up by `hf6`
(the K2 cell condition `f1`). -/
theorem isRupert_tailK2_facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hf6 : 0 < ⟪F.N 6, x 0 - x 6⟫) (L : Lit x)
    (z23 : ⟪x 2, x 0 - x 6⟫ < ⟪x 3, x 0 - x 6⟫) (z34 : ⟪x 3, x 0 - x 6⟫ < ⟪x 4, x 0 - x 6⟫)
    (z10 : ⟪x 1, x 0 - x 6⟫ < ⟪x 0, x 0 - x 6⟫) :
    IsRupert (Finset.univ.image x) := by
  have hE := frameE_det_ne F
  have H := facts_of_fac F hs ht hx3
  have hx := EdgeViewLink.inj_of_fac24 F
  have hz : ∀ a b : Fin 7, ⟪x a, x 0 - x 6⟫ < ⟪x b, x 0 - x 6⟫ → 0 < ⟪x b - x a, x 0 - x 6⟫ := by
    intro a b h; rw [inner_sub_left]; linarith
  refine Minimality.FaceTieBridge.isRupert_edgeOn_closedTie F hx (u := x 0 - x 6)
    ∅ {1, 4} ?_ ?_ ?_ {IA, IAp, IB, IC}
    (((((Set.finite_singleton _).insert _).insert _).insert _)) ?_ ?_ ?_ ?_ ?_
  · intro t ht; simp at ht
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;>
      (rw [F.inner_sub, F.zero _ 0 (by decide), F.zero _ 6 (by decide)]; ring)
  · refine ⟨x 2 - x 0, by simp, ?_⟩
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact face_down_of_mem F (by decide) (by decide)
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl <;> exact cyc60
  · intro I hI t ht
    have hU : ∀ t ∈ ({0, 3, 6} : Finset (Fin 9)),
        t ∈ (∅ : Finset (Fin 9)) ∨ 0 < ⟪F.N t, x 0 - x 6⟫ := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
      · exact Or.inr hf6
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl <;> exact hU t ht
  · intro I hI t ht
    have hD' : ∀ t ∈ ({1, 4, 5, 7, 8} : Finset (Fin 9)),
        t ∈ ({1, 4} : Finset (Fin 9)) ∨ ⟪F.N t, x 0 - x 6⟫ < 0 := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr (face_down_of_mem F (by decide) (by decide))
      · exact Or.inr (face_down_of_mem F (by decide) (by decide))
      · exact Or.inr (face_down_of_mem F (by decide) (by decide))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl <;> exact hD' t ht
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · exact pp_A H hE L
    · exact pp_Ap H hE L
    · exact pp_B H hE L
    · exact pp_C H hE L
  · exact cover60 (x := x) (x 0 - x 6) IA IAp IB IC shapeA shapeAp shapeB shapeC
      (hz _ _ z23) (hz _ _ z34) (hz _ _ z10)


/-! ### The closer, rows form -/

/-- **K2 closer at view 60 from the landed rows.**  Facts `z2 < z3` (`tailK2_f1_x`), `z3 < z4`
(`tailK2_f2_x`) and `z1 < z0` (`tailK2_f0`) feed `isRupert_tailK2_facts`.  `Gm x` is the frame Gram. -/
theorem isRupert_tailK2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hf6 : 0 < ⟪F.N 6, x 0 - x 6⟫)
    (hOB : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (hq1 : 1 < Yf x 3 1) (hr1 : Yf x 3 2 < 1)
    (hbq : Yf x 4 1 < Yf x 3 1) (hsum : Yf x 3 0 + Yf x 3 2 < Yf x 4 0 + Yf x 4 2)
    (hA4 : 0 < Yf x 4 0 + Yf x 4 2 - 1)
    (hgdet : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det < 0)
    (hpa : Yf x 3 0 < Yf x 4 0)
    (hR1 : 0 ≤ ((Gm x) *ᵥ (Yf x 0 - Yf x 6)) ⬝ᵥ ![Yf x 3 0, 0, Yf x 3 1 + Yf x 3 2 - 1])
    (hR5 : 0 ≤ ((Gm x) *ᵥ (Yf x 0 - Yf x 1)) ⬝ᵥ (Yf x 3 - Yf x 6))
    (hR4 : 0 ≤ ((Gm x) *ᵥ (Yf x 0 - Yf x 6)) ⬝ᵥ
      ![Yf x 3 0 * (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1),
        Yf x 4 1 * (Yf x 3 0 + (Yf x 3 1 + Yf x 3 2 - 1)),
        (Yf x 3 1 + Yf x 3 2 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 3 0 * Yf x 4 1])
    (hT : 0 ≤ ((Gm x) *ᵥ ![0, Yf x 4 0 - Yf x 3 0 - (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0),
        Yf x 4 2 * Yf x 3 0 - Yf x 4 0 * Yf x 3 2]) ⬝ᵥ (Yf x 0 - Yf x 6)) :
    IsRupert (Finset.univ.image x) := by
  have hE := frameE_det_ne F
  have H : Facts (Yf x) s t := facts_of_fac F hs ht hx3
  have hx := EdgeViewLink.inj_of_fac24 F
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32]
  have hg' : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 - 1) < 0 := by
    have e : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det =
        Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 - 1) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
      simp; ring
    linarith
  have hb3' : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) - Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1) < 0 := by
    have e : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 0]).det =
        Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) - Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]
      simp; ring
    have := H.b3
    linarith
  have hOB02 : (Gm x) 0 2 ≤ 0 := by simpa [Gm] using hOB 0 2 (by decide)
  have hOB12 : (Gm x) 1 2 ≤ 0 := by simpa [Gm] using hOB 1 2 (by decide)
  have hpd : 0 < ((Gm x) *ᵥ ![Yf x 3 0, 0, Yf x 3 1 + Yf x 3 2 - 1]) ⬝ᵥ
      ![Yf x 3 0, 0, Yf x 3 1 + Yf x 3 2 - 1] := by
    refine Gm_pd hE _ fun h => ?_
    have := congrFun h 2
    simp at this; linarith
  have hu : 0 < ((Gm x) *ᵥ (Yf x 0 - Yf x 6)) ⬝ᵥ (Yf x 0 - Yf x 6) := by
    refine Gm_pd hE _ fun h => ?_
    have := congrFun h 0
    simp [H.hY0, H.hY6] at this
  have f1 := tailK2_f1_x H (Gm x) (Gm_symm x) hW hq1 hr1 hOB02 hOB12 hR1 hR5 hpd
  have f2 := tailK2_f2_x H (Gm x) (Gm_symm x) hW hgdet hA4 hpa hR4 hT hu
  have f0 := tailK2_f0 (x := x) (fun h => absurd (hx h) (by decide))
    (by simpa [Gm] using hOB02)
  exact isRupert_tailK2_facts F hs ht hx3 hf6
    ⟨hq1, hbq, hsum, hA4, hg', hb3'⟩ ((z_lt_iff H hE 2 3).2 f1) ((z_lt_iff H hE 3 4).2 f2) f0

/-! ### Satisfiability of the new frame-level literals on the exact tail point `YT1` (the point of
`tailK2_f1_ex` / `tailK2_f2_ex`) -/

theorem lit_YT1 :
    1 < TailRowsC.YT1 3 1 ∧ TailRowsC.YT1 4 1 < TailRowsC.YT1 3 1 ∧
    TailRowsC.YT1 3 0 + TailRowsC.YT1 3 2 < TailRowsC.YT1 4 0 + TailRowsC.YT1 4 2 ∧
    0 < TailRowsC.YT1 4 0 + TailRowsC.YT1 4 2 - 1 ∧ TailRowsC.YT1 3 2 < 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [TailRowsC.YT1, Matrix.vecHead, Matrix.vecTail] <;> norm_num

end Minimality.TailK2Close
