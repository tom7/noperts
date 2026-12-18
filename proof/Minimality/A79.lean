module

public import Minimality.A78
public import Minimality.Edge02
public import Minimality.A70

@[expose] public section

set_option autoImplicit false

/-!
# A79: general split closers for the Guard1b failure set (row form)

* `splitRim12536`: rim `1-2-5-3-6`, base `12`, corner `6`, any view `W` (all nine facet rows given), general
  sign `eps` and orientation `sg`.  `split12536`: the shifted form `W = -xs A + y B + f C` with the
  automatic rows (`n0, n1, n5, n7`, determinants `25`, `61`) derived (A70 style).
* `splitRim04625`: rim `0-4-6-2-5`, base `04`, corner `2`.
-/

namespace Minimality.A79

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70

variable {x : Fin 7 → ℝ³}

def rimN12536 : ZMod 5 → Fin 7 := ![1, 2, 5, 3, 6]
def rimN04625 : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
theorem rimN12536_inj : Function.Injective rimN12536 := by decide
theorem rimN04625_inj : Function.Injective rimN04625 := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem rimN12536_ok : ∀ pat : Fin 9 → Bool, pat 0 ≠ pat 5 → pat 1 ≠ pat 5 → pat 2 ≠ pat 6 →
    pat 3 ≠ pat 6 → pat 7 ≠ pat 8 → S0xCycOK s0x_S24 rimN12536 pat := by
  unfold S0xCycOK; decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem rimN04625_ok : ∀ pat : Fin 9 → Bool, pat 3 ≠ pat 4 → pat 4 ≠ pat 8 → pat 5 ≠ pat 7 →
    pat 2 ≠ pat 6 → pat 2 ≠ pat 3 → S0xCycOK s0x_S24 rimN04625 pat := by
  unfold S0xCycOK; decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem rows12536 : ∀ i j : ZMod 5, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 4 →
    (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨
      (i = 4 ∧ j = 0) := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem rows04625 : ∀ i j : ZMod 5, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 3 →
    (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := by decide

/-- Single-view `LexPos3` from strict positivity of the view. -/
theorem lex_of_pos {a : ℝ} (h : 0 < a) : LexPos3 a 0 0 := Or.inl h

/-- Rim `1-2-5-3-6`, base `12`, corner `6`. -/
theorem splitRim12536 (F : S0xFac 9 s0x_S24 x) (pat : Fin 9 → Bool)
    (h05 : pat 0 ≠ pat 5) (h15 : pat 1 ≠ pat 5) (h26 : pat 2 ≠ pat 6) (h36 : pat 3 ≠ pat 6)
    (h78 : pat 7 ≠ pat 8) (W : ℝ³)
    (hN : ∀ t, 0 < (if pat t then ⟪F.N t, W⟫ else -⟪F.N t, W⟫)) (sg ε : ℝ)
    (g25 : 0 < sg * ε * det3 (x 5 - x 2) (x 2 - x 1) W)
    (g53 : 0 < sg * ε * det3 (x 3 - x 5) (x 2 - x 1) W)
    (g36 : 0 < sg * ε * det3 (x 6 - x 3) (x 2 - x 1) W)
    (g61 : 0 < sg * -ε * det3 (x 1 - x 6) (x 2 - x 1) W)
    (z2 : 0 < ε * ⟪x 2 - x 6, W⟫) (z5 : 0 < ε * ⟪x 5 - x 6, W⟫) (z3 : 0 < ε * ⟪x 3 - x 6, W⟫)
    (z1 : 0 < -ε * ⟪x 1 - x 6, W⟫) : Gen.SplitAny F := by
  have hfac : ∀ t : Fin 9,
      LexPos3 (if pat t then ⟪F.N t, W⟫ else -⟪F.N t, W⟫)
        (if pat t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫)
        (if pat t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫) := by
    intro t
    exact Or.inl (hN t)
  refine Gen.splitAny_of_lex3 F (by norm_num) rimN12536 rimN12536_inj pat
    (rimN12536_ok pat h05 h15 h26 h36 h78) W 0 0 hfac 0 4 (by decide) (by decide) sg ?_
  intro i hi j hj hjc
  rcases rows12536 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ε, Or.inl (by simp [rimN12536, inner_sub_left] at z2 ⊢; linarith),
      Or.inl g25⟩
  · exact ⟨ε, Or.inl (by simp [rimN12536, inner_sub_left] at z5 ⊢; linarith),
      Or.inl g25⟩
  · exact ⟨ε, Or.inl (by simp [rimN12536, inner_sub_left] at z5 ⊢; linarith),
      Or.inl g53⟩
  · exact ⟨ε, Or.inl (by simp [rimN12536, inner_sub_left] at z3 ⊢; linarith),
      Or.inl g53⟩
  · exact ⟨ε, Or.inl (by simp [rimN12536, inner_sub_left] at z3 ⊢; linarith),
      Or.inl g36⟩
  · exact ⟨-ε, Or.inl (by simp [rimN12536, inner_sub_left] at z1 ⊢; linarith),
      Or.inl g61⟩

/-- Rim `0-4-6-2-5`, base `04`, corner `2`. -/
theorem splitRim04625 (F : S0xFac 9 s0x_S24 x) (pat : Fin 9 → Bool)
    (h34 : pat 3 ≠ pat 4) (h48 : pat 4 ≠ pat 8) (h57 : pat 5 ≠ pat 7) (h26 : pat 2 ≠ pat 6)
    (h23 : pat 2 ≠ pat 3) (W : ℝ³)
    (hN : ∀ t, 0 < (if pat t then ⟪F.N t, W⟫ else -⟪F.N t, W⟫)) (sg ε : ℝ)
    (g46 : 0 < sg * ε * det3 (x 6 - x 4) (x 4 - x 0) W)
    (g62 : 0 < sg * ε * det3 (x 2 - x 6) (x 4 - x 0) W)
    (g25 : 0 < sg * -ε * det3 (x 5 - x 2) (x 4 - x 0) W)
    (g50 : 0 < sg * -ε * det3 (x 0 - x 5) (x 4 - x 0) W)
    (z4 : 0 < ε * ⟪x 4 - x 2, W⟫) (z6 : 0 < ε * ⟪x 6 - x 2, W⟫)
    (z5 : 0 < -ε * ⟪x 5 - x 2, W⟫) (z0 : 0 < -ε * ⟪x 0 - x 2, W⟫) : Gen.SplitAny F := by
  have hfac : ∀ t : Fin 9,
      LexPos3 (if pat t then ⟪F.N t, W⟫ else -⟪F.N t, W⟫)
        (if pat t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫)
        (if pat t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫) := by
    intro t
    exact Or.inl (hN t)
  refine Gen.splitAny_of_lex3 F (by norm_num) rimN04625 rimN04625_inj pat
    (rimN04625_ok pat h34 h48 h57 h26 h23) W 0 0 hfac 0 3 (by decide) (by decide) sg ?_
  intro i hi j hj hjc
  rcases rows04625 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ε, Or.inl (by simp [rimN04625, inner_sub_left] at z4 ⊢; linarith),
      Or.inl g46⟩
  · exact ⟨ε, Or.inl (by simp [rimN04625, inner_sub_left] at z6 ⊢; linarith),
      Or.inl g46⟩
  · exact ⟨ε, Or.inl (by simp [rimN04625, inner_sub_left] at z6 ⊢; linarith),
      Or.inl g62⟩
  · exact ⟨-ε, Or.inl (by simp [rimN04625, inner_sub_left] at z5 ⊢; linarith),
      Or.inl g25⟩
  · exact ⟨-ε, Or.inl (by simp [rimN04625, inner_sub_left] at z5 ⊢; linarith),
      Or.inl g50⟩
  · exact ⟨-ε, Or.inl (by simp [rimN04625, inner_sub_left] at z0 ⊢; linarith),
      Or.inl g50⟩

/-- Up facets `{5, 6, 7}`. -/
def patA79 : Fin 9 → Bool := fun t => decide (t = 5 ∨ t = 6 ∨ t = 7)

/-- **Astra A79 sec. 3**: view `W = -xs A + y B + f C`, rim `1-2-5-3-6`, base `12`, corner `6`,
up `{5,6,7}`, down `{0,1,2,3,4,8}`, orientation `+1`, `dd = det3 A B C`. -/
theorem split12536 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {xs y f : ℝ}
    (hx : 0 < xs) (hy : 0 < y) (hf : 0 < f) {W : ℝ³}
    (hW : W = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1))
    (n2 : ⟪F.N 2, W⟫ < 0) (n3 : ⟪F.N 3, W⟫ < 0) (n4 : ⟪F.N 4, W⟫ < 0)
    (n6 : 0 < ⟪F.N 6, W⟫) (n8 : ⟪F.N 8, W⟫ < 0)
    (g53 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 2 - x 1) W)
    (g36 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 3) (x 2 - x 1) W)
    (z2 : 0 < ⟪x 2 - x 6, W⟫) (z5 : 0 < ⟪x 5 - x 6, W⟫) (z3 : 0 < ⟪x 3 - x 6, W⟫)
    (z1 : 0 < ⟪x 6 - x 1, W⟫) : Gen.SplitAny F := by
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F hx hy hf (A581.n7_tilt F (B17Bridge.w_pos hCR)) hW
  obtain ⟨d25, d61⟩ := auto_dets F hx hf hW
  refine splitRim12536 F patA79 (by decide) (by decide) (by decide) (by decide) (by decide) W ?_
    (det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) 1 (by linarith) (by linarith) (by linarith) ?_
    (by linarith) (by linarith) (by linarith) ?_
  · intro t
    fin_cases t <;> simp [patA79] <;> linarith
  · linarith
  · simp only [inner_sub_left] at z1 ⊢; linarith

end Minimality.A79
