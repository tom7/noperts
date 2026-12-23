module

public import MathlibSubset
public import Minimality.A48b
public import Minimality.A49

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.O38SubC Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b Minimality.H38b
open Minimality.A41j
open Minimality.A42lt Minimality.Split38 Minimality.A49
open Filter Topology

namespace Minimality.A50

variable {x : Fin 7 → ℝ³}

/-! ## generic pieces -/

private theorem lex_nn (a b c : ℝ) (h0 : 0 ≤ a) (h1 : 0 ≤ b) (h2 : 0 < c) : LexPos3 a b c := by
  rcases h0.lt_or_eq with h | h
  · exact Or.inl h
  · rcases h1.lt_or_eq with h' | h'
    · exact Or.inr ⟨h.symm, Or.inl h'⟩
    · exact Or.inr ⟨h.symm, Or.inr ⟨h'.symm, h2⟩⟩

theorem lex_nn2 (a b c : ℝ) (h0 : 0 ≤ a) (h1 : 0 < b) : LexPos3 a b c := by
  rcases h0.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.symm, Or.inl h1⟩

/-- strict Cauchy-Schwarz for `u, b` with a vector `N` normal to `b` and not to `u`, `b ≠ 0`. -/
theorem gamma_pos (u b N : ℝ³) (hb : ⟪N, b⟫ = 0) (hu : ⟪N, u⟫ ≠ 0) (hb0 : 0 < ⟪b, b⟫) :
    0 < ⟪u, u⟫ * ⟪b, b⟫ - ⟪u, b⟫ * ⟪u, b⟫ := by
  have hcs := real_inner_mul_inner_self_le u b
  have hcs' : 0 ≤ ⟪u, u⟫ * ⟪b, b⟫ - ⟪u, b⟫ * ⟪u, b⟫ := by
    have := real_inner_comm u b
    nlinarith
  rcases hcs'.lt_or_eq with h | h
  · exact h
  · exfalso
    set w : ℝ³ := ⟪u, u⟫ • b - ⟪u, b⟫ • u with hw
    have hww : ⟪w, w⟫ = ⟪u, u⟫ * (⟪u, u⟫ * ⟪b, b⟫ - ⟪u, b⟫ * ⟪u, b⟫) := by
      rw [hw]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm u b]
      ring
    have hw0 : w = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ), hww, ← h]; ring
    have hNw : ⟪N, w⟫ = - (⟪u, b⟫ * ⟪N, u⟫) := by
      rw [hw]
      simp only [inner_sub_right, real_inner_smul_right, hb]; ring
    rw [hw0, inner_zero_right] at hNw
    have hub : ⟪u, b⟫ = 0 := by
      have : ⟪u, b⟫ * ⟪N, u⟫ = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · exact h1
      · exact absurd h1 hu
    rw [hub] at h
    have : ⟪u, u⟫ * ⟪b, b⟫ = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · have : u = 0 := inner_self_eq_zero.1 h1
      apply hu; rw [this, inner_zero_right]
    · linarith

/-- `det3 E u b * det3 N u b = <N,E> Γ` when `N ⟂ u, b`. -/
theorem det_row (E u b N : ℝ³) (hu : ⟪N, u⟫ = 0) (hb : ⟪N, b⟫ = 0) :
    Minimality.det3 N u b * Minimality.det3 E u b =
      ⟪N, E⟫ * (⟪u, u⟫ * ⟪b, b⟫ - ⟪u, b⟫ * ⟪u, b⟫) := by
  rw [Minimality.det3_mul_det3, hu, hb, real_inner_comm b u]
  ring

theorem det_pos (D d n G s : ℝ) (hG : 0 < G) (h : D * d = n * G) (hs : 0 < s * (-n)) :
    0 < (-D) * s * d := by
  have : (-D) * s * d = s * (-n) * G := by linear_combination (-s) * h
  rw [this]; exact mul_pos hs hG

private theorem row_mk (b d1 d2 u : ℝ³) (σ s : ℝ) {dep E : ℝ³}
    (h1 : LexPos3 (s * ⟪dep, b⟫) (s * ⟪dep, d1⟫) (s * ⟪dep, d2⟫))
    (h2 : 0 < σ * s * Minimality.det3 E u b) :
    ∃ s' : ℝ, LexPos3 (s' * ⟪dep, b⟫) (s' * ⟪dep, d1⟫) (s' * ⟪dep, d2⟫) ∧
      LexPos3 (σ * s' * Minimality.det3 E u b) (σ * s' * Minimality.det3 E u d1)
        (σ * s' * Minimality.det3 E u d2) := ⟨s, h1, Or.inl h2⟩

/-! ## the rim `0 1 6 3 5`, base edge `35`, corner `6`, pattern (0, 2, 5, 6, 7 up) -/

def pat01635 : Fin 9 → Bool := fun t => decide (t = 0 ∨ t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 7)

private theorem cyc01635_ok : S0xCycOK s0x_S24 c01635 pat01635 := by
  unfold S0xCycOK; decide

private theorem rows01635 : ∀ i j : ZMod 5, i ≠ 3 → (j = i ∨ j = i + 1) → j ≠ 2 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := by
  have h : ∀ i j : Fin 5, i ≠ 3 → (j = i ∨ j = i + 1) → j ≠ 2 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := by decide
  exact h

section facets
variable (F : S0xFac 9 s0x_S24 x)
include F

theorem nvv' (t : Fin 9) (a b : Fin 7) : ⟪F.N t, x a - x b⟫ = F.f t (x a) - F.f t (x b) :=
  (F.hN t _ _).symm

/-- facet lex signs at the view `(x2 - x3, x2 - x1, x1 - x6)` when `q = 1`. -/
private theorem facets01635 (hq : Yf x 3 1 = 1) (hp : 0 < Yf x 3 0) (hr : 0 < Yf x 3 2) :
    ∀ t : Fin 9, LexPos3 (if pat01635 t then ⟪F.N t, x 2 - x 3⟫ else -⟪F.N t, x 2 - x 3⟫)
      (if pat01635 t then ⟪F.N t, x 2 - x 1⟫ else -⟪F.N t, x 2 - x 1⟫)
      (if pat01635 t then ⟪F.N t, x 1 - x 6⟫ else -⟪F.N t, x 1 - x 6⟫) := by
  intro t
  have z := fun (t : Fin 9) (i : Fin 7) (h : i ∈ s0x_S24 t) => F.zero t i h
  have n := fun (t : Fin 9) (i : Fin 7) (h : i ∉ s0x_S24 t) => F.neg t i h
  have e3 := f_expand F 1 3
  have e3' := f_expand F 4 3
  rw [hq] at e3 e3'
  have z10 := z 1 0 (by decide); have z11 := z 1 1 (by decide); have z16 := z 1 6 (by decide)
  have z40 := z 4 0 (by decide); have z46 := z 4 6 (by decide)
  have n41 := n 4 1 (by decide)
  fin_cases t
  · -- 0 : up
    have := n 0 3 (by decide); have := z 0 2 (by decide)
    refine Or.inl ?_; simp only [pat01635]; simp [nvv' F]; linarith
  · -- 1 : down
    have := n 1 2 (by decide)
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · simp [pat01635, nvv' F]; nlinarith only [e3, hp, z10, z11, hr, z16]
    · simp [pat01635, nvv' F]; linarith [z 1 1 (by decide)]
  · have := n 2 3 (by decide); have := z 2 2 (by decide)
    refine Or.inl ?_; simp [pat01635, nvv' F]; linarith
  · have := n 3 2 (by decide); have := z 3 3 (by decide)
    refine Or.inl ?_; simp [pat01635, nvv' F]; linarith
  · refine Or.inl ?_; simp [pat01635, nvv' F]
    nlinarith only [mul_pos (add_pos hp hr) (neg_pos.2 n41), e3', hp, hr, n41, z40, z46]
  · have := n 5 3 (by decide); have := z 5 2 (by decide)
    refine Or.inl ?_; simp [pat01635, nvv' F]; linarith
  · have := n 6 1 (by decide); have := z 6 2 (by decide); have := z 6 3 (by decide)
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · simp [pat01635, nvv' F]; linarith
    · simp [pat01635, nvv' F]; linarith
  · have := n 7 1 (by decide); have := z 7 2 (by decide); have := z 7 3 (by decide)
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · simp [pat01635, nvv' F]; linarith
    · simp [pat01635, nvv' F]; linarith
  · have := n 8 2 (by decide); have := z 8 3 (by decide)
    refine Or.inl ?_; simp [pat01635, nvv' F]; linarith
end facets


/-! ## `q = 1`: the split on `01635` -/

theorem splitAny_q1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (hq : Yf x 3 1 = 1) :
    Gen.SplitAny F := by
  have hCR := h38_dom hF
  have hQ : HighQ1 x F t := (eq_fr F hF hO).2.1.resolve_left (by rw [hq]; exact lt_irrefl _)
  obtain ⟨-, -, -, hCN, hK, hL, -, hNP0, -, -⟩ := hQ
  have hr1 : 1 < Yf x 3 2 := h38_hr hF
  have hp := p_pos F
  have hr : 0 < Yf x 3 2 := by linarith
  have hw := w_pos hCR
  have hwp : omega3 x * Yf x 3 0 = Yf x 3 2 := by have := w_mul_p F; rw [hq] at this; linarith
  have hOB : OB1 x := hCR.1
  have hik := ik_h38 hF hO
  have hI := gI_nn hOB
  have hJ := gJ_nn hOB
  have hY := gY_pos F
  -- facet 6 values
  have hf1 : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
  have hKn : F.f 6 (x 6) - F.f 6 (x 1) < 0 := by
    unfold Kc at hK
    have hden : 0 < -F.f 6 (x 1) := by linarith
    have := (div_lt_iff₀ hden).1 hK
    linarith
  have hLp : 0 < F.f 6 (x 0) - F.f 6 (x 1) := by
    unfold Lc at hL
    have hden : 0 < -F.f 6 (x 1) := by linarith
    have := (lt_div_iff₀ hden).1 hL
    linarith
  have f60 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have f66 : F.f 6 (x 6) < 0 := F.neg 6 6 (by decide)
  have f62 : F.f 6 (x 2) = 0 := F.zero 6 2 (by decide)
  have f63 : F.f 6 (x 3) = 0 := F.zero 6 3 (by decide)
  have f65 : F.f 6 (x 5) = 0 := F.zero 6 5 (by decide)
  -- vectors
  have hRe : x 3 - x 2 = Yf x 3 0 • (x 0 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
    have := hxY F 3
    rw [hq, one_smul] at this
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, this]; abel
  have hNP : ⟪x 5 - x 0, x 0 - x 1⟫ + omega3 x * ⟪x 5 - x 0, x 6 - x 1⟫ = 0 := by
    have := hNP0
    rw [inner_add_right, real_inner_smul_right] at this
    exact this
  have hCN' : ⟪x 5 - x 0, x 6 - x 1⟫ ≤ 0 := by rw [real_inner_comm]; exact hCN
  have hNR : ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := by
    rw [hRe, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination Yf x 3 0 * hNP - ⟪x 5 - x 0, x 6 - x 1⟫ * hwp
  have hAN : 0 ≤ ⟪x 0 - x 1, x 5 - x 0⟫ := by
    rw [real_inner_comm (x 5 - x 0) (x 0 - x 1)]
    linarith only [mul_nonneg hw.le (neg_nonneg.2 hCN'), hNP, hw, hCN']
  have hNN : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hBN : 0 < ⟪x 2 - x 1, x 5 - x 0⟫ := by
    have eB : x 2 - x 1 = ((x 2 - x 5) + (x 5 - x 0)) + (x 0 - x 1) := by abel
    have o38 := hO.1
    have : ⟪x 2 - x 5, x 5 - x 0⟫ = -⟪x 5 - x 2, x 5 - x 0⟫ := by
      rw [← inner_neg_left]; congr 1; abel
    rw [eB, inner_add_left, inner_add_left]; linarith
  -- Gram pieces
  have hCR' : 0 < ⟪x 6 - x 1, x 3 - x 2⟫ := z6_pos hCR hr1
  have hSR : 0 < ⟪x 3 - x 6, x 3 - x 2⟫ := key_z36 hCR hr1
  have hmir := (mirror_rows hCR hF.hq).1
  have eH : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  have hHR : 0 ≤ ⟪x 6 - x 0, x 3 - x 2⟫ := by
    rw [eH, inner_sub_left (x 6 - x 1) (x 0 - x 1), hRe]
    simp only [inner_add_right, real_inner_smul_right]
    rw [real_inner_comm (x 0 - x 1) (x 6 - x 1), ← hwp]
    have := mul_le_mul_of_nonneg_left hmir hp.le
    unfold gJ at hJ
    linarith only [this]
  have hHB : ⟪x 6 - x 0, x 2 - x 1⟫ ≤ 0 := by
    rw [eH, inner_sub_left (x 6 - x 1) (x 0 - x 1)]
    unfold gI gK at hik
    rw [real_inner_comm (x 2 - x 1) (x 6 - x 1)]; linarith
  have hHC : 0 < ⟪x 6 - x 0, x 6 - x 1⟫ := by
    rw [eH, inner_sub_left (x 6 - x 1) (x 0 - x 1)]
    unfold gJ at hJ; unfold gY at hY
    linarith
  -- depth rows
  have b0 : x 2 - x 3 = -(x 3 - x 2) := by abel
  have s01 : ⟪x 0 - x 6, x 2 - x 3⟫ = ⟪x 6 - x 0, x 3 - x 2⟫ := by
    rw [show x 0 - x 6 = -(x 6 - x 0) by abel, b0, inner_neg_neg]
  have s02 : ⟪x 0 - x 6, x 2 - x 1⟫ = -⟪x 6 - x 0, x 2 - x 1⟫ := by
    rw [show x 0 - x 6 = -(x 6 - x 0) by abel, inner_neg_left]
  have s03 : ⟪x 0 - x 6, x 1 - x 6⟫ = ⟪x 6 - x 0, x 6 - x 1⟫ := by
    rw [show x 0 - x 6 = -(x 6 - x 0) by abel, show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_neg]
  have dep0 : LexPos3 (1 * ⟪x 0 - x 6, x 2 - x 3⟫) (1 * ⟪x 0 - x 6, x 2 - x 1⟫) (1 * ⟪x 0 - x 6, x 1 - x 6⟫) := by
    rw [s01, s02, s03]; simp only [one_mul]
    exact lex_nn _ _ _ hHR (by linarith) hHC
  have dep1 : LexPos3 (1 * ⟪x 1 - x 6, x 2 - x 3⟫) (1 * ⟪x 1 - x 6, x 2 - x 1⟫) (1 * ⟪x 1 - x 6, x 1 - x 6⟫) := by
    refine Or.inl ?_
    rw [one_mul, b0, show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_neg]; exact hCR'
  have dep3 : LexPos3 (-1 * ⟪x 3 - x 6, x 2 - x 3⟫) (-1 * ⟪x 3 - x 6, x 2 - x 1⟫) (-1 * ⟪x 3 - x 6, x 1 - x 6⟫) := by
    refine Or.inl ?_
    rw [b0, inner_neg_right]; linarith
  have e5 : x 5 - x 6 = (x 5 - x 0) - (x 6 - x 0) := by abel
  have dep5 : LexPos3 (1 * ⟪x 5 - x 6, x 2 - x 3⟫) (1 * ⟪x 5 - x 6, x 2 - x 1⟫) (1 * ⟪x 5 - x 6, x 1 - x 6⟫) := by
    have c1 : ⟪x 5 - x 6, x 2 - x 3⟫ = ⟪x 6 - x 0, x 3 - x 2⟫ - ⟪x 5 - x 0, x 3 - x 2⟫ := by
      rw [e5, b0, inner_neg_right, inner_sub_left (x 5 - x 0) (x 6 - x 0)]; ring
    have c2 : ⟪x 5 - x 6, x 2 - x 1⟫ = ⟪x 5 - x 0, x 2 - x 1⟫ - ⟪x 6 - x 0, x 2 - x 1⟫ := by
      rw [e5, inner_sub_left (x 5 - x 0) (x 6 - x 0)]
    have c2' : ⟪x 5 - x 0, x 2 - x 1⟫ = ⟪x 2 - x 1, x 5 - x 0⟫ := real_inner_comm _ _
    rw [c1, c2]; simp only [one_mul]
    refine lex_nn2 _ _ _ ?_ ?_
    · rw [hNR]; linarith
    · linarith
  -- determinant rows
  have hb : 0 < ⟪x 2 - x 3, x 2 - x 3⟫ := by
    refine real_inner_self_pos.2 (sub_ne_zero.mpr ((Minimality.H24.SAT.inj_of_fac F).ne (by decide)))
  have hN6u : ⟪F.N 6, x 5 - x 3⟫ = 0 := by rw [nvv' F, f65, f63]; ring
  have hN6b : ⟪F.N 6, x 2 - x 3⟫ = 0 := by rw [nvv' F, f62, f63]; ring
  have hN7b : ⟪F.N 7, x 2 - x 3⟫ = 0 := by
    rw [nvv' F, F.zero 7 2 (by decide), F.zero 7 3 (by decide)]; ring
  have hN7u : ⟪F.N 7, x 5 - x 3⟫ ≠ 0 := by
    rw [nvv' F, F.zero 7 3 (by decide)]
    have := F.neg 7 5 (by decide); linarith
  have hG := gamma_pos (x 5 - x 3) (x 2 - x 3) (F.N 7) hN7b hN7u hb
  set σ : ℝ := -Minimality.det3 (F.N 6) (x 5 - x 3) (x 2 - x 3) with hσ
  have hdet : ∀ E : ℝ³, Minimality.det3 (F.N 6) (x 5 - x 3) (x 2 - x 3) * Minimality.det3 E (x 5 - x 3) (x 2 - x 3) =
      ⟪F.N 6, E⟫ * (⟪x 5 - x 3, x 5 - x 3⟫ * ⟪x 2 - x 3, x 2 - x 3⟫ - ⟪x 5 - x 3, x 2 - x 3⟫ * ⟪x 5 - x 3, x 2 - x 3⟫) :=
    fun E => det_row E _ _ _ hN6u hN6b
  have rowdet : ∀ (E : ℝ³) (s0 : ℝ), 0 < s0 * (-⟪F.N 6, E⟫) →
      0 < σ * s0 * Minimality.det3 E (x 5 - x 3) (x 2 - x 3) := fun E s0 hs =>
    det_pos _ _ _ _ s0 hG (hdet E) hs
  have n10 : ⟪F.N 6, x 1 - x 0⟫ < 0 := by rw [nvv' F]; linarith
  have n61 : ⟪F.N 6, x 6 - x 1⟫ < 0 := by rw [nvv' F]; linarith
  have n05 : ⟪F.N 6, x 0 - x 5⟫ < 0 := by rw [nvv' F, f65]; linarith
  have n36 : 0 < ⟪F.N 6, x 3 - x 6⟫ := by rw [nvv' F, f63]; linarith
  refine Gen.splitAny_of_lex3 F (by norm_num) c01635 c01635_inj pat01635 cyc01635_ok
    (x 2 - x 3) (x 2 - x 1) (x 1 - x 6) (facets01635 F hq hp hr) 3 2 (by decide) (by decide) σ ?_
  intro i hi j hj hjc
  rcases rows01635 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact row_mk _ _ _ _ σ 1 dep0 (rowdet (x 1 - x 0) 1 (by linarith))
  · exact row_mk _ _ _ _ σ 1 dep1 (rowdet (x 1 - x 0) 1 (by linarith))
  · exact row_mk _ _ _ _ σ 1 dep1 (rowdet (x 6 - x 1) 1 (by linarith))
  · exact row_mk _ _ _ _ σ (-1) dep3 (rowdet (x 3 - x 6) (-1) (by linarith))
  · exact row_mk _ _ _ _ σ 1 dep5 (rowdet (x 0 - x 5) 1 (by linarith))
  · exact row_mk _ _ _ _ σ 1 dep0 (rowdet (x 0 - x 5) 1 (by linarith))


theorem splitAny_q1_pltLeft (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : PltLeft x F s t) (hq : Yf x 3 1 = 1) :
    Gen.SplitAny F := splitAny_q1 F h.1 h.2.1 hq

/-! ## the double tie: scalar identities -/

/-- `S1`: `(1-a)(1-q) - p b >= 0` from the facet-6 equations (`E3`, `E4`), `kappa >= 0`. -/
theorem dt_S1 (m l k a b c p q r : ℝ) (hm : 0 < m) (hl : 0 < l) (hk : 0 ≤ k) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < p) (hr : 0 < r)
    (E3 : m * (1 - q) = p * l + r * k) (E4 : l * (1 - a) = b * m + c * k) :
    0 ≤ (1 - a) * (1 - q) - p * b := by
  have key : l * m * ((1 - a) * (1 - q) - p * b) = k * (b * m * r + c * p * l + c * r * k) := by
    linear_combination (m * (1 - q)) * E4 + (b * m + c * k) * E3
  have h2 : 0 ≤ k * (b * m * r + c * p * l + c * r * k) := by positivity
  rw [← key] at h2
  have hlm : 0 < l * m := mul_pos hl hm
  by_contra hneg
  push Not at hneg
  linarith only [mul_neg_of_pos_of_neg hlm hneg, h2, hlm, hneg]

/-- `S2`: `p b + q (1-a) - b > 0` from the facet-6 and facet-4 equations. -/
theorem dt_S2 (m l k mu be a b c p q r : ℝ) (hm : 0 < m) (hlm : l < m) (hk : 0 ≤ k) (hmu : 0 < mu)
    (hbe : be < 0) (ha : a < 1)
    (E3 : m * (1 - q) = p * l + r * k) (E4 : l * (1 - a) = b * m + c * k)
    (E4b : mu * (1 - a - c) = b * be) (F3 : (p + r - 1) * mu + q * be < 0) :
    0 < p * b + q * (1 - a) - b := by
  have key : (m * mu - be * k) * (p * b + q * (1 - a) - b) =
      (1 - a) * ((m - l) * mu - k * ((p + r - 1) * mu + q * be)) := by
    linear_combination (mu * (1 - p)) * E4 + (k * (p - 1)) * E4b - (mu * (1 - a)) * E3
  have h1 : 0 < m * mu - be * k := by linarith only [mul_pos hm hmu, mul_nonneg hk (neg_nonneg.2 hbe.le), hm, hmu, hk, hbe]
  have h2 : 0 < (1 - a) * ((m - l) * mu - k * ((p + r - 1) * mu + q * be)) := by
    apply mul_pos (by linarith)
    linarith only [mul_pos (sub_pos.2 hlm) hmu, mul_nonneg hk (neg_nonneg.2 F3.le), hlm, hmu, hk,
      F3]
  rw [← key] at h2
  exact pos_of_mul_pos_right h2 h1.le

/-- heights above the base edge `1 6` at a frame view -/
theorem hgt (e0 e1 e2 w0 w1 w2 : ℝ) :
    Minimality.det3 (e0 • (x 0 - x 1) + e1 • (x 2 - x 1) + e2 • (x 6 - x 1)) (x 1 - x 6)
      (capView x w0 w1 w2) = (e0 * w1 - e1 * w0) * Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
  have h := Minimality.det3_comb (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) e0 e1 e2 0 0 (-1) w0 w1 w2
  have hd : x 1 - x 6 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by
    module
  rw [hd]; unfold capView; rw [h]
  simp only [Minimality.det3_expand, vol3]
  ring

private theorem det3_sub_l (a b c d : ℝ³) : Minimality.det3 (a - b) c d = Minimality.det3 a c d - Minimality.det3 b c d := by
  simp only [Minimality.det3_expand, PiLp.sub_apply]; ring

theorem row_mk3 (b d1 d2 u : ℝ³) (σ s : ℝ) {dep E : ℝ³}
    (h1 : LexPos3 (s * ⟪dep, b⟫) (s * ⟪dep, d1⟫) (s * ⟪dep, d2⟫))
    (h2 : LexPos3 (σ * s * Minimality.det3 E u b) (σ * s * Minimality.det3 E u d1)
        (σ * s * Minimality.det3 E u d2)) :
    ∃ s' : ℝ, LexPos3 (s' * ⟪dep, b⟫) (s' * ⟪dep, d1⟫) (s' * ⟪dep, d2⟫) ∧
      LexPos3 (σ * s' * Minimality.det3 E u b) (σ * s' * Minimality.det3 E u d1)
        (σ * s' * Minimality.det3 E u d2) := ⟨s, h1, h2⟩

/-! ## the rim `1 2 3 4 6`, base edge `61`, corner `2`, pattern (5, 7, 8 up) -/

def pat12346 : Fin 9 → Bool := fun t => decide (t = 5 ∨ t = 7 ∨ t = 8)

theorem cyc12346_ok : S0xCycOK s0x_S24 c12346 pat12346 := by
  unfold S0xCycOK; decide

theorem rows12346 : ∀ i j : ZMod 5, i ≠ 4 → (j = i ∨ j = i + 1) → j ≠ 1 →
    (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) := by
  have h : ∀ i j : Fin 5, i ≠ 4 → (j = i ∨ j = i + 1) → j ≠ 1 →
    (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) := by decide
  exact h

set_option maxHeartbeats 1600000 in
/-- **The t = 1 double tie, conditional on the two depth rows** `B.M > 0`, `R.M > 0`
(`B = x2 - x1`, `R = x3 - x2`, `M = x4 - x0`): split on rim `12346`, view `M` tilted by `-A`. -/
theorem splitAny_dt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (ht : t = 1)
    (h8 : DoubleTie8 x) (ha : Yf x 4 0 < 1) (hq : Yf x 3 1 < 1)
    (hK0 : 0 ≤ Kc F) (hKL : Kc F < Lc F)
    (hBM : 0 < ⟪x 2 - x 1, x 4 - x 0⟫) (hRM : 0 < ⟪x 3 - x 2, x 4 - x 0⟫) : Gen.SplitAny F := by
  have hCR := h38_dom hF
  have hs := h38_hs hF
  have hl : 0 < omega4 x := (Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR).2.1
  have hw : 0 < omega3 x := w_pos hCR
  obtain ⟨ha0, hb4, hc4⟩ := yf_pos' F 4 (by decide)
  obtain ⟨hp3, hq3, hr3⟩ := yf_pos' F 3 (by decide)
  have hu : x 3 - x 5 = s • (x 4 - x 0) := by
    have := h38_hx3 hF
    rw [ht, one_smul] at this
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, this]; abel
  have cancel : ∀ y : ℝ³, ⟪y, x 3 - x 5⟫ = 0 → ⟪y, x 4 - x 0⟫ = 0 := by
    intro y hy
    rw [hu, real_inner_smul_right] at hy
    rcases mul_eq_zero.1 hy with h | h
    · exact absurd h hs.ne'
    · exact h
  have hvM : ⟪x 3 - x 4, x 4 - x 0⟫ = 0 := cancel _ h8.2
  have hDM : ⟪x 4 - x 6, x 4 - x 0⟫ = 0 := cancel _ h8.1
  have hN6M : ⟪F.N 6, x 4 - x 0⟫ = 0 := cancel _ (by
    rw [nvv' F, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring)
  have f64 : F.f 6 (x 4) = F.f 6 (x 0) := by have := hN6M; rw [nvv' F] at this; linarith
  -- facet values
  have f61 : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
  have f60 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have f62 : F.f 6 (x 2) = 0 := F.zero 6 2 (by decide)
  have f63 : F.f 6 (x 3) = 0 := F.zero 6 3 (by decide)
  have hden : 0 < -F.f 6 (x 1) := by linarith
  have hκ : 0 ≤ F.f 6 (x 6) - F.f 6 (x 1) := by
    have := (le_div_iff₀ hden).1 hK0; linarith
  have hκℓ : F.f 6 (x 6) - F.f 6 (x 1) < F.f 6 (x 0) - F.f 6 (x 1) := by
    have h1 := mul_lt_mul_of_pos_right hKL hden
    unfold Kc Lc at h1
    rwa [div_mul_cancel₀ _ hden.ne', div_mul_cancel₀ _ hden.ne'] at h1
  have e63 := f_expand F 6 3
  have e64 := f_expand F 6 4
  rw [f63, f62] at e63
  rw [f64, f62] at e64
  have E3 : (-F.f 6 (x 1)) * (1 - Yf x 3 1) = Yf x 3 0 * (F.f 6 (x 0) - F.f 6 (x 1)) +
      Yf x 3 2 * (F.f 6 (x 6) - F.f 6 (x 1)) := by linear_combination e63
  have E4 : (F.f 6 (x 0) - F.f 6 (x 1)) * (1 - Yf x 4 0) = Yf x 4 1 * (-F.f 6 (x 1)) +
      Yf x 4 2 * (F.f 6 (x 6) - F.f 6 (x 1)) := by
    linear_combination e64
  -- facet 4
  have f41 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have hbe : F.f 4 (x 2) - F.f 4 (x 1) < 0 := by
    have := n4B_neg F hl; rwa [nvv' F] at this
  have e44 := f_expand F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e44
  have e43 := f_expand F 4 3
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e43
  have E4b : (-F.f 4 (x 1)) * (1 - Yf x 4 0 - Yf x 4 2) = Yf x 4 1 * (F.f 4 (x 2) - F.f 4 (x 1)) := by
    linear_combination e44
  have F3 : (Yf x 3 0 + Yf x 3 2 - 1) * (-F.f 4 (x 1)) + Yf x 3 1 * (F.f 4 (x 2) - F.f 4 (x 1)) < 0 := by
    linarith only [F.neg 4 3 (by decide), e43]
  have hℓ : 0 < F.f 6 (x 0) - F.f 6 (x 1) := by linarith
  have S1 := dt_S1 _ _ _ _ _ _ _ _ _ hden hℓ hκ hb4 hc4 hp3 hr3 E3 E4
  have S2 := dt_S2 _ _ _ _ _ _ _ _ _ _ _ hden (by linarith) hκ (by linarith) hbe ha E3 E4 E4b F3
  -- the frame
  have hΔ : Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := Minimality.T24.FacetCap.frameJ_ne F
  set Δ := Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) with hΔdef
  have hΔ2 : 0 < Δ * Δ := mul_self_pos.2 hΔ
  have hM : x 4 - x 0 = capView x (Yf x 4 0 - 1) (Yf x 4 1) (Yf x 4 2) := by
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, hxY F 4]; unfold capView; module
  have hd1 : x 1 - x 0 = capView x (-1) 0 0 := by unfold capView; module
  have dM2 : Minimality.det3 (x 2 - x 1) (x 1 - x 6) (x 4 - x 0) = (1 - Yf x 4 0) * Δ := by
    rw [hM, show x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) by module, hgt]
    ring
  have dM3 : Minimality.det3 (x 3 - x 1) (x 1 - x 6) (x 4 - x 0) =
      (Yf x 3 0 * Yf x 4 1 - Yf x 3 1 * (Yf x 4 0 - 1)) * Δ := by
    rw [hM, hxY F 3, hgt]
  have dM4 : Minimality.det3 (x 4 - x 1) (x 1 - x 6) (x 4 - x 0) = Yf x 4 1 * Δ := by
    rw [hM, hxY F 4, hgt]; ring
  have dM6 : Minimality.det3 (x 6 - x 1) (x 1 - x 6) (x 4 - x 0) = 0 := by
    rw [hM, show x 6 - x 1 = (0:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (1:ℝ) • (x 6 - x 1) by module, hgt]
    ring
  have dN2 : Minimality.det3 (x 2 - x 1) (x 1 - x 6) (x 1 - x 0) = Δ := by
    rw [hd1, show x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) by module, hgt]
    ring
  have dN3 : Minimality.det3 (x 3 - x 1) (x 1 - x 6) (x 1 - x 0) = Yf x 3 1 * Δ := by
    rw [hd1, hxY F 3, hgt]; ring
  -- edges
  have ed1 : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
  have ed2 : x 4 - x 3 = (x 4 - x 1) - (x 3 - x 1) := by abel
  have ed3 : x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) := by abel
  -- facets
  have hfac : ∀ t : Fin 9, LexPos3 (if pat12346 t then ⟪F.N t, x 4 - x 0⟫ else -⟪F.N t, x 4 - x 0⟫)
      (if pat12346 t then ⟪F.N t, x 1 - x 0⟫ else -⟪F.N t, x 1 - x 0⟫)
      (if pat12346 t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫) := by
    intro t
    have z := fun (t : Fin 9) (i : Fin 7) (h : i ∈ s0x_S24 t) => F.zero t i h
    have n := fun (t : Fin 9) (i : Fin 7) (h : i ∉ s0x_S24 t) => F.neg t i h
    fin_cases t
    · have hneg := n 0 4 (by decide); have hzero := z 0 0 (by decide)
      refine Or.inl ?_; simp [pat12346, nvv' F]; linarith only [hneg, hzero]
    · have hneg := n 1 4 (by decide); have hzero := z 1 0 (by decide)
      refine Or.inl ?_; simp [pat12346, nvv' F]; linarith only [hneg, hzero]
    · have hneg := n 2 4 (by decide); have hzero := z 2 0 (by decide)
      refine Or.inl ?_; simp [pat12346, nvv' F]; linarith only [hneg, hzero]
    · have hneg := n 3 1 (by decide)
      have hzero0 := z 3 0 (by decide)
      have hzero4 := z 3 4 (by decide)
      refine Or.inr ⟨?_, Or.inl ?_⟩
      · simp [pat12346, nvv' F, hzero0, hzero4]
      · simp [pat12346, nvv' F, hzero0, hneg]
    · have hneg := n 4 1 (by decide)
      have hzero0 := z 4 0 (by decide)
      have hzero4 := z 4 4 (by decide)
      refine Or.inr ⟨?_, Or.inl ?_⟩
      · simp [pat12346, nvv' F, hzero0, hzero4]
      · simp [pat12346, nvv' F, hzero0, hneg]
    · have e := f_expand F 5 4
      rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
      have := F.neg 5 0 (by decide)
      refine Or.inl ?_; simp [pat12346, nvv' F]
      linarith only [e, mul_pos (sub_pos.2 ha) (neg_pos.2 this)]
    · have := n 6 1 (by decide)
      refine Or.inr ⟨?_, Or.inl ?_⟩
      · simp [pat12346]; exact hN6M
      · simp [pat12346, nvv' F]; linarith
    · have e := f_expand F 7 4
      rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e
      have c7 := cA7_eq F
      rw [c7] at e
      have h1 := F.neg 7 1 (by decide)
      refine Or.inl ?_; simp [pat12346, nvv' F]
      linarith only [e, c7, mul_pos (neg_pos.2 h1) (mul_pos (sub_pos.2 ha) hw), mul_pos (neg_pos.2 h1) hb4,
        mul_pos (neg_pos.2 h1) hc4]
    · have := n 8 0 (by decide); have := z 8 4 (by decide)
      refine Or.inl ?_; simp [pat12346, nvv' F]; linarith
  -- depth rows
  have dv3 : 0 < ⟪x 3 - x 2, x 4 - x 0⟫ := hRM
  have dv4 : 0 < ⟪x 4 - x 2, x 4 - x 0⟫ := by
    rw [show x 4 - x 2 = (x 3 - x 2) - (x 3 - x 4) by abel, inner_sub_left (x 3 - x 2) (x 3 - x 4), hvM, sub_zero]
    exact dv3
  have dv6 : 0 < ⟪x 6 - x 2, x 4 - x 0⟫ := by
    rw [show x 6 - x 2 = (x 4 - x 2) - (x 4 - x 6) by abel, inner_sub_left (x 4 - x 2) (x 4 - x 6), hDM]
    linarith
  have dv1 : -1 * ⟪x 1 - x 2, x 4 - x 0⟫ > 0 := by
    rw [show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_left]; linarith
  have hbase : x (c12346 (4 + 1)) - x (c12346 4) = x 1 - x 6 := rfl
  set σ : ℝ := -Δ with hσ
  refine Gen.splitAny_of_lex3 F (by norm_num) c12346 c12346_inj pat12346 cyc12346_ok
    (x 4 - x 0) (x 1 - x 0) (0 : ℝ³) hfac 4 1 (by decide) (by decide) σ ?_
  intro i hi j hj hjc
  rcases rows12346 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · refine row_mk3 _ _ _ _ σ (-1) (dep := x 1 - x 2) (E := x 2 - x 1) (Or.inl dv1) (Or.inl ?_)
    rw [hbase, dM2, hσ]; convert mul_pos (sub_pos.2 ha) hΔ2 using 1; ring
  · refine row_mk3 _ _ _ _ σ 1 (dep := x 3 - x 2) (E := x 3 - x 2) (Or.inl (by simpa only [one_mul] using dv3)) ?_
    refine lex_nn2 _ _ _ ?_ ?_
    · rw [hbase, ed1, det3_sub_l, dM3, dM2, hσ]; convert mul_nonneg S1 hΔ2.le using 1; ring
    · rw [hbase, ed1, det3_sub_l, dN3, dN2, hσ]; convert mul_pos (sub_pos.2 hq) hΔ2 using 1; ring
  · refine row_mk3 _ _ _ _ σ 1 (dep := x 3 - x 2) (E := x 4 - x 3) (Or.inl (by simpa only [one_mul] using dv3)) (Or.inl ?_)
    rw [hbase, ed2, det3_sub_l, dM4, dM3, hσ]; convert mul_pos S2 hΔ2 using 1; ring
  · refine row_mk3 _ _ _ _ σ 1 (dep := x 4 - x 2) (E := x 4 - x 3) (Or.inl (by simpa only [one_mul] using dv4)) (Or.inl ?_)
    rw [hbase, ed2, det3_sub_l, dM4, dM3, hσ]; convert mul_pos S2 hΔ2 using 1; ring
  · refine row_mk3 _ _ _ _ σ 1 (dep := x 4 - x 2) (E := x 6 - x 4) (Or.inl (by simpa only [one_mul] using dv4)) (Or.inl ?_)
    rw [hbase, ed3, det3_sub_l, dM6, dM4, hσ]; convert mul_pos hb4 hΔ2 using 1; ring
  · refine row_mk3 _ _ _ _ σ 1 (dep := x 6 - x 2) (E := x 6 - x 4) (Or.inl (by simpa only [one_mul] using dv6)) (Or.inl ?_)
    rw [hbase, ed3, det3_sub_l, dM6, dM4, hσ]; convert mul_pos hb4 hΔ2 using 1; ring


/-! ## discharging the two depth rows -/

/-- two vectors `M`, `N` orthogonal to an independent pair `D, v` are parallel. -/
theorem par_lemma (M N D v : ℝ³) (hMD : ⟪M, D⟫ = 0) (hMv : ⟪M, v⟫ = 0) (hND : ⟪N, D⟫ = 0)
    (hNv : ⟪N, v⟫ = 0) (hG : 0 < ⟪D, D⟫ * ⟪v, v⟫ - ⟪D, v⟫ * ⟪D, v⟫) (hM : 0 < ⟪M, M⟫) (y : ℝ³) :
    ⟪N, y⟫ * ⟪M, M⟫ = ⟪N, M⟫ * ⟪M, y⟫ := by
  set Q : ℝ³ := ⟪M, M⟫ • N - ⟪N, M⟫ • M with hQ
  have hQD : ⟪Q, D⟫ = 0 := by
    rw [hQ, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hND, hMD]; ring
  have hQv : ⟪Q, v⟫ = 0 := by
    rw [hQ, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hNv, hMv]; ring
  have hMQ : ⟪M, Q⟫ = 0 := by
    rw [hQ, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm M N]; ring
  have A := det_row M D v M hMD hMv
  have B := det_row Q D v M hMD hMv
  have C := det_row Q D v Q hQD hQv
  have hd : Minimality.det3 M D v ≠ 0 := by
    intro h0; rw [h0] at A; linarith only [mul_pos hM hG, A, hM, hG]
  rw [hMQ, zero_mul] at B
  have hQ0 : Minimality.det3 Q D v = 0 := by
    rcases mul_eq_zero.1 B with h | h
    · exact absurd h hd
    · exact h
  rw [hQ0, zero_mul] at C
  have hQQ : ⟪Q, Q⟫ = 0 := by
    rcases mul_eq_zero.1 C.symm with h | h
    · exact h
    · linarith
  have hQz : Q = 0 := inner_self_eq_zero.1 hQQ
  have : ⟪Q, y⟫ = 0 := by rw [hQz, inner_zero_left]
  rw [hQ, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at this
  linarith

theorem dt_final (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : PltLeft x F s t) (ht : t = 1)
    (h8 : DoubleTie8 x) : False := by
  have hF := h.1
  have hO := h.2.1
  have hCR := h38_dom hF
  have hs := h38_hs hF
  have inj := Minimality.H24.SAT.inj_of_fac F
  have pos : ∀ a b : Fin 7, a ≠ b → 0 < ⟪x a - x b, x a - x b⟫ := fun a b hab =>
    real_inner_self_pos.2 (sub_ne_zero.mpr (inj.ne hab))
  rcases (h38_hq hF).lt_or_eq with hq | hq
  · -- q < 1
    have hu : x 3 - x 5 = s • (x 4 - x 0) := by
      have := h38_hx3 hF
      rw [ht, one_smul] at this
      rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, this]; abel
    have cancel : ∀ y : ℝ³, ⟪y, x 3 - x 5⟫ = 0 → ⟪y, x 4 - x 0⟫ = 0 := by
      intro y hy
      rw [hu, real_inner_smul_right] at hy
      rcases mul_eq_zero.1 hy with h | h
      · exact absurd h hs.ne'
      · exact h
    have hvM : ⟪x 4 - x 0, x 3 - x 4⟫ = 0 := by rw [real_inner_comm]; exact cancel _ h8.2
    have hDM : ⟪x 4 - x 0, x 4 - x 6⟫ = 0 := by rw [real_inner_comm]; exact cancel _ h8.1
    have hMM := pos 4 0 (by decide)
    -- N8 parallel to M
    have hG8 : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ * ⟪x 3 - x 4, x 3 - x 4⟫ - ⟪x 4 - x 6, x 3 - x 4⟫ * ⟪x 4 - x 6, x 3 - x 4⟫ := by
      refine gamma_pos (x 4 - x 6) (x 3 - x 4) (F.N 3) ?_ ?_ (pos 3 4 (by decide))
      · rw [nvv' F, F.zero 3 3 (by decide), F.zero 3 4 (by decide)]; ring
      · rw [nvv' F, F.zero 3 4 (by decide)]
        have := F.neg 3 6 (by decide); linarith
    have hN8D : ⟪F.N 8, x 4 - x 6⟫ = 0 := by
      rw [nvv' F, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring
    have hN8v : ⟪F.N 8, x 3 - x 4⟫ = 0 := by
      rw [nvv' F, F.zero 8 3 (by decide), F.zero 8 4 (by decide)]; ring
    have par8 := par_lemma (x 4 - x 0) (F.N 8) (x 4 - x 6) (x 3 - x 4) hDM hvM hN8D hN8v hG8 hMM
    have f80 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
    have f82 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
    have hRM : 0 < ⟪x 3 - x 2, x 4 - x 0⟫ := by
      have e := par8 (x 3 - x 2)
      rw [nvv' F, nvv' F, F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at e
      have e' : ⟪x 4 - x 0, x 3 - x 2⟫ * (-F.f 8 (x 0)) = (-F.f 8 (x 2)) * ⟪x 4 - x 0, x 4 - x 0⟫ := by
        linear_combination (-1 : ℝ) * e
      have h1 : 0 < ⟪x 4 - x 0, x 3 - x 2⟫ * (-F.f 8 (x 0)) := by
        rw [e']; exact mul_pos (neg_pos.2 f82) hMM
      rw [real_inner_comm]
      exact (mul_pos_iff_of_pos_right (neg_pos.2 f80)).1 h1
    -- B.M > 0 and the K data
    have hBM_of : 0 < ⟪x 2 - x 1, x 3 - x 5⟫ → 0 < ⟪x 2 - x 1, x 4 - x 0⟫ := by
      intro hB
      rw [hu, real_inner_smul_right] at hB
      exact pos_of_mul_pos_right hB hs.le
    have ha := h.2.2.2.2.1
    rcases high38_reduce_h38 hF hO with hm | hT | hQ
    · exact A48b.noSplit_of_dom F hCR
        (splitAny_dt F hF ht h8 ha hm.1 hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.1
          (hBM_of hm.2.2.2.2.2.2.2.2.2.1) hRM)
    · have hBM : 0 < ⟪x 2 - x 1, x 4 - x 0⟫ := by
        rcases hT.2.2.2.2.2.2.2.2.2.2.2 ht with ⟨hMN, hMB⟩ | ⟨-, hB⟩
        · exfalso
          -- M orthogonal to the triangle 0 2 5, so N2 is parallel to M; contradicts crown row h2
          have hG2 : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ -
              ⟪x 2 - x 0, x 5 - x 0⟫ * ⟪x 2 - x 0, x 5 - x 0⟫ := by
            refine gamma_pos (x 2 - x 0) (x 5 - x 0) (F.N 3) ?_ ?_ (pos 5 0 (by decide))
            · rw [nvv' F, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
            · rw [nvv' F, F.zero 3 0 (by decide)]
              have := F.neg 3 2 (by decide); linarith
          have hN2a : ⟪F.N 2, x 2 - x 0⟫ = 0 := by
            rw [nvv' F, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
          have hN2b : ⟪F.N 2, x 5 - x 0⟫ = 0 := by
            rw [nvv' F, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
          have par2 := par_lemma (x 4 - x 0) (F.N 2) (x 2 - x 0) (x 5 - x 0) hMB hMN hN2a hN2b hG2 hMM
            (x 6 - x 3)
          have hz : ⟪x 4 - x 0, x 6 - x 3⟫ = 0 := by
            rw [show x 6 - x 3 = -(x 4 - x 6) - (x 3 - x 4) by abel, inner_sub_right, inner_neg_right,
              hDM, hvM]; ring
          rw [hz, mul_zero] at par2
          have h2 := hF.h2
          linarith only [mul_pos h2 hMM, par2, h2, hMM]
        · exact hBM_of hB
      exact A48b.noSplit_of_dom F hCR
        (splitAny_dt F hF ht h8 ha hT.1 hT.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.1 hBM hRM)
    · exact absurd hQ.1 hq.ne
  · exact A48b.noSplit_of_dom F hCR (splitAny_q1 F hF hO hq)

theorem resDoubleTie : A49.ResDoubleTie := fun _ F _ _ h ht h8 => dt_final F h ht h8

end Minimality.A50
