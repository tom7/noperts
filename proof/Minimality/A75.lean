module

public import Minimality.A72
public import Minimality.A57

@[expose] public section

set_option autoImplicit false

/-!
# A75: the N2 wall: delta > 0 splits; delta = 0 and chi > H splits or lex-closes (Astra A75 sec. 2)

Notation `E = x6 - x2`, `I = x0 - x2`, `V = Tie236.Vv x`, `T = det3 E I V`.
View `(V, -I, E)`; rim `2-3-6-4-0`, up facets `{0,1,4,5,7}`.
-/

namespace Minimality.A75

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70

variable {x : Fin 7 → ℝ³}

/-- The wall facts at `V`, `E = x6 - x2`, `I = x0 - x2` that the certificates use. -/
structure Wall (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop where
  n0 : 0 < ⟪F.N 0, Tie236.Vv x⟫
  n1 : 0 < ⟪F.N 1, Tie236.Vv x⟫
  n5 : 0 < ⟪F.N 5, Tie236.Vv x⟫
  n3 : ⟪F.N 3, Tie236.Vv x⟫ < 0
  n6 : ⟪F.N 6, Tie236.Vv x⟫ < 0
  n8 : ⟪F.N 8, Tie236.Vv x⟫ < 0
  n7V : ⟪F.N 7, Tie236.Vv x⟫ = 0
  n2V : ⟪F.N 2, Tie236.Vv x⟫ = 0
  n4V : 0 ≤ ⟪F.N 4, Tie236.Vv x⟫
  n2E : ⟪F.N 2, x 6 - x 2⟫ < 0
  n2I : ⟪F.N 2, x 0 - x 2⟫ = 0
  n7E : ⟪F.N 7, x 6 - x 2⟫ = 0
  n7I : ⟪F.N 7, x 0 - x 2⟫ < 0
  n4E : 0 < ⟪F.N 4, x 6 - x 2⟫
  n4I : ⟪F.N 4, x 0 - x 2⟫ = ⟪F.N 4, x 6 - x 2⟫
  n2w : ⟪F.N 2, x 4 - x 2⟫ < 0
  n7w : ⟪F.N 7, x 4 - x 2⟫ < 0
  n7w' : 0 < ⟪F.N 7, x 4 - x 0⟫
  n4w : ⟪F.N 4, x 4 - x 2⟫ = ⟪F.N 4, x 6 - x 2⟫
  hEV : ⟪x 6 - x 2, Tie236.Vv x⟫ = 0
  h3 : x 3 - x 2 = WallEdges.lam x • (x 6 - x 2) - Tie236.Vv x
  lam0 : 0 < WallEdges.lam x
  lam1 : WallEdges.lam x < 1
  z3 : ⟪x 3 - x 2, Tie236.Vv x⟫ < 0
  z4 : ⟪x 4 - x 2, Tie236.Vv x⟫ < 0
  hδ : 0 ≤ ⟪x 0 - x 2, Tie236.Vv x⟫
  chi0 : 0 < ⟪x 6 - x 2, x 0 - x 2⟫
  edge : 0 < ⟪F.N 4, Tie236.Vv x⟫ ∨ ⟪x 2, Tie236.Vv x⟫ = ⟪x 0, Tie236.Vv x⟫
  T_ne : det3 (x 6 - x 2) (x 0 - x 2) (Tie236.Vv x) ≠ 0

theorem wall_of {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : A54.N2Hyp x F s t) : Wall x F := by
  obtain ⟨hCR, hq, hr, -, h2, h4, hh, hc, hE⟩ := h
  have hO : OB1 x := hCR.1
  have hHR := Wire60.holeRows_of_qr hCR hq hr
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have hS := Wire60.sig6_V236_le F hO hHR hq' hr'
  have hB := HB.hB_of_core hCR hq hr
  have nO : ¬(⟪x 0, Tie236.Vv x⟫ < ⟪x 2, Tie236.Vv x⟫) := fun h => hh (Or.inl (ll_of_lt h))
  have hx := Minimality.H24.SAT.inj_of_fac F
  have e26 : ⟪x 2, Tie236.Vv x⟫ = ⟪x 6, Tie236.Vv x⟫ := footVec_tie (hx.ne (by decide))
  have hl0 := WallEdges.lam_pos F hO hHR hq'
  have hl1 := WallEdges.lam_lt_one F hO hHR hr'
  have hf := fun (t : Fin 9) (a b : Fin 7) => F.inner_sub t a b
  have z : ∀ t a, a ∈ s0x_S24 t → F.f t (x a) = 0 := fun t a ha => F.zero t a ha
  have h3 : x 3 - x 2 = WallEdges.lam x • (x 6 - x 2) - Tie236.Vv x := by
    have := footVec_eq (x 2) (x 6) (x 3)
    change Tie236.Vv x = _ at this
    rw [this]; unfold WallEdges.lam; module
  have hV3 : ⟪x 3 - x 2, Tie236.Vv x⟫ < 0 := by
    have := Tie236.z3_lt F hS
    rw [inner_sub_left]; linarith
  have hT : det3 (x 6 - x 2) (x 0 - x 2) (Tie236.Vv x) ≠ 0 := by
    have hX3 := A66.coord_eq F 3
    have hp := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
    have hm := WallEdges.mm_pos F hO hHR
    have hhh := WallEdges.hh_pos F hO hHR
    have hV : Tie236.Vv x = (-oblX0 x 3) • (x 0 - x 1) + (-WallEdges.mm x) • (x 2 - x 1) +
        (-WallEdges.hh x) • (x 6 - x 1) := by
      have e := footVec_eq (x 2) (x 6) (x 3)
      change Tie236.Vv x = _ at e
      rw [e]
      have e2 : x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) := by abel
      rw [e2, hX3]
      unfold WallEdges.mm WallEdges.hh WallEdges.lam
      module
    have hE : x 6 - x 2 = (0 : ℝ) • (x 0 - x 1) + (-1 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) := by module
    have hI : x 0 - x 2 = (1 : ℝ) • (x 0 - x 1) + (-1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
    rw [det3_cc hE hI hV]
    have hdd := det3_e026_ne F
    have : (0 * ((-1) * -WallEdges.hh x - -WallEdges.mm x * 0) - -1 * (1 * -WallEdges.hh x - -oblX0 x 3 * 0) +
        1 * (1 * -WallEdges.mm x - -oblX0 x 3 * -1)) = -(oblX0 x 3 + WallEdges.mm x + WallEdges.hh x) := by ring
    rw [this]
    exact mul_ne_zero (by linarith) hdd
  have i2 : ∀ a : Fin 7, ⟪F.N 2, x a - x 2⟫ = F.f 2 (x a) := fun a => by
    rw [hf, z 2 2 (by decide)]; ring
  have i7 : ∀ a : Fin 7, ⟪F.N 7, x a - x 2⟫ = F.f 7 (x a) := fun a => by
    rw [hf, z 7 2 (by decide)]; ring
  have i4 : ∀ a : Fin 7, ⟪F.N 4, x a - x 2⟫ = F.f 4 (x a) - F.f 4 (x 2) := fun a => hf 4 a 2
  refine ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2, Tie236.n7_V F, h2, h4,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hB.1, ?_, ?_, h3, hl0, hl1, hV3, ?_, ?_, hE.2.2.2.1, hE.1, hT⟩
  · rw [i2 6]; exact F.neg 2 6 (by decide)
  · rw [i2 0]; exact z 2 0 (by decide)
  · rw [i7 6]; exact z 7 6 (by decide)
  · rw [i7 0]; exact F.neg 7 0 (by decide)
  · rw [i4 6, z 4 6 (by decide)]; linarith [F.neg 4 2 (by decide)]
  · rw [i4 0, i4 6, z 4 0 (by decide), z 4 6 (by decide)]
  · rw [i2 4]; exact F.neg 2 4 (by decide)
  · rw [i7 4]; exact F.neg 7 4 (by decide)
  · rw [i4 4, i4 6, z 4 4 (by decide), z 4 6 (by decide)]
  · rw [inner_sub_left]; linarith
  · have := hE.2.1; rw [inner_sub_left]; linarith
  · rw [inner_sub_left]; linarith [not_lt.1 nO]

/-- Coordinates of `x4 - x2` in the basis `E, I, V` with their signs. -/
theorem wall_coords {F : S0xFac 9 s0x_S24 x} (W : Wall x F) :
    ∃ u v g : ℝ, x 4 - x 2 = u • (x 6 - x 2) + v • (x 0 - x 2) + g • Tie236.Vv x ∧ 0 < u ∧ 0 < v ∧ v < 1 ∧
      g < 0 ∧ (u + v - 1) * ⟪F.N 4, x 6 - x 2⟫ = -g * ⟪F.N 4, Tie236.Vv x⟫ := by
  have hT := W.T_ne
  have hc := det3_cramer (x 6 - x 2) (x 0 - x 2) (Tie236.Vv x) (x 4 - x 2)
  set T := det3 (x 6 - x 2) (x 0 - x 2) (Tie236.Vv x) with hTdef
  set w := x 4 - x 2 with hwdef
  refine ⟨det3 (x 0 - x 2) (Tie236.Vv x) w / T, -det3 (x 6 - x 2) (Tie236.Vv x) w / T,
    det3 (x 6 - x 2) (x 0 - x 2) w / T, ?_⟩
  have hw : w = (det3 (x 0 - x 2) (Tie236.Vv x) w / T) • (x 6 - x 2) +
      (-det3 (x 6 - x 2) (Tie236.Vv x) w / T) • (x 0 - x 2) +
      (det3 (x 6 - x 2) (x 0 - x 2) w / T) • Tie236.Vv x := by
    refine ((smul_right_injective ℝ³ hT).eq_iff).1 ?_
    show T • w = T • _
    simp only [smul_add, smul_smul]
    have e1 : T * (det3 (x 0 - x 2) (Tie236.Vv x) w / T) = det3 (x 0 - x 2) (Tie236.Vv x) w := by field_simp
    have e2 : T * (-det3 (x 6 - x 2) (Tie236.Vv x) w / T) = -det3 (x 6 - x 2) (Tie236.Vv x) w := by field_simp
    have e3 : T * (det3 (x 6 - x 2) (x 0 - x 2) w / T) = det3 (x 6 - x 2) (x 0 - x 2) w := by field_simp
    rw [e1, e2, e3, ← hc]
    simp only [neg_smul, sub_eq_add_neg]
  generalize det3 (x 0 - x 2) (Tie236.Vv x) w / T = u at hw
  generalize -det3 (x 6 - x 2) (Tie236.Vv x) w / T = v at hw
  generalize det3 (x 6 - x 2) (x 0 - x 2) w / T = g at hw
  have pr : ∀ y : ℝ³, ⟪y, w⟫ = u * ⟪y, x 6 - x 2⟫ + v * ⟪y, x 0 - x 2⟫ + g * ⟪y, Tie236.Vv x⟫ := by
    intro y
    conv_lhs => rw [hw]
    simp only [inner_add_right, real_inner_smul_right]
  have hQ : 0 < ⟪Tie236.Vv x, Tie236.Vv x⟫ := by
    apply real_inner_self_pos.2
    intro h0
    have := W.n3
    rw [h0, inner_zero_right] at this
    exact lt_irrefl _ this
  have a2 := pr (F.N 2)
  have a7 := pr (F.N 7)
  have a4 := pr (F.N 4)
  have aV := pr (Tie236.Vv x)
  have hzV : ⟪w, Tie236.Vv x⟫ = ⟪Tie236.Vv x, w⟫ := real_inner_comm _ _
  have n7wI : ⟪F.N 7, x 4 - x 0⟫ = ⟪F.N 7, w⟫ - ⟪F.N 7, x 0 - x 2⟫ := by
    rw [← inner_sub_right]; congr 1; rw [hwdef]; abel
  rw [W.n2I, W.n2V] at a2
  rw [W.n7E, W.n7V] at a7
  have hVE : ⟪Tie236.Vv x, x 6 - x 2⟫ = 0 := by rw [real_inner_comm]; exact W.hEV
  have hVI : ⟪Tie236.Vv x, x 0 - x 2⟫ = ⟪x 0 - x 2, Tie236.Vv x⟫ := real_inner_comm _ _
  rw [hVE, hVI] at aV
  have hu : 0 < u := by
    by_contra hn; push Not at hn; nlinarith only [W.n2w, W.n2E, a2, hn]
  have hv : 0 < v := by
    by_contra hn; push Not at hn; nlinarith only [W.n7w, W.n7I, a7, hn]
  have hv1 : v < 1 := by
    by_contra hn; push Not at hn; nlinarith only [W.n7w', W.n7I, a7, n7wI, hn]
  have hg : g < 0 := by
    by_contra hn; push Not at hn; linarith only [W.z4, W.hδ, mul_nonneg hv.le W.hδ, mul_nonneg hn hQ.le, hzV, aV, hv, hn, hQ]
  refine ⟨hw, hu, hv, hv1, hg, ?_⟩
  rw [W.n4I, W.n4w] at a4
  linarith only [a4]

/-! ## the facet rows at `(V, -I, E)` -/

def patW : Fin 9 → Bool := fun t => decide (t = 0 ∨ t = 1 ∨ t = 4 ∨ t = 5 ∨ t = 7)

private theorem facW {F : S0xFac 9 s0x_S24 x} (W : Wall x F) (h4 : 0 < ⟪F.N 4, Tie236.Vv x⟫) :
    ∀ t : Fin 9,
      LexPos3 (if patW t then ⟪F.N t, Tie236.Vv x⟫ else -⟪F.N t, Tie236.Vv x⟫)
        (if patW t then ⟪F.N t, -(x 0 - x 2)⟫ else -⟪F.N t, -(x 0 - x 2)⟫)
        (if patW t then ⟪F.N t, x 6 - x 2⟫ else -⟪F.N t, x 6 - x 2⟫) := by
  intro t
  have n7i : 0 < ⟪F.N 7, -(x 0 - x 2)⟫ := by rw [inner_neg_right]; linarith [W.n7I]
  have n2i : ⟪F.N 2, -(x 0 - x 2)⟫ = 0 := by rw [inner_neg_right, W.n2I]; ring
  have n2i' : ⟪F.N 2, x 2 - x 0⟫ = 0 := by rw [← neg_sub]; exact n2i
  have n7i' : 0 < ⟪F.N 7, x 2 - x 0⟫ := by rw [← neg_sub]; exact n7i
  fin_cases t
  · exact Or.inl (by simp [patW]; exact W.n0)
  · exact Or.inl (by simp [patW]; exact W.n1)
  · exact Or.inr ⟨by simp [patW]; exact W.n2V, Or.inr ⟨by simp [patW]; exact n2i', by simp [patW]; linarith [W.n2E]⟩⟩
  · exact Or.inl (by simp [patW]; exact W.n3)
  · exact Or.inl (by simp [patW]; exact h4)
  · exact Or.inl (by simp [patW]; exact W.n5)
  · exact Or.inl (by simp [patW]; exact W.n6)
  · exact Or.inr ⟨by simp [patW]; exact W.n7V, Or.inl (by simp [patW]; exact n7i')⟩
  · exact Or.inl (by simp [patW]; exact W.n8)

/-! ## the rim `2-3-6-4-0` and the two row assemblies -/

def rimW : ZMod 5 → Fin 7 := ![2, 3, 6, 4, 0]

private theorem rimW_inj : Function.Injective rimW := by decide
private theorem rimW_pat : S0xCycOK s0x_S24 rimW patW := by unfold S0xCycOK; decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
private theorem rowsA : ∀ i j : ZMod 5, i ≠ 3 → (j = i ∨ j = i + 1) → j ≠ 0 →
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
      (i = 4 ∧ j = 4) := by decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
private theorem rowsB : ∀ i j : ZMod 5, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 4 →
    (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨
      (i = 4 ∧ j = 0) := by decide

/-- A row: depth sign `s` of the endpoint `p - q`, and the determinant `det3 e bs` of the edge `e`. -/
def Row (b d1 d2 : ℝ³) (σ : ℝ) (p q e bs : ℝ³) : Prop :=
  ∃ s : ℝ, LexPos3 (s * ⟪p - q, b⟫) (s * ⟪p - q, d1⟫) (s * ⟪p - q, d2⟫) ∧
    LexPos3 (σ * s * det3 e bs b) (σ * s * det3 e bs d1) (σ * s * det3 e bs d2)

/-- Base edge `40`, corner `2` (Astra A75 2a). -/
private theorem asmA {F : S0xFac 9 s0x_S24 x} (b d1 d2 : ℝ³) (σ : ℝ)
    (hfac : ∀ t : Fin 9, LexPos3 (if patW t then ⟪F.N t, b⟫ else -⟪F.N t, b⟫)
      (if patW t then ⟪F.N t, d1⟫ else -⟪F.N t, d1⟫) (if patW t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫))
    (r01 : Row b d1 d2 σ (x 3) (x 2) (x 3 - x 2) (x 0 - x 4))
    (r11 : Row b d1 d2 σ (x 3) (x 2) (x 6 - x 3) (x 0 - x 4))
    (r12 : Row b d1 d2 σ (x 6) (x 2) (x 6 - x 3) (x 0 - x 4))
    (r22 : Row b d1 d2 σ (x 6) (x 2) (x 4 - x 6) (x 0 - x 4))
    (r23 : Row b d1 d2 σ (x 4) (x 2) (x 4 - x 6) (x 0 - x 4))
    (r44 : Row b d1 d2 σ (x 0) (x 2) (x 2 - x 0) (x 0 - x 4)) : Gen.SplitAny F := by
  refine Gen.splitAny_of_lex3 F (by norm_num) rimW rimW_inj patW rimW_pat b d1 d2 hfac 3 0
    (by decide) (by decide) σ ?_
  intro i hi j hj hjc
  rcases rowsA i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact r01
  · exact r11
  · exact r12
  · exact r22
  · exact r23
  · exact r44

/-- Base edge `23`, corner `0` (Astra A75 2b). -/
private theorem asmB {F : S0xFac 9 s0x_S24 x} (b d1 d2 : ℝ³) (σ : ℝ)
    (hfac : ∀ t : Fin 9, LexPos3 (if patW t then ⟪F.N t, b⟫ else -⟪F.N t, b⟫)
      (if patW t then ⟪F.N t, d1⟫ else -⟪F.N t, d1⟫) (if patW t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫))
    (r11 : Row b d1 d2 σ (x 3) (x 0) (x 6 - x 3) (x 3 - x 2))
    (r12 : Row b d1 d2 σ (x 6) (x 0) (x 6 - x 3) (x 3 - x 2))
    (r22 : Row b d1 d2 σ (x 6) (x 0) (x 4 - x 6) (x 3 - x 2))
    (r23 : Row b d1 d2 σ (x 4) (x 0) (x 4 - x 6) (x 3 - x 2))
    (r33 : Row b d1 d2 σ (x 4) (x 0) (x 0 - x 4) (x 3 - x 2))
    (r40 : Row b d1 d2 σ (x 2) (x 0) (x 2 - x 0) (x 3 - x 2)) : Gen.SplitAny F := by
  refine Gen.splitAny_of_lex3 F (by norm_num) rimW rimW_inj patW rimW_pat b d1 d2 hfac 0 4
    (by decide) (by decide) σ ?_
  intro i hi j hj hjc
  rcases rowsB i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact r11
  · exact r12
  · exact r22
  · exact r23
  · exact r33
  · exact r40

/-! ## edge coordinates -/

private theorem pp1 {T c : ℝ} (hT : T ≠ 0) (hc : 0 < c) : 0 < T * (c * T) := by
  nlinarith [mul_pos hc (mul_self_pos.2 hT)]

private theorem edgeEq {F : S0xFac 9 s0x_S24 x} (W : Wall x F) {u v g : ℝ}
    (hw : x 4 - x 2 = u • (x 6 - x 2) + v • (x 0 - x 2) + g • Tie236.Vv x) :
    x 3 - x 2 = WallEdges.lam x • (x 6 - x 2) + (0 : ℝ) • (x 0 - x 2) + (-1 : ℝ) • Tie236.Vv x ∧
    x 6 - x 3 = (1 - WallEdges.lam x) • (x 6 - x 2) + (0 : ℝ) • (x 0 - x 2) + (1 : ℝ) • Tie236.Vv x ∧
    x 4 - x 6 = (u - 1) • (x 6 - x 2) + v • (x 0 - x 2) + g • Tie236.Vv x ∧
    x 0 - x 4 = (-u) • (x 6 - x 2) + (1 - v) • (x 0 - x 2) + (-g) • Tie236.Vv x ∧
    x 2 - x 0 = (0 : ℝ) • (x 6 - x 2) + (-1 : ℝ) • (x 0 - x 2) + (0 : ℝ) • Tie236.Vv x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [W.h3]; module
  · have : x 6 - x 3 = (x 6 - x 2) - (x 3 - x 2) := by abel
    rw [this, W.h3]; module
  · have : x 4 - x 6 = (x 4 - x 2) - (x 6 - x 2) := by abel
    rw [this, hw]; module
  · have : x 0 - x 4 = (x 0 - x 2) - (x 4 - x 2) := by abel
    rw [this, hw]; module
  · have : x 2 - x 0 = -(x 0 - x 2) := by abel
    rw [this]; module

private theorem viewEq (x : Fin 7 → ℝ³) :
    Tie236.Vv x = (0 : ℝ) • (x 6 - x 2) + (0 : ℝ) • (x 0 - x 2) + (1 : ℝ) • Tie236.Vv x ∧
    -(x 0 - x 2) = (0 : ℝ) • (x 6 - x 2) + (-1 : ℝ) • (x 0 - x 2) + (0 : ℝ) • Tie236.Vv x := by
  constructor <;> module

/-! ## A75 2a -/

theorem wall_deltaPos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : A54.N2Hyp x F s t)
    (hd : ⟪x 2, Tie236.Vv x⟫ < ⟪x 0, Tie236.Vv x⟫) : Gen.SplitAny F := by
  have W := wall_of h
  obtain ⟨u, v, g, hw, hu, hv0, hv1, hg, hK⟩ := wall_coords W
  have hT := W.T_ne
  have n4p : 0 < ⟪F.N 4, Tie236.Vv x⟫ := by
    rcases W.edge with h | h
    · exact h
    · exact absurd h hd.ne
  have hδ : 0 < ⟪x 0 - x 2, Tie236.Vv x⟫ := by rw [inner_sub_left]; linarith
  have hK0 : 0 < u + v - 1 := by
    by_contra hn; push Not at hn
    linarith only [W.n4E, mul_pos (neg_pos.2 hg) n4p, mul_nonneg (neg_nonneg.2 hn) W.n4E.le, hK,
      hg, n4p, hn]
  obtain ⟨e23, e36, e46, e04, e20⟩ := edgeEq W hw
  obtain ⟨eV, eI⟩ := viewEq x
  have d1 : det3 (x 3 - x 2) (x 0 - x 4) (Tie236.Vv x) =
      (WallEdges.lam x * (1 - v)) * det3 (x 6 - x 2) (x 0 - x 2) (Tie236.Vv x) := by
    rw [det3_cc e23 e04 eV]; ring
  have d2 : det3 (x 6 - x 3) (x 0 - x 4) (Tie236.Vv x) =
      ((1 - WallEdges.lam x) * (1 - v)) * det3 (x 6 - x 2) (x 0 - x 2) (Tie236.Vv x) := by
    rw [det3_cc e36 e04 eV]; ring
  have d3 : det3 (x 4 - x 6) (x 0 - x 4) (Tie236.Vv x) =
      (u + v - 1) * det3 (x 6 - x 2) (x 0 - x 2) (Tie236.Vv x) := by
    rw [det3_cc e46 e04 eV]; ring
  have d4 : det3 (x 2 - x 0) (x 0 - x 4) (Tie236.Vv x) =
      (-u) * det3 (x 6 - x 2) (x 0 - x 2) (Tie236.Vv x) := by
    rw [det3_cc e20 e04 eV]; ring
  have l0 := W.lam0
  have l1 := W.lam1
  refine asmA (Tie236.Vv x) (-(x 0 - x 2)) (x 6 - x 2)
    (-det3 (x 6 - x 2) (x 0 - x 2) (Tie236.Vv x)) (facW W n4p) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨-1, Or.inl (by linarith [W.z3]), Or.inl ?_⟩
    rw [d1]; linarith only [pp1 hT (mul_pos l0 (sub_pos.2 hv1)), l0, hv1]
  · refine ⟨-1, Or.inl (by linarith [W.z3]), Or.inl ?_⟩
    rw [d2]; linarith only [pp1 hT (mul_pos (sub_pos.2 l1) (sub_pos.2 hv1)), l1, hv1]
  · refine ⟨-1, Or.inr ⟨by rw [W.hEV]; ring, Or.inl (by rw [inner_neg_right]; linarith only [W.chi0])⟩,
      Or.inl ?_⟩
    rw [d2]; linarith only [pp1 hT (mul_pos (sub_pos.2 l1) (sub_pos.2 hv1)), l1, hv1]
  · refine ⟨-1, Or.inr ⟨by rw [W.hEV]; ring, Or.inl (by rw [inner_neg_right]; linarith only [W.chi0])⟩,
      Or.inl ?_⟩
    rw [d3]; linarith only [pp1 hT hK0, hK0]
  · refine ⟨-1, Or.inl (by linarith [W.z4]), Or.inl ?_⟩
    rw [d3]; linarith only [pp1 hT hK0, hK0]
  · refine ⟨1, Or.inl (by linarith [hδ]), Or.inl ?_⟩
    rw [d4]; linarith only [pp1 hT hu, hu]

/-! ## A75 2b -/

private theorem wall_delta0_split {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : A54.N2Hyp x F s t)
    (hd : ⟪x 0, Tie236.Vv x⟫ = ⟪x 2, Tie236.Vv x⟫)
    (hχ : ⟪x 0 - x 2, x 0 - x 2⟫ < WallEdges.chi x) (n4p : 0 < ⟪F.N 4, Tie236.Vv x⟫) :
    Gen.SplitAny F := by
  have W := wall_of h
  obtain ⟨u, v, g, hw, hu, hv0, hv1, hg, hK⟩ := wall_coords W
  have hT := W.T_ne
  have hδ : ⟪x 0 - x 2, Tie236.Vv x⟫ = 0 := by rw [inner_sub_left]; linarith
  have hχ' : ⟪x 0 - x 2, x 0 - x 2⟫ < ⟪x 6 - x 2, x 0 - x 2⟫ := hχ
  have hH : 0 < ⟪x 0 - x 2, x 0 - x 2⟫ := by
    have hx := Minimality.H24.SAT.inj_of_fac F
    exact real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hK0 : 0 < u + v - 1 := by
    by_contra hn; push Not at hn
    linarith only [W.n4E, mul_pos (neg_pos.2 hg) n4p, mul_nonneg (neg_nonneg.2 hn) W.n4E.le, hK,
      hg, n4p, hn]
  obtain ⟨e23, e36, e46, e04, e20⟩ := edgeEq W hw
  obtain ⟨eV, eI⟩ := viewEq x
  have f1 : det3 (x 6 - x 3) (x 3 - x 2) (Tie236.Vv x) = 0 * det3 (x 6 - x 2) (x 0 - x 2) (Tie236.Vv x) := by
    rw [det3_cc e36 e23 eV]; ring
  have f1' : det3 (x 6 - x 3) (x 3 - x 2) (-(x 0 - x 2)) = (-1) * det3 (x 6 - x 2) (x 0 - x 2) (Tie236.Vv x) := by
    rw [det3_cc e36 e23 eI]; ring
  have f2 : det3 (x 4 - x 6) (x 3 - x 2) (Tie236.Vv x) =
      (-(WallEdges.lam x * v)) * det3 (x 6 - x 2) (x 0 - x 2) (Tie236.Vv x) := by
    rw [det3_cc e46 e23 eV]; ring
  have f3 : det3 (x 0 - x 4) (x 3 - x 2) (Tie236.Vv x) =
      (-(WallEdges.lam x * (1 - v))) * det3 (x 6 - x 2) (x 0 - x 2) (Tie236.Vv x) := by
    rw [det3_cc e04 e23 eV]; ring
  have f4 : det3 (x 2 - x 0) (x 3 - x 2) (Tie236.Vv x) =
      WallEdges.lam x * det3 (x 6 - x 2) (x 0 - x 2) (Tie236.Vv x) := by
    rw [det3_cc e20 e23 eV]; ring
  -- depths relative to `x0`
  have s3 : ⟪x 3 - x 0, Tie236.Vv x⟫ < 0 := by
    have : x 3 - x 0 = (x 3 - x 2) - (x 0 - x 2) := by abel
    rw [this, inner_sub_left]; linarith [W.z3]
  have s4 : ⟪x 4 - x 0, Tie236.Vv x⟫ < 0 := by
    have : x 4 - x 0 = (x 4 - x 2) - (x 0 - x 2) := by abel
    rw [this, inner_sub_left]; linarith [W.z4]
  have s6 : ⟪x 6 - x 0, Tie236.Vv x⟫ = 0 := by
    have : x 6 - x 0 = (x 6 - x 2) - (x 0 - x 2) := by abel
    rw [this, inner_sub_left]; linarith [W.hEV]
  have s6' : 0 < -1 * ⟪x 6 - x 0, -(x 0 - x 2)⟫ := by
    have : x 6 - x 0 = (x 6 - x 2) - (x 0 - x 2) := by abel
    rw [this, inner_neg_right, inner_sub_left]; linarith
  have s2 : ⟪x 2 - x 0, Tie236.Vv x⟫ = 0 := by
    have : x 2 - x 0 = -(x 0 - x 2) := by abel
    rw [this, inner_neg_left, hδ]; ring
  have s2' : 0 < 1 * ⟪x 2 - x 0, -(x 0 - x 2)⟫ := by
    have : x 2 - x 0 = -(x 0 - x 2) := by abel
    rw [this, inner_neg_left, inner_neg_right, neg_neg]; linarith
  have l0 := W.lam0
  have l1 := W.lam1
  have TT := mul_self_pos.2 hT
  refine asmB (Tie236.Vv x) (-(x 0 - x 2)) (x 6 - x 2) (det3 (x 6 - x 2) (x 0 - x 2) (Tie236.Vv x))
    (facW W n4p) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨-1, Or.inl (by linarith), Or.inr ⟨by rw [f1]; ring, Or.inl ?_⟩⟩
    rw [f1']; linarith [TT]
  · refine ⟨-1, Or.inr ⟨by rw [s6]; ring, Or.inl s6'⟩, Or.inr ⟨by rw [f1]; ring, Or.inl ?_⟩⟩
    rw [f1']; linarith [TT]
  · refine ⟨-1, Or.inr ⟨by rw [s6]; ring, Or.inl s6'⟩, Or.inl ?_⟩
    rw [f2]; linarith [pp1 hT (mul_pos l0 hv0)]
  · refine ⟨-1, Or.inl (by linarith), Or.inl ?_⟩
    rw [f2]; linarith [pp1 hT (mul_pos l0 hv0)]
  · refine ⟨-1, Or.inl (by linarith), Or.inl ?_⟩
    rw [f3]; linarith [pp1 hT (mul_pos l0 (sub_pos.2 hv1))]
  · refine ⟨1, Or.inr ⟨by rw [s2]; ring, Or.inl s2'⟩, Or.inl ?_⟩
    rw [f4]; linarith [pp1 hT l0]

/-- The four-rim `2-3-6-0` when `n4(V) = 0` (Astra A75 2b). -/
private theorem wall_delta0_lex {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : A54.N2Hyp x F s t)
    (hd : ⟪x 0, Tie236.Vv x⟫ = ⟪x 2, Tie236.Vv x⟫)
    (hχ : ⟪x 0 - x 2, x 0 - x 2⟫ < WallEdges.chi x) (n40 : ⟪F.N 4, Tie236.Vv x⟫ = 0) :
    Gen.LexAny F := by
  have W := wall_of h
  have hχ' : ⟪x 0 - x 2, x 0 - x 2⟫ < ⟪x 6 - x 2, x 0 - x 2⟫ := hχ
  have n7i : 0 < ⟪F.N 7, -(x 0 - x 2)⟫ := by rw [inner_neg_right]; linarith [W.n7I]
  have n2i : ⟪F.N 2, -(x 0 - x 2)⟫ = 0 := by rw [inner_neg_right, W.n2I]; ring
  have n4i : ⟪F.N 4, -(x 0 - x 2)⟫ < 0 := by rw [inner_neg_right, W.n4I]; linarith [W.n4E]
  have z0 : ⟪x 0 - x 2, Tie236.Vv x⟫ = 0 := by rw [inner_sub_left]; linarith
  have z6 : ⟪x 6, Tie236.Vv x⟫ = ⟪x 2, Tie236.Vv x⟫ := by have := W.hEV; rw [inner_sub_left] at this; linarith
  have z3 : ⟪x 3, Tie236.Vv x⟫ < ⟪x 2, Tie236.Vv x⟫ := by have := W.z3; rw [inner_sub_left] at this; linarith
  have hdiff : ⟪x 0, -(x 0 - x 2)⟫ - ⟪x 6, -(x 0 - x 2)⟫ =
      ⟪x 6 - x 2, x 0 - x 2⟫ - ⟪x 0 - x 2, x 0 - x 2⟫ := by
    simp only [inner_neg_right, inner_sub_left, inner_sub_right]; ring
  refine ⟨4, inferInstance, (![2, 3, 6, 0] : ZMod 4 → Fin 7), {0, 1, 5, 7}, {2, 3, 4, 6, 8},
    Tie236.Vv x, -(x 0 - x 2), x 6 - x 2, by decide,
    (by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)),
    (by unfold S0xCycUD; decide), ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl W.n0
    · exact Or.inl W.n1
    · exact Or.inl W.n5
    · exact Or.inr ⟨W.n7V, Or.inl n7i⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨by linarith only [W.n2V, n2i], Or.inr ⟨by linarith only [n2i], by linarith only [W.n2E, n2i]⟩⟩
    · exact Or.inl (by linarith [W.n3])
    · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
    · exact Or.inl (by linarith [W.n6])
    · exact Or.inl (by linarith [W.n8])
  · refine robUniLex_four_of_mixed ?_ ?_
    · refine ⟨((2 : ZMod 4), (3 : ZMod 4)), by decide, ?_⟩
      show LexPos3 (⟪x 0, Tie236.Vv x⟫ - ⟪x 6, Tie236.Vv x⟫) (⟪x 0, -(x 0 - x 2)⟫ - ⟪x 6, -(x 0 - x 2)⟫)
        (⟪x 0, x 6 - x 2⟫ - ⟪x 6, x 6 - x 2⟫)
      refine Or.inr ⟨by rw [inner_sub_left] at z0; linarith, Or.inl (by rw [hdiff]; linarith)⟩
    · refine ⟨((0 : ZMod 4), (1 : ZMod 4)), by decide, ?_⟩
      show LexPos3 (⟪x 2, Tie236.Vv x⟫ - ⟪x 3, Tie236.Vv x⟫) (⟪x 2, -(x 0 - x 2)⟫ - ⟪x 3, -(x 0 - x 2)⟫)
        (⟪x 2, x 6 - x 2⟫ - ⟪x 3, x 6 - x 2⟫)
      exact Or.inl (by linarith)

theorem wall_delta0_chiGt {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : A54.N2Hyp x F s t)
    (hd : ⟪x 0, Tie236.Vv x⟫ = ⟪x 2, Tie236.Vv x⟫)
    (hχ : ⟪x 0 - x 2, x 0 - x 2⟫ < WallEdges.chi x) : Gen.SplitAny F ∨ Gen.LexAny F := by
  have W := wall_of h
  rcases W.n4V.eq_or_lt with h0 | h0
  · exact Or.inr (wall_delta0_lex h hd hχ h0.symm)
  · exact Or.inl (wall_delta0_split h hd hχ h0)

/-! ## (3) the negative side -/

/-- `N2Hyp` already forbids `delta < 0` (its `LL(0,2)` conjunct): `z2 <= z0`. -/
theorem wall_delta_nonneg {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : A54.N2Hyp x F s t) :
    ⟪x 2, Tie236.Vv x⟫ ≤ ⟪x 0, Tie236.Vv x⟫ := by
  have := (wall_of h).hδ
  rw [inner_sub_left] at this; linarith

/-! ## (4) the reduced leaf -/

open Minimality.A54 Minimality.A57 Minimality.A47 in
/-- The residue of `A54.ResB` left after A75: `delta = 0` and `chi <= H` (the triangle `026` non-obtuse and
normal to `V`). -/
def ResRefl2 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), N2Hyp x F s t →
  Cover11 (B5 x) (B4 x) (pp x) (ys F) →
  Residue12 (QQ x) (WallEdges.dlt x) (PP x) (pp x) (ys F) (D5 x) (WallEdges.lam x) (e5 x) (D4 x) (1 - WallEdges.lam x) (e4 x) →
  ⟪x 0, Tie236.Vv x⟫ = ⟪x 2, Tie236.Vv x⟫ →
  WallEdges.chi x ≤ ⟪x 0 - x 2, x 0 - x 2⟫ → False

/-- `ResRefl2` closes the N2 wall leaf `A54.ResB`. -/
theorem resB_of (h : ResRefl2) : A54.ResB := by
  intro x F s t hN hC h12
  have hCR := hN.1
  by_cases hd : ⟪x 2, Tie236.Vv x⟫ < ⟪x 0, Tie236.Vv x⟫
  · exact A48b.noSplit_of_dom F hCR (wall_deltaPos hN hd)
  · have hd0 : ⟪x 0, Tie236.Vv x⟫ = ⟪x 2, Tie236.Vv x⟫ := le_antisymm (not_lt.1 hd) (wall_delta_nonneg hN) |>.symm.symm
    by_cases hχ : ⟪x 0 - x 2, x 0 - x 2⟫ < WallEdges.chi x
    · rcases wall_delta0_chiGt hN hd0 hχ with hs | hl
      · exact A48b.noSplit_of_dom F hCR hs
      · exact hCR.2.1.1.2.2.2.1 hl
    · exact h x F s t hN hC h12 hd0 (not_lt.1 hχ)

end Minimality.A75
