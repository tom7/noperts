module

public import Minimality.Type24OB1VE8T7
public import Minimality.Type24OB1VE8T7D
public import Minimality.Type24OB1VE8T7E
public import Minimality.Type24C3One

/-!
# Type24OB1VE8T7F

OB1 VE8 T7c pieces: K1 (z3 <= z6 at v3), K3 (depth identity), tie order lemmas, the three apex germ lemmas (3,1,-), (0,2,-), (1,0,+) of 0536.t7, the apex heights at v3, and the tie-63 corner (HR-REVIEW-1201 OB1 VE8 T7C DERIVATION). (workflow lean-tiered: haiku 4/5; sonnet r1 PARTIAL -> 4/5; Haiku proved not_wallE_c0536t7_apex31, not_wallE_c0536t7_apex02, not_wallE_c0536t7_apex10, ve8_tie63_corner).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.Fibre236
open Minimality.T24.TwoCone

variable {x : Fin 7 → ℝ³}

theorem ve8_v3_not_lt63_w (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hA' : A236E (x ∘ Sym.pi24) (Sym.sym24 F)) (hb3 : 1 < oblX2 x 3)
    (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) (hb3' : oblX2 (x ∘ Sym.pi24) 3 < 1) (h4 : h236 x 4 < h236 x 0) :
    ¬ (⟪x 6, a2v3 x F⟫ < ⟪x 3, a2v3 x F⟫) := by
  intro h63
  have hpos := ve8_v3_noA03_w_pos x F hb3 hN3 h63
  obtain ⟨β, γ, hβ, hγ, hv⟩ := ve8_v3_cone x F hC hb3 hN3 h4
  have hu : 0 < ⟪x 3 - x 6, a2v3 x F⟫ := by
    rw [inner_sub_left]; linarith
  rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hu
  unfold A236E at hA'
  obtain ⟨-, -, hP3, hP4, -, -⟩ := hA'
  obtain ⟨k1, k3, k4, k8⟩ := ve8_twin_end_pos_w x F hC hb3'
  by_cases hA : 0 < ⟪x 3 - x 6, x 4 - x 3⟫
  · apply hP4
    refine ve8_twin_piece_of_end x F ![x 3 - x 2, x 4 - x 3] k1 k3 k4 k8 ?_
    intro j
    fin_cases j
    · show 0 < ⟪x 3 - x 2, x 3 - x 6⟫
      exact hpos
    · show 0 < ⟪x 4 - x 3, x 3 - x 6⟫
      linarith [real_inner_comm (x 3 - x 6) (x 4 - x 3)]
  · have hA := not_lt.1 hA
    have hb : 0 < ⟪x 3 - x 6, x 4 - x 0⟫ := by
      by_contra hc0
      have hc := not_lt.1 hc0
      nlinarith [mul_nonneg hβ.le (by linarith : (0:ℝ) ≤ -⟪x 3 - x 6, x 4 - x 3⟫),
        mul_nonneg hγ.le (by linarith : (0:ℝ) ≤ -⟪x 3 - x 6, x 4 - x 0⟫)]
    have hc : 0 < ⟪x 3 - x 6, x 3 - x 0⟫ := by
      have e : x 3 - x 0 = (x 4 - x 0) - (x 4 - x 3) := by abel
      rw [e, inner_sub_right]
      linarith
    apply hP3
    refine ve8_twin_piece_of_end x F ![x 4 - x 0, x 3 - x 0] k1 k3 k4 k8 ?_
    intro j
    fin_cases j
    · show 0 < ⟪x 4 - x 0, x 3 - x 6⟫
      linarith [real_inner_comm (x 3 - x 6) (x 4 - x 0)]
    · show 0 < ⟪x 3 - x 0, x 3 - x 6⟫
      linarith [real_inner_comm (x 3 - x 6) (x 3 - x 0)]

theorem ve8_v3_not_lt63_tie (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hA' : A236E (x ∘ Sym.pi24) (Sym.sym24 F)) (hb3 : 1 < oblX2 x 3)
    (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) (hb3' : oblX2 (x ∘ Sym.pi24) 3 = 1) (h4 : h236 x 4 < h236 x 0) :
    ¬ (⟪x 6, a2v3 x F⟫ < ⟪x 3, a2v3 x F⟫) := by
  intro h63
  have hpos := ve8_v3_noA03_w_pos x F hb3 hN3 h63
  obtain ⟨β, γ, hβ, hγ, hv⟩ := ve8_v3_cone x F hC hb3 hN3 h4
  have hu : 0 < ⟪x 3 - x 6, a2v3 x F⟫ := by
    rw [inner_sub_left]; linarith
  rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hu
  unfold A236E at hA'
  obtain ⟨-, -, hP3, hP4, -, -⟩ := hA'
  obtain ⟨k1, k1', k3, k4, k8⟩ := ve8_twin_end_tie x F hb3'
  by_cases hA : 0 < ⟪x 3 - x 6, x 4 - x 3⟫
  · apply hP4
    refine ve8_twin_piece_of_end_tie x F ![x 3 - x 2, x 4 - x 3] k1 k1' k3 k4 k8 ?_
    intro j
    fin_cases j
    · show 0 < ⟪x 3 - x 2, x 3 - x 6⟫
      exact hpos
    · show 0 < ⟪x 4 - x 3, x 3 - x 6⟫
      linarith [real_inner_comm (x 3 - x 6) (x 4 - x 3)]
  · have hA := not_lt.1 hA
    have hb : 0 < ⟪x 3 - x 6, x 4 - x 0⟫ := by
      by_contra hc0
      have hc := not_lt.1 hc0
      nlinarith [mul_nonneg hβ.le (by linarith : (0:ℝ) ≤ -⟪x 3 - x 6, x 4 - x 3⟫),
        mul_nonneg hγ.le (by linarith : (0:ℝ) ≤ -⟪x 3 - x 6, x 4 - x 0⟫)]
    have hc : 0 < ⟪x 3 - x 6, x 3 - x 0⟫ := by
      have e : x 3 - x 0 = (x 4 - x 0) - (x 4 - x 3) := by abel
      rw [e, inner_sub_right]
      linarith
    apply hP3
    refine ve8_twin_piece_of_end_tie x F ![x 4 - x 0, x 3 - x 0] k1 k1' k3 k4 k8 ?_
    intro j
    fin_cases j
    · show 0 < ⟪x 4 - x 0, x 3 - x 6⟫
      linarith [real_inner_comm (x 3 - x 6) (x 4 - x 0)]
    · show 0 < ⟪x 3 - x 0, x 3 - x 6⟫
      linarith [real_inner_comm (x 3 - x 6) (x 3 - x 0)]

/-- (K1, LEAN modulo the two copied proofs) On the V-side premises `z₃ ≤ z₆` at `v₃`: the `A03` form `z₆ < z₃` already
contradicts the twin letter (T7b used only this form). -/
theorem ve8_v3_z3_le_z6 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hA' : A236E (x ∘ Sym.pi24) (Sym.sym24 F)) (hb3 : 1 < oblX2 x 3)
    (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) (hb3' : oblX2 (x ∘ Sym.pi24) 3 ≤ 1) (h4 : h236 x 4 < h236 x 0) :
    ⟪x 3, a2v3 x F⟫ ≤ ⟪x 6, a2v3 x F⟫ := by
  apply not_lt.1
  rcases hb3'.lt_or_eq with h | h
  · exact ve8_v3_not_lt63_w x F hC hA' hb3 hN3 h h4
  · exact ve8_v3_not_lt63_tie x F hC hA' hb3 hN3 h h4

/-- (K3, LEAN) the cone `v₃ = λ (x₃ - x₅) + κ (x₀ - x₅)` gives `0 < λ (z₃ - z₅) + κ (z₀ - z₅)` (`|v₃|² > 0`
since `φ₄(v₃) > 0`). -/
theorem ve8_v3_depth_pos (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) (h4 : h236 x 4 < h236 x 0) :
    ∃ lam kap : ℝ, 0 < lam ∧ 0 < kap ∧
      0 < lam * (⟪x 3, a2v3 x F⟫ - ⟪x 5, a2v3 x F⟫) + kap * (⟪x 0, a2v3 x F⟫ - ⟪x 5, a2v3 x F⟫) := by
  obtain ⟨lam, kap, hl, hk, hv⟩ := ve8_v3_cone5 x F hb3 hN3
  refine ⟨lam, kap, hl, hk, ?_⟩
  have key := ve8_v3_noA65_key (a2v3 x F) (x 3) (x 0) (x 5) lam kap hv
  have hN4 := ve8_N4_v3_pos x F hb3 hN3 h4
  have hne : a2v3 x F ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hN4; exact lt_irrefl _ hN4
  have hpos : 0 < ⟪a2v3 x F, a2v3 x F⟫ := real_inner_self_pos.2 hne
  linarith

/-- (Z06, LEAN) order consequences of a tie `z₀ = z₆` (`z₃ ≤ z₆`, positivity `K3`, no tie `z₆ = z₃`). -/
theorem ve8_z_tie06 {z0 z3 z5 z6 lam kap : ℝ} (hl : 0 < lam) (hk : 0 < kap) (K1 : z3 ≤ z6)
    (K3 : 0 < lam * (z3 - z5) + kap * (z0 - z5)) (h : z0 = z6) (h63 : z6 ≠ z3) :
    z3 < z6 ∧ z5 < z6 := by
  subst h
  refine ⟨lt_of_le_of_ne K1 (Ne.symm h63), ?_⟩
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hl.le (sub_nonneg.2 K1), mul_nonneg hk.le (sub_nonneg.2 hc), mul_nonneg hl.le (sub_nonneg.2 hc)]

/-- (Z50, LEAN) a tie `z₅ = z₀` gives `z₀ < z₃`, and `z₃ < z₆` off the tie 63. -/
theorem ve8_z_tie50 {z0 z3 z5 z6 lam kap : ℝ} (hl : 0 < lam) (hk : 0 < kap) (K1 : z3 ≤ z6)
    (K3 : 0 < lam * (z3 - z5) + kap * (z0 - z5)) (h : z5 = z0) (h63 : z6 ≠ z3) :
    z0 < z3 ∧ z5 < z3 ∧ z3 < z6 := by
  subst h
  have : 0 < (lam + kap) * (z3 - z5) := by nlinarith
  have h35 : z5 < z3 := by
    by_contra hc; push Not at hc; nlinarith [mul_nonneg (add_pos hl hk).le (sub_nonneg.2 hc)]
  exact ⟨h35, h35, lt_of_le_of_ne K1 (Ne.symm h63)⟩

/-- (Z35, LEAN) a tie `z₃ = z₅` gives `z₅ < z₀`, and `z₃ < z₆` off the tie 63. -/
theorem ve8_z_tie35 {z0 z3 z5 z6 lam kap : ℝ} (hk : 0 < kap) (K1 : z3 ≤ z6)
    (K3 : 0 < lam * (z3 - z5) + kap * (z0 - z5)) (h : z3 = z5) (h63 : z6 ≠ z3) :
    z3 < z0 ∧ z5 < z0 ∧ z3 < z6 := by
  subst h
  have h0 : z3 < z0 := by
    by_contra hc; push Not at hc; nlinarith [mul_nonneg hk.le (sub_nonneg.2 hc)]
  exact ⟨h0, h0, lt_of_le_of_ne K1 (Ne.symm h63)⟩

/-! ## The three apex germs (hForm / dForm systems of `WallE`), generic in the depths -/

-- END BASE
theorem not_wallE_c0536t7_apex31_dval0 (x : Fin 7 → ℝ³) :
    dForm (fun i => x (cell0536.r i)) 3 1 (-1) ⟨0, by decide⟩ = x 0 - x 6 := by
  unfold dForm
  split_ifs with h <;> first
    | exact absurd h (by decide)
    | exact absurd (by decide) h
    | (simp [cell0536, Cell0234.c0536] <;> abel)

theorem not_wallE_c0536t7_apex31_dval2 (x : Fin 7 → ℝ³) :
    dForm (fun i => x (cell0536.r i)) 3 1 (-1) ⟨2, by decide⟩ = x 6 - x 3 := by
  unfold dForm
  split_ifs with h <;> first
    | exact absurd h (by decide)
    | exact absurd (by decide) h
    | (simp [cell0536, Cell0234.c0536] <;> abel)

theorem not_wallE_c0536t7_apex31_dval3 (x : Fin 7 → ℝ³) :
    dForm (fun i => x (cell0536.r i)) 3 1 (-1) ⟨3, by decide⟩ = x 6 - x 5 := by
  unfold dForm
  split_ifs with h <;> first
    | exact absurd h (by decide)
    | exact absurd (by decide) h
    | (simp [cell0536, Cell0234.c0536] <;> abel)

theorem not_wallE_c0536t7_apex31_w (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) :
    a2v3 x F = (x 3 - x 2) - l3 F • (x 3 - x 6) := by
  unfold a2v3 a236Seg
  first
    | module
    | (simp only [smul_sub, sub_smul, one_smul]; abel)

theorem not_wallE_c0536t7_apex31_d0 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hl0 : 0 < l3 F)
    (h60 : ⟪x 6, a2v3 x F⟫ ≤ ⟪x 0, a2v3 x F⟫)
    (hd : ⟪x 6, a2v3 x F⟫ = ⟪x 0, a2v3 x F⟫ → 0 < ⟪x 0 - x 6, x 3 - x 6⟫) :
    0 < ⟪dForm (fun i => x (cell0536.r i)) 3 1 (-1) ⟨0, by decide⟩, a2v3 x F⟫ ∨
      (⟪dForm (fun i => x (cell0536.r i)) 3 1 (-1) ⟨0, by decide⟩, a2v3 x F⟫ = 0 ∧
        0 < ⟪dForm (fun i => x (cell0536.r i)) 3 1 (-1) ⟨0, by decide⟩, x 3 - x 2⟫) := by
  rw [not_wallE_c0536t7_apex31_dval0]
  have hA : ⟪x 0 - x 6, a2v3 x F⟫ = ⟪x 0 - x 6, x 3 - x 2⟫ - l3 F * ⟪x 0 - x 6, x 3 - x 6⟫ := by
    rw [not_wallE_c0536t7_apex31_w x F, inner_sub_right, real_inner_smul_right]
  rcases h60.lt_or_eq with h | h
  · left
    rw [inner_sub_left]
    linarith
  · have hz : ⟪x 0 - x 6, a2v3 x F⟫ = 0 := by
      rw [inner_sub_left, ← h, sub_self]
    have hu := mul_pos hl0 (hd h)
    right
    exact ⟨hz, by linarith⟩

theorem not_wallE_c0536t7_apex31_d2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x)
    (h36 : ⟪x 3, a2v3 x F⟫ < ⟪x 6, a2v3 x F⟫) :
    0 < ⟪dForm (fun i => x (cell0536.r i)) 3 1 (-1) ⟨2, by decide⟩, a2v3 x F⟫ ∨
      (⟪dForm (fun i => x (cell0536.r i)) 3 1 (-1) ⟨2, by decide⟩, a2v3 x F⟫ = 0 ∧
        0 < ⟪dForm (fun i => x (cell0536.r i)) 3 1 (-1) ⟨2, by decide⟩, x 3 - x 2⟫) := by
  rw [not_wallE_c0536t7_apex31_dval2]
  left
  rw [inner_sub_left]
  linarith

theorem not_wallE_c0536t7_apex31_d3 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x)
    (h56 : ⟪x 5, a2v3 x F⟫ < ⟪x 6, a2v3 x F⟫) :
    0 < ⟪dForm (fun i => x (cell0536.r i)) 3 1 (-1) ⟨3, by decide⟩, a2v3 x F⟫ ∨
      (⟪dForm (fun i => x (cell0536.r i)) 3 1 (-1) ⟨3, by decide⟩, a2v3 x F⟫ = 0 ∧
        0 < ⟪dForm (fun i => x (cell0536.r i)) 3 1 (-1) ⟨3, by decide⟩, x 3 - x 2⟫) := by
  rw [not_wallE_c0536t7_apex31_dval3]
  left
  rw [inner_sub_left]
  linarith

theorem not_wallE_c0536t7_apex31_N1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x)
    (hN1 : ⟪F.N 1, a2v3 x F⟫ ≤ 0) (hE1 : 0 < -⟪F.N 1, x 3 - x 2⟫) :
    0 < ⟪-F.N 1, a2v3 x F⟫ ∨ (⟪-F.N 1, a2v3 x F⟫ = 0 ∧ 0 < ⟪-F.N 1, x 3 - x 2⟫) := by
  simp only [inner_neg_left]
  rcases hN1.lt_or_eq with h | h
  · left; linarith
  · right; exact ⟨by rw [h, neg_zero], by linarith⟩

theorem not_wallE_c0536t7_apex31_N3 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x)
    (h3 : ⟪F.N 3, x 6 - x 2⟫ < 0) :
    0 < ⟪F.N 3, a2v3 x F⟫ ∨ (⟪F.N 3, a2v3 x F⟫ = 0 ∧ 0 < ⟪F.N 3, x 3 - x 2⟫) :=
  Or.inr ⟨a2v3_N3 F h3, a236_N3_E0 F⟩

theorem not_wallE_c0536t7_apex31_N4 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x)
    (hN4 : 0 < ⟪F.N 4, a2v3 x F⟫) :
    0 < ⟪F.N 4, a2v3 x F⟫ ∨ (⟪F.N 4, a2v3 x F⟫ = 0 ∧ 0 < ⟪F.N 4, x 3 - x 2⟫) :=
  Or.inl hN4

theorem not_wallE_c0536t7_apex31 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h3 : ⟪F.N 3, x 6 - x 2⟫ < 0) (hN1 : ⟪F.N 1, a2v3 x F⟫ ≤ 0) (hN4 : 0 < ⟪F.N 4, a2v3 x F⟫)
    (hH : 0 < ⟪cellRimScalar cell0536 2 0 3 1 x • cross (x 3 - x 6) (x 0 - x 5), a2v3 x F⟫)
    (h36 : ⟪x 3, a2v3 x F⟫ < ⟪x 6, a2v3 x F⟫) (h56 : ⟪x 5, a2v3 x F⟫ < ⟪x 6, a2v3 x F⟫)
    (h60 : ⟪x 6, a2v3 x F⟫ ≤ ⟪x 0, a2v3 x F⟫)
    (hd : ⟪x 6, a2v3 x F⟫ = ⟪x 0, a2v3 x F⟫ → 0 < ⟪x 0 - x 6, x 3 - x 6⟫) :
    ¬ WallE_cell0536_t7_32_62 x F := by
  obtain ⟨hl0, hl1⟩ := l3_mem F h3
  have hE1 : 0 < -⟪F.N 1, x 3 - x 2⟫ := by
    have := neg_N1_E0_pos F hb3
    rwa [inner_neg_left] at this
  have key1 : ∀ j : ZMod 4, j ≠ 3 ∧ j ≠ 3 + 1 ∧ j ≠ 1 → j = 2 := by decide
  have key2 : ∀ j : ZMod 4, j ≠ 1 → j = 0 ∨ j = 2 ∨ j = 3 := by decide
  intro hW
  refine hW.2 3 1 (-1) (by decide) (by decide) (Or.inr rfl)
    (segLet_of_germ_fall _ _ _ hl0 hl1.le fun i => ?_)
  rcases i with t | j | j
  · fin_cases t
    · exact not_wallE_c0536t7_apex31_N1 x F hN1 hE1
    · exact not_wallE_c0536t7_apex31_N3 x F h3
    · exact not_wallE_c0536t7_apex31_N4 x F hN4
  · obtain ⟨j, hj⟩ := j
    have hj2 := key1 j hj
    subst hj2
    exact Or.inl hH
  · obtain ⟨j, hj⟩ := j
    rcases key2 j hj with rfl | rfl | rfl
    · exact not_wallE_c0536t7_apex31_d0 x F hl0 h60 hd
    · exact not_wallE_c0536t7_apex31_d2 x F h36
    · exact not_wallE_c0536t7_apex31_d3 x F h56




/-- apex02 helper: the depth form of index `1` (`a = 0`, `m = 2`, `σ = -1`). -/
theorem not_wallE_c0536t7_apex02_d1 (X : ZMod cell0536.k → ℝ³) :
    dForm X 0 2 (-1) ⟨1, by decide⟩ = (-1 : ℝ) • (X 2 - X 1) := by
  unfold dForm; rw [ite_eq_left (by decide)]

theorem not_wallE_c0536t7_apex02_d0 (X : ZMod cell0536.k → ℝ³) :
    dForm X 0 2 (-1) ⟨0, by decide⟩ = (-1 : ℝ) • (X 0 - X 2) := by
  unfold dForm; rw [ite_eq_right (by decide)]

theorem not_wallE_c0536t7_apex02_d3 (X : ZMod cell0536.k → ℝ³) :
    dForm X 0 2 (-1) ⟨3, by decide⟩ = (-1 : ℝ) • (X 3 - X 2) := by
  unfold dForm; rw [ite_eq_right (by decide)]

theorem not_wallE_c0536t7_apex02_h3 (X : ZMod cell0536.k → ℝ³) (s : ℝ) :
    hForm X s 0 2 ⟨3, by decide⟩ = s • cross (X 3 - X 2) (X 1 - X 0) := rfl

theorem not_wallE_c0536t7_apex02_r0 : cell0536.r 0 = 0 := by decide
theorem not_wallE_c0536t7_apex02_r1 : cell0536.r 1 = 6 := by decide
theorem not_wallE_c0536t7_apex02_r2 : cell0536.r 2 = 3 := by decide
theorem not_wallE_c0536t7_apex02_r3 : cell0536.r 3 = 5 := by decide

theorem not_wallE_c0536t7_apex02 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h3 : ⟪F.N 3, x 6 - x 2⟫ < 0) (hN1 : ⟪F.N 1, a2v3 x F⟫ ≤ 0) (hN4 : 0 < ⟪F.N 4, a2v3 x F⟫)
    (hH : 0 < ⟪cellRimScalar cell0536 2 0 3 1 x • cross (x 5 - x 3) (x 6 - x 0), a2v3 x F⟫)
    (h36 : ⟪x 3, a2v3 x F⟫ < ⟪x 6, a2v3 x F⟫) (h03 : ⟪x 0, a2v3 x F⟫ < ⟪x 3, a2v3 x F⟫)
    (h53 : ⟪x 5, a2v3 x F⟫ < ⟪x 3, a2v3 x F⟫) :
    ¬ WallE_cell0536_t7_32_62 x F := by
  obtain ⟨hl0, hl1⟩ := l3_mem F h3
  intro hW
  refine hW.2 0 2 (-1) (by decide) (by decide) (Or.inr rfl)
    (segLet_of_germ_fall _ _ _ hl0 hl1.le fun i => ?_)
  rcases i with t | j
  · fin_cases t
    · change 0 < ⟪-F.N 1, a2v3 x F⟫ ∨ (⟪-F.N 1, a2v3 x F⟫ = 0 ∧ 0 < ⟪-F.N 1, x 3 - x 2⟫)
      rw [inner_neg_left, inner_neg_left]
      rcases hN1.lt_or_eq with h | h
      · left; linarith
      · right; refine ⟨by rw [h]; simp, ?_⟩
        rw [← inner_neg_left]; exact neg_N1_E0_pos F hb3
    · right; exact ⟨a2v3_N3 F h3, a236_N3_E0 F⟩
    · left; exact hN4
  · rcases j with h | d
    · rcases h with ⟨j, hj⟩
      have hj3 : j = 3 := by revert j hj; decide
      subst hj3
      left
      change 0 < ⟪hForm (fun i => x (cell0536.r i)) (cellRimScalar cell0536 2 0 3 1 x) 0 2 ⟨3, hj⟩,
        a2v3 x F⟫
      rw [not_wallE_c0536t7_apex02_h3]
      simp only [not_wallE_c0536t7_apex02_r1, not_wallE_c0536t7_apex02_r2,
        not_wallE_c0536t7_apex02_r3, not_wallE_c0536t7_apex02_r0]
      exact hH
    · rcases d with ⟨j, hj⟩
      have hj' : j = 0 ∨ j = 1 ∨ j = 3 := by revert j hj; decide
      rcases hj' with rfl | rfl | rfl
      · left
        change 0 < ⟪dForm (fun i => x (cell0536.r i)) 0 2 (-1) ⟨0, hj⟩, a2v3 x F⟫
        rw [not_wallE_c0536t7_apex02_d0]
        simp only [not_wallE_c0536t7_apex02_r0, not_wallE_c0536t7_apex02_r2]
        rw [real_inner_smul_left, inner_sub_left]
        linarith
      · left
        change 0 < ⟪dForm (fun i => x (cell0536.r i)) 0 2 (-1) ⟨1, hj⟩, a2v3 x F⟫
        rw [not_wallE_c0536t7_apex02_d1]
        simp only [not_wallE_c0536t7_apex02_r1, not_wallE_c0536t7_apex02_r2]
        rw [real_inner_smul_left, inner_sub_left]
        linarith
      · left
        change 0 < ⟪dForm (fun i => x (cell0536.r i)) 0 2 (-1) ⟨3, hj⟩, a2v3 x F⟫
        rw [not_wallE_c0536t7_apex02_d3]
        simp only [not_wallE_c0536t7_apex02_r3, not_wallE_c0536t7_apex02_r2]
        rw [real_inner_smul_left, inner_sub_left]
        linarith


theorem not_wallE_c0536t7_apex10_seg (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h3 : ⟪F.N 3, x 6 - x 2⟫ < 0) (hN1 : ⟪F.N 1, a2v3 x F⟫ ≤ 0) (hN4 : 0 < ⟪F.N 4, a2v3 x F⟫) (s : ℝ)
    (hH : 0 < ⟪s • cross (x 5 - x 0) (x 3 - x 6), a2v3 x F⟫)
    (h06 : ⟪x 0, a2v3 x F⟫ < ⟪x 6, a2v3 x F⟫) (h30 : ⟪x 3, a2v3 x F⟫ < ⟪x 0, a2v3 x F⟫)
    (h50 : ⟪x 5, a2v3 x F⟫ < ⟪x 0, a2v3 x F⟫) :
    SegLet (Sum.elim (wall_cell0536_t7_32_62 F).fac
      (Sum.elim (hForm (fun i : ZMod 4 => x (cell0536.r i)) s 1 0)
        (dForm (fun i : ZMod 4 => x (cell0536.r i)) 1 0 1)))
      (wall_cell0536_t7_32_62 F).E0 (wall_cell0536_t7_32_62 F).E1 := by
  obtain ⟨hl0, hl1⟩ := l3_mem F h3
  refine segLet_of_germ_fall _ _ _ hl0 hl1.le fun i => ?_
  change 0 < ⟪_, a2v3 x F⟫ ∨ (⟪_, a2v3 x F⟫ = 0 ∧ 0 < ⟪_, x 3 - x 2⟫)
  rcases i with t | j | j
  · fin_cases t
    · change 0 < ⟪-F.N 1, a2v3 x F⟫ ∨ (⟪-F.N 1, a2v3 x F⟫ = 0 ∧ 0 < ⟪-F.N 1, x 3 - x 2⟫)
      rw [inner_neg_left, inner_neg_left]
      rcases hN1.lt_or_eq with h | h
      · left; linarith
      · right; refine ⟨by rw [h]; simp, ?_⟩
        rw [← inner_neg_left]; exact neg_N1_E0_pos F hb3
    · right; exact ⟨a2v3_N3 F h3, a236_N3_E0 F⟩
    · left; exact hN4
  · obtain ⟨j, hj⟩ := j
    have hj3 : j = 3 := by revert hj; revert j; decide
    subst hj3
    left
    exact hH
  · obtain ⟨j, hj⟩ := j
    have hcases : j = 1 ∨ j = 2 ∨ j = 3 := by revert hj; revert j; decide
    rcases hcases with rfl | rfl | rfl
    · left
      dsimp only [Sum.elim_inr, dForm]
      split_ifs with hc
      · exfalso; revert hc; decide
      · simp only [one_smul, inner_sub_left]; show 0 < ⟪x 6, a2v3 x F⟫ - ⟪x 0, a2v3 x F⟫; linarith
    · left
      dsimp only [Sum.elim_inr, dForm]
      split_ifs with hc
      · simp only [one_smul, inner_sub_left]; show 0 < ⟪x 0, a2v3 x F⟫ - ⟪x 3, a2v3 x F⟫; linarith
      · exfalso; revert hc; decide
    · left
      dsimp only [Sum.elim_inr, dForm]
      split_ifs with hc
      · simp only [one_smul, inner_sub_left]; show 0 < ⟪x 0, a2v3 x F⟫ - ⟪x 5, a2v3 x F⟫; linarith
      · exfalso; revert hc; decide

theorem not_wallE_c0536t7_apex10 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (h3 : ⟪F.N 3, x 6 - x 2⟫ < 0) (hN1 : ⟪F.N 1, a2v3 x F⟫ ≤ 0) (hN4 : 0 < ⟪F.N 4, a2v3 x F⟫)
    (hH : 0 < ⟪cellRimScalar cell0536 2 0 3 1 x • cross (x 5 - x 0) (x 3 - x 6), a2v3 x F⟫)
    (h06 : ⟪x 0, a2v3 x F⟫ < ⟪x 6, a2v3 x F⟫) (h30 : ⟪x 3, a2v3 x F⟫ < ⟪x 0, a2v3 x F⟫)
    (h50 : ⟪x 5, a2v3 x F⟫ < ⟪x 0, a2v3 x F⟫) :
    ¬ WallE_cell0536_t7_32_62 x F := by
  intro hW
  exact hW.2 1 0 1 (by decide) (by decide) (Or.inl rfl)
    (not_wallE_c0536t7_apex10_seg F hb3 h3 hN1 hN4 _ hH h06 h30 h50)

-- END BASE



/-- (tie 63, real algebra) `β a + γ b = 0` with `β, γ > 0`, and the two sign contradictions, give `a = b = 0`. -/
theorem ve8_tie63_corner_alg {a b β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (E : β * a + γ * b = 0)
    (H1 : 0 < a → False) (H2 : a < 0 → 0 < b → False) : a = 0 ∧ b = 0 := by
  have ha : a = 0 := by
    rcases lt_trichotomy a 0 with h | h | h
    · exfalso
      have hb : 0 < b := by
        by_contra hb0
        have hb := not_lt.1 hb0
        nlinarith [mul_nonneg hγ.le (by linarith : (0:ℝ) ≤ -b), mul_pos hβ (neg_pos.2 h)]
      exact H2 h hb
    · exact h
    · exact (H1 h).elim
  subst ha
  refine ⟨rfl, ?_⟩
  have hg : γ * b = 0 := by linarith
  rcases mul_eq_zero.1 hg with h | h
  · exact absurd h hγ.ne'
  · exact h

/-- (tie 63, positivity) on the tie `z₆ = z₃` with `x₃ ≠ x₆`, `⟪x₃ - x₂, x₃ - x₆⟫ > 0`. -/
theorem ve8_tie63_corner_hpos (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) (h : ⟪x 6, a2v3 x F⟫ = ⟪x 3, a2v3 x F⟫) (hne : x 3 - x 6 ≠ 0) :
    0 < ⟪x 3 - x 2, x 3 - x 6⟫ := by
  obtain ⟨l, hl, hv⟩ := ve8_v3_noA03_w_rep x F hb3 hN3
  have e : x 3 - x 2 = a2v3 x F + l • (x 3 - x 6) := by
    rw [hv, sub_add_cancel]
  have hvu : ⟪a2v3 x F, x 3 - x 6⟫ = 0 := by
    rw [inner_sub_right]
    linarith [real_inner_comm (a2v3 x F) (x 3), real_inner_comm (a2v3 x F) (x 6)]
  have hs : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.2 hne
  rw [e, inner_add_left, real_inner_smul_left, hvu, zero_add]
  exact mul_pos hl hs

/-- (tie 63, LEAN) the target: on the tie `z₆ = z₃` the two inner products vanish. -/
theorem ve8_tie63_corner (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hA' : A236E (x ∘ Sym.pi24) (Sym.sym24 F)) (hb3 : 1 < oblX2 x 3)
    (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) (hb3' : oblX2 (x ∘ Sym.pi24) 3 ≤ 1) (h4 : h236 x 4 < h236 x 0)
    (h : ⟪x 6, a2v3 x F⟫ = ⟪x 3, a2v3 x F⟫) :
    ⟪x 3 - x 6, x 4 - x 3⟫ = 0 ∧ ⟪x 3 - x 6, x 4 - x 0⟫ = 0 := by
  by_cases hne : x 3 - x 6 = 0
  · rw [hne]
    simp
  · have hpos := ve8_tie63_corner_hpos x F hb3 hN3 h hne
    obtain ⟨β, γ, hβ, hγ, hv⟩ := ve8_v3_cone x F hC hb3 hN3 h4
    have hu : ⟪x 3 - x 6, a2v3 x F⟫ = 0 := by
      rw [inner_sub_left, h, sub_self]
    rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hu
    unfold A236E at hA'
    obtain ⟨-, -, hP3, hP4, -, -⟩ := hA'
    have e0 : x 3 - x 0 = (x 4 - x 0) - (x 4 - x 3) := by abel
    rcases hb3'.lt_or_eq with hb | hb
    · obtain ⟨k1, k3, k4, k8⟩ := ve8_twin_end_pos_w x F hC hb
      refine ve8_tie63_corner_alg hβ hγ hu ?_ ?_
      · intro ha
        apply hP4
        refine ve8_twin_piece_of_end x F ![x 3 - x 2, x 4 - x 3] k1 k3 k4 k8 ?_
        intro j
        fin_cases j
        · show 0 < ⟪x 3 - x 2, x 3 - x 6⟫
          exact hpos
        · show 0 < ⟪x 4 - x 3, x 3 - x 6⟫
          linarith [real_inner_comm (x 3 - x 6) (x 4 - x 3)]
      · intro ha hb'
        have hc : 0 < ⟪x 3 - x 0, x 3 - x 6⟫ := by
          rw [e0, inner_sub_left]
          linarith [real_inner_comm (x 3 - x 6) (x 4 - x 0), real_inner_comm (x 3 - x 6) (x 4 - x 3)]
        apply hP3
        refine ve8_twin_piece_of_end x F ![x 4 - x 0, x 3 - x 0] k1 k3 k4 k8 ?_
        intro j
        fin_cases j
        · show 0 < ⟪x 4 - x 0, x 3 - x 6⟫
          linarith [real_inner_comm (x 3 - x 6) (x 4 - x 0)]
        · show 0 < ⟪x 3 - x 0, x 3 - x 6⟫
          exact hc
    · obtain ⟨k1, k1', k3, k4, k8⟩ := ve8_twin_end_tie x F hb
      refine ve8_tie63_corner_alg hβ hγ hu ?_ ?_
      · intro ha
        apply hP4
        refine ve8_twin_piece_of_end_tie x F ![x 3 - x 2, x 4 - x 3] k1 k1' k3 k4 k8 ?_
        intro j
        fin_cases j
        · show 0 < ⟪x 3 - x 2, x 3 - x 6⟫
          exact hpos
        · show 0 < ⟪x 4 - x 3, x 3 - x 6⟫
          linarith [real_inner_comm (x 3 - x 6) (x 4 - x 3)]
      · intro ha hb'
        have hc : 0 < ⟪x 3 - x 0, x 3 - x 6⟫ := by
          rw [e0, inner_sub_left]
          linarith [real_inner_comm (x 3 - x 6) (x 4 - x 0), real_inner_comm (x 3 - x 6) (x 4 - x 3)]
        apply hP3
        refine ve8_twin_piece_of_end_tie x F ![x 4 - x 0, x 3 - x 0] k1 k1' k3 k4 k8 ?_
        intro j
        fin_cases j
        · show 0 < ⟪x 4 - x 0, x 3 - x 6⟫
          linarith [real_inner_comm (x 3 - x 6) (x 4 - x 0)]
        · show 0 < ⟪x 3 - x 0, x 3 - x 6⟫
          exact hc


theorem ve8_v3_heights_bc (a b c u n : ℝ³) (ha : ⟪n, a⟫ = 0) (hb : ⟪n, b⟫ = 0) :
    ⟪cross a b, u⟫ * ⟪n, c⟫ = ⟪cross a b, c⟫ * ⟪n, u⟫ := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three] at ha hb ⊢
  linear_combination (b 0 * (u 1 * c 2 - u 2 * c 1) + b 1 * (u 2 * c 0 - u 0 * c 2)
      + b 2 * (u 0 * c 1 - u 1 * c 0)) * ha
    - (a 0 * (u 1 * c 2 - u 2 * c 1) + a 1 * (u 2 * c 0 - u 0 * c 2)
      + a 2 * (u 0 * c 1 - u 1 * c 0)) * hb

/-- Pure real core: `A ⊥ ` the two rows gives `|A|^2 (n·u) = (A·n)(A·u)`. -/
theorem ve8_v3_heights_alg_ne (A0 A1 A2 n0 n1 n2 u0 u1 u2 : ℝ)
    (h0 : A1 * n2 - A2 * n1 = 0) (h1 : A2 * n0 - A0 * n2 = 0) (h2 : A0 * n1 - A1 * n0 = 0)
    (hA : A0 ^ 2 + A1 ^ 2 + A2 ^ 2 ≠ 0) (hu : n0 * u0 + n1 * u1 + n2 * u2 ≠ 0) :
    A0 * u0 + A1 * u1 + A2 * u2 ≠ 0 := by
  intro hR
  have key : (A0 ^ 2 + A1 ^ 2 + A2 ^ 2) * (n0 * u0 + n1 * u1 + n2 * u2)
      = (A0 * n0 + A1 * n1 + A2 * n2) * (A0 * u0 + A1 * u1 + A2 * u2) := by
    linear_combination u0 * (A2 * h1 - A1 * h2) + u1 * (A0 * h2 - A2 * h0)
      + u2 * (A1 * h0 - A0 * h1)
  rw [hR, mul_zero] at key
  exact hu ((mul_eq_zero.1 key).resolve_left hA)

/-- The cross-product pairing with a nondegenerate triangle `a, b` is nonzero when `n·u ≠ 0`. -/
theorem ve8_v3_heights_cross_ne (a b n u : ℝ³) (ha : ⟪n, a⟫ = 0) (hb : ⟪n, b⟫ = 0)
    (hA : cross a b ≠ 0) (hu : ⟪n, u⟫ ≠ 0) : ⟪cross a b, u⟫ ≠ 0 := by
  have hsq : (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2
      + (a 0 * b 1 - a 1 * b 0) ^ 2 ≠ 0 := by
    intro h
    apply hA
    have s0 : (a 1 * b 2 - a 2 * b 1) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (a 2 * b 0 - a 0 * b 2), sq_nonneg (a 0 * b 1 - a 1 * b 0)])
        (sq_nonneg _)
    have s1 : (a 2 * b 0 - a 0 * b 2) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (a 1 * b 2 - a 2 * b 1), sq_nonneg (a 0 * b 1 - a 1 * b 0)])
        (sq_nonneg _)
    have s2 : (a 0 * b 1 - a 1 * b 0) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (a 1 * b 2 - a 2 * b 1), sq_nonneg (a 2 * b 0 - a 0 * b 2)])
        (sq_nonneg _)
    have e0 : a 1 * b 2 - a 2 * b 1 = 0 := (pow_eq_zero_iff two_ne_zero).1 s0
    have e1 : a 2 * b 0 - a 0 * b 2 = 0 := (pow_eq_zero_iff two_ne_zero).1 s1
    have e2 : a 0 * b 1 - a 1 * b 0 = 0 := (pow_eq_zero_iff two_ne_zero).1 s2
    ext i
    fin_cases i <;> simp [cross, e0, e1, e2]
  have ha' : n 0 * a 0 + n 1 * a 1 + n 2 * a 2 = 0 := by
    have h := ha
    simp [PiLp.inner_apply, Fin.sum_univ_three] at h
    linear_combination h
  have hb' : n 0 * b 0 + n 1 * b 1 + n 2 * b 2 = 0 := by
    have h := hb
    simp [PiLp.inner_apply, Fin.sum_univ_three] at h
    linear_combination h
  have hu' : n 0 * u 0 + n 1 * u 1 + n 2 * u 2 ≠ 0 := by
    intro h
    apply hu
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    linear_combination h
  intro h
  have h' := h
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three] at h'
  apply ve8_v3_heights_alg_ne (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2)
    (a 0 * b 1 - a 1 * b 0) (n 0) (n 1) (n 2) (u 0) (u 1) (u 2)
    (by linear_combination (b 0) * ha' - (a 0) * hb') (by linear_combination (b 1) * ha' - (a 1) * hb')
    (by linear_combination (b 2) * ha' - (a 2) * hb') hsq hu'
  linear_combination h'

/-- Sign lemma: from `R f6 = Q f1` with `f1, f6 < 0` and `R ≠ 0`, `R Q > 0`. -/
theorem ve8_v3_heights_RQ (R Q f1 f6 : ℝ) (h : R * f6 = Q * f1) (hf1 : f1 < 0) (hf6 : f6 < 0)
    (hR : R ≠ 0) : 0 < R * Q := by
  have hQ : Q ≠ 0 := by
    intro hQ0
    rw [hQ0, zero_mul] at h
    exact hR ((mul_eq_zero.1 h).resolve_right hf6.ne)
  have key : R * Q * f6 = Q ^ 2 * f1 := by linear_combination Q * h
  have hQ2 : 0 < Q ^ 2 := lt_of_le_of_ne (sq_nonneg Q) (Ne.symm (pow_ne_zero 2 hQ))
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hc hf6.le, mul_pos hQ2 (neg_pos.2 hf1)]

/-- **Provable variant (weakened):** the three heights are positive, assuming the triangle `0, 3, 5`
is nondegenerate (`cross (x 3 - x 5) (x 0 - x 5) ≠ 0`). -/
theorem ve8_v3_heights_w (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3)
    (hN3 : ⟪F.N 3, a2u x⟫ ≤ 0) (hA : cross (x 3 - x 5) (x 0 - x 5) ≠ 0) :
    0 < ⟪cellRimScalar cell0536 2 0 3 1 x • cross (x 3 - x 6) (x 0 - x 5), a2v3 x F⟫ ∧
    0 < ⟪cellRimScalar cell0536 2 0 3 1 x • cross (x 5 - x 3) (x 6 - x 0), a2v3 x F⟫ ∧
    0 < ⟪cellRimScalar cell0536 2 0 3 1 x • cross (x 5 - x 0) (x 3 - x 6), a2v3 x F⟫ := by
  obtain ⟨lam, kap, hl, hk, hw⟩ := ve8_v3_cone5 x F hb3 hN3
  rw [hw]
  have hs : cellRimScalar cell0536 2 0 3 1 x = ⟪cross (x 3 - x 5) (x 0 - x 5), x 1 - x 3⟫ := by
    unfold cellRimScalar
    rw [ite_eq_left (by decide)]
    have e1 : cell0536.r (2 + 1) = 5 := by decide
    have e2 : cell0536.r 2 = 3 := by decide
    have e0 : cell0536.r 0 = 0 := by decide
    rw [e1, e2, e0]
    simp [Split.det3, cross, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  rw [hs]
  have ha : ⟪F.N 3, x 3 - x 5⟫ = 0 := by
    rw [← F.hN 3 (x 3) (x 5), F.zero 3 3 (by decide), F.zero 3 5 (by decide), sub_zero]
  have hb : ⟪F.N 3, x 0 - x 5⟫ = 0 := by
    rw [← F.hN 3 (x 0) (x 5), F.zero 3 0 (by decide), F.zero 3 5 (by decide), sub_zero]
  have f1 : ⟪F.N 3, x 1 - x 3⟫ < 0 := by
    rw [← F.hN 3 (x 1) (x 3), F.zero 3 3 (by decide), sub_zero]
    exact F.neg 3 1 (by decide)
  have f6 : ⟪F.N 3, x 6 - x 0⟫ < 0 := by
    rw [← F.hN 3 (x 6) (x 0), F.zero 3 0 (by decide)]
    have := F.neg 3 6 (by decide)
    linarith
  have hkey := ve8_v3_heights_bc (x 3 - x 5) (x 0 - x 5) (x 6 - x 0) (x 1 - x 3) (F.N 3) ha hb
  have hR := ve8_v3_heights_cross_ne (x 3 - x 5) (x 0 - x 5) (F.N 3) (x 1 - x 3) ha hb hA f1.ne
  have hRQ := ve8_v3_heights_RQ _ _ _ _ hkey f1 f6 hR
  have e1 : ⟪cross (x 3 - x 6) (x 0 - x 5), lam • (x 3 - x 5) + kap • (x 0 - x 5)⟫
      = lam * ⟪cross (x 3 - x 5) (x 0 - x 5), x 6 - x 0⟫ := by
    simp [cross, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have e2 : ⟪cross (x 5 - x 3) (x 6 - x 0), lam • (x 3 - x 5) + kap • (x 0 - x 5)⟫
      = kap * ⟪cross (x 3 - x 5) (x 0 - x 5), x 6 - x 0⟫ := by
    simp [cross, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have e3 : ⟪cross (x 5 - x 0) (x 3 - x 6), lam • (x 3 - x 5) + kap • (x 0 - x 5)⟫
      = lam * ⟪cross (x 3 - x 5) (x 0 - x 5), x 6 - x 0⟫ := by
    simp [cross, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, e1, e2, e3]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_pos hl hRQ]
  · nlinarith [mul_pos hk hRQ]
  · nlinarith [mul_pos hl hRQ]




end Minimality.T24.Cell
