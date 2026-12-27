module

public import MathlibSubset
public import Minimality.A48b

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17
open Minimality.ChainAssembly Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.O38Pencil Minimality.O38SubC
open Minimality.A35
open Filter Topology

namespace Minimality.A50

variable {x : Fin 7 → ℝ³}

/-! ## generic pieces -/

/-- strict Cauchy-Schwarz for `u, b` with a vector `N` normal to `b` and not to `u`, `b ≠ 0`. -/
theorem gamma_pos (u b N : ℝ³) (hb : ⟪N, b⟫ = 0) (hu : ⟪N, u⟫ ≠ 0) (hb0 : 0 < ⟪b, b⟫) :
    0 < ⟪u, u⟫ * ⟪b, b⟫ - ⟪u, b⟫ * ⟪u, b⟫ := by
  have hcs := real_inner_mul_inner_self_le u b
  have hcs' : 0 ≤ ⟪u, u⟫ * ⟪b, b⟫ - ⟪u, b⟫ * ⟪u, b⟫ := by
    have := real_inner_comm u b
    linarith only [hcs]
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

/-! ## the double tie: scalar identities -/

theorem row_mk3 (b d1 d2 u : ℝ³) (σ s : ℝ) {dep E : ℝ³}
    (h1 : LexPos3 (s * ⟪dep, b⟫) (s * ⟪dep, d1⟫) (s * ⟪dep, d2⟫))
    (h2 : LexPos3 (σ * s * Minimality.det3 E u b) (σ * s * Minimality.det3 E u d1)
        (σ * s * Minimality.det3 E u d2)) :
    ∃ s' : ℝ, LexPos3 (s' * ⟪dep, b⟫) (s' * ⟪dep, d1⟫) (s' * ⟪dep, d2⟫) ∧
      LexPos3 (σ * s' * Minimality.det3 E u b) (σ * s' * Minimality.det3 E u d1)
        (σ * s' * Minimality.det3 E u d2) := ⟨s, h1, h2⟩

end Minimality.A50
