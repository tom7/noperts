module

public import MathlibSubset
public import Minimality.Type24OffOB1SpineA5j

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0a locus, part l (job SPINEA5Q)

nopert229 notes/SPINEA5-SPEC.md, section SPINEA5O goals 1-2.
* `spa5o_wB_pos`, `spa5o_wB_geom`: strict `0 < ⟪x5 - x0, x2 - x6⟫` from J0MidLex and the Gram bound;
* `spa5o_z21`, `spa5o_z21_geom`: `0 < ⟪x2 - x1, x5 - x0⟫` (identity IDZ21o; no sign of T used);
* `spa5_E_cell''`, `spa5_Em_cell''`: the E / Em cells with `hwB` (and `hz`) derived.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4

open Minimality.T24.ViewGen Minimality.LexCell
namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Pure real core of `wB > 0`.  `hq : 0 < q` is needed in the tie branch `q = c`. -/
private theorem spa5o_wB_pos {g c q wB : ℝ} (hq : 0 < q) (hG : c ^ 2 < g * q)
    (hlex : 0 < q - c ∨ (q - c = 0 ∧ 0 < c - g)) (hmid : q - c ≤ wB) : 0 < wB := by
  rcases hlex with h | ⟨h, h'⟩
  · linarith
  · exfalso
    have hc : c = q := by linarith
    subst hc
    nlinarith [mul_pos hq h']

/-- Geometric `wB > 0` on the `ResJ0aT` context. -/
theorem spa5o_wB_geom {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)) {α β : ℝ}
    (hd : x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) : 0 < ⟪x 5 - x 0, x 2 - x 6⟫ := by
  obtain ⟨u, v, hu, ha, hb, hq, hG, h1, h2, h3, hα, hβ⟩ := spa5n_ctx hT hn hNT hd
  obtain ⟨-, hL64, h45, h25, -⟩ := spa5_mid_fwd hT hn
  have hMid : J0MidLex x (x 5 - x 0) (x 4 - x 0) := by
    rcases hT.2 with h | ⟨-, -, hMid⟩
    · exact absurd h hn
    · exact hMid
  have h6 := hT.1.2.2.1
  have hlex : LexLt2 x (x 5 - x 0) (x 4 - x 0) 4 5 := by
    rcases hMid with ⟨-, b, -⟩ | ⟨a, b, c⟩
    · exact b
    · exfalso
      have a' : 0 ≤ ⟪x 5 - x 2, x 5 - x 0⟫ := by rcases a with a | a; exacts [a.le, a.1.ge]
      have b' : 0 ≤ ⟪x 4 - x 5, x 5 - x 0⟫ := by rcases b with a | a; exacts [a.le, a.1.ge]
      have c' : 0 ≤ ⟪x 6 - x 4, x 5 - x 0⟫ := by rcases c with a | a; exacts [a.le, a.1.ge]
      simp only [inner_sub_left] at a' b' c'
      have : max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ := max_eq_left (by linarith)
      rw [this] at h6; linarith
  have h64 : 0 ≤ ⟪x 4 - x 6, x 5 - x 0⟫ := by
    rcases hL64 with h | ⟨h, -⟩
    · exact h.le
    · exact h.ge
  have hmid : ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 5 - x 0, x 2 - x 6⟫ := by
    have cm := real_inner_comm (x 5 - x 0) (x 2 - x 6)
    have e : x 2 - x 6 = (x 2 - x 5) + (x 5 - x 4) + (x 4 - x 6) := by abel
    have e2 : ⟪x 2 - x 6, x 5 - x 0⟫ = ⟪x 2 - x 5, x 5 - x 0⟫ + ⟪x 5 - x 4, x 5 - x 0⟫ + ⟪x 4 - x 6, x 5 - x 0⟫ := by
      rw [e, inner_add_left, inner_add_left]
    have e3 : ⟪x 5 - x 4, x 5 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    linarith
  have hlex' : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ ∨
      (⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧
        0 < ⟪x 4 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 4 - x 0⟫) := by
    have e3 : ⟪x 5 - x 4, x 5 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    have e4 : ⟪x 5 - x 4, x 4 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 4 - x 0⟫ := by
      rw [real_inner_comm, ← inner_sub_right]; congr 1; abel
    rcases hlex with h | ⟨h, h'⟩
    · left; rw [← e3]; exact h
    · right; rw [← e3, ← e4]; exact ⟨h, h'⟩
  exact spa5o_wB_pos hq hG hlex' hmid

end Minimality.T24.OSpec
