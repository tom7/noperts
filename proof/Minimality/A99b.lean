module

public import Minimality.A97

@[expose] public section

set_option autoImplicit false

/-!
# A99b: the `p >= 1` branch of the guard leaf (Astra A95 sec. 3c), via `tau > 0`
-/

namespace Minimality.A99b

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym
open Minimality.B17 Minimality.Res236K
open Minimality.A59 Minimality.A46 Minimality.A88 Minimality.A65 Minimality.A95 Minimality.A97

variable {x : Fin 7 → ℝ³}

theorem obl3 (F : S0xFac 9 s0x_S24 x) : oblX0 x 3 = Yf x 3 0 := ((TailK1aClose.yf_obl F 3).1).symm
theorem obl4 (F : S0xFac 9 s0x_S24 x) : oblX0 x 4 = Yf x 4 0 := ((TailK1aClose.yf_obl F 4).1).symm

/-- `p - 1 = s (a - 1) + t (d - 1)` (A coordinates) -/
theorem p_sub_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    oblX0 x 3 - 1 = s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by
  have hx3 := hCR.2.2.2.2.2.2.1
  have h0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have e : F.f 5 (x 3) - F.f 5 (x 0) = s * (F.f 5 (x 4) - F.f 5 (x 0)) + t * (F.f 5 (x 5) - F.f 5 (x 0)) := by
    have := congrArg (fun v => ⟪F.N 5, v⟫) hx3
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at this
    linarith
  rw [f5_obl F 3, f5_obl F 4, f5_obl F 5] at e
  have : (oblX0 x 3 - 1 - (s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1))) * F.f 5 (x 0) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h h0.ne

/-- `s tau = nu (p - 1) + hL (d - 1)` with `hL = E . L = s rho - t nu` -/
theorem s_tau (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    s * tau x = nu x * (oblX0 x 3 - 1) + ⟪x 6 - x 2, x 3 - x 0⟫ * (oblX0 x 5 - 1) := by
  have hx3 := hCR.2.2.2.2.2.2.1
  have hL : ⟪x 6 - x 2, x 3 - x 0⟫ = s * rho x - t * nu x := by
    have h : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := by rw [hx3]
    rw [h, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    unfold rho nu
    have e1 : ⟪x 6 - x 2, x 4 - x 0⟫ = ⟪x 4 - x 0, x 6 - x 2⟫ := real_inner_comm _ _
    have e2 : ⟪x 4 - x 0, x 2 - x 6⟫ = -⟪x 4 - x 0, x 6 - x 2⟫ := by
      rw [← inner_neg_right]; congr 1; abel
    have e3 : ⟪x 6 - x 2, x 5 - x 0⟫ = ⟪x 5 - x 0, x 6 - x 2⟫ := real_inner_comm _ _
    have e4 : ⟪x 5 - x 0, x 2 - x 6⟫ = -⟪x 5 - x 0, x 6 - x 2⟫ := by
      rw [← inner_neg_right]; congr 1; abel
    rw [e2, e4, e1, e3]; ring
  rw [hL]; unfold tau; rw [p_sub_one F hCR]; ring

theorem tau_pos_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hG : ¬ Guard x)
    (hp1 : 1 ≤ Yf x 3 0) (hpd : Yf x 3 0 < Yf x 5 0) : 0 < tau x := by
  have hs : 0 < s := hCR.2.2.2.2.1
  have hν : 0 < nu x := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  have hL := LE_pos F hCR hq hr hR hG
  have key := s_tau F hCR
  rw [obl3 F] at key
  have hd : 1 < oblX0 x 5 := by
    have : oblX0 x 5 = Yf x 5 0 := ((TailK1aClose.yf_obl F 5).1).symm
    linarith
  have : 0 < s * tau x := by
    rw [key]; nlinarith [mul_nonneg hν.le (sub_nonneg.2 hp1), mul_pos hL (sub_pos.2 hd)]
  exact pos_of_mul_pos_right this hs.le |> fun h => by simpa using h

/-- the `p >= 1` branch (`B5`, `pe < dq` not needed: `d > p` alone gives `tau > 0`) -/
theorem p_ge_one_closed (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hG : ¬ Guard x)
    (hp1 : 1 ≤ Yf x 3 0) (hpd : Yf x 3 0 < Yf x 5 0) (hτ : tau x ≤ 0) : False :=
  absurd (tau_pos_of F hCR hq hr hR hG hp1 hpd) (not_lt.2 hτ)

def Guard1bR5 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → P5 x ≤ 0 →
    ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫ →
    ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫ →
    P4 x ≤ 0 → J8 F < 0 → ⟪x 3 - x 2, x 3 - x 6⟫ ≤ 0 →
    ¬ EdgeOrbitMirror.OrientA x s → ¬ EdgeOrbitMirror.OrientB x t →
    0 ≤ J8 (Sym.sym24 F) → t < 1 → Yf x 3 2 < 1 → ¬ Guard x →
    B5x x ≤ 0 → tau x ≤ 0 → Yf x 3 0 < 1 → False

/-- the statement of `d > p` on the `Guard1bR4` leaf (to be supplied by a99a) -/
def DGtP : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → P5 x ≤ 0 →
    ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫ →
    ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫ →
    P4 x ≤ 0 → J8 F < 0 → ⟪x 3 - x 2, x 3 - x 6⟫ ≤ 0 →
    ¬ EdgeOrbitMirror.OrientA x s → ¬ EdgeOrbitMirror.OrientB x t →
    0 ≤ J8 (Sym.sym24 F) → t < 1 → Yf x 3 2 < 1 → ¬ Guard x →
    B5x x ≤ 0 → tau x ≤ 0 → 1 ≤ Yf x 3 0 → Yf x 3 0 < Yf x 5 0

theorem guard1bR4_of (hdp : DGtP) (h : Guard1bR5) : A97.Guard1bR4 := by
  intro x F s t hCR hq hr hR hP5 e3 e4 hP4 hJ huv oA oB hJ' ht1 hr1 hG hB hτ
  by_cases hp : Yf x 3 0 < 1
  · exact h x F s t hCR hq hr hR hP5 e3 e4 hP4 hJ huv oA oB hJ' ht1 hr1 hG hB hτ hp
  · have hp1 := not_lt.1 hp
    exact p_ge_one_closed F hCR hq hr hR hG hp1
      (hdp x F s t hCR hq hr hR hP5 e3 e4 hP4 hJ huv oA oB hJ' ht1 hr1 hG hB hτ hp1) hτ

end Minimality.A99b
