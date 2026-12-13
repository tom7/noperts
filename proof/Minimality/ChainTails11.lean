module

public import Minimality.ChainTails10

/-!
# ChainTails11 — `A330` / `A331` `B236_4 > 0` identity (`HT246`)

Proves `b236_4_pos` (and `pi24` mirror `b236_5_pos`):
`B236_4 x := Yf x 3 0 * (1 - Yf x 4 1 - Yf x 4 2) + Yf x 4 0 * (Yf x 3 1 + Yf x 3 2 - 1) > 0`
on all valid `S0xFac 9 s0x_S24 x` with `0 < Yf x 3 0`, via the exact identity
`p * (-⟪F.N 7, x 4 - x 2⟫) = (-F.f 7 (x 1)) * B236_4 x` and `-⟪F.N 7, x 4 - x 2⟫ = -F.f 7 (x 4) > 0`.
-/

namespace Minimality.ChainTails11

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT Minimality.T24.Sym
open Minimality.Frame Minimality.CoverOB1 Minimality.TailK2Close

/-- `A330 / A331` positive `236`-separation quantity `B236_4 x` (distinct from `TailK2Wire.Dcls`). -/
@[expose] public noncomputable def B236_4 (x : Fin 7 → ℝ³) : ℝ :=
  Yf x 3 0 * (1 - Yf x 4 1 - Yf x 4 2) + Yf x 4 0 * (Yf x 3 1 + Yf x 3 2 - 1)

/-- **`[A330 / A331]`:** On every `F : S0xFac 9 s0x_S24 x` with `0 < Yf x 3 0`,
`p * (-⟪F.N 7, x 4 - x 2⟫) = (-F.f 7 (x 1)) * B236_4 x` and `0 < B236_4 x`. -/
public theorem b236_4_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hp : 0 < Yf x 3 0) :
    0 < B236_4 x := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hneg4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have hneg1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have h42 : -⟪F.N 7, x 4 - x 2⟫ = -F.f 7 (x 4) := by
    rw [F.inner_sub 7 4 2, F.zero 7 2 (by decide), sub_zero]
  have expand : ∀ j : Fin 7, F.f 7 (x j) - F.f 7 (x 1) =
      Yf x j 0 * (F.f 7 (x 0) - F.f 7 (x 1)) + Yf x j 1 * (F.f 7 (x 2) - F.f 7 (x 1)) +
        Yf x j 2 * (F.f 7 (x 6) - F.f 7 (x 1)) := by
    intro j
    have hj := Minimality.Frame.frame_eq x 1 0 2 6 hE j
    have hsub : x j - x 1 =
        Yf x j 0 • (x 0 - x 1) + Yf x j 1 • (x 2 - x 1) + Yf x j 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using hj
    have hdot := congrArg (fun v => ⟪F.N 7, v⟫) hsub
    simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
  have ev73 := expand 3
  have ev74 := expand 4
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev73
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev74
  have h70 : Yf x 3 0 * (F.f 7 (x 0) - F.f 7 (x 1)) =
      -(Yf x 3 1 + Yf x 3 2 - 1) * (-F.f 7 (x 1)) := by
    linear_combination -ev73
  have hid : Yf x 3 0 * (-F.f 7 (x 4)) = (-F.f 7 (x 1)) * B236_4 x := by
    dsimp only [B236_4]
    linear_combination -Yf x 3 0 * ev74 - Yf x 4 0 * h70
  have hpos_lhs : 0 < Yf x 3 0 * (-F.f 7 (x 4)) := mul_pos hp (neg_pos.mpr hneg4)
  rw [hid] at hpos_lhs
  exact pos_of_mul_pos_right hpos_lhs (neg_pos.mpr hneg1).le

/-- `pi24` mirror of `b236_4_pos`: `0 < B236_4 (x ∘ pi24)`. -/
public theorem b236_5_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hp' : 0 < Yf (x ∘ pi24) 3 0) :
    0 < B236_4 (x ∘ pi24) :=
  b236_4_pos (sym24 F) hp'

end Minimality.ChainTails11
