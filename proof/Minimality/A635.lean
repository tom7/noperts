module

public import Minimality.FootView126
public import Minimality.Wire60
public import Minimality.Res236K
public import Minimality.K3Common
public import Minimality.U36g

@[expose] public section

set_option autoImplicit false

/-!
# A635: exact general-G identities at `V126` on `Res236W` (Carbon A635, checked in Lean)

Notation: `G = Gm x`, `X = G11, Y = G22, i = -G01, j = -G02, k = -G12`, `M00 = X Y - k^2`,
`V126 = capView (0, Y+k, X+k)`, `P0 = capView (M00, iY+jk, ik+Xj)` (so `G P0 = det G * e0`).
-/

namespace Minimality.A635

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame

variable {x : Fin 7 → ℝ³}

/-! ### frame calculus -/

theorem V126_cap (x : Fin 7 → ℝ³) : V126 x = capView x 0 (A126 x) (B126 x) := by
  simp [V126, capView]

theorem e0_cap (x : Fin 7 → ℝ³) : x 0 - x 1 = capView x 1 0 0 := by simp [capView]
theorem e2_cap (x : Fin 7 → ℝ³) : x 2 - x 1 = capView x 0 1 0 := by simp [capView]
theorem e6_cap (x : Fin 7 → ℝ³) : x 6 - x 1 = capView x 0 0 1 := by simp [capView]

theorem inner_cap_cap (x : Fin 7 → ℝ³) (a b c a' b' c' : ℝ) :
    ⟪capView x a b c, capView x a' b' c'⟫ =
      a * (Gm x 0 0 * a' + Gm x 0 1 * b' + Gm x 0 2 * c') +
      b * (Gm x 0 1 * a' + Gm x 1 1 * b' + Gm x 1 2 * c') +
      c * (Gm x 0 2 * a' + Gm x 1 2 * b' + Gm x 2 2 * c') := by
  have g00 : ⟪x 0 - x 1, x 0 - x 1⟫ = Gm x 0 0 := by simp [Gm, frameGram]
  have g01 : ⟪x 0 - x 1, x 2 - x 1⟫ = Gm x 0 1 := by simp [Gm, frameGram]
  have g02 : ⟪x 0 - x 1, x 6 - x 1⟫ = Gm x 0 2 := by simp [Gm, frameGram]
  have g11 : ⟪x 2 - x 1, x 2 - x 1⟫ = Gm x 1 1 := by simp [Gm, frameGram]
  have g12 : ⟪x 2 - x 1, x 6 - x 1⟫ = Gm x 1 2 := by simp [Gm, frameGram]
  have g22 : ⟪x 6 - x 1, x 6 - x 1⟫ = Gm x 2 2 := by simp [Gm, frameGram]
  have g10 : ⟪x 2 - x 1, x 0 - x 1⟫ = Gm x 0 1 := by rw [real_inner_comm]; exact g01
  have g20 : ⟪x 6 - x 1, x 0 - x 1⟫ = Gm x 0 2 := by rw [real_inner_comm]; exact g02
  have g21 : ⟪x 6 - x 1, x 2 - x 1⟫ = Gm x 1 2 := by rw [real_inner_comm]; exact g12
  simp only [capView, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, g00, g01, g02, g11, g12, g22, g10, g20, g21]
  ring

theorem Gm_symm' (x : Fin 7 → ℝ³) :
    Gm x 1 0 = Gm x 0 1 ∧ Gm x 2 0 = Gm x 0 2 ∧ Gm x 2 1 = Gm x 1 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simpa [Gm] using
    (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) _) _).symm

theorem inner_e2_cap (x : Fin 7 → ℝ³) (a b c : ℝ) :
    ⟪x 2 - x 1, capView x a b c⟫ = Gm x 0 1 * a + Gm x 1 1 * b + Gm x 1 2 * c := by
  rw [e2_cap, inner_cap_cap]; ring

theorem inner_e6_cap (x : Fin 7 → ℝ³) (a b c : ℝ) :
    ⟪x 6 - x 1, capView x a b c⟫ = Gm x 0 2 * a + Gm x 1 2 * b + Gm x 2 2 * c := by
  rw [e6_cap, inner_cap_cap]; ring

/-- `foot vector = capView (-p, 1-q-lam, lam-r)`; i.e. `-footVec = (p, q-1+lam, r-lam)`. -/
theorem footVec_cap (F : S0xFac 9 s0x_S24 x) :
    footVec (x 2) (x 6) (x 3) = capView x (-oblX0 x 3) (1 - oblX2 x 3 - footLam (x 2) (x 6) (x 3))
      (footLam (x 2) (x 6) (x 3) - oblX6 x 3) := by
  have h3 := Res236K.hrep' F 3
  rw [footVec_eq]
  simp only [capView] at h3 ⊢
  linear_combination (norm := module) (-1 : ℝ) • h3

/-- the tie of the foot vector in frame coordinates. -/
theorem foot_tie_coord (F : S0xFac 9 s0x_S24 x) :
    Gm x 0 1 * (-oblX0 x 3) + Gm x 1 1 * (1 - oblX2 x 3 - footLam (x 2) (x 6) (x 3)) +
        Gm x 1 2 * (footLam (x 2) (x 6) (x 3) - oblX6 x 3) =
      Gm x 0 2 * (-oblX0 x 3) + Gm x 1 2 * (1 - oblX2 x 3 - footLam (x 2) (x 6) (x 3)) +
        Gm x 2 2 * (footLam (x 2) (x 6) (x 3) - oblX6 x 3) := by
  have hne : x 2 ≠ x 6 := (Minimality.H24.SAT.inj_of_fac F).ne (by decide)
  have ht := footVec_tie (C := x 3) hne
  have h : ⟪x 2 - x 1, footVec (x 2) (x 6) (x 3)⟫ = ⟪x 6 - x 1, footVec (x 2) (x 6) (x 3)⟫ := by
    rw [inner_sub_left, inner_sub_left, ht]
  rw [footVec_cap F, inner_e2_cap, inner_e6_cap] at h
  exact h

/-! ### pure real identities -/

theorem n2_pure {G01 G02 G11 G12 G22 p q r lam om : ℝ} (hp : 0 < p) (hB : 0 < G11 - G12)
    (hrl : 0 < r - lam) (hj : G01 ≤ G11 - G12 + G02)
    (hL : 0 < -p + (1 - q - lam) - om * (lam - r))
    (tie : G01 * (-p) + G11 * (1 - q - lam) + G12 * (lam - r) =
      G02 * (-p) + G12 * (1 - q - lam) + G22 * (lam - r)) :
    (G22 - G12) - om * (G11 - G12) < 0 := by
  have key : (r - lam) * ((G22 - G12) - om * (G11 - G12)) =
      -(G11 - G12) * (-p + (1 - q - lam) - om * (lam - r)) - p * (G11 - G12 + G02 - G01) := by
    linear_combination tie
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg hrl.le hn, mul_pos hB hL, mul_nonneg hp.le (sub_nonneg.2 hj)]

theorem n4_pure {G01 G02 G11 G12 G22 p q r lam om : ℝ} (hp : 0 < p) (hA : 0 < G22 - G12)
    (hql : 0 < q - 1 + lam) (hi : G02 ≤ G22 - G12 + G01)
    (hL : 0 < -p - om * (1 - q - lam) + (lam - r))
    (tie : G01 * (-p) + G11 * (1 - q - lam) + G12 * (lam - r) =
      G02 * (-p) + G12 * (1 - q - lam) + G22 * (lam - r)) :
    (G11 - G12) - om * (G22 - G12) < 0 := by
  have key : (q - 1 + lam) * ((G11 - G12) - om * (G22 - G12)) =
      -(G22 - G12) * (-p - om * (1 - q - lam) + (lam - r)) - p * (G22 - G12 + G01 - G02) := by
    linear_combination (-1 : ℝ) * tie
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg hql.le hn, mul_pos hA hL, mul_nonneg hp.le (sub_nonneg.2 hi)]

/-! ### N2 and N4 at V126 -/

theorem p3_pos (F : S0xFac 9 s0x_S24 x) : 0 < oblX0 x 3 :=
  (M4.type24OfFac F).X0_pos (v := 3) (by decide)

/-- **N2 . V126 < 0** on the `Res236W` context when `j <= X + i + k`. -/
theorem n2_V126_neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hj : Gm x 0 1 ≤ Gm x 1 1 - Gm x 1 2 + Gm x 0 2) : ⟪F.N 2, V126 x⟫ < 0 := by
  have hO : OB1 x := hCR.1
  have HR := Wire60.holeRows_of_qr hCR hq hr
  obtain ⟨b1, b2⟩ := U36g.lam_bounds F hO HR
  obtain ⟨hA, hB, hM, -⟩ := v126_pos_of_ob1 F hO
  have hp := p3_pos F
  have tie := foot_tie_coord F
  have hc : 0 < -F.f 2 (x 1) := neg_pos.2 (F.neg 2 1 (by decide))
  have hW := hR.1
  rw [footVec_cap F, Res236K.inner_cap2] at hW
  have hL := (mul_pos_iff_of_pos_left hc).1 hW
  have hB' : 0 < Gm x 1 1 - Gm x 1 2 := by unfold B126 at hB; exact hB
  have := n2_pure (om := omega5 x) hp hB' (by linarith) hj hL tie
  rw [V126_cap, Res236K.inner_cap2]
  unfold A126 B126
  have h0 := mul_neg_of_pos_of_neg hc (show 0 + (Gm x 2 2 - Gm x 1 2) - omega5 x * (Gm x 1 1 - Gm x 1 2) < 0 by linarith)
  exact h0

/-- **N4 . V126 < 0** (mirror) when `i <= Y + j + k`. -/
theorem n4_V126_neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F)
    (hi : Gm x 0 2 ≤ Gm x 2 2 - Gm x 1 2 + Gm x 0 1) : ⟪F.N 4, V126 x⟫ < 0 := by
  have hO : OB1 x := hCR.1
  have HR := Wire60.holeRows_of_qr hCR hq hr
  obtain ⟨b1, b2⟩ := U36g.lam_bounds F hO HR
  obtain ⟨hA, hB, hM, -⟩ := v126_pos_of_ob1 F hO
  have hp := p3_pos F
  have tie := foot_tie_coord F
  have hc : 0 < -F.f 4 (x 1) := neg_pos.2 (F.neg 4 1 (by decide))
  have hW := hR.2.1
  rw [footVec_cap F, Res236K.inner_cap4] at hW
  have hL := (mul_pos_iff_of_pos_left hc).1 hW
  have hA' : 0 < Gm x 2 2 - Gm x 1 2 := by unfold A126 at hA; exact hA
  have := n4_pure (om := omega4 x) hp hA' (by linarith) hi hL tie
  rw [V126_cap, Res236K.inner_cap4]
  unfold A126 B126
  exact mul_neg_of_pos_of_neg hc (show 0 - omega4 x * (Gm x 2 2 - Gm x 1 2) + (Gm x 1 1 - Gm x 1 2) < 0 by linarith)

/-- at least one of `N2 . V126 < 0`, `N4 . V126 < 0` always holds on the context. -/
theorem one_of_n2_n4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) :
    ⟪F.N 2, V126 x⟫ < 0 ∨ ⟪F.N 4, V126 x⟫ < 0 := by
  obtain ⟨hA, hB, -, -⟩ := v126_pos_of_ob1 F hCR.1
  unfold A126 at hA
  unfold B126 at hB
  by_cases hj : Gm x 0 1 ≤ Gm x 1 1 - Gm x 1 2 + Gm x 0 2
  · exact Or.inl (n2_V126_neg F hCR hq hr hR hj)
  · refine Or.inr (n4_V126_neg F hCR hq hr hR ?_)
    push Not at hj
    linarith

/-! ### N3 and the K3 / Alt-B identities -/

/-- `P0 = G^{-1} e0 * det G` as a frame vector. -/
noncomputable def P0_126 (x : Fin 7 → ℝ³) : ℝ³ :=
  capView x (M00_126 x) (-Gm x 0 1 * Gm x 2 2 + Gm x 0 2 * Gm x 1 2)
    (Gm x 0 1 * Gm x 1 2 - Gm x 1 1 * Gm x 0 2)

/-- `M00 * Z = V126 + alpha * P0` for every `Z = capView alpha beta gamma` with `z2 = z6 = 1`. -/
theorem Z_identity (x : Fin 7 → ℝ³) (α β γ : ℝ)
    (h2 : ⟪x 2 - x 1, capView x α β γ⟫ = 1) (h6 : ⟪x 6 - x 1, capView x α β γ⟫ = 1) :
    M00_126 x • capView x α β γ = V126 x + α • P0_126 x := by
  rw [inner_e2_cap] at h2
  rw [inner_e6_cap] at h6
  have hb : M00_126 x * β = (Gm x 2 2 - Gm x 1 2) + α * (-Gm x 0 1 * Gm x 2 2 + Gm x 0 2 * Gm x 1 2) := by
    unfold M00_126; linear_combination Gm x 2 2 * h2 - Gm x 1 2 * h6
  have hc : M00_126 x * γ = (Gm x 1 1 - Gm x 1 2) + α * (Gm x 0 1 * Gm x 1 2 - Gm x 1 1 * Gm x 0 2) := by
    unfold M00_126; linear_combination Gm x 1 1 * h6 - Gm x 1 2 * h2
  rw [V126_cap, P0_126]
  simp only [capView, A126, B126] at hb hc ⊢
  linear_combination (norm := module) hb • (x 2 - x 1) + hc • (x 6 - x 1)

/-- **N3 . V126 = M00 (N3 . Z) - alpha (N3 . P0)**; sign conclusion.  CAUTION: `hK3 : N5.Z < 0` is K3's own conjunct, not
its failure (see `h126_five_lt_one`), so this does not apply where K3 fails at that conjunct. -/
theorem n3_V126_neg (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (Z : ℝ³)
    (h2 : ⟪x 2 - x 1, Z⟫ = 1) (h6 : ⟪x 6 - x 1, Z⟫ = 1)
    (hK3 : ⟪F.N 5, Z⟫ < 0) (h56 : ⟪F.N 3, Z⟫ ≤ 0) (hP : 0 < ⟪F.N 3, P0_126 x⟫) :
    ⟪F.N 3, V126 x⟫ < 0 := by
  obtain ⟨-, -, hM, -⟩ := v126_pos_of_ob1 F hO
  obtain ⟨α, β, γ, hZ⟩ := Res236K.exists_cap F Z
  have hid := Z_identity x α β γ (hZ ▸ h2) (hZ ▸ h6)
  rw [← hZ] at hid
  have hα : 0 < α := by
    rw [hZ, Res236K.inner_cap5] at hK3
    by_contra hn
    push Not at hn
    nlinarith [F.neg 5 0 (by decide), mul_nonneg_of_nonpos_of_nonpos hn (F.neg 5 0 (by decide)).le]
  have hi := congrArg (fun v => ⟪F.N 3, v⟫) hid
  simp only [inner_smul_right, inner_add_right] at hi
  nlinarith [mul_pos hα hP, mul_nonneg hM.le (neg_nonneg.2 h56)]

/-- the depth pattern `(6, 3)` below `(4, 5)` (Alt-B). -/
def AltB (x : Fin 7 → ℝ³) : Prop := max (h126 x 6) (h126 x 3) < min (h126 x 4) (h126 x 5)

/-- the depth pattern `(4, 5)` below `min 1 (h3)` (Alt-A, the residual). -/
def AltA (x : Fin 7 → ℝ³) : Prop :=
  h126 x 4 < min 1 (h126 x 3) ∧ h126 x 5 < min 1 (h126 x 3)

theorem det_Gm_pos (F : S0xFac 9 s0x_S24 x) : 0 < (Gm x).det := by
  have hE := frameE_det_ne_of_fac F
  have hG : (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 = Gm x := by
    ext a b
    simp [Gm, frameGram, Matrix.mul_apply, Fin.sum_univ_three, frameE, PiLp.inner_apply]
    ring
  rw [← hG, Matrix.det_mul, Matrix.det_transpose]
  exact mul_self_pos.2 hE

theorem inner_obl_P0 (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    ⟪x v - x 1, P0_126 x⟫ = oblX0 x v * (Gm x).det := by
  rw [Res236K.hrep' F v, P0_126, inner_cap_cap]
  obtain ⟨s01, s02, s12⟩ := Gm_symm' x
  rw [Matrix.det_fin_three, s01, s02, s12]
  unfold M00_126
  ring

/-- **`N5.Z < 0` forces `h126(5) < 1 = h126(6)`**, so Alt-B is impossible.  CAUTION (a635chk 12-17): `N5.Z < 0` is the
K3 closer's own conjunct, so this is NOT a consequence of K3 *failure*; on the Res236W stratum K3 fails exactly there
(`N5.Z >= 0` on 5,419 / 5,423 sampled points).  Carbon A635 had this sign inverted. -/
theorem h126_five_lt_one (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (Z : ℝ³)
    (hZ0 : ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5)
    (h2 : ⟪x 2 - x 1, Z⟫ = 1) (h6 : ⟪x 6 - x 1, Z⟫ = 1) (hK3 : ⟪F.N 5, Z⟫ < 0) :
    h126 x 5 < 1 := by
  obtain ⟨-, -, hM, -⟩ := v126_pos_of_ob1 F hO
  obtain ⟨α, β, γ, hZ⟩ := Res236K.exists_cap F Z
  have hid := Z_identity x α β γ (hZ ▸ h2) (hZ ▸ h6)
  rw [← hZ] at hid
  have hα : 0 < α := by
    rw [hZ, Res236K.inner_cap5] at hK3
    by_contra hn
    push Not at hn
    nlinarith [F.neg 5 0 (by decide), mul_nonneg_of_nonpos_of_nonpos hn (F.neg 5 0 (by decide)).le]
  have hp5 : 0 < oblX0 x 5 := (M4.type24OfFac F).X0_pos (v := 5) (by decide)
  have hD := det_Gm_pos F
  have hz5 : ⟪x 5 - x 1, Z⟫ = 1 := by
    rw [Res236K.hrep' F 5]
    simp only [capView, inner_add_left, real_inner_smul_left]
    rw [hZ0, h2, h6]
    field_simp
    ring
  have hi := congrArg (fun v => ⟪x 5 - x 1, v⟫) hid
  simp only [inner_smul_right, inner_add_right, hz5, inner_obl_P0 F 5] at hi
  have hh : h126 x 5 = ⟪x 5 - x 1, V126 x⟫ / M00_126 x := rfl
  rw [hh, div_lt_one hM]
  nlinarith [mul_pos hα (mul_pos hp5 hD)]

theorem altB_false (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (Z : ℝ³)
    (hZ0 : ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5)
    (h2 : ⟪x 2 - x 1, Z⟫ = 1) (h6 : ⟪x 6 - x 1, Z⟫ = 1) (hK3 : ⟪F.N 5, Z⟫ < 0) :
    ¬ AltB x := by
  obtain ⟨-, -, hM, -⟩ := v126_pos_of_ob1 F hO
  have h5 := h126_five_lt_one F hO Z hZ0 h2 h6 hK3
  have h60 := (h126_260 F hM.ne').2.1
  intro hB
  unfold AltB at hB
  have := lt_of_le_of_lt (le_max_left _ _) hB
  have h2' := lt_of_lt_of_le this (min_le_right _ _)
  linarith

end Minimality.A635
