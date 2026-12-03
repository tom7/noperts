module

public import Minimality.Type24OffOB1K0G1T1b

/-!
# Type24OffOB1K0G1C1

K0 G1 c1 = 1 frame facts: h4 forces c1 <= 1 (k0g1_c1_le_of_h4), wall-branch N1 sign and empty K = 0 disjunct under oblX2 x 3 <= 1, and the pure real sign certificates (iii), I1, I2, I3 of the c1 = 1 slice.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.LexCell Minimality.T24.ViewGen Minimality.T24.K0fc
namespace Minimality.T24.K0fc

variable {x : Fin 7 → ℝ³}

/-! ### 1. h4 forces c1 <= 1 -/

/-- In the K0 frame at `g = 1`, `1 ≤ oblX0 x 4` forces `c1 ≤ 1` (`oblX0 x 4 - 1 = (c1 - 1) b2 / F06`-type identity,
`k0vb_A4`).  `mu`, `kJ`, `p`, `q` are not needed beyond the coordinates (`b2 > 0`). -/
theorem k0g1_c1_le_of_h4 (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) (hg : g = 1) (h4 : 1 ≤ oblX0 x 4) :
    c1 ≤ 1 := by
  have hA := k0vb_A4 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 h4
  obtain ⟨-, -, -, -, hb2, -⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  subst hg
  by_contra h; push Not at h
  nlinarith [mul_pos (sub_pos.2 h) hb2]

/-! ### 2. wall branch and the K = 0 disjunct -/

theorem k0c1_vol_lin (a v w c : ℝ³) : vol3 a (v + w) c = vol3 a v c + vol3 a w c := by
  simp only [vol3, PiLp.add_apply]; ring

theorem k0c1_N1_key (F : S0xFac 9 s0x_S24 x) (v : ℝ³) :
    vol3 (F.N 5) (F.N 1) (F.N 0) * vol3 (x 0 - x 1) v (x 6 - x 1) =
      F.f 5 (x 0) * ⟪F.N 1, v⟫ * F.f 0 (x 6) := by
  rw [vol3_mul_inner (F.N 5) (F.N 1) (F.N 0) (x 0 - x 1) v (x 6 - x 1)]
  have s := fun (t : Fin 9) (a b : Fin 7) => F.inner_sub t a b
  have z := fun (t : Fin 9) (i : Fin 7) (h : i ∈ s0x_S24 t) => F.zero t i h
  rw [s 5 0 1, s 5 6 1, s 1 0 1, s 1 6 1, s 0 0 1, s 0 6 1]
  rw [z 5 1 (by decide), z 5 6 (by decide), z 1 0 (by decide), z 1 1 (by decide),
    z 1 6 (by decide), z 0 0 (by decide), z 0 1 (by decide)]
  ring

/-- The wall-branch option `⟪N1, x3 - x2⟫ < 0` contradicts `oblX2 x 3 ≤ 1`. -/
theorem k0nar5_wall_N1 (F : S0xFac 9 s0x_S24 x) (hX : oblX2 x 3 ≤ 1) : 0 ≤ ⟪F.N 1, x 3 - x 2⟫ := by
  have hdet := omega_ne_zero F
  have hdet' : det24 x ≠ 0 := by
    have : vol3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := k0ws_vol3 _ _ _
    unfold det24; rw [this]; exact hdet
  have z := fun (t : Fin 9) (i : Fin 7) (h : i ∈ s0x_S24 t) => F.zero t i h
  have f5 := F.neg 5 0 (by decide)
  have f1 := F.neg 1 2 (by decide)
  have f0 := F.neg 0 6 (by decide)
  have kw := k0c1_N1_key F (x 3 - x 2)
  have k2 := k0c1_N1_key F (x 2 - x 1)
  have n2 : ⟪F.N 1, x 2 - x 1⟫ = F.f 1 (x 2) := by
    rw [F.inner_sub, z 1 1 (by decide)]; ring
  rw [n2] at k2
  have hP : 0 < F.f 5 (x 0) * F.f 0 (x 6) := mul_pos_of_neg_of_neg f5 f0
  have lin : vol3 (x 0 - x 1) (x 3 - x 1) (x 6 - x 1) =
      vol3 (x 0 - x 1) (x 3 - x 2) (x 6 - x 1) + det24 x := by
    rw [show x 3 - x 1 = (x 3 - x 2) + (x 2 - x 1) by abel, k0c1_vol_lin]; rfl
  have hT : vol3 (F.N 5) (F.N 1) (F.N 0) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at k2
    nlinarith [mul_pos hP (neg_pos.2 f1)]
  have hV : vol3 (x 0 - x 1) (x 3 - x 2) (x 6 - x 1) * F.f 1 (x 2) = ⟪F.N 1, x 3 - x 2⟫ * det24 x := by
    apply mul_left_cancel₀ hT
    unfold det24
    linear_combination F.f 1 (x 2) * kw - ⟪F.N 1, x 3 - x 2⟫ * k2
  have hdiv : vol3 (x 0 - x 1) (x 3 - x 2) (x 6 - x 1) / det24 x = ⟪F.N 1, x 3 - x 2⟫ / F.f 1 (x 2) := by
    rw [div_eq_div_iff hdet' f1.ne]; exact hV
  have hX' : vol3 (x 0 - x 1) (x 3 - x 2) (x 6 - x 1) / det24 x ≤ 0 := by
    unfold oblX2 at hX
    rw [lin, add_div, div_self hdet'] at hX
    linarith
  rw [hdiv] at hX'
  by_contra h; push Not at h
  have := div_pos_of_neg_of_neg h f1
  linarith

theorem k0c1_Z_eq (h3 : K0Orth3 x) (p q mu : ℝ)
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hx2 : x 2 - x 4 = (mu * p) • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4)) :
    ⟪x 0 - x 5, x 3 - x 2⟫ =
      mu * (vmB x * q ^ 2 - vmA x * p * (1 - p)) - vmB x * q := by
  obtain ⟨h03, h06, h36⟩ := h3
  have h30 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h03
  have e1 : x 0 - x 5 = (1 - p) • (x 0 - x 4) + (-q) • (x 3 - x 4) := by
    rw [show x 0 - x 5 = (x 0 - x 4) - (x 5 - x 4) by abel, hx5]; module
  have e2 : x 3 - x 2 = (-(mu * p)) • (x 0 - x 4) + (1 - mu * q) • (x 3 - x 4) + (-1 : ℝ) • (x 6 - x 4) := by
    rw [show x 3 - x 2 = (x 3 - x 4) - (x 2 - x 4) by abel, hx2]; module
  rw [e1, e2]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h03, h06, h30,
    h36]
  unfold vmA vmB; ring

/-- The fifth FC5 disjunct (`K = A p^2 + B q^2 - A p = 0`) is empty under the wall / cell literals and `oblX2 x 3 ≤ 1`. -/
theorem k0nar5_T5_empty (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (p q mu : ℝ)
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hx2 : x 2 - x 4 = (mu * p) • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4))
    (hq : 0 < q) (hX : oblX2 x 3 ≤ 1)
    (hZ : 0 ≤ ⟪x 0 - x 5, x 3 - x 2⟫ ∨ ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hK : vmA x * p ^ 2 + vmB x * q ^ 2 = vmA x * p) : False := by
  have hZ' : 0 ≤ ⟪x 0 - x 5, x 3 - x 2⟫ := by
    rcases hZ with h | h
    · exact h
    · exact absurd (k0nar5_wall_N1 F hX) (not_le.2 h)
  rw [k0c1_Z_eq h3 p q mu hx5 hx2] at hZ'
  have hB := (vm_ABC_pos F).2.1
  have : vmB x * q ^ 2 - vmA x * p * (1 - p) = 0 := by linear_combination hK
  rw [this] at hZ'
  nlinarith [mul_pos hB hq]

/-- Wall branch: `oblX2 x 3 ≤ 1` turns `Z = 0 ∨ ⟪N1, x3 - x2⟫ < 0` into `Z = 0`. -/
theorem k0nar5_wall_Z (F : S0xFac 9 s0x_S24 x) (hX : oblX2 x 3 ≤ 1)
    (h : ⟪x 0 - x 5, x 3 - x 2⟫ = 0 ∨ ⟪F.N 1, x 3 - x 2⟫ < 0) : ⟪x 0 - x 5, x 3 - x 2⟫ = 0 := by
  rcases h with h | h
  · exact h
  · exact absurd (k0nar5_wall_N1 F hX) (not_le.2 h)

/-! ### 3. c1 = 1 sign certificates (pure real) -/

/-- (iii) `b2 > p + q - 1` at `b2 = mu q`: `b2 - (p + q - 1) = (mu - 1)(p + q) + (1 - a2)`. -/
theorem k0c1_iii {p q mu : ℝ} (hp : 0 < p) (hq : 0 < q) (hmu : 1 ≤ mu) (ha2 : mu * p < 1) :
    p + q - 1 < mu * q := by
  nlinarith [mul_nonneg (sub_nonneg.2 hmu) (add_pos hp hq).le]

/-- Step a: `a1 > a2` from `F0g ≥ 0` and `X23 ≥ 0` (identity I1). -/
theorem k0c1_stepa {a1 b1 p q mu : ℝ} (hp : 0 < p) (hq : 0 < q) (hmu : 0 < mu) (ha2 : mu * p < 1)
    (hF0 : 0 ≤ (a1 - 1) * (1 + mu * q) + (1 - mu * p) * (b1 + 1))
    (hX : 0 ≤ mu * (a1 * q - b1 * p) - a1 - b1) : mu * p < a1 := by
  have e : 2 * mu * (p + q) * (a1 - mu * p) =
      (1 + mu * p) * ((a1 - 1) * (1 + mu * q) + (1 - mu * p) * (b1 + 1)) +
      (1 - mu * p) * (mu * (a1 * q - b1 * p) - a1 - b1) + mu * (p + q) * (1 - mu * p) := by ring
  have h1 : 0 < mu * p := mul_pos hmu hp
  have h2 : 0 < mu * (p + q) * (1 - mu * p) := mul_pos (mul_pos hmu (add_pos hp hq)) (by linarith)
  have h3 := mul_nonneg (by linarith : 0 ≤ 1 + mu * p) hF0
  have h4 := mul_nonneg (by linarith : 0 ≤ 1 - mu * p) hX
  have h5 : 0 < 2 * mu * (p + q) := by positivity
  have : 0 < a1 - mu * p := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg h5.le (neg_nonneg.2 h)]
  linarith

/-- Step b: not-W06 at `c1 = 1` and `a2 < a1` give `a2 + 1 < p + q`. -/
theorem k0c1_stepb {A a1 a2 p q : ℝ} (hA : 0 < A) (hd : a2 < a1)
    (hnW : ¬ (A * (a2 - a1) < 0 ∧ p + q ≤ a2 + 1)) : a2 + 1 < p + q := by
  by_contra h; push Not at h
  exact hnW ⟨by nlinarith [mul_pos hA (sub_pos.2 hd)], h⟩

/-- Step c (I2): `F35 = (q - 1) a1 - b1 p > 0`. -/
theorem k0c1_F35 {a1 b1 p q mu : ℝ} (hp : 0 < p) (ha1 : 0 < a1) (hmu : 0 < mu)
    (hX : 0 ≤ mu * (a1 * q - b1 * p) - a1 - b1) (hW : mu * p + 1 < p + q) :
    0 < (q - 1) * a1 - b1 * p := by
  have e : (1 + mu * p) * ((q - 1) * a1 - b1 * p) =
      p * (mu * (a1 * q - b1 * p) - a1 - b1) + a1 * (p + q - 1 - mu * p) := by ring
  have h1 := mul_nonneg hp.le hX
  have h2 := mul_pos ha1 (by linarith : 0 < p + q - 1 - mu * p)
  have h3 : 0 < 1 + mu * p := by nlinarith [mul_pos hmu hp]
  by_contra h; push Not at h
  nlinarith [mul_nonneg h3.le (neg_nonneg.2 h)]

/-- Step d (I3): `zc > 0` on `F0g ≥ 0`. -/
theorem k0c1_zc {a1 b1 p q mu : ℝ} (hp : 0 < p) (hmu : 1 ≤ mu)
    (hF0 : 0 ≤ (a1 - 1) * (1 + mu * q) + (1 - mu * p) * (b1 + 1))
    (hd : mu * p < a1) (hF35 : 0 < (q - 1) * a1 - b1 * p) :
    0 < a1 * (a1 * q - b1 * p) + b1 * p - mu * p * q := by
  have e : a1 * (a1 * q - b1 * p) + b1 * p - mu * p * q =
      p * ((a1 - 1) * (1 + mu * q) + (1 - mu * p) * (b1 + 1)) +
      (a1 - mu * p) * (((q - 1) * a1 - b1 * p) + (a1 - mu * p) + (mu - 1) * p) := by ring
  have h1 := mul_nonneg hp.le hF0
  have h2 : 0 < ((q - 1) * a1 - b1 * p) + (a1 - mu * p) + (mu - 1) * p := by
    nlinarith [mul_nonneg (sub_nonneg.2 hmu) hp.le]
  have h3 := mul_pos (sub_pos.2 hd) h2
  linarith

/-- All three consequences of `F0g ≥ 0`, `X23 ≥ 0`, `a2 < 1`, not-W06 on the `c1 = 1` slice. -/
theorem k0c1_certs {A a1 b1 p q mu : ℝ} (hA : 0 < A) (ha1 : 0 < a1) (hp : 0 < p) (hq : 0 < q)
    (hmu : 1 ≤ mu) (ha2 : mu * p < 1)
    (hF0 : 0 ≤ (a1 - 1) * (1 + mu * q) + (1 - mu * p) * (b1 + 1))
    (hX : 0 ≤ mu * (a1 * q - b1 * p) - a1 - b1)
    (hnW : ¬ (A * (mu * p - a1) < 0 ∧ p + q ≤ mu * p + 1)) :
    mu * p < a1 ∧ 0 < (q - 1) * a1 - b1 * p ∧ 0 < a1 * (a1 * q - b1 * p) + b1 * p - mu * p * q := by
  have hmu0 : 0 < mu := by linarith
  have hd := k0c1_stepa hp hq hmu0 ha2 hF0 hX
  have hW := k0c1_stepb hA hd hnW
  have h35 := k0c1_F35 hp ha1 hmu0 hX hW
  exact ⟨hd, h35, k0c1_zc hp hmu hF0 hd h35⟩


/-- Instance (note: B = 1 point `a1 = 7/8, b1 = 1/4, p = 1/2, q = 2, mu = 1`): the hypotheses of `k0c1_certs` hold. -/
example := k0c1_certs (A := 1) (a1 := 7 / 8) (b1 := 1 / 4) (p := 1 / 2) (q := 2) (mu := 1) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) 

end Minimality.T24.K0fc
