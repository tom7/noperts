module

public import MathlibSubset
public import Minimality.A585
public import Minimality.Cell2Corner
public import Minimality.U36f

@[expose] public section

/-!
# The view `V236` at `q, r ≤ 1`: the foot coefficient, the facet signs, `Residue236`

`V236 = footVec (x 2) (x 6) (x 3)`, `lam = footLam (x 2) (x 6) (x 3)`.
* `lam_core_gen`, `lam_bounds`: `1 - q < lam < r = oblX6 x 3` (ring identity + `HoleRows.0` + PD; `Y` cancels).
* `Sig6 F`: the six facet signs `N0, N1, N5 > 0`, `N3, N6, N8 < 0` at `V236`.
* `Residue236 F`: `N2 >= 0, N4 >= 0` and the depths of `6, 4, 0, 5` alternate.  It contains its walls `N2 = 0` and
  `N4 = 0`.  `Tie236.offRes236W_of` and `WallEdges` close everything else.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.H24K.SAT
  Minimality.T24.Kenobi Minimality.Split Minimality.LCCell Minimality.Cell2LC

namespace Minimality.U36g

variable {x : Fin 7 → ℝ³}

/-! ### `1 - q < lam < r` (tie-free, A611 Sec. 2) -/

/-- strict Cauchy-Schwarz from independence. -/
private theorem gram2_pos (u v : ℝ³) (hu : 0 < ⟪u, u⟫) (hind : ∀ α β : ℝ, β ≠ 0 → α • u + β • v ≠ 0) :
    ⟪u, v⟫ ^ 2 < ⟪u, u⟫ * ⟪v, v⟫ := by
  have hC := real_inner_mul_inner_self_le u v
  by_contra hn
  have h0 : ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 = 0 := by linarith only [hC, hn]
  have hww : ⟪⟪u, u⟫ • v - ⟪u, v⟫ • u, ⟪u, u⟫ • v - ⟪u, v⟫ • u⟫ = 0 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    have e3 : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm _ _
    rw [e3]; nlinarith only [h0, hu, hC]
  have hz := inner_self_eq_zero.1 hww
  exact hind (-⟪u, v⟫) ⟪u, u⟫ hu.ne' (by rw [← hz]; module)

private theorem pdY (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) :
    ⟪x 0 - x 1, x 6 - x 1⟫ ^ 2 < ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ := by
  obtain ⟨-, hg, -, -, -, -⟩ := A585.slice_data F hO
  have hdet := T24.HC.det3_e026_ne F
  refine gram2_pos _ _ hg (fun α β hβ h => hdet ?_)
  exact det3_eq_zero_of_lin (α := α) (β := 0) (γ := β) (by rw [← h]; simp) (by tauto)

private theorem pdX (F : S0xFac 9 s0x_S24 x) :
    ⟪x 0 - x 1, x 2 - x 1⟫ ^ 2 < ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 2 - x 1, x 2 - x 1⟫ := by
  have h := C2E9.c2_gram_pos F
  simp only [C2E9.cG00, C2E9.cG11, C2E9.ch01] at h
  linarith only [h]

private theorem pd_core {o3 g X i : ℝ} (hX : 0 < X) (h0 : 0 ≤ -g + o3 * X + (o3 - 1) * i) (hpd : i ^ 2 < g * X)
    (hi : 0 ≤ i) : i < o3 * X := by
  have h1 : 0 < (X + i) * (o3 * X - i) := by linarith only [hpd, mul_nonneg hX.le h0]
  have := (pos_iff_pos_of_mul_pos h1).1 (by linarith)
  linarith

theorem lam_core_gen {p q r o3 g X Y i j k lam : ℝ} (hp : 0 < p) (ho : p * o3 = q + r - 1)
    (hden : 0 < X + Y + 2 * k)
    (hlam : lam * (X + Y + 2 * k) = p * (i - j) + (1 - q) * (X + k) + r * (Y + k))
    (h0 : 0 ≤ -g + o3 * X + (o3 - 1) * i) (h4 : 0 ≤ -g + o3 * Y + (o3 - 1) * j) (hg : 0 < g)
    (pdX : i ^ 2 < g * X) (pdY : j ^ 2 < g * Y) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) :
    1 - q < lam ∧ lam < r := by
  have hX : 0 < X := by
    by_contra hX
    push Not at hX
    linarith only [sq_nonneg i, mul_nonpos_of_nonneg_of_nonpos hg.le hX, pdX, hg, hX]
  have hY : 0 < Y := by
    by_contra hY
    push Not at hY
    linarith only [sq_nonneg j, mul_nonpos_of_nonneg_of_nonpos hg.le hY, pdY, hg, hY]
  have ho3 : 0 < o3 := by
    by_contra hc
    push Not at hc
    linarith only [mul_nonpos_of_nonneg_of_nonpos hX.le hc, mul_nonneg hi hX.le,
      mul_nonneg hi (neg_nonneg.2 hc), h0, hg, hi, hX, hc]
  have a2 := pd_core hX h0 pdX hi
  have a1 := pd_core hY h4 pdY hj
  have k1 : (lam - (1 - q)) * (X + Y + 2 * k) = p * ((o3 * Y - j) + o3 * k + i) := by
    linear_combination hlam - (Y + k) * ho
  have k2 : (r - lam) * (X + Y + 2 * k) = p * ((o3 * X - i) + o3 * k + j) := by
    linear_combination (-1) * hlam - (X + k) * ho
  have m1 : 0 < (lam - (1 - q)) * (X + Y + 2 * k) := by
    rw [k1]; exact mul_pos hp (by linarith only [mul_nonneg ho3.le hk, hi, a1, ho3, hk])
  have m2 : 0 < (r - lam) * (X + Y + 2 * k) := by
    rw [k2]; exact mul_pos hp (by linarith only [mul_nonneg ho3.le hk, hj, a2, ho3, hk])
  have := (pos_iff_pos_of_mul_pos m1).2 hden
  have := (pos_iff_pos_of_mul_pos m2).2 hden
  constructor <;> linarith

private theorem holeRow0_frame (hR : LC126Red.HoleRows x) :
    0 ≤ -⟪x 0 - x 1, x 0 - x 1⟫ + omega3 x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      (omega3 x - 1) * -⟪x 0 - x 1, x 2 - x 1⟫ := by
  have h := hR.1
  have g00 : TailK2Close.Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [TailK2Close.Gm, CoverOB1.frameGram]
  have g11 : TailK2Close.Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := by simp [TailK2Close.Gm, CoverOB1.frameGram]
  have g01 : TailK2Close.Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := by simp [TailK2Close.Gm, CoverOB1.frameGram]
  rw [g00, g11, g01] at h
  exact h

/-- **A611 Sec. 2**: `1 - q < lam < r` at `V236`, with NO tie (all of Cell 1). -/
theorem lam_bounds (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) :
    1 - oblX2 x 3 < footLam (x 2) (x 6) (x 3) ∧ footLam (x 2) (x 6) (x 3) < oblX6 x 3 := by
  have T := T24.M4.type24OfFac F
  have hx := Minimality.H24.SAT.inj_of_fac F
  obtain ⟨-, hg, -, -, h01, h02⟩ := A585.slice_data F hO
  have h12 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.2
  have ho3 : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by linarith [T.eq3]
  have hd : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hN := U36f.num_expand F
  have hD := U36f.den_expand (x := x)
  have c := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  have hlam : footLam (x 2) (x 6) (x 3) * ⟪x 2 - x 6, x 2 - x 6⟫ = ⟪x 2 - x 3, x 2 - x 6⟫ := by
    unfold footLam; field_simp
  have hpdY := pdY F hO
  have hpdX := pdX F
  refine lam_core_gen (g := ⟪x 0 - x 1, x 0 - x 1⟫) (X := ⟪x 2 - x 1, x 2 - x 1⟫)
    (Y := ⟪x 6 - x 1, x 6 - x 1⟫) (i := -⟪x 0 - x 1, x 2 - x 1⟫) (j := -⟪x 0 - x 1, x 6 - x 1⟫)
    (k := -⟪x 2 - x 1, x 6 - x 1⟫)
    (o3 := omega3 x) (T.X0_pos (v := 3) (by decide)) ho3 (by rw [hD] at hd; linarith) ?_
    (holeRow0_frame hR) (U36f.holeRow4_frame hR) hg (by linarith only [hpdX, hpdY]) (by linarith only [hpdY, hpdX])
    (by linarith) (by linarith) (by linarith)
  rw [hD, hN] at hlam; linear_combination hlam - oblX6 x 3 * c

/-! ### facet signs at `V236` -/

/-- the unconditional six signs -/
def Sig6 (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 0, footVec (x 2) (x 6) (x 3)⟫ ∧ 0 < ⟪F.N 1, footVec (x 2) (x 6) (x 3)⟫ ∧
  0 < ⟪F.N 5, footVec (x 2) (x 6) (x 3)⟫ ∧ ⟪F.N 3, footVec (x 2) (x 6) (x 3)⟫ < 0 ∧
  ⟪F.N 6, footVec (x 2) (x 6) (x 3)⟫ < 0 ∧ ⟪F.N 8, footVec (x 2) (x 6) (x 3)⟫ < 0

theorem n0_V236 (F : S0xFac 9 s0x_S24 x) (h : footLam (x 2) (x 6) (x 3) < oblX6 x 3) :
    0 < ⟪F.N 0, footVec (x 2) (x 6) (x 3)⟫ := by
  rw [U36f.inner_V236, F.zero 0 2 (by decide), lcFval F 0 3, F.zero 0 0 (by decide), F.zero 0 1 (by decide),
    F.zero 0 2 (by decide)]
  have := F.neg 0 6 (by decide)
  linarith only [mul_pos (sub_pos.2 h) (neg_pos.2 this), h, this]

theorem n8_V236 (F : S0xFac 9 s0x_S24 x) (h1 : footLam (x 2) (x 6) (x 3) < 1) :
    ⟪F.N 8, footVec (x 2) (x 6) (x 3)⟫ < 0 := by
  rw [U36f.inner_V236, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]
  have := F.neg 8 2 (by decide)
  linarith only [mul_pos (sub_pos.2 h1) (neg_pos.2 this), h1, this]

/-! ### the four quadrants -/

variable {F : S0xFac 9 s0x_S24 x}

/-- The depth alternation of the 5-rim `6, 4, 0, 5` at `V236`. -/
def Alt236 (x : Fin 7 → ℝ³) : Prop :=
  max ⟪x 4, footVec (x 2) (x 6) (x 3)⟫ ⟪x 5, footVec (x 2) (x 6) (x 3)⟫ <
      min ⟪x 6, footVec (x 2) (x 6) (x 3)⟫ ⟪x 0, footVec (x 2) (x 6) (x 3)⟫ ∨
    max ⟪x 6, footVec (x 2) (x 6) (x 3)⟫ ⟪x 0, footVec (x 2) (x 6) (x 3)⟫ <
      min ⟪x 4, footVec (x 2) (x 6) (x 3)⟫ ⟪x 5, footVec (x 2) (x 6) (x 3)⟫

/-! ### the residue and the slice theorem -/

/-- **`Residue236`**: `N2 >= 0 ∧ N4 >= 0` at `V236` and the depths of the rim `6, 4, 0, 5` alternate (strictly). -/
def Residue236 (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 ≤ ⟪F.N 2, footVec (x 2) (x 6) (x 3)⟫ ∧ 0 ≤ ⟪F.N 4, footVec (x 2) (x 6) (x 3)⟫ ∧ Alt236 x

end Minimality.U36g
