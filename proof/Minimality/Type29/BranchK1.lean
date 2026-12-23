module

public import Minimality.Type29.PerpV
public import Minimality.Type29.Far
public import Minimality.Type29.Wall14N

/-!
# Type 29: Complete closure of `k ≥ 1 ∧ X.Y ≥ 0` (`A186` §2, `HT486a` (c))

On the main side off `tc = se` and `m1 = 0`, using `PerpV.wallPerpV_of`,
`Far.row_R`, `Wall14N.rowW`, `Consolidate.WallK2SN`, and `Consolidate.WallSZSN`,
we prove that `1 ≤ k` and `0 ≤ ⟪x 4 - x 1, x 5 - x 1⟫` is impossible.

Packaged as the N-level wall `WallBranchK1N` / `wallBranchK1_of` using only `Q58` antecedents.

-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.BranchK1

variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- **`WallBranchK1N`**: on the main side off both ties, `k ≥ 1 → ⟪X, Y⟫ < 0`. -/
def WallBranchK1N (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
  1 ≤ N.h2 →
    ⟪x 4 - x 1, x 5 - x 1⟫ < 0

/-- **`WallBranchK1NT`**: on the main side off both ties, `k ≥ 1 → ⟪X, Y⟫ < 0`. -/
def WallBranchK1NT (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
  1 ≤ N.h2 →
    ⟪x 4 - x 1, x 5 - x 1⟫ < 0

/-- Pure scalar contradiction of Astra `A186` §2, equations `(13)–(15)`. -/
private theorem scalar_kge1_contra
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (he : 0 < e) (hk1 : 1 ≤ k)
    (hha : h < a) (hg : 0 < 1 + c - k)
    (hKh : h < k * a - h * c) (hKhs : k * a - h * c < h * s) (hcks : k * s < c)
    (hH_pos : 0 < k * b + h * e)
    {r d x_ w_ beta rho : ℝ}
    (hr_ge : h / (a - h) ≤ r) (hx_pos : 0 < x_)
    (hr_eq : r * w_ = x_)
    (h8 : x_ + w_ ≤ beta)
    (h13a : rho * ((1 + c - k) * r + 1 - k) ≤ d)
    (h13b : k * d ≤ (1 + c - k) * (k - ((1 + c - k) - 1) * r) * x_)
    (hbeta : beta = b / a + e / (1 + c - k))
    (hrho : rho = (k * b + h * e) / (k * a - h * c) + e / (1 + c - k)) : False := by
  set g := 1 + c - k
  set K := k * a - h * c
  set H' := k * b + h * e
  set L := (a - h) / h
  set A0 := a / h
  set Z0 := K / h
  have hK_pos : 0 < K := by linarith
  have hk_pos : 0 < k := by linarith
  have hL_pos : 0 < L := div_pos (sub_pos.2 hha) hh
  have hA0_pos : 0 < A0 := div_pos ha hh
  have hZ0_gt1 : 1 < Z0 := by rw [one_lt_div hh]; exact hKh
  have hZ0_pos : 0 < Z0 := by linarith
  have hA0_eq : A0 = L + 1 := by dsimp only [A0, L]; field_simp [hh.ne']; ring
  have hkL : k * L = g + Z0 - 1 := by dsimp only [L, Z0, g, K]; field_simp [hh.ne']; ring
  have hAZ_pos : 0 < A0 - Z0 := by
    have : c = k * a / h - Z0 := by dsimp only [Z0, K]; field_simp [hh.ne']; ring
    have : h * (A0 - Z0) = h * g + (1 - k) * (a - h) := by
      dsimp only [A0, Z0, g, K]; field_simp [hh.ne']; ring
    have hcs : h * (k * (A0 - Z0) - Z0) = h * (c - k * s) + k * (h * s - K) := by
      dsimp only [A0, Z0, K]; field_simp [hh.ne']; ring
    have h1' : 0 < k * (A0 - Z0) - Z0 := by
      have : 0 < h * (k * (A0 - Z0) - Z0) := by linarith [mul_pos hh (sub_pos.2 hcks), mul_pos hk_pos (sub_pos.2 hKhs)]
      exact pos_of_mul_pos_right this hh.le
    have : 0 < k * (A0 - Z0) := by linarith
    exact pos_of_mul_pos_right this hk_pos.le
  have hZ0_lt_A0 : Z0 < A0 := by linarith
  have hr_pos : 0 < r := lt_of_lt_of_le (div_pos hh (sub_pos.2 hha)) hr_ge
  have hL_ge : 1 ≤ r * L := by
    have : 1 = (h / (a - h)) * L := by dsimp only [L]; field_simp [hh.ne', (sub_pos.2 hha).ne']
    rw [this]; exact mul_le_mul_of_nonneg_right hr_ge hL_pos.le
  -- Bound (g*r + 1 - k)/r ≥ A0 - Z0:
  have hb1 : (A0 - Z0) * r ≤ g * r + 1 - k := by
    have h1' : (k - 1) ≤ (k - 1) * (r * L) := by
      have := mul_le_mul_of_nonneg_left hL_ge (by linarith : 0 ≤ k - 1); linarith
    have h2' : A0 - Z0 = g + (1 - k) * L := by linarith
    rw [h2']; linarith
  -- Bound x_ ≤ beta * r / (1 + r):
  have hx_ub : (1 + r) * x_ ≤ beta * r := by
    have : (1 + r) * w_ * r = (1 + r) * x_ := by rw [← hr_eq]; ring
    have h1' : (1 + r) * w_ ≤ beta := by
      have : (1 + r) * w_ = x_ + w_ := by linarith [hr_eq]
      linarith
    have h2' := mul_le_mul_of_nonneg_right h1' hr_pos.le
    linarith
  -- Bound rho > 0, beta > 0:
  have hbeta_pos : 0 < beta := by rw [hbeta]; exact add_pos (div_pos hb ha) (div_pos he hg)
  have hrho_pos : 0 < rho := by rw [hrho]; exact add_pos (div_pos hH_pos hK_pos) (div_pos he hg)
  -- Bound (k - (g-1)*r)/(1+r) ≤ Z0/A0:
  have hb2 : A0 * (k - (g - 1) * r) ≤ Z0 * (1 + r) := by
    have h2' : L * (A0 * k - Z0) = A0 * (g - 1) + Z0 := by
      have hg1 : g - 1 = k * L - Z0 := by linarith [hkL]
      rw [hg1, hA0_eq]; ring
    have hpos : 0 ≤ A0 * (g - 1) + Z0 := by
      rw [← h2']
      have hkA : 0 < A0 * k - Z0 := by
        have : A0 ≤ A0 * k := le_mul_of_one_le_right hA0_pos.le hk1
        linarith
      exact (mul_pos hL_pos hkA).le
    have h1L : 1 / L ≤ r := by
      rw [show 1 / L = h / (a - h) by dsimp only [L]; field_simp [hh.ne', (sub_pos.2 hha).ne']]
      exact hr_ge
    have h1' : (A0 * (g - 1) + Z0) * (1 / L) ≤ (A0 * (g - 1) + Z0) * r :=
      mul_le_mul_of_nonneg_left h1L hpos
    have h3' : A0 * k - Z0 ≤ (A0 * (g - 1) + Z0) * r := by
      calc A0 * k - Z0 = (L * (A0 * k - Z0)) * (1 / L) := by field_simp [hL_pos.ne']
        _ = (A0 * (g - 1) + Z0) * (1 / L) := by rw [h2']
        _ ≤ (A0 * (g - 1) + Z0) * r := h1'
    linarith
  -- Equation (14): k * A0 * (A0 - Z0) * rho ≤ g * Z0 * beta
  have h14 : k * A0 * (A0 - Z0) * rho ≤ g * Z0 * beta := by
    have hs1 : k * rho * ((A0 - Z0) * r) ≤ k * rho * (g * r + 1 - k) :=
      mul_le_mul_of_nonneg_left hb1 (mul_pos hk_pos hrho_pos).le
    have hs2 : k * rho * (g * r + 1 - k) ≤ k * d := by
      have := mul_le_mul_of_nonneg_left h13a hk_pos.le; linarith
    have hs3 : (1 + r) * (k * d) ≤ g * (k - (g - 1) * r) * ((1 + r) * x_) := by
      have := mul_le_mul_of_nonneg_left h13b (by linarith : 0 ≤ 1 + r); linarith
    have hs4 : 0 ≤ k - (g - 1) * r := by
      have hpos : 0 < rho * (g * r + 1 - k) :=
        mul_pos hrho_pos (lt_of_lt_of_le (mul_pos hAZ_pos hr_pos) hb1)
      have hkd : 0 < k * d := by linarith [mul_pos hk_pos hpos]
      have : 0 < g * (k - (g - 1) * r) * x_ := lt_of_lt_of_le hkd h13b
      have : 0 < k - (g - 1) * r :=
        pos_of_mul_pos_right (pos_of_mul_pos_left this hx_pos.le) hg.le
      linarith
    have hs5 : g * (k - (g - 1) * r) * ((1 + r) * x_) ≤ g * (k - (g - 1) * r) * (beta * r) :=
      mul_le_mul_of_nonneg_left hx_ub (mul_nonneg hg.le hs4)
    have hs6 : A0 * (1 + r) * (k * rho * ((A0 - Z0) * r)) ≤
        A0 * (g * (k - (g - 1) * r) * (beta * r)) := by
      have h1' : (1 + r) * (k * rho * ((A0 - Z0) * r)) ≤ (1 + r) * (k * d) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2' := mul_le_mul_of_nonneg_left (by linarith : (1 + r) * (k * rho * ((A0 - Z0) * r)) ≤
        g * (k - (g - 1) * r) * (beta * r)) hA0_pos.le
      linarith
    have hs7 : A0 * (g * (k - (g - 1) * r) * (beta * r)) ≤
        Z0 * (1 + r) * (g * beta * r) := by
      have := mul_le_mul_of_nonneg_right hb2 (mul_pos (mul_pos hg hbeta_pos) hr_pos).le
      linarith
    have hs8 : (1 + r) * r * (k * A0 * (A0 - Z0) * rho) ≤ (1 + r) * r * (g * Z0 * beta) := by
      linarith
    exact le_of_mul_le_mul_left hs8 (mul_pos (by linarith : 0 < 1 + r) hr_pos)
  -- Bound beta / rho ≤ Z0 / (k * L + 1):
  have hbr : (k * L + 1) * beta ≤ Z0 * rho := by
    rw [hbeta, hrho]
    have hdiff : Z0 * (H' / K + e / g) - (k * L + 1) * (b / a + e / g) =
        (k - 1) * b / a := by
      have h1' : Z0 * (H' / K) = H' / h := by dsimp only [Z0]; field_simp [hh.ne', hK_pos.ne']
      have h2' : h * (k * L + 1) = k * a - (k - 1) * h := by dsimp only [L]; field_simp [hh.ne']; ring
      have h3' : a * (H' * g + K * e) - (k * a - (k - 1) * h) * (b * g + a * e) =
          (k - 1) * h * b * g := by dsimp only [H', K, g]; ring
      have h4' : Z0 * (H' / K + e / g) - (k * L + 1) * (b / a + e / g) =
          (a * (H' * g + K * e) - h * (k * L + 1) * (b * g + a * e)) / (h * a * g) := by
        dsimp only [Z0]; field_simp [hh.ne', hK_pos.ne', hg.ne', ha.ne']
      rw [h4', h2', h3']; field_simp [hh.ne', ha.ne', hg.ne']
    have hnn : 0 ≤ (k - 1) * b / a := div_nonneg (mul_nonneg (by linarith) hb.le) ha.le
    linarith
  -- Equation (15): g * A0 ≤ k * (k * L + 1) * (A0 - Z0)
  have h15 : g * A0 ≤ k * (k * L + 1) * (A0 - Z0) := by
    have hkAZ : Z0 < k * (A0 - Z0) := by
      have : h * (k * (A0 - Z0) - Z0) = h * (c - k * s) + k * (h * s - K) := by
        dsimp only [A0, Z0, K]; field_simp [hh.ne']; ring
      have : 0 < h * (k * (A0 - Z0) - Z0) := by
        linarith [mul_pos hh (sub_pos.2 hcks), mul_pos hk_pos (sub_pos.2 hKhs)]
      linarith [pos_of_mul_pos_right this hh.le]
    have hbrack : (Z0 - 1) * A0 - k * (A0 - Z0) * (A0 - 1) < 0 := by
      have h1' : (Z0 - 1) * A0 < Z0 * (A0 - 1) := by linarith
      have h2' : Z0 * (A0 - 1) < k * (A0 - Z0) * (A0 - 1) := by
        have hA1 : 0 < A0 - 1 := by linarith
        exact mul_lt_mul_of_pos_right hkAZ hA1
      linarith
    have hdiff : g * A0 - k * (k * L + 1) * (A0 - Z0) =
        (k - 1) * ((Z0 - 1) * A0 - k * (A0 - Z0) * (A0 - 1)) := by
      have hg_eq : g = k * L - Z0 + 1 := by linarith [hkL]
      rw [hg_eq, hA0_eq]; ring
    have hnp : (k - 1) * ((Z0 - 1) * A0 - k * (A0 - Z0) * (A0 - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hbrack.le
    linarith
  -- Combine (14), hbr, and (15) → A0² ≤ Z0², contradicting Z0 < A0:
  have hfact : 0 < k * (k * L + 1) * (A0 - Z0) * rho := by positivity
  have hf1 : A0 * (k * L + 1) * (k * A0 * (A0 - Z0) * rho) ≤
      A0 * (k * L + 1) * (g * Z0 * beta) :=
    mul_le_mul_of_nonneg_left h14 (by positivity)
  have hf2 : A0 * (k * L + 1) * (g * Z0 * beta) ≤ A0 * g * Z0 * Z0 * rho := by
    have hmul := mul_le_mul_of_nonneg_left hbr (mul_pos (mul_pos hA0_pos hg) hZ0_pos).le
    linarith
  have hf3 : A0 * g * Z0 * Z0 * rho ≤ k * (k * L + 1) * (A0 - Z0) * Z0 * Z0 * rho := by
    have hmul := mul_le_mul_of_nonneg_right h15 (mul_pos (mul_pos hZ0_pos hZ0_pos) hrho_pos).le
    linarith
  have hA2_le_Z2 : A0 * A0 ≤ Z0 * Z0 := by
    have hcomb : k * (k * L + 1) * (A0 - Z0) * rho * (A0 * A0) ≤
        k * (k * L + 1) * (A0 - Z0) * rho * (Z0 * Z0) :=
      calc k * (k * L + 1) * (A0 - Z0) * rho * (A0 * A0)
          = A0 * (k * L + 1) * (k * A0 * (A0 - Z0) * rho) := by ring
        _ ≤ A0 * (k * L + 1) * (g * Z0 * beta) := hf1
        _ ≤ A0 * g * Z0 * Z0 * rho := hf2
        _ ≤ k * (k * L + 1) * (A0 - Z0) * Z0 * Z0 * rho := hf3
        _ = k * (k * L + 1) * (A0 - Z0) * rho * (Z0 * Z0) := by ring
    exact le_of_mul_le_mul_left hcomb hfact
  have hZ2_lt : Z0 * Z0 < A0 * A0 := by
    calc Z0 * Z0 < A0 * Z0 := mul_lt_mul_of_pos_right hZ0_lt_A0 hZ0_pos
      _ < A0 * A0 := mul_lt_mul_of_pos_left hZ0_lt_A0 hA0_pos
  linarith

/-- **`wallBranchK1_ofT`**: proves `WallBranchK1NT` from `Q58` antecedents. -/
theorem wallBranchK1_ofT (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hGA : ChamberGA.WallGAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCK : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → N.h2 ≤ -N.a2)
    (hH4 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0)
    (hU : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)))
    (hM : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (-N.a0 - N.h0) * -N.b2 ≤ (1 - N.b0) * (1 + -N.a2 - N.h2))
    (hK2S : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
      N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
        (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0 ∧
          N.h0 * (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) < N.h2 * (-N.a0 - N.h0) * (N.h2 * -N.a0 - N.h0 * -N.a2)))
    (hSZS : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
      1 ≤ N.h2 → N.h2 * -N.a0 - N.h0 * -N.a2 < N.h0 * N.s) :
    WallBranchK1NT N := by
  intro hs hq hJ hm1ne hk1
  by_contra hnu_ge
  push Not at hnu_ge
  set a := -N.a0; set b := N.b0; set h := N.h0
  set c := -N.a2; set e := -N.b2; set k := N.h2
  set s := N.s; set t := N.t
  set g := 1 + c - k
  set K := k * a - h * c
  set H' := k * b + h * e
  set m1 := g * (1 - b) - e * (a - h)
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have L : Lt N a b h c e k s t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : h ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : h < k := Edge34.hk_of H h1 hq
  have hha : h < a := hA.ha (by linarith) hhk
  have hHM : H' < a * e + b * c := by
    have := hMH hs.le (by linarith) hhk; linarith [mul_comm b k]
  have hordS : (1 - t) * K < s * (H' - k + h) := by
    have := hOS hs.le hq hJ; linarith
  have hLpos : 0 < s * H' - (1 - t) * K := by
    nlinarith [mul_pos H.hs (sub_pos.2 hhk)]
  have hck : k ≤ c := hCK hs hq
  have hg : 0 < g := by linarith
  have h4' : h * (1 + c) ≤ k * a := hH4 hs hq hJ
  have hu : 0 ≤ (1 - t) * (a * g) + s * (e * (a - h) - h * g) := hU hs hq hJ
  have hal : 0 < h * c + a * (1 - k) := by linarith
  have hJ' : a * (k - 1) - h * c < 0 := by linarith
  have hG : GuardT a b h c e k s t := ⟨hs, ht, hg, hhk, hha, hHM, hck, h4', hal, hu⟩
  have hF8 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) := by
    have := Edge34.F8_aux H ht h1 hq; linarith
  have hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 :=
    WallGN.CP_nonpos N hN hD.hOB L H hs hhk hha hHM hordS
  obtain ⟨hAC, -⟩ := Transport.rowsC N hN hD.ha2 hD.hb0 L H ht hg hLpos hF8
  have hUC : ⟪x 3 - x 6, x 5 - x 6⟫ < 0 :=
    WallGN.UC_neg N hN hD.hOB hD.hZ L H ht hg hLpos hF8 hCP hAC
  have hhs : h * s ≤ a := (hGA hs.le (by linarith) hhk).has
  obtain ⟨hYP, hCY, hDY, hUY, hUB, -⟩ :=
    WallGN.wallGN_signs N hN hD.hOB hD.ha2 hD.hb0 L H hG hLpos hq hJ' hUC hhs
  have hm1_le := hM hs hq hJ
  have hm1_pos : 0 < m1 := by
    rcases lt_or_eq_of_le hm1_le with hlt | heq
    · linarith
    · exfalso; exact hm1ne (by linarith)
  have hKh : h < K := (hK2S hs hq hJ hm1ne).1
  have hKhs : K < h * s := hSZS hs hq hJ hm1ne hk1
  have hPT : 0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫ := by
    have hm : g * (b - 1) + e * (a - h) < 0 := by linarith
    exact (Transport.rowsT' N hN hD.ha2 hD.hb0 L H hG hm).2.2
  have hYT : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 := by
    have hm : g * (b - 1) + e * (a - h) < 0 := by linarith
    exact (Transport.rowsT' N hN hD.ha2 hD.hb0 L H hG hm).2.1
  have hQP : 0 < ⟪QQ x h k, x 3 - x 4⟫ :=
    Transport.qP_pos N hN hD.hOB L H hG hLpos hPT
  have hDQ : 0 ≤ ⟪x 2 - x 3, QQ x h k⟫ := by
    by_contra hlt; push Not at hlt
    have hNn : 0 < t * K + (s - 1) * H' :=
      add_pos (mul_pos H.ht H.x0F4) (mul_pos (sub_pos.2 hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)))
    exact EndgameTie.endgame' N hN hD.hOB (by linarith [L.hc, H.hc]) (by linarith [L.hb, H.hb])
      L H hNn ht hg hhk hLpos hlt (Or.inr hF8)
  -- PerpV gives v ≤ b/a:
  have hPerp := PerpV.wallPerpV_ofT N hN hD ht hMH hA hGA hOS hCK hH4 hU hM hK2S hs hq hJ hm1ne
  set YY := ⟪x 5 - x 1, x 5 - x 1⟫
  set nu := ⟪x 4 - x 1, x 5 - x 1⟫
  set vY := ⟪x 3 - x 1, x 5 - x 1⟫
  set wY := vY - nu
  have hYY : 0 < YY := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hw_eq : wY = ⟪x 5 - x 1, x 3 - x 4⟫ := by
    dsimp only [wY, vY, nu]
    rw [real_inner_comm (x 3 - x 4) (x 5 - x 1)]
    have hsub : x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) := by module
    calc ⟪x 3 - x 1, x 5 - x 1⟫ - ⟪x 4 - x 1, x 5 - x 1⟫
        = ⟪(x 3 - x 1) - (x 4 - x 1), x 5 - x 1⟫ := (inner_sub_left _ _ _).symm
      _ = ⟪x 3 - x 4, x 5 - x 1⟫ := by rw [← hsub]
  have hwY_pos : 0 < wY := by rw [hw_eq]; exact hYP
  have hv_le : a * vY ≤ b * YY := hPerp.2.2.2
  -- Far.row_R gives g * ⟪F, F⟫ ≤ k * ⟪F, P⟫:
  set F := g • (x 4 - x 1) + e • (x 5 - x 1)
  have hBR : 0 < ⟪x 4 - x 6, -F⟫ := by
    have hDX : ⟪x 2 - x 3, x 4 - x 1⟫ < 0 := by
      have hQ_eq : QQ x h k = (-K) • (x 4 - x 1) + H' • (x 5 - x 1) := by
        unfold QQ; dsimp only [K, H']; rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk, N.x0, N.x1, N.x2, N.x4, N.x5]
        simp only [nfP]; module
      have hd : ⟪x 2 - x 3, QQ x h k⟫ = -K * ⟪x 2 - x 3, x 4 - x 1⟫ + H' * ⟪x 2 - x 3, x 5 - x 1⟫ := by
        rw [hQ_eq, inner_add_right, real_inner_smul_right (r := -K), real_inner_smul_right (r := H')]
      have hH_pos : 0 < H' := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
      have : K * ⟪x 2 - x 3, x 4 - x 1⟫ < 0 := by linarith [mul_neg_of_pos_of_neg hH_pos hDY]
      exact neg_of_mul_neg_right this H.x0F4.le
    have hDB : 0 < ⟪x 2 - x 3, x 4 - x 6⟫ := by
      have hB_eq : x 4 - x 6 = (1 - s) • (x 4 - x 1) - t • (x 5 - x 1) := by
        rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      rw [hB_eq, inner_sub_right, real_inner_smul_right (r := 1 - s), real_inner_smul_right (r := t)]
      linarith [mul_pos_of_neg_of_neg (by linarith : 1 - s < 0) hDX, mul_neg_of_pos_of_neg H.ht hDY]
    have hBP : ⟪x 4 - x 6, x 3 - x 4⟫ < 0 := by
      have hP_eq : x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) := by module
      have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
      rw [hP_eq, inner_sub_right, real_inner_comm (x 3 - x 6) (x 4 - x 6)]; linarith [hD.hOB.1]
    have hI_eq : -F = (x 2 - x 3) - (k - 1) • (x 3 - x 4) := by
      dsimp only [F, g]; rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
    rw [hI_eq, inner_sub_right, real_inner_smul_right (r := k - 1), real_inner_comm (x 2 - x 3) (x 4 - x 6)]
    linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ k - 1) hBP.le]
  have hCR : 0 < ⟪x 5 - x 6, -F⟫ := by
    have hQ_eq : QQ x h k = (-K) • (x 4 - x 1) + H' • (x 5 - x 1) := by
      unfold QQ; dsimp only [K, H']; rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk, N.x0, N.x1, N.x2, N.x4, N.x5]
      simp only [nfP]; module
    have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
      rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have hKC : K * ⟪x 2 - x 3, x 5 - x 6⟫ =
        s * ⟪x 2 - x 3, QQ x h k⟫ - (s * H' - (1 - t) * K) * ⟪x 2 - x 3, x 5 - x 1⟫ := by
      have hdQ : ⟪x 2 - x 3, QQ x h k⟫ = -K * ⟪x 2 - x 3, x 4 - x 1⟫ + H' * ⟪x 2 - x 3, x 5 - x 1⟫ := by
        rw [hQ_eq, inner_add_right, real_inner_smul_right (r := -K), real_inner_smul_right (r := H')]
      have hdC : ⟪x 2 - x 3, x 5 - x 6⟫ = -s * ⟪x 2 - x 3, x 4 - x 1⟫ + (1 - t) * ⟪x 2 - x 3, x 5 - x 1⟫ := by
        rw [hC_eq, inner_add_right, real_inner_smul_right (r := -s), real_inner_smul_right (r := 1 - t)]
      rw [hdQ, hdC]; ring
    have hDC : 0 < ⟪x 2 - x 3, x 5 - x 6⟫ := by
      have : 0 < K * ⟪x 2 - x 3, x 5 - x 6⟫ := by
        rw [hKC]; linarith [mul_nonneg H.hs.le hDQ, mul_neg_of_pos_of_neg hLpos hDY]
      exact pos_of_mul_pos_right this H.x0F4.le
    have hI_eq : -F = (x 2 - x 3) - (k - 1) • (x 3 - x 4) := by
      dsimp only [F, g]; rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
    rw [hI_eq, inner_sub_right, real_inner_smul_right (r := k - 1),
        real_inner_comm (x 2 - x 3) (x 5 - x 6)]
    linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ k - 1) hCP]
  have hfar : ⟪F, F⟫ ≤ k * ⟪F, x 3 - x 4⟫ := by
    have h24_le : ⟪x 2 - x 4, -F⟫ ≤ 0 := by
      by_contra h24; push Not at h24
      have hXI : ⟪x 4 - x 1, -F⟫ < 0 := by
        have hQ_eq : QQ x h k = (-K) • (x 4 - x 1) + H' • (x 5 - x 1) := by
          unfold QQ; dsimp only [K, H']; rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk, N.x0, N.x1, N.x2, N.x4, N.x5]
          simp only [nfP]; module
        have hd : ⟪x 2 - x 3, QQ x h k⟫ = -K * ⟪x 2 - x 3, x 4 - x 1⟫ + H' * ⟪x 2 - x 3, x 5 - x 1⟫ := by
          rw [hQ_eq, inner_add_right, real_inner_smul_right (r := -K), real_inner_smul_right (r := H')]
        have hH_pos : 0 < H' := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
        have hDX : ⟪x 2 - x 3, x 4 - x 1⟫ < 0 :=
          neg_of_mul_neg_right (by linarith [mul_neg_of_pos_of_neg hH_pos hDY]) H.x0F4.le
        have hI_eq : -F = (x 2 - x 3) - (k - 1) • (x 3 - x 4) := by
          dsimp only [F, g]; rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
        have hXP : 0 < ⟪x 4 - x 1, x 3 - x 4⟫ := by
          have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
            rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
          have hdC : ⟪x 5 - x 6, x 3 - x 4⟫ = -s * ⟪x 4 - x 1, x 3 - x 4⟫ + (1 - t) * wY := by
            rw [hC_eq, inner_add_left, real_inner_smul_left (r := -s), real_inner_smul_left (r := 1 - t), ← hw_eq]
          exact pos_of_mul_pos_right (by linarith [mul_pos (sub_pos.2 ht) hwY_pos]) H.hs.le
        rw [hI_eq, inner_sub_right, real_inner_smul_right (r := k - 1), real_inner_comm (x 2 - x 3) (x 4 - x 1)]
        linarith [mul_nonneg (by linarith : 0 ≤ k - 1) hXP.le]
      have hYI : ⟪x 5 - x 1, -F⟫ < 0 := by
        have hI_eq : -F = (x 2 - x 3) - (k - 1) • (x 3 - x 4) := by
          dsimp only [F, g]; rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
        rw [hI_eq, inner_sub_right, real_inner_smul_right (r := k - 1),
            real_inner_comm (x 2 - x 3) (x 5 - x 1), ← hw_eq]
        linarith [mul_nonneg (by linarith : 0 ≤ k - 1) hwY_pos.le]
      have hkE : k * ⟪x 0 - x 5, -F⟫ = h * ⟪x 2 - x 4, -F⟫ - (K - h) * ⟪x 4 - x 1, -F⟫ + (H' - k) * ⟪x 5 - x 1, -F⟫ := by
        have hv : k • (x 0 - x 5) = h • (x 2 - x 4) - (K - h) • (x 4 - x 1) + (H' - k) • (x 5 - x 1) := by
          dsimp only [K, H']; rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk, N.x0, N.x1, N.x2, N.x4, N.x5]
          simp only [nfP]; module
        calc k * ⟪x 0 - x 5, -F⟫ = ⟪k • (x 0 - x 5), -F⟫ := (real_inner_smul_left _ _ _).symm
          _ = ⟪h • (x 2 - x 4) - (K - h) • (x 4 - x 1) + (H' - k) • (x 5 - x 1), -F⟫ := by rw [hv]
          _ = h * ⟪x 2 - x 4, -F⟫ - (K - h) * ⟪x 4 - x 1, -F⟫ + (H' - k) * ⟪x 5 - x 1, -F⟫ := by
              rw [inner_add_left, inner_sub_left, real_inner_smul_left (r := h),
                  real_inner_smul_left (r := K - h), real_inner_smul_left (r := H' - k)]
      have hH_lt_k : H' < k := by
        have : g * (k - H') = k * m1 + e * (K - h) := by dsimp only [m1, H', K, g]; ring
        have : 0 < g * (k - H') := by linarith [mul_pos H.hk hm1_pos, mul_pos H.he (sub_pos.2 hKh)]
        linarith [pos_of_mul_pos_right this hg.le]
      have h05R : 0 < ⟪x 0 - x 5, -F⟫ := by
        have h1' := mul_pos (sub_pos.2 hKh) (neg_pos.2 hXI)
        have h2' := mul_pos (sub_pos.2 hH_lt_k) (neg_pos.2 hYI)
        have h3' := mul_pos H.hh h24
        exact pos_of_mul_pos_right (by linarith) H.hk.le
      have hle := Far.row_R N hN L H ht hg h1 hk1 hBR hCR h05R
      linarith
    have hAX : x 2 - x 4 = k • (x 3 - x 4) - F := by
      dsimp only [F, g]; rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have hhd : ⟪x 2 - x 4, -F⟫ = ⟪F, F⟫ - k * ⟪x 3 - x 4, F⟫ := by
      rw [hAX, inner_sub_left, real_inner_smul_left (r := k), inner_neg_right, inner_neg_right]; ring
    rw [real_inner_comm (x 3 - x 4) F]; linarith [h24_le]
  -- Wall14N.rowW at q = nu • Y - YY • X gives c > k * s and moving row (12):
  set qv := nu • (x 5 - x 1) - YY • (x 4 - x 1)
  have hs_nu_lt : s * nu < (1 - t) * YY := by
    have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
      rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have hd : ⟪x 5 - x 6, x 5 - x 1⟫ = -s * nu + (1 - t) * YY := by
      rw [hC_eq, inner_add_left, real_inner_smul_left (r := -s), real_inner_smul_left (r := 1 - t)]
    linarith
  have hY_qv : ⟪x 5 - x 1, qv⟫ = 0 := by
    dsimp only [qv]; rw [inner_sub_right, real_inner_smul_right (r := nu),
      real_inner_smul_right (r := YY), real_inner_comm (x 4 - x 1) (x 5 - x 1)]; ring
  have hX_qv : ⟪x 4 - x 1, qv⟫ < 0 := by
    have hpos : 0 < ⟪x 4 - x 1, x 4 - x 1⟫ * YY - nu * nu := by
      have hli : (x 4 - x 1) ≠ (nu / YY) • (x 5 - x 1) := by
        intro heq
        have hE : N.E₁ = (nu / YY) • N.E₂ := by
          have e1 : N.E₁ = x 4 - x 1 := by rw [N.x1, N.x4]; simp only [nfP]; module
          have e2 : N.E₂ = x 5 - x 1 := by rw [N.x1, N.x5]; simp only [nfP]; module
          rw [e1, e2, heq]
        apply N.hD
        show det3 N.E₁ N.E₂ N.E₃ = 0
        rw [hE]; unfold det3 cross
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
      have hnn : 0 < ⟪(x 4 - x 1) - (nu / YY) • (x 5 - x 1), (x 4 - x 1) - (nu / YY) • (x 5 - x 1)⟫ :=
        real_inner_self_pos.2 (sub_ne_zero.2 hli)
      have hexp : ⟪(x 4 - x 1) - (nu / YY) • (x 5 - x 1), (x 4 - x 1) - (nu / YY) • (x 5 - x 1)⟫ =
          (⟪x 4 - x 1, x 4 - x 1⟫ * YY - nu * nu) / YY := by
        have h1' : ⟪x 4 - x 1, (x 4 - x 1) - (nu / YY) • (x 5 - x 1)⟫ =
            ⟪x 4 - x 1, x 4 - x 1⟫ - (nu / YY) * nu := by
          rw [inner_sub_right, real_inner_smul_right (r := nu / YY)]
        have h2' : ⟪x 5 - x 1, (x 4 - x 1) - (nu / YY) • (x 5 - x 1)⟫ =
            nu - (nu / YY) * YY := by
          rw [inner_sub_right, real_inner_smul_right (r := nu / YY),
              real_inner_comm (x 4 - x 1) (x 5 - x 1)]
        rw [inner_sub_left, real_inner_smul_left (r := nu / YY), h1', h2']
        field_simp [hYY.ne']; ring
      rw [hexp] at hnn
      exact (div_pos_iff_of_pos_right hYY).1 hnn
    have hd : ⟪x 4 - x 1, qv⟫ = nu * nu - ⟪x 4 - x 1, x 4 - x 1⟫ * YY := by
      dsimp only [qv]; rw [inner_sub_right, real_inner_smul_right (r := nu),
        real_inner_smul_right (r := YY)]; ring
    linarith
  have hU_qv : ⟪x 3 - x 6, qv⟫ < 0 := by
    have hqC : s • qv = YY • (x 5 - x 6) - ((1 - t) * YY - s * nu) • (x 5 - x 1) := by
      have hC_eq : x 5 - x 6 = (-s) • (x 4 - x 1) + (1 - t) • (x 5 - x 1) := by
        rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
      dsimp only [qv]; rw [hC_eq]; module
    have hd : s * ⟪x 3 - x 6, qv⟫ =
        YY * ⟪x 3 - x 6, x 5 - x 6⟫ - ((1 - t) * YY - s * nu) * ⟪x 3 - x 6, x 5 - x 1⟫ := by
      calc s * ⟪x 3 - x 6, qv⟫ = ⟪x 3 - x 6, s • qv⟫ := (real_inner_smul_right _ _ _).symm
        _ = ⟪x 3 - x 6, YY • (x 5 - x 6) - ((1 - t) * YY - s * nu) • (x 5 - x 1)⟫ := by rw [hqC]
        _ = YY * ⟪x 3 - x 6, x 5 - x 6⟫ - ((1 - t) * YY - s * nu) * ⟪x 3 - x 6, x 5 - x 1⟫ := by
            rw [inner_sub_right, real_inner_smul_right (r := YY),
                real_inner_smul_right (r := (1 - t) * YY - s * nu)]
    have h1' := mul_neg_of_pos_of_neg hYY hUC
    have h2' := mul_nonneg (by linarith : 0 ≤ (1 - t) * YY - s * nu) hUY
    exact neg_of_mul_neg_right (by linarith) H.hs.le
  have hZ_qv : ⟪x 3 - x 1, qv⟫ < 0 := by
    have hZ_eq : x 3 - x 1 = (x 3 - x 6) + s • (x 4 - x 1) + t • (x 5 - x 1) := by
      rw [L.hs, L.ht, N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
    rw [hZ_eq, inner_add_left, inner_add_left, real_inner_smul_left (r := s),
        real_inner_smul_left (r := t), hY_qv]
    linarith [mul_neg_of_pos_of_neg H.hs hX_qv]
  have hrowW : 0 ≤ ⟪x 2 - x 1, qv⟫ :=
    Wall14N.rowW N hN L H hs hg h1 hq.le hLpos hYY hnu_ge hs_nu_lt (by rw [hY_qv]) hX_qv hZ_qv
  -- c > k * s:
  have hcks : k * s < c := by
    by_contra hle; push Not at hle
    have hA_eq : x 2 - x 1 = k • (x 3 - x 6) + (k * s - c) • (x 4 - x 1) + (k * t - e) • (x 5 - x 1) := by
      rw [L.hc, L.he, L.hk, L.hs, L.ht, N.x1, N.x2, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have hd : ⟪x 2 - x 1, qv⟫ =
        k * ⟪x 3 - x 6, qv⟫ + (k * s - c) * ⟪x 4 - x 1, qv⟫ + (k * t - e) * ⟪x 5 - x 1, qv⟫ := by
      rw [hA_eq, inner_add_left, inner_add_left, real_inner_smul_left (r := k),
          real_inner_smul_left (r := k * s - c), real_inner_smul_left (r := k * t - e)]
    rw [hd, hY_qv] at hrowW
    linarith [mul_neg_of_pos_of_neg H.hk hU_qv, mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ k * s - c) hX_qv.le]
  -- Apply scalar_kge1_contra!
  set fY := g * nu + e * YY
  set x_ := fY / (g * YY)
  set w_ := wY / YY
  set r := x_ / w_
  set d := ⟪F, x 3 - x 4⟫ / (g * wY)
  set beta := b / a + e / g
  set rho := H' / K + e / g
  have hfY_pos : 0 < fY := add_pos_of_nonneg_of_pos (mul_nonneg hg.le hnu_ge) (mul_pos H.he hYY)
  have hx_pos : 0 < x_ := div_pos hfY_pos (mul_pos hg hYY)
  have hw_pos : 0 < w_ := div_pos hwY_pos hYY
  have hr_eq : r * w_ = x_ := div_mul_cancel₀ _ hw_pos.ne'
  have hr_ge : h / (a - h) ≤ r := by
    have hsig_nn : 0 ≤ (a - h) * fY - h * g * wY := by
      have hT_eq : TT x a h c e k = (h * g) • (x 3 - x 4) - (a - h) • F := by
        unfold TT; dsimp only [F, g]; module
      have hd : ⟪x 5 - x 1, TT x a h c e k⟫ = h * g * wY - (a - h) * fY := by
        calc ⟪x 5 - x 1, TT x a h c e k⟫
            = ⟪x 5 - x 1, (h * g) • (x 3 - x 4) - (a - h) • F⟫ := by rw [hT_eq]
          _ = h * g * wY - (a - h) * fY := by
              rw [inner_sub_right, real_inner_smul_right (r := h * g),
                  real_inner_smul_right (r := a - h), ← hw_eq]
              have hFY : ⟪x 5 - x 1, F⟫ = fY := by
                dsimp only [F, fY, nu, YY]; rw [inner_add_right, real_inner_smul_right (r := g),
                  real_inner_smul_right (r := e), real_inner_comm (x 4 - x 1) (x 5 - x 1)]
              rw [hFY]
      linarith
    rw [div_le_div_iff₀ (sub_pos.2 hha) hw_pos]
    dsimp only [x_, w_]
    rw [show h * (wY / YY) = h * wY / YY by ring,
        show fY / (g * YY) * (a - h) = (a - h) * fY / (g * YY) by ring,
        div_le_div_iff₀ hYY (mul_pos hg hYY)]
    have hmul := mul_le_mul_of_nonneg_right hsig_nn hYY.le
    have hmul2 := mul_le_mul_of_nonneg_right hmul (by linarith [hg] : (0 : ℝ) ≤ 1)
    linarith
  have h8 : x_ + w_ ≤ beta := by
    dsimp only [x_, w_, beta, fY, wY]
    have : (g * nu + e * YY) / (g * YY) + (vY - nu) / YY = vY / YY + e / g := by
      field_simp [hg.ne', hYY.ne']; ring
    rw [this]
    have hvb : vY / YY ≤ b / a := by rw [div_le_div_iff₀ hYY H.ha]; linarith
    linarith
  have h13a : rho * (g * r + 1 - k) ≤ d := by
    have hD_eq : x 2 - x 3 = -F - (1 - k) • (x 3 - x 4) := by
      dsimp only [F, g]; rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have hQg : g • QQ x h k = (g * H' + e * K) • (x 5 - x 1) - K • F := by
      unfold QQ; dsimp only [F, K, H', g]
      rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk, N.x0, N.x1, N.x2, N.x4, N.x5]; simp only [nfP]; module
    have hFY : ⟪F, x 5 - x 1⟫ = fY := by
      dsimp only [F, fY, nu, YY]; rw [inner_add_left, real_inner_smul_left (r := g),
        real_inner_smul_left (r := e)]
    have hDQ_raw : (g * H' + e * K) * fY + (1 - k) * ((g * H' + e * K) * wY) ≤ K * ⟪F, x 3 - x 4⟫ := by
      have hdD : ⟪x 2 - x 3, QQ x h k⟫ = -⟪F, QQ x h k⟫ - (1 - k) * ⟪QQ x h k, x 3 - x 4⟫ := by
        rw [hD_eq, inner_sub_left, inner_neg_left, real_inner_smul_left (r := 1 - k),
            real_inner_comm (QQ x h k) (x 3 - x 4)]
      have hdFQ : g * ⟪F, QQ x h k⟫ = (g * H' + e * K) * fY - K * ⟪F, F⟫ := by
        calc g * ⟪F, QQ x h k⟫ = ⟪F, g • QQ x h k⟫ := (real_inner_smul_right _ _ _).symm
          _ = ⟪F, (g * H' + e * K) • (x 5 - x 1) - K • F⟫ := by rw [hQg]
          _ = (g * H' + e * K) * fY - K * ⟪F, F⟫ := by
              rw [inner_sub_right, real_inner_smul_right (r := g * H' + e * K),
                  real_inner_smul_right (r := K), hFY]
      have hdQP : g * ⟪QQ x h k, x 3 - x 4⟫ = (g * H' + e * K) * wY - K * ⟪F, x 3 - x 4⟫ := by
        calc g * ⟪QQ x h k, x 3 - x 4⟫ = ⟪g • QQ x h k, x 3 - x 4⟫ := (real_inner_smul_left _ _ _).symm
          _ = ⟪(g * H' + e * K) • (x 5 - x 1) - K • F, x 3 - x 4⟫ := by rw [hQg]
          _ = (g * H' + e * K) * wY - K * ⟪F, x 3 - x 4⟫ := by
              rw [inner_sub_left, real_inner_smul_left (r := g * H' + e * K),
                  real_inner_smul_left (r := K), ← hw_eq]
      have h0 : 0 ≤ g * ⟪x 2 - x 3, QQ x h k⟫ := mul_nonneg hg.le hDQ
      have hstep : g * ⟪x 2 - x 3, QQ x h k⟫ =
          -(g * ⟪F, QQ x h k⟫) - (1 - k) * (g * ⟪QQ x h k, x 3 - x 4⟫) := by
        rw [hdD]; ring
      rw [hstep, hdFQ, hdQP] at h0
      have hKf : K * ⟪F, F⟫ ≤ K * (k * ⟪F, x 3 - x 4⟫) :=
        mul_le_mul_of_nonneg_left hfar H.x0F4.le
      linarith
    dsimp only [rho, d, r, x_, w_]
    have : (H' / K + e / g) * (g * (fY / (g * YY) / (wY / YY)) + 1 - k) =
        ((g * H' + e * K) * fY + (1 - k) * ((g * H' + e * K) * wY)) / (K * g * wY) := by
      field_simp [H.x0F4.ne', hg.ne', hYY.ne', hwY_pos.ne']
      have hK_ne : K ≠ 0 := H.x0F4.ne'
      field_simp [hK_ne]; ring
    rw [this, div_le_div_iff₀ (mul_pos (mul_pos H.x0F4 hg) hwY_pos) (mul_pos hg hwY_pos)]
    have hmul := mul_le_mul_of_nonneg_right hDQ_raw (mul_pos hg hwY_pos).le
    linarith
  have h13b : k * d ≤ g * (k - (g - 1) * r) * x_ := by
    have hA_eq : g • (x 2 - x 1) = (k * g) • (x 3 - x 4) - (g - 1) • F - e • (x 5 - x 1) := by
      dsimp only [F, g]; rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have hgqv : g • qv = fY • (x 5 - x 1) - YY • F := by
      dsimp only [qv, fY, F]; module
    have hd : g * g * ⟪x 2 - x 1, qv⟫ =
        fY * (k * g * wY - (g - 1) * fY - e * YY) - YY * (k * g * ⟪F, x 3 - x 4⟫ - (g - 1) * ⟪F, F⟫ - e * fY) := by
      have hFY : ⟪F, x 5 - x 1⟫ = fY := by
        dsimp only [F, fY, nu, YY]; rw [inner_add_left, real_inner_smul_left (r := g),
          real_inner_smul_left (r := e)]
      have hl : ⟪(k * g) • (x 3 - x 4) - (g - 1) • F - e • (x 5 - x 1), x 5 - x 1⟫ =
          k * g * wY - (g - 1) * fY - e * YY := by
        rw [inner_sub_left, inner_sub_left, real_inner_smul_left (r := k * g),
            real_inner_smul_left (r := g - 1), real_inner_smul_left (r := e),
            real_inner_comm (x 5 - x 1) (x 3 - x 4), ← hw_eq, hFY]
      have hr : ⟪(k * g) • (x 3 - x 4) - (g - 1) • F - e • (x 5 - x 1), F⟫ =
          k * g * ⟪F, x 3 - x 4⟫ - (g - 1) * ⟪F, F⟫ - e * fY := by
        rw [inner_sub_left, inner_sub_left, real_inner_smul_left (r := k * g),
            real_inner_smul_left (r := g - 1), real_inner_smul_left (r := e),
            real_inner_comm F (x 3 - x 4), real_inner_comm F (x 5 - x 1), hFY]
      calc g * g * ⟪x 2 - x 1, qv⟫ = ⟪g • (x 2 - x 1), g • qv⟫ := by
            rw [real_inner_smul_left, real_inner_smul_right]; ring
        _ = ⟪(k * g) • (x 3 - x 4) - (g - 1) • F - e • (x 5 - x 1), fY • (x 5 - x 1) - YY • F⟫ := by
            rw [hA_eq, hgqv]
        _ = fY * ⟪(k * g) • (x 3 - x 4) - (g - 1) • F - e • (x 5 - x 1), x 5 - x 1⟫ -
              YY * ⟪(k * g) • (x 3 - x 4) - (g - 1) • F - e • (x 5 - x 1), F⟫ := by
            rw [inner_sub_right, real_inner_smul_right (r := fY), real_inner_smul_right (r := YY)]
        _ = fY * (k * g * wY - (g - 1) * fY - e * YY) -
              YY * (k * g * ⟪F, x 3 - x 4⟫ - (g - 1) * ⟪F, F⟫ - e * fY) := by rw [hl, hr]
    have hnn : 0 ≤ g * g * ⟪x 2 - x 1, qv⟫ := mul_nonneg (mul_nonneg hg.le hg.le) hrowW
    have hfar_g : (g - 1) * ⟪F, F⟫ ≤ (g - 1) * k * ⟪F, x 3 - x 4⟫ := by
      have := mul_le_mul_of_nonneg_left hfar (by linarith [hck] : 0 ≤ g - 1); linarith
    have hraw : YY * k * ⟪F, x 3 - x 4⟫ ≤ fY * (k * g * wY - (g - 1) * fY) := by
      have hsub_le : YY * (k * g * ⟪F, x 3 - x 4⟫ - (g - 1) * ⟪F, F⟫) ≤
          fY * (k * g * wY - (g - 1) * fY) := by linarith
      have hk_lb : k * ⟪F, x 3 - x 4⟫ ≤ k * g * ⟪F, x 3 - x 4⟫ - (g - 1) * ⟪F, F⟫ := by
        linarith [hfar_g]
      have hYY_lb : YY * (k * ⟪F, x 3 - x 4⟫) ≤ YY * (k * g * ⟪F, x 3 - x 4⟫ - (g - 1) * ⟪F, F⟫) :=
        mul_le_mul_of_nonneg_left hk_lb hYY.le
      linarith
    dsimp only [d, r, x_, w_]
    rw [show k * (⟪F, x 3 - x 4⟫ / (g * wY)) = k * ⟪F, x 3 - x 4⟫ / (g * wY) by ring]
    have hreq : g * (k - (g - 1) * (fY / (g * YY) / (wY / YY))) * (fY / (g * YY)) =
        fY * (k * g * wY - (g - 1) * fY) / (g * YY * wY) := by
      field_simp [hg.ne', hYY.ne', hwY_pos.ne']
    rw [hreq, div_le_div_iff₀ (mul_pos hg hwY_pos) (mul_pos (mul_pos hg hYY) hwY_pos)]
    have hmul := mul_le_mul_of_nonneg_right hraw (mul_pos hg hwY_pos).le
    linarith
  exact scalar_kge1_contra H.ha H.hb H.hh H.he hk1 hha hg hKh hKhs hcks
    (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he))
    hr_ge hx_pos hr_eq h8 h13a h13b rfl rfl

/-- **`wallBranchK1_of`**: proves `WallBranchK1N` from `Q58` antecedents. -/
theorem wallBranchK1_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hGA : ChamberGA.WallGAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCK : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → N.h2 ≤ -N.a2)
    (hH4 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0)
    (hU : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)))
    (hM : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 →
      (-N.a0 - N.h0) * -N.b2 ≤ (1 - N.b0) * (1 + -N.a2 - N.h2))
    (hK2S : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
      N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
        (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0 ∧
          N.h0 * (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) < N.h2 * (-N.a0 - N.h0) * (N.h2 * -N.a0 - N.h0 * -N.a2)))
    (hSZS : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
      1 ≤ N.h2 → N.h2 * -N.a0 - N.h0 * -N.a2 < N.h0 * N.s) :
    WallBranchK1N N := by
  intro hs hq hJ htcse hm1ne hk1
  exact wallBranchK1_ofT N hN hD ht hMH hA hGA hOS hCK hH4 hU (fun h1 h2 h3 => hM h1 h2 h3 htcse)
    (fun h1 h2 h3 => hK2S h1 h2 h3 htcse) (fun h1 h2 h3 => hSZS h1 h2 h3 htcse) hs hq hJ hm1ne hk1

end Minimality.H29.BranchK1
