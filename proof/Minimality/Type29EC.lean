module

public import Minimality.Type29CoreRows
public import Minimality.Type29BranchK1

/-!
# Type 29: Explicit elimination and endpoint wall `WallECN` (`A188`, `HT488a`)

Four lemmas from Astra `A188` §1–§3:
1. `projectRows` : from `CoreRowsN`'s rows + shape signs to `(36)` and `(41)`
   via the explicit nonnegative multipliers `(38)–(40)`.
2. `moveNegative` : (added next commit)
3. `movePositive` : (added next commit)
4. `endpointConflict` & `WallECN` / `wallEC_of` : (added next commit)

Note: we use the exact algebraic quantity `Ntrue = b + (a + B) * f = b + C * f`
(where `B = 1 - h`, `C = a + B`, `f = e / g`). In `A188` line 44 `N` was written
`b + a * f`, while `-(O - A).P = δ * p - (c - a - δ) * d - Ntrue * w`,
`O - Z = -C * F - B * P + Ntrue * Y`, and `l = λ - f = z * Ntrue / W`.

No `sorry`, no `native_decide`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.EC

variable {x : Fin 7 → ℝ³}

/-- **`Rm` (`A188` (37))**: moving-row right side as a function of `(x_, y_)`. -/
noncomputable def Rm (c e k x_ y_ : ℝ) : ℝ :=
  let g := 1 + c - k
  let f := e / g
  if x_ ≤ f then f * (k * y_ - (c - 1) * x_ - f)
  else x_ * (k * y_ - c * x_)

/-- **Projected `P_D` (`A188` (40))**. -/
noncomputable def P_D (a b h c e k x_ y_ : ℝ) : ℝ :=
  let z := 1 - k
  let B := 1 - h
  let δ := k - h
  let r := c - k
  let g := 1 + r
  let C := a + B
  let K := k * a - h * c
  let H := k * b + h * e
  let f := e / g
  let Ntrue := b + C * f
  let ρ := H / K + f
  let M := if k < 1 then (2 * k - 1) / g + k * z * (c - a - δ) / (g ^ 2 * δ) else k / g
  let I := if k < 1 then k * z * Ntrue / (g ^ 2 * δ) else 0
  let Δ := k - r * M
  let b1 := (g * M + z) / Δ
  let b2 := c / Δ
  ρ * (c * x_ + z * y_) - b1 * Rm c e k x_ y_ - b2 * I * (y_ - x_)

/-- **Projected `P_E` (`A188` (40), used for `k < 1`)**. -/
noncomputable def P_E (a b h c e k x_ y_ : ℝ) : ℝ :=
  let z := 1 - k
  let B := 1 - h
  let δ := k - h
  let r := c - k
  let g := 1 + r
  let C := a + B
  let W := c * B - a * z
  let f := e / g
  let Ntrue := b + C * f
  let l := z * Ntrue / W
  let M := (2 * k - 1) / g + k * z * (c - a - δ) / (g ^ 2 * δ)
  let I := k * z * Ntrue / (g ^ 2 * δ)
  let Δ := k - r * M
  let b1 := (C * M + B) / Δ
  let b2 := (k * C + r * B) / Δ
  Ntrue * x_ + l * (Ntrue - a * x_ - B * y_) - b1 * Rm c e k x_ y_ - b2 * I * (y_ - x_)

/-- **Sign identities (`A188` (39)) for `k < 1`**. -/
lemma sign_ids_lt1 {a h c k : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hk : 0 < k)
    (hhk : h < k) (hk1 : k < 1) (hr : 0 < c - k) (hKh : h < k * a - h * c)
    (hW : 0 < c * (1 - h) - a * (1 - k)) :
    let z := 1 - k; let B := 1 - h; let δ := k - h; let r := c - k; let g := 1 + r
    let C := a + B; let K := k * a - h * c
    let M := (2 * k - 1) / g + k * z * (c - a - δ) / (g ^ 2 * δ)
    let Δ := k - r * M
    0 < g ∧ 0 < z ∧ 0 < B ∧ 0 < δ ∧ 0 < K ∧ 0 < C ∧
    k / g - M = z * (K + δ) / (g ^ 2 * δ) ∧
    g * M + z = k * (c * B - a * z) / (g * δ) ∧
    C * M + B = (c * B - a * z) * (k * C + g * δ) / (g ^ 2 * δ) ∧
    k / g ≤ Δ ∧ 0 < Δ ∧ 0 < g * M + z ∧ 0 < C * M + B := by
  dsimp only
  set z := 1 - k; set B := 1 - h; set δ := k - h; set r := c - k; set g := 1 + r
  set C := a + B; set K := k * a - h * c
  set M := (2 * k - 1) / g + k * z * (c - a - δ) / (g ^ 2 * δ)
  set Δ := k - r * M
  have hg : 0 < g := by dsimp only [g, r]; linarith
  have hz : 0 < z := by dsimp only [z]; linarith
  have hB : 0 < B := by dsimp only [B]; linarith
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hK : 0 < K := by linarith
  have hC : 0 < C := by dsimp only [C]; linarith
  have hgd : 0 < g * δ := mul_pos hg hδ
  have hggd : 0 < g ^ 2 * δ := mul_pos (sq_pos_of_pos hg) hδ
  have hid1 : k / g - M = z * (K + δ) / (g ^ 2 * δ) := by
    change k / (1 + (c - k)) - ((2 * k - 1) / (1 + (c - k)) + k * (1 - k) * (c - a - (k - h)) /
      ((1 + (c - k)) ^ 2 * (k - h))) = (1 - k) * (k * a - h * c + (k - h)) / ((1 + (c - k)) ^ 2 * (k - h))
    have hgne : 1 + (c - k) ≠ 0 := by dsimp only [g, r] at hg; linarith
    have hδne : k - h ≠ 0 := by dsimp only [δ] at hδ; linarith
    field_simp [hgne, hδne]; ring
  have hid2 : g * M + z = k * (c * B - a * z) / (g * δ) := by
    change (1 + (c - k)) * ((2 * k - 1) / (1 + (c - k)) + k * (1 - k) * (c - a - (k - h)) /
      ((1 + (c - k)) ^ 2 * (k - h))) + (1 - k) = k * (c * (1 - h) - a * (1 - k)) / ((1 + (c - k)) * (k - h))
    have hgne : 1 + (c - k) ≠ 0 := by dsimp only [g, r] at hg; linarith
    have hδne : k - h ≠ 0 := by dsimp only [δ] at hδ; linarith
    field_simp [hgne, hδne]; ring
  have hid3 : C * M + B = (c * B - a * z) * (k * C + g * δ) / (g ^ 2 * δ) := by
    change (a + (1 - h)) * ((2 * k - 1) / (1 + (c - k)) + k * (1 - k) * (c - a - (k - h)) /
      ((1 + (c - k)) ^ 2 * (k - h))) + (1 - h) =
      (c * (1 - h) - a * (1 - k)) * (k * (a + (1 - h)) + (1 + (c - k)) * (k - h)) / ((1 + (c - k)) ^ 2 * (k - h))
    have hgne : 1 + (c - k) ≠ 0 := by dsimp only [g, r] at hg; linarith
    have hδne : k - h ≠ 0 := by dsimp only [δ] at hδ; linarith
    field_simp [hgne, hδne]; ring
  have hM_lt : M < k / g := by
    have : 0 < z * (K + δ) / (g ^ 2 * δ) := div_pos (mul_pos hz (add_pos hK hδ)) hggd
    linarith [hid1]
  have hΔ_ge : k / g ≤ Δ := by
    have : Δ - k / g = r * (k / g - M) := by dsimp only [Δ, g]; field_simp [hg.ne']; ring
    have : 0 ≤ r * (k / g - M) := mul_nonneg hr.le (by linarith)
    linarith
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (div_pos hk hg) hΔ_ge
  have hgMz : 0 < g * M + z := by
    rw [hid2]; exact div_pos (mul_pos hk hW) hgd
  have hCMB : 0 < C * M + B := by
    rw [hid3]; exact div_pos (mul_pos hW (add_pos (mul_pos hk hC) hgd)) hggd
  exact ⟨hg, hz, hB, hδ, hK, hC, hid1, hid2, hid3, hΔ_ge, hΔ_pos, hgMz, hCMB⟩

set_option maxHeartbeats 300000 in
/-- **Lemma 1 (`ProjectRows`, `A188` §1)**:
    From `CoreRowsN`'s rows and the shape signs, there exist normalized coordinates
    `(x_, y_)` satisfying `(36)`, `y_ ≤ β`, `0 < y_`, `0 < x_ < y_`, and `(41)`:
    `P_D ≤ 0` and `(k < 1 → P_E ≤ 0)`. -/
theorem projectRows (N : NF29 x)
    {a b h c e k s t : ℝ} (LtN : Lt N a b h c e k s t)
    (ha : 0 < a) (hh : 0 < h) (hc : 0 < c) (he : 0 < e) (hk : 0 < k)
    (hs : 1 < s)
    (hhk : h < k) (h1 : h ≤ 1) (hha : h < a) (hahs : h * s < a)
    (hck : k < c) (hKh : h < k * a - h * c)
    (hW : 0 < c * (1 - h) - a * (1 - k))
    (hj : 0 < t - (s - 1) * (e / (1 + c - k)))
    (hYT : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0)
    (hUY : 0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫)
    (hOAP : 0 ≤ ⟪x 0 - x 2, x 3 - x 4⟫)
    (hAX_neg : ⟪x 4 - x 1, x 5 - x 1⟫ ≤ 0 → ⟪x 2 - x 1, x 4 - x 1⟫ ≤ 0)
    (hAX_pos : 0 ≤ ⟪x 4 - x 1, x 5 - x 1⟫ →
      0 ≤ ⟪x 2 - x 1, ⟪x 4 - x 1, x 5 - x 1⟫ • (x 5 - x 1) - ⟪x 5 - x 1, x 5 - x 1⟫ • (x 4 - x 1)⟫)
    (h18 : k < 1 → ⟪x 0 - x 3, (x 4 - x 1) +
      ((b * (1 - k) + e * (1 - h)) / -(a * (1 - k) - c * (1 - h))) • (x 5 - x 1)⟫ ≤ 0)
    (hDQ : 0 ≤ ⟪x 2 - x 3, QQ x h k⟫)
    (hv_le : a * ⟪x 3 - x 1, x 5 - x 1⟫ ≤ b * ⟪x 5 - x 1, x 5 - x 1⟫)
    (hfar_lt : k < 1 → ⟪x 2 - x 4, x 2 - x 3⟫ ≤ 0)
    (hfar_ge : 1 ≤ k → ⟪(1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1),
      (1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1)⟫ ≤
      k * ⟪(1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1), x 3 - x 4⟫) :
    ∃ x_ y_ : ℝ,
      let g := 1 + c - k
      let f := e / g
      let β := b / a + f
      let j := t - (s - 1) * f
      0 < y_ ∧ 0 < x_ ∧ x_ < y_ ∧ y_ ≤ β ∧
      h * y_ ≤ a * x_ ∧ s * x_ ≤ y_ - j ∧
      (⟪x 4 - x 1, x 5 - x 1⟫ ≤ 0 → x_ ≤ f) ∧
      P_D a b h c e k x_ y_ ≤ 0 ∧
      (k < 1 → P_E a b h c e k x_ y_ ≤ 0) := by
  set z := 1 - k; set B := 1 - h; set δ := k - h; set r := c - k; set g := 1 + r
  set C := a + B; set K := k * a - h * c; set H := k * b + h * e; set W := c * B - a * z
  set f := e / g; set Ntrue := b + C * f; set β := b / a + f; set ρ := H / K + f
  set j := t - (s - 1) * f
  have hg : 0 < g := by dsimp only [g, r]; linarith
  have hK : 0 < K := by linarith
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hr : 0 < r := by dsimp only [r]; linarith
  have hB : 0 ≤ B := by dsimp only [B]; linarith
  have hC : 0 < C := by dsimp only [C]; linarith
  have hg_eq : 1 + c - k = g := by dsimp only [g, r]; ring
  have hNa0 : N.a0 = -a := by linarith [LtN.ha]
  have hNb0 : N.b0 = b := LtN.hb.symm
  have hNh0 : N.h0 = h := LtN.hh.symm
  have hNa2 : N.a2 = -c := by linarith [LtN.hc]
  have hNb2 : N.b2 = -e := by linarith [LtN.he]
  have hNh2 : N.h2 = k := LtN.hk.symm
  have hNs : N.s = s := LtN.hs.symm
  have hNt : N.t = t := LtN.ht.symm
  have hYY : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  set YY := ⟪x 5 - x 1, x 5 - x 1⟫
  set X := x 4 - x 1; set Y := x 5 - x 1; set Z := x 3 - x 1; set P := x 3 - x 4
  set F := X + f • Y
  set ν := ⟪X, Y⟫ / YY
  set v := ⟪Z, Y⟫ / YY
  set x_ := ν + f
  set y_ := v + f
  set w_ := y_ - x_
  set n := ⟪F, F⟫ / YY
  set d := ⟪F, P⟫ / YY
  set p := ⟪P, P⟫ / YY
  have hP_eq : P = Z - X := by dsimp only [P, Z, X]; module
  have hFY : ⟪F, Y⟫ / YY = x_ := by
    dsimp only [F, x_, ν]
    rw [inner_add_left, real_inner_smul_left (r := f)]
    have hYYne : ⟪Y, Y⟫ ≠ 0 := hYY.ne'
    change (⟪X, Y⟫ + f * ⟪Y, Y⟫) / ⟪Y, Y⟫ = ⟪X, Y⟫ / ⟪Y, Y⟫ + f
    field_simp [hYYne]
  have hPY : ⟪P, Y⟫ / YY = w_ := by
    dsimp only [w_, y_, x_, v, ν]
    rw [hP_eq, inner_sub_left]; ring
  have hXY : ⟪X, Y⟫ = ν * YY := by dsimp only [ν]; field_simp [hYY.ne']
  have hZY : ⟪Z, Y⟫ = v * YY := by dsimp only [v]; field_simp [hYY.ne']
  have hFY' : ⟪F, Y⟫ = x_ * YY := by rw [← hFY]; field_simp [hYY.ne']
  have hPY' : ⟪P, Y⟫ = w_ * YY := by rw [← hPY]; field_simp [hYY.ne']
  have hFF : ⟪F, F⟫ = n * YY := by dsimp only [n]; field_simp [hYY.ne']
  have hFP : ⟪F, P⟫ = d * YY := by dsimp only [d]; field_simp [hYY.ne']
  have hPP : ⟪P, P⟫ = p * YY := by dsimp only [p]; field_simp [hYY.ne']
  have hgf : g * f = e := by dsimp only [f]; field_simp [hg.ne']
  have hX_eq : X = F - f • Y := by dsimp only [F]; module
  have hj_pos : 0 < j := by dsimp only [j, f]; rwa [← hg_eq]
  -- (36a): h * y_ ≤ a * x_ from Y.T ≤ 0
  have h36a : h * y_ ≤ a * x_ := by
    have hT_eq : TT x a h c e k = (h * g) • P - ((a - h) * g) • F := by
      unfold TT; dsimp only [P, F, X, Y]; rw [hg_eq, ← hgf]; module
    have hd : ⟪Y, TT x a h c e k⟫ = g * (h * w_ - (a - h) * x_) * YY := by
      rw [hT_eq, inner_sub_right, real_inner_smul_right (r := h * g),
          real_inner_smul_right (r := (a - h) * g),
          real_inner_comm P Y, real_inner_comm F Y, hPY', hFY']; ring
    have hneg : h * w_ - (a - h) * x_ ≤ 0 := by
      have : g * (h * w_ - (a - h) * x_) * YY ≤ 0 := by rw [← hd]; exact hYT
      exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_left this hYY) hg
    dsimp only [w_] at hneg; linarith
  -- (36b): s * x_ ≤ y_ - j from U.Y ≥ 0
  have h36b : s * x_ ≤ y_ - j := by
    have hU_eq : x 3 - x 6 = P - (s - 1) • F - j • Y := by
      dsimp only [P, F, X, Y, j]
      rw [LtN.hs, LtN.ht, N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have hd : ⟪x 3 - x 6, Y⟫ = (w_ - (s - 1) * x_ - j) * YY := by
      rw [hU_eq, inner_sub_left, inner_sub_left,
          real_inner_smul_left (r := s - 1), real_inner_smul_left (r := j), hPY', hFY']; ring
    have hnn : 0 ≤ w_ - (s - 1) * x_ - j := by
      have : 0 ≤ (w_ - (s - 1) * x_ - j) * YY := by rw [← hd]; exact hUY
      exact nonneg_of_mul_nonneg_left this hYY
    dsimp only [w_] at hnn; linarith
  have hy_pos : 0 < y_ := by
    have h1' : (a - h * s) * y_ ≥ a * j := by
      linarith only [mul_le_mul_of_nonneg_left h36b ha.le,
        mul_le_mul_of_nonneg_left h36a (show 0 ≤ s by linarith only [hs])]
    have h2' : 0 < a * j := mul_pos ha hj_pos
    exact pos_of_mul_pos_right (by linarith : 0 < (a - h * s) * y_) (by linarith : 0 ≤ a - h * s)
  have hx_pos : 0 < x_ := by
    have : 0 < h * y_ := mul_pos hh hy_pos
    exact pos_of_mul_pos_right (by linarith : 0 < a * x_) ha.le
  have hx_lt_y : x_ < y_ := by
    linarith only [h36b, hj_pos, mul_pos (sub_pos.mpr hs) hx_pos]
  have hy_le_β : y_ ≤ β := by
    dsimp only [y_, v, β]
    have : ⟪Z, Y⟫ / YY ≤ b / a := by rw [div_le_div_iff₀ hYY ha]; linarith
    linarith
  -- (37): k * d - r * n ≤ Rm c e k x_ y_
  have h37 : k * d - r * n ≤ Rm c e k x_ y_ := by
    have hA_eq : x 2 - x 1 = k • P - r • F - f • Y := by
      dsimp only [P, F, X, Y]
      rw [N.x1, N.x2, N.x3, N.x4, N.x5, hNa2, hNb2, hNh2]; simp only [nfP]
      rw [show (c : ℝ) = r + k by dsimp only [r]; ring, show (e : ℝ) = g * f from hgf.symm]
      rw [show g = 1 + r from rfl]; module
    unfold Rm; simp only [hg_eq]
    by_cases hxf : x_ ≤ f
    · rw [ite_eq_left hxf]
      have hν_le : ⟪X, Y⟫ ≤ 0 := by
        have : ν ≤ 0 := by dsimp only [x_] at hxf; linarith
        rw [hXY]; exact mul_nonpos_of_nonpos_of_nonneg this hYY.le
      have hax := hAX_neg hν_le
      have hd : ⟪x 2 - x 1, X⟫ = (k * d - r * n - f * (k * y_ - (c - 1) * x_ - f)) * YY := by
        rw [hA_eq, hX_eq, inner_sub_left, inner_sub_left,
            real_inner_smul_left (r := k), real_inner_smul_left (r := r), real_inner_smul_left (r := f),
            inner_sub_right, inner_sub_right, inner_sub_right,
            real_inner_smul_right (r := f), real_inner_smul_right (r := f), real_inner_smul_right (r := f),
            real_inner_comm F P, real_inner_comm F Y, hFP, hFF, hFY', hPY']
        dsimp only [r, w_]; ring
      have hle : (k * d - r * n - f * (k * y_ - (c - 1) * x_ - f)) * YY ≤ 0 := by rw [← hd]; exact hax
      linarith [nonpos_of_mul_nonpos_left hle hYY]
    · rw [ite_eq_right hxf]
      have hν_nn : 0 ≤ ⟪X, Y⟫ := by
        have : 0 ≤ ν := by dsimp only [x_] at hxf; linarith
        rw [hXY]; exact mul_nonneg this hYY.le
      have hax := hAX_pos hν_nn
      have hvec : ⟪X, Y⟫ • Y - YY • X = YY • (x_ • Y - F) := by
        rw [hXY, hX_eq]; dsimp only [x_]; module
      have hd : ⟪x 2 - x 1, ⟪X, Y⟫ • Y - YY • X⟫ =
          (x_ * (k * y_ - c * x_) - (k * d - r * n)) * YY ^ 2 := by
        rw [hA_eq, hvec, real_inner_smul_right (r := YY),
            inner_sub_left, inner_sub_left,
            real_inner_smul_left (r := k), real_inner_smul_left (r := r), real_inner_smul_left (r := f),
            inner_sub_right, inner_sub_right, inner_sub_right,
            real_inner_smul_right (r := x_), real_inner_smul_right (r := x_), real_inner_smul_right (r := x_),
            real_inner_comm F P, real_inner_comm F Y, hFP, hFF, hFY', hPY']
        dsimp only [r, w_]; ring
      have hnn : 0 ≤ (x_ * (k * y_ - c * x_) - (k * d - r * n)) * YY ^ 2 := by rw [← hd]; exact hax
      linarith [nonneg_of_mul_nonneg_left hnn (sq_pos_of_pos hYY)]
  -- Vector identities used in D.Q, far_lt, OAP, OZ:
  have hD_eq : x 2 - x 3 = (-g) • F - z • P := by
    dsimp only [F, P, X, Y, z]
    rw [N.x1, N.x2, N.x3, N.x4, N.x5, hNa2, hNb2, hNh2]; simp only [nfP]
    rw [show (c : ℝ) = g + k - 1 by dsimp only [g, r]; ring,
        show (e : ℝ) = g * f from hgf.symm]
    module
  have hAX_eq' : x 2 - x 4 = k • P - g • F := by
    dsimp only [F, P, X, Y]
    rw [N.x1, N.x2, N.x3, N.x4, N.x5, hNa2, hNb2, hNh2]; simp only [nfP]
    rw [show (c : ℝ) = g + k - 1 by dsimp only [g, r]; ring,
        show (e : ℝ) = g * f from hgf.symm]
    module
  have hOA_eq : x 0 - x 2 = (c - a - δ) • F - δ • P + Ntrue • Y := by
    dsimp only [F, P, X, Y, Ntrue, C, B, δ]
    rw [N.x0, N.x1, N.x2, N.x3, N.x4, N.x5, hNa0, hNb0, hNh0, hNa2, hNb2, hNh2]
    simp only [nfP]
    rw [show (e : ℝ) = g * f from hgf.symm]
    module
  have hOZ_eq : x 0 - x 3 = (-C) • F - B • P + Ntrue • Y := by
    dsimp only [F, P, X, Y, Ntrue, C, B]
    rw [N.x0, N.x1, N.x3, N.x4, N.x5, hNa0, hNb0, hNh0]
    simp only [nfP]
    module
  -- Lower row D.Q: ρ * (c * x_ + z * y_) - g * n - z * d ≤ 0
  have hDQ_row : ρ * (c * x_ + z * y_) - g * n - z * d ≤ 0 := by
    have hQ_eq : QQ x h k = K • (ρ • Y - F) := by
      have hcoef : K * ρ - K * f = H := by dsimp only [ρ]; field_simp [hK.ne']; ring
      have hcoef' : k * b + h * e = K * (ρ - f) := by dsimp only [H] at hcoef; linarith
      have hQ_rhs : K • (ρ • Y - F) = (-K) • X + (K * (ρ - f)) • Y := by
        dsimp only [F]; module
      calc QQ x h k
          = (-K) • X + (k * b + h * e) • Y := by
              unfold QQ; dsimp only [X, Y, K]
              rw [N.x0, N.x1, N.x2, N.x4, N.x5, hNa0, hNb0, hNh0, hNa2, hNb2, hNh2]
              simp only [nfP]; module
        _ = (-K) • X + (K * (ρ - f)) • Y := by rw [hcoef']
        _ = K • (ρ • Y - F) := hQ_rhs.symm
    have hd : ⟪x 2 - x 3, QQ x h k⟫ = K * (g * n + z * d - ρ * (c * x_ + z * y_)) * YY := by
      rw [hD_eq, hQ_eq, real_inner_smul_right (r := K),
          inner_sub_left, real_inner_smul_left (r := -g), real_inner_smul_left (r := z),
          inner_sub_right, inner_sub_right,
          real_inner_smul_right (r := ρ), real_inner_smul_right (r := ρ),
          real_inner_comm F P, hFF, hFP, hFY', hPY']
      dsimp only [w_, g, r, z]; ring
    have hnn : 0 ≤ K * (g * n + z * d - ρ * (c * x_ + z * y_)) * YY := by rw [← hd]; exact hDQ
    have := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hnn hYY) hK
    linarith
  -- Helper for (38) when k < 1:
  have h38_lt1 : ∀ (hk1 : k < 1),
      let M := (2 * k - 1) / g + k * z * (c - a - δ) / (g ^ 2 * δ)
      let I := k * z * Ntrue / (g ^ 2 * δ)
      n - M * d - I * w_ ≤ 0 := by
    intro hk1
    have hggd : 0 < g ^ 2 * δ := mul_pos (sq_pos_of_pos hg) hδ
    have hz : 0 < z := by dsimp only [z]; linarith
    have hAXD : (g ^ 2 * n - (2 * k - 1) * g * d - k * z * p) * YY ≤ 0 := by
      have hd : ⟪x 2 - x 4, x 2 - x 3⟫ =
          (g ^ 2 * n - (2 * k - 1) * g * d - k * z * p) * YY := by
        rw [hAX_eq', hD_eq, inner_sub_left,
            real_inner_smul_left (r := k), real_inner_smul_left (r := g),
            inner_sub_right, inner_sub_right,
            real_inner_smul_right (r := -g), real_inner_smul_right (r := z),
            real_inner_smul_right (r := -g), real_inner_smul_right (r := z),
            real_inner_comm F P, hFF, hFP, hPP]
        dsimp only [z]; ring
      rw [← hd]; exact hfar_lt hk1
    have hOAP' : (δ * p - (c - a - δ) * d - Ntrue * w_) * YY ≤ 0 := by
      have hd : ⟪x 0 - x 2, P⟫ = ((c - a - δ) * d - δ * p + Ntrue * w_) * YY := by
        rw [hOA_eq, inner_add_left, inner_sub_left,
            real_inner_smul_left (r := c - a - δ), real_inner_smul_left (r := δ),
            real_inner_smul_left (r := Ntrue), real_inner_comm P Y, hFP, hPP, hPY']; ring
      have : 0 ≤ ((c - a - δ) * d - δ * p + Ntrue * w_) * YY := by rw [← hd]; exact hOAP
      linarith
    have hc1 := nonpos_of_mul_nonpos_left hAXD hYY
    have hc2 := nonpos_of_mul_nonpos_left hOAP' hYY
    have hm1 : (1 / g ^ 2) * (g ^ 2 * n - (2 * k - 1) * g * d - k * z * p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hc1
    have hm2 : (k * z / (g ^ 2 * δ)) * (δ * p - (c - a - δ) * d - Ntrue * w_) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_pos (mul_pos hk hz) hggd).le hc2
    have hsum : (1 / g ^ 2) * (g ^ 2 * n - (2 * k - 1) * g * d - k * z * p) +
        (k * z / (g ^ 2 * δ)) * (δ * p - (c - a - δ) * d - Ntrue * w_) =
        n - ((2 * k - 1) / g + k * z * (c - a - δ) / (g ^ 2 * δ)) * d -
        (k * z * Ntrue / (g ^ 2 * δ)) * w_ := by
      field_simp [hg.ne', hδ.ne']; ring
    linarith
  -- Split on P_D ≤ 0 and P_E ≤ 0:
  have hy_le_β' : y_ ≤ b / a + e / (1 + c - k) := by dsimp only [β, f] at hy_le_β; rwa [← hg_eq] at hy_le_β
  have h36b' : s * x_ ≤ y_ - (t - (s - 1) * (e / (1 + c - k))) := by dsimp only [j, f] at h36b; rwa [← hg_eq] at h36b
  have hnu_f : ⟪x 4 - x 1, x 5 - x 1⟫ ≤ 0 → x_ ≤ e / (1 + c - k) := by
    intro hle; dsimp only [x_, ν, f]; rw [hg_eq]
    have : ⟪X, Y⟫ / YY ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hYY.le
    linarith
  refine ⟨x_, y_, hy_pos, hx_pos, hx_lt_y, hy_le_β', h36a, h36b', hnu_f, ?_, ?_⟩
  · -- P_D ≤ 0
    by_cases hk1 : k < 1
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, hΔ_pos, hgMz_pos, -⟩ :=
        sign_ids_lt1 ha hh hk hhk hk1 hr hKh hW
      set M := (2 * k - 1) / g + k * z * (c - a - δ) / (g ^ 2 * δ)
      set I := k * z * Ntrue / (g ^ 2 * δ)
      set Δ := k - r * M
      have h38 : n - M * d - I * w_ ≤ 0 := h38_lt1 hk1
      unfold P_D; simp only [ite_eq_left hk1]
      set b1 := (g * M + z) / Δ
      set b2 := c / Δ
      have hb1 : 0 ≤ b1 := (div_pos hgMz_pos hΔ_pos).le
      have hb2 : 0 ≤ b2 := (div_pos hc hΔ_pos).le
      have hcomb := add_le_add (add_le_add hDQ_row
        (mul_le_mul_of_nonneg_left (sub_nonpos.2 h37) hb1))
        (mul_le_mul_of_nonneg_left h38 hb2)
      have hid : ρ * (c * x_ + z * y_) - g * n - z * d +
          b1 * (k * d - r * n - Rm c e k x_ y_) + b2 * (n - M * d - I * w_) =
          ρ * (c * x_ + z * y_) - b1 * Rm c e k x_ y_ - b2 * I * w_ := by
        have hΔne : Δ ≠ 0 := hΔ_pos.ne'
        have hdef : Δ = k - r * M := rfl
        have hg1 : g = 1 + r := rfl
        have hz1 : z = 1 - k := rfl
        dsimp only [b1, b2]; field_simp [hΔne]; rw [hdef]; ring
      linarith
    · -- 1 ≤ k
      have hk_ge : 1 ≤ k := not_lt.1 hk1
      have h38 : n - (k / g) * d ≤ 0 := by
        have hFeq : (1 + c - k) • X + e • Y = g • F := by
          rw [hg_eq, show (e : ℝ) = g * f from hgf.symm]; dsimp only [F]; module
        have hfg := hfar_ge hk_ge
        rw [hFeq, real_inner_smul_left (r := g), real_inner_smul_right (r := g),
            real_inner_smul_left (r := g), hFF, hFP] at hfg
        have hraw : g * n - k * d ≤ 0 := by
          have : g * (g * n - k * d) * YY ≤ 0 := by linarith
          exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_left this hYY) hg
        have : (1 / g) * (g * n - k * d) = n - (k / g) * d := by field_simp [hg.ne']
        rw [← this]; exact mul_nonpos_of_nonneg_of_nonpos (div_pos one_pos hg).le hraw
      unfold P_D; simp only [ite_eq_right hk1]
      set M := k / g
      set Δ := k - r * M
      have hΔ_eq : Δ = k / g := by dsimp only [Δ, M, g, r]; field_simp [hg.ne']; ring
      have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; exact div_pos hk hg
      set b1 := (g * M + z) / Δ
      set b2 := c / Δ
      have hb1_eq : g * M + z = 1 := by dsimp only [M, z]; field_simp [hg.ne']; ring
      have hb1 : 0 ≤ b1 := by dsimp only [b1]; rw [hb1_eq]; exact (div_pos one_pos hΔ_pos).le
      have hb2 : 0 ≤ b2 := (div_pos hc hΔ_pos).le
      have hcomb := add_le_add (add_le_add hDQ_row
        (mul_le_mul_of_nonneg_left (sub_nonpos.2 h37) hb1))
        (mul_le_mul_of_nonneg_left h38 hb2)
      have hid : ρ * (c * x_ + z * y_) - g * n - z * d +
          b1 * (k * d - r * n - Rm c e k x_ y_) + b2 * (n - M * d) =
          ρ * (c * x_ + z * y_) - b1 * Rm c e k x_ y_ - b2 * 0 * w_ := by
        have hΔne : Δ ≠ 0 := hΔ_pos.ne'
        have hdef : Δ = k - r * M := rfl
        have hg1 : g = 1 + r := rfl
        have hz1 : z = 1 - k := rfl
        dsimp only [b1, b2]; field_simp [hΔne]; rw [hdef]; ring
      linarith
  · -- P_E ≤ 0 for k < 1
    intro hk1
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hΔ_pos, -, hCMB_pos⟩ :=
      sign_ids_lt1 ha hh hk hhk hk1 hr hKh hW
    set M := (2 * k - 1) / g + k * z * (c - a - δ) / (g ^ 2 * δ)
    set I := k * z * Ntrue / (g ^ 2 * δ)
    set Δ := k - r * M
    set l := z * Ntrue / W
    have h38 : n - M * d - I * w_ ≤ 0 := h38_lt1 hk1
    have hE_row : Ntrue * x_ + l * (Ntrue - a * x_ - B * y_) - C * n - B * d ≤ 0 := by
      have hlam_eq : (b * (1 - k) + e * (1 - h)) / -(a * (1 - k) - c * (1 - h)) - f = l := by
        have hW_eq : -(a * (1 - k) - c * (1 - h)) = W := by dsimp only [W, B, z]; ring
        have hWne : W ≠ 0 := hW.ne'
        have hge : e = g * f := by dsimp only [f]; field_simp [hg.ne']
        rw [hW_eq]
        have hnum : b * (1 - k) + e * (1 - h) - f * W = z * Ntrue := by
          rw [hge]; dsimp only [Ntrue, C, B, z, W, g, r]; ring
        rw [show (b * (1 - k) + e * (1 - h)) / W - f = (b * (1 - k) + e * (1 - h) - f * W) / W by
          rw [sub_div, mul_div_cancel_right₀ _ hWne], hnum]
      have hFl_eq : X + ((b * (1 - k) + e * (1 - h)) / -(a * (1 - k) - c * (1 - h))) • Y =
          F + l • Y := by
        rw [← hlam_eq]; dsimp only [F]; module
      have h18' := h18 hk1
      rw [hOZ_eq, hFl_eq] at h18'
      have hd : ⟪(-C) • F - B • P + Ntrue • Y, F + l • Y⟫ =
          (Ntrue * x_ + l * (Ntrue - a * x_ - B * y_) - C * n - B * d) * YY := by
        have h1' : ⟪F, F + l • Y⟫ = (n + l * x_) * YY := by
          rw [inner_add_right, real_inner_smul_right (r := l), hFF, hFY']; ring
        have h2' : ⟪P, F + l • Y⟫ = (d + l * w_) * YY := by
          rw [inner_add_right, real_inner_smul_right (r := l), real_inner_comm F P, hFP, hPY']; ring
        have h3' : ⟪Y, F + l • Y⟫ = (x_ + l) * YY := by
          rw [inner_add_right, real_inner_smul_right (r := l), real_inner_comm F Y, hFY']; ring
        rw [inner_add_left, inner_sub_left,
            real_inner_smul_left (r := -C), real_inner_smul_left (r := B),
            real_inner_smul_left (r := Ntrue), h1', h2', h3']
        dsimp only [C, w_]; ring
      rw [hd] at h18'
      exact nonpos_of_mul_nonpos_left h18' hYY
    unfold P_E
    set b1 := (C * M + B) / Δ
    set b2 := (k * C + r * B) / Δ
    have hb1 : 0 ≤ b1 := (div_pos hCMB_pos hΔ_pos).le
    have hb2 : 0 ≤ b2 := div_nonneg (add_nonneg (mul_pos hk hC).le (mul_nonneg hr.le hB)) hΔ_pos.le
    have hcomb := add_le_add (add_le_add hE_row
      (mul_le_mul_of_nonneg_left (sub_nonpos.2 h37) hb1))
      (mul_le_mul_of_nonneg_left h38 hb2)
    have hid : Ntrue * x_ + l * (Ntrue - a * x_ - B * y_) - C * n - B * d +
        b1 * (k * d - r * n - Rm c e k x_ y_) + b2 * (n - M * d - I * w_) =
        Ntrue * x_ + l * (Ntrue - a * x_ - B * y_) - b1 * Rm c e k x_ y_ - b2 * I * w_ := by
      have hΔne : Δ ≠ 0 := hΔ_pos.ne'
      have hdef : Δ = k - r * M := rfl
      dsimp only [b1, b2]; field_simp [hΔne]; rw [hdef]; ring
    linarith


/-! ## Clean named coefficients for `A188` §2–§3 -/

noncomputable def f_of (c e k : ℝ) : ℝ := e / (1 + c - k)
noncomputable def Ntrue_of (a b h c e k : ℝ) : ℝ := b + (a + (1 - h)) * f_of c e k
noncomputable def rho_of (a b h c e k : ℝ) : ℝ := (k * b + h * e) / (k * a - h * c) + f_of c e k
noncomputable def l_of (a b h c e k : ℝ) : ℝ := (1 - k) * Ntrue_of a b h c e k / (c * (1 - h) - a * (1 - k))
noncomputable def M_of (a h c k : ℝ) : ℝ :=
  let g := 1 + c - k; let z := 1 - k; let δ := k - h
  if k < 1 then (2 * k - 1) / g + k * z * (c - a - δ) / (g ^ 2 * δ) else k / g
noncomputable def I_of (a b h c e k : ℝ) : ℝ :=
  let g := 1 + c - k; let z := 1 - k; let δ := k - h
  if k < 1 then k * z * Ntrue_of a b h c e k / (g ^ 2 * δ) else 0
noncomputable def Δ_of (a h c k : ℝ) : ℝ := k - (c - k) * M_of a h c k
noncomputable def mD_of (a h c k : ℝ) : ℝ := ((1 + c - k) * M_of a h c k + (1 - k)) / Δ_of a h c k
noncomputable def n2D_of (a h c k : ℝ) : ℝ := c / Δ_of a h c k
noncomputable def mE_of (a h c k : ℝ) : ℝ := ((a + (1 - h)) * M_of a h c k + (1 - h)) / Δ_of a h c k
noncomputable def n2E_of (a h c k : ℝ) : ℝ := (k * (a + (1 - h)) + (c - k) * (1 - h)) / Δ_of a h c k

/-- Divided moving-row RHS `V±(u, y) = Rm(c, e, k, y*u, y) / y` (`A188` (42)). -/
noncomputable def Vm (c e k u y : ℝ) : ℝ :=
  let f := f_of c e k
  if y * u ≤ f then f * (k - (c - 1) * u - f / y)
  else y * u * (k - c * u)

/-- Divided `P_D` as a function of `(u, y)` (`A188` (42)). -/
noncomputable def pD_u (a b h c e k u y : ℝ) : ℝ :=
  rho_of a b h c e k * (c * u + (1 - k)) -
  mD_of a h c k * Vm c e k u y -
  n2D_of a h c k * I_of a b h c e k * (1 - u)

/-- Divided `P_E` as a function of `(u, y)` (`A188` (42), `k < 1`). -/
noncomputable def pE_u (a b h c e k u y : ℝ) : ℝ :=
  Ntrue_of a b h c e k * u +
  l_of a b h c e k * (Ntrue_of a b h c e k / y - a * u - (1 - h)) -
  mE_of a h c k * Vm c e k u y -
  n2E_of a h c k * I_of a b h c e k * (1 - u)

lemma pD_u_mul {a b h c e k u y : ℝ} (hy : 0 < y) :
    y * pD_u a b h c e k u y = P_D a b h c e k (y * u) y := by
  have hyne : y ≠ 0 := hy.ne'
  have hV : ∀ m f : ℝ, y * (m * (f * (k - (c - 1) * u - f / y))) =
      m * (f * (k * y - (c - 1) * (y * u) - f)) := fun m f => by field_simp [hyne]
  have h1c : 1 + (c - k) = 1 + c - k := (add_sub_assoc 1 c k).symm
  have hM : M_of a h c k =
      if k < 1 then (2 * k - 1) / (1 + c - k) + k * (1 - k) * (c - a - (k - h)) / ((1 + c - k) ^ 2 * (k - h))
      else k / (1 + c - k) := rfl
  have hI : I_of a b h c e k =
      if k < 1 then k * (1 - k) * Ntrue_of a b h c e k / ((1 + c - k) ^ 2 * (k - h))
      else 0 := rfl
  unfold pD_u P_D Vm Rm rho_of mD_of n2D_of Δ_of
  have h1 : (1 + (c - k)) = (1 + c - k) := h1c
  by_cases hle : y * u ≤ f_of c e k
  · rw [ite_eq_left hle, ite_eq_left (show y * u ≤ e / (1 + c - k) from hle),
        show e / (1 + c - k) = f_of c e k from rfl, hM, hI, mul_sub, mul_sub, hV]
    unfold Ntrue_of f_of
    simp only [h1c]
    by_cases hk1 : k < 1
    · simp only [ite_eq_left hk1]; ring
    · simp only [ite_eq_right hk1]; ring
  · rw [ite_eq_right hle, ite_eq_right (show ¬ (y * u ≤ e / (1 + c - k)) from hle), hM, hI]
    unfold Ntrue_of f_of
    simp only [h1c]
    by_cases hk1 : k < 1
    · simp only [ite_eq_left hk1]; ring
    · simp only [ite_eq_right hk1]; ring

lemma pE_u_mul {a b h c e k u y : ℝ} (hk1 : k < 1) (hy : 0 < y) :
    y * pE_u a b h c e k u y = P_E a b h c e k (y * u) y := by
  have hyne : y ≠ 0 := hy.ne'
  have hL : ∀ N l : ℝ, y * (l * (N / y - a * u - (1 - h))) =
      l * (N - a * (y * u) - (1 - h) * y) := fun N l => by field_simp [hyne]
  have hV : ∀ m f : ℝ, y * (m * (f * (k - (c - 1) * u - f / y))) =
      m * (f * (k * y - (c - 1) * (y * u) - f)) := fun m f => by field_simp [hyne]
  have h1c : 1 + (c - k) = 1 + c - k := (add_sub_assoc 1 c k).symm
  have hM : M_of a h c k =
      (2 * k - 1) / (1 + c - k) + k * (1 - k) * (c - a - (k - h)) / ((1 + c - k) ^ 2 * (k - h)) := by
    unfold M_of; rw [ite_eq_left hk1]
  have hI : I_of a b h c e k =
      k * (1 - k) * Ntrue_of a b h c e k / ((1 + c - k) ^ 2 * (k - h)) := by
    unfold I_of; rw [ite_eq_left hk1]
  have hN : Ntrue_of a b h c e k = b + (a + (1 - h)) * (e / (1 + c - k)) := rfl
  unfold pE_u P_E Vm Rm l_of mE_of n2E_of Δ_of
  by_cases hle : y * u ≤ f_of c e k
  · rw [ite_eq_left hle, ite_eq_left (show y * u ≤ e / (1 + c - k) from hle),
        show e / (1 + c - k) = f_of c e k from rfl, hM, hI, mul_sub, mul_sub, mul_add, hL, hV,
        hN]
    simp only [h1c]; ring
  · rw [ite_eq_right hle, ite_eq_right (show ¬ (y * u ≤ e / (1 + c - k)) from hle),
        hM, hI, mul_sub, mul_sub, mul_add, hL, hN]
    simp only [h1c]; ring

lemma pD_u_neg_eq {a b h c e k u y : ℝ} (hle : y * u ≤ f_of c e k) :
    pD_u a b h c e k u y =
      (c * rho_of a b h c e k + mD_of a h c k * f_of c e k * (c - 1) + n2D_of a h c k * I_of a b h c e k) * u +
      ((1 - k) * rho_of a b h c e k - mD_of a h c k * f_of c e k * (k - f_of c e k / y) -
        n2D_of a h c k * I_of a b h c e k) := by
  unfold pD_u Vm; simp only [ite_eq_left hle]; ring

lemma pE_u_neg_eq {a b h c e k u y : ℝ} (hle : y * u ≤ f_of c e k) :
    pE_u a b h c e k u y =
      (Ntrue_of a b h c e k - a * l_of a b h c e k + mE_of a h c k * f_of c e k * (c - 1) +
        n2E_of a h c k * I_of a b h c e k) * u +
      (l_of a b h c e k * (Ntrue_of a b h c e k / y - (1 - h)) -
        mE_of a h c k * f_of c e k * (k - f_of c e k / y) -
        n2E_of a h c k * I_of a b h c e k) := by
  unfold pE_u Vm; simp only [ite_eq_left hle]; ring

lemma pD_u_pos_eq {a b h c e k u y : ℝ} (hy : 0 < y) (hge : f_of c e k ≤ y * u) :
    pD_u a b h c e k u y =
      (mD_of a h c k * c * y) * u ^ 2 +
      (c * rho_of a b h c e k + n2D_of a h c k * I_of a b h c e k - mD_of a h c k * y * k) * u +
      ((1 - k) * rho_of a b h c e k - n2D_of a h c k * I_of a b h c e k) := by
  unfold pD_u Vm
  by_cases hle : y * u ≤ f_of c e k
  · have heq : y * u = f_of c e k := le_antisymm hle hge
    simp only [ite_eq_left hle]
    rw [show f_of c e k / y = u by rw [← heq]; field_simp [hy.ne'], ← heq]; ring
  · simp only [ite_eq_right hle]; ring

lemma pE_u_pos_eq {a b h c e k u y : ℝ} (hy : 0 < y) (hge : f_of c e k ≤ y * u) :
    pE_u a b h c e k u y =
      (mE_of a h c k * c * y) * u ^ 2 +
      (Ntrue_of a b h c e k - a * l_of a b h c e k + n2E_of a h c k * I_of a b h c e k - mE_of a h c k * y * k) * u +
      (l_of a b h c e k * (Ntrue_of a b h c e k / y - (1 - h)) - n2E_of a h c k * I_of a b h c e k) := by
  unfold pE_u Vm
  by_cases hle : y * u ≤ f_of c e k
  · have heq : y * u = f_of c e k := le_antisymm hle hge
    simp only [ite_eq_left hle]
    rw [show f_of c e k / y = u by rw [← heq]; field_simp [hy.ne'], ← heq]; ring
  · simp only [ite_eq_right hle]; ring

/-- Helper: positive signs for all named projected coefficients. -/
lemma coeff_signs {a b h c e k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (he : 0 < e) (hk : 0 < k)
    (hhk : h < k) (h1 : h ≤ 1) (hr : 0 < c - k) (hKh : h < k * a - h * c)
    (hW : 0 < c * (1 - h) - a * (1 - k)) :
    0 < f_of c e k ∧ 0 < Ntrue_of a b h c e k ∧ 0 < rho_of a b h c e k ∧
    0 < Δ_of a h c k ∧ 0 < mD_of a h c k ∧ 0 < n2D_of a h c k ∧ 0 ≤ I_of a b h c e k ∧
    (k < 1 → 0 < l_of a b h c e k ∧ 0 < mE_of a h c k ∧ 0 < n2E_of a h c k) := by
  have hg : 0 < 1 + c - k := by linarith
  have hf : 0 < f_of c e k := div_pos he hg
  have hK : 0 < k * a - h * c := by linarith
  have hH : 0 < k * b + h * e := add_pos (mul_pos hk hb) (mul_pos hh he)
  have hNtrue : 0 < Ntrue_of a b h c e k :=
    add_pos hb (mul_pos (by linarith) hf)
  have hρ : 0 < rho_of a b h c e k := add_pos (div_pos hH hK) hf
  by_cases hk1 : k < 1
  · obtain ⟨-, hz, hB', hδ, -, -, -, -, -, -, hΔ_pos, hgMz_pos, hCMB_pos⟩ :=
      sign_ids_lt1 ha hh hk hhk hk1 hr hKh hW
    have hΔ' : 0 < Δ_of a h c k := by
      unfold Δ_of M_of; simp only [ite_eq_left hk1, show 1 + (c - k) = 1 + c - k by ring] at hΔ_pos ⊢; exact hΔ_pos
    have hmD' : 0 < mD_of a h c k := by
      refine div_pos ?_ hΔ'
      unfold M_of; simp only [ite_eq_left hk1, show 1 + (c - k) = 1 + c - k by ring] at hgMz_pos ⊢; exact hgMz_pos
    have hn2D' : 0 < n2D_of a h c k := div_pos hc hΔ'
    have hI' : 0 ≤ I_of a b h c e k := by
      unfold I_of; simp only [ite_eq_left hk1]
      exact (div_pos (mul_pos (mul_pos hk hz) hNtrue) (mul_pos (sq_pos_of_pos hg) hδ)).le
    refine ⟨hf, hNtrue, hρ, hΔ', hmD', hn2D', hI', fun _ => ?_⟩
    have hl' : 0 < l_of a b h c e k := div_pos (mul_pos hz hNtrue) hW
    have hmE' : 0 < mE_of a h c k := by
      refine div_pos ?_ hΔ'
      unfold M_of; simp only [ite_eq_left hk1, show 1 + (c - k) = 1 + c - k by ring] at hCMB_pos ⊢; exact hCMB_pos
    have hn2E' : 0 < n2E_of a h c k :=
      div_pos (add_pos (mul_pos hk (by linarith)) (mul_pos hr hB')) hΔ'
    exact ⟨hl', hmE', hn2E'⟩
  · have hΔ_eq : Δ_of a h c k = k / (1 + c - k) := by
      unfold Δ_of M_of; simp only [ite_eq_right hk1]; field_simp [hg.ne']; ring
    have hΔ' : 0 < Δ_of a h c k := by rw [hΔ_eq]; exact div_pos hk hg
    have hmD_eq : mD_of a h c k = 1 / Δ_of a h c k := by
      unfold mD_of M_of; simp only [ite_eq_right hk1]; congr 1; field_simp [hg.ne']; ring
    have hmD' : 0 < mD_of a h c k := by rw [hmD_eq]; exact div_pos one_pos hΔ'
    have hn2D' : 0 < n2D_of a h c k := div_pos hc hΔ'
    have hI' : 0 ≤ I_of a b h c e k := by unfold I_of; simp only [ite_eq_right hk1]; exact le_rfl
    exact ⟨hf, hNtrue, hρ, hΔ', hmD', hn2D', hI', fun h => absurd h hk1⟩

/-! ## Lemmas 2 & 3: `moveNegative` and `movePositive` (`A188` §3) -/

/-- **Lemma 2 (`MoveNegative`, `A188` §3)**:
    Any feasible `(x_, y_)` on the negative branch (`x_ ≤ f`) moves to `y* = min(β, a * f / h)`. -/
theorem moveNegative {a b h c e k s t x_ y_ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (he : 0 < e) (hk : 0 < k)
    (hs : 1 < s) (hhk : h < k) (h1 : h ≤ 1)
    (hck : k < c) (hKh : h < k * a - h * c)
    (hW : 0 < c * (1 - h) - a * (1 - k))
    (hj : 0 < t - (s - 1) * f_of c e k)
    (hy_pos : 0 < y_) (hx_pos : 0 < x_) (hy_le : y_ ≤ b / a + f_of c e k)
    (h36a : h * y_ ≤ a * x_) (h36b : s * x_ ≤ y_ - (t - (s - 1) * f_of c e k))
    (hneg : x_ ≤ f_of c e k)
    (hPD : P_D a b h c e k x_ y_ ≤ 0)
    (hPE : k < 1 → P_E a b h c e k x_ y_ ≤ 0) :
    let f := f_of c e k; let β := b / a + f; let j := t - (s - 1) * f
    let ys := min β (a * f / h)
    ∃ u : ℝ,
      0 < ys ∧ h / a ≤ u ∧ u ≤ (1 - j / ys) / s ∧ u ≤ f / ys ∧
      pD_u a b h c e k u ys ≤ 0 ∧ (k < 1 → pE_u a b h c e k u ys ≤ 0) := by
  dsimp only
  set f := f_of c e k; set β := b / a + f; set j := t - (s - 1) * f; set ys := min β (a * f / h)
  have hr : 0 < c - k := by linarith
  obtain ⟨hf, hNtrue, hρ, -, hmD, hn2D, hI_nn, hposE⟩ :=
    coeff_signs ha hb hh hc he hk hhk h1 hr hKh hW
  have hβ_pos : 0 < β := add_pos (div_pos hb ha) hf
  have hys_pos : 0 < ys := lt_min hβ_pos (div_pos (mul_pos ha hf) hh)
  set u := x_ / y_
  have hu_pos : 0 < u := div_pos hx_pos hy_pos
  have hyu : y_ * u = x_ := by dsimp only [u]; field_simp [hy_pos.ne']
  have hu0 : h / a ≤ u := by
    dsimp only [u]; rw [div_le_div_iff₀ ha hy_pos]; linarith
  have hu1 : u ≤ (1 - j / y_) / s := by
    rw [le_div_iff₀ (by linarith : 0 < s)]
    dsimp only [u]; rw [div_mul_eq_mul_div, div_le_iff₀ hy_pos]
    have : (1 - j / y_) * y_ = y_ - j := by field_simp [hy_pos.ne']
    rw [this]; linarith
  have hpD_u : pD_u a b h c e k u y_ ≤ 0 :=
    nonpos_of_mul_nonpos_right (by rw [pD_u_mul hy_pos, hyu]; exact hPD) hy_pos
  have hpE_u : k < 1 → pE_u a b h c e k u y_ ≤ 0 := fun hk1 =>
    nonpos_of_mul_nonpos_right (by rw [pE_u_mul hk1 hy_pos, hyu]; exact hPE hk1) hy_pos
  have hmono_D : ∀ y, y_ ≤ y → y * u ≤ f → pD_u a b h c e k u y ≤ pD_u a b h c e k u y_ := by
    intro y hy1 hyu'
    rw [pD_u_neg_eq hyu', pD_u_neg_eq (by linarith [hyu, hneg])]
    have hinv : f / y ≤ f / y_ := div_le_div_of_nonneg_left hf.le hy_pos hy1
    linarith only [mul_le_mul_of_nonneg_left hinv (mul_nonneg hmD.le hf.le)]
  have hmono_E : k < 1 → ∀ y, y_ ≤ y → y * u ≤ f → pE_u a b h c e k u y ≤ pE_u a b h c e k u y_ := by
    intro hk1 y hy1 hyu'
    obtain ⟨hl, hmE, -⟩ := hposE hk1
    rw [pE_u_neg_eq hyu', pE_u_neg_eq (by linarith [hyu, hneg])]
    have hinvN : Ntrue_of a b h c e k / y ≤ Ntrue_of a b h c e k / y_ :=
      div_le_div_of_nonneg_left hNtrue.le hy_pos hy1
    have hinvf : f / y ≤ f / y_ := div_le_div_of_nonneg_left hf.le hy_pos hy1
    linarith only [mul_le_mul_of_nonneg_left hinvN hl.le,
      mul_le_mul_of_nonneg_left hinvf (mul_nonneg hmE.le hf.le)]
  have hu1_mono : ∀ y, y_ ≤ y → (1 - j / y_) / s ≤ (1 - j / y) / s := by
    intro y hy1
    have : j / y ≤ j / y_ := div_le_div_of_nonneg_left hj.le hy_pos hy1
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  by_cases hcase : β ≤ f / u
  · have hfu_le : f / u ≤ a * f / h := by
      rw [div_le_div_iff₀ hu_pos hh]
      have : h ≤ a * u := by rwa [div_le_iff₀ ha, mul_comm] at hu0
      nlinarith
    have hys_eq : ys = β := min_eq_left (le_trans hcase hfu_le)
    have hβu : β * u ≤ f := by rw [le_div_iff₀ hu_pos] at hcase; linarith
    refine ⟨u, hys_pos, hu0, ?_, ?_, ?_, ?_⟩
    · rw [hys_eq]; exact le_trans hu1 (hu1_mono β hy_le)
    · rw [hys_eq, le_div_iff₀ hβ_pos]; linarith
    · rw [hys_eq]; exact le_trans (hmono_D β hy_le hβu) hpD_u
    · intro hk1; rw [hys_eq]; exact le_trans (hmono_E hk1 β hy_le hβu) (hpE_u hk1)
  · push Not at hcase
    set y1 := f / u
    have hy1_pos : 0 < y1 := div_pos hf hu_pos
    have hy_le_y1 : y_ ≤ y1 := by rw [le_div_iff₀ hu_pos]; linarith [hyu, hneg]
    have hy1u : y1 * u = f := by dsimp only [y1]; field_simp [hu_pos.ne']
    have hy1_le_ys : y1 ≤ ys := le_min hcase.le (by
      rw [div_le_div_iff₀ hu_pos hh]
      have : h ≤ a * u := by rwa [div_le_iff₀ ha, mul_comm] at hu0
      nlinarith)
    set u' := f / ys
    have hu'_le_u : u' ≤ u := by
      rw [show u' = f / ys from rfl, div_le_iff₀ hys_pos]
      have := mul_le_mul_of_nonneg_right hy1_le_ys hu_pos.le
      linarith [hy1u]
    have hu0_le_u' : h / a ≤ u' := by
      rw [show u' = f / ys from rfl, div_le_div_iff₀ ha hys_pos]
      have hys_ub : ys ≤ a * f / h := min_le_right _ _
      rw [le_div_iff₀ hh] at hys_ub; linarith
    have hys_u' : ys * u' = f := by dsimp only [u']; field_simp [hys_pos.ne']
    refine ⟨u', hys_pos, hu0_le_u', ?_, le_rfl, ?_, ?_⟩
    · exact le_trans hu'_le_u (le_trans hu1 (hu1_mono ys (le_trans hy_le_y1 hy1_le_ys)))
    · have hD1 := le_trans (hmono_D y1 hy_le_y1 hy1u.le) hpD_u
      have hDdiff : pD_u a b h c e k u' ys ≤ pD_u a b h c e k u y1 := by
        rw [pD_u_neg_eq hys_u'.le, pD_u_neg_eq hy1u.le]
        have hf1 : f_of c e k / ys = u' := rfl
        have hf2 : f_of c e k / y1 = u := by
          change f / y1 = u
          rw [show y1 = f / u from rfl, div_div_eq_mul_div, mul_div_cancel_left₀ _ hf.ne']
        rw [hf1, hf2]
        have hcoef := add_pos_of_pos_of_nonneg
          (add_pos_of_pos_of_nonneg (mul_pos hc hρ) (mul_nonneg (mul_nonneg hmD.le hf.le) hc.le))
          (mul_nonneg hn2D.le hI_nn)
        linarith only [mul_le_mul_of_nonneg_left hu'_le_u hcoef.le]
      exact le_trans hDdiff hD1
    · intro hk1
      obtain ⟨hl, hmE, hn2E⟩ := hposE hk1
      have hE1 := le_trans (hmono_E hk1 y1 hy_le_y1 hy1u.le) (hpE_u hk1)
      have hEdiff : pE_u a b h c e k u' ys ≤ pE_u a b h c e k u y1 := by
        rw [pE_u_neg_eq hys_u'.le, pE_u_neg_eq hy1u.le]
        have hf1 : f_of c e k / ys = u' := rfl
        have hf2 : f_of c e k / y1 = u := by
          change f / y1 = u
          rw [show y1 = f / u from rfl, div_div_eq_mul_div, mul_div_cancel_left₀ _ hf.ne']
        have hN1 : Ntrue_of a b h c e k / ys = (Ntrue_of a b h c e k / f) * u' := by
          change Ntrue_of a b h c e k / ys = (Ntrue_of a b h c e k / f) * (f / ys)
          rw [div_mul_div_cancel₀ hf.ne']
        have hN2 : Ntrue_of a b h c e k / y1 = (Ntrue_of a b h c e k / f) * u := by
          dsimp only [y1]; rw [div_div_eq_mul_div]; ring
        rw [hf1, hf2, hN1, hN2]
        have hNf_gt : a < Ntrue_of a b h c e k / f := by
          rw [lt_div_iff₀ hf]
          unfold Ntrue_of
          linarith only [hb, mul_nonneg (sub_nonneg.mpr h1) hf.le]
        have hcoef := add_nonneg
          (add_nonneg (mul_nonneg hl.le (sub_nonneg.mpr hNf_gt.le))
            (mul_nonneg (mul_nonneg hmE.le hf.le) hc.le))
          (mul_nonneg hn2E.le hI_nn)
        linarith only [mul_le_mul_of_nonneg_left hu'_le_u (add_nonneg hNtrue.le hcoef)]
      exact le_trans hEdiff hE1

/-- **Lemma 3 (`MovePositive`, `A188` §3, `k < 1`)**:
    First prove `(45)` `u < k / c` from `p_D ≤ 0`, then increase `y` to `y* = β` by monotonicity. -/
theorem movePositive {a b h c e k s t x_ y_ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (he : 0 < e) (hk : 0 < k)
    (hs : 1 < s) (hhk : h < k) (h1 : h ≤ 1) (hk1 : k < 1)
    (hck : k < c) (hKh : h < k * a - h * c)
    (hW : 0 < c * (1 - h) - a * (1 - k))
    (hj : 0 < t - (s - 1) * f_of c e k)
    (hy_pos : 0 < y_) (hx_pos : 0 < x_) (hy_le : y_ ≤ b / a + f_of c e k)
    (h36a : h * y_ ≤ a * x_) (h36b : s * x_ ≤ y_ - (t - (s - 1) * f_of c e k))
    (hpos : f_of c e k ≤ x_)
    (hPD : P_D a b h c e k x_ y_ ≤ 0)
    (hPE : P_E a b h c e k x_ y_ ≤ 0) :
    let f := f_of c e k; let β := b / a + f; let j := t - (s - 1) * f
    ∃ u : ℝ,
      0 < β ∧ h / a ≤ u ∧ f / β ≤ u ∧ u ≤ (1 - j / β) / s ∧ u < k / c ∧
      pD_u a b h c e k u β ≤ 0 ∧ pE_u a b h c e k u β ≤ 0 := by
  dsimp only
  set f := f_of c e k; set β := b / a + f; set j := t - (s - 1) * f
  have hr : 0 < c - k := by linarith
  obtain ⟨hf, hNtrue, hρ, hΔ, hmD, hn2D, -, hposE⟩ :=
    coeff_signs ha hb hh hc he hk hhk h1 hr hKh hW
  obtain ⟨hl, hmE, -⟩ := hposE hk1
  obtain ⟨hg, hz, -, hδ, hK, -, hid1, -, -, -, -, -, -⟩ :=
    sign_ids_lt1 ha hh hk hhk hk1 hr hKh hW
  have hH : 0 < k * b + h * e := add_pos (mul_pos hk hb) (mul_pos hh he)
  have hβ_pos : 0 < β := add_pos (div_pos hb ha) hf
  set u := x_ / y_
  have hu_pos : 0 < u := div_pos hx_pos hy_pos
  have hyu : y_ * u = x_ := by dsimp only [u]; field_simp [hy_pos.ne']
  have hu0 : h / a ≤ u := by
    dsimp only [u]; rw [div_le_div_iff₀ ha hy_pos]; linarith
  have hu1 : u ≤ (1 - j / y_) / s := by
    rw [le_div_iff₀ (by linarith : 0 < s)]
    dsimp only [u]; rw [div_mul_eq_mul_div, div_le_iff₀ hy_pos]
    have : (1 - j / y_) * y_ = y_ - j := by field_simp [hy_pos.ne']
    rw [this]; linarith
  have hpD_u : pD_u a b h c e k u y_ ≤ 0 :=
    nonpos_of_mul_nonpos_right (by rw [pD_u_mul hy_pos, hyu]; exact hPD) hy_pos
  have hpE_u : pE_u a b h c e k u y_ ≤ 0 :=
    nonpos_of_mul_nonpos_right (by rw [pE_u_mul hk1 hy_pos, hyu]; exact hPE) hy_pos
  have hfy_le : f ≤ y_ * u := by linarith [hyu, hpos]
  -- Step 1: prove (45): u < k / c
  have hu_lt_kc : u < k / c := by
    by_contra hge; push Not at hge
    have hk_le_cu : k ≤ c * u := by
      have : k / c ≤ u := hge
      rwa [div_le_iff₀ hc, mul_comm] at this
    have h1u : 1 - u ≤ (c - k) / c := by
      have : 1 - k / c = (c - k) / c := by field_simp [hc.ne']
      linarith
    set g := 1 + (c - k)
    set z := 1 - k
    set δ := k - h
    set r := c - k
    set K := k * a - h * c
    set H := k * b + h * e
    set Dstar := k * g * δ + r * z * (K + δ)
    have hDstar_pos : 0 < Dstar :=
      add_pos (mul_pos (mul_pos hk hg) hδ) (mul_pos (mul_pos hr hz) (add_pos hK hδ))
    have hDstar_eq : g ^ 2 * δ * Δ_of a h c k = Dstar := by
      have hM_sub : g ^ 2 * δ * (k / g - M_of a h c k) = z * (K + δ) := by
        have hM_id : k / g - M_of a h c k = z * (K + δ) / (g ^ 2 * δ) := by
          have hg1 : 1 + (c - k) = 1 + c - k := by ring
          unfold M_of; simp only [ite_eq_left hk1]
          simpa only [hg1, g, r, z, δ, K] using hid1
        rw [hM_id]; exact mul_div_cancel₀ _ (mul_pos (sq_pos_of_pos hg) hδ).ne'
      have hfac : g ^ 2 * δ * Δ_of a h c k = k * g * δ + r * (g ^ 2 * δ * (k / g - M_of a h c k)) := by
        unfold Δ_of
        have hkg : g * (k / g) = k := mul_div_cancel₀ _ hg.ne'
        calc g ^ 2 * δ * (k - r * M_of a h c k)
            = g * δ * (g * (k / g)) + r * (g ^ 2 * δ * (k / g - M_of a h c k)) -
                g * δ * (g * (k / g)) + g ^ 2 * δ * (k - r * (k / g)) := by ring
          _ = k * g * δ + r * (g ^ 2 * δ * (k / g - M_of a h c k)) := by
                rw [hkg]; dsimp only [g, r]; field_simp [hg.ne']; ring
      rw [hfac, hM_sub]; dsimp only [Dstar]; ring
    have h_n2DI : n2D_of a h c k * I_of a b h c e k = c * k * z * Ntrue_of a b h c e k / Dstar := by
      unfold n2D_of I_of
      simp only [ite_eq_left hk1]
      rw [show 1 + c - k = g by dsimp only [g, r]; ring, ← hDstar_eq]
      rw [div_mul_div_comm, show Δ_of a h c k * (g ^ 2 * δ) = g ^ 2 * δ * Δ_of a h c k by ring,
          show c * (k * z * Ntrue_of a b h c e k) = c * k * z * Ntrue_of a b h c e k by ring]
    have h_lb : rho_of a b h c e k - r * k * z * Ntrue_of a b h c e k / Dstar ≤ pD_u a b h c e k u y_ := by
      rw [pD_u_pos_eq hy_pos hfy_le]
      have h3' : n2D_of a h c k * I_of a b h c e k * (1 - u) ≤ r * k * z * Ntrue_of a b h c e k / Dstar := by
        rw [h_n2DI]
        have hcoef : 0 ≤ c * k * z * Ntrue_of a b h c e k / Dstar :=
          (div_pos (mul_pos (mul_pos (mul_pos hc hk) hz) hNtrue) hDstar_pos).le
        have := mul_le_mul_of_nonneg_left h1u hcoef
        have heq : (c * k * z * Ntrue_of a b h c e k / Dstar) * (r / c) =
            r * k * z * Ntrue_of a b h c e k / Dstar := by field_simp [hc.ne', hDstar_pos.ne']
        linarith
      have hρ' := mul_le_mul_of_nonneg_right hk_le_cu hρ.le
      have hquad := mul_le_mul_of_nonneg_left hk_le_cu
        (mul_nonneg hmD.le (mul_pos hy_pos hu_pos).le)
      linarith only [h3', hρ', hquad]
    have hK_rho : K * rho_of a b h c e k = k * Ntrue_of a b h c e k - δ * f := by
      have hge : e = g * f := by
        dsimp only [f]; unfold f_of; rw [show 1 + c - k = g by dsimp only [g, r]; ring]
        exact (mul_div_cancel₀ _ hg.ne').symm
      have hK_eq : K * rho_of a b h c e k = (k * b + h * e) + K * f := by
        unfold rho_of; rw [mul_add, mul_div_cancel₀ _ hK.ne']
      rw [hK_eq]
      unfold Ntrue_of
      calc k * b + h * e + K * f
          = k * b + h * (g * f) + K * f := by rw [← hge]
        _ = k * (b + (a + (1 - h)) * f) - δ * f := by dsimp only [K, δ, g, r]; ring
    have hnum_pos : 0 < Dstar * (K * rho_of a b h c e k) - r * k * z * (K * Ntrue_of a b h c e k) := by
      have hH_eq : K * (rho_of a b h c e k - f) = H := by
        unfold rho_of; dsimp only [K, H, f]; rw [mul_sub, mul_add, mul_div_cancel₀ _ hK.ne']; ring
      have hid : Dstar * (K * rho_of a b h c e k) - r * k * z * (K * Ntrue_of a b h c e k) =
          δ * (k * g * K * rho_of a b h c e k + r * z * H) := by
        have hsub : k * Ntrue_of a b h c e k = K * rho_of a b h c e k + δ * f := by linarith [hK_rho]
        calc Dstar * (K * rho_of a b h c e k) - r * k * z * (K * Ntrue_of a b h c e k)
            = (k * g * δ + r * z * (K + δ)) * (K * rho_of a b h c e k) -
                r * z * K * (k * Ntrue_of a b h c e k) := by dsimp only [Dstar]; ring
          _ = (k * g * δ + r * z * (K + δ)) * (K * rho_of a b h c e k) -
                r * z * K * (K * rho_of a b h c e k + δ * f) := by rw [hsub]
          _ = δ * (k * g * K * rho_of a b h c e k + r * z * (K * (rho_of a b h c e k - f))) := by ring
          _ = δ * (k * g * K * rho_of a b h c e k + r * z * H) := by rw [hH_eq]
      rw [hid]
      exact mul_pos hδ (add_pos (mul_pos (mul_pos (mul_pos hk hg) hK) hρ) (mul_pos (mul_pos hr hz) hH))
    have hstrict : 0 < rho_of a b h c e k - r * k * z * Ntrue_of a b h c e k / Dstar := by
      rw [sub_pos, div_lt_iff₀ hDstar_pos]
      exact lt_of_mul_lt_mul_left (by linarith : K * (r * k * z * Ntrue_of a b h c e k) < K * (rho_of a b h c e k * Dstar)) hK.le
    linarith
  -- Step 2: keep u fixed and increase y from y_ to β
  have hkcu : 0 < k - c * u := by
    have : c * u < k := by rwa [lt_div_iff₀ hc, mul_comm] at hu_lt_kc
    linarith
  have hβ_ge : f ≤ β * u := hfy_le.trans (mul_le_mul_of_nonneg_right hy_le hu_pos.le)
  have hPD_β : pD_u a b h c e k u β ≤ pD_u a b h c e k u y_ := by
    rw [pD_u_pos_eq hβ_pos hβ_ge, pD_u_pos_eq hy_pos hfy_le]
    linarith only [mul_le_mul_of_nonneg_left hy_le (mul_pos hmD (mul_pos hu_pos hkcu)).le]
  have hPE_β : pE_u a b h c e k u β ≤ pE_u a b h c e k u y_ := by
    rw [pE_u_pos_eq hβ_pos hβ_ge, pE_u_pos_eq hy_pos hfy_le]
    have hinvN : Ntrue_of a b h c e k / β ≤ Ntrue_of a b h c e k / y_ :=
      div_le_div_of_nonneg_left hNtrue.le hy_pos hy_le
    linarith only [mul_le_mul_of_nonneg_left hy_le (mul_pos hmE (mul_pos hu_pos hkcu)).le,
      mul_le_mul_of_nonneg_left hinvN hl.le]
  have hu1_β : u ≤ (1 - j / β) / s := by
    have : j / β ≤ j / y_ := div_le_div_of_nonneg_left hj.le hy_pos hy_le
    exact le_trans hu1 (div_le_div_of_nonneg_right (by linarith) (by linarith))
  refine ⟨u, hβ_pos, hu0, ?_, hu1_β, hu_lt_kc, le_trans hPD_β hpD_u, le_trans hPE_β hpE_u⟩
  rw [div_le_iff₀ hβ_pos]; linarith

/-! ## Lemma 4: `EndpointConflict` & `WallECN` (`A188` §2–§3) -/

/-- Minimum of the convex quadratic `A u^2 + D1 u + D0` on `[L, U]` via its clipped vertex. -/
noncomputable def quadMin (A D1 D0 L U : ℝ) : ℝ :=
  let ustar := max L (min U (-D1 / (2 * A)))
  A * ustar ^ 2 + D1 * ustar + D0

/-- For `0 < A` and `u ∈ [L, U]`, `quadMin A D1 D0 L U ≤ A u^2 + D1 u + D0`. -/
lemma quadMin_le {A D1 D0 L U u : ℝ} (hA : 0 < A) (hL : L ≤ u) (hU : u ≤ U) :
    quadMin A D1 D0 L U ≤ A * u ^ 2 + D1 * u + D0 := by
  unfold quadMin
  dsimp only
  set v := -D1 / (2 * A)
  have hv : 2 * A * v = -D1 := by dsimp only [v]; field_simp [hA.ne']
  by_cases h1 : U < v
  · have hmin : min U v = U := min_eq_left h1.le
    rw [hmin, max_eq_right (le_trans hL hU)]
    have hdiff : A * u ^ 2 + D1 * u + D0 - (A * U ^ 2 + D1 * U + D0) =
        (U - u) * (-A * (u + U) - D1) := by ring
    have hpos : 0 ≤ -A * (u + U) - D1 := by
      have : u + U ≤ 2 * U := by linarith
      have : 2 * U < 2 * v := by linarith
      nlinarith
    linarith [mul_nonneg (sub_nonneg.2 hU) hpos]
  · push Not at h1
    rw [min_eq_right h1]
    by_cases h2 : v < L
    · rw [max_eq_left h2.le]
      have hdiff : A * u ^ 2 + D1 * u + D0 - (A * L ^ 2 + D1 * L + D0) =
          (u - L) * (A * (u + L) + D1) := by ring
      have hpos : 0 ≤ A * (u + L) + D1 := by
        have : 2 * L ≤ u + L := by linarith
        have : 2 * v < 2 * L := by linarith
        nlinarith
      linarith [mul_nonneg (sub_nonneg.2 hL) hpos]
    · push Not at h2
      rw [max_eq_right h2]
      have hdiff : A * u ^ 2 + D1 * u + D0 - (A * v ^ 2 + D1 * v + D0) =
          A * (u - v) ^ 2 := by
        have hD1 : D1 = -2 * A * v := by linarith
        rw [hD1]; ring
      linarith [mul_nonneg hA.le (sq_nonneg (u - v))]

/-- Negative-branch endpoint conflict predicate (`A188` (43)–(44)) at `y* = min(β, a*f/h)`. -/
def ECNeg (a b h c e k s t : ℝ) : Prop :=
  let f := f_of c e k
  let β := b / a + f
  let j := t - (s - 1) * f
  let ys := min β (a * f / h)
  let L0 := h / a
  let U0 := min ((1 - j / ys) / s) (f / ys)
  let ρ := rho_of a b h c e k
  let Ntrue := Ntrue_of a b h c e k
  let l := l_of a b h c e k
  let I := I_of a b h c e k
  let mD := mD_of a h c k
  let n2D := n2D_of a h c k
  let mE := mE_of a h c k
  let n2E := n2E_of a h c k
  let dD := c * ρ + mD * f * (c - 1) + n2D * I
  let eD := (1 - k) * ρ - mD * f * (k - f / ys) - n2D * I
  let dE := Ntrue - a * l + mE * f * (c - 1) + n2E * I
  let eE := l * (Ntrue / ys - (1 - h)) - mE * f * (k - f / ys) - n2E * I
  U0 < L0 ∨
  (0 ≤ dD ∧ 0 < dD * L0 + eD) ∨
  (dD ≤ 0 ∧ 0 < dD * U0 + eD) ∨
  (k < 1 ∧ (
    (0 ≤ dE ∧ 0 < dE * L0 + eE) ∨
    (dE ≤ 0 ∧ 0 < dE * U0 + eE) ∨
    (0 < dD ∧ dE < 0 ∧ 0 < dD * eE - dE * eD)))

/-- Positive-branch endpoint conflict predicate (`A188` §2, `k < 1`) at `y* = β`. -/
def ECPos (a b h c e k s t : ℝ) : Prop :=
  let f := f_of c e k
  let β := b / a + f
  let j := t - (s - 1) * f
  let L0 := max (h / a) (f / β)
  let U0 := (1 - j / β) / s
  let ρ := rho_of a b h c e k
  let Ntrue := Ntrue_of a b h c e k
  let l := l_of a b h c e k
  let I := I_of a b h c e k
  let mD := mD_of a h c k
  let n2D := n2D_of a h c k
  let mE := mE_of a h c k
  let n2E := n2E_of a h c k
  let AD := mD * c * β
  let D1D := c * ρ + n2D * I - mD * β * k
  let D0D := (1 - k) * ρ - n2D * I
  let AE := mE * c * β
  let D1E := Ntrue - a * l + n2E * I - mE * β * k
  let D0E := l * (Ntrue / β - (1 - h)) - n2E * I
  let A := c * β
  let q1D := D1D / mD; let q0D := D0D / mD
  let q1E := D1E / mE; let q0E := D0E / mE
  let d1 := q1D - q1E; let d0 := q0D - q0E
  U0 < L0 ∨
  0 < quadMin AD D1D D0D L0 U0 ∨
  0 < quadMin AE D1E D0E L0 U0 ∨
  (let sub := fun lo hi =>
      let mid := (lo + hi) / 2
      if 0 ≤ d1 * mid + d0 then 0 < quadMin A q1D q0D lo hi
      else 0 < quadMin A q1E q0E lo hi
   if d1 ≠ 0 ∧ L0 < -d0 / d1 ∧ -d0 / d1 < U0 then
     sub L0 (-d0 / d1) ∧ sub (-d0 / d1) U0
   else sub L0 U0)

/-- Combined shape-only endpoint conflict predicate (`A188` §3). -/
def EndpointCondition (a b h c e k s t : ℝ) : Prop :=
  ECNeg a b h c e k s t ∧ (k < 1 → ECPos a b h c e k s t)

/-- **Lemma 4a (`endpointConflictNeg`)**: `ECNeg` rules out any feasible `u` at `y* = min(β, a*f/h)`. -/
theorem endpointConflictNeg {a b h c e k s t u : ℝ}
    (hEC : ECNeg a b h c e k s t)
    (hu0 : h / a ≤ u)
    (hu1 : u ≤ (1 - (t - (s - 1) * f_of c e k) / min (b / a + f_of c e k) (a * f_of c e k / h)) / s)
    (huf : u ≤ f_of c e k / min (b / a + f_of c e k) (a * f_of c e k / h))
    (hys_pos : 0 < min (b / a + f_of c e k) (a * f_of c e k / h))
    (hPD : pD_u a b h c e k u (min (b / a + f_of c e k) (a * f_of c e k / h)) ≤ 0)
    (hPE : k < 1 → pE_u a b h c e k u (min (b / a + f_of c e k) (a * f_of c e k / h)) ≤ 0) :
    False := by
  unfold ECNeg at hEC; dsimp only at hEC
  set f := f_of c e k
  set ys := min (b / a + f) (a * f / h)
  have hysu : ys * u ≤ f := by rwa [le_div_iff₀ hys_pos, mul_comm] at huf
  have hU0 : u ≤ min ((1 - (t - (s - 1) * f) / ys) / s) (f / ys) := le_min hu1 huf
  rw [pD_u_neg_eq hysu] at hPD
  rcases hEC with h_emp | ⟨hd, hL⟩ | ⟨hd, hU⟩ | ⟨hk1, hE⟩
  · linarith
  · nlinarith
  · nlinarith
  · have hPE' := hPE hk1
    rw [pE_u_neg_eq hysu] at hPE'
    rcases hE with ⟨hd, hL⟩ | ⟨hd, hU⟩ | ⟨hdD, hdE, hmix⟩
    · nlinarith
    · nlinarith
    · nlinarith

/-- **Lemma 4b (`endpointConflictPos`)**: `ECPos` rules out any feasible `u` at `y* = β` (`k < 1`). -/
theorem endpointConflictPos {a b h c e k s t u : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hc : 0 < c) (he : 0 < e) (hk : 0 < k)
    (hhk : h < k) (h1 : h ≤ 1) (hk1 : k < 1)
    (hck : k < c) (hKh : h < k * a - h * c)
    (hW : 0 < c * (1 - h) - a * (1 - k))
    (hEC : ECPos a b h c e k s t)
    (hu0 : h / a ≤ u)
    (hfu : f_of c e k / (b / a + f_of c e k) ≤ u)
    (hu1 : u ≤ (1 - (t - (s - 1) * f_of c e k) / (b / a + f_of c e k)) / s)
    (hPD : pD_u a b h c e k u (b / a + f_of c e k) ≤ 0)
    (hPE : pE_u a b h c e k u (b / a + f_of c e k) ≤ 0) :
    False := by
  have hr : 0 < c - k := by linarith
  obtain ⟨hf, -, -, -, hmD, -, -, hposE⟩ := coeff_signs ha hb hh hc he hk hhk h1 hr hKh hW
  obtain ⟨-, hmE, -⟩ := hposE hk1
  set β := b / a + f_of c e k
  have hβ : 0 < β := add_pos (div_pos hb ha) hf
  have hβu : f_of c e k ≤ β * u := by rwa [div_le_iff₀ hβ, mul_comm] at hfu
  have hL0 : max (h / a) (f_of c e k / β) ≤ u := max_le hu0 hfu
  rw [pD_u_pos_eq hβ hβu] at hPD
  rw [pE_u_pos_eq hβ hβu] at hPE
  have hAD : 0 < mD_of a h c k * c * β := mul_pos (mul_pos hmD hc) hβ
  have hAE : 0 < mE_of a h c k * c * β := mul_pos (mul_pos hmE hc) hβ
  have hA : 0 < c * β := mul_pos hc hβ
  unfold ECPos at hEC; dsimp only at hEC
  rcases hEC with h_emp | hDmin | hEmin | hmix
  · linarith
  · linarith [quadMin_le hAD hL0 hu1 (D1 := c * rho_of a b h c e k + n2D_of a h c k * I_of a b h c e k - mD_of a h c k * β * k)
      (D0 := (1 - k) * rho_of a b h c e k - n2D_of a h c k * I_of a b h c e k)]
  · linarith [quadMin_le hAE hL0 hu1 (D1 := Ntrue_of a b h c e k - a * l_of a b h c e k + n2E_of a h c k * I_of a b h c e k - mE_of a h c k * β * k)
      (D0 := l_of a b h c e k * (Ntrue_of a b h c e k / β - (1 - h)) - n2E_of a h c k * I_of a b h c e k)]
  · set q1D := (c * rho_of a b h c e k + n2D_of a h c k * I_of a b h c e k - mD_of a h c k * β * k) / mD_of a h c k
    set q0D := ((1 - k) * rho_of a b h c e k - n2D_of a h c k * I_of a b h c e k) / mD_of a h c k
    set q1E := (Ntrue_of a b h c e k - a * l_of a b h c e k + n2E_of a h c k * I_of a b h c e k - mE_of a h c k * β * k) / mE_of a h c k
    set q0E := (l_of a b h c e k * (Ntrue_of a b h c e k / β - (1 - h)) - n2E_of a h c k * I_of a b h c e k) / mE_of a h c k
    have hqD_le : (c * β) * u ^ 2 + q1D * u + q0D ≤ 0 := by
      have : (mD_of a h c k) * ((c * β) * u ^ 2 + q1D * u + q0D) ≤ 0 := by
        have h1' : mD_of a h c k * q1D =
            c * rho_of a b h c e k + n2D_of a h c k * I_of a b h c e k - mD_of a h c k * β * k :=
          mul_div_cancel₀ _ hmD.ne'
        have h0' : mD_of a h c k * q0D =
            (1 - k) * rho_of a b h c e k - n2D_of a h c k * I_of a b h c e k :=
          mul_div_cancel₀ _ hmD.ne'
        calc mD_of a h c k * ((c * β) * u ^ 2 + q1D * u + q0D)
            = (mD_of a h c k * c * β) * u ^ 2 + (mD_of a h c k * q1D) * u + (mD_of a h c k * q0D) := by ring
          _ ≤ 0 := by rw [h1', h0']; exact hPD
      exact nonpos_of_mul_nonpos_right this hmD
    have hqE_le : (c * β) * u ^ 2 + q1E * u + q0E ≤ 0 := by
      have : (mE_of a h c k) * ((c * β) * u ^ 2 + q1E * u + q0E) ≤ 0 := by
        have h1' : mE_of a h c k * q1E =
            Ntrue_of a b h c e k - a * l_of a b h c e k + n2E_of a h c k * I_of a b h c e k - mE_of a h c k * β * k :=
          mul_div_cancel₀ _ hmE.ne'
        have h0' : mE_of a h c k * q0E =
            l_of a b h c e k * (Ntrue_of a b h c e k / β - (1 - h)) - n2E_of a h c k * I_of a b h c e k :=
          mul_div_cancel₀ _ hmE.ne'
        calc mE_of a h c k * ((c * β) * u ^ 2 + q1E * u + q0E)
            = (mE_of a h c k * c * β) * u ^ 2 + (mE_of a h c k * q1E) * u + (mE_of a h c k * q0E) := by ring
          _ ≤ 0 := by rw [h1', h0']; exact hPE
      exact nonpos_of_mul_nonpos_right this hmE
    have hsub_false : ∀ lo hi, lo ≤ u → u ≤ hi →
        (if 0 ≤ (q1D - q1E) * ((lo + hi) / 2) + (q0D - q0E) then
           0 < quadMin (c * β) q1D q0D lo hi
         else 0 < quadMin (c * β) q1E q0E lo hi) → False := by
      intro lo hi hlo hhi hif
      by_cases hs0 : 0 ≤ (q1D - q1E) * ((lo + hi) / 2) + (q0D - q0E)
      · rw [ite_eq_left hs0] at hif; linarith [quadMin_le hA hlo hhi (D1 := q1D) (D0 := q0D)]
      · rw [ite_eq_right hs0] at hif; linarith [quadMin_le hA hlo hhi (D1 := q1E) (D0 := q0E)]
    set d1 := q1D - q1E; set d0 := q0D - q0E
    by_cases hsp : d1 ≠ 0 ∧ max (h / a) (f_of c e k / β) < -d0 / d1 ∧ -d0 / d1 < (1 - (t - (s - 1) * f_of c e k) / β) / s
    · rw [ite_eq_left hsp] at hmix
      rcases le_or_gt u (-d0 / d1) with hle | hgt
      · exact hsub_false (max (h / a) (f_of c e k / β)) (-d0 / d1) hL0 hle hmix.1
      · exact hsub_false (-d0 / d1) ((1 - (t - (s - 1) * f_of c e k) / β) / s) hgt.le hu1 hmix.2
    · rw [ite_eq_right hsp] at hmix
      exact hsub_false (max (h / a) (f_of c e k / β)) ((1 - (t - (s - 1) * f_of c e k) / β) / s) hL0 hu1 hmix

/-- **`WallECN`**: the shape-only endpoint wall (`A188` §3, `HT488a`). -/
def WallECN (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
    ¬ EndpointCondition (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

/-- **`wallEC_of`**: proves `WallECN` from `Q61`/`Q58` antecedents + `CoreRows.coreRows_of` + `BranchK1`. -/
theorem wallEC_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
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
    WallECN N := by
  intro hs hq hJ htcse hm1ne hEC
  set a := -N.a0; set b := N.b0; set h := N.h0
  set c := -N.a2; set e := -N.b2; set k := N.h2
  set s := N.s; set t := N.t
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have LtN : Lt N a b h c e k s t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : h ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : h < k := Edge34.hk_of H h1 hq
  have hha : h < a := hA.ha (by linarith) hhk
  have hHM : k * b + h * e < a * e + b * c := by
    have := hMH hs.le (by linarith) hhk; linarith [mul_comm b k]
  have hordS : (1 - t) * (k * a - h * c) < s * ((k * b + h * e) - k + h) := by
    have := hOS hs.le hq hJ; linarith
  have hLpos : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by
    nlinarith [mul_pos H.hs (sub_pos.2 hhk)]
  have hck_le : k ≤ c := hCK hs hq
  have hg : 0 < 1 + c - k := by linarith
  have h4' : h * (1 + c) ≤ k * a := hH4 hs hq hJ
  have hu : 0 ≤ (1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k)) := hU hs hq hJ
  have hal : 0 < h * c + a * (1 - k) := by linarith
  have hJ' : a * (k - 1) - h * c < 0 := by linarith
  have hG : GuardT a b h c e k s t := ⟨hs, ht, hg, hhk, hha, hHM, hck_le, h4', hal, hu⟩
  have hF8 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)) := by
    have := Edge34.F8_aux H ht h1 hq; linarith
  have hCP : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 :=
    WallGN.CP_nonpos N hN hD.hOB LtN H hs hhk hha hHM hordS
  obtain ⟨hAC, -⟩ := Transport.rowsC N hN hD.ha2 hD.hb0 LtN H ht hg hLpos hF8
  have hUC : ⟪x 3 - x 6, x 5 - x 6⟫ < 0 :=
    WallGN.UC_neg N hN hD.hOB hD.hZ LtN H ht hg hLpos hF8 hCP hAC
  have hG_pos : 0 < t * (c - k) - (s - 1) * e :=
    WallGN.G_pos N LtN H ht hck_le hD.hOB.2.2 hUC hCP hAC
  have hhs : h * s ≤ a := (hGA hs.le (by linarith) hhk).has
  obtain ⟨-, -, -, -, -, hahs⟩ :=
    WallGN.wallGN_signs N hN hD.hOB hD.ha2 hD.hb0 LtN H hG hLpos hq hJ' hUC hhs
  have hck : k < c := by
    have hse : 0 < (s - 1) * e := mul_pos (sub_pos.2 hs) H.he
    have htck : 0 < t * (c - k) := by linarith [hG_pos, hse]
    have hck' : 0 < c - k := pos_of_mul_pos_right htck H.ht.le
    linarith
  have hKh : h < k * a - h * c := (hK2S hs hq hJ htcse hm1ne).1
  have hW : 0 < c * (1 - h) - a * (1 - k) := by linarith
  have hj : 0 < t - (s - 1) * f_of c e k := by
    unfold f_of
    rw [sub_pos, mul_div_assoc', div_lt_iff₀ hg]
    have : t * (1 + c - k) - (s - 1) * e = t + (t * (c - k) - (s - 1) * e) := by ring
    linarith [H.ht, hG_pos]
  have hcore := CoreRows.coreRows_of N hN hD ht hMH hA hGA hOS hCK hH4 hU hM hK2S hs hq hJ htcse hm1ne
  obtain ⟨hYT, hUY, -, hOAP, hAX_neg, hAX_pos, -, h18, hDQ, -, -, hv_le, hfar_lt, hfar_ge⟩ := hcore
  obtain ⟨x_, y_, hy_pos, hx_pos, -, hy_le, h36a, h36b, hnu_f, hPD, hPE⟩ :=
    projectRows N LtN H.ha H.hh H.hc H.he H.hk hs hhk h1 hha hahs hck hKh hW hj
      hYT hUY hOAP hAX_neg hAX_pos h18 hDQ hv_le hfar_lt hfar_ge
  by_cases hneg : x_ ≤ f_of c e k
  · obtain ⟨u, hys_pos, hu0, hu1, huf, hpD, hpE⟩ :=
      moveNegative H.ha H.hb H.hh H.hc H.he H.hk hs hhk h1 hck hKh hW hj
        hy_pos hx_pos hy_le h36a h36b hneg hPD hPE
    exact endpointConflictNeg hEC.1 hu0 hu1 huf hys_pos hpD hpE
  · push Not at hneg
    by_cases hk1 : k < 1
    · obtain ⟨u, -, hu0, hfu, hu1, -, hpD, hpE⟩ :=
        movePositive H.ha H.hb H.hh H.hc H.he H.hk hs hhk h1 hk1 hck hKh hW hj
          hy_pos hx_pos hy_le h36a h36b hneg.le hPD (hPE hk1)
      exact endpointConflictPos H.ha H.hb H.hh H.hc H.he H.hk hhk h1 hk1 hck hKh hW
        (hEC.2 hk1) hu0 hfu hu1 hpD hpE
    · have hk_ge : 1 ≤ k := not_lt.1 hk1
      have hnu_neg : ⟪x 4 - x 1, x 5 - x 1⟫ < 0 :=
        BranchK1.wallBranchK1_of N hN hD ht hMH hA hGA hOS hCK hH4 hU hM hK2S hSZS hs hq hJ htcse hm1ne hk_ge
      exact absurd (hnu_f hnu_neg.le) (not_le_of_gt hneg)

end Minimality.H29.EC
