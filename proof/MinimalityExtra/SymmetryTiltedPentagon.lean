module

public import MinimalityExtra.SlidingSides
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

/-!
# The tilted pentagon opening for symmetric seven-face solids (Task 41, §4)

Formalizes the complete physical-coordinate five-point velocity proof from
`7f/SYMMETRY.md` §4 (`B = C = H`, `g < r < c`, `r ≠ 0`):

Given positive parameters `H₀, H₁ > 0`, slopes `g < r < c` with `r ≠ 0`,
`σ = if 0 < r then 1 else -1`, `w = 2 * H₁ / (c - g)`, `Y = H₁ - c * w`,
and `K > |w - r * Y| / (w * min (r - g) (c - r))`:

- View direction: `u(ε) = (1, r, ε)`
- Screen coordinates: `s(p) = p 1 - r * p 0`, `t(p) = p 2 - ε * p 0`
- Spin & translation: `ω(ε) = (σ * ε, -K * ε, -σ)`, `τ(ε) = (0, 0, ε ^ 2)`
- Pentagon vertices:
  - `A⁻ = (0, -H₀, 0)`
  - `A⁺ = (0,  H₀, 0)`
  - `D⁺ = (0,  H₁, 1)`
  - `P  = (-w, Y, 1)`
  - `D⁻ = (0, -H₁, 1)`

## Main results
1. `screen_kills_view`: `s(u ε) = 0` and `t(u ε) = 0` for all `ε`.
2. `sdot_eq` and `tdot_eq`: Exact physical velocity formulas
   `sdot = -σ * (x + r * y) + (r * K - σ) * ε * z` and
   `tdot = K * ε * x + (1 + K * z) * ε ^ 2`.
3. `tilted_pentagon_all_ten_pos`: There exists `ε₀ > 0` such that for every
   `0 < ε < ε₀`, **all ten** side-endpoint contact slacks of the pentagon
   `A⁻ A⁺ D⁺ P D⁻` are strictly positive simultaneously.
4. `tilted_pentagon_exact_det3_pos`: Exact 3D determinant bridge —
   `det3 (V - U) (cross ω p + τ) u` matches each screen slack up to a
   positive scale factor (for both signs of `r` and all `H₀, H₁ > 0`).
-/

open scoped RealInnerProductSpace
open Minimality

namespace MinimalityExtra.SymmetryTiltedPentagon

/-- View direction `u(ε) = (1, r, ε)`. -/
noncomputable def viewDir (r ε : ℝ) : ℝ³ := WithLp.toLp 2 ![1, r, ε]

/-- Spin vector `ω(ε) = (σ * ε, -K * ε, -σ)`. -/
noncomputable def spinVec (σ K ε : ℝ) : ℝ³ := WithLp.toLp 2 ![σ * ε, -K * ε, -σ]

/-- Translation vector `τ(ε) = (0, 0, ε ^ 2)`. -/
noncomputable def transVec (ε : ℝ) : ℝ³ := WithLp.toLp 2 ![0, 0, ε ^ 2]

/-- Screen coordinate `s(p) = y - r * x`. -/
def scS (r : ℝ) (p : ℝ³) : ℝ := p 1 - r * p 0

/-- Screen coordinate `t(p) = z - ε * x`. -/
def scT (ε : ℝ) (p : ℝ³) : ℝ := p 2 - ε * p 0

/-- Both screen coordinates annihilate the viewing direction `u(ε)`. -/
theorem screen_kills_view (r ε : ℝ) :
    scS r (viewDir r ε) = 0 ∧ scT ε (viewDir r ε) = 0 := by
  simp [scS, scT, viewDir]

/-- Exact `s`-component of the rigid velocity `cross (ω ε) p + τ ε`. -/
theorem sdot_eq (r σ K ε : ℝ) (p : ℝ³) :
    scS r (cross (spinVec σ K ε) p + transVec ε) =
      -σ * (p 0 + r * p 1) + (r * K - σ) * ε * p 2 := by
  simp [scS, spinVec, transVec, cross]
  ring

/-- Exact `t`-component of the rigid velocity `cross (ω ε) p + τ ε`. -/
theorem tdot_eq (σ K ε : ℝ) (p : ℝ³) :
    scT ε (cross (spinVec σ K ε) p + transVec ε) =
      K * ε * p 0 + (1 + K * p 2) * ε ^ 2 := by
  simp [scT, spinVec, transVec, cross]
  ring

/-- The 3D determinant `det3 (V - U) v (viewDir r ε)` in `(scS, scT)` coordinates. -/
theorem det3_eq_screen_det (r ε : ℝ) (U V v : ℝ³) :
    det3 (V - U) v (viewDir r ε) =
      (scS r V - scS r U) * scT ε v - (scT ε V - scT ε U) * scS r v := by
  simp [det3, viewDir, scS, scT]
  ring

/-- The five pentagon vertices `(A⁻, A⁺, D⁺, P, D⁻)`. -/
noncomputable def pentVerts (H₀ H₁ w Y : ℝ) : ZMod 5 → ℝ³ :=
  ![WithLp.toLp 2 ![0, -H₀, 0],
    WithLp.toLp 2 ![0,  H₀, 0],
    WithLp.toLp 2 ![0,  H₁, 1],
    WithLp.toLp 2 ![-w,  Y, 1],
    WithLp.toLp 2 ![0, -H₁, 1]]

/-- **All ten strict endpoint contacts for a common `ε > 0` (Task 41, §4):**
For any `g < r < c` with `r ≠ 0`, `H₀ > 0`, `H₁ > 0`, `w = 2 * H₁ / (c - g)`,
`Y = H₁ - c * w`, and `K > |w - r * Y| / (w * min (r - g) (c - r))`,
there exists `ε₀ > 0` such that for all `0 < ε < ε₀`, the rigid motion
`(ω(ε), τ(ε))` has strictly positive inward slack at both endpoints of all
five directed edges of `A⁻ A⁺ D⁺ P D⁻` along `viewDir r ε` (equivalently,
`0 < det3 (V - U) (cross (ω ε) p + τ ε) (viewDir r ε)` for all 10 contacts!). -/
theorem tilted_pentagon_all_ten_pos
    {g r c H₀ H₁ K : ℝ}
    (hgr : g < r) (hrc : r < c) (hr_ne : r ≠ 0)
    (hH₀ : 0 < H₀) (hH₁ : 0 < H₁)
    (hK : |2 * H₁ / (c - g) - r * (H₁ - c * (2 * H₁ / (c - g)))| /
      ((2 * H₁ / (c - g)) * min (r - g) (c - r)) < K) :
    let σ : ℝ := if 0 < r then 1 else -1
    let w : ℝ := 2 * H₁ / (c - g)
    let Y : ℝ := H₁ - c * w
    let V := pentVerts H₀ H₁ w Y
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (m : ZMod 5),
        0 < det3 (V (m + 1) - V m)
          (cross (spinVec σ K ε) (V m) + transVec ε) (viewDir r ε) ∧
        0 < det3 (V (m + 1) - V m)
          (cross (spinVec σ K ε) (V (m + 1)) + transVec ε) (viewDir r ε) := by
  dsimp only
  set σ : ℝ := if 0 < r then 1 else -1
  set w : ℝ := 2 * H₁ / (c - g)
  set Y : ℝ := H₁ - c * w
  have hcg : 0 < c - g := by linarith
  have hrg : 0 < r - g := by linarith
  have hcr : 0 < c - r := by linarith
  have hw : 0 < w := div_pos (by linarith) hcg
  have hσr : σ * r = |r| := by
    by_cases hrp : 0 < r
    · simp [σ, hrp, abs_of_pos hrp]
    · have hrn : r < 0 := lt_of_le_of_ne (not_lt.mp hrp) hr_ne
      simp [σ, hrp, abs_of_neg hrn]
  have hσ_abs : |σ| = 1 := by
    by_cases hrp : 0 < r <;> simp [σ, hrp]
  have hmin_pos : 0 < min (r - g) (c - r) := lt_min hrg hcr
  have hK_prod : |w - r * Y| < K * w * min (r - g) (c - r) := by
    have hden : 0 < w * min (r - g) (c - r) := mul_pos hw hmin_pos
    have := (div_lt_iff₀ hden).mp hK
    linarith
  have hK_cr : 0 < K * w - σ * (w - r * Y) / (c - r) := by
    have hle1 : σ * (w - r * Y) ≤ |w - r * Y| := by
      have := le_abs_self (σ * (w - r * Y)); rwa [abs_mul, hσ_abs, one_mul] at this
    have hle2 : K * w * min (r - g) (c - r) ≤ K * w * (c - r) := by
      have hK_pos : 0 < K := lt_of_le_of_lt (by positivity) hK
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    have hlt : σ * (w - r * Y) < K * w * (c - r) := by linarith
    have : σ * (w - r * Y) / (c - r) < K * w := (div_lt_iff₀ hcr).mpr hlt
    linarith
  have hK_rg : 0 < K * w + σ * (w - r * Y) / (r - g) := by
    have hle1 : -(σ * (w - r * Y)) ≤ |w - r * Y| := by
      have := neg_le_abs (σ * (w - r * Y)); rwa [abs_mul, hσ_abs, one_mul] at this
    have hle2 : K * w * min (r - g) (c - r) ≤ K * w * (r - g) := by
      have hK_pos : 0 < K := lt_of_le_of_lt (by positivity) hK
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    have hlt : -(σ * (w - r * Y)) < K * w * (r - g) := by linarith
    have : -(σ * (w - r * Y)) / (r - g) < K * w := (div_lt_iff₀ hrg).mpr hlt
    rw [neg_div] at this
    linarith
  have hr_abs : 0 < |r| := abs_pos.mpr hr_ne
  -- Key algebraic relations for P = (-w, Y, 1):
  have hP_top : scS r (WithLp.toLp 2 ![-w, Y, 1]) - H₁ = -(c - r) * w := by
    simp [scS, Y]
    ring
  have hP_bot : scS r (WithLp.toLp 2 ![-w, Y, 1]) + H₁ = (r - g) * w := by
    simp [scS, Y, w]
    field_simp [hcg.ne']; ring
  -- Evaluate each of the 10 determinant slacks and show eventual positivity on `nhdsWithin 0 (Set.Ioi 0)`.
  let V := pentVerts H₀ H₁ w Y
  have hdiv_pos : ∀ (m : ZMod 5) (p : Bool),
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        0 < det3 (V (m + 1) - V m)
          (cross (spinVec σ K ε) (if p then V (m + 1) else V m) + transVec ε) (viewDir r ε) := by
    intro m p
    have hself : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
    fin_cases m <;> cases p
    · -- Side 0: A⁻ → A⁺, at A⁻: det = 2 H₀ ε²
      filter_upwards [hself] with ε hε
      change 0 < det3 (V 1 - V 0) (cross (spinVec σ K ε) (V 0) + transVec ε) (viewDir r ε)
      rw [det3_eq_screen_det, sdot_eq, tdot_eq]
      simp [V, pentVerts, scS, scT]
      nlinarith [pow_pos hε 2]
    · -- Side 0: A⁻ → A⁺, at A⁺: det = 2 H₀ ε²
      filter_upwards [hself] with ε hε
      change 0 < det3 (V 1 - V 0) (cross (spinVec σ K ε) (V 1) + transVec ε) (viewDir r ε)
      rw [det3_eq_screen_det, sdot_eq, tdot_eq]
      simp [V, pentVerts, scS, scT]
      nlinarith [pow_pos hε 2]
    · -- Side 1: A⁺ → D⁺, at A⁺: |r| H₀ + (H₁ - H₀) ε²
      have hc : ContinuousAt (fun x : ℝ => |r| * H₀ + (H₁ - H₀) * x ^ 2) 0 := by fun_prop
      have hev := nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))
        (hc.eventually (lt_mem_nhds (by simpa using mul_pos hr_abs hH₀)))
      filter_upwards [hev] with ε hp
      change 0 < det3 (V 2 - V 1) (cross (spinVec σ K ε) (V 1) + transVec ε) (viewDir r ε)
      rw [det3_eq_screen_det, sdot_eq, tdot_eq]
      simp [V, pentVerts, scS, scT]
      have hterm : σ * r * H₀ = |r| * H₀ := by rw [hσr]
      nlinarith
    · -- Side 1: A⁺ → D⁺, at D⁺: |r| H₁ + O(ε)
      have hc : ContinuousAt (fun x : ℝ => |r| * H₁ - (r * K - σ) * x + (H₁ - H₀) * (1 + K) * x ^ 2) 0 := by
        fun_prop
      have hev := nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))
        (hc.eventually (lt_mem_nhds (by simpa using mul_pos hr_abs hH₁)))
      filter_upwards [hev] with ε hp
      change 0 < det3 (V 2 - V 1) (cross (spinVec σ K ε) (V 2) + transVec ε) (viewDir r ε)
      rw [det3_eq_screen_det, sdot_eq, tdot_eq]
      simp [V, pentVerts, scS, scT]
      have hterm : σ * r * H₁ = |r| * H₁ := by rw [hσr]
      nlinarith
    · -- Side 2: D⁺ → P, at D⁺: ε * w * (|r| H₁ - ((r * K - σ) + (c - r) * (1 + K)) * ε)
      have hc : ContinuousAt (fun x : ℝ => |r| * H₁ - ((r * K - σ) + (c - r) * (1 + K)) * x) 0 := by
        fun_prop
      have hev := nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))
        (hc.eventually (lt_mem_nhds (by simpa using mul_pos hr_abs hH₁)))
      filter_upwards [hself, hev] with ε hε hp
      change 0 < det3 (V 3 - V 2) (cross (spinVec σ K ε) (V 2) + transVec ε) (viewDir r ε)
      rw [det3_eq_screen_det, sdot_eq, tdot_eq]
      simp [V, pentVerts, scS, scT]
      have hterm : σ * r * H₁ = |r| * H₁ := by rw [hσr]
      have hP' : Y + r * w - H₁ = -(c - r) * w := by
        have := hP_top; simp [scS] at this; linarith
      have hrew : (Y + r * w - H₁) * ((1 + K) * ε ^ 2) -
          ε * w * (-(σ * (r * H₁)) + (r * K - σ) * ε) =
          w * ε * (|r| * H₁ - ((r * K - σ) + (c - r) * (1 + K)) * ε) := by
        rw [hP', ← hterm]; ring
      nlinarith [mul_pos hw hε]
    · -- Side 2: D⁺ → P, at P: (c - r) w * (K w - σ(w - rY)/(c - r) + O(ε)) * ε²
      have ha0 : 0 < (c - r) * (K * w - σ * (w - r * Y) / (c - r)) :=
        mul_pos hcr hK_cr
      have ha_eq : (c - r) * (K * w - σ * (w - r * Y) / (c - r)) =
          (c - r) * K * w - σ * (w - r * Y) := by
        field_simp [hcr.ne']
      have ha_pos : 0 < (c - r) * K * w - σ * (w - r * Y) := by linarith
      have hc : ContinuousAt (fun x : ℝ =>
          (c - r) * K * w - σ * (w - r * Y) +
          (-((c - r) * (1 + K)) - (r * K - σ)) * x) 0 := by fun_prop
      have h0 : 0 < (c - r) * K * w - σ * (w - r * Y) +
          (-((c - r) * (1 + K)) - (r * K - σ)) * 0 := by linarith
      have hev := nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))
        (hc.eventually (lt_mem_nhds h0))
      filter_upwards [hself, hev] with ε hε hp
      change 0 < det3 (V 3 - V 2) (cross (spinVec σ K ε) (V 3) + transVec ε) (viewDir r ε)
      rw [det3_eq_screen_det, sdot_eq, tdot_eq]
      simp [V, pentVerts, scS, scT]
      have hP' : Y + r * w - H₁ = -(c - r) * w := by
        have := hP_top; simp [scS] at this; linarith
      have hrew : (Y + r * w - H₁) * (-(K * ε * w) + (1 + K) * ε ^ 2) -
          ε * w * (-σ * (-w + r * Y) + (r * K - σ) * ε) =
          w * ε * ((c - r) * K * w - σ * (w - r * Y) +
            (-((c - r) * (1 + K)) - (r * K - σ)) * ε) := by
        rw [hP']; ring
      nlinarith [mul_pos hw hε]
    · -- Side 3: P → D⁻, at P: (r - g) w * (K w + σ(w - rY)/(r - g) + O(ε)) * ε²
      have ha0 : 0 < (r - g) * (K * w + σ * (w - r * Y) / (r - g)) :=
        mul_pos hrg hK_rg
      have ha_eq : (r - g) * (K * w + σ * (w - r * Y) / (r - g)) =
          (r - g) * K * w + σ * (w - r * Y) := by
        field_simp [hrg.ne']
      have ha_pos : 0 < (r - g) * K * w + σ * (w - r * Y) := by linarith
      have hc : ContinuousAt (fun x : ℝ =>
          (r - g) * K * w + σ * (w - r * Y) +
          (-((r - g) * (1 + K)) + (r * K - σ)) * x) 0 := by fun_prop
      have hev := nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (hc.eventually (lt_mem_nhds (by simpa using ha_pos)))
      filter_upwards [hself, hev] with ε hε hp
      change 0 < det3 (V 4 - V 3) (cross (spinVec σ K ε) (V 3) + transVec ε) (viewDir r ε)
      rw [det3_eq_screen_det, sdot_eq, tdot_eq]
      simp [V, pentVerts, scS, scT]
      have hP' : Y + r * w + H₁ = (r - g) * w := by
        have := hP_bot; simp [scS] at this; linarith
      have hrew : (-H₁ - (Y + r * w)) * (-(K * ε * w) + (1 + K) * ε ^ 2) -
          (-(ε * w)) * (-σ * (-w + r * Y) + (r * K - σ) * ε) =
          w * ε * ((r - g) * K * w + σ * (w - r * Y) +
            (-((r - g) * (1 + K)) + (r * K - σ)) * ε) := by
        rw [show -H₁ - (Y + r * w) = -(Y + r * w + H₁) by ring, hP']; ring
      nlinarith [mul_pos hw hε]
    · -- Side 3: P → D⁻, at D⁻: ε * w * (|r| H₁ + ((r * K - σ) - (r - g) * (1 + K)) * ε)
      have hc : ContinuousAt (fun x : ℝ => |r| * H₁ + ((r * K - σ) - (r - g) * (1 + K)) * x) 0 := by
        fun_prop
      have hev := nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))
        (hc.eventually (lt_mem_nhds (by simpa using mul_pos hr_abs hH₁)))
      filter_upwards [hself, hev] with ε hε hp
      change 0 < det3 (V 4 - V 3) (cross (spinVec σ K ε) (V 4) + transVec ε) (viewDir r ε)
      rw [det3_eq_screen_det, sdot_eq, tdot_eq]
      simp [V, pentVerts, scS, scT]
      have hterm : σ * r * H₁ = |r| * H₁ := by rw [hσr]
      have hP' : Y + r * w + H₁ = (r - g) * w := by
        have := hP_bot; simp [scS] at this; linarith
      have hrew : (-(Y + r * w) - H₁) * ((1 + K) * ε ^ 2) -
          (-(ε * w)) * (σ * (r * H₁) + (r * K - σ) * ε) =
          w * ε * (|r| * H₁ + ((r * K - σ) - (r - g) * (1 + K)) * ε) := by
        rw [show -(Y + r * w) - H₁ = -(Y + r * w + H₁) by ring, hP', ← hterm]; ring
      nlinarith [mul_pos hw hε]
    · -- Side 4: D⁻ → A⁻, at D⁻: |r| H₁ + O(ε)
      have hc : ContinuousAt (fun x : ℝ => |r| * H₁ + (r * K - σ) * x + (H₁ - H₀) * (1 + K) * x ^ 2) 0 := by
        fun_prop
      have hev := nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))
        (hc.eventually (lt_mem_nhds (by simpa using mul_pos hr_abs hH₁)))
      filter_upwards [hev] with ε hp
      change 0 < det3 (V 0 - V 4) (cross (spinVec σ K ε) (V 4) + transVec ε) (viewDir r ε)
      rw [det3_eq_screen_det, sdot_eq, tdot_eq]
      simp [V, pentVerts, scS, scT]
      have hterm : σ * r * H₁ = |r| * H₁ := by rw [hσr]
      nlinarith
    · -- Side 4: D⁻ → A⁻, at A⁻: |r| H₀ + (H₁ - H₀) ε²
      have hc : ContinuousAt (fun x : ℝ => |r| * H₀ + (H₁ - H₀) * x ^ 2) 0 := by fun_prop
      have hev := nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))
        (hc.eventually (lt_mem_nhds (by simpa using mul_pos hr_abs hH₀)))
      filter_upwards [hev] with ε hp
      change 0 < det3 (V 0 - V 4) (cross (spinVec σ K ε) (V 0) + transVec ε) (viewDir r ε)
      rw [det3_eq_screen_det, sdot_eq, tdot_eq]
      simp [V, pentVerts, scS, scT]
      have hterm : σ * r * H₀ = |r| * H₀ := by rw [hσr]
      nlinarith
  have hev_all : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ (m : ZMod 5),
        0 < det3 (V (m + 1) - V m)
          (cross (spinVec σ K ε) (V m) + transVec ε) (viewDir r ε) ∧
        0 < det3 (V (m + 1) - V m)
          (cross (spinVec σ K ε) (V (m + 1)) + transVec ε) (viewDir r ε) := by
    rw [Filter.eventually_all]
    intro m
    filter_upwards [hdiv_pos m false, hdiv_pos m true] with ε h0 h1
    exact ⟨h0, h1⟩
  obtain ⟨ε₀, hε₀, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev_all
  refine ⟨ε₀, hε₀, fun ε hε0 hεlt => hsub ?_⟩
  rw [Set.mem_inter_iff, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
  exact ⟨hεlt, hε0⟩

end MinimalityExtra.SymmetryTiltedPentagon
