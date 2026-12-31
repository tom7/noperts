module

public import MinimalityExtra.SymmetryTiltedPentagon

@[expose] public section

/-!
# Round 1 (41A): Equal-width strip solid is locally Rupert

Discharges the `hcover` hypothesis of
`MinimalityExtra.SymmetryTiltedPentagon.tilted_pentagon_isLocallyRupert`
directly from the hull inequalities alone (`7f/PROOF-ROUNDS.md#round-1--finish-the-tilted-pentagon`):

```
0 ≤ z ≤ 1,   |x| ≤ a * z,   |y - c * x| ≤ H(z),   |y - g * x| ≤ H(z),
H(z) = H₀ + (H₁ - H₀) * z,   H₀, H₁ > 0,   g < c,   w = 2 * H₁ / (c - g) ≤ a.
```

Includes the top tie `w = a` and either sign of `m = H₁ - H₀`.
No enumeration of vertices is assumed.

## Main result
- `equalStripWidths_isLocallyRupert`: Quantifies over any finite `V : Finset ℝ³`
  whose convex hull is the exact equal-width strip solid above, and concludes
  `IsLocallyRupert V`.
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.SymmetryTiltedPentagon

namespace MinimalityExtra.SymmetryEqualWidth

/-- Affine width function `H(z) = H₀ + (H₁ - H₀) * z`. -/
def Hfun (H₀ H₁ z : ℝ) : ℝ := H₀ + (H₁ - H₀) * z

/-- Membership predicate for the equal-width strip solid. -/
def InStripSolid (a c g H₀ H₁ : ℝ) (p : ℝ³) : Prop :=
  0 ≤ p 2 ∧ p 2 ≤ 1 ∧
  |p 0| ≤ a * p 2 ∧
  |p 1 - c * p 0| ≤ Hfun H₀ H₁ (p 2) ∧
  |p 1 - g * p 0| ≤ Hfun H₀ H₁ (p 2)

/-- Choose a slope `r ∈ (g, c)` with `r ≠ 0`. -/
theorem exists_nonzero_between {g c : ℝ} (hgc : g < c) :
    ∃ r : ℝ, g < r ∧ r < c ∧ r ≠ 0 := by
  let mid := (g + c) / 2
  by_cases hm : mid ≠ 0
  · exact ⟨mid, by dsimp [mid]; linarith, by dsimp [mid]; linarith, hm⟩
  · push Not at hm
    refine ⟨(mid + c) / 2, by dsimp [mid] at *; linarith, by dsimp [mid] at *; linarith, ?_⟩
    intro h0; dsimp [mid] at *; linarith

/-- **Exact lower bound on `t = z - ε * x`:** `t ≥ (1 - ε * a) * z ≥ 0`. -/
theorem scT_ge_zero {a ε : ℝ} {p : ℝ³}
    (hε0 : 0 ≤ ε) (hεa : ε * a ≤ 1)
    (hz0 : 0 ≤ p 2) (hx : |p 0| ≤ a * p 2) :
    0 ≤ scT ε p := by
  simp only [scT]
  have hx' : p 0 ≤ a * p 2 := (abs_le.mp hx).2
  nlinarith

/-- **Exact strip bound on `s = y - r * x` in terms of `t = z - ε * x`:**
With `κ = min (r - g) (c - r)` and `m = H₁ - H₀`:
`|s(p)| ≤ H(z) - κ * |x| ≤ H(t) - (κ - ε * |m|) * |x|`. -/
theorem abs_scS_le_H_scT {g r c H₀ H₁ ε : ℝ} {p : ℝ³}
    (hε0 : 0 ≤ ε)
    (hc : |p 1 - c * p 0| ≤ Hfun H₀ H₁ (p 2))
    (hg : |p 1 - g * p 0| ≤ Hfun H₀ H₁ (p 2)) :
    |scS r p| ≤ Hfun H₀ H₁ (scT ε p) - (min (r - g) (c - r) - ε * |H₁ - H₀|) * |p 0| := by
  set κ := min (r - g) (c - r)
  set m := H₁ - H₀
  have h1 : |scS r p| ≤ Hfun H₀ H₁ (p 2) - κ * |p 0| := by
    rw [abs_le] at hc hg ⊢
    by_cases hx : 0 ≤ p 0
    · rw [abs_of_nonneg hx]
      have hk1 : κ ≤ r - g := min_le_left _ _
      have hk2 : κ ≤ c - r := min_le_right _ _
      simp only [scS]
      constructor <;> nlinarith
    · have hxn : p 0 ≤ 0 := le_of_not_ge hx
      rw [abs_of_nonpos hxn]
      have hk1 : κ ≤ r - g := min_le_left _ _
      have hk2 : κ ≤ c - r := min_le_right _ _
      simp only [scS]
      constructor <;> nlinarith
  have hHdiff : Hfun H₀ H₁ (p 2) - Hfun H₀ H₁ (scT ε p) = m * (ε * p 0) := by
    simp only [Hfun, scT, m]; ring
  have hbd : m * (ε * p 0) ≤ ε * |m| * |p 0| := by
    have h1' : m * (ε * p 0) ≤ |m * (ε * p 0)| := le_abs_self _
    have h2' : |m * (ε * p 0)| = ε * |m| * |p 0| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hε0]; ring
    linarith
  linarith

/-- **Cap inequalities valid at every `z ≤ 1` and for EITHER sign of `m = H₁ - H₀`:**
When `ε * |m| < min (r - g) (c - r)`:
- `(c - r) * (t - 1) ≤ ε * (H₁ - s)` (Side 2: `D⁺ → P`)
- `(r - g) * (t - 1) ≤ ε * (H₁ + s)` (Side 3: `P → D⁻`). -/
theorem cap_bounds_all_z {g r c H₀ H₁ ε : ℝ} {p : ℝ³}
    (hε0 : 0 ≤ ε)
    (hεm : ε * |H₁ - H₀| ≤ min (r - g) (c - r))
    (hz1 : p 2 ≤ 1)
    (hc : |p 1 - c * p 0| ≤ Hfun H₀ H₁ (p 2))
    (hg : |p 1 - g * p 0| ≤ Hfun H₀ H₁ (p 2)) :
    (c - r) * (scT ε p - 1) ≤ ε * (H₁ - scS r p) ∧
    (r - g) * (scT ε p - 1) ≤ ε * (H₁ + scS r p) := by
  have hm_lo : -|H₁ - H₀| ≤ H₁ - H₀ := neg_abs_le _
  have hm_hi : H₁ - H₀ ≤ |H₁ - H₀| := le_abs_self _
  have hcr_m : 0 ≤ (c - r) + ε * (H₁ - H₀) := by
    have : ε * |H₁ - H₀| ≤ c - r := hεm.trans (min_le_right _ _)
    nlinarith
  have hrg_m : 0 ≤ (r - g) + ε * (H₁ - H₀) := by
    have : ε * |H₁ - H₀| ≤ r - g := hεm.trans (min_le_left _ _)
    nlinarith
  rw [abs_le] at hc hg
  constructor
  · have hH : Hfun H₀ H₁ (p 2) = H₁ - (1 - p 2) * (H₁ - H₀) := by
      simp only [Hfun]; ring
    simp only [scS, scT]
    nlinarith
  · have hH : Hfun H₀ H₁ (p 2) = H₁ - (1 - p 2) * (H₁ - H₀) := by
      simp only [Hfun]; ring
    simp only [scS, scT]
    nlinarith

/-- **Every one of the five pentagon vertices lies in the strip solid.** -/
theorem pentVerts_mem_solid {a c g H₀ H₁ : ℝ}
    (hgc : g < c) (hH₀ : 0 < H₀) (hH₁ : 0 < H₁)
    (hw_le : 2 * H₁ / (c - g) ≤ a) (m : ZMod 5) :
    let w := 2 * H₁ / (c - g)
    let Y := H₁ - c * w
    InStripSolid a c g H₀ H₁ (pentVerts H₀ H₁ w Y m) := by
  dsimp only
  have hcg : 0 < c - g := by linarith
  have hw_pos : 0 < 2 * H₁ / (c - g) := div_pos (by linarith) hcg
  have hcgw : (c - g) * (2 * H₁ / (c - g)) = 2 * H₁ := by field_simp [hcg.ne']
  have ha_pos : 0 ≤ a := hw_pos.le.trans hw_le
  fin_cases m
  · -- A⁻ = (0, -H₀, 0)
    change InStripSolid a c g H₀ H₁ (WithLp.toLp 2 ![0, -H₀, 0])
    simp [InStripSolid, Hfun, abs_of_pos hH₀]
  · -- A⁺ = (0, H₀, 0)
    change InStripSolid a c g H₀ H₁ (WithLp.toLp 2 ![0, H₀, 0])
    simp [InStripSolid, Hfun, abs_of_pos hH₀]
  · -- D⁺ = (0, H₁, 1)
    change InStripSolid a c g H₀ H₁ (WithLp.toLp 2 ![0, H₁, 1])
    simp [InStripSolid, Hfun, abs_of_pos hH₁, ha_pos]
  · -- P = (-w, Y, 1)
    change InStripSolid a c g H₀ H₁ (WithLp.toLp 2 ![-(2 * H₁ / (c - g)), H₁ - c * (2 * H₁ / (c - g)), 1])
    refine ⟨by simp, by simp, ?_, ?_, ?_⟩
    · simp [abs_of_pos hw_pos, hw_le]
    · simp only [Hfun]
      have h1 : H₁ - c * (2 * H₁ / (c - g)) - c * -(2 * H₁ / (c - g)) = H₁ := by ring
      have : |H₁ - c * (2 * H₁ / (c - g)) - c * -(2 * H₁ / (c - g))| = H₁ := by
        rw [h1, abs_of_pos hH₁]
      change |H₁ - c * (2 * H₁ / (c - g)) - c * -(2 * H₁ / (c - g))| ≤ H₀ + (H₁ - H₀) * 1
      linarith
    · simp only [Hfun]
      have h2 : H₁ - c * (2 * H₁ / (c - g)) - g * -(2 * H₁ / (c - g)) = -H₁ := by linarith
      have : |H₁ - c * (2 * H₁ / (c - g)) - g * -(2 * H₁ / (c - g))| = H₁ := by
        rw [h2, abs_neg, abs_of_pos hH₁]
      change |H₁ - c * (2 * H₁ / (c - g)) - g * -(2 * H₁ / (c - g))| ≤ H₀ + (H₁ - H₀) * 1
      linarith
  · -- D⁻ = (0, -H₁, 1)
    change InStripSolid a c g H₀ H₁ (WithLp.toLp 2 ![0, -H₁, 1])
    simp [InStripSolid, Hfun, abs_of_pos hH₁, ha_pos]

/-- **Explicit barycentric shadow coverage of every point in the strip solid
by the tilted pentagon `pentVerts H₀ H₁ w Y` (Task 41A, Round 1).**
Handles both `0 ≤ t ≤ 1` (interpolation of `A±, D±`) and `t > 1`
(interpolation of `P, D⁺, D⁻` with `λ = (t - 1) / (ε * w) ∈ (0, 1]`,
avoiding any division by `1 - λ`). -/
theorem strip_solid_covered_by_pentagon {a g r c H₀ H₁ ε : ℝ} {p : ℝ³}
    (hgr : g < r) (hrc : r < c) (hH₀ : 0 < H₀) (hH₁ : 0 < H₁)
    (hε0 : 0 < ε) (hεa : ε * a < 1)
    (hεm : ε * |H₁ - H₀| < min (r - g) (c - r))
    (hp : InStripSolid a c g H₀ H₁ p) :
    let w := 2 * H₁ / (c - g)
    let Y := H₁ - c * w
    let pv := pentVerts H₀ H₁ w Y
    let W : Finset ℝ³ := Finset.univ.image pv
    ∃ shift : ℝ, p + shift • viewDir r ε ∈ convexHull ℝ (W : Set ℝ³) := by
  dsimp only
  set w := 2 * H₁ / (c - g)
  set Y := H₁ - c * w
  set pv := pentVerts H₀ H₁ w Y
  set W : Finset ℝ³ := Finset.univ.image pv
  set s := scS r p
  set t := scT ε p
  have hcg : 0 < c - g := by linarith
  have hrg : 0 < r - g := by linarith
  have hcr : 0 < c - r := by linarith
  have hw : 0 < w := div_pos (by linarith) hcg
  have hcgw : (c - g) * w = 2 * H₁ := by dsimp [w]; field_simp [hcg.ne']
  obtain ⟨hz0, hz1, hx_bd, hc_bd, hg_bd⟩ := hp
  have ht0 : 0 ≤ t := scT_ge_zero hε0.le hεa.le hz0 hx_bd
  have hs_H : |s| ≤ Hfun H₀ H₁ t := by
    have := abs_scS_le_H_scT (r := r) hε0.le hc_bd hg_bd
    have hnn : 0 ≤ (min (r - g) (c - r) - ε * |H₁ - H₀|) * |p 0| :=
      mul_nonneg (by linarith) (abs_nonneg _)
    linarith
  have hmem_W : ∀ m : ZMod 5, pv m ∈ convexHull ℝ (W : Set ℝ³) := fun m =>
    subset_convexHull ℝ _ (Finset.mem_image_of_mem pv (Finset.mem_univ m))
  by_cases ht1 : t ≤ 1
  · -- Case 0 ≤ t ≤ 1: point (0, s, t) lies in conv{A⁻, A⁺, D⁺, D⁻}.
    have hHt_pos : 0 < Hfun H₀ H₁ t := by
      have : Hfun H₀ H₁ t = (1 - t) * H₀ + t * H₁ := by simp [Hfun]; ring
      rw [this]
      rcases eq_or_lt_of_le ht0 with ht_z | htp
      · rw [← ht_z]; simpa using hH₀
      · nlinarith
    set α : ℝ := (1 + s / Hfun H₀ H₁ t) / 2
    have hα0 : 0 ≤ α := by
      have := (abs_le.mp hs_H).1
      have : -1 ≤ s / Hfun H₀ H₁ t := (le_div_iff₀ hHt_pos).mpr (by linarith)
      dsimp [α]; linarith
    have hα1 : 0 ≤ 1 - α := by
      have := (abs_le.mp hs_H).2
      have : s / Hfun H₀ H₁ t ≤ 1 := (div_le_iff₀ hHt_pos).mpr (by linarith)
      dsimp [α]; linarith
    set w0 := (1 - t) * (1 - α)
    set w1 := (1 - t) * α
    set w2 := t * α
    set w4 := t * (1 - α)
    have hcomb : w0 • pv 0 + w1 • pv 1 + w2 • pv 2 + w4 • pv 4 = p + (-p 0) • viewDir r ε := by
      ext i
      have hα_s : (2 * α - 1) * Hfun H₀ H₁ t = s := by
        dsimp [α]; field_simp [hHt_pos.ne']; ring
      fin_cases i
      · simp [pv, pentVerts, viewDir, w0, w1, w2, w4]
      · change w0 * (-H₀) + w1 * H₀ + w2 * H₁ + w4 * (-H₁) = p 1 + (-p 0) * r
        have hlhs : w0 * (-H₀) + w1 * H₀ + w2 * H₁ + w4 * (-H₁) =
            (2 * α - 1) * Hfun H₀ H₁ t := by
          simp [w0, w1, w2, w4, Hfun]; ring
        rw [hlhs, hα_s]; simp [s, scS]; ring
      · change w0 * 0 + w1 * 0 + w2 * 1 + w4 * 1 = p 2 + (-p 0) * ε
        have : w0 * 0 + w1 * 0 + w2 * 1 + w4 * 1 = t := by simp [w0, w1, w2, w4]; ring
        rw [this]; simp [t, scT]; ring
    refine ⟨-p 0, ?_⟩
    rw [← hcomb]
    have h01 : (1 - α) • pv 0 + α • pv 1 ∈ convexHull ℝ (W : Set ℝ³) :=
      convex_convexHull ℝ _ (hmem_W 0) (hmem_W 1) hα1 hα0 (by ring)
    have h24 : α • pv 2 + (1 - α) • pv 4 ∈ convexHull ℝ (W : Set ℝ³) :=
      convex_convexHull ℝ _ (hmem_W 2) (hmem_W 4) hα0 hα1 (by ring)
    have hfinal := convex_convexHull ℝ _ h01 h24 (by linarith : 0 ≤ 1 - t) ht0 (by ring)
    have hrew : (1 - t) • ((1 - α) • pv 0 + α • pv 1) + t • (α • pv 2 + (1 - α) • pv 4) =
        w0 • pv 0 + w1 • pv 1 + w2 • pv 2 + w4 • pv 4 := by
      simp only [w0, w1, w2, w4, smul_add, smul_smul]; abel
    rwa [hrew] at hfinal
  · -- Case t > 1: barycentric lift in conv{P, D⁺, D⁻} with λ = (t - 1)/(ε * w) ∈ (0, 1].
    have ht_gt : 1 < t := lt_of_not_ge ht1
    obtain ⟨hcap2, hcap3⟩ := cap_bounds_all_z hε0.le hεm.le hz1 hc_bd hg_bd
    set lam := (t - 1) / (ε * w)
    set S := Y + r * w
    have hεw_pos : 0 < ε * w := mul_pos hε0 hw
    have hlam0 : 0 < lam := div_pos (by linarith) hεw_pos
    have hS_top : S - H₁ = -(c - r) * w := by dsimp [S, Y]; ring
    have hS_bot : S + H₁ = (r - g) * w := by dsimp [S, Y]; linarith
    have hup : s ≤ lam * S + (1 - lam) * H₁ := by
      have h1 : (c - r) * (lam * (ε * w)) ≤ ε * (H₁ - s) := by
        rw [show lam * (ε * w) = t - 1 by dsimp [lam]; field_simp [hεw_pos.ne']]; exact hcap2
      have h2 : lam * ((c - r) * w) ≤ H₁ - s := by nlinarith
      linarith
    have hlo : lam * S - (1 - lam) * H₁ ≤ s := by
      have h1 : (r - g) * (lam * (ε * w)) ≤ ε * (H₁ + s) := by
        rw [show lam * (ε * w) = t - 1 by dsimp [lam]; field_simp [hεw_pos.ne']]; exact hcap3
      have h2 : lam * ((r - g) * w) ≤ H₁ + s := by nlinarith
      rw [← hS_bot] at h2
      linarith
    have hlam1 : lam ≤ 1 := by
      have hsum_ineq : lam * ((c - g) * w) ≤ 2 * H₁ := by nlinarith
      rw [hcgw] at hsum_ineq
      nlinarith
    set wp := ((1 - lam) + (s - lam * S) / H₁) / 2
    set wm := ((1 - lam) - (s - lam * S) / H₁) / 2
    have hwp0 : 0 ≤ wp := by
      have : -(1 - lam) * H₁ ≤ s - lam * S := by linarith
      have : -(1 - lam) ≤ (s - lam * S) / H₁ := (le_div_iff₀ hH₁).mpr this
      dsimp [wp]; linarith
    have hwm0 : 0 ≤ wm := by
      have : s - lam * S ≤ (1 - lam) * H₁ := by linarith
      have : (s - lam * S) / H₁ ≤ 1 - lam := (div_le_iff₀ hH₁).mpr this
      dsimp [wm]; linarith
    have hsum1 : lam + wp + wm = 1 := by dsimp [wp, wm]; ring
    have hcomb : lam • pv 3 + wp • pv 2 + wm • pv 4 = p + (-lam * w - p 0) • viewDir r ε := by
      ext i
      fin_cases i
      · change lam * (-w) + wp * 0 + wm * 0 = p 0 + (-lam * w - p 0) * 1
        ring
      · change lam * Y + wp * H₁ + wm * (-H₁) = p 1 + (-lam * w - p 0) * r
        have hdiff : (wp - wm) * H₁ = s - lam * S := by
          dsimp [wp, wm]; field_simp [hH₁.ne']; ring
        simp only [s, scS, S] at hdiff
        linarith
      · change lam * 1 + wp * 1 + wm * 1 = p 2 + (-lam * w - p 0) * ε
        have hlam_eq : lam * (ε * w) = t - 1 := by
          dsimp [lam]; field_simp [hεw_pos.ne']
        simp only [t, scT] at hlam_eq
        linarith
    refine ⟨-lam * w - p 0, ?_⟩
    rw [← hcomb]
    have h3 : pv 3 ∈ convexHull ℝ (W : Set ℝ³) := hmem_W 3
    have h2 : pv 2 ∈ convexHull ℝ (W : Set ℝ³) := hmem_W 2
    have h4 : pv 4 ∈ convexHull ℝ (W : Set ℝ³) := hmem_W 4
    by_cases hpos : 0 < wp + wm
    · have hseg : (wp / (wp + wm)) • pv 2 + (wm / (wp + wm)) • pv 4 ∈
          convexHull ℝ (W : Set ℝ³) :=
        convex_convexHull ℝ _ h2 h4
          (div_nonneg hwp0 hpos.le) (div_nonneg hwm0 hpos.le)
          (by field_simp [hpos.ne'])
      have hlam_rem : lam + (wp + wm) = 1 := by linarith
      have hfin := convex_convexHull ℝ _ h3 hseg hlam0.le hpos.le hlam_rem
      have hrew : (wp + wm) • ((wp / (wp + wm)) • pv 2 + (wm / (wp + wm)) • pv 4) =
          wp • pv 2 + wm • pv 4 := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']
      rw [hrew, ← add_assoc] at hfin
      exact hfin
    · have hzero : wp + wm = 0 := le_antisymm (not_lt.mp hpos) (by linarith)
      have hwpz : wp = 0 := by linarith
      have hwmz : wm = 0 := by linarith
      have hlam_eq1 : lam = 1 := by linarith
      rw [hlam_eq1, hwpz, hwmz, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      exact h3

/-- **Main theorem of Round 1 (41A):**
Every finite `V : Finset ℝ³` whose convex hull is the equal-width strip solid
`0 ≤ z ≤ 1, |x| ≤ a z, |y - c x| ≤ H(z), |y - g x| ≤ H(z)`
(with `H₀, H₁ > 0`, `g < c`, `w = 2 * H₁ / (c - g) ≤ a`, including `w = a`
and either sign of `m = H₁ - H₀`) is **locally Rupert** (`IsLocallyRupert V`). -/
theorem equalStripWidths_isLocallyRupert
    {V : Finset ℝ³} {a g c H₀ H₁ : ℝ}
    (hgc : g < c) (hH₀ : 0 < H₀) (hH₁ : 0 < H₁)
    (hw_le : 2 * H₁ / (c - g) ≤ a)
    (hsub : ∀ v ∈ V, InStripSolid a c g H₀ H₁ v)
    (hfull : ∀ p : ℝ³, InStripSolid a c g H₀ H₁ p → p ∈ convexHull ℝ (V : Set ℝ³)) :
    IsLocallyRupert V := by
  obtain ⟨r, hgr, hrc, hr_ne⟩ := exists_nonzero_between hgc
  set w : ℝ := 2 * H₁ / (c - g)
  set Y : ℝ := H₁ - c * w
  set K : ℝ := |w - r * Y| / (w * min (r - g) (c - r)) + 1
  have hK : |w - r * Y| / (w * min (r - g) (c - r)) < K := by dsimp [K]; linarith
  have hcg : 0 < c - g := by linarith
  have hw : 0 < w := div_pos (by linarith) hcg
  have hmin_pos : 0 < min (r - g) (c - r) := lt_min (by linarith) (by linarith)
  have ha_pos : 0 < a := lt_of_lt_of_le hw hw_le
  -- Choose ε₁ > 0 with ε₁ * a < 1 and ε₁ * |H₁ - H₀| < min (r - g) (c - r).
  set ε₁ : ℝ := min (1 / (2 * a)) (min (r - g) (c - r) / (2 * (|H₁ - H₀| + 1)))
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by positivity)
  refine tilted_pentagon_isLocallyRupert hgr hrc hr_ne hH₀ hH₁ hK ?_
  refine Metric.mem_nhdsWithin_iff.mpr ⟨ε₁, hε₁_pos, fun ε ⟨hball, hε0⟩ => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0] at hball
  have hεa : ε * a < 1 := by
    have h1 : ε < 1 / (2 * a) := lt_of_lt_of_le hball (min_le_left _ _)
    have := (lt_div_iff₀ (by linarith : 0 < 2 * a)).mp h1
    nlinarith
  have hεm : ε * |H₁ - H₀| < min (r - g) (c - r) := by
    have h1 : ε < min (r - g) (c - r) / (2 * (|H₁ - H₀| + 1)) :=
      lt_of_lt_of_le hball (min_le_right _ _)
    have := (lt_div_iff₀ (by positivity : 0 < 2 * (|H₁ - H₀| + 1))).mp h1
    nlinarith [abs_nonneg (H₁ - H₀)]
  dsimp only
  set pv := pentVerts H₀ H₁ w Y
  set W : Finset ℝ³ := Finset.univ.image pv
  refine ⟨?_, ?_, ?_⟩
  · -- (1) W ⊆ convexHull V
    intro x hx
    simp only [W, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨m, rfl⟩ := hx
    exact hfull _ (pentVerts_mem_solid hgc hH₀ hH₁ hw_le m)
  · -- (2) Shadow coverage of every v ∈ V
    intro v hv
    exact strip_solid_covered_by_pentagon hgr hrc hH₀ hH₁ hε0 hεa hεm (hsub v hv)
  · -- (3) Strictness of all five pentagon sides
    intro m q hq hq0 hq1
    simp only [W, Finset.mem_image, Finset.mem_univ, true_and] at hq
    obtain ⟨j, rfl⟩ := hq
    have hne0 : j ≠ m := fun h => hq0 (congrArg pv h)
    have hne1 : j ≠ m + 1 := fun h => hq1 (congrArg pv h)
    have hS_top : Y + r * w - H₁ = -(c - r) * w := by dsimp [Y]; ring
    have h2H : (c - g) * w = 2 * H₁ := mul_div_cancel₀ _ (ne_of_gt hcg)
    have hS_bot : Y + r * w + H₁ = (r - g) * w := by dsimp [Y]; linarith
    have hcr : 0 < c - r := by linarith
    have hrg : 0 < r - g := by linarith
    have hdet_pos : 0 < det3 (pv (m + 1) - pv m) (pv j - pv m) (viewDir r ε) := by
      have hposε : 0 < ε := hε0
      have hε_top : 0 < (c - r) + ε * (H₁ - H₀) := by
        have h1 : ε * |H₁ - H₀| < c - r := lt_of_lt_of_le hεm (min_le_right _ _)
        have h2 : -(ε * |H₁ - H₀|) ≤ ε * (H₁ - H₀) := by
          have := neg_abs_le (H₁ - H₀); nlinarith
        linarith
      have hε_bot : 0 < (r - g) + ε * (H₁ - H₀) := by
        have h1 : ε * |H₁ - H₀| < r - g := lt_of_lt_of_le hεm (min_le_left _ _)
        have h2 : -(ε * |H₁ - H₀|) ≤ ε * (H₁ - H₀) := by
          have := neg_abs_le (H₁ - H₀); nlinarith
        linarith
      have hshow : ∀ a b k : ZMod 5,
          det3 (pv b - pv a) (pv k - pv a) (viewDir r ε) =
          (scS r (pv b) - scS r (pv a)) * (scT ε (pv k) - scT ε (pv a)) -
          (scT ε (pv b) - scT ε (pv a)) * (scS r (pv k) - scS r (pv a)) := by
        intro a b k
        rw [det3_eq_screen_det]
        simp [scS, scT]
        ring
      have h0 : scS r (pv 0) = -H₀ ∧ scT ε (pv 0) = 0 := by simp [pv, pentVerts, scS, scT]
      have h1 : scS r (pv 1) =  H₀ ∧ scT ε (pv 1) = 0 := by simp [pv, pentVerts, scS, scT]
      have h2 : scS r (pv 2) =  H₁ ∧ scT ε (pv 2) = 1 := by simp [pv, pentVerts, scS, scT]
      have h3 : scS r (pv 3) = Y + r * w ∧ scT ε (pv 3) = 1 + ε * w := by simp [pv, pentVerts, scS, scT]
      have h4 : scS r (pv 4) = -H₁ ∧ scT ε (pv 4) = 1 := by simp [pv, pentVerts, scS, scT]
      have hs := fun (a b k : ZMod 5) => hshow a b k
      rw [hs]
      fin_cases m <;> fin_cases j
      · exact (hne0 rfl).elim
      · exact (hne1 rfl).elim
      · change 0 < (scS r (pv 1) - scS r (pv 0)) * (scT ε (pv 2) - scT ε (pv 0)) - (scT ε (pv 1) - scT ε (pv 0)) * (scS r (pv 2) - scS r (pv 0)); rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]; linarith
      · change 0 < (scS r (pv 1) - scS r (pv 0)) * (scT ε (pv 3) - scT ε (pv 0)) - (scT ε (pv 1) - scT ε (pv 0)) * (scS r (pv 3) - scS r (pv 0)); rw [h0.1, h0.2, h1.1, h1.2, h3.1, h3.2]; nlinarith [mul_pos hH₀ (mul_pos hw hposε)]
      · change 0 < (scS r (pv 1) - scS r (pv 0)) * (scT ε (pv 4) - scT ε (pv 0)) - (scT ε (pv 1) - scT ε (pv 0)) * (scS r (pv 4) - scS r (pv 0)); rw [h0.1, h0.2, h1.1, h1.2, h4.1, h4.2]; linarith
      · change 0 < (scS r (pv 2) - scS r (pv 1)) * (scT ε (pv 0) - scT ε (pv 1)) - (scT ε (pv 2) - scT ε (pv 1)) * (scS r (pv 0) - scS r (pv 1)); rw [h1.1, h1.2, h2.1, h2.2, h0.1, h0.2]; linarith
      · exact (hne0 rfl).elim
      · exact (hne1 rfl).elim
      · change 0 < (scS r (pv 2) - scS r (pv 1)) * (scT ε (pv 3) - scT ε (pv 1)) - (scT ε (pv 2) - scT ε (pv 1)) * (scS r (pv 3) - scS r (pv 1)); rw [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]; rw [show (H₁ - H₀) * (1 + ε * w - 0) - (1 - 0) * (Y + r * w - H₀) = w * ((c - r) + ε * (H₁ - H₀)) by linarith [hS_top]]; exact mul_pos hw hε_top
      · change 0 < (scS r (pv 2) - scS r (pv 1)) * (scT ε (pv 4) - scT ε (pv 1)) - (scT ε (pv 2) - scT ε (pv 1)) * (scS r (pv 4) - scS r (pv 1)); rw [h1.1, h1.2, h2.1, h2.2, h4.1, h4.2]; linarith
      · change 0 < (scS r (pv 3) - scS r (pv 2)) * (scT ε (pv 0) - scT ε (pv 2)) - (scT ε (pv 3) - scT ε (pv 2)) * (scS r (pv 0) - scS r (pv 2)); rw [h2.1, h2.2, h3.1, h3.2, h0.1, h0.2]; rw [show (Y + r * w - H₁) * (0 - 1) - (1 + ε * w - 1) * (-H₀ - H₁) = w * ((c - r) + ε * (H₁ + H₀)) by linarith [hS_top]]; exact mul_pos hw (by nlinarith)
      · change 0 < (scS r (pv 3) - scS r (pv 2)) * (scT ε (pv 1) - scT ε (pv 2)) - (scT ε (pv 3) - scT ε (pv 2)) * (scS r (pv 1) - scS r (pv 2)); rw [h2.1, h2.2, h3.1, h3.2, h1.1, h1.2]; rw [show (Y + r * w - H₁) * (0 - 1) - (1 + ε * w - 1) * (H₀ - H₁) = w * ((c - r) + ε * (H₁ - H₀)) by linarith [hS_top]]; exact mul_pos hw hε_top
      · exact (hne0 rfl).elim
      · exact (hne1 rfl).elim
      · change 0 < (scS r (pv 3) - scS r (pv 2)) * (scT ε (pv 4) - scT ε (pv 2)) - (scT ε (pv 3) - scT ε (pv 2)) * (scS r (pv 4) - scS r (pv 2)); rw [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]; nlinarith [mul_pos hH₁ (mul_pos hposε hw)]
      · change 0 < (scS r (pv 4) - scS r (pv 3)) * (scT ε (pv 0) - scT ε (pv 3)) - (scT ε (pv 4) - scT ε (pv 3)) * (scS r (pv 0) - scS r (pv 3)); rw [h3.1, h3.2, h4.1, h4.2, h0.1, h0.2]; rw [show (-H₁ - (Y + r * w)) * (0 - (1 + ε * w)) - (1 - (1 + ε * w)) * (-H₀ - (Y + r * w)) = w * ((r - g) + ε * (H₁ - H₀)) by linarith [hS_bot]]; exact mul_pos hw hε_bot
      · change 0 < (scS r (pv 4) - scS r (pv 3)) * (scT ε (pv 1) - scT ε (pv 3)) - (scT ε (pv 4) - scT ε (pv 3)) * (scS r (pv 1) - scS r (pv 3)); rw [h3.1, h3.2, h4.1, h4.2, h1.1, h1.2]; rw [show (-H₁ - (Y + r * w)) * (0 - (1 + ε * w)) - (1 - (1 + ε * w)) * (H₀ - (Y + r * w)) = w * ((r - g) + ε * (H₁ + H₀)) by linarith [hS_bot]]; exact mul_pos hw (by nlinarith)
      · change 0 < (scS r (pv 4) - scS r (pv 3)) * (scT ε (pv 2) - scT ε (pv 3)) - (scT ε (pv 4) - scT ε (pv 3)) * (scS r (pv 2) - scS r (pv 3)); rw [h3.1, h3.2, h4.1, h4.2, h2.1, h2.2]; nlinarith [mul_pos hH₁ (mul_pos hposε hw)]
      · exact (hne0 rfl).elim
      · exact (hne1 rfl).elim
      · exact (hne1 rfl).elim
      · change 0 < (scS r (pv 0) - scS r (pv 4)) * (scT ε (pv 1) - scT ε (pv 4)) - (scT ε (pv 0) - scT ε (pv 4)) * (scS r (pv 1) - scS r (pv 4)); rw [h4.1, h4.2, h0.1, h0.2, h1.1, h1.2]; linarith
      · change 0 < (scS r (pv 0) - scS r (pv 4)) * (scT ε (pv 2) - scT ε (pv 4)) - (scT ε (pv 0) - scT ε (pv 4)) * (scS r (pv 2) - scS r (pv 4)); rw [h4.1, h4.2, h0.1, h0.2, h2.1, h2.2]; linarith
      · change 0 < (scS r (pv 0) - scS r (pv 4)) * (scT ε (pv 3) - scT ε (pv 4)) - (scT ε (pv 0) - scT ε (pv 4)) * (scS r (pv 3) - scS r (pv 4)); rw [h4.1, h4.2, h0.1, h0.2, h3.1, h3.2]; rw [show (-H₀ - -H₁) * (1 + ε * w - 1) - (0 - 1) * (Y + r * w - -H₁) = w * ((r - g) + ε * (H₁ - H₀)) by linarith [hS_bot]]; exact mul_pos hw hε_bot
      · exact (hne0 rfl).elim
    exact hdet_pos

end MinimalityExtra.SymmetryEqualWidth
