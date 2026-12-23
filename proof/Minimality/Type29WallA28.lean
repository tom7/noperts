module

public import Minimality.Type29WallA64
public import Minimality.Type29WallNeedle
public import Minimality.Type29WallAK
public import Minimality.Type29P3WallAK

/-!
# Type 29: Finite cutoff `a < 28` (`WallA28N`, Astra `A194` §1, `HT498a RETARGET`)

Lowers the finite cutoff from `a < 64` (`WallA64`) to **`a < 28`** on BOTH sides
of `k = 1`, with NO fitted box and NO hypothesis on `R`, using the fixed tilt
`λ₀ = 1 + ε` and the additional row `A.Cc ≥ 0` (`CoreRowsN` conj. 7).

Split into committed steps:
1. Scalar gap proofs (`a28_gap_smallR`, `a28_gap_lt`, `a28_gap_ge`) using exact
   degree-4 Bernstein identities (zero derivatives, zero `ConvexOn`), plus the
   scalar rate lemmas (`a28_scale`, `a28_rate_lt`, `a28_rate_ge`,
   `a28_excursion_lt`, `a28_excursion_ge`).
2. `WallA28N` / `wallA28_of` reusing `WallA64.a64_basic` and
   `WallNeedle.boxApplies_of_needle_gram`.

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

namespace Minimality.H29.WallA28

/-! ## Step 1: Gap lemmas via exact degree-4 Bernstein certificates (`A194` §1e) -/

/-- Helper: if `(l² + b) * L² - b ≥ 0` and `0 ≤ L` and `0 < b`, then `√(b / (l² + b)) ≤ L`. -/
private lemma sqrt_div_le_of_quad {l b L : ℝ} (hb : 0 < b) (hL : 0 ≤ L)
    (hq : 0 ≤ (l ^ 2 + b) * L ^ 2 - b) :
    √(b / (l ^ 2 + b)) ≤ L := by
  have hd : 0 < l ^ 2 + b := by linarith only [sq_nonneg l, hb]
  have hle : b / (l ^ 2 + b) ≤ L ^ 2 := by rw [div_le_iff₀ hd]; linarith only [hq]
  exact Real.sqrt_le_iff.mpr ⟨hL, hle⟩

/-- Helper: Bernstein lower bound `c0 (1-t)^4 + c1 4 t (1-t)^3 + c2 6 t^2 (1-t)^2 + c3 4 t^3 (1-t) + c4 t^4 ≥ 0`. -/
private lemma bern4_nn {t c0 c1 c2 c3 c4 : ℝ}
    (ht0 : 0 ≤ t) (ht1 : 0 ≤ 1 - t)
    (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (h4 : 0 ≤ c4) :
    0 ≤ c0 * (1 - t) ^ 4 + c1 * (4 * t * (1 - t) ^ 3) + c2 * (6 * t ^ 2 * (1 - t) ^ 2) +
        c3 * (4 * t ^ 3 * (1 - t)) + c4 * t ^ 4 := by
  positivity

/-- Tangent-line upper bound on `√(1 - l / 3.274)` for `2.8 ≤ l ≤ 3.274`. -/
lemma sqrt_bound_a28_hi {l : ℝ} (hl1 : (28 : ℝ) / 10 ≤ l) (hl2 : l ≤ (3274 : ℝ) / 1000) :
    √(1 - l / ((3274 : ℝ) / 1000)) ≤ (381 : ℝ) / 1000 - (40 : ℝ) / 100 * (l - (28 : ℝ) / 10) := by
  set rhs := (381 : ℝ) / 1000 - (40 : ℝ) / 100 * (l - (28 : ℝ) / 10)
  by_cases hr : 0 ≤ rhs
  · refine Real.sqrt_le_iff.mpr ⟨hr, ?_⟩
    dsimp only [rhs]; linarith only [sq_nonneg (l - (28 : ℝ) / 10), hl1, hl2]
  · -- Note: rhs becomes negative only when l > 3.7525, impossible since l ≤ 3.274!
    exfalso; dsimp only [rhs] at hr; linarith only [hl2, hr]

/-- **`a28_gap_smallR`** (`A194` §1e): when `R < 1.12`, `W/√p + μ E₀/(ρ√p) < 1`. -/
lemma a28_gap_smallR {l : ℝ} (hl : l ≤ (112 : ℝ) / 100) :
    (1038 : ℝ) / 1000 * √(1 - 1 / ((113 : ℝ) / 100)) +
      (112 : ℝ) / 100 * ((194 : ℝ) / 1000) * ((1038 : ℝ) / 1000 * l + (201 : ℝ) / 1000) < 1 := by
  have hs : √(1 - 1 / ((113 : ℝ) / 100)) ≤ (35 : ℝ) / 100 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith only [hs, hl]

/-- **`a28_gap_lt`** (`A194` §1e, `k < 1`): strict gap on `0.945 ≤ l ≤ 3.274` with `K = 1`. -/
theorem a28_gap_lt {l : ℝ} (hl1 : (945 : ℝ) / 1000 ≤ l) (hl2 : l ≤ (3274 : ℝ) / 1000) :
    (l ≤ (12 : ℝ) / 10 →
      √(((1341 : ℝ) / 1000) / (l ^ 2 + (1341 : ℝ) / 1000)) +
        (194 : ℝ) / 1000 * (l + (201 : ℝ) / 1000) < 1) ∧
    ((12 : ℝ) / 10 ≤ l → l ≤ (28 : ℝ) / 10 →
      √(((1495 : ℝ) / 1000) / (l ^ 2 + (1495 : ℝ) / 1000)) +
        (194 : ℝ) / 1000 * (l + (201 : ℝ) / 1000) < 1) ∧
    ((28 : ℝ) / 10 ≤ l →
      √(1 - l / ((3274 : ℝ) / 1000)) +
        (194 : ℝ) / 1000 * (l + (201 : ℝ) / 1000) < 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hhi
    set t := (l - (945 : ℝ) / 1000) / ((255 : ℝ) / 1000)
    have ht0 : 0 ≤ t := div_nonneg (by linarith only [hl1]) (by norm_num)
    have ht1 : 0 ≤ 1 - t := by dsimp only [t]; rw [sub_nonneg, div_le_one (by norm_num)]; linarith only [hhi]
    set L := (1074 : ℝ) / 1000 - (315 : ℝ) / 1000 * l
    have hL_nn : 0 ≤ L := by dsimp only [L]; linarith only [hhi]
    have hq : 0 ≤ (l ^ 2 + (1341 : ℝ) / 1000) * L ^ 2 - (1341 : ℝ) / 1000 := by
      have hid : (l ^ 2 + (1341 : ℝ) / 1000) * L ^ 2 - (1341 : ℝ) / 1000 =
          ((345812261049 : ℝ) / 64000000000000) * (1 - t) ^ 4 +
          ((26764086843 : ℝ) / 3200000000000) * (4 * t * (1 - t) ^ 3) +
          ((32768917623 : ℝ) / 3200000000000) * (6 * t ^ 2 * (1 - t) ^ 2) +
          ((97828191 : ℝ) / 10000000000) * (4 * t ^ 3 * (1 - t)) +
          ((12033 : ℝ) / 1953125) * t ^ 4 := by
        dsimp only [t, L]; ring
      exact hid ▸ bern4_nn ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsq := sqrt_div_le_of_quad (by norm_num) hL_nn hq
    dsimp only [L] at hsq; linarith only [hsq, hl1, hhi]
  · intro hlo hhi
    set t := (l - (12 : ℝ) / 10) / ((16 : ℝ) / 10)
    have ht0 : 0 ≤ t := div_nonneg (by linarith only [hlo]) (by norm_num)
    have ht1 : 0 ≤ 1 - t := by dsimp only [t]; rw [sub_nonneg, div_le_one (by norm_num)]; linarith only [hhi]
    set L := (955 : ℝ) / 1000 - (195 : ℝ) / 1000 * l
    have hL_nn : 0 ≤ L := by dsimp only [L]; linarith only [hhi]
    have hq : 0 ≤ (l ^ 2 + (1495 : ℝ) / 1000) * L ^ 2 - (1495 : ℝ) / 1000 := by
      have hid : (l ^ 2 + (1495 : ℝ) / 1000) * L ^ 2 - (1495 : ℝ) / 1000 =
          ((6146667 : ℝ) / 200000000) * (1 - t) ^ 4 +
          ((39932727 : ℝ) / 200000000) * (4 * t * (1 - t) ^ 3) +
          ((42008597 : ℝ) / 120000000) * (6 * t ^ 2 * (1 - t) ^ 2) +
          ((57493807 : ℝ) / 200000000) * (4 * t ^ 3 * (1 - t)) +
          ((13313627 : ℝ) / 200000000) * t ^ 4 := by
        dsimp only [t, L]; ring
      exact hid ▸ bern4_nn ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsq := sqrt_div_le_of_quad (by norm_num) hL_nn hq
    dsimp only [L] at hsq; linarith only [hsq, hlo, hhi]
  · intro hlo
    have hsb := sqrt_bound_a28_hi hlo hl2
    linarith only [hsb, hlo]

/-- **`a28_gap_ge`** (`A194` §1e, `k ≥ 1`): strict gap on `0.945 ≤ l ≤ 3.274` with `K = 1.038`. -/
theorem a28_gap_ge {l : ℝ} (hl1 : (945 : ℝ) / 1000 ≤ l) (hl2 : l ≤ (3274 : ℝ) / 1000) :
    (l ≤ (12 : ℝ) / 10 →
      (1038 : ℝ) / 1000 * √(((1095 : ℝ) / 1000) / (l ^ 2 + (1095 : ℝ) / 1000)) +
        (194 : ℝ) / 1000 * ((1038 : ℝ) / 1000 * l + (160 : ℝ) / 1000) < 1) ∧
    ((12 : ℝ) / 10 ≤ l → l ≤ (28 : ℝ) / 10 →
      (1038 : ℝ) / 1000 * √(((1115 : ℝ) / 1000) / (l ^ 2 + (1115 : ℝ) / 1000)) +
        (194 : ℝ) / 1000 * ((1038 : ℝ) / 1000 * l + (160 : ℝ) / 1000) < 1) ∧
    ((28 : ℝ) / 10 ≤ l →
      (1038 : ℝ) / 1000 * √(1 - l / ((3274 : ℝ) / 1000)) +
        (194 : ℝ) / 1000 * ((1038 : ℝ) / 1000 * l + (160 : ℝ) / 1000) < 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hhi
    set t := (l - (945 : ℝ) / 1000) / ((255 : ℝ) / 1000)
    have ht0 : 0 ≤ t := div_nonneg (by linarith only [hl1]) (by norm_num)
    have ht1 : 0 ≤ 1 - t := by dsimp only [t]; rw [sub_nonneg, div_le_one (by norm_num)]; linarith only [hhi]
    set L := (1060 : ℝ) / 1000 - (333 : ℝ) / 1000 * l
    have hL_nn : 0 ≤ L := by dsimp only [L]; linarith only [hhi]
    have hq : 0 ≤ (l ^ 2 + (1095 : ℝ) / 1000) * L ^ 2 - (1095 : ℝ) / 1000 := by
      have hid : (l ^ 2 + (1095 : ℝ) / 1000) * L ^ 2 - (1095 : ℝ) / 1000 =
          ((14938963872849 : ℝ) / 1600000000000000) * (1 - t) ^ 4 +
          ((1068600486447 : ℝ) / 80000000000000) * (4 * t * (1 - t) ^ 3) +
          ((249922778361 : ℝ) / 16000000000000) * (6 * t ^ 2 * (1 - t) ^ 2) +
          ((597438891 : ℝ) / 40000000000) * (4 * t ^ 3 * (1 - t)) +
          ((13231107 : ℝ) / 1250000000) * t ^ 4 := by
        dsimp only [t, L]; ring
      exact hid ▸ bern4_nn ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsq := sqrt_div_le_of_quad (by norm_num) hL_nn hq
    dsimp only [L] at hsq; linarith only [hsq, hl1, hhi]
  · intro hlo hhi
    set t := (l - (12 : ℝ) / 10) / ((16 : ℝ) / 10)
    have ht0 : 0 ≤ t := div_nonneg (by linarith only [hlo]) (by norm_num)
    have ht1 : 0 ≤ 1 - t := by dsimp only [t]; rw [sub_nonneg, div_le_one (by norm_num)]; linarith only [hhi]
    set L := (900 : ℝ) / 1000 - (192 : ℝ) / 1000 * l
    have hL_nn : 0 ≤ L := by dsimp only [L]; linarith only [hhi]
    have hq : 0 ≤ (l ^ 2 + (1115 : ℝ) / 1000) * L ^ 2 - (1115 : ℝ) / 1000 := by
      have hid : (l ^ 2 + (1115 : ℝ) / 1000) * L ^ 2 - (1115 : ℝ) / 1000 =
          ((9553259 : ℝ) / 312500000) * (1 - t) ^ 4 +
          ((61942763 : ℝ) / 312500000) * (4 * t * (1 - t) ^ 3) +
          ((104392043 : ℝ) / 312500000) * (6 * t ^ 2 * (1 - t) ^ 2) +
          ((82932203 : ℝ) / 312500000) * (4 * t ^ 3 * (1 - t)) +
          ((19091819 : ℝ) / 312500000) * t ^ 4 := by
        dsimp only [t, L]; ring
      exact hid ▸ bern4_nn ht0 ht1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hsq := sqrt_div_le_of_quad (by norm_num) hL_nn hq
    dsimp only [L] at hsq; linarith only [hsq, hlo, hhi]
  · intro hlo
    have hsb := sqrt_bound_a28_hi hlo hl2
    linarith only [hsb, hlo]

/-! ## Step 2: Scalar scale, rate, and excursion lemmas (`A194` §1b–§1c) -/

/-- **`a28_scale`** (`A194` §1b `(11)–(13)`): for `28 ≤ a`, forces
    `ε < 0.079`, `r - h < 1.12`, `r < 2.12`, `δ < 0.089`, `D > 0.893 w`,
    `z - v > 0.835`, `z - v ≥ (a - 1 - ε) w`, and `(a - 1 - ε)(1 - δ) ≥ (24.5 / 28) a`. -/
theorem a28_scale {a b h c e k s t nu v w x_ D : ℝ}
    (ha28 : 28 ≤ a) (hb : 0 < b) (hh : 0 < h) (hh1 : h ≤ 1)
    (hs1 : 1 < s)
    (hδ_nn : 0 ≤ 1 - b - (a - h) / (s - 1) * (e / ((1 + c - k) / (s - 1))))
    (hE_pos : 0 < e / ((1 + c - k) / (s - 1)))
    (hE_lt1 : e / ((1 + c - k) / (s - 1)) < 1)
    (hw_def : w = v - nu) (hx_def : x_ = (s - 1) * nu + e / ((1 + c - k) / (s - 1)))
    (hUY_raw : s * nu + t ≤ v)
    (hE01 : (1 - t) * a ≤ s * (b + h))
    (hw_pos : 0 < w) (hw_ub : w ≤ 1 / a) (hv_ub : v ≤ b / a)
    (hx_le_w : x_ ≤ w)
    (hD_lb_ex : (1 - v) * w / (1 + 1 / (s - 1)) ≤ D)
    (hYT : w ≤ (a - h) / (s - 1) / h * x_)
    (hδ_ub : 1 - b - (a - h) / (s - 1) * (e / ((1 + c - k) / (s - 1))) ≤
      1 / (s - 1) * ((a - h) / (s - 1) - h))
    (hz_le1 : 1 - (1 - b - (a - h) / (s - 1) * (e / ((1 + c - k) / (s - 1)))) -
      (a - h) / (s - 1) * x_ + h * w ≤ 1)
    (hR1 : 1 < (a - h) / (s - 1) / h) :
    let ε := 1 / (s - 1); let g := 1 + c - k; let u := g * ε
    let r := (a - h) * ε; let E := e / u
    let δ := 1 - b - r * E; let z := 1 - δ - r * x_ + h * w
    r - h ≤ (1 + ε) * z / (1 - v) ∧
    ε < (79 : ℝ) / 1000 ∧
    r - h < (112 : ℝ) / 100 ∧
    r < (212 : ℝ) / 100 ∧
    δ < (89 : ℝ) / 1000 ∧
    (893 : ℝ) / 1000 * w < D ∧
    (83 : ℝ) / 100 < z - v ∧
    (a - 1 - ε) * w ≤ z - v ∧
    (245 : ℝ) / 280 * a ≤ (a - 1 - ε) * (1 - δ) ∧
    v ≤ 1 / a ∧
    w ≤ 1 / a ∧
    b ≤ 1 ∧
    z ≤ 1 - δ := by
  set ε := 1 / (s - 1); set g := 1 + c - k; set u := g * ε
  set r := (a - h) * ε; set E := e / u
  set δ := 1 - b - r * E; set z := 1 - δ - r * x_ + h * w
  have ha_pos : 0 < a := by linarith only [ha28]
  have hs_pos : 0 < s := by linarith only [hs1]
  have hs1_pos : 0 < s - 1 := by linarith only [hs1]
  have hε_pos : 0 < ε := div_pos one_pos hs1_pos
  have hr_eq : (a - h) / (s - 1) = r := by dsimp only [r, ε]; ring
  have hu_eq : g / (s - 1) = u := by dsimp only [u, ε]; ring
  have hE_eq : e / ((1 + c - k) / (s - 1)) = E := by
    show e / (g / (s - 1)) = e / u; rw [hu_eq]
  have hδ_eq : 1 - b - (a - h) / (s - 1) * (e / ((1 + c - k) / (s - 1))) = δ := by
    dsimp only [δ]; rw [hr_eq, hE_eq]
  have hδ_nn' : 0 ≤ δ := hδ_eq ▸ hδ_nn
  have hE_pos' : 0 < E := hE_eq ▸ hE_pos
  have hE_lt1' : E < 1 := hE_eq ▸ hE_lt1
  have hδ_ub' : δ ≤ ε * (r - h) := by rw [← hδ_eq, ← hr_eq]; exact hδ_ub
  have hz_le1' : z ≤ 1 := by dsimp only [z]; rw [← hδ_eq, ← hr_eq]; exact hz_le1
  have hR_eq : (a - h) / (s - 1) / h = r / h := by rw [hr_eq]
  have hR1' : 1 < r / h := hR_eq ▸ hR1
  have hr_pos : 0 < r := by
    have : h < r := (one_lt_div hh).mp hR1'; linarith only [hh, this]
  have hb_le1 : b ≤ 1 := by nlinarith only [hδ_nn', hr_pos, hE_pos']
  have hv_ub_a : v ≤ 1 / a := le_trans hv_ub (div_le_div_of_nonneg_right hb_le1 ha_pos.le)
  have hv_28 : v ≤ (1 : ℝ) / 28 := le_trans hv_ub_a (one_div_le_one_div_of_le (by norm_num) ha28)
  have hw_28 : w ≤ (1 : ℝ) / 28 := le_trans hw_ub (one_div_le_one_div_of_le (by norm_num) ha28)
  have h1mv_pos : 0 < 1 - v := by linarith only [hv_28]
  have hx_def' : x_ = (s - 1) * nu + E := by rwa [hE_eq] at hx_def
  have hz_eq : z = b - a * nu + h * v := by
    have hrx : r * x_ = (a - h) * nu + r * E := by
      dsimp only [r, ε]; rw [hx_def']; field_simp [hs1_pos.ne']
    dsimp only [z, δ]; rw [hw_def]; linarith only [hrx]
  have hz_le_1d : z ≤ 1 - δ := by
    have h1 : h * w - r * x_ ≤ 0 := by
      have hYT' : w ≤ r / h * x_ := by rwa [hR_eq] at hYT
      have : r = h * (r / h) := by field_simp [hh.ne']
      rw [this]; nlinarith only [hYT', hh]
    dsimp only [z]; linarith only [h1]
  have hE01' : a * (1 - v) ≤ s * (z + h * (1 - v)) := by
    have h1 : a * (1 - v) ≤ a * (1 - t) - s * a * nu := by nlinarith only [hUY_raw, ha_pos]
    have h2 : a * (1 - t) ≤ s * (b + h) := by linarith only [hE01]
    have h3 : s * (b + h - a * nu) = s * (z + h * (1 - v)) := by rw [hz_eq]; ring
    linarith only [h1, h2, h3]
  have hr_h : r - h ≤ (1 + ε) * z / (1 - v) := by
    rw [le_div_iff₀ h1mv_pos]
    have h1 : r - h = (a - s * h) / (s - 1) := by dsimp only [r, ε]; field_simp [hs1_pos.ne']; ring
    have h2 : 1 + ε = s / (s - 1) := by dsimp only [ε]; field_simp [hs1_pos.ne']; ring
    rw [h1, h2]
    have h3 : (a - s * h) * (1 - v) ≤ s * z := by linarith only [hE01']
    calc (a - s * h) / (s - 1) * (1 - v)
        = ((a - s * h) * (1 - v)) / (s - 1) := by ring
      _ ≤ (s * z) / (s - 1) := div_le_div_of_nonneg_right h3 hs1_pos.le
      _ = s / (s - 1) * z := by ring
  have hs_lb : 28 * ((27 : ℝ) / 28) ≤ s * (1 + (27 : ℝ) / 28) := by
    have hz_1 : z + h * (1 - v) ≤ 1 + (1 - v) := by nlinarith only [hz_le1', hh1, h1mv_pos]
    have h2 : s * (z + h * (1 - v)) ≤ s * (1 + (1 - v)) := mul_le_mul_of_nonneg_left hz_1 hs_pos.le
    have h3 : 28 * (1 - v) ≤ s * (1 + (1 - v)) := by
      have := mul_le_mul_of_nonneg_right ha28 h1mv_pos.le; linarith only [hE01', h2, this]
    have : (27 : ℝ) / 28 ≤ 1 - v := by linarith only [hv_28]
    nlinarith only [h3, this, hs_pos]
  have hε_lt : ε < (79 : ℝ) / 1000 := by
    dsimp only [ε]; rw [div_lt_div_iff₀ hs1_pos (by norm_num : (0 : ℝ) < 1000)]
    linarith only [hs_lb]
  have hrh_lt : r - h < (112 : ℝ) / 100 := by
    have h1 : (1 + ε) * z / (1 - v) < (112 : ℝ) / 100 := by
      rw [div_lt_iff₀ h1mv_pos]
      have hzε : (1 + ε) * z ≤ 1 + ε := by nlinarith only [hz_le1', hε_pos]
      linarith only [hzε, hε_lt, hv_28]
    linarith only [hr_h, h1]
  have hr_lt : r < (212 : ℝ) / 100 := by linarith only [hrh_lt, hh1]
  have hδ_lt : δ < (89 : ℝ) / 1000 := by
    have : 0 < r - h := by have : h < r := (one_lt_div hh).mp hR1'; linarith only [this]
    nlinarith only [hδ_ub', hrh_lt, hε_lt, hε_pos, this]
  have hD_lb : (893 : ℝ) / 1000 * w < D := by
    have h1 : (893 : ℝ) / 1000 < (1 - v) / (1 + ε) := by
      rw [lt_div_iff₀ (by linarith only [hε_pos])]
      linarith only [hv_28, hε_lt]
    have h2 : (1 - v) / (1 + ε) * w = (1 - v) * w / (1 + ε) := by ring
    exact lt_of_lt_of_le (by linarith only [mul_lt_mul_of_pos_right h1 hw_pos, h2]) hD_lb_ex
  have hv_le_1εw : v ≤ (1 + ε) * w := by
    have hnu_eq : nu = ε * (x_ - E) := by dsimp only [ε]; rw [hx_def']; field_simp [hs1_pos.ne']; ring
    have hv_eq : v = w + ε * (x_ - E) := by rw [hw_def, hnu_eq]; ring
    rw [hv_eq]; nlinarith only [hε_pos, hE_pos', hx_le_w]
  have hzv_gt : (83 : ℝ) / 100 < z - v := by
    have h1 : z - v ≥ 1 - δ - (r - h + 1 + ε) * w := by
      have : r * x_ ≤ r * w := mul_le_mul_of_nonneg_left hx_le_w hr_pos.le
      dsimp only [z]; linarith only [this, hv_le_1εw]
    have h2 : (r - h + 1 + ε) * w ≤ ((112 : ℝ) / 100 + 1 + (79 : ℝ) / 1000) * ((1 : ℝ) / 28) := by
      have : 0 < r - h := by have : h < r := (one_lt_div hh).mp hR1'; linarith only [this]
      nlinarith only [hrh_lt, hε_lt, hw_28, hw_pos, this]
    linarith only [h1, h2, hδ_lt]
  have hz_ge_aw : a * w ≤ z := by
    have h1 : z = b - (a - h) * v + a * w := by
      have hrx : r * x_ = (a - h) * nu + r * E := by
        dsimp only [r, ε]; rw [hx_def']; field_simp [hs1_pos.ne']
      dsimp only [z, δ]; rw [hw_def]; linarith only [hrx]
    have h2 : 0 ≤ b - (a - h) * v := by
      have : (a - h) * v ≤ (a - h) * (b / a) := mul_le_mul_of_nonneg_left hv_ub (by
        have : 0 < a - h := pos_of_mul_pos_left hr_pos hε_pos.le; linarith)
      have heq : b - (a - h) * (b / a) = h * (b / a) := by field_simp [ha_pos.ne']; ring
      have : 0 < h * (b / a) := mul_pos hh (div_pos hb ha_pos)
      linarith only [‹(a - h) * v ≤ (a - h) * (b / a)›, heq, this]
    linarith only [h1, h2]
  have hzv_ge_aw : (a - 1 - ε) * w ≤ z - v := by linarith only [hz_ge_aw, hv_le_1εw]
  have hdenom : (245 : ℝ) / 280 * a ≤ (a - 1 - ε) * (1 - δ) := by
    have h1 : (1 - (1 + ε) / a) ≥ 1 - ((1 + (79 : ℝ) / 1000) / 28) := by
      have : (1 + ε) / a ≤ (1 + (79 : ℝ) / 1000) / 28 := by
        rw [div_le_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 28)]
        linarith only [ha28, hε_lt, hε_pos]
      linarith only [this]
    have h2 : (1 - (1 + ε) / a) * (1 - δ) * a = (a - 1 - ε) * (1 - δ) := by field_simp [ha_pos.ne']; ring
    rw [← h2]
    have h3 : (245 : ℝ) / 280 ≤ (1 - (1 + ε) / a) * (1 - δ) := by
      nlinarith only [h1, hδ_lt, hδ_nn']
    exact mul_le_mul_of_nonneg_right h3 ha_pos.le
  exact ⟨hr_h, hε_lt, hrh_lt, hr_lt, hδ_lt, hD_lb, hzv_gt, hzv_ge_aw, hdenom, hv_ub_a, hw_ub, hb_le1, hz_le_1d⟩

/-- **`a28_delta_improved`** (`A194` `(9)`): sharp `δ ≤ ε (r - h)` from `(O - Y).P ≥ 0`, `Z.V ≤ 0`, `N ≤ w`. -/
lemma a28_delta_improved {h r R ε δ w x_ N D L : ℝ}
    (hh : 0 < h) (hR1 : 1 < R) (hr_eq : r = h * R) (hε_pos : 0 < ε)
    (hw_pos : 0 < w) (hN_le_w : N ≤ w) (hN_le_D : N ≤ D) (hRx : w ≤ R * x_)
    (hEP : R * D + (R * x_ - w + δ / h) * w ≤ L)
    (hZV : L ≤ (R - ε) * D + R * ε * N) :
    δ ≤ ε * (r - h) := by
  have h1 : (δ / h) * w ≤ ε * (R * N - D) := by nlinarith only [hEP, hZV, hRx, hw_pos]
  have h2 : R * N - D ≤ (R - 1) * N := by linarith only [hN_le_D]
  have h3 : (R - 1) * N ≤ (R - 1) * w := mul_le_mul_of_nonneg_left hN_le_w (by linarith only [hR1])
  have h4 : (δ / h) * w ≤ (ε * (R - 1)) * w := by nlinarith only [h1, h2, h3, hε_pos]
  have h5 : δ / h ≤ ε * (R - 1) := le_of_mul_le_mul_right h4 hw_pos
  have h6 : h * (δ / h) ≤ h * (ε * (R - 1)) := mul_le_mul_of_nonneg_left h5 hh.le
  rw [mul_div_cancel₀ _ hh.ne'] at h6
  have hr : h * (ε * (R - 1)) = ε * (r - h) := by rw [hr_eq]; ring
  linarith only [h6, hr]

/-- **`a28_rate_lt`** (`A194` §1c `(15)–(19)`): on `k < 1` at `28 ≤ a`,
    `k R - C < 1.21`, `R < 3.26`, and `0.884 < k`. -/
theorem a28_rate_lt {a h r R C k ε δ v w N D : ℝ}
    (ha28 : 28 ≤ a) (hh : 0 < h) (hh1 : h ≤ 1) (hk : 0 < k) (hk1 : k < 1)
    (hR1 : 1 < R) (hr_eq : r = h * R) (hr_def : r = (a - h) * ε) (hCr : C < r)
    (hε_pos : 0 < ε) (hε_lt : ε < (79 : ℝ) / 1000)
    (hv_28 : v ≤ (1 : ℝ) / 28) (hrh_lt : r - h < (112 : ℝ) / 100)
    (hdenom : (245 : ℝ) / 280 * a ≤ (a - 1 - ε) * (1 - δ))
    (hw_pos : 0 < w) (hN_nn : 0 ≤ N) (hN_le_w : N ≤ w) (hD_nn : 0 ≤ D) (hD_le_RN : D ≤ R * N)
    (hD_Ckw : D ≤ (C / k + 1) * w)
    (hOA_bd : (k * R - C) * ((1 - v) / (1 + ε)) ≤ 1 + ε)
    (hW18_base : (1 - k) * (1 - δ) * (a - 1 - ε) * w ≤
      a * ε * (k - h) * ((r + ε) * N + (1 - h) * D)) :
    k * R - C < (121 : ℝ) / 100 ∧ R < (326 : ℝ) / 100 ∧ (884 : ℝ) / 1000 < k := by
  have ha_pos : 0 < a := by linarith only [ha28]
  have h1mv_pos : 0 < 1 - v := by linarith only [hv_28]
  have h1ε_pos : 0 < 1 + ε := by linarith only [hε_pos]
  have hkR_C : k * R - C < (121 : ℝ) / 100 := by
    have h1 : (1 + ε) ^ 2 / (1 - v) < (121 : ℝ) / 100 := by
      rw [div_lt_iff₀ h1mv_pos]; nlinarith only [hε_pos, hε_lt, hv_28]
    have h2 : k * R - C ≤ (1 + ε) ^ 2 / (1 - v) := by
      rw [le_div_iff₀ h1mv_pos]
      have := mul_le_mul_of_nonneg_right hOA_bd h1ε_pos.le
      have heq : (k * R - C) * ((1 - v) / (1 + ε)) * (1 + ε) = (k * R - C) * (1 - v) := by
        field_simp [h1ε_pos.ne']
      linarith only [this, heq]
    linarith only [h1, h2]
  have hr_pos : 0 < r := by nlinarith only [hr_eq, hh, hR1]
  have hε_le_r27 : ε ≤ r / 27 := by
    have : 27 * ε ≤ (a - h) * ε := mul_le_mul_of_nonneg_right (by linarith only [ha28, hh1]) hε_pos.le
    linarith only [this, hr_def]
  have hB0_nn : 0 ≤ 1 - h := by linarith only [hh1]
  have hdenom245 : (245 : ℝ) / 10 ≤ (a - 1 - ε) * (1 - δ) := by
    linarith only [hdenom, ha28]
  -- (17): n < 0.17, i.e., k > 0.83
  have hn_lt17 : 1 - k < (17 : ℝ) / 100 := by
    have hkh : k - h ≤ k * (1 - h) := by nlinarith only [hh, hk1]
    have hRHS : (r + ε) * N + (1 - h) * D ≤ (r + ε + (1 - h) * (C / k + 1)) * w := by
      have h1 := mul_le_mul_of_nonneg_left hN_le_w (by linarith only [hr_pos, hε_pos] : 0 ≤ r + ε)
      have h2 := mul_le_mul_of_nonneg_left hD_Ckw hB0_nn
      calc (r + ε) * N + (1 - h) * D ≤ (r + ε) * w + (1 - h) * ((C / k + 1) * w) := add_le_add h1 h2
        _ = (r + ε + (1 - h) * (C / k + 1)) * w := by ring
    have hRHS_nn : 0 ≤ (r + ε) * N + (1 - h) * D :=
      add_nonneg (mul_nonneg (by linarith only [hr_pos, hε_pos]) hN_nn) (mul_nonneg hB0_nn hD_nn)
    have h1 : (1 - k) * ((245 : ℝ) / 10) * w ≤
        a * ε * (k * (1 - h)) * ((r + ε + (1 - h) * (C / k + 1)) * w) := by
      have hA : (1 - k) * ((245 : ℝ) / 10) * w ≤ (1 - k) * (1 - δ) * (a - 1 - ε) * w := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdenom245 (by linarith only [hk1] : 0 ≤ 1 - k)) hw_pos.le
        linarith only [this]
      have hB : a * ε * (k - h) * ((r + ε) * N + (1 - h) * D) ≤
          a * ε * (k * (1 - h)) * ((r + ε + (1 - h) * (C / k + 1)) * w) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hkh (mul_pos ha_pos hε_pos).le) hRHS hRHS_nn
          (mul_nonneg (mul_pos ha_pos hε_pos).le (mul_nonneg hk.le hB0_nn))
      linarith only [hW18_base, hA, hB]
    have h2 : (1 - k) * ((245 : ℝ) / 10) ≤ a * ε * (1 - h) * (k * (r + ε) + (1 - h) * (C + k)) := by
      have hfac : k * (r + ε + (1 - h) * (C / k + 1)) = k * (r + ε) + (1 - h) * (C + k) := by
        field_simp [hk.ne']
      have h3 : ((1 - k) * ((245 : ℝ) / 10)) * w ≤
          (a * ε * (1 - h) * (k * (r + ε) + (1 - h) * (C + k))) * w := by
        calc _ = (1 - k) * ((245 : ℝ) / 10) * w := by ring
          _ ≤ a * ε * (k * (1 - h)) * ((r + ε + (1 - h) * (C / k + 1)) * w) := h1
          _ = (a * ε * (1 - h) * (k * (r + ε + (1 - h) * (C / k + 1)))) * w := by ring
          _ = _ := by rw [hfac]
      exact le_of_mul_le_mul_right h3 hw_pos
    have haε_ub : a * ε ≤ (120 : ℝ) / 100 + h := by
      have : a * ε = r + h * ε := by rw [hr_def]; ring
      rw [this]; nlinarith only [hrh_lt, hε_lt, hh1, hε_pos]
    have hbr : k * (r + ε) + (1 - h) * (C + k) ≤ (332 : ℝ) / 100 + h := by
      have h1' : k * (r + ε) ≤ r + ε := by nlinarith only [hk1, hr_pos, hε_pos]
      have h2' : (1 - h) * (C + k) ≤ (1 - h) * (r + 1) := by nlinarith only [hB0_nn, hCr, hk1]
      have h3' : (1 - h) * (r + 1) ≤ r + 1 - h := by nlinarith only [hh, hr_pos]
      linarith only [h1', h2', h3', hrh_lt, hε_lt]
    have hprod : a * ε * (1 - h) * (k * (r + ε) + (1 - h) * (C + k)) ≤
        ((120 : ℝ) / 100 + h) * (1 - h) * ((332 : ℝ) / 100 + h) := by
      have hA := mul_le_mul_of_nonneg_right haε_ub hB0_nn
      have hbr_nn : 0 ≤ (332 : ℝ) / 100 + h := by linarith only [hh]
      have h1' : a * ε * (1 - h) * (k * (r + ε) + (1 - h) * (C + k)) ≤
          a * ε * (1 - h) * ((332 : ℝ) / 100 + h) :=
        mul_le_mul_of_nonneg_left hbr (mul_nonneg (mul_pos ha_pos hε_pos).le hB0_nn)
      have h2' := mul_le_mul_of_nonneg_right hA hbr_nn
      linarith only [h1', h2']
    have hpoly : ((120 : ℝ) / 100 + h) * (1 - h) * ((332 : ℝ) / 100 + h) ≤ (41 : ℝ) / 10 := by
      nlinarith only [sq_nonneg (h - (1 : ℝ) / 10), hh, hh1]
    linarith only [h2, hprod, hpoly]
  have hk_gt83 : (83 : ℝ) / 100 < k := by linarith only [hn_lt17]
  -- Helper: R < 3.45
  have hR_345 : R < (345 : ℝ) / 100 := by
    by_cases hh46 : (46 : ℝ) / 100 ≤ h
    · have : R < 1 + (112 : ℝ) / 100 / h := by
        rw [show 1 + (112 : ℝ) / 100 / h = (h + (112 : ℝ) / 100) / h by field_simp [hh.ne'],
            lt_div_iff₀ hh]; linarith only [hrh_lt, hr_eq]
      have h2 : (112 : ℝ) / 100 / h ≤ (112 : ℝ) / 46 := by
        rw [div_le_div_iff₀ hh (by norm_num : (0 : ℝ) < 46)]; linarith only [hh46]
      linarith only [this, h2]
    · push Not at hh46
      have h1 : k * R < (158 : ℝ) / 100 + (121 : ℝ) / 100 := by linarith only [hkR_C, hCr, hrh_lt, hh46]
      nlinarith only [h1, hk_gt83, hR1]
  -- (18): iterate with D ≤ R * N
  have h18 : (1 - k) ≤ (r + ε) * (1 - h) * (R + ε) / ((245 : ℝ) / 10) := by
    have hRHS : (r + ε) * N + (1 - h) * D ≤ (r + ε + (1 - h) * R) * w := by
      have h1 := mul_le_mul_of_nonneg_left hN_le_w (by linarith only [hr_pos, hε_pos] : 0 ≤ r + ε)
      have h2 := mul_le_mul_of_nonneg_left (le_trans hD_le_RN (mul_le_mul_of_nonneg_left hN_le_w (by linarith only [hR1]))) hB0_nn
      calc (r + ε) * N + (1 - h) * D ≤ (r + ε) * w + (1 - h) * (R * w) := add_le_add h1 h2
        _ = (r + ε + (1 - h) * R) * w := by ring
    have hRHS_nn : 0 ≤ (r + ε) * N + (1 - h) * D :=
      add_nonneg (mul_nonneg (by linarith only [hr_pos, hε_pos]) hN_nn) (mul_nonneg hB0_nn hD_nn)
    have hkh : k - h ≤ 1 - h := by linarith only [hk1]
    have h1 : (1 - k) * ((245 : ℝ) / 10) * w ≤ a * ε * (1 - h) * ((r + ε + (1 - h) * R) * w) := by
      have hA : (1 - k) * ((245 : ℝ) / 10) * w ≤ (1 - k) * (1 - δ) * (a - 1 - ε) * w := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdenom245 (by linarith only [hk1] : 0 ≤ 1 - k)) hw_pos.le
        linarith only [this]
      have hB : a * ε * (k - h) * ((r + ε) * N + (1 - h) * D) ≤
          a * ε * (1 - h) * ((r + ε + (1 - h) * R) * w) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hkh (mul_pos ha_pos hε_pos).le) hRHS hRHS_nn
          (mul_nonneg (mul_pos ha_pos hε_pos).le hB0_nn)
      linarith only [hW18_base, hA, hB]
    have h2 : (1 - k) * ((245 : ℝ) / 10) ≤ a * ε * (1 - h) * (r + ε + (1 - h) * R) :=
      le_of_mul_le_mul_right (by linarith only [h1]) hw_pos
    have haε_le : a * ε ≤ r + ε := by
      have : a * ε = r + h * ε := by rw [hr_def]; ring
      rw [this]; nlinarith only [hh1, hε_pos]
    have h3 : r + ε + (1 - h) * R = R + ε := by rw [hr_eq]; ring
    rw [h3] at h2
    have h4 : a * ε * (1 - h) * (R + ε) ≤ (r + ε) * (1 - h) * (R + ε) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haε_le hB0_nn) (by linarith only [hR1, hε_pos])
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 245 / 10)).mpr (le_trans h2 h4)
  have hrε_1h : (r + ε) * (1 - h) ≤ (28 : ℝ) / 27 * R / 4 := by
    have h1 : h * (1 - h) ≤ 1 / 4 := by linarith only [sq_nonneg (h - 1 / 2)]
    have h2 : r * (1 - h) ≤ R / 4 := by rw [hr_eq]; nlinarith only [h1, hR1]
    have h3 : ε * (1 - h) ≤ r * (1 - h) / 27 := by
      have := mul_le_mul_of_nonneg_right hε_le_r27 hB0_nn
      have heq : r / 27 * (1 - h) = r * (1 - h) / 27 := by ring
      linarith only [this, heq]
    linarith only [h2, h3]
  have hk_gt87 : (87 : ℝ) / 100 < k := by
    have h1 : (1 - k) ≤ ((28 : ℝ) / 27 * R / 4) * (R + (79 : ℝ) / 1000) / ((245 : ℝ) / 10) := by
      have hnum : (r + ε) * (1 - h) * (R + ε) ≤ ((28 : ℝ) / 27 * R / 4) * (R + (79 : ℝ) / 1000) :=
        mul_le_mul hrε_1h (by linarith only [hε_lt]) (by linarith only [hR1, hε_pos]) (by linarith only [hR1])
      exact le_trans h18 (div_le_div_of_nonneg_right hnum (by norm_num))
    nlinarith only [h1, hR_345, hR1]
  have hR_326 : R < (326 : ℝ) / 100 := by
    by_cases hh5 : (5 : ℝ) / 10 ≤ h
    · have : R < 1 + (112 : ℝ) / 100 / h := by
        rw [show 1 + (112 : ℝ) / 100 / h = (h + (112 : ℝ) / 100) / h by field_simp [hh.ne'],
            lt_div_iff₀ hh]; linarith only [hrh_lt, hr_eq]
      have h2 : (112 : ℝ) / 100 / h ≤ (112 : ℝ) / 50 := by
        rw [div_le_div_iff₀ hh (by norm_num : (0 : ℝ) < 50)]; linarith only [hh5]
      linarith only [this, h2]
    · push Not at hh5
      have h1 : k * R < (162 : ℝ) / 100 + (121 : ℝ) / 100 := by linarith only [hkR_C, hCr, hrh_lt, hh5]
      nlinarith only [h1, hk_gt87, hR1]
  have hk_gt884 : (884 : ℝ) / 1000 < k := by
    have h1 : (1 - k) ≤ ((28 : ℝ) / 27 * R / 4) * (R + (79 : ℝ) / 1000) / ((245 : ℝ) / 10) := by
      have hnum : (r + ε) * (1 - h) * (R + ε) ≤ ((28 : ℝ) / 27 * R / 4) * (R + (79 : ℝ) / 1000) :=
        mul_le_mul hrε_1h (by linarith only [hε_lt]) (by linarith only [hR1, hε_pos]) (by linarith only [hR1])
      exact le_trans h18 (div_le_div_of_nonneg_right hnum (by norm_num))
    nlinarith only [h1, hR_326, hR1]
  exact ⟨hkR_C, hR_326, hk_gt884⟩

/-- **`a28_rate_ge`** (`A194` §1c `(19)`): on `k ≥ 1` at `28 ≤ a`, `k < 1.038` and `R < 3.26`. -/
theorem a28_rate_ge {a h r u k ε E δ : ℝ}
    (ha28 : 28 ≤ a) (hh : 0 < h) (hk1 : 1 ≤ k)
    (hε_pos : 0 < ε) (hε_lt : ε < (79 : ℝ) / 1000)
    (hE_pos : 0 < E) (hE_lt1 : E < 1) (hδ_nn : 0 ≤ δ)
    (hR1 : 1 < r / h) (hrh_lt : r - h < (112 : ℝ) / 100)
    (hkR_gt_u : u < k * (r / h)) (hkR_lt_u1 : k * (r / h) < u + 1)
    (hAK : a * (k - 1) < k * (1 - h))
    (hfar_wall : (k * (1 - δ) + h * ε * E) * (u - (k - 1) * (r / h)) ≤
      r * (1 - k * δ / h + ε * E)) :
    k < (1038 : ℝ) / 1000 ∧ r / h < (326 : ℝ) / 100 := by
  set R := r / h; set T := u - (k - 1) * R
  have hk_pos : 0 < k := by linarith only [hk1]
  have hr_pos : 0 < r := by have : h < r := (one_lt_div hh).mp hR1; linarith only [hh, this]
  have hk_lt : k < (1038 : ℝ) / 1000 := by
    have h1 : (a - 1) * k < a := by nlinarith only [hAK, hk_pos, hh]
    have h2 : (27 : ℝ) * k < 28 := by nlinarith only [h1, ha28, hk1]
    linarith only [h2]
  have hT_lt_R : T < R := by dsimp only [T]; linarith only [hkR_gt_u]
  have hR_m1_lt_T : R - 1 < T := by dsimp only [T]; linarith only [hkR_lt_u1]
  have hT_pos : 0 < T := lt_trans (by linarith only [hR1]) hR_m1_lt_T
  have hkT_le : k * T ≤ r * (1 + ε * E) := by
    have hδ_term : 0 ≤ k * δ * (R - T) := mul_nonneg (mul_nonneg hk_pos.le hδ_nn) (by linarith only [hT_lt_R])
    have hE_term : 0 ≤ h * ε * E * T := mul_nonneg (mul_nonneg (mul_pos hh hε_pos).le hE_pos.le) hT_pos.le
    have heq : r * (k * δ / h) = k * δ * R := by dsimp only [R]; ring
    have hrhs : r * (1 - k * δ / h + ε * E) = r * (1 + ε * E) - k * δ * R := by rw [← heq]; ring
    linarith only [hfar_wall, hrhs, hδ_term, hE_term]
  have hR_ub1 : R < 1 + r * (1 + ε) / k := by
    have h1 : r * (1 + ε * E) < r * (1 + ε) := mul_lt_mul_of_pos_left (by nlinarith only [hε_pos, hE_lt1]) hr_pos
    have h2 : k * (R - 1) < r * (1 + ε) := by nlinarith only [hkT_le, hR_m1_lt_T, hk_pos, h1]
    have h3 : R - 1 < r * (1 + ε) / k := (lt_div_iff₀ hk_pos).mpr (by linarith only [h2])
    linarith only [h3]
  have hR_lt : R < (326 : ℝ) / 100 := by
    by_cases hh5 : (5 : ℝ) / 10 ≤ h
    · have : R < 1 + (112 : ℝ) / 100 / h := by
        dsimp only [R]; rw [show 1 + (112 : ℝ) / 100 / h = (h + (112 : ℝ) / 100) / h by field_simp [hh.ne'],
            div_lt_div_iff_of_pos_right hh]; linarith only [hrh_lt]
      have h2 : (112 : ℝ) / 100 / h ≤ (112 : ℝ) / 50 := by
        rw [div_le_div_iff₀ hh (by norm_num : (0 : ℝ) < 50)]; linarith only [hh5]
      linarith only [this, h2]
    · push Not at hh5
      have hr162 : r < (162 : ℝ) / 100 := by linarith only [hrh_lt, hh5]
      have h1 : r * (1 + ε) / k ≤ r * (1 + ε) :=
        div_le_self (mul_nonneg hr_pos.le (by linarith only [hε_pos])) hk1
      have h2 : r * (1 + ε) < (162 : ℝ) / 100 * (1079 : ℝ) / 1000 := by
        nlinarith only [hr162, hε_lt, hr_pos, hε_pos]
      linarith only [hR_ub1, h1, h2]
  exact ⟨hk_lt, hR_lt⟩

/-- **`a28_excursion_ge`** (`A194` §1c `(20)`): on `k ≥ 1`, `C - k y < 0.011`. -/
theorem a28_excursion_ge {a u C k ε y w D N : ℝ}
    (ha28 : 28 ≤ a) (hk1 : 1 ≤ k) (hk_lt : k < (1038 : ℝ) / 1000) (hε_pos : 0 < ε) (hC_eq : C = u - ε)
    (hw_pos : 0 < w) (hw_ub : w ≤ 1 / a) (hD_lb : (893 : ℝ) / 1000 * w < D)
    (hN_pos : 0 < N) (hy_eq : y = D / N)
    (hfar_ge : u ^ 2 * N ≤ k * u * D + k ^ 2 * w ^ 2 / 4) :
    C - k * y < (11 : ℝ) / 1000 := by
  have hD_pos : 0 < D := lt_trans (by positivity) hD_lb
  have hy_pos : 0 < y := by rw [hy_eq]; exact div_pos hD_pos hN_pos
  by_cases hky : u ≤ k * y
  · linarith only [hky, hC_eq, hε_pos]
  · push Not at hky
    have h1 : (u / y) * (u - k * y) ≤ k ^ 2 * w ^ 2 / (4 * D) := by
      have hN_eq : N = D / y := by rw [hy_eq]; field_simp [hN_pos.ne', hD_pos.ne']
      rw [hN_eq] at hfar_ge
      have h2 : (u / y * (u - k * y)) * D ≤ k ^ 2 * w ^ 2 / 4 := by
        have heq : (u / y * (u - k * y)) * D = u ^ 2 * (D / y) - k * u * D := by
          field_simp [hy_pos.ne']
        linarith only [hfar_ge, heq]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * D)]
      linarith only [h2]
    have huy : k < u / y := (lt_div_iff₀ hy_pos).mpr hky
    have h2 : u - k * y < k * w ^ 2 / (4 * D) := by
      have h1' : k * (u - k * y) < (u / y) * (u - k * y) :=
        mul_lt_mul_of_pos_right huy (by linarith only [hky])
      have h3' : k * (u - k * y) < k ^ 2 * w ^ 2 / (4 * D) := lt_of_lt_of_le h1' h1
      have hk_pos : 0 < k := by linarith only [hk1]
      have : k * (u - k * y) < k * (k * w ^ 2 / (4 * D)) := by
        have heq : k * (k * w ^ 2 / (4 * D)) = k ^ 2 * w ^ 2 / (4 * D) := by ring
        linarith only [h3', heq]
      exact lt_of_mul_lt_mul_left this hk_pos.le
    have h3 : k * w ^ 2 / (4 * D) < (11 : ℝ) / 1000 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * D)]
      have hw_28 : w ≤ (1 : ℝ) / 28 := le_trans hw_ub (one_div_le_one_div_of_le (by norm_num) ha28)
      have hkw : k * w < (1038 : ℝ) / 28000 := by
        have := mul_le_mul_of_nonneg_left hw_28 (by linarith only [hk1] : 0 ≤ k)
        linarith only [this, hk_lt]
      have h4 : k * w ^ 2 < (1038 : ℝ) / 28000 * w := by
        have hsq : k * w ^ 2 = (k * w) * w := by ring
        rw [hsq]; exact mul_lt_mul_of_pos_right hkw hw_pos
      have h5 : (1038 : ℝ) / 28000 * w < (11 : ℝ) / 1000 * (4 * ((893 : ℝ) / 1000 * w)) := by
        linarith only [hw_pos]
      linarith only [h4, h5, hD_lb]
    linarith only [h2, h3, hC_eq, hε_pos]

/-- **`a28_excursion_lt`** (`A194` §1c `(20)–(23)`): on `k < 1` at `28 ≤ a`, `C - k y < 0.079`. -/
theorem a28_excursion_lt {a h r R C u k ε δ y w x_ N D L : ℝ}
    (ha28 : 28 ≤ a) (hh : 0 < h) (hh1 : h ≤ 1)
    (hk_gt : (884 : ℝ) / 1000 < k) (hk1 : k < 1) (hhk : h < k)
    (hR1 : 1 < R) (hR_lt : R < (326 : ℝ) / 100) (hr_eq : r = h * R) (hr_def : r = (a - h) * ε)
    (hC_eq : C = u - ε) (hCr : C < r) (hr_lt : r < (212 : ℝ) / 100)
    (hu_pos : 0 < u)
    (hε_pos : 0 < ε) (hε_lt : ε < (79 : ℝ) / 1000)
    (hkR_C : k * R - C < (121 : ℝ) / 100)
    (hdenom : (245 : ℝ) / 280 * a ≤ (a - 1 - ε) * (1 - δ))
    (hw_pos : 0 < w) (hw_ub : w ≤ 1 / a) (hN_pos : 0 < N) (hN_le_w : N ≤ w)
    (hD_lb : (893 : ℝ) / 1000 * w < D) (hN_le_D : N ≤ D) (hD_le_RN : D ≤ R * N)
    (hL_ub : L ≤ R * D + ε * (R * N - D)) (hy_eq : y = D / N) (hRx : w ≤ R * x_)
    (hW18_x : (1 - k) * (1 - δ) * (a - 1 - ε) * w ≤
      u * (1 - h) * ((r + ε) * N + (1 - h) * D - x_ * (83 : ℝ) / 100))
    (hfar_lt : u ^ 2 * N ≤ (2 * k - 1) * u * D + k * (1 - k) * L + w ^ 2 / 4) :
    C - k * y < (79 : ℝ) / 1000 := by
  have ha_pos : 0 < a := by linarith only [ha28]
  have hk_pos : 0 < k := by linarith only [hk_gt]
  have hD_pos : 0 < D := lt_trans (by positivity) hD_lb
  have hy_pos : 0 < y := by rw [hy_eq]; exact div_pos hD_pos hN_pos
  have hy_ge1 : 1 ≤ y := by rw [hy_eq]; exact (one_le_div hN_pos).mpr hN_le_D
  have hy_le_R : y ≤ R := by rw [hy_eq]; exact (div_le_iff₀ hN_pos).mpr hD_le_RN
  have hB0_nn : 0 ≤ 1 - h := by linarith only [hh1]
  have h1mk : 0 ≤ 1 - k := by linarith only [hk1]
  by_cases hky : C ≤ k * y
  · linarith only [hky]
  · push Not at hky
    have hu_gt_ky : k * y < u := by linarith only [hky, hC_eq, hε_pos]
    have hy_lt_rk : y < r / k := by
      rw [lt_div_iff₀ hk_pos]
      have : k * y < C := hky
      linarith only [this, hCr]
    have h1hy : (1 - h) * y < (923 : ℝ) / 1000 := by
      rcases eq_or_lt_of_le hh1 with rfl | hhlt
      · norm_num
      · have h1 : (1 - h) * y < (1 - h) * (r / k) := mul_lt_mul_of_pos_left hy_lt_rk (by linarith only [hhlt])
        have h2 : (1 - h) * r ≤ R / 4 := by
          rw [hr_eq]; nlinarith only [sq_nonneg (h - 1 / 2), hR1]
        have h3 : (1 - h) * (r / k) = (1 - h) * r / k := by ring
        have h4 : R / 4 / k < (326 : ℝ) / 100 / 4 / ((884 : ℝ) / 1000) := by
          rw [div_lt_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 884 / 1000)]
          linarith only [hR_lt, hk_gt, hR1]
        have h5 : (1 - h) * r / k ≤ R / 4 / k := div_le_div_of_nonneg_right h2 hk_pos.le
        linarith only [h1, h3, h4, h5]
    -- (21): n / u ≤ (1 - h) * (r + ε + (1 - h) * y - 0.25) / ((24.5 / 28) * a)
    have hn_u : (1 - k) / u ≤ (1 - h) * (r + (752 : ℝ) / 1000) / ((245 : ℝ) / 280 * a) := by
      have hx_lb : w / ((326 : ℝ) / 100) ≤ x_ := by
        have h1 : w / R ≤ x_ := by rw [div_le_iff₀ (by linarith only [hR1])]; linarith only [hRx]
        have h2 : w / ((326 : ℝ) / 100) ≤ w / R :=
          div_le_div_of_nonneg_left hw_pos.le (by linarith only [hR1]) hR_lt.le
        exact le_trans h2 h1
      have hbr_le : (r + ε) * N + (1 - h) * D - x_ * (83 : ℝ) / 100 ≤
          (r + (752 : ℝ) / 1000) * w := by
        have hN_eq : D = y * N := by rw [hy_eq]; exact (div_mul_cancel₀ _ hN_pos.ne').symm
        have hD_y : (1 - h) * D ≤ (923 : ℝ) / 1000 * w := by
          rw [hN_eq]
          have h1' : (1 - h) * (y * N) = ((1 - h) * y) * N := by ring
          rw [h1']
          exact le_trans (mul_le_mul_of_nonneg_right h1hy.le hN_pos.le)
            (mul_le_mul_of_nonneg_left hN_le_w (by norm_num))
        have h1 : (r + ε) * N ≤ (r + (79 : ℝ) / 1000) * w := by
          have hr_pos : 0 < r := by rw [hr_eq]; exact mul_pos hh (by linarith only [hR1])
          exact le_trans (mul_le_mul_of_nonneg_left hN_le_w (by linarith only [hr_pos, hε_pos]))
            (mul_le_mul_of_nonneg_right (by linarith only [hε_lt]) hw_pos.le)
        have h2 : (25 : ℝ) / 100 * w ≤ x_ * (83 : ℝ) / 100 := by
          linarith only [hx_lb, hw_pos]
        linarith only [h1, hD_y, h2]
      have hstep1 : (1 - k) * ((245 : ℝ) / 280 * a) * w ≤ u * (1 - h) * ((r + (752 : ℝ) / 1000) * w) := by
        have hA := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdenom h1mk) hw_pos.le
        have hB := mul_le_mul_of_nonneg_left hbr_le (mul_nonneg hu_pos.le hB0_nn)
        linarith only [hW18_x, hA, hB]
      have hstep2 : (1 - k) * ((245 : ℝ) / 280 * a) ≤ u * (1 - h) * (r + (752 : ℝ) / 1000) :=
        le_of_mul_le_mul_right (by linarith only [hstep1]) hw_pos
      rw [div_le_div_iff₀ hu_pos (by positivity)]
      linarith only [hstep2]
    -- k * L / D - u < 1.31
    have hkLD : k * L / D - u < (131 : ℝ) / 100 := by
      have h1 : L / D ≤ R + ε * (R / y - 1) := by
        rw [div_le_iff₀ hD_pos]
        have hN_eq : N = D / y := by rw [hy_eq]; field_simp [hN_pos.ne', hD_pos.ne']
        have heq : (R + ε * (R / y - 1)) * D = R * D + ε * (R * (D / y) - D) := by
          field_simp [hy_pos.ne']
        rw [heq, ← hN_eq]; exact hL_ub
      have h2 : k * (L / D) - u ≤ (k * R - C) + ε * (k * (R / y - 1) - 1) := by
        have h1' := mul_le_mul_of_nonneg_left h1 hk_pos.le
        have heq : k * (R + ε * (R / y - 1)) = k * R + ε * (k * (R / y - 1)) := by ring
        linarith only [h1', heq, hC_eq]
      have h3 : k * (R / y - 1) - 1 ≤ (126 : ℝ) / 100 := by
        have hRy : R / y ≤ R := div_le_self (by linarith only [hR1]) hy_ge1
        have hRy_nn : 0 ≤ R / y - 1 := by
          have : 1 ≤ R / y := (one_le_div hy_pos).mpr hy_le_R
          linarith only [this]
        have : k * (R / y - 1) ≤ R / y - 1 := mul_le_of_le_one_left hRy_nn hk1.le
        linarith only [this, hRy, hR_lt]
      have h4 : k * L / D = k * (L / D) := by ring
      rw [h4]; nlinarith only [h2, h3, hkR_C, hε_lt, hε_pos]
    -- Rearrange (22): (u / y) * (u - k y) ≤ n * (k L / D - u) + w² / (4 D)
    have hfar_div : (u / y) * (u - k * y) ≤ (1 - k) * (k * L / D - u) + w ^ 2 / (4 * D) := by
      have hN_eq : N = D / y := by rw [hy_eq]; field_simp [hN_pos.ne', hD_pos.ne']
      rw [hN_eq] at hfar_lt
      have heq : (u / y * (u - k * y)) * D = u ^ 2 * (D / y) - k * u * D := by field_simp [hy_pos.ne']
      have h1 : (u / y * (u - k * y)) * D ≤ (1 - k) * (k * L - u * D) + w ^ 2 / 4 := by
        linarith only [hfar_lt, heq]
      have h2 := div_le_div_of_nonneg_right h1 hD_pos.le
      have hl : (u / y * (u - k * y)) * D / D = (u / y) * (u - k * y) := by field_simp [hD_pos.ne']
      have hr : ((1 - k) * (k * L - u * D) + w ^ 2 / 4) / D = (1 - k) * (k * L / D - u) + w ^ 2 / (4 * D) := by
        field_simp [hD_pos.ne']
      linarith only [h2, hl, hr]
    have huy : k < u / y := (lt_div_iff₀ hy_pos).mpr hu_gt_ky
    -- Direct proof of A194 (23):
    have h23 : u - k * y ≤ (28 / a) *
        ((131 : ℝ) / 100 * ((923 : ℝ) / 1000) * (r + (752 : ℝ) / 1000) / ((245 : ℝ) / 10) +
          (114 : ℝ) / 10000) := by
      have hpos : 0 < u / y := div_pos hu_pos hy_pos
      have h2 : (1 - k) * (k * L / D - u) ≤ (1 - k) * ((131 : ℝ) / 100) :=
        mul_le_mul_of_nonneg_left hkLD.le h1mk
      have h3 := div_le_div_of_nonneg_right (le_trans hfar_div (by linarith only [h2] : _ ≤ (1 - k) * ((131 : ℝ) / 100) + w ^ 2 / (4 * D))) hpos.le
      have hl : (u / y * (u - k * y)) / (u / y) = u - k * y := by field_simp [hpos.ne']
      have hr : ((1 - k) * ((131 : ℝ) / 100) + w ^ 2 / (4 * D)) / (u / y) =
          (131 : ℝ) / 100 * (y * ((1 - k) / u)) + w ^ 2 / (4 * (u / y) * D) := by
        field_simp [hu_pos.ne', hy_pos.ne', hD_pos.ne']
      have ht1 : (131 : ℝ) / 100 * (y * ((1 - k) / u)) ≤
          (28 / a) * ((131 : ℝ) / 100 * ((923 : ℝ) / 1000) * (r + (752 : ℝ) / 1000) / ((245 : ℝ) / 10)) := by
        have hny := mul_le_mul_of_nonneg_left hn_u hy_pos.le
        have hhy' : y * ((1 - h) * (r + (752 : ℝ) / 1000) / ((245 : ℝ) / 280 * a)) =
            ((1 - h) * y) * (r + (752 : ℝ) / 1000) / ((245 : ℝ) / 280 * a) := by ring
        have hnum : ((1 - h) * y) * (r + (752 : ℝ) / 1000) ≤
            ((923 : ℝ) / 1000) * (r + (752 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_right h1hy.le (by nlinarith only [hr_eq, hh, hR1])
        have hdiv : ((1 - h) * y) * (r + (752 : ℝ) / 1000) / ((245 : ℝ) / 280 * a) ≤
            ((923 : ℝ) / 1000) * (r + (752 : ℝ) / 1000) / ((245 : ℝ) / 280 * a) :=
          div_le_div_of_nonneg_right hnum (by positivity)
        have heq : (131 : ℝ) / 100 * (((923 : ℝ) / 1000) * (r + (752 : ℝ) / 1000) / ((245 : ℝ) / 280 * a)) =
            (28 / a) * ((131 : ℝ) / 100 * ((923 : ℝ) / 1000) * (r + (752 : ℝ) / 1000) / ((245 : ℝ) / 10)) := by
          field_simp [ha_pos.ne']; ring
        linarith only [hny, hhy', hdiv, heq]
      have ht2 : w ^ 2 / (4 * (u / y) * D) ≤ (28 / a) * ((114 : ℝ) / 10000) := by
        have hden : 4 * ((884 : ℝ) / 1000) * ((893 : ℝ) / 1000 * w) ≤ 4 * (u / y) * D := by
          have h1' : (884 : ℝ) / 1000 < u / y := lt_trans hk_gt huy
          nlinarith only [h1', hD_lb, hw_pos]
        have h1' : w ^ 2 / (4 * (u / y) * D) ≤ w ^ 2 / (4 * ((884 : ℝ) / 1000) * ((893 : ℝ) / 1000 * w)) :=
          div_le_div_of_nonneg_left (sq_nonneg w) (by positivity) hden
        have h2' : w ^ 2 / (4 * ((884 : ℝ) / 1000) * ((893 : ℝ) / 1000 * w)) =
            w / (4 * ((884 : ℝ) / 1000) * ((893 : ℝ) / 1000)) := by field_simp [hw_pos.ne']
        have h3' : w / (4 * ((884 : ℝ) / 1000) * ((893 : ℝ) / 1000)) ≤
            (1 / a) / (4 * ((884 : ℝ) / 1000) * ((893 : ℝ) / 1000)) :=
          div_le_div_of_nonneg_right hw_ub (by norm_num)
        have h4' : (1 / a) / (4 * ((884 : ℝ) / 1000) * ((893 : ℝ) / 1000)) ≤ (28 / a) * ((114 : ℝ) / 10000) := by
          rw [div_div, div_le_iff₀ (by positivity)]
          have : (28 / a) * ((114 : ℝ) / 10000) * (a * (4 * (884 / 1000) * (893 / 1000))) =
              28 * (114 / 10000) * (4 * (884 / 1000) * (893 / 1000)) := by field_simp [ha_pos.ne']
          rw [this]; norm_num
        linarith only [h1', h2', h3', h4']
      linarith only [h3, hl, hr, ht1, ht2]
    have hε_lb : (28 / a) * (r / 28) ≤ ε := by
      have : r / a ≤ ε := by
        rw [div_le_iff₀ ha_pos, hr_def]; nlinarith only [hh, hε_pos]
      have heq : (28 / a) * (r / 28) = r / a := by field_simp [ha_pos.ne']
      linarith only [this, heq]
    have hbracket : (131 : ℝ) / 100 * ((923 : ℝ) / 1000) * (r + (752 : ℝ) / 1000) / ((245 : ℝ) / 10) +
        (114 : ℝ) / 10000 - r / 28 < (79 : ℝ) / 1000 := by
      linarith only [hr_lt]
    have h28a : 28 / a ≤ 1 := (div_le_one ha_pos).mpr ha28
    have hsub : C - k * y ≤ (28 / a) *
        ((131 : ℝ) / 100 * ((923 : ℝ) / 1000) * (r + (752 : ℝ) / 1000) / ((245 : ℝ) / 10) +
          (114 : ℝ) / 10000 - r / 28) := by
      have hrhs : (28 / a) *
          ((131 : ℝ) / 100 * ((923 : ℝ) / 1000) * (r + (752 : ℝ) / 1000) / ((245 : ℝ) / 10) +
            (114 : ℝ) / 10000 - r / 28) =
          (28 / a) *
            ((131 : ℝ) / 100 * ((923 : ℝ) / 1000) * (r + (752 : ℝ) / 1000) / ((245 : ℝ) / 10) +
              (114 : ℝ) / 10000) - (28 / a) * (r / 28) := by ring
      rw [hrhs]; linarith only [hC_eq, h23, hε_lb]
    exact lt_of_le_of_lt hsub <|
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hbracket (div_pos (by norm_num) ha_pos))
        (by have := mul_le_mul_of_nonneg_right h28a (by norm_num : (0 : ℝ) ≤ 79 / 1000)
            linarith only [this])

/-! ## Step 3: `a28_needle_close`, `WallA28N`, and `wallA28_of` (`A194` §1d–§1e) -/

/-- **`WallA28N`** (`HT498a RETARGET`, `A194` §1): on the main side, off ties, `-N.a0 < 28`. -/
def WallA28N {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
    -N.a0 < 28

set_option maxHeartbeats 1000000 in
/-- Inner width bound `μ_fac` (a block of `a28_needle_close`). -/
private lemma a28n_mu :
    ∀ (x : Fin 7 → Euc(3)),
    ∀ (a : ℝ),
    ∀ (b : ℝ),
    ∀ (h : ℝ),
    ∀ (c : ℝ),
    ∀ (e : ℝ),
    ∀ (k : ℝ),
    ∀ (s : ℝ),
    ∀ (t : ℝ),
    ∀ (nu : ℝ),
    ∀ (v : ℝ),
    ∀ (w : ℝ),
    ∀ (x_ : ℝ),
    ∀ (Nn : ℝ),
    ∀ (Dn : ℝ),
    (28 ≤ a) →
    (0 < h) →
    (1 < s) →
    (w = v - nu) →
    (0 < Nn) →
    (0 < Dn) →
    (Nn ≤ w) →
    (0 < w) →
    (w ≤ 1 / a) →
    (v ≤ 1 / a) →
    (0 < x_) →
    (s * nu + t ≤ v) →
    ∀ (K : ℝ),
    ∀ (d : ℝ),
    ∀ (c0 : ℝ),
    (K = max 1 k) →
    (k < 1 ∧ K = 1 ∧ d = 79 / 1000 ∧ c0 = 201 / 1000 ∨ 1 ≤ k ∧ K ≤ 1038 / 1000 ∧ d = 11 / 1000 ∧ c0 = 160 / 1000) →
    let YY : ℝ := ⟪x 5 - x 1, x 5 - x 1⟫
    let X : Euc(3) := x 4 - x 1
    let Y_v : Euc(3) := x 5 - x 1
    let Z : Euc(3) := x 3 - x 1
    let P : Euc(3) := x 3 - x 4
    let g : ℝ := 1 + c - k
    let ε : ℝ := 1 / (s - 1)
    (ε < 79 / 1000) →
    let u : ℝ := g * ε
    let C : ℝ := (c - k) * ε
    let r : ℝ := (a - h) * ε
    let R : ℝ := r / h
    (1 < R) →
    (w ≤ R * x_) →
    (1 ≤ k → k * R < u + 1) →
    let E : ℝ := e / u
    (x_ = (s - 1) * nu + E) →
    (E < 1) →
    let δ : ℝ := 1 - b - r * E
    (0 ≤ δ) →
    let J : ℝ := t - E
    (0 < J) →
    let z : ℝ := 1 - δ - r * x_ + h * w
    (z ≤ 1 - δ) →
    let Ay : ℝ := k * w - C * x_ - ε * E
    let y : ℝ := Dn / Nn
    (C - k * y < d) →
    let lam0 : ℝ := 1 + ε
    (r - h ≤ lam0 * z / (1 - v)) →
    let lam : ℝ := lam0 / u
    let l : ℝ := y * √(Nn / w)
    let x_old : ℝ := g * nu + e
    let B_old : Euc(3) := g • X + e • Y_v - x_old • Y_v
    let H_old : Euc(3) := P - w • Y_v
    let Nn_old : ℝ := ⟪B_old, B_old⟫ / YY
    let Dn_old : ℝ := ⟪B_old, H_old⟫ / YY
    (0 < a) →
    (0 < ε) →
    (0 < g) →
    (0 < u) →
    (0 < C) →
    (0 < lam0) →
    (0 < 1 - v) →
    (1 ≤ y) →
    (y ≤ R) →
    (0 < y) →
    (1 ≤ K) →
    (y ≤ K * y) →
    (1 ≤ K * y) →
    (0 ≤ d) →
    (-d * w ≤ Ay) →
    (0 < l) →
    (Dn_old = u * Dn) →
    (Dn_old / Nn_old = y / u) →
    (x_old = u * x_) →
    let μ_fac : ℝ := (K * l + c0) / √a
    (√(Dn_old / (Dn_old / Nn_old + lam ^ 2 * Dn_old)) * WallNeedle.Δ_of a b h c e k s t lam x_old w (Dn_old / Nn_old) ≤ μ_fac) := by
  intro x a b h c e k s t nu v w x_ Nn Dn ha28 hh_pos hs1 hw_def hNn_pos hDn_pos hN_le_w hw_pos hw_ub hv_ub hx_pos hUY_raw K d c0 hK_def hcase YY X Y_v Z P g ε hε_lt u C r R hR1 hYT hkR_lt_u1 E hx_def hE_lt1 δ hδ_nn J hJ_pos z hz_le_1d Ay y hexc lam0 hr_h lam l x_old B_old H_old Nn_old Dn_old ha_pos hε_pos hg_pos hu_pos hC_pos hlam0_pos h1mv_pos hy_ge1 hy_le_R hy_pos hK_lo hy_le_Ky hKy_ge hd_nn hAy_lb hl_pos hDn_old hy_old hx_old μ_fac
  have hμ_bd : √(Dn_old / (Dn_old / Nn_old + lam ^ 2 * Dn_old)) *
      WallNeedle.Δ_of a b h c e k s t lam x_old w (Dn_old / Nn_old) ≤ μ_fac := by
    have hpre : √(Dn_old / (Dn_old / Nn_old + lam ^ 2 * Dn_old)) * (1 / u) ≤ √Nn := by
      have hsq2 : Dn_old / (Dn_old / Nn_old + lam ^ 2 * Dn_old) = u ^ 2 * (Dn / (y + lam0 ^ 2 * Dn)) := by
        rw [hy_old, hDn_old]; dsimp only [lam]
        have hd_ne : y + lam0 ^ 2 * Dn ≠ 0 := by positivity
        field_simp [hu_pos.ne', hy_pos.ne', hDn_pos.ne', hd_ne]
      rw [hsq2, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu_pos.le]
      have heq : u * √(Dn / (y + lam0 ^ 2 * Dn)) * (1 / u) = √(Dn / (y + lam0 ^ 2 * Dn)) := by
        field_simp [hu_pos.ne']
      rw [heq]
      refine Real.sqrt_le_sqrt ?_
      have hDn_eq_yN : Dn = y * Nn := by dsimp only [y]; exact (div_mul_cancel₀ _ hNn_pos.ne').symm
      rw [hDn_eq_yN, show y * Nn / (y + lam0 ^ 2 * (y * Nn)) = Nn / (1 + lam0 ^ 2 * Nn) by
            field_simp [hy_pos.ne', hNn_pos.ne']]
      exact div_le_self hNn_pos.le (by nlinarith only [sq_nonneg lam0, hNn_pos])
    -- Lower bound on all I_A194 i = I_old i / (1 / u)
    set lo := max (lam0 / (a - 1)) (max (ε ^ 2) (d * (1 + lam0 / a)))
    have hlo_nn : 0 ≤ lo := le_trans (sq_nonneg ε) (le_trans (le_max_left _ _) (le_max_right _ _))
    have hI_bd : ∀ i : Fin 7,
        -lo ≤ WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) i / (1 / u) ∧
        WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) i / (1 / u) ≤ K * y + ε + lam0 / a := by
      intro i
      have hu_ne : u ≠ 0 := hu_pos.ne'
      have hs1_ne : s - 1 ≠ 0 := by linarith only [hs1]
      have hnu_eq : nu = ε * (x_ - E) := by dsimp only [ε]; rw [hx_def]; field_simp [hs1_ne]; ring
      have hfg : WallNeedle.f_of c k = ε / u := by
        dsimp only [WallNeedle.f_of, WallNeedle.g_of, u, g]; field_simp [hε_pos.ne', hg_pos.ne']
      have hlg : WallNeedle.l_of c k = C / u := by
        dsimp only [WallNeedle.l_of]; rw [hfg]; dsimp only [C, u, g]
        have h1 : 1 - ε / (g * ε) = (g - 1) / g := by field_simp [hε_pos.ne', hg_pos.ne']
        have h2 : (c - k) * ε / (g * ε) = (c - k) / g := by field_simp [hε_pos.ne', hg_pos.ne']
        rw [h1, h2]; congr 1; dsimp only [g]; ring
      have hmg : WallNeedle.m_of a h c k = r / u := by
        dsimp only [WallNeedle.m_of, WallNeedle.g_of, r, u, g]; field_simp [hε_pos.ne', hg_pos.ne']
      have hSg : WallNeedle.S_of c k s = (1 + ε) / u := by
        dsimp only [WallNeedle.S_of, WallNeedle.g_of, u, g, ε]; field_simp [hs1_ne, hg_pos.ne']
        rw [show s - 1 + 1 = s by ring]
      have hδg : WallNeedle.δ_of a b h c e k = δ := by
        dsimp only [WallNeedle.δ_of]; rw [hmg]; dsimp only [δ, E]; ring
      have hlam0_a : lam0 * v ≤ lam0 / a := by
        have := mul_le_mul_of_nonneg_left hv_ub hlam0_pos.le
        have heq : lam0 * (1 / a) = lam0 / a := by ring
        linarith only [this, heq]
      fin_cases i
      · -- i = 0 (O): h * (y - R) + lam0 * z
        have heq : WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 0 / (1 / u) =
            h * (y - R) + lam0 * z := by
          dsimp only [WallNeedle.Ival]; rw [hmg, hδg, hy_old, hx_old]
          dsimp only [lam, z, R]; field_simp [hu_ne, hh_pos.ne']; ring
        change _ ≤ WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 0 / (1 / u) ∧
               WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 0 / (1 / u) ≤ _
        rw [heq]; refine ⟨?_, ?_⟩
        · have h1 : h * (R - y) ≤ r - h := by
            have : h * R = r := by dsimp only [R]; field_simp [hh_pos.ne']
            nlinarith only [this, hh_pos, hy_ge1]
          have h2 : r - h ≤ lam0 * z / (1 - v) := by
            dsimp only [lam0]; linarith only [hr_h]
          have hz_nn : 0 ≤ z := by
            have : 0 ≤ lam0 * z / (1 - v) := le_trans (by
              have : h < r := (one_lt_div hh_pos).mp hR1; linarith only [this]) h2
            exact nonneg_of_mul_nonneg_right
              (by have := mul_le_mul_of_nonneg_right this h1mv_pos.le
                  rwa [zero_mul, div_mul_cancel₀ _ h1mv_pos.ne'] at this) hlam0_pos
          have h3 : -lam0 / (a - 1) ≤ lam0 * z - lam0 * z / (1 - v) := by
            by_cases hv0 : 0 ≤ v
            · have hsub : lam0 * z - lam0 * z / (1 - v) = -(lam0 * z * v) / (1 - v) := by
                field_simp [h1mv_pos.ne']; ring
              rw [hsub, div_le_div_iff₀ (by linarith only [ha28] : 0 < a - 1) h1mv_pos]
              have hzv : z * v ≤ 1 / a := by nlinarith only [hz_le_1d, hδ_nn, hv_ub, hv0, hz_nn]
              have h1v : 1 - 1 / a ≤ 1 - v := by linarith only [hv_ub]
              have hL : -lam0 * (1 - v) ≤ -lam0 * (1 - 1 / a) := by nlinarith only [h1v, hlam0_pos]
              have hR : -lam0 * ((1 / a) * (a - 1)) ≤ -lam0 * (z * v * (a - 1)) := by
                have hzva : z * v * (a - 1) ≤ (1 / a) * (a - 1) :=
                  mul_le_mul_of_nonneg_right hzv (by linarith only [ha28])
                exact mul_le_mul_of_nonpos_left hzva (by linarith only [hlam0_pos])
              have hM : (1 / a) * (a - 1) = 1 - 1 / a := by field_simp [ha_pos.ne']
              rw [hM] at hR; linarith only [hL, hR]
            · push Not at hv0
              have hdiv_le : lam0 * z / (1 - v) ≤ lam0 * z :=
                div_le_self (mul_nonneg hlam0_pos.le hz_nn) (by linarith only [hv0])
              have hneg_le : -lam0 / (a - 1) ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg (by linarith only [hlam0_pos]) (by linarith only [ha28])
              linarith only [hdiv_le, hneg_le]
          have hlo1 : lam0 / (a - 1) ≤ lo := le_max_left _ _
          have hneg1 : -lam0 / (a - 1) = -(lam0 / (a - 1)) := by ring
          linarith only [h1, h2, h3, hlo1, hneg1]
        · have h1 : h * (y - R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh_pos.le (by linarith only [hy_le_R])
          have h2 : lam0 * z ≤ lam0 := by nlinarith only [hz_le_1d, hδ_nn, hlam0_pos]
          have h3 : 1 ≤ K * y := hKy_ge
          have h4 : 0 ≤ lam0 / a := div_nonneg hlam0_pos.le ha_pos.le
          dsimp only [lam0] at h2 ⊢; linarith only [h1, h2, h3, h4]
      · -- i = 1 (0): 0
        change _ ≤ WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 1 / (1 / u) ∧
               WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 1 / (1 / u) ≤ _
        dsimp only [WallNeedle.Ival]; simp only [zero_div]
        exact ⟨by linarith only [hlo_nn], by linarith only [hKy_ge, hε_pos, div_nonneg hlam0_pos.le ha_pos.le]⟩
      · -- i = 2 (A): k * y - C + lam0 * Ay
        have heq : WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 2 / (1 / u) =
            k * y - C + lam0 * Ay := by
          dsimp only [WallNeedle.Ival]; rw [hlg, hfg, hy_old, hx_old]
          dsimp only [lam, E, Ay]; field_simp [hu_ne]
        change _ ≤ WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 2 / (1 / u) ∧
               WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 2 / (1 / u) ≤ _
        rw [heq]; refine ⟨?_, ?_⟩
        · have h1 : -d ≤ k * y - C := by linarith only [hexc]
          have h2 : -d * (lam0 * w) ≤ lam0 * Ay := by
            have := mul_le_mul_of_nonneg_left hAy_lb hlam0_pos.le; linarith only [this]
          have h3 : lam0 * w ≤ lam0 / a := by
            have := mul_le_mul_of_nonneg_left hw_ub hlam0_pos.le
            have heq : lam0 * (1 / a) = lam0 / a := by ring
            linarith only [this, heq]
          have h4 : -d * (1 + lam0 / a) ≤ k * y - C + lam0 * Ay := by nlinarith only [h1, h2, h3, hd_nn]
          have hlo3 : d * (1 + lam0 / a) ≤ lo := le_trans (le_max_right _ _) (le_max_right _ _)
          linarith only [h4, hlo3]
        · have hAy_le_v : Ay ≤ v := by
            have hAw_v : Ay - v = (k - 1) * w - u * x_ := by
              have hv_eq : v = w + nu := by rw [hw_def]; ring
              dsimp only [Ay]; rw [hv_eq, hnu_eq]; dsimp only [C, u, g]; ring
            have hneg : (k - 1) * w - u * x_ ≤ 0 := by
              rcases lt_or_ge k 1 with hk1 | hk1
              · nlinarith only [hk1, hw_pos, hu_pos, hx_pos]
              · have hkm1 : (k - 1) * R ≤ u := by linarith only [hkR_lt_u1 hk1, hR1]
                have h1' : (k - 1) * w ≤ (k - 1) * (R * x_) :=
                  mul_le_mul_of_nonneg_left hYT (by linarith only [hk1])
                have h2' : (k - 1) * R * x_ ≤ u * x_ := mul_le_mul_of_nonneg_right hkm1 hx_pos.le
                linarith only [h1', h2']
            linarith only [hAw_v, hneg]
          have hk_le : k ≤ K := by rw [hK_def]; exact le_max_right 1 k
          have h1 : k * y ≤ K * y := mul_le_mul_of_nonneg_right hk_le hy_pos.le
          have h2 : lam0 * Ay ≤ lam0 / a := le_trans (mul_le_mul_of_nonneg_left hAy_le_v hlam0_pos.le) hlam0_a
          linarith only [h1, h2, hC_pos, hε_pos]
      · -- i = 3 (Z): y + ε + lam0 * v
        have heq : WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 3 / (1 / u) =
            y + ε + lam0 * v := by
          dsimp only [WallNeedle.Ival]; rw [hfg, hy_old, hx_old]
          have hv_eq : v = w + ε * (x_ - E) := by rw [hw_def, ← hnu_eq]; ring
          rw [hv_eq]; dsimp only [lam, lam0, E]; field_simp [hu_ne]; ring
        change _ ≤ WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 3 / (1 / u) ∧
               WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 3 / (1 / u) ≤ _
        rw [heq]; refine ⟨?_, ?_⟩
        · have hv_lb : -ε < v := by
            have : v = w + ε * (x_ - E) := by rw [hw_def, ← hnu_eq]; ring
            rw [this]; nlinarith only [hw_pos, hε_pos, hx_pos, hE_lt1]
          have h1 : -(1 + ε) * ε ≤ lam0 * v := by dsimp only [lam0]; nlinarith only [hv_lb, hε_pos]
          have h2 : ε ^ 2 ≤ lo := le_trans (le_max_left _ _) (le_max_right _ _)
          linarith only [h1, h2, hy_ge1]
        · have h1 : y ≤ K * y := hy_le_Ky
          linarith only [h1, hlam0_a]
      · -- i = 4 (X): ε + lam0 * ν
        have heq : WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 4 / (1 / u) =
            ε + lam0 * nu := by
          dsimp only [WallNeedle.Ival]; rw [hfg, hx_old, hnu_eq]; dsimp only [lam, lam0, E]
          field_simp [hu_ne]
        change _ ≤ WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 4 / (1 / u) ∧
               WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 4 / (1 / u) ≤ _
        rw [heq]; refine ⟨?_, ?_⟩
        · have hnu_lb : -ε < nu := by rw [hnu_eq]; nlinarith only [hε_pos, hx_pos, hE_lt1]
          have h1 : -ε ^ 2 ≤ ε + lam0 * nu := by dsimp only [lam0]; nlinarith only [hnu_lb, hε_pos]
          have hlo2 : ε ^ 2 ≤ lo := le_trans (le_max_left _ _) (le_max_right _ _)
          linarith only [h1, hlo2]
        · have hnu_ub : nu ≤ v := by linarith only [hw_def, hw_pos]
          have h1 : 1 ≤ K * y := hKy_ge
          have h2 : lam0 * nu ≤ lam0 / a := le_trans (mul_le_mul_of_nonneg_left hnu_ub hlam0_pos.le) hlam0_a
          linarith only [h1, h2]
      · -- i = 5 (Y): lam0 = 1 + ε
        have heq : WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 5 / (1 / u) = lam0 := by
          dsimp only [WallNeedle.Ival]; dsimp only [lam]; field_simp [hu_ne]
        change _ ≤ WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 5 / (1 / u) ∧
               WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 5 / (1 / u) ≤ _
        rw [heq]; dsimp only [lam0]
        exact ⟨by linarith only [hε_pos, hlo_nn],
               by linarith only [hKy_ge, div_nonneg hlam0_pos.le ha_pos.le]⟩
      · -- i = 6 (Q): 1 + ε + lam0 * (s * ν + t)
        have heq : WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 6 / (1 / u) =
            1 + ε + lam0 * (s * nu + t) := by
          dsimp only [WallNeedle.Ival]; rw [hSg, hx_old]
          have hs_eq : s = (1 + ε) / ε := by dsimp only [ε]; field_simp [hs1_ne]; ring
          rw [hs_eq, hnu_eq]; dsimp only [lam, lam0, E]; field_simp [hu_ne, hε_pos.ne']; ring
        change _ ≤ WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 6 / (1 / u) ∧
               WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old) 6 / (1 / u) ≤ _
        rw [heq]; refine ⟨?_, ?_⟩
        · have hQ_eq : s * nu + t = (1 + ε) * x_ + J - ε * E := by
            have hs_eq : s = (1 + ε) / ε := by dsimp only [ε]; field_simp [hs1_ne]; ring
            rw [hnu_eq, hs_eq]; dsimp only [J]; field_simp [hε_pos.ne']; ring
          have hQ_lb : -ε < s * nu + t := by rw [hQ_eq]; nlinarith only [hε_pos, hx_pos, hJ_pos, hE_lt1]
          have h1 : -ε ^ 2 ≤ 1 + ε + lam0 * (s * nu + t) := by dsimp only [lam0]; nlinarith only [hQ_lb, hε_pos]
          have hlo2 : ε ^ 2 ≤ lo := le_trans (le_max_left _ _) (le_max_right _ _)
          linarith only [h1, hlo2]
        · have h1 : 1 ≤ K * y := hKy_ge
          have h2 : lam0 * (s * nu + t) ≤ lam0 / a :=
            le_trans (mul_le_mul_of_nonneg_left hUY_raw hlam0_pos.le) hlam0_a
          linarith only [h1, h2]
    -- Bound lo + ε + lam0 / a ≤ c0
    have hlo_ub : ε + lam0 / a + lo ≤ c0 := by
      have hlam0_ub : lam0 < (1079 : ℝ) / 1000 := by dsimp only [lam0]; linarith only [hε_lt]
      have hlam0_a_ub : lam0 / a < (1079 : ℝ) / 28000 := by
        rw [div_lt_iff₀ ha_pos]; nlinarith only [hlam0_ub, ha28]
      have hlam0_am1_ub : lam0 / (a - 1) < (40 : ℝ) / 1000 := by
        rw [div_lt_iff₀ (by linarith only [ha28] : 0 < a - 1)]; nlinarith only [hlam0_ub, ha28]
      have hε2_ub : ε ^ 2 < (40 : ℝ) / 1000 := by nlinarith only [hε_pos, hε_lt]
      rcases hcase with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
      · have h3 : (79 : ℝ) / 1000 * (1 + lam0 / a) < (83 : ℝ) / 1000 := by linarith only [hlam0_a_ub]
        have hlo_le : lo ≤ (83 : ℝ) / 1000 := max_le (by linarith only [hlam0_am1_ub])
          (max_le (by linarith only [hε2_ub]) h3.le)
        linarith only [hε_lt, hlam0_a_ub, hlo_le]
      · have h3 : (11 : ℝ) / 1000 * (1 + lam0 / a) < (40 : ℝ) / 1000 := by linarith only [hlam0_a_ub]
        have hlo_le : lo ≤ (40 : ℝ) / 1000 := max_le hlam0_am1_ub.le (max_le hε2_ub.le h3.le)
        linarith only [hε_lt, hlam0_a_ub, hlo_le]
    have hΔ_bd : WallNeedle.Δ_of a b h c e k s t lam x_old w (Dn_old / Nn_old) / (1 / u) ≤ K * y + c0 := by
      dsimp only [WallNeedle.Δ_of]
      have hsup : univ.sup' univ_nonempty (WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old)) / (1 / u) ≤
          K * y + ε + lam0 / a := by
        rw [div_le_iff₀ (div_pos one_pos hu_pos)]
        exact Finset.sup'_le _ _ (fun i _ => (div_le_iff₀ (div_pos one_pos hu_pos)).mp (hI_bd i).2)
      have hinf : -lo ≤ univ.inf' univ_nonempty (WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old)) / (1 / u) := by
        rw [le_div_iff₀ (div_pos one_pos hu_pos)]
        exact Finset.le_inf' _ _ (fun i _ => (le_div_iff₀ (div_pos one_pos hu_pos)).mp (hI_bd i).1)
      rw [sub_div]; linarith only [hsup, hinf, hlo_ub]
    have hΔ_nn : 0 ≤ WallNeedle.Δ_of a b h c e k s t lam x_old w (Dn_old / Nn_old) / (1 / u) := by
      dsimp only [WallNeedle.Δ_of]
      refine div_nonneg ?_ (div_pos one_pos hu_pos).le
      linarith [Finset.inf'_le (WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old)) (mem_univ (1 : Fin 7)),
                Finset.le_sup' (WallNeedle.Ival a b h c e k s t lam x_old w (Dn_old / Nn_old)) (mem_univ (1 : Fin 7))]
    have hΔ_eq : WallNeedle.Δ_of a b h c e k s t lam x_old w (Dn_old / Nn_old) =
        (1 / u) * (WallNeedle.Δ_of a b h c e k s t lam x_old w (Dn_old / Nn_old) / (1 / u)) := by
      field_simp [hu_pos.ne']
    have hsqrt_le : √Nn * (K * y + c0) ≤ (K * l + c0) / √a := by
      have hc0_nn : 0 ≤ c0 := by rcases hcase with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> norm_num
      have h1 : √Nn * y = l * √w := by
        dsimp only [l]; rw [Real.sqrt_div hNn_pos.le]; field_simp [(Real.sqrt_pos.2 hw_pos).ne']
      have h2 : √Nn ≤ √w := Real.sqrt_le_sqrt hN_le_w
      have h3 : √w ≤ 1 / √a := by
        have := Real.sqrt_le_sqrt hw_ub
        rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at this
      calc √Nn * (K * y + c0) = K * (√Nn * y) + c0 * √Nn := by ring
        _ = K * (l * √w) + c0 * √Nn := by rw [h1]
        _ ≤ K * (l * √w) + c0 * √w := by nlinarith only [h2, hc0_nn]
        _ = (K * l + c0) * √w := by ring
        _ ≤ (K * l + c0) * (1 / √a) := mul_le_mul_of_nonneg_left h3 (by nlinarith only [hK_lo, hl_pos, hc0_nn])
        _ = (K * l + c0) / √a := by ring
    rw [hΔ_eq, ← mul_assoc]
    exact le_trans (mul_le_mul hpre hΔ_bd hΔ_nn (Real.sqrt_nonneg Nn)) hsqrt_le
  exact hμ_bd

set_option maxHeartbeats 1000000 in
/-- Outer `ρ` lower bound (a block of `a28_needle_close`). -/
private lemma a28n_rho :
    ∀ (x : Fin 7 → Euc(3)),
    ∀ (a : ℝ),
    ∀ (c : ℝ),
    ∀ (e : ℝ),
    ∀ (k : ℝ),
    ∀ (s : ℝ),
    ∀ (nu : ℝ),
    ∀ (w : ℝ),
    ∀ (x_ : ℝ),
    ∀ (Dn : ℝ),
    ∀ (Ln : ℝ),
    ∀ (pn : ℝ),
    (28 ≤ a) →
    (1 < s) →
    (0 < pn) →
    (8931 / 10000 * w < Dn) →
    (0 < w) →
    (w ≤ 1 / a) →
    (x_ ≤ w) →
    let YY : ℝ := ⟪x 5 - x 1, x 5 - x 1⟫
    (0 < YY) →
    let X : Euc(3) := x 4 - x 1
    let Y_v : Euc(3) := x 5 - x 1
    let P : Euc(3) := x 3 - x 4
    (pn = ⟪P, P⟫ / YY) →
    (0 < ⟪X, P⟫ / YY) →
    let g : ℝ := 1 + c - k
    let ε : ℝ := 1 / (s - 1)
    (ε < 79 / 1000) →
    let u : ℝ := g * ε
    let E : ℝ := e / u
    (x_ = (s - 1) * nu + E) →
    (0 < a) →
    (0 < ε) →
    (0 < E) →
    (⟪X, Y_v⟫ = nu * YY) →
    (⟪P, Y_v⟫ = w * YY) →
    (⟪Y_v, P⟫ = w * YY) →
    (Ln + w ^ 2 = pn) →
    (0 < Ln) →
    (Dn ≤ Ln) →
    let ρ_lo : ℝ := 1 / (194 / 1000 * √a)
    (ρ_lo ≤ √(⟪Y_v - X - (⟪Y_v - X, P⟫ / ⟪P, P⟫) • P, Y_v - X - (⟪Y_v - X, P⟫ / ⟪P, P⟫) • P⟫ / YY)) := by
  intro x a c e k s nu w x_ Dn Ln pn ha28 hs1 hpn_pos hD_lb hw_pos hw_ub hx_le_w YY hYY_pos X Y_v P hpn_eq hXP_pos g ε hε_lt u E hx_def ha_pos hε_pos hE_pos hXY hPY hYP hLn_eq_p hLn_pos hD_le_L ρ_lo
  have hρ_bd : ρ_lo ≤
      √(⟪(Y_v - X) - (⟪Y_v - X, P⟫ / ⟪P, P⟫) • P, (Y_v - X) - (⟪Y_v - X, P⟫ / ⟪P, P⟫) • P⟫ / YY) := by
    have hPP : ⟪P, P⟫ = pn * YY := by rw [hpn_eq]; exact (div_mul_cancel₀ _ hYY_pos.ne').symm
    set n0_raw := Y_v - (w / pn) • P
    have hn0P : ⟪n0_raw, P⟫ = 0 := by
      dsimp only [n0_raw]; rw [inner_sub_left, real_inner_smul_left, hYP, hPP]
      field_simp [hpn_pos.ne']; ring
    have hYY_eq : ⟪Y_v, Y_v⟫ = YY := rfl
    have hn0_sq : ⟪n0_raw, n0_raw⟫ = (Ln / pn) * YY := by
      have h1 : ⟪Y_v - (w / pn) • P, Y_v - (w / pn) • P⟫ =
          ⟪Y_v, Y_v⟫ - 2 * (w / pn) * ⟪Y_v, P⟫ + (w / pn) ^ 2 * ⟪P, P⟫ := by
        have e1 := @inner_sub_left ℝ _ _ _ _ Y_v ((w / pn) • P) (Y_v - (w / pn) • P)
        have e2 := @inner_sub_right ℝ _ _ _ _ Y_v Y_v ((w / pn) • P)
        have e3 := @inner_sub_right ℝ _ _ _ _ P Y_v ((w / pn) • P)
        rw [e1, e2, real_inner_smul_left, e3, real_inner_smul_right, real_inner_smul_right, hPY, hYP]
        ring
      change ⟪Y_v - (w / pn) • P, Y_v - (w / pn) • P⟫ = (Ln / pn) * YY
      rw [h1, hYY_eq, hYP, hPP]; field_simp [hpn_pos.ne']; rw [← hLn_eq_p]; ring
    set perp := (Y_v - X) - (⟪Y_v - X, P⟫ / ⟪P, P⟫) • P
    have hdot : ⟪n0_raw, perp⟫ = (Ln / pn - nu) * YY + (w / pn) * ⟪X, P⟫ := by
      dsimp only [perp]; rw [inner_sub_right, real_inner_smul_right, hn0P, mul_zero, sub_zero]
      change ⟪Y_v - (w / pn) • P, Y_v - X⟫ = _
      have e1 := @inner_sub_left ℝ _ _ _ _ Y_v ((w / pn) • P) (Y_v - X)
      have e2 := @inner_sub_right ℝ _ _ _ _ Y_v Y_v X
      have e3 := @inner_sub_right ℝ _ _ _ _ P Y_v X
      have hYX : ⟪Y_v, X⟫ = nu * YY := by rw [real_inner_comm]; exact hXY
      rw [e1, e2, real_inner_smul_left, e3, hYY_eq, hYX, hPY, real_inner_comm P X]
      field_simp [hpn_pos.ne']; rw [← hLn_eq_p]; ring
    have hnu_ub : nu ≤ ε / a := by
      have hnu_eq : nu = ε * (x_ - E) := by
        dsimp only [ε]; rw [hx_def]; field_simp [(by linarith only [hs1] : s - 1 ≠ 0)]; ring
      rw [hnu_eq]; have := mul_le_mul_of_nonneg_left (le_trans (by linarith only [hE_pos] : x_ - E ≤ x_) (le_trans hx_le_w hw_ub)) hε_pos.le
      have heq : ε * (1 / a) = ε / a := by ring
      linarith only [this, heq]
    have hLp_lb : 1 / (1 + 1 / ((893 : ℝ) / 1000 * a)) ≤ Ln / pn := by
      rw [div_le_div_iff₀ (by positivity) hpn_pos, one_mul, ← hLn_eq_p]
      have hw2_L : w ^ 2 ≤ 1 / ((893 : ℝ) / 1000 * a) * Ln := by
        have h1 : w ≤ 1 / a := hw_ub
        have h2 : (893 : ℝ) / 1000 * w ≤ Ln := le_trans (by linarith only [hD_lb, hw_pos]) hD_le_L
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        calc w ^ 2 * ((893 : ℝ) / 1000 * a) = (a * w) * ((893 : ℝ) / 1000 * w) := by ring
          _ ≤ 1 * ((893 : ℝ) / 1000 * w) := by
              have haw : a * w ≤ 1 := by rwa [le_div_iff₀ ha_pos, mul_comm] at hw_ub
              exact mul_le_mul_of_nonneg_right haw (by positivity)
          _ ≤ Ln := by linarith only [h2]
      linarith only [hw2_L]
    have hCS : ⟪n0_raw, perp⟫ ^ 2 ≤ ⟪n0_raw, n0_raw⟫ * ⟪perp, perp⟫ := by
      rw [sq]; exact real_inner_mul_inner_self_le n0_raw perp
    have hLp_pos : 0 < Ln / pn := div_pos hLn_pos hpn_pos
    have hLp_nn : 0 ≤ Ln / pn - nu := by
      have : ε / a < 1 / 2 := by rw [div_lt_iff₀ ha_pos]; nlinarith only [hε_lt, ha28]
      have : (1 : ℝ) / 2 < Ln / pn := by
        have h1 : 1 / ((893 : ℝ) / 1000 * a) < 1 := by rw [div_lt_one (by positivity)]; nlinarith only [ha28]
        exact lt_of_lt_of_le (by rw [lt_div_iff₀ (by positivity)]; linarith only [h1]) hLp_lb
      linarith only [‹ε / a < 1 / 2›, ‹(1 : ℝ) / 2 < Ln / pn›, hnu_ub]
    have hdot_lb : (Ln / pn - nu) * YY ≤ ⟪n0_raw, perp⟫ := by
      rw [hdot]
      have : 0 ≤ (w / pn) * ⟪X, P⟫ := mul_nonneg (div_nonneg hw_pos.le hpn_pos.le)
        (by have := mul_pos hXP_pos hYY_pos; rw [div_mul_cancel₀ _ hYY_pos.ne'] at this; linarith only [this])
      linarith only [this]
    have hsq_lb : ρ_lo ^ 2 ≤ ⟪perp, perp⟫ / YY := by
      have h1 : ((Ln / pn - nu) * YY) ^ 2 ≤ ((Ln / pn) * YY) * ⟪perp, perp⟫ := by
        rw [← hn0_sq]
        exact le_trans (pow_le_pow_left₀ (mul_nonneg hLp_nn hYY_pos.le) hdot_lb 2) hCS
      have h2 : (Ln / pn - nu) ^ 2 ≤ (Ln / pn) * (⟪perp, perp⟫ / YY) := by
        have h3 : ((Ln / pn - nu) ^ 2) * (YY * YY) ≤ ((Ln / pn) * (⟪perp, perp⟫ / YY)) * (YY * YY) := by
          have hl : ((Ln / pn - nu) ^ 2) * (YY * YY) = ((Ln / pn - nu) * YY) ^ 2 := by ring
          have hr : ((Ln / pn) * (⟪perp, perp⟫ / YY)) * (YY * YY) = ((Ln / pn) * YY) * ⟪perp, perp⟫ := by
            field_simp [hYY_pos.ne']
          linarith only [h1, hl, hr]
        exact le_of_mul_le_mul_right h3 (mul_pos hYY_pos hYY_pos)
      have hρ_sq : ρ_lo ^ 2 = 1 / (((194 : ℝ) / 1000) ^ 2 * a) := by
        dsimp only [ρ_lo]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt ha_pos.le]
      have h3 : ρ_lo ^ 2 * (Ln / pn) ≤ (Ln / pn - nu) ^ 2 := by
        rw [hρ_sq]
        have hLp_96 : (96 : ℝ) / 100 ≤ Ln / pn := by
          refine le_trans ?_ hLp_lb
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 100) (by positivity)]
          have : 1 / ((893 : ℝ) / 1000 * a) ≤ 1 / ((893 : ℝ) / 1000 * 28) :=
            one_div_le_one_div_of_le (by norm_num) (by nlinarith only [ha28])
          nlinarith only [this]
        have hsub : ((996 : ℝ) / 1000) * (Ln / pn) ≤ Ln / pn - nu := by
          have hεa : ε / a < (79 : ℝ) / 1000 / 28 := by
            rw [div_lt_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 28)]
            nlinarith only [hε_lt, ha28, hε_pos]
          nlinarith only [hnu_ub, hεa, hLp_96]
        have hnum_lb : ((996 : ℝ) / 1000) ^ 2 * (Ln / pn) ^ 2 ≤ (Ln / pn - nu) ^ 2 := by
          have hsq' := pow_le_pow_left₀ (by positivity) hsub 2
          have hl : (((996 : ℝ) / 1000) * (Ln / pn)) ^ 2 = ((996 : ℝ) / 1000) ^ 2 * (Ln / pn) ^ 2 := by ring
          linarith only [hsq', hl]
        have hρ_cmp : 1 / (((194 : ℝ) / 1000) ^ 2 * a) ≤ ((996 : ℝ) / 1000) ^ 2 * (Ln / pn) := by
          have h4' : 1 / (((194 : ℝ) / 1000) ^ 2 * a) ≤ 1 / (((194 : ℝ) / 1000) ^ 2 * 28) :=
            one_div_le_one_div_of_le (by norm_num) (by nlinarith only [ha28])
          have h5' : 1 / (((194 : ℝ) / 1000) ^ 2 * 28) ≤ ((996 : ℝ) / 1000) ^ 2 * ((96 : ℝ) / 100) := by
            norm_num
          nlinarith only [h4', h5', hLp_96]
        have h5' := mul_le_mul_of_nonneg_right hρ_cmp hLp_pos.le
        have heq : ((996 : ℝ) / 1000) ^ 2 * (Ln / pn) * (Ln / pn) = ((996 : ℝ) / 1000) ^ 2 * (Ln / pn) ^ 2 := by ring
        linarith only [h5', heq, hnum_lb]
      exact le_of_mul_le_mul_left (by linarith only [h3, h2]) hLp_pos
    exact Real.le_sqrt_of_sq_le hsq_lb
  exact hρ_bd

set_option maxHeartbeats 1000000 in
/-- Outer projection `q / p` (a block of `a28_needle_close`). -/
private lemma a28n_qp :
    ∀ (x : Fin 7 → Euc(3)),
    ∀ (a : ℝ),
    ∀ (h : ℝ),
    ∀ (c : ℝ),
    ∀ (e : ℝ),
    ∀ (k : ℝ),
    ∀ (s : ℝ),
    ∀ (nu : ℝ),
    ∀ (v : ℝ),
    ∀ (w : ℝ),
    ∀ (x_ : ℝ),
    ∀ (Nn : ℝ),
    ∀ (Dn : ℝ),
    ∀ (Ln : ℝ),
    ∀ (pn : ℝ),
    ∀ (qn : ℝ),
    (1 < s) →
    (0 < pn) →
    (Nn ≤ w) →
    (0 < w) →
    (x_ ≤ w) →
    let YY : ℝ := ⟪x 5 - x 1, x 5 - x 1⟫
    (0 < YY) →
    let X : Euc(3) := x 4 - x 1
    let Y_v : Euc(3) := x 5 - x 1
    let P : Euc(3) := x 3 - x 4
    (0 < ⟪X, P⟫ / YY) →
    (qn = ⟪Y_v - X, P⟫ / YY) →
    let g : ℝ := 1 + c - k
    let ε : ℝ := 1 / (s - 1)
    (ε < 79 / 1000) →
    let u : ℝ := g * ε
    let r : ℝ := (a - h) * ε
    let R : ℝ := r / h
    (1 < R) →
    (R < 326 / 100) →
    (Dn ≤ R * Nn) →
    (R * Dn ≤ Ln) →
    let E : ℝ := e / u
    (x_ = (s - 1) * nu + E) →
    let lam0 : ℝ := 1 + ε
    ((1 - v) * w / lam0 ≤ Dn) →
    let x_old : ℝ := g * nu + e
    let B_old : Euc(3) := g • X + e • Y_v - x_old • Y_v
    let H_old : Euc(3) := P - w • Y_v
    let Dn_old : ℝ := ⟪B_old, H_old⟫ / YY
    (0 < ε) →
    (0 < g) →
    (0 < E) →
    (0 < 1 + ε) →
    (v ≤ 1 / 28) →
    (w ≤ 1 / 28) →
    (0 < 1 - v) →
    (⟪X, Y_v⟫ = nu * YY) →
    (⟪Y_v, P⟫ = w * YY) →
    (Ln ≤ pn) →
    (Dn_old = u * Dn) →
    (0 < qn / pn) ∧ (qn / pn < 112 / 100 / R) := by
  intro x a h c e k s nu v w x_ Nn Dn Ln pn qn hs1 hpn_pos hN_le_w hw_pos hx_le_w YY hYY_pos X Y_v P hXP_pos hqn_eq g ε hε_lt u r R hR1 hR_lt hD_le_RN hRD_le_L E hx_def lam0 hD_lb_ex x_old B_old H_old Dn_old hε_pos hg_pos hE_pos h1ε_pos hv_28 hw_28 h1mv_pos hXY hYP hL_le_p hDn_old
  have hXP_eq : ⟪X, P⟫ / YY = ε * (Dn + (x_ - E) * w) := by
    have hXB : X = (1 / g) • B_old + nu • Y_v := by
      dsimp only [B_old, x_old]
      rw [smul_sub, smul_add, smul_smul, one_div_mul_cancel hg_pos.ne', one_smul, smul_smul, smul_smul]
      have hcoef : (1 / g) * e - (1 / g) * (g * nu + e) + nu = 0 := by field_simp [hg_pos.ne']; ring
      have h0 : ((1 / g) * e) • Y_v - ((1 / g) * (g * nu + e)) • Y_v + nu • Y_v = 0 := by
        rw [← sub_smul, ← add_smul, hcoef, zero_smul]
      calc X = X + 0 := (add_zero X).symm
        _ = X + (((1 / g) * e) • Y_v - ((1 / g) * (g * nu + e)) • Y_v + nu • Y_v) := by rw [← h0]
        _ = X + ((1 / g) * e) • Y_v - ((1 / g) * (g * nu + e)) • Y_v + nu • Y_v := by module
    have hBP : ⟪B_old, P⟫ = u * Dn * YY := by
      have hBY : ⟪B_old, Y_v⟫ = 0 := by
        dsimp only [B_old, x_old]
        rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_smul_left, hXY, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
      rw [show P = H_old + w • Y_v by dsimp only [H_old]; module,
          inner_add_right, real_inner_smul_right, hBY, mul_zero, add_zero]
      exact (div_eq_iff hYY_pos.ne').mp hDn_old
    have hnu_eq : nu = ε * (x_ - E) := by
      dsimp only [ε]; rw [hx_def]; field_simp [(by linarith only [hs1] : s - 1 ≠ 0)]; ring
    rw [hXB, inner_add_left, real_inner_smul_left, real_inner_smul_left, hBP, hYP, hnu_eq]
    dsimp only [u]; field_simp [hYY_pos.ne', hg_pos.ne']
  have hqn_eq' : qn = w - ⟪X, P⟫ / YY := by
    rw [hqn_eq, inner_sub_left, hYP]; field_simp [hYY_pos.ne']
  have hqn_pos : 0 < qn := by
    have hXP_ub : ⟪X, P⟫ / YY < w := by
      rw [hXP_eq]
      have h1 : Dn ≤ R * w := le_trans hD_le_RN (mul_le_mul_of_nonneg_left hN_le_w (by linarith only [hR1]))
      have h2 : (x_ - E) * w ≤ (1 / 28) * w := by
        have h1' : x_ - E ≤ 1 / 28 := le_trans (by linarith only [hE_pos]) (le_trans hx_le_w hw_28)
        exact mul_le_mul_of_nonneg_right h1' hw_pos.le
      have h3 : Dn + (x_ - E) * w < (326 / 100 + 1 / 28) * w := by
        nlinarith only [h1, h2, hR_lt, hw_pos]
      have h4 : ε * (Dn + (x_ - E) * w) < ((79 : ℝ) / 1000) * ((326 / 100 + 1 / 28) * w) := by
        nlinarith only [h3, hε_lt, hε_pos, hw_pos]
      linarith only [h4, hw_pos]
    linarith only [hqn_eq', hXP_ub]
  have hqp_pos : 0 < qn / pn := div_pos hqn_pos hpn_pos
  have hqp_ub : qn / pn < (112 : ℝ) / 100 / R := by
    have h1 : qn ≤ w := by rw [hqn_eq']; linarith only [hXP_pos]
    have h2 : (1 - v) * w / (1 + ε) * R ≤ pn :=
      le_trans (mul_le_mul_of_nonneg_right hD_lb_ex (by linarith only [hR1]))
        (le_trans (by linarith only [hRD_le_L]) hL_le_p)
    have h3 : 1 + ε < (112 : ℝ) / 100 * (1 - v) := by
      nlinarith only [hε_lt, hv_28]
    rw [div_lt_div_iff₀ hpn_pos (by linarith only [hR1])]
    have h4 : w * R < (112 : ℝ) / 100 * pn := by
      have h5 : (1 - v) * (w * R) ≤ (1 + ε) * pn := by
        have h5' : (1 - v) * (w * R) / (1 + ε) ≤ pn := by
          have : (1 - v) * w / (1 + ε) * R = (1 - v) * (w * R) / (1 + ε) := by ring
          linarith only [this, h2]
        have := (div_le_iff₀ h1ε_pos).mp h5'; linarith only [this]
      nlinarith only [h5, h3, h1mv_pos, hpn_pos]
    nlinarith only [h1, h4, hR1]
  exact ⟨hqp_pos, hqp_ub⟩

set_option maxHeartbeats 1000000 in
/-- The `Q` bounds (a block of `a28_needle_close`). -/
private lemma a28n_Q :
    ∀ (x : Fin 7 → Euc(3)),
    ∀ (a : ℝ),
    ∀ (b : ℝ),
    ∀ (h : ℝ),
    ∀ (c : ℝ),
    ∀ (e : ℝ),
    ∀ (k : ℝ),
    ∀ (s : ℝ),
    ∀ (nu : ℝ),
    ∀ (w : ℝ),
    ∀ (x_ : ℝ),
    ∀ (Nn : ℝ),
    ∀ (Dn : ℝ),
    ∀ (Ln : ℝ),
    ∀ (pn : ℝ),
    (0 < k) →
    (h < k) →
    (0 < Nn) →
    (0 < Dn) →
    (Nn ≤ Dn) →
    (0 < w) →
    (w ≤ 1 / a) →
    ∀ (K : ℝ),
    ∀ (d : ℝ),
    (K = max 1 k) →
    let YY : ℝ := ⟪x 5 - x 1, x 5 - x 1⟫
    let X : Euc(3) := x 4 - x 1
    let Y_v : Euc(3) := x 5 - x 1
    let P : Euc(3) := x 3 - x 4
    let g : ℝ := 1 + c - k
    let ε : ℝ := 1 / (s - 1)
    (ε < 79 / 1000) →
    let u : ℝ := g * ε
    let C : ℝ := (c - k) * ε
    let r : ℝ := (a - h) * ε
    let R : ℝ := r / h
    (1 < R) →
    (R < 326 / 100) →
    (R * Dn ≤ Ln) →
    (Ln ≤ R * Dn + ε * (R * Nn - Dn)) →
    let E : ℝ := e / u
    let δ : ℝ := 1 - b - r * E
    (0 ≤ δ) →
    let z : ℝ := 1 - δ - r * x_ + h * w
    (z ≤ 1 - δ) →
    let Ay : ℝ := k * w - C * x_ - ε * E
    ((k * R - C) * Dn + (k - h) * (Ln - R * Dn) ≤ (z - Ay) * w) →
    let y : ℝ := Dn / Nn
    (C - k * y < d) →
    let l : ℝ := y * √(Nn / w)
    let x_old : ℝ := g * nu + e
    let B_old : Euc(3) := g • X + e • Y_v - x_old • Y_v
    let H_old : Euc(3) := P - w • Y_v
    let Nn_old : ℝ := ⟪B_old, B_old⟫ / YY
    let Dn_old : ℝ := ⟪B_old, H_old⟫ / YY
    (0 < ε) →
    (0 < u) →
    (0 < 1 + ε) →
    (y ≤ R) →
    (0 < y) →
    (0 ≤ d) →
    (-d * w ≤ Ay) →
    (l ^ 2 = y * Dn / w) →
    (0 < l) →
    (l ≤ y) →
    (l < 326 / 100) →
    (0 < Ln) →
    (Ln ≤ pn) →
    (Nn_old = u ^ 2 * Nn) →
    (Dn_old = u * Dn) →
    (28 / 10 ≤ l → max 1 k ^ 2 * (Ln - Dn_old ^ 2 / Nn_old) ≤ (K * √(1 - l / (3274 / 1000))) ^ 2 * pn) ∧ (∀ {b_const : ℝ}, 0 < b_const → (1 + ε) * (1 + d / a + d * l) / k ≤ b_const → max 1 k ^ 2 * (Ln - Dn_old ^ 2 / Nn_old) ≤ (K * √(b_const / (l ^ 2 + b_const))) ^ 2 * pn) := by
  intro x a b h c e k s nu w x_ Nn Dn Ln pn hk_pos hhk hNn_pos hDn_pos hN_le_D hw_pos hw_ub K d hK_def YY X Y_v P g ε hε_lt u C r R hR1 hR_lt hRD_le_L hL_le_Rstar E δ hδ_nn z hz_le_1d Ay hOA_sc y hexc l x_old B_old H_old Nn_old Dn_old hε_pos hu_pos h1ε_pos hy_le_R hy_pos hd_nn hAy_lb hl_sq hl_pos hl_le_y hl_lt hLn_pos hL_le_p hNn_old hDn_old
  have hQ_hi : ∀ (hy28 : (28 : ℝ) / 10 ≤ l),
      (max (1 : ℝ) k) ^ 2 * (Ln - Dn_old ^ 2 / Nn_old) ≤
        (K * √(1 - l / ((3274 : ℝ) / 1000))) ^ 2 * pn := by
    intro hy28
    have hy_28 : (28 : ℝ) / 10 ≤ y := le_trans hy28 hl_le_y
    have hRstar_lt : R + ε * (R / y - 1) < (3274 : ℝ) / 1000 := by
      have h1 : R / y ≤ (326 : ℝ) / 100 / ((28 : ℝ) / 10) := by
        rw [div_le_div_iff₀ hy_pos (by norm_num : (0 : ℝ) < 28 / 10)]
        nlinarith only [hR_lt, hy_28, hR1]
      nlinarith only [hR_lt, h1, hε_lt, hε_pos, hR1]
    have hD2N : Dn_old ^ 2 / Nn_old = y * Dn := by
      rw [hDn_old, hNn_old]; dsimp only [y]; field_simp [hu_pos.ne', hNn_pos.ne']
    have hL_bd : Ln ≤ ((3274 : ℝ) / 1000) * Dn := by
      have hN_eq : Nn = Dn / y := by dsimp only [y]; field_simp [hNn_pos.ne', hDn_pos.ne']
      have h1 : R * Dn + ε * (R * Nn - Dn) = (R + ε * (R / y - 1)) * Dn := by
        rw [hN_eq]; field_simp [hy_pos.ne']
      exact le_trans hL_le_Rstar (by rw [h1]; exact mul_le_mul_of_nonneg_right hRstar_lt.le hDn_pos.le)
    have hsub : Ln - y * Dn ≤ (1 - l / ((3274 : ℝ) / 1000)) * pn := by
      have h1 : (y / ((3274 : ℝ) / 1000)) * Ln ≤ y * Dn := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 3274 / 1000)]
        have := mul_le_mul_of_nonneg_left hL_bd hy_pos.le; linarith only [this]
      have h2 : Ln - y * Dn ≤ (1 - y / ((3274 : ℝ) / 1000)) * Ln := by linarith only [h1]
      have h3 : (1 - y / ((3274 : ℝ) / 1000)) * Ln ≤ (1 - l / ((3274 : ℝ) / 1000)) * pn :=
        mul_le_mul (by linarith only [hl_le_y]) hL_le_p hLn_pos.le (by linarith only [hl_lt])
      exact le_trans h2 h3
    rw [hD2N, ← hK_def, mul_pow, Real.sq_sqrt (by linarith only [hl_lt]), mul_assoc]
    exact mul_le_mul_of_nonneg_left hsub (sq_nonneg K)
  -- Helper: b(l) bound (26)-(27)
  have hQ_bl : ∀ {b_const : ℝ}, 0 < b_const →
      (1 + ε) * (1 + d / a + d * l) / k ≤ b_const →
      (max (1 : ℝ) k) ^ 2 * (Ln - Dn_old ^ 2 / Nn_old) ≤
        (K * √(b_const / (l ^ 2 + b_const))) ^ 2 * pn := by
    intro b_const hb_pos hbl_le
    have hD2N : Dn_old ^ 2 / Nn_old = y * Dn := by
      rw [hDn_old, hNn_old]; dsimp only [y]; field_simp [hu_pos.ne', hNn_pos.ne']
    have hzA_ub : z - Ay ≤ 1 + d * w := by
      have : -d * w ≤ Ay := hAy_lb
      linarith only [hz_le_1d, hδ_nn, this]
    have hkRy : k * (R - y) * Dn ≤ (1 + d * w) * w + d * Dn := by
      have h1 : (k * R - C) * Dn + (k - h) * (Ln - R * Dn) ≤ (z - Ay) * w := hOA_sc
      have h2 : 0 ≤ (k - h) * (Ln - R * Dn) := mul_nonneg (by linarith only [hhk]) (by linarith only [hRD_le_L])
      have h3 : k * (R - y) * Dn = (k * R - C) * Dn + (C - k * y) * Dn := by ring
      have h4 : (C - k * y) * Dn ≤ d * Dn := mul_le_mul_of_nonneg_right hexc.le hDn_pos.le
      have h5 := mul_le_mul_of_nonneg_right hzA_ub hw_pos.le
      linarith only [h1, h2, h3, h4, h5]
    have hL_yD : Ln - y * Dn ≤ (1 + ε) * (R - y) * Dn := by
      have h1 : Ln - y * Dn ≤ (R - y) * Dn + ε * (R * Nn - Dn) := by linarith only [hL_le_Rstar]
      have h2 : R * Nn - Dn = (R - y) * Nn := by dsimp only [y]; field_simp [hNn_pos.ne']
      have h3 : ε * ((R - y) * Nn) ≤ ε * ((R - y) * Dn) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN_le_D (by linarith only [hy_le_R])) hε_pos.le
      calc Ln - y * Dn ≤ (R - y) * Dn + ε * (R * Nn - Dn) := h1
        _ = (R - y) * Dn + ε * ((R - y) * Nn) := by rw [h2]
        _ ≤ (R - y) * Dn + ε * ((R - y) * Dn) := add_le_add_right h3 _
        _ = (1 + ε) * (R - y) * Dn := by ring
    have hDw_le_l : Dn / w ≤ l := by
      have h1 : Dn / w = l ^ 2 / y := by rw [hl_sq]; field_simp [hy_pos.ne', hw_pos.ne']
      rw [h1, div_le_iff₀ hy_pos]
      have := mul_le_mul_of_nonneg_left hl_le_y hl_pos.le
      linarith only [this, sq l]
    have hL_yD_bl : Ln - y * Dn ≤ b_const * w := by
      have h1 : (R - y) * Dn ≤ (1 + d / a + d * l) / k * w := by
        have hdw : d * w ≤ d / a := by
          have := mul_le_mul_of_nonneg_left hw_ub hd_nn
          have heq : d * (1 / a) = d / a := by ring
          linarith only [this, heq]
        have hdD : d * Dn ≤ d * l * w := by
          have := mul_le_mul_of_nonneg_left hDw_le_l hd_nn
          have h2 := mul_le_mul_of_nonneg_right this hw_pos.le
          have hl : d * (Dn / w) * w = d * Dn := by field_simp [hw_pos.ne']
          linarith only [h2, hl]
        have hsum : k * ((R - y) * Dn) ≤ (1 + d / a + d * l) * w := by
          nlinarith only [hkRy, hdw, hdD, hw_pos]
        rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]; linarith only [hsum]
      have h2 := mul_le_mul_of_nonneg_left h1 h1ε_pos.le
      have h3 := mul_le_mul_of_nonneg_right hbl_le hw_pos.le
      have heq : (1 + ε) * ((1 + d / a + d * l) / k * w) = (1 + ε) * (1 + d / a + d * l) / k * w := by ring
      linarith only [hL_yD, h2, h3, heq]
    have hsub : Ln - y * Dn ≤ b_const / (l ^ 2 + b_const) * pn := by
      have hyD : y * Dn = l ^ 2 * w := by rw [hl_sq]; field_simp [hw_pos.ne']
      have h1 : Ln - y * Dn ≤ b_const / (l ^ 2 + b_const) * Ln := by
        have hpos_d : 0 < l ^ 2 + b_const := by positivity
        rw [show b_const / (l ^ 2 + b_const) * Ln = (b_const * Ln) / (l ^ 2 + b_const) by ring,
            le_div_iff₀ hpos_d]
        have h2 : (Ln - y * Dn) * l ^ 2 ≤ b_const * (y * Dn) :=
          calc (Ln - y * Dn) * l ^ 2 ≤ (b_const * w) * l ^ 2 :=
                mul_le_mul_of_nonneg_right hL_yD_bl (sq_nonneg l)
            _ = b_const * (l ^ 2 * w) := by ring
            _ = b_const * (y * Dn) := by rw [← hyD]
        calc (Ln - y * Dn) * (l ^ 2 + b_const)
            = (Ln - y * Dn) * l ^ 2 + (Ln - y * Dn) * b_const := by ring
          _ ≤ b_const * (y * Dn) + (Ln - y * Dn) * b_const := add_le_add_left h2 _
          _ = b_const * Ln := by ring
      exact le_trans h1 (mul_le_mul_of_nonneg_left hL_le_p (by positivity))
    rw [hD2N, ← hK_def, mul_pow, Real.sq_sqrt (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left hsub (sq_nonneg K)
  exact ⟨hQ_hi, hQ_bl⟩

set_option maxHeartbeats 1000000 in
/-- Branch `R < 1.12` (a block of `a28_needle_close`). -/
private lemma a28n_smallR :
    ∀ (x : Fin 7 → Euc(3)),
    ∀ (a : ℝ),
    ∀ (h : ℝ),
    ∀ (c : ℝ),
    ∀ (e : ℝ),
    ∀ (k : ℝ),
    ∀ (s : ℝ),
    ∀ (nu : ℝ),
    ∀ (w : ℝ),
    ∀ (Nn : ℝ),
    ∀ (Dn : ℝ),
    ∀ (Ln : ℝ),
    ∀ (pn : ℝ),
    ∀ (qn : ℝ),
    (0 < Nn) →
    (0 < Dn) →
    (0 < pn) →
    (Nn ≤ Dn) →
    ∀ (K : ℝ),
    ∀ (d : ℝ),
    ∀ (c0 : ℝ),
    (K = max 1 k) →
    (k < 1 ∧ K = 1 ∧ d = 79 / 1000 ∧ c0 = 201 / 1000 ∨ 1 ≤ k ∧ K ≤ 1038 / 1000 ∧ d = 11 / 1000 ∧ c0 = 160 / 1000) →
    let YY : ℝ := ⟪x 5 - x 1, x 5 - x 1⟫
    let X : Euc(3) := x 4 - x 1
    let Y_v : Euc(3) := x 5 - x 1
    let P : Euc(3) := x 3 - x 4
    let g : ℝ := 1 + c - k
    let ε : ℝ := 1 / (s - 1)
    (ε < 79 / 1000) →
    let u : ℝ := g * ε
    let r : ℝ := (a - h) * ε
    let R : ℝ := r / h
    (1 < R) →
    (Ln ≤ R * Dn + ε * (R * Nn - Dn)) →
    let y : ℝ := Dn / Nn
    let l : ℝ := y * √(Nn / w)
    let x_old : ℝ := g * nu + e
    let B_old : Euc(3) := g • X + e • Y_v - x_old • Y_v
    let H_old : Euc(3) := P - w • Y_v
    let Nn_old : ℝ := ⟪B_old, B_old⟫ / YY
    let Dn_old : ℝ := ⟪B_old, H_old⟫ / YY
    (0 < ε) →
    (0 < u) →
    (1 ≤ y) →
    (y ≤ R) →
    (1 ≤ K) →
    (0 < l) →
    (l ≤ y) →
    (Ln ≤ pn) →
    (Nn_old = u ^ 2 * Nn) →
    (Dn_old = u * Dn) →
    (0 < qn / pn) →
    (qn / pn < 112 / 100 / R) →
    (∀ {w_fac E_fac : ℝ}, 0 ≤ w_fac → 1 ≤ E_fac → max 1 k ^ 2 * (Ln - Dn_old ^ 2 / Nn_old) ≤ w_fac ^ 2 * pn → max 1 (qn / pn) - min 0 (qn / pn) ≤ E_fac → w_fac + 194 / 1000 * E_fac * (K * l + c0) < 1 → False) →
    (R < 112 / 100) →
    False := by
  intro x a h c e k s nu w Nn Dn Ln pn qn hNn_pos hDn_pos hpn_pos hN_le_D K d c0 hK_def hcase YY X Y_v P g ε hε_lt u r R hR1 hL_le_Rstar y l x_old B_old H_old Nn_old Dn_old hε_pos hu_pos hy_ge1 hy_le_R hK_lo hl_pos hl_le_y hL_le_p hNn_old hDn_old hqp_pos hqp_ub finish hR112
  · have hE_small : max 1 (qn / pn) - min 0 (qn / pn) ≤ (112 : ℝ) / 100 := by
      have hqp_112 : qn / pn ≤ (112 : ℝ) / 100 := by
        have h1 : (112 : ℝ) / 100 / R ≤ (112 : ℝ) / 100 :=
          div_le_self (by norm_num) hR1.le
        linarith only [hqp_ub, h1]
      have hmin : min 0 (qn / pn) = 0 := min_eq_left hqp_pos.le
      have hmax : max 1 (qn / pn) ≤ (112 : ℝ) / 100 := max_le (by norm_num) hqp_112
      linarith only [hmin, hmax]
    have hK_le : K ≤ (1038 : ℝ) / 1000 := by
      rcases hcase with ⟨_, rfl, _, _⟩ | ⟨_, hK, _, _⟩ <;> linarith
    have hc0_le : c0 ≤ (201 : ℝ) / 1000 := by
      rcases hcase with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> norm_num
    have hQ_small : (max (1 : ℝ) k) ^ 2 * (Ln - Dn_old ^ 2 / Nn_old) ≤
        ((1038 : ℝ) / 1000 * √(1 - 1 / ((113 : ℝ) / 100))) ^ 2 * pn := by
      have hD2N : Dn_old ^ 2 / Nn_old = y * Dn := by
        rw [hDn_old, hNn_old]; dsimp only [y]; field_simp [hu_pos.ne', hNn_pos.ne']
      have hRstar_113 : R + ε * (R - 1) ≤ (113 : ℝ) / 100 := by
        nlinarith only [hR112, hR1, hε_lt, hε_pos]
      have hL_bd : Ln ≤ ((113 : ℝ) / 100) * Dn := by
        have h1 : R * Dn + ε * (R * Nn - Dn) ≤ (R + ε * (R - 1)) * Dn := by
          have := mul_le_mul_of_nonneg_left hN_le_D (mul_nonneg hε_pos.le (by linarith only [hR1]))
          linarith only [this]
        exact le_trans hL_le_Rstar (le_trans h1 (mul_le_mul_of_nonneg_right hRstar_113 hDn_pos.le))
      have hsub : Ln - y * Dn ≤ (1 - 1 / ((113 : ℝ) / 100)) * pn := by
        have h1 : (1 / ((113 : ℝ) / 100)) * Ln ≤ Dn := by
          rw [one_div_mul_eq_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 113 / 100)]; linarith only [hL_bd]
        have h2 : Dn ≤ y * Dn := by nlinarith only [hy_ge1, hDn_pos]
        have h3 : Ln - y * Dn ≤ (1 - 1 / ((113 : ℝ) / 100)) * Ln := by linarith only [h1, h2]
        exact le_trans h3 (mul_le_mul_of_nonneg_left hL_le_p (by norm_num))
      rw [hD2N, ← hK_def, mul_pow, Real.sq_sqrt (by norm_num), mul_assoc]
      have hK2 : K ^ 2 ≤ ((1038 : ℝ) / 1000) ^ 2 := pow_le_pow_left₀ (by linarith only [hK_lo]) hK_le 2
      exact le_trans (mul_le_mul_of_nonneg_left hsub (sq_nonneg K))
        (mul_le_mul_of_nonneg_right hK2 (mul_nonneg (by norm_num) hpn_pos.le))
    have hgap := a28_gap_smallR (l := l) (le_trans hl_le_y (le_trans hy_le_R hR112.le))
    exact finish (by positivity) (by norm_num) hQ_small hE_small (by
      nlinarith only [hgap, hK_le, hc0_le, hl_pos])

set_option maxHeartbeats 1000000 in
/-- Branch `R ≥ 1.12` (a block of `a28_needle_close`). -/
private lemma a28n_bigR :
    ∀ (x : Fin 7 → Euc(3)),
    ∀ (a : ℝ),
    ∀ (h : ℝ),
    ∀ (c : ℝ),
    ∀ (e : ℝ),
    ∀ (k : ℝ),
    ∀ (s : ℝ),
    ∀ (nu : ℝ),
    ∀ (w : ℝ),
    ∀ (Nn : ℝ),
    ∀ (Dn : ℝ),
    ∀ (Ln : ℝ),
    ∀ (pn : ℝ),
    ∀ (qn : ℝ),
    (28 ≤ a) →
    (0 < k) →
    ∀ (K : ℝ),
    (1 ≤ K) →
    ∀ (d : ℝ),
    ∀ (c0 : ℝ),
    (884 / 1000 < k) →
    (k < 1 ∧ K = 1 ∧ d = 79 / 1000 ∧ c0 = 201 / 1000 ∨ 1 ≤ k ∧ K ≤ 1038 / 1000 ∧ d = 11 / 1000 ∧ c0 = 160 / 1000) →
    let YY : ℝ := ⟪x 5 - x 1, x 5 - x 1⟫
    let X : Euc(3) := x 4 - x 1
    let Y_v : Euc(3) := x 5 - x 1
    let P : Euc(3) := x 3 - x 4
    let g : ℝ := 1 + c - k
    let ε : ℝ := 1 / (s - 1)
    (ε < 79 / 1000) →
    let r : ℝ := (a - h) * ε
    let R : ℝ := r / h
    (1 < R) →
    let y : ℝ := Dn / Nn
    let l : ℝ := y * √(Nn / w)
    let x_old : ℝ := g * nu + e
    let B_old : Euc(3) := g • X + e • Y_v - x_old • Y_v
    let H_old : Euc(3) := P - w • Y_v
    let Nn_old : ℝ := ⟪B_old, B_old⟫ / YY
    let Dn_old : ℝ := ⟪B_old, H_old⟫ / YY
    (0 < a) →
    (0 < ε) →
    (0 < l) →
    (945 / 1000 < l) →
    (l < 326 / 100) →
    (0 < qn / pn) →
    (qn / pn < 112 / 100 / R) →
    (∀ {w_fac E_fac : ℝ}, 0 ≤ w_fac → 1 ≤ E_fac → max 1 k ^ 2 * (Ln - Dn_old ^ 2 / Nn_old) ≤ w_fac ^ 2 * pn → max 1 (qn / pn) - min 0 (qn / pn) ≤ E_fac → w_fac + 194 / 1000 * E_fac * (K * l + c0) < 1 → False) →
    (28 / 10 ≤ l → max 1 k ^ 2 * (Ln - Dn_old ^ 2 / Nn_old) ≤ (K * √(1 - l / (3274 / 1000))) ^ 2 * pn) →
    (∀ {b_const : ℝ}, 0 < b_const → (1 + ε) * (1 + d / a + d * l) / k ≤ b_const → max 1 k ^ 2 * (Ln - Dn_old ^ 2 / Nn_old) ≤ (K * √(b_const / (l ^ 2 + b_const))) ^ 2 * pn) →
    (¬R < 112 / 100) →
    False := by
  intro x a h c e k s nu w Nn Dn Ln pn qn ha28 hk_pos K hK_lo d c0 hk_gt hcase YY X Y_v P g ε hε_lt r R hR1 y l x_old B_old H_old Nn_old Dn_old ha_pos hε_pos hl_pos hl_gt hl_lt hqp_pos hqp_ub finish hQ_hi hQ_bl hR112
  · -- Main branch: R ≥ 1.12 ⇒ q/p < 1 ⇒ E_fac = 1!
    push Not at hR112
    have hE_1 : max 1 (qn / pn) - min 0 (qn / pn) ≤ 1 := by
      have hqp_lt1 : qn / pn < 1 := lt_of_lt_of_le hqp_ub ((div_le_one (by linarith only [hR1])).mpr hR112)
      rw [max_eq_left hqp_lt1.le, min_eq_left hqp_pos.le]; norm_num
    rcases hcase with ⟨hk1, rfl, rfl, rfl⟩ | ⟨hk1, hK_hi, rfl, rfl⟩
    · -- k < 1, K = 1, d = 0.079, c0 = 0.201
      have hg := a28_gap_lt hl_gt.le (by linarith only [hl_lt])
      by_cases hl12 : l ≤ (12 : ℝ) / 10
      · have hbl : (1 + ε) * (1 + (79 : ℝ) / 1000 / a + (79 : ℝ) / 1000 * l) / k ≤ (1341 : ℝ) / 1000 := by
          rw [div_le_iff₀ hk_pos]
          have hda : (79 : ℝ) / 1000 / a ≤ (79 : ℝ) / 28000 := by
            rw [div_le_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 28000)]; nlinarith only [ha28]
          nlinarith only [hε_lt, hε_pos, hda, hl12, hl_gt, hk_gt]
        exact finish (by positivity) le_rfl (hQ_bl (by norm_num) hbl) hE_1 (by linarith only [hg.1 hl12])
      · push Not at hl12
        by_cases hl28 : l ≤ (28 : ℝ) / 10
        · have hbl : (1 + ε) * (1 + (79 : ℝ) / 1000 / a + (79 : ℝ) / 1000 * l) / k ≤ (1495 : ℝ) / 1000 := by
            rw [div_le_iff₀ hk_pos]
            have hda : (79 : ℝ) / 1000 / a ≤ (79 : ℝ) / 28000 := by
              rw [div_le_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 28000)]; nlinarith only [ha28]
            nlinarith only [hε_lt, hε_pos, hda, hl28, hl_gt, hk_gt]
          exact finish (by positivity) le_rfl (hQ_bl (by norm_num) hbl) hE_1 (by linarith only [hg.2.1 hl12.le hl28])
        · push Not at hl28
          exact finish (by positivity) le_rfl (hQ_hi hl28.le) hE_1 (by linarith only [hg.2.2 hl28.le])
    · -- k ≥ 1, K ≤ 1.038, d = 0.011, c0 = 0.160
      have hg := a28_gap_ge hl_gt.le (by linarith only [hl_lt])
      by_cases hl12 : l ≤ (12 : ℝ) / 10
      · have hbl : (1 + ε) * (1 + (11 : ℝ) / 1000 / a + (11 : ℝ) / 1000 * l) / k ≤ (1095 : ℝ) / 1000 := by
          rw [div_le_iff₀ hk_pos]
          have hda : (11 : ℝ) / 1000 / a ≤ (11 : ℝ) / 28000 := by
            rw [div_le_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 28000)]; nlinarith only [ha28]
          nlinarith only [hε_lt, hε_pos, hda, hl12, hl_gt, hk1]
        have hgap' : K * √((1095 : ℝ) / 1000 / (l ^ 2 + (1095 : ℝ) / 1000)) +
            (194 : ℝ) / 1000 * 1 * (K * l + (160 : ℝ) / 1000) < 1 := by
          have hs_nn : 0 ≤ √((1095 : ℝ) / 1000 / (l ^ 2 + (1095 : ℝ) / 1000)) := Real.sqrt_nonneg _
          have h1' := mul_le_mul_of_nonneg_right hK_hi hs_nn
          have h2' := mul_le_mul_of_nonneg_right hK_hi hl_pos.le
          have h3' := hg.1 hl12
          linarith only [h1', h2', h3']
        exact finish (by positivity) le_rfl (hQ_bl (by norm_num) hbl) hE_1 hgap'
      · push Not at hl12
        by_cases hl28 : l ≤ (28 : ℝ) / 10
        · have hbl : (1 + ε) * (1 + (11 : ℝ) / 1000 / a + (11 : ℝ) / 1000 * l) / k ≤ (1115 : ℝ) / 1000 := by
            rw [div_le_iff₀ hk_pos]
            have hda : (11 : ℝ) / 1000 / a ≤ (11 : ℝ) / 28000 := by
              rw [div_le_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 28000)]; nlinarith only [ha28]
            nlinarith only [hε_lt, hε_pos, hda, hl28, hl_gt, hk1]
          have hgap' : K * √((1115 : ℝ) / 1000 / (l ^ 2 + (1115 : ℝ) / 1000)) +
              (194 : ℝ) / 1000 * 1 * (K * l + (160 : ℝ) / 1000) < 1 := by
            have hs_nn : 0 ≤ √((1115 : ℝ) / 1000 / (l ^ 2 + (1115 : ℝ) / 1000)) := Real.sqrt_nonneg _
            have h1' := mul_le_mul_of_nonneg_right hK_hi hs_nn
            have h2' := mul_le_mul_of_nonneg_right hK_hi hl_pos.le
            have h3' := hg.2.1 hl12.le hl28
            linarith only [h1', h2', h3']
          exact finish (by positivity) le_rfl (hQ_bl (by norm_num) hbl) hE_1 hgap'
        · push Not at hl28
          have hgap' : K * √(1 - l / ((3274 : ℝ) / 1000)) +
              (194 : ℝ) / 1000 * 1 * (K * l + (160 : ℝ) / 1000) < 1 := by
            have hs_nn : 0 ≤ √(1 - l / ((3274 : ℝ) / 1000)) := Real.sqrt_nonneg _
            have h1' := mul_le_mul_of_nonneg_right hK_hi hs_nn
            have h2' := mul_le_mul_of_nonneg_right hK_hi hl_pos.le
            have h3' := hg.2.2 hl28.le
            linarith only [h1', h2', h3']
          exact finish (by positivity) le_rfl (hQ_hi hl28.le) hE_1 hgap'

set_option maxHeartbeats 1200000 in
/-- Shared needle closer for `A194` §1d–§1e with fixed tilt `λ₀ = 1 + ε` and
    projected transverse scale `l = y √(N / w)`. -/
private theorem a28_needle_close {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x))
    {a b h c e k s t nu v w x_ Nn Dn Ln pn qn : ℝ}
    (hLt : Lt N a b h c e k s t) (ha28 : 28 ≤ a)
    (hh_pos : 0 < h) (hh1 : h ≤ 1) (hk_pos : 0 < k) (he_pos : 0 < e) (hs1 : 1 < s)
    (hhk : h < k) (hck : k < c)
    (hYY_pos : 0 < ⟪x 5 - x 1, x 5 - x 1⟫)
    (hX_eq : nu = ⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)
    (hZ_eq : v = ⟪x 3 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)
    (hw_def : w = v - nu)
    (hx_def : x_ = (s - 1) * nu + e / ((1 + c - k) * (1 / (s - 1))))
    (hNn_eq : Nn = ⟪(1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1) - ((1 + c - k) * nu + e) • (x 5 - x 1),
                    (1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1) - ((1 + c - k) * nu + e) • (x 5 - x 1)⟫ /
                    ⟪x 5 - x 1, x 5 - x 1⟫ / (((1 + c - k) * (1 / (s - 1))) ^ 2))
    (hDn_eq : Dn = ⟪(1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1) - ((1 + c - k) * nu + e) • (x 5 - x 1),
                    (x 3 - x 4) - w • (x 5 - x 1)⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ / ((1 + c - k) * (1 / (s - 1))))
    (hLn_eq : Ln = ⟪(x 3 - x 4) - w • (x 5 - x 1), (x 3 - x 4) - w • (x 5 - x 1)⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)
    (hpn_eq : pn = ⟪x 3 - x 4, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)
    (hqn_eq : qn = ⟪(x 5 - x 1) - (x 4 - x 1), x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)
    (hNn_pos : 0 < Nn) (hDn_pos : 0 < Dn) (hpn_pos : 0 < pn)
    (hN_le_D : Nn ≤ Dn) (hN_le_w : Nn ≤ w)
    (hD_lb : (8931 : ℝ) / 10000 * w < Dn)
    (hD_lb_ex : (1 - v) * w / (1 + 1 / (s - 1)) ≤ Dn)
    (hN_cy_le_w : (1 + 1 / (s - 1)) * Nn ≤ (1 - ((1 + 1 / (s - 1)) * x_ + (t - e / ((1 + c - k) * (1 / (s - 1)))) -
      1 / (s - 1) * (e / ((1 + c - k) * (1 / (s - 1)))))) * w)
    (hw_pos : 0 < w) (hw_ub : w ≤ 1 / a) (hv_ub : v ≤ 1 / a)
    (hx_pos : 0 < x_) (hx_le_w : x_ ≤ w) (hUY_raw : s * nu + t ≤ v)
    (hz_le_1d : 1 - (1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1))))) -
                  (a - h) * (1 / (s - 1)) * x_ + h * w ≤ 1 - (1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1))))))
    (hr_h : (a - h) * (1 / (s - 1)) - h ≤
              (1 + 1 / (s - 1)) * (1 - (1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1))))) -
                (a - h) * (1 / (s - 1)) * x_ + h * w) / (1 - v))
    (hε_lt : 1 / (s - 1) < (79 : ℝ) / 1000)
    (hR1 : 1 < (a - h) * (1 / (s - 1)) / h)
    (hR_lt : (a - h) * (1 / (s - 1)) / h < (326 : ℝ) / 100)
    (hkR_lt_u1 : 1 ≤ k → k * ((a - h) * (1 / (s - 1)) / h) < (1 + c - k) * (1 / (s - 1)) + 1)
    (hD_le_RN : Dn ≤ (a - h) * (1 / (s - 1)) / h * Nn)
    (hRD_le_L : (a - h) * (1 / (s - 1)) / h * Dn ≤ Ln)
    (hL_le_Rstar : Ln ≤ (a - h) * (1 / (s - 1)) / h * Dn +
      1 / (s - 1) * ((a - h) * (1 / (s - 1)) / h * Nn - Dn))
    (hE_lt1 : e / ((1 + c - k) * (1 / (s - 1))) < 1)
    (hJ_pos : 0 < t - e / ((1 + c - k) * (1 / (s - 1))))
    (hYT : w ≤ (a - h) * (1 / (s - 1)) / h * x_)
    (hXP_pos : 0 < ⟪x 4 - x 1, x 3 - x 4⟫ / ⟪x 5 - x 1, x 5 - x 1⟫)
    (hAC_sc : (1 - ((1 + 1 / (s - 1)) * x_ + (t - e / ((1 + c - k) * (1 / (s - 1)))) -
                1 / (s - 1) * (e / ((1 + c - k) * (1 / (s - 1)))))) *
                (k * w - (c - k) * (1 / (s - 1)) * x_ - 1 / (s - 1) * (e / ((1 + c - k) * (1 / (s - 1))))) ≥
              (1 + 1 / (s - 1)) * (k * Dn - (c - k) * (1 / (s - 1)) * Nn))
    (hOA_sc : (k * ((a - h) * (1 / (s - 1)) / h) - (c - k) * (1 / (s - 1))) * Dn +
                (k - h) * (Ln - (a - h) * (1 / (s - 1)) / h * Dn) ≤
              ((1 - (1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1))))) -
                (a - h) * (1 / (s - 1)) * x_ + h * w) -
                (k * w - (c - k) * (1 / (s - 1)) * x_ - 1 / (s - 1) * (e / ((1 + c - k) * (1 / (s - 1)))))) * w)
    (K d c0 : ℝ)
    (hK_def : K = max (1 : ℝ) k)
    (hk_gt : (884 : ℝ) / 1000 < k)
    (hδ_nn : 0 ≤ 1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1)))))
    (hexc : (c - k) * (1 / (s - 1)) - k * (Dn / Nn) < d)
    (hcase : (k < 1 ∧ K = 1 ∧ d = (79 : ℝ) / 1000 ∧ c0 = (201 : ℝ) / 1000) ∨
             (1 ≤ k ∧ K ≤ (1038 : ℝ) / 1000 ∧ d = (11 : ℝ) / 1000 ∧ c0 = (160 : ℝ) / 1000)) :
    False := by
  set YY := ⟪x 5 - x 1, x 5 - x 1⟫
  set X := x 4 - x 1; set Y_v := x 5 - x 1; set Z := x 3 - x 1; set P := x 3 - x 4
  set g := 1 + c - k; set ε := 1 / (s - 1); set u := g * ε
  set C := (c - k) * ε; set r := (a - h) * ε; set R := r / h
  set E := e / u; set δ := 1 - b - r * E; set J := t - E
  set z := 1 - δ - r * x_ + h * w
  set Ay := k * w - C * x_ - ε * E
  set y := Dn / Nn; set lam0 := 1 + ε; set lam := lam0 / u
  set l := y * √(Nn / w)
  set x_old := g * nu + e
  set B_old := g • X + e • Y_v - x_old • Y_v
  set H_old := P - w • Y_v
  set Nn_old := ⟪B_old, B_old⟫ / YY
  set Dn_old := ⟪B_old, H_old⟫ / YY
  have ha_pos : 0 < a := by linarith only [ha28]
  have hs_a_pos : 0 < √a := Real.sqrt_pos.2 ha_pos
  have hε_pos : 0 < ε := div_pos one_pos (by linarith only [hs1])
  have hg1 : 1 < g := by dsimp only [g]; linarith only [hck]
  have hg_pos : 0 < g := by linarith only [hg1]
  have hu_pos : 0 < u := mul_pos hg_pos hε_pos
  have hE_pos : 0 < E := div_pos he_pos hu_pos
  have hC_pos : 0 < C := mul_pos (by linarith only [hck]) hε_pos
  have h1ε_pos : 0 < 1 + ε := by linarith only [hε_pos]
  have hlam0_pos : 0 < lam0 := h1ε_pos
  have hv_28 : v ≤ (1 : ℝ) / 28 := le_trans hv_ub (one_div_le_one_div_of_le (by norm_num) ha28)
  have hw_28 : w ≤ (1 : ℝ) / 28 := le_trans hw_ub (one_div_le_one_div_of_le (by norm_num) ha28)
  have h1mv_pos : 0 < 1 - v := by linarith only [hv_28]
  have hy_ge1 : 1 ≤ y := (one_le_div hNn_pos).mpr hN_le_D
  have hy_le_R : y ≤ R := (div_le_iff₀ hNn_pos).mpr hD_le_RN
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy_ge1
  have hy_lt326 : y < (326 : ℝ) / 100 := lt_of_le_of_lt hy_le_R hR_lt
  have hK_lo : 1 ≤ K := by rw [hK_def]; exact le_max_left 1 k
  have hy_le_Ky : y ≤ K * y := le_mul_of_one_le_left hy_pos.le hK_lo
  have hKy_ge : 1 ≤ K * y := hy_ge1.trans hy_le_Ky
  have hd_nn : 0 ≤ d := by rcases hcase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> norm_num
  have hcy_ge : 1 - v ≤ 1 - ((1 + ε) * x_ + J - ε * E) := by
    have hnu_eq : nu = ε * (x_ - E) := by
      dsimp only [ε]; rw [hx_def]; field_simp [(by linarith only [hs1] : s - 1 ≠ 0)]; ring
    have hQ_eq : (1 + ε) * x_ + J - ε * E = s * nu + t := by
      rw [hnu_eq]; dsimp only [J, ε]; field_simp [(by linarith only [hs1] : s - 1 ≠ 0)]; ring
    rw [hQ_eq]; linarith only [hUY_raw]
  have hcy_pos : 0 < 1 - ((1 + ε) * x_ + J - ε * E) := lt_of_lt_of_le h1mv_pos hcy_ge
  -- Lower bound on A_y from A.Cc ≥ 0: -d * w ≤ A_y
  have hAy_lb : -d * w ≤ Ay := by
    have h1 : -(1 + ε) * d * Nn ≤ (1 - ((1 + ε) * x_ + J - ε * E)) * Ay := by
      have h2 : -d * Nn ≤ k * Dn - C * Nn := by
        have : k * Dn - C * Nn = -(C - k * y) * Nn := by
          dsimp only [y]; field_simp [hNn_pos.ne']; ring
        rw [this]; nlinarith only [hexc, hNn_pos]
      have h3 := mul_le_mul_of_nonneg_left h2 h1ε_pos.le
      linarith only [h3, hAC_sc]
    by_cases hAy0 : 0 ≤ Ay
    · linarith only [hAy0, mul_nonneg hd_nn hw_pos.le]
    · push Not at hAy0
      have h2 : (1 + ε) * Dn ≥ (1 - v) * w := by
        have := (div_le_iff₀ h1ε_pos).mp hD_lb_ex; linarith only [this]
      have h3 : (1 + ε) * Nn / (1 - ((1 + ε) * x_ + J - ε * E)) ≤ w := by
        rw [div_le_iff₀ hcy_pos]; linarith only [hN_cy_le_w]
      have := mul_le_mul_of_nonneg_left h3 hd_nn
      have hdiv : -d * ((1 + ε) * Nn / (1 - ((1 + ε) * x_ + J - ε * E))) ≤ Ay := by
        have h4 := div_le_div_of_nonneg_right h1 hcy_pos.le
        have hr : (1 - ((1 + ε) * x_ + J - ε * E)) * Ay / (1 - ((1 + ε) * x_ + J - ε * E)) = Ay := by
          field_simp [hcy_pos.ne']
        have hl : -(1 + ε) * d * Nn / (1 - ((1 + ε) * x_ + J - ε * E)) =
            -d * ((1 + ε) * Nn / (1 - ((1 + ε) * x_ + J - ε * E))) := by ring
        linarith only [h4, hl, hr]
      linarith only [this, hdiv]
  -- Bounds on l = y √(Nn / w): 0.945 < l < 3.26, l ≤ y, l² = y Dn / w
  have hl_sq : l ^ 2 = y * Dn / w := by
    dsimp only [l]; rw [mul_pow, Real.sq_sqrt (div_pos hNn_pos hw_pos).le]
    dsimp only [y]; field_simp [hNn_pos.ne', hw_pos.ne']
  have hl_pos : 0 < l := mul_pos hy_pos (Real.sqrt_pos.2 (div_pos hNn_pos hw_pos))
  have hl_le_y : l ≤ y := by
    have : √(Nn / w) ≤ 1 := by
      have : √(1 : ℝ) = 1 := Real.sqrt_one
      rw [← this]; exact Real.sqrt_le_sqrt ((div_le_one hw_pos).mpr hN_le_w)
    dsimp only [l]; nlinarith only [this, hy_pos]
  have hl_gt : (945 : ℝ) / 1000 < l := by
    have hsq : ((945 : ℝ) / 1000) ^ 2 < l ^ 2 := by
      rw [hl_sq, lt_div_iff₀ hw_pos]
      have h1 : (8931 : ℝ) / 10000 * w < y * Dn := by
        have := mul_le_mul_of_nonneg_right hy_ge1 hDn_pos.le
        linarith only [hD_lb, this]
      nlinarith only [h1, hw_pos]
    nlinarith only [hsq, hl_pos]
  have hl_lt : l < (326 : ℝ) / 100 := lt_of_le_of_lt hl_le_y hy_lt326
  -- Reusable inner-product identities
  have hZY : ⟪Z, Y_v⟫ = v * YY := by rw [hZ_eq]; exact (div_mul_cancel₀ _ hYY_pos.ne').symm
  have hXY : ⟪X, Y_v⟫ = nu * YY := by rw [hX_eq]; exact (div_mul_cancel₀ _ hYY_pos.ne').symm
  have hPY : ⟪P, Y_v⟫ = w * YY := by
    rw [show P = Z - X by dsimp only [P, Z, X]; module, inner_sub_left, hZY, hXY, hw_def]; ring
  have hYP : ⟪Y_v, P⟫ = w * YY := by rw [real_inner_comm]; exact hPY
  have hHY : ⟪H_old, Y_v⟫ = 0 := by
    dsimp only [H_old]; rw [inner_sub_left, real_inner_smul_left, hPY, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
  have hLn_eq_p : Ln + w ^ 2 = pn := by
    have hYH : ⟪Y_v, H_old⟫ = 0 := by rw [real_inner_comm]; exact hHY
    rw [hLn_eq, hpn_eq, show P = H_old + w • Y_v by dsimp only [H_old]; module]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
               hHY, hYH, show ⟪Y_v, Y_v⟫ = YY from rfl]
    field_simp [hYY_pos.ne']; ring
  have hLn_pos : 0 < Ln := lt_of_lt_of_le (mul_pos (lt_trans zero_lt_one hR1) hDn_pos) hRD_le_L
  have hL_le_p : Ln ≤ pn := by linarith only [hLn_eq_p, sq_nonneg w]
  have hD_le_L : Dn ≤ Ln := by
    exact (le_mul_of_one_le_left hDn_pos.le hR1.le).trans hRD_le_L
  -- Frame scaling
  have hNn_old : Nn_old = u ^ 2 * Nn := by rw [hNn_eq]; field_simp [hu_pos.ne']
  have hDn_old : Dn_old = u * Dn := by rw [hDn_eq]; field_simp [hu_pos.ne']
  have hy_old : Dn_old / Nn_old = y / u := by
    rw [hDn_old, hNn_old]; dsimp only [y]; field_simp [hu_pos.ne', hNn_pos.ne']
  have hx_old : x_old = u * x_ := by
    dsimp only [x_old, u, ε]; rw [hx_def]; dsimp only [E, u, ε]
    field_simp [(by linarith only [hs1] : s - 1 ≠ 0), hg_pos.ne']
  -- Inner width bound μ_fac = (K * l + c0) / √a (A194 (25))
  set μ_fac := (K * l + c0) / √a
  have hμ_bd : √(Dn_old / (Dn_old / Nn_old + lam ^ 2 * Dn_old)) * WallNeedle.Δ_of a b h c e k s t lam x_old w (Dn_old / Nn_old) ≤ μ_fac :=
    a28n_mu x a b h c e k s t nu v w x_ Nn Dn ha28 hh_pos hs1 hw_def hNn_pos hDn_pos hN_le_w hw_pos hw_ub hv_ub hx_pos hUY_raw K d c0 hK_def hcase hε_lt hR1 hYT hkR_lt_u1 hx_def hE_lt1 hδ_nn hJ_pos hz_le_1d hexc hr_h ha_pos hε_pos hg_pos hu_pos hC_pos hlam0_pos h1mv_pos hy_ge1 hy_le_R hy_pos hK_lo hy_le_Ky hKy_ge hd_nn hAy_lb hl_pos hDn_old hy_old hx_old
  -- Outer ρ lower bound: ρ_lo = 1 / (0.194 * √a) (A194 (29))
  set ρ_lo := 1 / ((194 : ℝ) / 1000 * √a)
  have hρlo_pos : 0 < ρ_lo := by positivity
  have hρ_bd : ρ_lo ≤ √(⟪Y_v - X - (⟪Y_v - X, P⟫ / ⟪P, P⟫) • P, Y_v - X - (⟪Y_v - X, P⟫ / ⟪P, P⟫) • P⟫ / YY) :=
    a28n_rho x a c e k s nu w x_ Dn Ln pn ha28 hs1 hpn_pos hD_lb hw_pos hw_ub hx_le_w hYY_pos hpn_eq hXP_pos hε_lt hx_def ha_pos hε_pos hE_pos hXY hPY hYP hLn_eq_p hLn_pos hD_le_L
  -- Outer projection q/p ∈ (0, 1.12 / R)
  obtain ⟨hqp_pos, hqp_ub⟩ : (0 < qn / pn) ∧ (qn / pn < 112 / 100 / R) :=
    a28n_qp x a h c e k s nu v w x_ Nn Dn Ln pn qn hs1 hpn_pos hN_le_w hw_pos hx_le_w hYY_pos hXP_pos hqn_eq hε_lt hR1 hR_lt hD_le_RN hRD_le_L hx_def hD_lb_ex hε_pos hg_pos hE_pos h1ε_pos hv_28 hw_28 h1mv_pos hXY hYP hL_le_p hDn_old
  -- Helper to close from any (w_fac, E_fac) with w_fac * ρ_lo + μ_fac * E_fac < ρ_lo
  have finish : ∀ {w_fac E_fac : ℝ}, 0 ≤ w_fac → 1 ≤ E_fac →
      (max (1 : ℝ) k) ^ 2 * (Ln - Dn_old ^ 2 / Nn_old) ≤ w_fac ^ 2 * pn →
      max 1 (qn / pn) - min 0 (qn / pn) ≤ E_fac →
      w_fac + (194 : ℝ) / 1000 * E_fac * (K * l + c0) < 1 → False := by
    intro w_fac E_fac hw_nn hE_ge1 hQ_bd hE_bd hsc_gap
    have hgap_n : w_fac * ρ_lo + μ_fac * E_fac < ρ_lo := by
      have heq : μ_fac * E_fac = ((194 : ℝ) / 1000 * E_fac * (K * l + c0)) * ρ_lo := by
        dsimp only [μ_fac, ρ_lo]; field_simp [hs_a_pos.ne']
      rw [heq]; nlinarith only [hsc_gap, hρlo_pos]
    have h1 := WallNeedle.boxApplies_of_needle_gram N hLt hh_pos.le hh1 hk_pos hg_pos
      (μ_fac := μ_fac) (w_fac := w_fac) (ρ_lo := ρ_lo) (E_fac := E_fac) (lam := lam)
      (by
        have hc0_nn : 0 ≤ c0 := by rcases hcase with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> norm_num
        dsimp only [μ_fac]; positivity)
      hw_nn hρlo_pos hE_ge1 hYY_pos
    dsimp only at h1
    have hnu_sub : ⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ = nu := hX_eq.symm
    have hv_sub : ⟪x 3 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ = v := hZ_eq.symm
    rw [hnu_sub, hv_sub, ← hw_def] at h1
    have hNn_old_pos : 0 < Nn_old := by rw [hNn_old]; positivity
    have hDn_old_pos : 0 < Dn_old := by rw [hDn_old]; positivity
    have hbox : BoxApplies (univ.image x) :=
      h1 hNn_old_pos hDn_old_pos (by rw [← hpn_eq]; exact hpn_pos)
        (by rw [← hLn_eq, ← hpn_eq]; exact hQ_bd) hμ_bd
        (by convert hρ_bd using 2) (by rw [← hqn_eq, ← hpn_eq]; exact hE_bd) hgap_n
    exact hN.2 (Minimality.isRupert_of_boxApplies (univ.image x)
      ((not_coplanar_iff_interior_convexHull_nonempty _).mp hN.1) hbox)
  -- Helper: R_high bound (28) for L - y D ≤ (1 - y / 3.274) * p
  obtain ⟨hQ_hi, hQ_bl⟩ : (28 / 10 ≤ l → max 1 k ^ 2 * (Ln - Dn_old ^ 2 / Nn_old) ≤ (K * √(1 - l / (3274 / 1000))) ^ 2 * pn) ∧ (∀ {b_const : ℝ}, 0 < b_const → (1 + ε) * (1 + d / a + d * l) / k ≤ b_const → max 1 k ^ 2 * (Ln - Dn_old ^ 2 / Nn_old) ≤ (K * √(b_const / (l ^ 2 + b_const))) ^ 2 * pn) :=
    a28n_Q x a b h c e k s nu w x_ Nn Dn Ln pn hk_pos hhk hNn_pos hDn_pos hN_le_D hw_pos hw_ub K d hK_def hε_lt hR1 hR_lt hRD_le_L hL_le_Rstar hδ_nn hz_le_1d hOA_sc hexc hε_pos hu_pos h1ε_pos hy_le_R hy_pos hd_nn hAy_lb hl_sq hl_pos hl_le_y hl_lt hLn_pos hL_le_p hNn_old hDn_old
  -- Branch on R < 1.12 vs R ≥ 1.12 (A194 §1e)
  by_cases hR112 : R < (112 : ℝ) / 100
  exact a28n_smallR x a h c e k s nu w Nn Dn Ln pn qn hNn_pos hDn_pos hpn_pos hN_le_D K d c0 hK_def hcase hε_lt hR1 hL_le_Rstar hε_pos hu_pos hy_ge1 hy_le_R hK_lo hl_pos hl_le_y hL_le_p hNn_old hDn_old hqp_pos hqp_ub finish hR112
  exact a28n_bigR x a h c e k s nu w Nn Dn Ln pn qn ha28 hk_pos K hK_lo d c0 hk_gt hcase hε_lt hR1 ha_pos hε_pos hl_pos hl_gt hl_lt hqp_pos hqp_ub finish hQ_hi hQ_bl hR112

private lemma of_lam18_lb {a b c e h k ε g u r E δ lam : ℝ} (hk1 : k < 1) (hε_pos : 0 < ε)
    (hg_pos : 0 < g) (hg : g = 1 + c - k) (hu : u = g * ε) (hr : r = (a - h) * ε)
    (hE : E = e / u) (hE_pos : 0 < E) (hden_pos : 0 < c * (1 - h) - a * (1 - k))
    (hlam : lam = (b * (1 - k) + e * (1 - h)) / (c * (1 - h) - a * (1 - k)))
    (hδ : δ = 1 - b - r * E) :
    (1 - k) * (1 - δ) ≤ ε * (c * (1 - h) - a * (1 - k)) * (lam / ε - E) := by
  have h1' : lam / ε - E = (1 - k) * (b + (a + 1 - h) * ε * E) / (ε * (c * (1 - h) - a * (1 - k))) := by
    have hE' : e / (g * ε) = e / g / ε := by field_simp [hε_pos.ne', hg_pos.ne']
    have heqE : ε * E = e / g := by rw [hE, hu]; field_simp [hε_pos.ne', hg_pos.ne']
    rw [mul_assoc, heqE, hlam, hE, hu, hE']
    calc (b * (1 - k) + e * (1 - h)) / (c * (1 - h) - a * (1 - k)) / ε - e / g / ε
        = ((b * (1 - k) + e * (1 - h)) / (c * (1 - h) - a * (1 - k)) - e / g) / ε := by ring
      _ = (g * (b * (1 - k) + e * (1 - h)) - e * (c * (1 - h) - a * (1 - k))) / (ε * g * (c * (1 - h) - a * (1 - k))) := by
          field_simp [hden_pos.ne', hg_pos.ne', hε_pos.ne']
          rw [sub_div, mul_div_cancel_right₀ _ (by linarith only [hden_pos])]
      _ = (1 - k) * (b + (a + 1 - h) * (e / g)) / (ε * (c * (1 - h) - a * (1 - k))) := by
          have hnum : g * (b * (1 - k) + e * (1 - h)) - e * (c * (1 - h) - a * (1 - k)) =
              (1 - k) * (g * b + (a + 1 - h) * e) := by rw [hg]; ring
          rw [hnum]; field_simp [hden_pos.ne', hg_pos.ne', hε_pos.ne']
  rw [h1', mul_div_cancel₀ _ (mul_pos hε_pos hden_pos).ne']
  have h2' : r * E ≤ (a + 1 - h) * ε * E := by
    rw [hr]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only []) hε_pos.le) hE_pos.le
  rw [hδ]; exact mul_le_mul_of_nonneg_left (by linarith only [h2']) (by linarith only [hk1])

private lemma of_W18_base {a c h k ε r δ x_ w zv L Nn Dn : ℝ}
    (hden_pos : 0 < c * (1 - h) - a * (1 - k)) (h1 : h ≤ 1) (hk1 : k < 1) (ha : 0 < a)
    (hca : c < a) (hzv_nn : 0 ≤ zv) (hzv_ge_aw : (a - 1 - ε) * w ≤ zv)
    (hW18_full : (x_ + L) * zv ≤ (r + ε) * Nn + (1 - h) * Dn) (hx_pos : 0 < x_)
    (hlam18_lb : (1 - k) * (1 - δ) ≤ ε * (c * (1 - h) - a * (1 - k)) * L)
    (hε_pos : 0 < ε) (hδ1 : 0 ≤ 1 - δ) (hr_pos : 0 < r) (hNn : 0 ≤ Nn) (hDn : 0 ≤ Dn) :
    (1 - k) * (1 - δ) * (a - 1 - ε) * w ≤ a * ε * (k - h) * ((r + ε) * Nn + (1 - h) * Dn) := by
  have hden_ub : c * (1 - h) - a * (1 - k) < a * (k - h) := by
    have hB0_pos : 0 < 1 - h := by
      by_contra hc; push Not at hc
      have : h = 1 := le_antisymm h1 (by linarith only [hc])
      rw [this] at hden_pos; nlinarith only [ha, hk1, hden_pos]
    have := mul_lt_mul_of_pos_right hca hB0_pos; linarith only [this]
  have hdrop : L * zv ≤ (r + ε) * Nn + (1 - h) * Dn :=
    by linarith only [hW18_full, mul_nonneg hx_pos.le hzv_nn]
  have h1' : (1 - k) * (1 - δ) * zv ≤
      ε * (c * (1 - h) - a * (1 - k)) * ((r + ε) * Nn + (1 - h) * Dn) := by
    calc (1 - k) * (1 - δ) * zv
        ≤ ε * (c * (1 - h) - a * (1 - k)) * L * zv := mul_le_mul_of_nonneg_right hlam18_lb hzv_nn
      _ = ε * (c * (1 - h) - a * (1 - k)) * (L * zv) := by ring
      _ ≤ ε * (c * (1 - h) - a * (1 - k)) * ((r + ε) * Nn + (1 - h) * Dn) :=
          mul_le_mul_of_nonneg_left hdrop (mul_pos hε_pos hden_pos).le
  have h2' : (1 - k) * (1 - δ) * (a - 1 - ε) * w ≤ (1 - k) * (1 - δ) * zv := by
    have hcoeff : 0 ≤ (1 - k) * (1 - δ) := mul_nonneg (by linarith only [hk1]) hδ1
    have := mul_le_mul_of_nonneg_left hzv_ge_aw hcoeff; linarith only [this]
  have h3' : 0 ≤ (r + ε) * Nn + (1 - h) * Dn :=
    add_nonneg (mul_nonneg (by linarith only [hr_pos, hε_pos]) hNn) (mul_nonneg (by linarith only [h1]) hDn)
  have h4' : ε * (c * (1 - h) - a * (1 - k)) * ((r + ε) * Nn + (1 - h) * Dn) ≤
      a * ε * (k - h) * ((r + ε) * Nn + (1 - h) * Dn) :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hden_ub, hε_pos]) h3'
  linarith only [h1', h2', h4']

private lemma of_OA_bd {a c h k s ε g u r R C v δ x_ w E Dn Ln : ℝ}
    (hhk : h < k) (hw_pos : 0 < w) (hCr : C < r) (hx_pos : 0 < x_) (hε_pos : 0 < ε)
    (hE_lt1 : E < 1) (hδ_nn : 0 ≤ δ)
    (hRD_le_L : R * Dn ≤ Ln)
    (hOA_sc : (k * R - C) * Dn + (k - h) * (Ln - R * Dn) ≤
      ((1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E)) * w)
    (hh : 0 < h) (hg_pos : 0 < g) (hg : g = 1 + c - k) (hu : u = g * ε) (hr : r = (a - h) * ε)
    (hR : R = r / h) (hC : C = u - ε) (hs : ε = 1 / (s - 1)) (hK : h < k * a - h * c)
    (hD_lb_ex : (1 - v) * w / (1 + 1 / (s - 1)) ≤ Dn) :
    (k * R - C) * ((1 - v) / (1 + ε)) ≤ 1 + ε := by
  rw [← hs] at hD_lb_ex
  have hzA_ub : (1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E) ≤ 1 + ε := by
    have hkw := mul_nonneg (sub_nonneg.mpr hhk.le) hw_pos.le
    have hrx := mul_nonneg (sub_nonneg.mpr hCr.le) hx_pos.le
    have hεE := mul_le_of_le_one_right hε_pos.le hE_lt1.le
    linarith only [hδ_nn, hkw, hrx, hεE]
  have hstep : (k * R - C) * Dn ≤ (1 + ε) * w := by
    have h1' : 0 ≤ (k - h) * (Ln - R * Dn) := mul_nonneg (by linarith only [hhk]) (by linarith only [hRD_le_L])
    have h2' := mul_le_mul_of_nonneg_right hzA_ub hw_pos.le
    linarith only [hOA_sc, h1', h2']
  have hkR_C : 0 ≤ k * R - C := by
    have hu_pos : 0 < u := by rw [hu]; exact mul_pos hg_pos hε_pos
    have hK_eq : k * a - h * c = h * (1 + g * (k * R / u - 1)) := by
      have hc : c = g + k - 1 := by linarith only [hg]
      rw [hR, hr, hu, hc]; field_simp [hh.ne', hε_pos.ne', hg_pos.ne']; ring
    have hu_lt_kR : u < k * R := by
      have hp1 : 0 < h * (g * (k * R / u - 1)) := by linarith only [hK, hK_eq]
      have hp2 : 0 < k * R / u - 1 := pos_of_mul_pos_right (pos_of_mul_pos_right hp1 hh.le) hg_pos.le
      exact (one_lt_div hu_pos).mp (by linarith only [hp2])
    rw [hC]; linarith only [hu_lt_kR, hε_pos]
  have hD_mul := mul_le_mul_of_nonneg_left hD_lb_ex hkR_C
  have heq : (k * R - C) * ((1 - v) * w / (1 + ε)) = (k * R - C) * ((1 - v) / (1 + ε)) * w := by ring
  exact le_of_mul_le_mul_right (by linarith only [hD_mul, hstep, heq]) hw_pos

private lemma of_W18_x {a c h k ε g u r δ x_ w zv L Nn Dn : ℝ}
    (hk1 : k < 1) (h1 : h ≤ 1) (ha : 0 < a) (hg : g = 1 + c - k) (hu : u = g * ε)
    (hε_pos : 0 < ε) (hzv_gt : (83 : ℝ) / 100 < zv)
    (hW18_full : (x_ + L) * zv ≤ (r + ε) * Nn + (1 - h) * Dn) (hx_pos : 0 < x_)
    (hδ1 : 0 ≤ 1 - δ) (hden_pos : 0 < c * (1 - h) - a * (1 - k))
    (hlam18_lb : (1 - k) * (1 - δ) ≤ ε * (c * (1 - h) - a * (1 - k)) * L)
    (hzv_ge_aw : (a - 1 - ε) * w ≤ zv) :
    (1 - k) * (1 - δ) * (a - 1 - ε) * w ≤
      u * (1 - h) * ((r + ε) * Nn + (1 - h) * Dn - x_ * (83 : ℝ) / 100) := by
  have hden_ub : ε * (c * (1 - h) - a * (1 - k)) ≤ u * (1 - h) := by
    have h1k : 0 ≤ 1 - k := by linarith only [hk1]
    have h1h : 0 ≤ 1 - h := by linarith only [h1]
    have : c * (1 - h) - a * (1 - k) ≤ g * (1 - h) := by
      rw [hg]; nlinarith only [ha, h1k, h1h]
    have := mul_le_mul_of_nonneg_left this hε_pos.le
    rw [hu]; linarith only [this]
  have hzv_nn : 0 ≤ zv := by linarith only [hzv_gt]
  have hdrop : L * zv ≤ (r + ε) * Nn + (1 - h) * Dn - x_ * (83 : ℝ) / 100 := by
    have hxz : x_ * (83 : ℝ) / 100 ≤ x_ * zv := by
      nlinarith only [hzv_gt, hx_pos]
    linarith only [hW18_full, hxz]
  have hdrop_nn : 0 ≤ (r + ε) * Nn + (1 - h) * Dn - x_ * (83 : ℝ) / 100 :=
    le_trans (mul_nonneg (by
      have hlam_nn : 0 ≤ L := by
        have := mul_nonneg (by linarith only [hk1] : 0 ≤ 1 - k) hδ1
        exact nonneg_of_mul_nonneg_right (le_trans this hlam18_lb) (mul_pos hε_pos hden_pos)
      exact hlam_nn) hzv_nn) hdrop
  have h1' : (1 - k) * (1 - δ) * zv ≤
      ε * (c * (1 - h) - a * (1 - k)) * ((r + ε) * Nn + (1 - h) * Dn - x_ * (83 : ℝ) / 100) := by
    calc (1 - k) * (1 - δ) * zv
        ≤ ε * (c * (1 - h) - a * (1 - k)) * L * zv := mul_le_mul_of_nonneg_right hlam18_lb hzv_nn
      _ = ε * (c * (1 - h) - a * (1 - k)) * (L * zv) := by ring
      _ ≤ ε * (c * (1 - h) - a * (1 - k)) * ((r + ε) * Nn + (1 - h) * Dn - x_ * (83 : ℝ) / 100) :=
          mul_le_mul_of_nonneg_left hdrop (mul_pos hε_pos hden_pos).le
  have h2' : (1 - k) * (1 - δ) * (a - 1 - ε) * w ≤ (1 - k) * (1 - δ) * zv := by
    have hcoeff : 0 ≤ (1 - k) * (1 - δ) := mul_nonneg (by linarith only [hk1]) hδ1
    have := mul_le_mul_of_nonneg_left hzv_ge_aw hcoeff; linarith only [this]
  exact le_trans (le_trans h2' h1') (mul_le_mul_of_nonneg_right hden_ub hdrop_nn)

/-- **`WallA28NT`** (`HT498a RETARGET`, `A194` §1): on the main side, off ties, `-N.a0 < 28`. -/
def WallA28NT {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
    -N.a0 < 28

set_option maxHeartbeats 1000000 in
/-- Core scalar inequalities (a block of `wallA28_ofT`). -/
private lemma a28w_scalar :
    ∀ (x : Fin 7 → Euc(3)),
    ∀ (N : NF29 x),
    let a : ℝ := -N.a0
    (28 ≤ a) →
    let b : ℝ := N.b0
    let h : ℝ := N.h0
    let c : ℝ := -N.a2
    let e : ℝ := -N.b2
    let k : ℝ := N.h2
    let s : ℝ := N.s
    let t : ℝ := N.t
    (Cvx a b h c e k s t) →
    let ε : ℝ := 1 / (s - 1)
    let g : ℝ := 1 + c - k
    let u : ℝ := g * ε
    let C : ℝ := (c - k) * ε
    let r : ℝ := (a - h) * ε
    let R : ℝ := r / h
    let E : ℝ := e / u
    let δ : ℝ := 1 - b - r * E
    let J : ℝ := t - E
    (s - 1 ≠ 0) →
    (0 < ε) →
    (0 < g) →
    (1 + c - k ≠ 0) →
    (0 < u) →
    (e / (g / (s - 1)) = E) →
    let YY : ℝ := ⟪x 5 - x 1, x 5 - x 1⟫
    (0 < YY) →
    (YY ≠ 0) →
    let X : Euc(3) := x 4 - x 1
    let Y_v : Euc(3) := x 5 - x 1
    let Z : Euc(3) := x 3 - x 1
    let P : Euc(3) := x 3 - x 4
    (⟪x 5 - x 6, P⟫ ≤ 0) →
    let nu : ℝ := ⟪X, Y_v⟫ / YY
    let v : ℝ := ⟪Z, Y_v⟫ / YY
    let w : ℝ := v - nu
    let x_ : ℝ := (s - 1) * nu + E
    let F : Euc(3) := g • X + e • Y_v
    let B_old : Euc(3) := F - (g * nu + e) • Y_v
    let H_v : Euc(3) := P - w • Y_v
    let Nn : ℝ := ⟪B_old, B_old⟫ / YY / u ^ 2
    let Dn : ℝ := ⟪B_old, H_v⟫ / YY / u
    let Ln : ℝ := ⟪H_v, H_v⟫ / YY
    (⟪Z, Y_v⟫ = v * YY) →
    (⟪X, Y_v⟫ = nu * YY) →
    (⟪Y_v, Z⟫ = v * YY) →
    (⟪Y_v, X⟫ = nu * YY) →
    (⟪B_old, Y_v⟫ = 0) →
    (⟪Y_v, B_old⟫ = 0) →
    (⟪H_v, Y_v⟫ = 0) →
    (⟪Y_v, H_v⟫ = 0) →
    (⟪B_old, B_old⟫ = u ^ 2 * Nn * YY) →
    (⟪B_old, H_v⟫ = u * Dn * YY) →
    (⟪H_v, B_old⟫ = u * Dn * YY) →
    (⟪H_v, H_v⟫ = Ln * YY) →
    (X = (1 / g) • B_old + nu • Y_v) →
    (Z = H_v + (1 / g) • B_old + v • Y_v) →
    (X = (ε / u) • B_old + (ε * (x_ - E)) • Y_v) →
    (P = H_v + w • Y_v) →
    (nu = ε * (x_ - E)) →
    (⟪x 5 - x 1, TT x (-N.a0) N.h0 (-N.a2) (-N.b2) N.h2⟫ ≤ 0) →
    (0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫) →
    (0 ≤ ⟪x 0 - x 5, x 3 - x 4⟫) →
    (⟪x 4 - x 1, x 5 - x 1⟫ ≤ 0 → ⟪x 2 - x 1, x 4 - x 1⟫ ≤ 0) →
    (0 ≤ ⟪x 4 - x 1, x 5 - x 1⟫ → 0 ≤ ⟪x 2 - x 1, ⟪x 4 - x 1, x 5 - x 1⟫ • (x 5 - x 1) - ⟪x 5 - x 1, x 5 - x 1⟫ • (x 4 - x 1)⟫) →
    (0 ≤ ⟪x 2 - x 1, x 5 - x 6⟫) →
    (⟪x 3 - x 1, (1 / N.h0) • (x 0 - x 1 - (⟪x 0 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) • (x 5 - x 1))⟫ ≤ 0) →
    (-N.a0 * ⟪x 3 - x 1, x 5 - x 1⟫ ≤ N.b0 * ⟪x 5 - x 1, x 5 - x 1⟫) →
    (⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0) →
    (x 2 - x 1 = k • H_v + (-C / u) • B_old + (k * w - C * x_ - ε * E) • Y_v) →
    (x 5 - x 6 = (-(1 + ε) / u) • B_old + (1 - ((1 + ε) * x_ + J - ε * E)) • Y_v) →
    (w ≤ (a - h) / (s - 1) / h * x_) ∧ (s * nu + t ≤ v) ∧ (t - e / (g / (s - 1)) + x_ ≤ w) ∧ (a * v ≤ b) ∧ ((1 + ε) * Nn ≤ (t + (s - 1) * nu) * (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1)))))) ∧ (w * (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1))))) ≤ (1 + ε) * Dn) ∧ ((1 - ((1 + ε) * x_ + J - ε * E)) * (k * w - C * x_ - ε * E) ≥ (1 + ε) * (k * Dn - C * Nn)) ∧ ((a - h) / (s - 1) / h * Dn + ((a - h) / (s - 1) / h * x_ - w + (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1)))) / h) * w ≤ Ln) ∧ (Ln ≤ ((a - h) / (s - 1) / h - ε) * Dn + (a - h) / (s - 1) / h * ε * Nn) ∧ (nu ≤ 0 → k * Dn - (c - k) / (s - 1) * Nn + (x_ - e / (g / (s - 1))) * (k * w - (c - k) / (s - 1) * x_ - ε * (e / (g / (s - 1)))) ≤ 0) ∧ (0 ≤ nu → k * Dn - (c - k) / (s - 1) * Nn ≤ 0) := by
  intro x N a hge b h c e k s t H ε g u C r R E δ J hs1_ne hε_pos hg_pos hne_g hu_pos hE_eq_u YY hYY_pos hYY_ne X Y_v Z P hCP_raw nu v w x_ F B_old H_v Nn Dn Ln hZY hXY hYZ hYX hBY hYB hHY hYH hBB hBH hHB hHH hX_BH hZ_BH hX_BH' hP_BH hnu_eq hYT_raw hUY_raw hEP_raw hAXn_raw hAXp_raw hAC_raw hZV_raw hv_raw hBC_raw eA eC
  -- Core scalar inequalities
  have hYT_sc : w ≤ (a - h) / (s - 1) / h * x_ := by
    have hev : ⟪Y_v, TT x a h c e k⟫ = (h * g * w - (a - h) * (g * nu + e)) * YY := by
      unfold TT
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hYZ, hYX, show ⟪Y_v, Y_v⟫ = YY from rfl]; dsimp only [w, g]; ring
    rw [hev] at hYT_raw
    have hle : h * g * w ≤ (a - h) * (g * nu + e) := by
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hYT_raw hYY_pos)
    have hx_m : g * nu + e = u * x_ := by dsimp only [x_, u, E, ε]; field_simp [hs1_ne, hne_g]
    rw [hx_m] at hle
    calc w = h * g * w / (h * g) := by field_simp [H.hh.ne', hg_pos.ne']
      _ ≤ (a - h) * (u * x_) / (h * g) := div_le_div_of_nonneg_right hle (mul_pos H.hh hg_pos).le
      _ = (a - h) / (s - 1) / h * x_ := by dsimp only [u, ε]; field_simp [H.hh.ne', hg_pos.ne', hs1_ne]
  have hUY_raw_sc : s * nu + t ≤ v := by
    have eU : x 3 - x 6 = Z + (-s) • X + (-t) • Y_v := by
      dsimp only [Z, X, Y_v]; rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have hev : ⟪x 3 - x 6, Y_v⟫ = (v - s * nu - t) * YY := by
      rw [eU, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hZY, hXY, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
    rw [hev] at hUY_raw
    by_contra hc; push Not at hc
    linarith only [hUY_raw, mul_neg_of_neg_of_pos (by linarith only [hc] : v - s * nu - t < 0) hYY_pos]
  have hUY_sc : t - e / (g / (s - 1)) + x_ ≤ w := by
    have heq : t - e / (g / (s - 1)) + x_ = t + (s - 1) * nu := by rw [hE_eq_u]; dsimp only [x_]; ring
    rw [heq]; dsimp only [w]; linarith only [hUY_raw_sc]
  have hv_le : a * v ≤ b := by
    change a * ⟪Z, Y_v⟫ ≤ b * YY at hv_raw; rw [hZY] at hv_raw
    exact le_of_mul_le_mul_right (by simpa only [mul_assoc] using hv_raw) hYY_pos
  have hOB_sc : (1 + ε) * Nn ≤ (t + (s - 1) * nu) * (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1))))) := by
    have eB : x 4 - x 6 = (-1 / u) • B_old + (-(t + (s - 1) * nu)) • Y_v := by
      have h1' : x 4 - x 6 = X - (x 6 - x 1) := by dsimp only [X]; module
      have hR : x 6 - x 1 = s • X + t • Y_v := by
        dsimp only [X, Y_v]; rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
      rw [h1', hR, show X - (s • X + t • Y_v) = (1 - s) • X + (-t) • Y_v by module, hX_BH']
      have hcoef1 : (1 - s) * (ε / u) = -1 / u := by dsimp only [ε]; field_simp [hs1_ne]; ring
      have hcoef2 : (1 - s) * (ε * (x_ - E)) + -t = -(t + (s - 1) * nu) := by
        dsimp only [x_, ε]; field_simp [hs1_ne]; ring
      rw [smul_add, smul_smul, smul_smul, hcoef1, add_assoc, ← add_smul, hcoef2]
    have hdot : ⟪x 4 - x 6, x 5 - x 6⟫ =
        ((1 + ε) * Nn - (t + (s - 1) * nu) * (1 - ((1 + ε) * x_ + J - ε * E))) * YY := by
      rw [eB, eC]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hBY, hYB, hBB, show ⟪Y_v, Y_v⟫ = YY from rfl]
      field_simp [hu_pos.ne']; ring
    rw [hdot] at hBC_raw
    have hle : (1 + ε) * Nn ≤ (t + (s - 1) * nu) * (1 - ((1 + ε) * x_ + J - ε * E)) := by
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hBC_raw hYY_pos)
    rwa [hE_eq_u]
  have hCP_sc : w * (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1))))) ≤ (1 + ε) * Dn := by
    have hdot : ⟪x 5 - x 6, P⟫ = (w * (1 - ((1 + ε) * x_ + J - ε * E)) - (1 + ε) * Dn) * YY := by
      rw [eC, hP_BH]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hBY, hYH, hBH, show ⟪Y_v, Y_v⟫ = YY from rfl]
      field_simp [hu_pos.ne']; ring
    rw [hdot] at hCP_raw
    have hle : w * (1 - ((1 + ε) * x_ + J - ε * E)) ≤ (1 + ε) * Dn := by
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hCP_raw hYY_pos)
    rwa [hE_eq_u]
  have hAC_sc : (1 - ((1 + ε) * x_ + J - ε * E)) * (k * w - C * x_ - ε * E) ≥ (1 + ε) * (k * Dn - C * Nn) := by
    have hdot : ⟪x 2 - x 1, x 5 - x 6⟫ =
        ((1 - ((1 + ε) * x_ + J - ε * E)) * (k * w - C * x_ - ε * E) - (1 + ε) * (k * Dn - C * Nn)) * YY := by
      rw [eA, eC]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hHY, hBY, hYB, hHB, hBB, show ⟪Y_v, Y_v⟫ = YY from rfl]
      field_simp [hu_pos.ne']; ring
    rw [hdot] at hAC_raw
    by_contra hc; push Not at hc
    linarith only [hAC_raw, mul_neg_of_neg_of_pos (sub_neg.2 hc) hYY_pos]
  have hEP_sc : (a - h) / (s - 1) / h * Dn +
      ((a - h) / (s - 1) / h * x_ - w + (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1)))) / h) * w ≤ Ln := by
    have eOY : x 0 - x 5 = h • H_v + (-r / u) • B_old + (h * w - r * x_ - δ) • Y_v := by
      have eO : x 0 - x 1 = (-a) • X + b • Y_v + h • Z := by
        dsimp only [X, Y_v, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      rw [show x 0 - x 5 = (x 0 - x 1) - Y_v by dsimp only [Y_v]; module, eO, hX_BH', hZ_BH]
      have hcY : -a * (ε * (x_ - E)) + b + h * v - 1 = h * w - r * x_ - δ := by
        rw [show v = w + ε * (x_ - E) by rw [← hnu_eq]; dsimp only [w]; ring]; dsimp only [r, δ]; ring
      calc (-a) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + b • Y_v + h • (H_v + (1 / g) • B_old + v • Y_v) - Y_v
          = h • H_v + ((-a) * (ε / u) + h * (1 / g)) • B_old + (-a * (ε * (x_ - E)) + b + h * v - 1) • Y_v := by module
        _ = h • H_v + (-r / u) • B_old + (h * w - r * x_ - δ) • Y_v := by
            rw [hcY]; congr 2; dsimp only [r, u, ε]; field_simp [hs1_ne, hne_g]; ring_nf
    have hdot : ⟪x 0 - x 5, P⟫ = (h * Ln - r * Dn + (h * w - r * x_ - δ) * w) * YY := by
      rw [eOY, hP_BH]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hHY, hYH, hBY, hBH, hHH, show ⟪Y_v, Y_v⟫ = YY from rfl]
      field_simp [hu_pos.ne']; ring
    rw [hdot] at hEP_raw
    have hge : 0 ≤ h * Ln - r * Dn + (h * w - r * x_ - δ) * w := by
      exact nonneg_of_mul_nonneg_left hEP_raw hYY_pos
    calc (a - h) / (s - 1) / h * Dn +
            ((a - h) / (s - 1) / h * x_ - w + (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1)))) / h) * w
        = (r * Dn + (r * x_ - h * w + δ) * w) / h := by
          rw [hE_eq_u]; dsimp only [r, δ, ε]; field_simp [H.hh.ne', hs1_ne]
      _ ≤ h * Ln / h := div_le_div_of_nonneg_right (by linarith only [hge]) H.hh.le
      _ = Ln := by field_simp [H.hh.ne']
  have hZV_sc : Ln ≤ ((a - h) / (s - 1) / h - ε) * Dn + (a - h) / (s - 1) / h * ε * Nn := by
    set z_v := ⟪x 0 - x 1, Y_v⟫ / YY
    have eO : x 0 - x 1 = h • H_v + (-r / u) • B_old + (1 - δ - r * x_ + h * w) • Y_v := by
      have eO0 : x 0 - x 1 = (-a) • X + b • Y_v + h • Z := by
        dsimp only [X, Y_v, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      rw [eO0, hX_BH', hZ_BH]
      have hcY : -a * (ε * (x_ - E)) + b + h * v = 1 - δ - r * x_ + h * w := by
        rw [show v = w + ε * (x_ - E) by rw [← hnu_eq]; dsimp only [w]; ring]; dsimp only [r, δ]; ring
      calc (-a) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + b • Y_v + h • (H_v + (1 / g) • B_old + v • Y_v)
          = h • H_v + ((-a) * (ε / u) + h * (1 / g)) • B_old + (-a * (ε * (x_ - E)) + b + h * v) • Y_v := by module
        _ = h • H_v + (-r / u) • B_old + (1 - δ - r * x_ + h * w) • Y_v := by
            rw [hcY]; congr 2; dsimp only [r, u, ε]; field_simp [hs1_ne, hne_g]; ring_nf
    have hz_eq : z_v = 1 - δ - r * x_ + h * w := by
      dsimp only [z_v]; rw [eO, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        hHY, hBY, show ⟪Y_v, Y_v⟫ = YY from rfl]; field_simp [hYY_ne]; ring
    have eV : (1 / h) • ((x 0 - x 1) - z_v • Y_v) = H_v + (-R / u) • B_old := by
      rw [eO, hz_eq]
      calc (1 / h) • (h • H_v + (-r / u) • B_old + (1 - δ - r * x_ + h * w) • Y_v -
              (1 - δ - r * x_ + h * w) • Y_v)
          = ((1 / h) * h) • H_v + ((1 / h) * (-r / u)) • B_old := by module
        _ = H_v + (-R / u) • B_old := by rw [one_div_mul_cancel H.hh.ne', one_smul]; congr 2; dsimp only [R]; ring
    have hdot : ⟪Z, (1 / h) • ((x 0 - x 1) - z_v • Y_v)⟫ = (Ln - (R - ε) * Dn - R * ε * Nn) * YY := by
      rw [eV, hZ_BH]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hHH, hHB, hBH, hBB, hYH, hYB]
      dsimp only [u, ε]; field_simp [hs1_ne, hne_g]; ring
    rw [hdot] at hZV_raw
    have hle : Ln - (R - ε) * Dn - R * ε * Nn ≤ 0 := by
      exact nonpos_of_mul_nonpos_left hZV_raw hYY_pos
    rw [show (a - h) / (s - 1) / h = R by dsimp only [R, r, ε]; ring]; linarith only [hle]
  have hAX_neg_sc : nu ≤ 0 →
      k * Dn - (c - k) / (s - 1) * Nn + (x_ - e / (g / (s - 1))) * (k * w - (c - k) / (s - 1) * x_ - ε * (e / (g / (s - 1)))) ≤ 0 := by
    intro hnu
    have hAX' := hAXn_raw (by rw [hXY]; exact mul_nonpos_of_nonpos_of_nonneg hnu hYY_pos.le)
    have hdot : ⟪x 2 - x 1, X⟫ = ε * (k * Dn - C * Nn + (x_ - E) * (k * w - C * x_ - ε * E)) * YY := by
      rw [eA, hX_BH']
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hHY, hBY, hYB, hHB, hBB, show ⟪Y_v, Y_v⟫ = YY from rfl]
      field_simp [hu_pos.ne']; ring
    rw [hdot] at hAX'
    have hle : k * Dn - C * Nn + (x_ - E) * (k * w - C * x_ - ε * E) ≤ 0 := by
      exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_left hAX' hYY_pos) hε_pos
    rw [show (c - k) / (s - 1) = C by dsimp only [C, ε]; ring, hE_eq_u]; exact hle
  have hAX_pos_sc : 0 ≤ nu → k * Dn - (c - k) / (s - 1) * Nn ≤ 0 := by
    intro hnu
    have hAX' := hAXp_raw (by rw [hXY]; exact mul_nonneg hnu hYY_pos.le)
    have hperp : nu • Y_v - X = (-(ε / u)) • B_old := by
      rw [hX_BH, show (1 : ℝ) / g = ε / u by dsimp only [u, ε]; field_simp [hs1_ne, hg_pos.ne']]; module
    have hdot : ⟪x 2 - x 1, nu • Y_v - X⟫ = ε * (C * Nn - k * Dn) * YY := by
      rw [eA, hperp]
      simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hHB, hBB, hYB]
      field_simp [hu_pos.ne']; ring
    have hAX'' : 0 ≤ YY * ⟪x 2 - x 1, nu • Y_v - X⟫ := by
      have heq : ⟪x 4 - x 1, x 5 - x 1⟫ • (x 5 - x 1) - YY • (x 4 - x 1) = YY • (nu • Y_v - X) := by
        rw [hXY]; dsimp only [X, Y_v]; module
      rwa [heq, real_inner_smul_right] at hAX'
    rw [hdot] at hAX''
    have hge' : 0 ≤ C * Nn - k * Dn := by
      by_contra hc; push Not at hc
      linarith only [hAX'', mul_neg_of_pos_of_neg hYY_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hε_pos hc) hYY_pos)]
    rw [show (c - k) / (s - 1) = C by dsimp only [C, ε]; ring]; linarith only [hge']
  exact ⟨hYT_sc, hUY_raw_sc, hUY_sc, hv_le, hOB_sc, hCP_sc, hAC_sc, hEP_sc, hZV_sc, hAX_neg_sc, hAX_pos_sc⟩

set_option maxHeartbeats 1000000 in
/-- `δ` bounds (a block of `wallA28_ofT`). -/
private lemma a28w_delta :
    ∀ (x : Fin 7 → Euc(3)),
    ∀ (N : NF29 x),
    let a : ℝ := -N.a0
    let b : ℝ := N.b0
    let h : ℝ := N.h0
    let c : ℝ := -N.a2
    let e : ℝ := -N.b2
    let k : ℝ := N.h2
    let s : ℝ := N.s
    let t : ℝ := N.t
    (Cvx a b h c e k s t) →
    let ε : ℝ := 1 / (s - 1)
    let g : ℝ := 1 + c - k
    let u : ℝ := g * ε
    let r : ℝ := (a - h) * ε
    let R : ℝ := r / h
    let E : ℝ := e / u
    let δ : ℝ := 1 - b - r * E
    (s - 1 ≠ 0) →
    (0 < ε) →
    (0 < g) →
    (1 < R) →
    (e / (g / (s - 1)) = E) →
    let YY : ℝ := ⟪x 5 - x 1, x 5 - x 1⟫
    let X : Euc(3) := x 4 - x 1
    let Y_v : Euc(3) := x 5 - x 1
    let Z : Euc(3) := x 3 - x 1
    let P : Euc(3) := x 3 - x 4
    let nu : ℝ := ⟪X, Y_v⟫ / YY
    let v : ℝ := ⟪Z, Y_v⟫ / YY
    let w : ℝ := v - nu
    let x_ : ℝ := (s - 1) * nu + E
    let F : Euc(3) := g • X + e • Y_v
    let B_old : Euc(3) := F - (g * nu + e) • Y_v
    let H_v : Euc(3) := P - w • Y_v
    let Nn : ℝ := ⟪B_old, B_old⟫ / YY / u ^ 2
    let Dn : ℝ := ⟪B_old, H_v⟫ / YY / u
    let Ln : ℝ := ⟪H_v, H_v⟫ / YY
    (w ≤ (a - h) / (s - 1) / h * x_) →
    ((a - h) / (s - 1) / h * Dn + ((a - h) / (s - 1) / h * x_ - w + (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1)))) / h) * w ≤ Ln) →
    (Ln ≤ ((a - h) / (s - 1) / h - ε) * Dn + (a - h) / (s - 1) / h * ε * Nn) →
    (1 - (1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1))))) - (a - h) * (1 / (s - 1)) * x_ + h * (v - nu) ≤ 1) →
    (Nn ≤ v - nu) →
    (Nn ≤ Dn) →
    (0 < w) →
    ((a - h) / (s - 1) / h = R) ∧ (Ln ≤ R * Dn + ε * (R * Nn - Dn)) ∧ (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1))) ≤ 1 / (s - 1) * ((a - h) / (s - 1) - h)) ∧ (1 - (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1)))) - (a - h) / (s - 1) * x_ + h * w ≤ 1) := by
  intro x N a b h c e k s t H ε g u r R E δ hs1_ne hε_pos hg_pos hR1 hE_eq_u YY X Y_v Z P nu v w x_ F B_old H_v Nn Dn Ln hYT_sc hEP_sc hZV_sc hz_le1 hN_le_w hN_le_D hw_pos
  have hR_eq_sc : (a - h) / (s - 1) / h = R := by dsimp only [R, r, ε]; ring
  have hL_le_Rstar : Ln ≤ R * Dn + ε * (R * Nn - Dn) := by rw [hR_eq_sc] at hZV_sc; linarith only [hZV_sc]
  have hδ_imp : δ ≤ ε * (r - h) :=
    a28_delta_improved (L := Ln) H.hh hR1 (by dsimp only [R]; field_simp [H.hh.ne']) hε_pos hw_pos hN_le_w hN_le_D
      (by rwa [hR_eq_sc] at hYT_sc)
      (by
        rw [hR_eq_sc, hE_eq_u] at hEP_sc
        have : (a - h) / (s - 1) = r := by dsimp only [r, ε]; ring
        have hδeq : 1 - b - r * E = δ := rfl
        rw [this, hδeq] at hEP_sc
        exact hEP_sc)
      (by rwa [hR_eq_sc] at hZV_sc)
  have hδ_imp' : 1 - b - (a - h) / (s - 1) * (e / (g / (s - 1))) ≤ 1 / (s - 1) * ((a - h) / (s - 1) - h) := by
    have hl : (a - h) / (s - 1) * (e / (g / (s - 1))) = r * E := by
      dsimp only [r, E, u, ε]; field_simp [hs1_ne, hg_pos.ne']
    have hr : 1 / (s - 1) * ((a - h) / (s - 1) - h) = ε * (r - h) := by dsimp only [r, ε]; ring
    rw [hl, hr]; exact hδ_imp
  have hz_le1' : 1 - (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1)))) - (a - h) / (s - 1) * x_ + h * w ≤ 1 := by
    have h1' : (a - h) / (s - 1) * (e / (g / (s - 1))) = r * E := by
      dsimp only [r, E, u, ε]; field_simp [hs1_ne, hg_pos.ne']
    rw [h1', show (a - h) / (s - 1) = r by dsimp only [r, ε]; ring]; exact hz_le1
  exact ⟨hR_eq_sc, hL_le_Rstar, hδ_imp', hz_le1'⟩

set_option maxHeartbeats 1000000 in
/-- `D > 0.8931 w` and the rows after it (a block of `wallA28_ofT`). -/
private lemma a28w_D_lb :
    ∀ (x : Fin 7 → Euc(3)),
    ∀ (N : NF29 x),
    let a : ℝ := -N.a0
    (28 ≤ a) →
    let b : ℝ := N.b0
    let h : ℝ := N.h0
    let c : ℝ := -N.a2
    let e : ℝ := -N.b2
    let k : ℝ := N.h2
    (a * (1 - k) - c * (1 - h) < 0) →
    (a * (k - 1) < h * c) →
    let s : ℝ := N.s
    (1 < s) →
    let t : ℝ := N.t
    (t < 1) →
    (Cvx a b h c e k s t) →
    (h ≤ 1) →
    let ε : ℝ := 1 / (s - 1)
    let g : ℝ := 1 + c - k
    ((1 - b) * g ≠ (a - h) * e) →
    (1 < s → a * (1 - k) - c * (1 - h) < 0 → a * (k - 1) < h * c → (1 - b) * g ≠ (a - h) * e → (1 - t) * a ≤ s * (b + h)) →
    let u : ℝ := g * ε
    let C : ℝ := (c - k) * ε
    let r : ℝ := (a - h) * ε
    let R : ℝ := r / h
    let E : ℝ := e / u
    let δ : ℝ := 1 - b - r * E
    let J : ℝ := t - E
    (0 < s - 1) →
    (s - 1 ≠ 0) →
    (0 < ε) →
    (0 < g) →
    (1 + c - k ≠ 0) →
    (0 < u) →
    (0 ≤ δ) →
    (e / (g / (s - 1)) = E) →
    let YY : ℝ := ⟪x 5 - x 1, x 5 - x 1⟫
    (0 < YY) →
    let X : Euc(3) := x 4 - x 1
    let Y_v : Euc(3) := x 5 - x 1
    let Z : Euc(3) := x 3 - x 1
    let P : Euc(3) := x 3 - x 4
    (⟪x 5 - x 6, P⟫ ≤ 0) →
    let nu : ℝ := ⟪X, Y_v⟫ / YY
    let v : ℝ := ⟪Z, Y_v⟫ / YY
    let w : ℝ := v - nu
    let x_ : ℝ := (s - 1) * nu + E
    let F : Euc(3) := g • X + e • Y_v
    let B_old : Euc(3) := F - (g * nu + e) • Y_v
    let H_v : Euc(3) := P - w • Y_v
    let Nn : ℝ := ⟪B_old, B_old⟫ / YY / u ^ 2
    let Dn : ℝ := ⟪B_old, H_v⟫ / YY / u
    let Ln : ℝ := ⟪H_v, H_v⟫ / YY
    (⟪Y_v, P⟫ = w * YY) →
    (⟪B_old, Y_v⟫ = 0) →
    (⟪H_v, Y_v⟫ = 0) →
    (⟪Y_v, H_v⟫ = 0) →
    (⟪B_old, H_v⟫ = u * Dn * YY) →
    (⟪H_v, H_v⟫ = Ln * YY) →
    (Z = H_v + (1 / g) • B_old + v • Y_v) →
    (X = (ε / u) • B_old + (ε * (x_ - E)) • Y_v) →
    (P = H_v + w • Y_v) →
    (nu = ε * (x_ - E)) →
    ((c - k) * ε * E - e = -ε * E) →
    (0 ≤ ⟪x 0 - x 2, x 3 - x 4⟫) →
    (s * nu + t ≤ v) →
    ((1 + ε) * Nn ≤ (t + (s - 1) * nu) * (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1)))))) →
    ((1 - v) * (v - nu) / (1 + 1 / (s - 1)) ≤ Dn) →
    (0 < w) →
    (v ≤ 1 / a) →
    (1 - (1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1))))) - (a - h) * (1 / (s - 1)) * x_ + h * (v - nu) ≤ 1 - (1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1)))))) →
    (8931 / 10000 * w < Dn) ∧ ((k * R - C) * Dn + (k - h) * (Ln - R * Dn) ≤ (1 - δ - r * x_ + h * w - (k * w - C * x_ - ε * E)) * w) ∧ (0 < ⟪X, P⟫ / YY) ∧ ((1 + ε) * Nn ≤ (1 - ((1 + ε) * x_ + J - ε * E)) * w) := by
  intro x N a hge b h c e k hq hJ s hs t ht H h1 ε g hm1ne hE01 u C r R E δ J hs1_pos hs1_ne hε_pos hg_pos hne_g hu_pos hδ_nn hE_eq_u YY hYY_pos X Y_v Z P hCP_raw nu v w x_ F B_old H_v Nn Dn Ln hYP hBY hHY hYH hBH hHH hZ_BH hX_BH' hP_BH hnu_eq hεE hOAP_raw hUY_raw_sc hOB_sc hD_lb_ex hw_pos hv_ub_a hz_le_1d
  have hD_lb_945 : (8931 : ℝ) / 10000 * w < Dn := by
    have h1' : s ≥ (756 : ℝ) / 55 := by
      have h1mv_pos : 0 < 1 - v := by have : v ≤ 1 / 28 := le_trans hv_ub_a (one_div_le_one_div_of_le (by norm_num) hge); linarith
      have hE01' : a * (1 - v) ≤ s * (1 - δ + h * (1 - v)) := by
        have hz_eq : 1 - δ - r * x_ + h * w = b - a * nu + h * v := by
          have hrx : r * x_ = (a - h) * nu + r * E := by dsimp only [r, x_, ε]; field_simp [hs1_ne]
          dsimp only [δ, w]; linarith only [hrx]
        have ha1 : a * (1 - v) ≤ s * (b + h - a * nu) := by
          nlinarith only [hUY_raw_sc, hE01 hs hq hJ hm1ne, H.ha]
        have ha2 : b + h - a * nu = (1 - δ - r * x_ + h * w) + h * (1 - v) := by linarith only [hz_eq]
        rw [ha2] at ha1; nlinarith only [ha1, hz_le_1d, H.hs]
      have hv_28 : v ≤ 1 / 28 := le_trans hv_ub_a (one_div_le_one_div_of_le (by norm_num) hge)
      have h1mv_pos : 0 < 1 - v := by linarith only [hv_28]
      have h1_le : 1 - δ + h * (1 - v) ≤ 1 + (1 - v) := by
        have h1d : 1 - δ ≤ 1 := by linarith only [hδ_nn]
        have hh1v : h * (1 - v) ≤ 1 - v := by nlinarith only [h1, h1mv_pos]
        linarith only [h1d, hh1v]
      have hmul1 : a * (1 - v) ≤ s * (1 + (1 - v)) :=
        le_trans hE01' (mul_le_mul_of_nonneg_left h1_le H.hs.le)
      have h1mv_lb : (27 : ℝ) / 28 ≤ 1 - v := by linarith only [hv_28]
      nlinarith only [hmul1, hge, h1mv_lb, H.hs]
    have hε_tight : ε ≤ (55 : ℝ) / 701 := by
      dsimp only [ε]; rw [div_le_div_iff₀ hs1_pos (by norm_num : (0 : ℝ) < 701)]; linarith only [h1']
    have hv_28 : v ≤ 1 / 28 := le_trans hv_ub_a (one_div_le_one_div_of_le (by norm_num) hge)
    have hq' : (8931 : ℝ) / 10000 < (1 - v) / (1 + ε) := by
      rw [lt_div_iff₀ (by linarith only [hε_pos])]; nlinarith only [hv_28, hε_tight]
    calc (8931 : ℝ) / 10000 * w < (1 - v) / (1 + ε) * w := mul_lt_mul_of_pos_right hq' hw_pos
      _ = (1 - v) * w / (1 + ε) := by ring
      _ ≤ Dn := hD_lb_ex
  -- (O - A).P ≥ 0 translated to hOA_sc
  have hOA_sc : (k * R - C) * Dn + (k - h) * (Ln - R * Dn) ≤ ((1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E)) * w := by
    have eOA : x 0 - x 2 = (h - k) • H_v + ((C - r) / u) • B_old + ((1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E)) • Y_v := by
      have eO0 : x 0 - x 1 = (-a) • X + b • Y_v + h • Z := by
        dsimp only [X, Y_v, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      have eA0 : x 2 - x 1 = (-c) • X + (-e) • Y_v + k • Z := by
        dsimp only [X, Y_v, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
      rw [show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by module, eO0, eA0, hX_BH', hZ_BH]
      have hcY : -a * (ε * (x_ - E)) + b + h * v - (-c * (ε * (x_ - E)) + -e + k * v) =
          (1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E) := by
        rw [show v = w + ε * (x_ - E) by rw [← hnu_eq]; dsimp only [w]; ring]
        dsimp only [r, C, δ]; linarith only [hεE]
      calc (-a) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + b • Y_v + h • (H_v + (1 / g) • B_old + v • Y_v) -
            ((-c) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + (-e) • Y_v + k • (H_v + (1 / g) • B_old + v • Y_v))
          = (h - k) • H_v + ((c - a + h - k) * (1 / g)) • B_old +
              (-a * (ε * (x_ - E)) + b + h * v - (-c * (ε * (x_ - E)) + -e + k * v)) • Y_v := by
            rw [show (1 : ℝ) / g = ε / u by dsimp only [u, ε]; field_simp [hs1_ne, hg_pos.ne']]; module
        _ = (h - k) • H_v + ((C - r) / u) • B_old + ((1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E)) • Y_v := by
            rw [hcY]; congr 2; dsimp only [C, r, u, ε]; field_simp [hs1_ne, hne_g]; ring_nf
    have hdot : ⟪x 0 - x 2, P⟫ =
        ((C - r) * Dn + (h - k) * Ln + ((1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E)) * w) * YY := by
      rw [eOA, hP_BH]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                 hHY, hYH, hBY, hBH, hHH, show ⟪Y_v, Y_v⟫ = YY from rfl]
      field_simp [hu_pos.ne']; ring
    rw [hdot] at hOAP_raw
    have hge' : 0 ≤ (C - r) * Dn + (h - k) * Ln + ((1 - δ - r * x_ + h * w) - (k * w - C * x_ - ε * E)) * w := by
      exact nonneg_of_mul_nonneg_left hOAP_raw hYY_pos
    have hr_eq : r = h * R := by dsimp only [R]; field_simp [H.hh.ne']
    have hid : (k * R - C) * Dn + (k - h) * (Ln - R * Dn) = -((C - r) * Dn + (h - k) * Ln) := by
      rw [hr_eq]; ring
    linarith only [hge', hid]
  have hXP_pos : 0 < ⟪X, P⟫ / YY := by
    have eC' : x 5 - x 6 = (1 - t) • Y_v - s • X := by
      dsimp only [X, Y_v]; rw [N.x5, N.x6, N.x4, N.x1]; simp only [nfP]; module
    have hdot : ⟪x 5 - x 6, P⟫ = (1 - t) * w * YY - s * ⟪X, P⟫ := by
      rw [eC', inner_sub_left, real_inner_smul_left, real_inner_smul_left, hYP]; ring
    rw [hdot] at hCP_raw
    have : 0 < s * ⟪X, P⟫ := by
      have hp : 0 < (1 - t) * w * YY := mul_pos (mul_pos (by linarith only [ht]) hw_pos) hYY_pos
      linarith only [hCP_raw, hp]
    exact div_pos (pos_of_mul_pos_right this H.hs.le) hYY_pos
  have hN_cy_le_w : (1 + ε) * Nn ≤ (1 - ((1 + ε) * x_ + J - ε * E)) * w := by
    have hby_le_w : t + (s - 1) * nu ≤ w := by
      dsimp only [w]; linarith only [hUY_raw_sc]
    have hcy_nn : 0 ≤ 1 - ((1 + ε) * x_ + J - ε * E) := by
      have : s * nu + t = (1 + ε) * x_ + J - ε * E := by
        rw [hnu_eq]; dsimp only [J, ε]; field_simp [hs1_ne]; ring
      have : v ≤ 1 / 28 := le_trans hv_ub_a (one_div_le_one_div_of_le (by norm_num) hge)
      linarith only [hUY_raw_sc, ‹s * nu + t = _›, this]
    have hOB' : (1 + ε) * Nn ≤ (t + (s - 1) * nu) * (1 - ((1 + ε) * x_ + J - ε * E)) := by
      rwa [hE_eq_u] at hOB_sc
    exact le_trans hOB' (by
      have := mul_le_mul_of_nonneg_right hby_le_w hcy_nn
      linarith only [this])
  exact ⟨hD_lb_945, hOA_sc, hXP_pos, hN_cy_le_w⟩

set_option maxHeartbeats 1000000 in
/-- Branch `k < 1` (a block of `wallA28_ofT`). -/
private lemma a28w_k_lt_one :
    ∀ (x : Fin 7 → Euc(3)),
    ∀ (N : NF29 x),
    let a : ℝ := -N.a0
    (28 ≤ a) →
    let b : ℝ := N.b0
    let h : ℝ := N.h0
    let c : ℝ := -N.a2
    let e : ℝ := -N.b2
    let k : ℝ := N.h2
    (a * (1 - k) - c * (1 - h) < 0) →
    (a * (k - 1) < h * c) →
    let s : ℝ := N.s
    (1 < s) →
    let t : ℝ := N.t
    (Cvx a b h c e k s t) →
    (h ≤ 1) →
    (h < k) →
    let ε : ℝ := 1 / (s - 1)
    let g : ℝ := 1 + c - k
    ((1 - b) * g ≠ (a - h) * e) →
    (1 < s → a * (1 - k) - c * (1 - h) < 0 → a * (k - 1) < h * c → (1 - b) * g ≠ (a - h) * e → h < k * a - h * c ∧ (k < 1 → k * b + h * e < k * a - h * c ∧ c < a)) →
    let u : ℝ := g * ε
    let C : ℝ := (c - k) * ε
    let r : ℝ := (a - h) * ε
    let R : ℝ := r / h
    let E : ℝ := e / u
    let δ : ℝ := 1 - b - r * E
    (s - 1 ≠ 0) →
    (0 < ε) →
    (0 < g) →
    (1 + c - k ≠ 0) →
    (0 < u) →
    (0 < E) →
    (1 < R) →
    (0 < r) →
    (E < 1) →
    (0 ≤ δ) →
    let YY : ℝ := ⟪x 5 - x 1, x 5 - x 1⟫
    (0 < YY) →
    let X : Euc(3) := x 4 - x 1
    let Y_v : Euc(3) := x 5 - x 1
    let Z : Euc(3) := x 3 - x 1
    let P : Euc(3) := x 3 - x 4
    let nu : ℝ := ⟪X, Y_v⟫ / YY
    let v : ℝ := ⟪Z, Y_v⟫ / YY
    let w : ℝ := v - nu
    let x_ : ℝ := (s - 1) * nu + E
    let F : Euc(3) := g • X + e • Y_v
    let B_old : Euc(3) := F - (g * nu + e) • Y_v
    let H_v : Euc(3) := P - w • Y_v
    let Nn : ℝ := ⟪B_old, B_old⟫ / YY / u ^ 2
    let Dn : ℝ := ⟪B_old, H_v⟫ / YY / u
    let Ln : ℝ := ⟪H_v, H_v⟫ / YY
    (⟪B_old, Y_v⟫ = 0) →
    (⟪Y_v, B_old⟫ = 0) →
    (⟪H_v, Y_v⟫ = 0) →
    (⟪Y_v, H_v⟫ = 0) →
    (⟪B_old, B_old⟫ = u ^ 2 * Nn * YY) →
    (⟪B_old, H_v⟫ = u * Dn * YY) →
    (⟪H_v, B_old⟫ = u * Dn * YY) →
    (⟪H_v, H_v⟫ = Ln * YY) →
    (Z = H_v + (1 / g) • B_old + v • Y_v) →
    (X = (ε / u) • B_old + (ε * (x_ - E)) • Y_v) →
    (P = H_v + w • Y_v) →
    (nu = ε * (x_ - E)) →
    (0 < Nn) →
    (N.h2 < 1 → ⟪x 0 - x 3, x 4 - x 1 + ((N.b0 * (1 - N.h2) + -N.b2 * (1 - N.h0)) / -(-N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0))) • (x 5 - x 1)⟫ ≤ 0) →
    (N.h2 < 1 → ⟪x 2 - x 4, x 2 - x 3⟫ ≤ 0) →
    (w ≤ (a - h) / (s - 1) / h * x_) →
    (0 < x_) →
    (v - nu ≤ 1 / a) →
    (Nn ≤ v - nu) →
    (Nn ≤ Dn) →
    ((1 - v) * (v - nu) / (1 + 1 / (s - 1)) ≤ Dn) →
    (Dn ≤ (a - h) * (1 / (s - 1)) / h * Nn) →
    ((a - h) * (1 / (s - 1)) / h * Dn ≤ Ln) →
    (Dn ≤ ((c - k) * (1 / (s - 1)) / k + 1) * (v - nu)) →
    (0 < w) →
    (0 < Dn) →
    ((a - h) / (s - 1) / h = R) →
    (Ln ≤ R * Dn + ε * (R * Nn - Dn)) →
    (1 / (s - 1) < 79 / 1000) →
    ((a - h) * (1 / (s - 1)) - h < 112 / 100) →
    ((a - h) * (1 / (s - 1)) < 212 / 100) →
    (1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1)))) < 89 / 1000) →
    (893 / 1000 * (v - nu) < Dn) →
    (83 / 100 < 1 - (1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1))))) - (a - h) * (1 / (s - 1)) * x_ + h * (v - nu) - v) →
    ((a - 1 - 1 / (s - 1)) * (v - nu) ≤ 1 - (1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1))))) - (a - h) * (1 / (s - 1)) * x_ + h * (v - nu) - v) →
    (245 / 280 * a ≤ (a - 1 - 1 / (s - 1)) * (1 - (1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1))))))) →
    (v ≤ 1 / a) →
    ((k * R - C) * Dn + (k - h) * (Ln - R * Dn) ≤ (1 - δ - r * x_ + h * w - (k * w - C * x_ - ε * E)) * w) →
    (R < 326 / 100 → (1 ≤ k → k * R < u + 1) → ∀ (K d c0 : ℝ), K = max 1 k → 884 / 1000 < k → 0 ≤ 1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1)))) → (c - k) * (1 / (s - 1)) - k * (⟪(1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1) - ((1 + c - k) * (⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) + e) • (x 5 - x 1), x 3 - x 4 - (⟪x 3 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ - ⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) • (x 5 - x 1)⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ / ((1 + c - k) * (1 / (s - 1))) / (⟪(1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1) - ((1 + c - k) * (⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) + e) • (x 5 - x 1), (1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1) - ((1 + c - k) * (⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) + e) • (x 5 - x 1)⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ / ((1 + c - k) * (1 / (s - 1))) ^ 2)) < d → k < 1 ∧ K = 1 ∧ d = 79 / 1000 ∧ c0 = 201 / 1000 ∨ 1 ≤ k ∧ K ≤ 1038 / 1000 ∧ d = 11 / 1000 ∧ c0 = 160 / 1000 → False) →
    (k < 1) →
    False := by
  intro x N a hge b h c e k hq hJ s hs t H h1 hhk ε g hm1ne hK2S u C r R E δ hs1_ne hε_pos hg_pos hne_g hu_pos hE_pos hR1 hr_pos hE_lt1 hδ_nn YY hYY_pos X Y_v Z P nu v w x_ F B_old H_v Nn Dn Ln hBY hYB hHY hYH hBB hBH hHB hHH hZ_BH hX_BH' hP_BH hnu_eq hNn_pos hW18_raw hflt_raw hYT_sc hx_pos hw_ub hN_le_w hN_le_D hD_lb_ex hD_le_RN hRD_le_L hD_Ckw hw_pos hDn_pos hR_eq_sc hL_le_Rstar hε_lt hrh_lt hr_lt hδ_lt hD_lb hzv_gt hzv_ge_aw hdenom hv_ub_a hOA_sc close hk1
  · -- Branch 1: k < 1
    obtain ⟨-, hca⟩ := (hK2S hs hq hJ hm1ne).2 hk1
    have hCr : C < r := by dsimp only [C, r]; nlinarith only [hca, hhk, hε_pos]
    have hC_eq : C = u - ε := by dsimp only [C, u, g]; ring
    have hden_pos : 0 < c * (1 - h) - a * (1 - k) := by linarith only [hq]
    set lam18 := (b * (1 - k) + e * (1 - h)) / (c * (1 - h) - a * (1 - k))
    have hW18_full : (x_ + lam18 / ε - E) * (1 - δ - r * x_ + h * w - v) ≤ (r + ε) * Nn + (1 - h) * Dn := by
      have hW18' : ⟪x 0 - x 3, X + lam18 • Y_v⟫ ≤ 0 := by
        have hlam_eq : (b * (1 - k) + e * (1 - h)) / -(a * (1 - k) - c * (1 - h)) = lam18 := by
          dsimp only [lam18]; congr 1; ring
        have h0 := hW18_raw hk1; rwa [hlam_eq] at h0
      have eOZ : x 0 - x 3 = (h - 1) • H_v + (-(r + ε) / u) • B_old + (1 - δ - r * x_ + h * w - v) • Y_v := by
        have eO0 : x 0 - x 1 = (-a) • X + b • Y_v + h • Z := by
          dsimp only [X, Y_v, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
        rw [show x 0 - x 3 = (x 0 - x 1) - Z by dsimp only [Z]; module, eO0, hX_BH', hZ_BH]
        have hcY : -a * (ε * (x_ - E)) + b + h * v - v = 1 - δ - r * x_ + h * w - v := by
          rw [show v = w + ε * (x_ - E) by rw [← hnu_eq]; dsimp only [w]; ring]; dsimp only [r, δ]; ring
        calc (-a) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + b • Y_v + h • (H_v + (1 / g) • B_old + v • Y_v) -
                (H_v + (1 / g) • B_old + v • Y_v)
            = (h - 1) • H_v + ((-a) * (ε / u) + (h - 1) * (1 / g)) • B_old + (-a * (ε * (x_ - E)) + b + h * v - v) • Y_v := by module
          _ = (h - 1) • H_v + (-(r + ε) / u) • B_old + (1 - δ - r * x_ + h * w - v) • Y_v := by
              rw [hcY]; congr 2; dsimp only [r, u, ε]; field_simp [hs1_ne, hne_g]; ring_nf
      have eXlam : X + lam18 • Y_v = (ε / u) • B_old + (ε * (x_ + lam18 / ε - E)) • Y_v := by
        rw [hX_BH', add_assoc, ← add_smul]; congr 2; field_simp [hε_pos.ne']; ring
      have hdot : ⟪x 0 - x 3, X + lam18 • Y_v⟫ =
          ε * ((x_ + lam18 / ε - E) * (1 - δ - r * x_ + h * w - v) - (r + ε) * Nn - (1 - h) * Dn) * YY := by
        rw [eOZ, eXlam]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                   hHY, hBY, hYB, hHB, hBB, show ⟪Y_v, Y_v⟫ = YY from rfl]
        field_simp [hu_pos.ne']; ring
      rw [hdot] at hW18'
      by_contra hc; push Not at hc
      linarith only [hW18', mul_pos (mul_pos hε_pos (sub_pos.2 hc)) hYY_pos]
    have hlam18_lb : (1 - k) * (1 - δ) ≤ ε * (c * (1 - h) - a * (1 - k)) * (lam18 / ε - E) :=
      of_lam18_lb (e := e) (b := b) (g := g) (u := u) (r := r) hk1 hε_pos hg_pos rfl rfl rfl rfl hE_pos hden_pos rfl rfl
    have hW18_base : (1 - k) * (1 - δ) * (a - 1 - ε) * w ≤ a * ε * (k - h) * ((r + ε) * Nn + (1 - h) * Dn) :=
      of_W18_base (c := c) (x_ := x_) (zv := 1 - δ - r * x_ + h * w - v) (L := lam18 / ε - E) hden_pos h1 hk1 H.ha hca
        (by linarith only [hzv_gt]) hzv_ge_aw (by
          have e1 : x_ + lam18 / ε - E = x_ + (lam18 / ε - E) := by ring
          rw [← e1]; exact hW18_full) hx_pos hlam18_lb hε_pos (by linarith only [hδ_lt]) hr_pos hNn_pos.le hDn_pos.le
    have hOA_bd : (k * R - C) * ((1 - v) / (1 + ε)) ≤ 1 + ε :=
      of_OA_bd (a := a) (c := c) (s := s) (g := g) (u := u) (r := r) (δ := δ) (x_ := x_) (w := w) (E := E) (Dn := Dn) (Ln := Ln)
        hhk hw_pos hCr hx_pos hε_pos hE_lt1 hδ_nn hRD_le_L hOA_sc H.hh hg_pos rfl rfl rfl rfl hC_eq rfl
        (hK2S hs hq hJ hm1ne).1 hD_lb_ex
    have hv_28 : v ≤ (1 : ℝ) / 28 := le_trans hv_ub_a (one_div_le_one_div_of_le (by norm_num) hge)
    obtain ⟨hkR_C, hR_lt, hk_gt⟩ := a28_rate_lt hge H.hh h1 H.hk hk1 hR1
      (by dsimp only [R]; field_simp [H.hh.ne']) (by dsimp only [r, ε]) hCr
      hε_pos hε_lt hv_28 hrh_lt hdenom hw_pos hNn_pos.le hN_le_w hDn_pos.le hD_le_RN hD_Ckw hOA_bd hW18_base
    have hW18_x : (1 - k) * (1 - δ) * (a - 1 - ε) * w ≤
        u * (1 - h) * ((r + ε) * Nn + (1 - h) * Dn - x_ * (83 : ℝ) / 100) :=
      of_W18_x (a := a) (c := c) (g := g) (zv := 1 - δ - r * x_ + h * w - v) (L := lam18 / ε - E) hk1 h1 H.ha rfl rfl hε_pos
        hzv_gt (by
          have e1 : x_ + lam18 / ε - E = x_ + (lam18 / ε - E) := by ring
          rw [← e1]; exact hW18_full) hx_pos (by linarith only [hδ_lt]) hden_pos hlam18_lb hzv_ge_aw
    have hfar_lt_sc : u ^ 2 * Nn ≤ (2 * k - 1) * u * Dn + k * (1 - k) * Ln + w ^ 2 / 4 := by
      have eAX : x 2 - x 4 = k • H_v + (-u / u) • B_old + (k * w - u * x_) • Y_v := by
        have eA0 : x 2 - x 1 = (-c) • X + (-e) • Y_v + k • Z := by
          dsimp only [X, Y_v, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
        rw [show x 2 - x 4 = (x 2 - x 1) - X by dsimp only [X]; module, eA0, hX_BH', hZ_BH]
        have hcY : -c * (ε * (x_ - E)) + -e + k * v - ε * (x_ - E) = k * w - u * x_ := by
          have hv_eq : v = w + ε * (x_ - E) := by rw [← hnu_eq]; dsimp only [w]; ring
          have huE : u * E = e := by dsimp only [E]; field_simp [hu_pos.ne']
          have hck_u : (c - k + 1) * ε = u := by dsimp only [u, g]; ring
          rw [hv_eq]; nlinarith only [huE, hck_u]
        calc (-c) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + (-e) • Y_v + k • (H_v + (1 / g) • B_old + v • Y_v) -
              ((ε / u) • B_old + (ε * (x_ - E)) • Y_v)
            = k • H_v + ((-c - 1) * (ε / u) + k * (1 / g)) • B_old +
                (-c * (ε * (x_ - E)) + -e + k * v - ε * (x_ - E)) • Y_v := by module
          _ = k • H_v + (-u / u) • B_old + (k * w - u * x_) • Y_v := by
              rw [hcY]; congr 2; congr 1; dsimp only [u, g, ε]; field_simp [hs1_ne, hne_g]; ring
      have eAZ : x 2 - x 3 = (k - 1) • H_v + (-u / u) • B_old + ((k - 1) * w - u * x_) • Y_v := by
        rw [show x 2 - x 3 = (x 2 - x 4) - P by dsimp only [P]; module, eAX, hP_BH]; module
      have hdot : ⟪x 2 - x 4, x 2 - x 3⟫ =
          (u ^ 2 * Nn - (2 * k - 1) * u * Dn + k * (k - 1) * Ln +
            (k * w - u * x_) * ((k - 1) * w - u * x_)) * YY := by
        rw [eAX, eAZ]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                   hHY, hYH, hBY, hYB, hBH, hHB, hHH, hBB, show ⟪Y_v, Y_v⟫ = YY from rfl]
        field_simp [hu_pos.ne']; ring
      rw [hdot] at hflt_raw
      have hle : u ^ 2 * Nn - (2 * k - 1) * u * Dn + k * (k - 1) * Ln +
          (k * w - u * x_) * ((k - 1) * w - u * x_) ≤ 0 := by
        exact nonpos_of_mul_nonpos_left (hflt_raw hk1) hYY_pos
      have hsq : -(k * w - u * x_) * ((k - 1) * w - u * x_) ≤ w ^ 2 / 4 := by
        linarith only [sq_nonneg (u * x_ - (2 * k - 1) * w / 2)]
      linarith only [hle, hsq]
    have hexc := a28_excursion_lt hge H.hh h1 hk_gt hk1 hhk hR1 hR_lt
      (by dsimp only [R]; field_simp [H.hh.ne']) (by dsimp only [r, ε]) hC_eq hCr hr_lt hu_pos hε_pos hε_lt
      hkR_C hdenom hw_pos hw_ub hNn_pos hN_le_w hD_lb hN_le_D hD_le_RN hL_le_Rstar rfl
      (by rwa [hR_eq_sc] at hYT_sc) hW18_x hfar_lt_sc
    exact close hR_lt (fun h => absurd h (not_le_of_gt hk1))
      1 ((79 : ℝ) / 1000) ((201 : ℝ) / 1000) (max_eq_left hk1.le).symm hk_gt hδ_nn hexc
      (Or.inl ⟨hk1, rfl, rfl, rfl⟩)

set_option maxHeartbeats 1000000 in
/-- Branch `1 ≤ k` (a block of `wallA28_ofT`). -/
private lemma a28w_one_le_k :
    ∀ (x : Fin 7 → Euc(3)),
    ∀ (N : NF29 x),
    (WallAK.WallAKNT N) →
    let a : ℝ := -N.a0
    (28 ≤ a) →
    let b : ℝ := N.b0
    let h : ℝ := N.h0
    let c : ℝ := -N.a2
    let e : ℝ := -N.b2
    let k : ℝ := N.h2
    (a * (1 - k) - c * (1 - h) < 0) →
    (a * (k - 1) < h * c) →
    let s : ℝ := N.s
    (1 < s) →
    let t : ℝ := N.t
    (Cvx a b h c e k s t) →
    let ε : ℝ := 1 / (s - 1)
    let g : ℝ := 1 + c - k
    ((1 - b) * g ≠ (a - h) * e) →
    (1 < s → a * (1 - k) - c * (1 - h) < 0 → a * (k - 1) < h * c → (1 - b) * g ≠ (a - h) * e → h < k * a - h * c ∧ (k < 1 → k * b + h * e < k * a - h * c ∧ c < a)) →
    (1 < s → a * (1 - k) - c * (1 - h) < 0 → a * (k - 1) < h * c → (1 - b) * g ≠ (a - h) * e → 1 ≤ k → k * a - h * c < h * s) →
    (1 < s → a * (1 - k) - c * (1 - h) < 0 → a * (k - 1) < h * c → (1 - b) * g ≠ (a - h) * e → 1 ≤ k → (g * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) ≤ (a - h) * (g * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c))) →
    let u : ℝ := g * ε
    let C : ℝ := (c - k) * ε
    let r : ℝ := (a - h) * ε
    let R : ℝ := r / h
    let E : ℝ := e / u
    let δ : ℝ := 1 - b - r * E
    (s - 1 ≠ 0) →
    (0 < ε) →
    (0 < g) →
    (1 + c - k ≠ 0) →
    (0 < u) →
    (0 < E) →
    (1 < R) →
    (E < 1) →
    (0 ≤ δ) →
    let YY : ℝ := ⟪x 5 - x 1, x 5 - x 1⟫
    (0 < YY) →
    let X : Euc(3) := x 4 - x 1
    let Y_v : Euc(3) := x 5 - x 1
    let Z : Euc(3) := x 3 - x 1
    let P : Euc(3) := x 3 - x 4
    let nu : ℝ := ⟪X, Y_v⟫ / YY
    let v : ℝ := ⟪Z, Y_v⟫ / YY
    let w : ℝ := v - nu
    let x_ : ℝ := (s - 1) * nu + E
    let F : Euc(3) := g • X + e • Y_v
    let B_old : Euc(3) := F - (g * nu + e) • Y_v
    let H_v : Euc(3) := P - w • Y_v
    let Nn : ℝ := ⟪B_old, B_old⟫ / YY / u ^ 2
    let Dn : ℝ := ⟪B_old, H_v⟫ / YY / u
    (⟪B_old, Y_v⟫ = 0) →
    (⟪Y_v, B_old⟫ = 0) →
    (⟪Y_v, H_v⟫ = 0) →
    (⟪B_old, B_old⟫ = u ^ 2 * Nn * YY) →
    (⟪B_old, H_v⟫ = u * Dn * YY) →
    (P = H_v + w • Y_v) →
    (0 < Nn) →
    (1 ≤ N.h2 → ⟪(1 + -N.a2 - N.h2) • (x 4 - x 1) + -N.b2 • (x 5 - x 1), (1 + -N.a2 - N.h2) • (x 4 - x 1) + -N.b2 • (x 5 - x 1)⟫ ≤ N.h2 * ⟪(1 + -N.a2 - N.h2) • (x 4 - x 1) + -N.b2 • (x 5 - x 1), x 3 - x 4⟫) →
    (v - nu ≤ 1 / a) →
    (0 < w) →
    (1 / (s - 1) < 79 / 1000) →
    ((a - h) * (1 / (s - 1)) - h < 112 / 100) →
    (893 / 1000 * (v - nu) < Dn) →
    (R < 326 / 100 → (1 ≤ k → k * R < u + 1) → ∀ (K d c0 : ℝ), K = max 1 k → 884 / 1000 < k → 0 ≤ 1 - b - (a - h) * (1 / (s - 1)) * (e / ((1 + c - k) * (1 / (s - 1)))) → (c - k) * (1 / (s - 1)) - k * (⟪(1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1) - ((1 + c - k) * (⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) + e) • (x 5 - x 1), x 3 - x 4 - (⟪x 3 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ - ⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) • (x 5 - x 1)⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ / ((1 + c - k) * (1 / (s - 1))) / (⟪(1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1) - ((1 + c - k) * (⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) + e) • (x 5 - x 1), (1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1) - ((1 + c - k) * (⟪x 4 - x 1, x 5 - x 1⟫ / ⟪x 5 - x 1, x 5 - x 1⟫) + e) • (x 5 - x 1)⟫ / ⟪x 5 - x 1, x 5 - x 1⟫ / ((1 + c - k) * (1 / (s - 1))) ^ 2)) < d → k < 1 ∧ K = 1 ∧ d = 79 / 1000 ∧ c0 = 201 / 1000 ∨ 1 ≤ k ∧ K ≤ 1038 / 1000 ∧ d = 11 / 1000 ∧ c0 = 160 / 1000 → False) →
    (1 ≤ k) →
    False := by
  intro x N hAK a hge b h c e k hq hJ s hs t H ε g hm1ne hK2S hSZS hFar u C r R E δ hs1_ne hε_pos hg_pos hne_g hu_pos hE_pos hR1 hE_lt1 hδ_nn YY hYY_pos X Y_v Z P nu v w x_ F B_old H_v Nn Dn hBY hYB hYH hBB hBH hP_BH hNn_pos hfge_raw hw_ub hw_pos hε_lt hrh_lt hD_lb close hk1
  · -- Branch 2: 1 ≤ k
    have hkR_gt_u : u < k * R := by
      have hK_eq : k * a - h * c = h * (1 + g * (k * R / u - 1)) := by
        dsimp only [R, r, u, g, ε]; field_simp [H.hh.ne', hs1_ne, hne_g]; ring
      have hp1 : 0 < h * (g * (k * R / u - 1)) := by linarith only [(hK2S hs hq hJ hm1ne).1, hK_eq]
      exact (one_lt_div hu_pos).mp (by linarith only [pos_of_mul_pos_right (pos_of_mul_pos_right hp1 H.hh.le) hg_pos.le])
    have hkR_lt_u1 : k * R < u + 1 := by
      have hK_eq : h * s - (k * a - h * c) = h * ((u + 1) - k * R) / ε := by
        dsimp only [R, r, u, g, ε]; field_simp [H.hh.ne', hs1_ne]; ring
      have hp1 : 0 < h * ((u + 1) - k * R) / ε := by linarith only [hSZS hs hq hJ hm1ne hk1, hK_eq]
      have hp2 : 0 < (u + 1) - k * R := pos_of_mul_pos_right ((div_pos_iff_of_pos_right hε_pos).mp hp1) H.hh.le
      linarith only [hp2]
    have hfar_wall_sc : (k * (1 - δ) + h * ε * E) * (u - (k - 1) * R) ≤ r * (1 - k * δ / h + ε * E) := by
      have hden_pos : 0 < g * h / ε := div_pos (mul_pos hg_pos H.hh) hε_pos
      have h1' : (g * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) / (g * h / ε) ≤
          (a - h) * (g * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) / (g * h / ε) :=
        div_le_div_of_nonneg_right (hFar hs hq hJ hm1ne hk1) hden_pos.le
      have hf1 : (g * (k * b + h * e) + e * (k * a - h * c)) / g = k * (1 - δ) + h * ε * E := by
        dsimp only [δ, r, E, u, g, ε]; field_simp [hne_g, hs1_ne]; ring
      have hf2 : ε * (h * c + a * (1 - k)) / h = u - (k - 1) * R := by
        dsimp only [R, r, u, g, ε]; field_simp [H.hh.ne', hs1_ne]; ring
      have hf3 : (g * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) / (g * h) = 1 - k * δ / h + ε * E := by
        dsimp only [δ, r, E, u, g, ε]; field_simp [hne_g, H.hh.ne', hs1_ne]; ring
      have hLHS_id : (g * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)) / (g * h / ε) =
          (k * (1 - δ) + h * ε * E) * (u - (k - 1) * R) := by
        rw [← hf1, ← hf2]; field_simp [hg_pos.ne', H.hh.ne', hε_pos.ne']
      have hRHS_id : (a - h) * (g * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) / (g * h / ε) =
          r * (1 - k * δ / h + ε * E) := by
        rw [← hf3]; dsimp only [r]; field_simp [hg_pos.ne', H.hh.ne', hε_pos.ne']
      rw [← hLHS_id, ← hRHS_id]; exact h1'
    obtain ⟨hk_lt, hR_lt⟩ := a28_rate_ge hge H.hh hk1 hε_pos hε_lt hE_pos hE_lt1 hδ_nn
      hR1 hrh_lt hkR_gt_u hkR_lt_u1 (hAK hs hq hJ hm1ne hk1).2 hfar_wall_sc
    have hfar_ge_sc : u ^ 2 * Nn ≤ k * u * Dn + k ^ 2 * w ^ 2 / 4 := by
      have hF_eq' : F = B_old + (u * x_) • Y_v := by
        dsimp only [B_old]
        have hx_m : g * nu + e = u * x_ := by dsimp only [x_, u, E, ε]; field_simp [hs1_ne, hne_g]
        rw [hx_m]; module
      have hdot : ⟪F, F⟫ - k * ⟪F, P⟫ = (u ^ 2 * Nn - k * u * Dn + u * x_ * (u * x_ - k * w)) * YY := by
        rw [hF_eq', hP_BH]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
                   hBY, hYB, hYH, hBH, hBB, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
      have hraw : ⟪F, F⟫ - k * ⟪F, P⟫ ≤ 0 := by linarith only [hfge_raw hk1]
      rw [hdot] at hraw
      have hle : u ^ 2 * Nn - k * u * Dn + u * x_ * (u * x_ - k * w) ≤ 0 := by
        exact nonpos_of_mul_nonpos_left hraw hYY_pos
      have hsq : -u * x_ * (u * x_ - k * w) ≤ k ^ 2 * w ^ 2 / 4 := by
        linarith only [sq_nonneg (u * x_ - k * w / 2)]
      linarith only [hle, hsq]
    have hC_eq : C = u - ε := by dsimp only [C, u, g]; ring
    have hexc := a28_excursion_ge hge hk1 hk_lt hε_pos hC_eq hw_pos hw_ub hD_lb hNn_pos rfl hfar_ge_sc
    exact close hR_lt (fun _ => hkR_lt_u1)
      k ((11 : ℝ) / 1000) ((160 : ℝ) / 1000) (max_eq_right hk1).symm (by linarith only [hk1]) hδ_nn hexc
      (Or.inr ⟨hk1, hk_lt.le, rfl, rfl⟩)

set_option maxHeartbeats 1200000 in
/-- **`wallA28_ofT`** (`HT498a RETARGET`, `A194` §1): on the main side, off ties, `-N.a0 < 28`
    on BOTH sides of `k = 1`, without the tie guard `t c ≠ s e`. Uses `WallA64.a64_basic`,
    `a28_scale`, `a28_rate_lt`/`ge`, `a28_excursion_lt`/`ge`, `a28_needle_close`, `WallAKNT`. -/
theorem wallA28_ofT {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hGN : WallA185.WallGNN N) (hCR : CoreRows.CoreRowsNT N)
    (hδ_of : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        0 < 1 - N.b0 - (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2)
    (hK2S : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
          (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0))
    (hSZS : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        1 ≤ N.h2 → N.h2 * -N.a0 - N.h0 * -N.a2 < N.h0 * N.s)
    (hFar : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        1 ≤ N.h2 → ((1 + -N.a2 - N.h2) * (N.h2 * N.b0 + N.h0 * -N.b2) + -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)) *
            (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) ≤
          (-N.a0 - N.h0) * ((1 + -N.a2 - N.h2) * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) +
            -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)))
    (hE01 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        (1 - N.t) * -N.a0 ≤ N.s * (N.b0 + N.h0))
    (hAK : WallAK.WallAKNT N) :
    WallA28NT N := by
  intro hs hq hJ hm1ne
  by_contra hge; push Not at hge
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
  have hordS : (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h) := by
    have := hOS hs.le hq hJ; linarith
  have hCP_raw := WallGN.CP_nonpos N hN hD.hOB LtN H hs hhk hha hHM hordS
  have hgn := hGN hs hq hJ
  have hck : k < c := by
    have : 0 < (s - 1) * e := mul_pos (by linarith) H.he
    exact sub_pos.mp (pos_of_mul_pos_right (by linarith [hgn.1, this]) H.ht.le)
  set ε := 1 / (s - 1); set g := 1 + c - k; set u := g * ε
  set C := (c - k) * ε; set r := (a - h) * ε; set R := r / h
  set E := e / u; set δ := 1 - b - r * E; set J := t - E
  have hs1_pos : 0 < s - 1 := by linarith only [hs]
  have hs1_ne : s - 1 ≠ 0 := hs1_pos.ne'
  have hε_pos : 0 < ε := div_pos one_pos hs1_pos
  have hg1 : 1 < g := by dsimp only [g]; linarith only [hck]
  have hg_pos : 0 < g := by linarith only [hg1]
  have hne_g : 1 + c - k ≠ 0 := hg_pos.ne'
  have hu_pos : 0 < u := mul_pos hg_pos hε_pos
  have hE_pos : 0 < E := div_pos H.he hu_pos
  have hR1 : 1 < R := by
    dsimp only [R, r, ε]; rw [one_lt_div H.hh]
    rw [show (a - h) * (1 / (s - 1)) = (a - h) / (s - 1) by ring, lt_div_iff₀ hs1_pos]
    linarith only [hgn.2]
  have hR_pos : 0 < R := lt_trans zero_lt_one hR1
  have hr_pos : 0 < r := by have : h < r := (one_lt_div H.hh).mp hR1; linarith only [H.hh, this]
  have hJ_pos : 0 < J := by
    dsimp only [J, E, u, g, ε]; rw [sub_pos, div_lt_iff₀ (mul_pos hg_pos hε_pos)]
    have h1' : (s - 1) * e < t * (1 + c - k) := by linarith only [hgn.1, H.ht]
    have h2' := div_lt_div_of_pos_right h1' hs1_pos
    have hl : (s - 1) * e / (s - 1) = e := by field_simp [hs1_ne]
    have hr : t * (1 + c - k) / (s - 1) = t * ((1 + c - k) * (1 / (s - 1))) := by ring
    linarith only [h2', hl, hr]
  have hE_lt1 : E < 1 := by linarith only [hJ_pos, ht]
  have hδ_nn : 0 ≤ δ := by
    have : r * E = (a - h) / g * e := by dsimp only [r, E, u, ε]; field_simp [hs1_ne, hg_pos.ne']
    dsimp only [δ]; rw [this]; linarith only [hδ_of hs hq hJ hm1ne]
  have hba : b < a := by
    have hb_lt1 : b < 1 := by nlinarith only [hδ_nn, hr_pos, hE_pos]
    linarith only [hb_lt1, hge]
  have hE_eq_u : e / (g / (s - 1)) = E := by dsimp only [E, u, ε]; congr 1; ring
  have hJ_pos' : 0 < t - e / (g / (s - 1)) := by rwa [hE_eq_u]
  have hE_pos' : 0 < e / (g / (s - 1)) := by rwa [hE_eq_u]
  have hE_lt1' : e / (g / (s - 1)) < 1 := by rwa [hE_eq_u]
  have hδ_nn' : 0 ≤ 1 - b - (a - h) / (s - 1) * (e / (g / (s - 1))) := by
    have : (a - h) / (s - 1) * (e / (g / (s - 1))) = r * E := by
      dsimp only [r, E, u, ε]; field_simp [hs1_ne, hg_pos.ne']
    rw [this]; exact hδ_nn
  have hR1' : 1 < (a - h) / (s - 1) / h := by
    rwa [show (a - h) / (s - 1) / h = R by dsimp only [R, r, ε]; ring]
  -- Vector & Gram definitions in the (s-1)-rescaled frame
  have hYY_pos : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  set YY := ⟪x 5 - x 1, x 5 - x 1⟫
  have hYY_ne : YY ≠ 0 := hYY_pos.ne'
  set X := x 4 - x 1; set Y_v := x 5 - x 1; set Z := x 3 - x 1; set P := x 3 - x 4
  set nu := ⟪X, Y_v⟫ / YY; set v := ⟪Z, Y_v⟫ / YY; set w := v - nu; set x_ := (s - 1) * nu + E
  set F := g • X + e • Y_v
  set B_old := F - (g * nu + e) • Y_v
  set H_v := P - w • Y_v
  set Nn := ⟪B_old, B_old⟫ / YY / u ^ 2
  set Dn := ⟪B_old, H_v⟫ / YY / u
  set Ln := ⟪H_v, H_v⟫ / YY
  set pn := ⟪P, P⟫ / YY
  set qn := ⟪Y_v - X, P⟫ / YY
  have hZY : ⟪Z, Y_v⟫ = v * YY := by dsimp only [v]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hXY : ⟪X, Y_v⟫ = nu * YY := by dsimp only [nu]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hYZ : ⟪Y_v, Z⟫ = v * YY := by rw [real_inner_comm]; exact hZY
  have hYX : ⟪Y_v, X⟫ = nu * YY := by rw [real_inner_comm]; exact hXY
  have hP_eq : Z - X = P := by dsimp only [P, Z, X]; module
  have hPY : ⟪P, Y_v⟫ = w * YY := by rw [← hP_eq, inner_sub_left, hZY, hXY]; dsimp only [w]; ring
  have hYP : ⟪Y_v, P⟫ = w * YY := by rw [real_inner_comm]; exact hPY
  have hBY : ⟪B_old, Y_v⟫ = 0 := by
    dsimp only [B_old, F]
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, hXY, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
  have hYB : ⟪Y_v, B_old⟫ = 0 := by rw [real_inner_comm]; exact hBY
  have hHY : ⟪H_v, Y_v⟫ = 0 := by
    dsimp only [H_v]; rw [inner_sub_left, real_inner_smul_left, hPY, show ⟪Y_v, Y_v⟫ = YY from rfl]; ring
  have hYH : ⟪Y_v, H_v⟫ = 0 := by rw [real_inner_comm]; exact hHY
  have hBB : ⟪B_old, B_old⟫ = u ^ 2 * Nn * YY := by dsimp only [Nn]; field_simp [hu_pos.ne', hYY_ne]
  have hBH : ⟪B_old, H_v⟫ = u * Dn * YY := by dsimp only [Dn]; field_simp [hu_pos.ne', hYY_ne]
  have hHB : ⟪H_v, B_old⟫ = u * Dn * YY := by rw [real_inner_comm]; exact hBH
  have hHH : ⟪H_v, H_v⟫ = Ln * YY := by dsimp only [Ln]; exact (div_mul_cancel₀ _ hYY_ne).symm
  have hX_BH : X = (1 / g) • B_old + nu • Y_v := by
    dsimp only [B_old, F]
    rw [smul_sub, smul_add, smul_smul, one_div_mul_cancel hg_pos.ne', one_smul, smul_smul, smul_smul]
    have hcoef : (1 / g) * e - (1 / g) * (g * nu + e) + nu = 0 := by field_simp [hg_pos.ne']; ring
    have h0 : ((1 / g) * e) • Y_v - ((1 / g) * (g * nu + e)) • Y_v + nu • Y_v = 0 := by
      rw [← sub_smul, ← add_smul, hcoef, zero_smul]
    calc X = X + 0 := (add_zero X).symm
      _ = X + (((1 / g) * e) • Y_v - ((1 / g) * (g * nu + e)) • Y_v + nu • Y_v) := by rw [← h0]
      _ = X + ((1 / g) * e) • Y_v - ((1 / g) * (g * nu + e)) • Y_v + nu • Y_v := by module
  have hZ_BH : Z = H_v + (1 / g) • B_old + v • Y_v := by
    have h1' : Z = P + X := by dsimp only [P, Z, X]; module
    have h2' : P = H_v + w • Y_v := by dsimp only [H_v]; module
    rw [h1', h2', hX_BH]
    calc H_v + w • Y_v + ((1 / g) • B_old + nu • Y_v)
        = H_v + (1 / g) • B_old + (w + nu) • Y_v := by module
      _ = H_v + (1 / g) • B_old + v • Y_v := by rw [show w + nu = v by dsimp only [w]; ring]
  have hX_BH' : X = (ε / u) • B_old + (ε * (x_ - E)) • Y_v := by
    rw [hX_BH]; congr 1
    · congr 1; dsimp only [u, ε]; field_simp [hs1_ne, hg_pos.ne']
    · congr 1; dsimp only [x_, ε]; field_simp [hs1_ne]; ring
  have hP_BH : P = H_v + w • Y_v := by dsimp only [H_v]; module
  have hnu_eq : nu = ε * (x_ - E) := by dsimp only [x_, ε]; field_simp [hs1_ne]; ring
  have hεE : (c - k) * ε * E - e = -ε * E := by
    dsimp only [E, u, g, ε]; field_simp [hs1_ne, hne_g]; ring
  have hB_ne : B_old ≠ 0 := by
    intro hB0
    have hXE : X = N.E₁ := by dsimp only [X]; rw [N.x4, N.x1]; simp only [nfP]; module
    have hYE : Y_v = N.E₂ := by dsimp only [Y_v]; rw [N.x5, N.x1]; simp only [nfP]; module
    have hpar : N.E₁ = nu • N.E₂ := by rw [← hXE, ← hYE, hX_BH, hB0, smul_zero, zero_add]
    have hdet0 : det3 N.E₁ N.E₂ N.E₃ = 0 := by
      rw [hpar]
      simp only [det3, cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
        star_trivial, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    exact N.hD hdet0
  have hNn_pos : 0 < Nn := div_pos (div_pos (real_inner_self_pos.2 hB_ne) hYY_pos) (sq_pos_of_pos hu_pos)
  have hpn_pos : 0 < pn := div_pos (real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))) hYY_pos
  -- Unpack CoreRowsNT (including A.Cc ≥ 0!) and OB6
  have hC_raw := hCR hs hq hJ hm1ne
  dsimp only at hC_raw
  obtain ⟨hYT_raw, hUY_raw, hEP_raw, hOAP_raw, hAXn_raw, hAXp_raw, hAC_raw, hW18_raw, -, -, hZV_raw, hv_raw, hflt_raw, hfge_raw⟩ := hC_raw
  have hBC_raw : ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0 := hD.hOB.2.2
  have eA : x 2 - x 1 = k • H_v + (-C / u) • B_old + (k * w - C * x_ - ε * E) • Y_v := by
    have eA0 : x 2 - x 1 = (-c) • X + (-e) • Y_v + k • Z := by
      dsimp only [X, Y_v, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
    rw [eA0, hX_BH', hZ_BH]
    have hcY : -c * (ε * (x_ - E)) + -e + k * v = k * w - C * x_ - ε * E := by
      rw [show v = w + ε * (x_ - E) by rw [← hnu_eq]; dsimp only [w]; ring]
      dsimp only [C]; linarith only [hεE]
    calc (-c) • ((ε / u) • B_old + (ε * (x_ - E)) • Y_v) + (-e) • Y_v + k • (H_v + (1 / g) • B_old + v • Y_v)
        = k • H_v + ((-c) * (ε / u) + k * (1 / g)) • B_old + (-c * (ε * (x_ - E)) + -e + k * v) • Y_v := by module
      _ = k • H_v + (-C / u) • B_old + (k * w - C * x_ - ε * E) • Y_v := by
          rw [hcY]; congr 2; dsimp only [C, u, g, ε]; field_simp [hs1_ne, hne_g]; ring_nf
  have eC : x 5 - x 6 = (-(1 + ε) / u) • B_old + (1 - ((1 + ε) * x_ + J - ε * E)) • Y_v := by
    have h1' : x 5 - x 6 = Y_v - (x 6 - x 1) := by dsimp only [Y_v]; module
    have hR : x 6 - x 1 = s • X + t • Y_v := by
      dsimp only [X, Y_v]; rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
    rw [h1', hR, show Y_v - (s • X + t • Y_v) = (-s) • X + (1 - t) • Y_v by module, hX_BH']
    have hcoef1 : -s * (ε / u) = -(1 + ε) / u := by dsimp only [ε]; field_simp [hs1_ne]; ring
    have hcoef2 : -s * (ε * (x_ - E)) + (1 - t) = 1 - ((1 + ε) * x_ + J - ε * E) := by
      dsimp only [J, x_, ε]; field_simp [hs1_ne]; ring
    rw [smul_add, smul_smul, smul_smul, hcoef1, add_assoc, ← add_smul, hcoef2]
  obtain ⟨hYT_sc, hUY_raw_sc, hUY_sc, hv_le, hOB_sc, hCP_sc, hAC_sc, hEP_sc, hZV_sc, hAX_neg_sc, hAX_pos_sc⟩ : (w ≤ (a - h) / (s - 1) / h * x_) ∧ (s * nu + t ≤ v) ∧ (t - e / (g / (s - 1)) + x_ ≤ w) ∧ (a * v ≤ b) ∧ ((1 + ε) * Nn ≤ (t + (s - 1) * nu) * (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1)))))) ∧ (w * (1 - ((1 + ε) * x_ + (t - e / (g / (s - 1))) - ε * (e / (g / (s - 1))))) ≤ (1 + ε) * Dn) ∧ ((1 - ((1 + ε) * x_ + J - ε * E)) * (k * w - C * x_ - ε * E) ≥ (1 + ε) * (k * Dn - C * Nn)) ∧ ((a - h) / (s - 1) / h * Dn + ((a - h) / (s - 1) / h * x_ - w + (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1)))) / h) * w ≤ Ln) ∧ (Ln ≤ ((a - h) / (s - 1) / h - ε) * Dn + (a - h) / (s - 1) / h * ε * Nn) ∧ (nu ≤ 0 → k * Dn - (c - k) / (s - 1) * Nn + (x_ - e / (g / (s - 1))) * (k * w - (c - k) / (s - 1) * x_ - ε * (e / (g / (s - 1)))) ≤ 0) ∧ (0 ≤ nu → k * Dn - (c - k) / (s - 1) * Nn ≤ 0) :=
    a28w_scalar x N hge H hs1_ne hε_pos hg_pos hne_g hu_pos hE_eq_u hYY_pos hYY_ne hCP_raw hZY hXY hYZ hYX hBY hYB hHY hYH hBB hBH hHB hHH hX_BH hZ_BH hX_BH' hP_BH hnu_eq hYT_raw hUY_raw hEP_raw hAXn_raw hAXp_raw hAC_raw hZV_raw hv_raw hBC_raw eA eC
  -- Apply WallA64.a64_basic (6)–(9)
  obtain ⟨hx_pos, hx_le_w, hw_ub, hv_ub, hz_pos, hz_le1,
          hN_le_w, hN_le_D, hD_lb_ex, hD_le_RN, -, hRD_le_L, hL_le_Rstar_old,
          -, hD_Ckw⟩ :=
    WallA64.a64_basic H.ha H.hb H.he H.hh H.hk hs ht hba hδ_nn' hJ_pos' hR1' hck
      rfl (by rw [hE_eq_u]) hYT_sc hUY_sc hv_le hOB_sc hCP_sc hEP_sc hZV_sc hAX_neg_sc hAX_pos_sc hNn_pos
  have hw_pos : 0 < w := lt_of_lt_of_le hx_pos hx_le_w
  have hDn_pos : 0 < Dn := lt_of_lt_of_le hNn_pos hN_le_D
  obtain ⟨hR_eq_sc, hL_le_Rstar, hδ_imp', hz_le1'⟩ : ((a - h) / (s - 1) / h = R) ∧ (Ln ≤ R * Dn + ε * (R * Nn - Dn)) ∧ (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1))) ≤ 1 / (s - 1) * ((a - h) / (s - 1) - h)) ∧ (1 - (1 - b - (a - h) / (s - 1) * (e / (g / (s - 1)))) - (a - h) / (s - 1) * x_ + h * w ≤ 1) :=
    a28w_delta x N H hs1_ne hε_pos hg_pos hR1 hE_eq_u hYT_sc hEP_sc hZV_sc hz_le1 hN_le_w hN_le_D hw_pos
  -- Apply a28_scale (11)–(13)
  obtain ⟨hr_h, hε_lt, hrh_lt, hr_lt, hδ_lt, hD_lb, hzv_gt, hzv_ge_aw, hdenom, hv_ub_a, _, _, hz_le_1d⟩ :=
    a28_scale hge H.hb H.hh h1 hs hδ_nn' hE_pos' hE_lt1' rfl (by rw [hE_eq_u])
      hUY_raw_sc (hE01 hs hq hJ hm1ne) hw_pos hw_ub hv_ub hx_le_w hD_lb_ex hYT_sc hδ_imp' hz_le1' hR1'
  -- Stronger D > 0.8931 w (from 27/28 / 1.0785 = 0.8941 > 0.8931)
  obtain ⟨hD_lb_945, hOA_sc, hXP_pos, hN_cy_le_w⟩ : (8931 / 10000 * w < Dn) ∧ ((k * R - C) * Dn + (k - h) * (Ln - R * Dn) ≤ (1 - δ - r * x_ + h * w - (k * w - C * x_ - ε * E)) * w) ∧ (0 < ⟪X, P⟫ / YY) ∧ ((1 + ε) * Nn ≤ (1 - ((1 + ε) * x_ + J - ε * E)) * w) :=
    a28w_D_lb x N hge hq hJ hs ht H h1 hm1ne hE01 hs1_pos hs1_ne hε_pos hg_pos hne_g hu_pos hδ_nn hE_eq_u hYY_pos hCP_raw hYP hBY hHY hYH hBH hHH hZ_BH hX_BH' hP_BH hnu_eq hεE hOAP_raw hUY_raw_sc hOB_sc hD_lb_ex hw_pos hv_ub_a hz_le_1d
  -- Case split: k < 1 vs 1 ≤ k
  have hYT_norm : w ≤ R * x_ := by rwa [hR_eq_sc] at hYT_sc
  have close (hR_lt : R < (326 : ℝ) / 100) (hkR_lt_u1 : 1 ≤ k → k * R < u + 1) :=
    a28_needle_close N hN LtN hge H.hh h1 H.hk H.he hs hhk hck hYY_pos
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hNn_pos hDn_pos hpn_pos hN_le_D hN_le_w
      hD_lb_945 hD_lb_ex hN_cy_le_w hw_pos hw_ub hv_ub_a hx_pos hx_le_w
      hUY_raw_sc (by convert hz_le_1d using 1)
      hr_h hε_lt hR1 hR_lt hkR_lt_u1 hD_le_RN hRD_le_L hL_le_Rstar
      hE_lt1 hJ_pos hYT_norm hXP_pos hAC_sc
      (by simpa only [show (a - h) * (1 / (s - 1)) / h = R by rfl,
                      show (a - h) * (1 / (s - 1)) = r by rfl,
                      show (c - k) * (1 / (s - 1)) = C by rfl,
                      show e / ((1 + c - k) * (1 / (s - 1))) = E by rfl] using hOA_sc)
  rcases lt_or_ge k 1 with hk1 | hk1
  exact a28w_k_lt_one x N hge hq hJ hs H h1 hhk hm1ne hK2S hs1_ne hε_pos hg_pos hne_g hu_pos hE_pos hR1 hr_pos hE_lt1 hδ_nn hYY_pos hBY hYB hHY hYH hBB hBH hHB hHH hZ_BH hX_BH' hP_BH hnu_eq hNn_pos hW18_raw hflt_raw hYT_sc hx_pos hw_ub hN_le_w hN_le_D hD_lb_ex hD_le_RN hRD_le_L hD_Ckw hw_pos hDn_pos hR_eq_sc hL_le_Rstar hε_lt hrh_lt hr_lt hδ_lt hD_lb hzv_gt hzv_ge_aw hdenom hv_ub_a hOA_sc close hk1
  exact a28w_one_le_k x N hAK hge hq hJ hs H hm1ne hK2S hSZS hFar hs1_ne hε_pos hg_pos hne_g hu_pos hE_pos hR1 hE_lt1 hδ_nn hYY_pos hBY hYB hYH hBB hBH hP_BH hNn_pos hfge_raw hw_ub hw_pos hε_lt hrh_lt hD_lb close hk1

/-- **`wallA28_of`**: the guarded form of `wallA28_ofT`. -/
theorem wallA28_of {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hGN : WallA185.WallGNN N) (hCR : CoreRows.CoreRowsN N)
    (hδ_of : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        0 < 1 - N.b0 - (-N.a0 - N.h0) / (1 + -N.a2 - N.h2) * -N.b2)
    (hK2S : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
          (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0))
    (hSZS : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        1 ≤ N.h2 → N.h2 * -N.a0 - N.h0 * -N.a2 < N.h0 * N.s)
    (hFar : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        1 ≤ N.h2 → ((1 + -N.a2 - N.h2) * (N.h2 * N.b0 + N.h0 * -N.b2) + -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)) *
            (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) ≤
          (-N.a0 - N.h0) * ((1 + -N.a2 - N.h2) * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)) +
            -N.b2 * (N.h2 * -N.a0 - N.h0 * -N.a2)))
    (hE01 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
        (1 - N.t) * -N.a0 ≤ N.s * (N.b0 + N.h0))
    (hAK : WallAK.WallAKN N) :
    WallA28N N := by
  intro hs hq hJ htcse hm1ne
  exact wallA28_ofT N hN hD ht hMH hA hOS hGN (fun p q r s => hCR p q r htcse s)
    (fun p q r s => hδ_of p q r htcse s) (fun p q r s => hK2S p q r htcse s)
    (fun p q r s => hSZS p q r htcse s) (fun p q r s => hFar p q r htcse s)
    (fun p q r s => hE01 p q r htcse s) (fun p q r s => hAK p q r htcse s) hs hq hJ hm1ne

end Minimality.H29.WallA28
