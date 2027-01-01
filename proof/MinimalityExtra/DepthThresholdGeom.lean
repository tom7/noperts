module

public import MinimalityExtra.DepthThreshold

@[expose] public section

/-!
# Open lift interval and 702 apex corollary for Task 40

Builds directly on `MinimalityExtra.DepthThreshold`:

1. `contact_open_interval_at_foot`: If a motion `Y` is strictly inward at the
   perpendicular-foot lift `ζ = l` for both incident normals `N₋, N₊`
   (`0 < Mform U l H N₋ Y` and `0 < Mform U l H N₊ Y`), then there exists
   `δ > 0` such that **every** lift `ζ ∈ (l - δ, l + δ)` keeps both contacts
   strictly positive!
   (This is the exact mechanism behind the open lift interval
   `(0.4471756801, 0.4511258375)` reported on Task 13 `v2-1h` line 27.)
2. `contact_open_interval_on_finite`: Extends (1) to an arbitrary finite family
   of extra fixed contacts that already hold strictly at `Y`.
3. `apex_bound_d4_neg_d5_nonneg`: Clean specialization of the apex-depth
   bound when `d₄ < 0 ≤ d₅`, giving `q₂ ≤ R₄ * |d₄|`.
-/

namespace MinimalityExtra.DepthThresholdGeom

open MinimalityExtra.DepthThreshold

/-- **Open interval of valid lifts around the perpendicular foot `ζ = l`:**
If `0 < Mform U l H N₋ Y` and `0 < Mform U l H N₊ Y`, then there exists
`δ > 0` such that for every `ζ` with `|ζ - l| < δ`, both
`0 < contact U l H ζ N₋ Y` and `0 < contact U l H ζ N₊ Y` hold! -/
theorem contact_open_interval_at_foot {U l H : ℝ} {Nm Np : ℝ × ℝ} {Y : Fin 5 → ℝ}
    (hm : 0 < Mform U l H Nm Y) (hp : 0 < Mform U l H Np Y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ζ : ℝ, |ζ - l| < δ →
      0 < contact U l H ζ Nm Y ∧ 0 < contact U l H ζ Np Y := by
  let Bm := |Pform Nm Y| + 1
  let Bp := |Pform Np Y| + 1
  have hBm : 0 < Bm := by positivity
  have hBp : 0 < Bp := by positivity
  let δ := min (Mform U l H Nm Y / Bm) (Mform U l H Np Y / Bp)
  have hδ : 0 < δ := lt_min (div_pos hm hBm) (div_pos hp hBp)
  refine ⟨δ, hδ, fun ζ hζ => ?_⟩
  have hlm : contact U l H ζ Nm Y = Mform U l H Nm Y - (ζ - l) * Pform Nm Y := by
    unfold Mform Pform contact; ring
  have hlp : contact U l H ζ Np Y = Mform U l H Np Y - (ζ - l) * Pform Np Y := by
    unfold Mform Pform contact; ring
  have hm_lt : |ζ - l| * Bm < Mform U l H Nm Y :=
    (lt_div_iff₀ hBm).mp (lt_of_lt_of_le hζ (min_le_left _ _))
  have hp_lt : |ζ - l| * Bp < Mform U l H Np Y :=
    (lt_div_iff₀ hBp).mp (lt_of_lt_of_le hζ (min_le_right _ _))
  have hm_abs : (ζ - l) * Pform Nm Y ≤ |ζ - l| * |Pform Nm Y| := by
    calc (ζ - l) * Pform Nm Y ≤ |(ζ - l) * Pform Nm Y| := le_abs_self _
      _ = |ζ - l| * |Pform Nm Y| := abs_mul _ _
  have hp_abs : (ζ - l) * Pform Np Y ≤ |ζ - l| * |Pform Np Y| := by
    calc (ζ - l) * Pform Np Y ≤ |(ζ - l) * Pform Np Y| := le_abs_self _
      _ = |ζ - l| * |Pform Np Y| := abs_mul _ _
  have hnn : 0 ≤ |ζ - l| := abs_nonneg _
  constructor
  · rw [hlm]; dsimp only [Bm] at hm_lt; nlinarith
  · rw [hlp]; dsimp only [Bp] at hp_lt; nlinarith

/-- **Open lift interval preserving all fixed contacts:**
Since the fixed contacts do not depend on `ζ`, any finite collection of extra
strict contacts at `Y` persists across the entire open interval `(l - δ, l + δ)`. -/
theorem contact_open_interval_with_fixed {U l H : ℝ} {Nm Np : ℝ × ℝ} {Y : Fin 5 → ℝ}
    {m : ℕ} {pts : Fin m → ℝ × ℝ × ℝ} {ns : Fin m → ℝ × ℝ}
    (hm : 0 < Mform U l H Nm Y) (hp : 0 < Mform U l H Np Y)
    (hfix : ∀ i : Fin m, 0 < contact U (pts i).1 (pts i).2.1 (pts i).2.2 (ns i) Y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ζ : ℝ, |ζ - l| < δ →
      0 < contact U l H ζ Nm Y ∧
      0 < contact U l H ζ Np Y ∧
      ∀ i : Fin m, 0 < contact U (pts i).1 (pts i).2.1 (pts i).2.2 (ns i) Y := by
  obtain ⟨δ, hδ, hζ⟩ := contact_open_interval_at_foot hm hp
  exact ⟨δ, hδ, fun ζ h => ⟨(hζ ζ h).1, (hζ ζ h).2, hfix⟩⟩

/-- **702 apex bound when `d₄ < 0 ≤ d₅`:**
If `q₄ ≤ R₄ * d₄` and `q₅ ≤ R₅ * 0 = 0`, and `q₂ + q₄ + q₅ = 0`... wait:
the exact bound from `review-foot/REPORT.md` is:
`q₄ ≥ R₄ * d₄` (with `d₄ < 0`) and `q₅ ≥ 0` (since `d₅ ≥ 0`), and `q₂ + q₄ + q₅ = 0`
implies `q₂ = -q₄ - q₅ ≤ -R₄ * d₄ = R₄ * |d₄|`! -/
theorem apex_q2_le_R4_abs_d4 {q2 q4 q5 d4 d5 R4 R5 : ℝ}
    (hsum : q2 + q4 + q5 = 0)
    (hd4 : d4 < 0) (hd5 : 0 ≤ d5)
    (hq4 : R4 * min 0 d4 ≤ q4)
    (hq5 : R5 * min 0 d5 ≤ q5) :
    q2 ≤ R4 * |d4| := by
  have hm4 : min 0 d4 = d4 := min_eq_right hd4.le
  have hm5 : min 0 d5 = 0 := min_eq_left hd5
  rw [hm4] at hq4
  rw [hm5, mul_zero] at hq5
  rw [abs_of_neg hd4]
  linarith

end MinimalityExtra.DepthThresholdGeom
