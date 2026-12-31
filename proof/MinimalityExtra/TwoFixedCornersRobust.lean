module

public import Minimality.RobustUnimodal
public import MinimalityExtra.TwoFixedCorners

@[expose] public section

/-!
# Robust unimodality for mirror quadrilaterals `(0, 0, h, k)` (Task 20)

Connects `MinimalityExtra.TwoFixedCorners` to `Minimality.IsRobustUnimodal`:
for any `0 < h`, `0 < k`, `h ≠ k`, the cyclic depth sequence `(0, 0, h, k)`
on `ZMod 4` is robustly unimodal (no two weak peaks, no three equal entries,
no level edge strictly inside a monotone run).
-/

namespace MinimalityExtra.TwoFixedCornersRobust

open Minimality

/-- The cyclic depth sequence `(0, 0, h, k)` on `ZMod 4`. -/
def quadDepth (h k : ℝ) (i : ZMod 4) : ℝ :=
  if i.val = 0 then 0 else if i.val = 1 then 0 else if i.val = 2 then h else k

private theorem qd0 (h k : ℝ) : quadDepth h k 0 = 0 := by
  simp [quadDepth, show (0 : ZMod 4).val = 0 by decide]
private theorem qd1 (h k : ℝ) : quadDepth h k 1 = 0 := by
  simp [quadDepth, show (1 : ZMod 4).val = 1 by decide]
private theorem qd2 (h k : ℝ) : quadDepth h k 2 = h := by
  simp [quadDepth, show (2 : ZMod 4).val = 2 by decide]
private theorem qd3 (h k : ℝ) : quadDepth h k 3 = k := by
  simp [quadDepth, show (3 : ZMod 4).val = 3 by decide]

/-- For any distinct positive depths `h, k > 0` (`h ≠ k`), the mirror-quadrilateral
depth sequence `(0, 0, h, k)` is robustly unimodal. -/
theorem isRobustUnimodal_quadDepth {h k : ℝ} (hh : 0 < h) (hk : 0 < k) (hne : h ≠ k) :
    IsRobustUnimodal (quadDepth h k) := by
  have hv : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  refine ⟨?_, ?_, ?_⟩
  · -- (R1) noPeaks
    intro B a b c d hab hbc hcd hdk
    have ha : a = 0 := by omega
    have hb : b = 1 := by omega
    have hc : c = 2 := by omega
    have hd : d = 3 := by omega
    subst ha hb hc hd
    rcases hv B with rfl | rfl | rfl | rfl <;>
      rintro ⟨h1, h2, h3, h4⟩ <;>
      simp [show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) + 2 = 3 by decide,
        show (1 : ZMod 4) + 3 = 0 by decide, show (2 : ZMod 4) + 1 = 3 by decide,
        show (2 : ZMod 4) + 2 = 0 by decide, show (2 : ZMod 4) + 3 = 1 by decide,
        show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) + 2 = 1 by decide,
        qd0, qd1, qd2, qd3] at h1 h2 h3 h4
  · -- (R2) noTriple
    intro i j l hij hjl hil h1 h2
    rcases hv i with rfl | rfl | rfl | rfl <;>
    rcases hv j with rfl | rfl | rfl | rfl <;>
    rcases hv l with rfl | rfl | rfl | rfl <;>
      first
      | exact hij rfl
      | exact hjl rfl
      | exact hil rfl
      | (simp only [qd0, qd1, qd2, qd3] at h1 h2; linarith)
  · -- (R3) noLevelRun
    intro B a b c d hab hbc hcd hdk heq
    have ha : a = 0 := by omega
    have hb : b = 1 := by omega
    have hc : c = 2 := by omega
    have hd : d = 3 := by omega
    subst ha hb hc hd
    rcases hv B with rfl | rfl | rfl | rfl
    · simp [qd1, qd2] at heq; linarith
    · simp [show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) + 2 = 3 by decide,
        qd2, qd3] at heq
      exact (hne heq).elim
    · simp [show (2 : ZMod 4) + 1 = 3 by decide, show (2 : ZMod 4) + 2 = 0 by decide,
        qd0, qd3] at heq
      linarith
    · simp only [Nat.cast_zero, add_zero, Nat.cast_one, Nat.cast_ofNat,
        show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) + 2 = 1 by decide,
        show (3 : ZMod 4) + 3 = 2 by decide, qd0, qd1, qd2, qd3]
      exact ⟨fun ⟨h1, _⟩ => by linarith, fun ⟨_, h2⟩ => by linarith⟩

/-- **Generic flexible mirror heights avoiding finitely many double normals (Task 20):**
Given two nonempty open positive height intervals `(lo₁, hi₁)` and `(lo₂, hi₂)`
(`0 ≤ lo₁ < hi₁`, `0 ≤ lo₂ < hi₂`) and any finite set `D : Finset (ℝ × ℝ)` of
nonzero forbidden directions (e.g. parallel-side or double-normal ratios),
there exist `h ∈ (lo₁, hi₁)` and `k ∈ (lo₂, hi₂)` such that:
1. `0 < h`, `0 < k`, and `h ≠ k` (so `IsRobustUnimodal (quadDepth h k)` holds!), and
2. `h * d.1 + k * d.2 ≠ 0` for every `d ∈ D`. -/
theorem exists_robust_mirror_heights {lo₁ hi₁ lo₂ hi₂ : ℝ}
    (hlo₁ : 0 ≤ lo₁) (h1 : lo₁ < hi₁)
    (hlo₂ : 0 ≤ lo₂) (h2 : lo₂ < hi₂)
    (D : Finset (ℝ × ℝ)) (hD : ∀ d ∈ D, d ≠ 0) :
    ∃ h k : ℝ, lo₁ < h ∧ h < hi₁ ∧ lo₂ < k ∧ k < hi₂ ∧
      IsRobustUnimodal (quadDepth h k) ∧
      ∀ d ∈ D, h * d.1 + k * d.2 ≠ 0 := by
  classical
  set h : ℝ := (lo₁ + hi₁) / 2
  have hh_lo : lo₁ < h := by dsimp [h]; linarith
  have hh_hi : h < hi₁ := by dsimp [h]; linarith
  have hh_pos : 0 < h := by linarith
  -- Avoid `k = h` and `k = -h * d.1 / d.2` for every `d ∈ D` with `d.2 ≠ 0`.
  let bad : Finset ℝ := insert h (D.image (fun d => -h * d.1 / d.2))
  let cand : Finset ℝ := (Finset.range (bad.card + 1)).image
    (fun n : ℕ => lo₂ + (hi₂ - lo₂) * (((n + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ)))
  have hinj : Function.Injective
      (fun n : ℕ => lo₂ + (hi₂ - lo₂) * (((n + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ))) := by
    intro a b hab
    have hdiff : hi₂ - lo₂ ≠ 0 := (sub_pos.mpr h2).ne'
    have hden : (0 : ℝ) < ((bad.card + 2 : ℕ) : ℝ) := by positivity
    have hstep := mul_left_cancel₀ hdiff (by linarith :
      (hi₂ - lo₂) * (((a + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ)) =
      (hi₂ - lo₂) * (((b + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ)))
    have hq := (div_left_inj₀ hden.ne').mp hstep
    have hnat : a + 1 = b + 1 := by exact_mod_cast hq
    omega
  have hcard : bad.card < cand.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]; omega
  obtain ⟨k, hk_cand, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk_cand
  have hn_lt : n < bad.card + 1 := Finset.mem_range.mp hn
  have hden : (0 : ℝ) < ((bad.card + 2 : ℕ) : ℝ) := by positivity
  have hf0 : 0 < ((n + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ) := div_pos (by positivity) hden
  have hf1 : ((n + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ) < 1 :=
    (div_lt_one hden).mpr (by exact_mod_cast (by omega : n + 1 < bad.card + 2))
  set k := lo₂ + (hi₂ - lo₂) * (((n + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ))
  have hk_lo : lo₂ < k := by dsimp [k]; nlinarith
  have hk_hi : k < hi₂ := by dsimp [k]; nlinarith
  have hk_pos : 0 < k := by linarith
  have hne : h ≠ k := by
    intro heq
    exact hk_not (by simp [bad, heq])
  refine ⟨h, k, hh_lo, hh_hi, hk_lo, hk_hi,
    isRobustUnimodal_quadDepth hh_pos hk_pos hne, fun d hd hzero => ?_⟩
  by_cases hd2 : d.2 = 0
  · have hd1 : d.1 = 0 := by
      have : h * d.1 = 0 := by rw [hd2, mul_zero, add_zero] at hzero; exact hzero
      exact (mul_eq_zero.mp this).resolve_left hh_pos.ne'
    exact hD d hd (Prod.ext hd1 hd2)
  · have hk_eq : k = -h * d.1 / d.2 := by
      field_simp [hd2]; linarith
    exact hk_not (Finset.mem_insert_of_mem (hk_eq ▸ Finset.mem_image_of_mem _ hd))

end MinimalityExtra.TwoFixedCornersRobust
