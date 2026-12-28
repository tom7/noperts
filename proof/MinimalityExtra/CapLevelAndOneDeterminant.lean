module

public import MinimalityExtra.CapNotBeyondTheMiddleCorner
public import MinimalityExtra.TricappedWithOneDeterminant

/-!
# A tetrahedron with three caps: the level of the third cap, and what is left of this end

The hub is `0`, the base is `123` with the edge vectors `l`, `m`, `w` from the hub, `M = x 6 - x 0`, `W = x 4 - x 0`, `y = w - m`, `z = w - l`, `lam = 1 - b₁₃ / d₁`.

* `sizes`: the strict shape gives the conditions `OneDeterminant.Sizes`, unless the solid is locally Rupert.
* `level_at_W`: If `W` is above `m` and below `M` in the direction `M`, and two guards hold, then the solid is locally Rupert. The view is next to `M`; the outline is
  `4 1 6 3 5 2`, and the line at the level of `4` is used.
* `of_not_locallyRupert`: A solid with `b₂₁ ≤ d₁ (b₂₁ - d₂ + b₂₃)` that is not locally Rupert has a determinant which is not positive and is in one of three cases.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.TricappedSweep
open Minimality.FourViews Minimality.OneCloseOuterFace Minimality.OneDeterminant Minimality.ViewsAlongAHubFace Minimality.NextToAHubEdge Minimality.CapNotBeyondTheMiddleCorner

namespace Minimality.CapLevelAndOneDeterminant

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g : ℝ³}

theorem sizes (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 < d 1) (h13 : b 1 3 < d 1) (h23 : b 2 3 < d 2) (hb : 1 ≤ d 2)
    (d11 : 1 < d 1) : Sizes d b := by
  have hx := hS.injective
  have d10 := F.T.ci.d0
  have d20 := F.T.cj.d0
  have I0 := F.T.ck.b0
  have bg0 := F.T.cj.b0
  have u1 : d 2 < b 2 1 := by
    have k := mul_lt_mul_of_pos_left h12 bg0
    have := F.T.ij
    exact lt_of_mul_lt_mul_right (by linarith only [this, k]) d10.le
  have fold := folds F.T.rot hx hN
  have top : 1 < d 1 + d 2 - b 2 3 := by linarith only [d11, h23]
  have side : b 2 3 * (1 - d 1 + b 1 3) < d 2 * b 1 3 := by
    have h1 : 1 - d 1 + b 1 3 < b 1 3 := by linarith only [d11]
    have h2 := mul_lt_mul_of_pos_left h1 F.T.cj.b1
    have h3 := mul_lt_mul_of_pos_right h23 F.T.ci.b1
    linarith only [h2, h3]
  have n : d 1 < b 1 2 + b 1 3 := by
    have lamu : 1 - b 1 3 / d 1 < d 2 / b 2 1 := by
      have : d 3 / b 3 1 < b 1 3 / d 1 := by rw [div_lt_div_iff₀ I0 d10]; linarith only [F.T.ik]
      linarith only [this, fold]
    have uβ : d 2 / b 2 1 < b 1 2 / d 1 := by rw [div_lt_div_iff₀ bg0 d10]; linarith only [F.T.ij]
    have k := mul_lt_mul_of_pos_right (lamu.trans uβ) d10
    rw [sub_mul, one_mul, div_mul_cancel₀ _ d10.ne', div_mul_cancel₀ _ d10.ne'] at k
    linarith only [k]
  exact ⟨hb, u1, h13, h23, n, top, side⟩

theorem det3_dir (x : Fin 7 → ℝ³) (a b c p q r s t u : ℝ) :
    MinimalityExtra.det3 (dir x a b c) (dir x p q r) (dir x s t u) =
      (a * (q * u - r * t) - b * (p * u - r * s) + c * (p * t - q * s)) * MinimalityExtra.det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) := by
  simp only [dir, MinimalityExtra.det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem frame_det3_ne (F : Frame x d b e f g) : MinimalityExtra.det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) ≠ 0 := fun h => by
  have k : MinimalityExtra.det3 e f g * MinimalityExtra.det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) =
      ⟪e, x 1 - x 0⟫ * (⟪f, x 2 - x 0⟫ * ⟪g, x 3 - x 0⟫ - ⟪f, x 3 - x 0⟫ * ⟪g, x 2 - x 0⟫) -
      ⟪e, x 2 - x 0⟫ * (⟪f, x 1 - x 0⟫ * ⟪g, x 3 - x 0⟫ - ⟪f, x 3 - x 0⟫ * ⟪g, x 1 - x 0⟫) +
      ⟪e, x 3 - x 0⟫ * (⟪f, x 1 - x 0⟫ * ⟪g, x 2 - x 0⟫ - ⟪f, x 2 - x 0⟫ * ⟪g, x 1 - x 0⟫) := by
    simp only [MinimalityExtra.det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  rw [h, mul_zero, F.e1, F.e2, F.e3, F.f1, F.f2, F.f3, F.g1, F.g2, F.g3] at k
  norm_num at k

/-- **The level of the third cap.** The view is `M`, tilted a little. The two inequalities `g1`, `g2` say that the line through the outline at the level of `4` turns the right way. -/
theorem level_at_W (hS : Solid x) (F : Frame x d b e f g) (S : Sizes d b) (hσ : b 2 1 ≤ d 1 * (b 2 1 - d 2 + b 2 3)) (hc : b 2 3 < d 3 * (b 2 1 - d 2 + b 2 3))
    (hW : 0 < ⟪x 6 - x 0, x 4 - x 2⟫) (hM : 0 < ⟪x 6 - x 0, x 6 - x 4⟫)
    (g1 : 0 < (d 1 + d 3 - 1 - b 3 2) * (b 1 2 * (b 2 1 - d 2 + b 2 3) - d 2) + (b 3 2 - b 1 2) * (d 1 * (b 2 1 - d 2 + b 2 3) - b 2 1))
    (g2 : 0 < (d 1 + b 3 1) * (b 1 2 * (b 2 1 - d 2 + b 2 3) - d 2) - (1 + b 3 1 - d 3 + b 1 2) * (d 1 * (b 2 1 - d 2 + b 2 3) - b 2 1)) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  have d10 := F.T.ci.d0
  have d20 := F.T.cj.d0
  have d30 := F.T.ck.d0
  have B12 := F.T.ci.b0
  have B13 := F.T.ci.b1
  have B21 := F.T.cj.b0
  have B23 := F.T.cj.b1
  have B31 := F.T.ck.b0
  have B32 := F.T.ck.b1
  have D1 : 0 < D d b 1 2 3 := F.T.ci.D0
  have D2 : 0 < D d b 2 1 3 := F.T.cj.D0
  have D3 : 0 < D d b 3 1 2 := F.T.ck.D0
  have eD1 : D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 := rfl
  have eD3 : D d b 3 1 2 = 1 - d 3 + b 3 1 + b 3 2 := rfl
  have u1 := S.u1
  have c23 := S.c23
  obtain ⟨S0, hS0⟩ : ∃ S0, S0 = b 2 1 - d 2 + b 2 3 := ⟨_, rfl⟩
  rw [← hS0] at hσ hc g1 g2
  have S00 : 0 < S0 := by linarith only [hS0, u1, B23]
  have d11 : 1 < d 1 := by
    have : S0 < b 2 1 := by linarith only [hS0, c23]
    by_contra h
    have := mul_le_mul_of_nonneg_right (not_lt.1 h) S00.le
    linarith only [this, hσ, ‹S0 < b 2 1›]
  -- the products with `M`
  have R := rows hS F S hN
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = 1 - b 1 3 / d 1 := ⟨_, rfl⟩
  have lam1 : lam < 1 := by rw [hlam]; linarith only [div_pos B13 d10]
  have dlam : d 1 * lam = d 1 - b 1 3 := by rw [hlam, mul_sub, mul_one, mul_div_cancel₀ _ d10.ne']
  obtain ⟨q, hq⟩ : ∃ q, q = x 6 - x 0 := ⟨_, rfl⟩
  have My := R.My
  have Mz := R.Mz
  have Mzy := R.Mzy
  have Mm := R.Mm
  rw [← hlam] at Mzy
  rw [← hq] at My Mz Mzy
  rw [← hq, real_inner_comm] at Mm
  obtain ⟨a, ha⟩ : ∃ a, a = ⟪q, x 3 - x 0⟫ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ⟪q, yv x⟫ := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ⟪q, zv x⟫ := ⟨_, rfl⟩
  rw [← hY] at My Mzy
  rw [← hZ] at Mz Mzy
  have em : ⟪q, x 2 - x 0⟫ = a - Y := by
    rw [ha, hY, ← inner_sub_right]; congr 1; simp only [yv]; abel
  have el : ⟪q, x 1 - x 0⟫ = a - Z := by
    rw [ha, hZ, ← inner_sub_right]; congr 1; simp only [zv]; abel
  rw [em] at Mm
  have ZY : Z < Y := by
    have := mul_lt_mul_of_pos_right lam1 My
    linarith only [this, Mzy]
  -- the heights of `4` and `5`
  have hW4 : D d b 3 1 2 * ⟪q, x 4 - x 0⟫ = -(d 3) * a + b 3 1 * (a - Z) + b 3 2 * (a - Y) := by
    rw [← real_inner_smul_right, F.T.ck.eq]
    simp only [inner_add_right, real_inner_smul_right, el, em, ← ha]
  have hL5 : D d b 1 2 3 * ⟪q, x 5 - x 0⟫ = -(d 1) * (a - Z) + b 1 2 * (a - Y) + b 1 3 * a := by
    rw [← real_inner_smul_right, F.T.ci.eq]
    simp only [inner_add_right, real_inner_smul_right, el, em, ← ha]
  have sub4 : ∀ i : Fin 7, ⟪q, x i - x 4⟫ = ⟪q, x i - x 0⟫ - ⟪q, x 4 - x 0⟫ := fun i => by
    rw [← inner_sub_right]; congr 1; abel
  have h1 : 0 < ⟪q, x 1 - x 4⟫ := by
    have e : D d b 3 1 2 * ⟪q, x 1 - x 4⟫ = (a - Y) + (Y - Z) + b 3 2 * (Y - Z) + d 3 * Z := by
      rw [sub4, mul_sub, hW4, el, eD3]; ring
    refine pos_of_mul_pos_right (a := D d b 3 1 2) ?_ D3.le
    rw [e]
    have := mul_pos B32 (sub_pos.2 ZY)
    have := mul_nonneg d30.le Mz
    linarith
  have h3 : 0 < ⟪q, x 3 - x 4⟫ := by
    have e : D d b 3 1 2 * ⟪q, x 3 - x 4⟫ = a + b 3 1 * Z + b 3 2 * Y := by
      rw [sub4, mul_sub, hW4, ← ha, eD3]; ring
    refine pos_of_mul_pos_right (a := D d b 3 1 2) ?_ D3.le
    rw [e]
    have := mul_pos B32 My
    have := mul_nonneg B31.le Mz
    linarith
  have h2 : 0 < ⟪q, x 4 - x 2⟫ := hq ▸ hW
  have h6 : 0 < ⟪q, x 6 - x 4⟫ := hq ▸ hM
  have h5 : 0 < ⟪q, x 4 - x 5⟫ := by
    have mL : 0 ≤ ⟪q, x 2 - x 5⟫ := by
      have e : D d b 1 2 3 * ⟪q, x 2 - x 5⟫ = (a - Y) + d 1 * (lam * Y - Z) := by
        have s : ⟪q, x 2 - x 5⟫ = ⟪q, x 2 - x 0⟫ - ⟪q, x 5 - x 0⟫ := by rw [← inner_sub_right]; congr 1; abel
        rw [s, mul_sub, hL5, em, eD1]; linear_combination (-Y) * dlam
      refine nonneg_of_mul_nonneg_right (a := D d b 1 2 3) ?_ D1
      rw [e]
      have := mul_nonneg d10.le (sub_nonneg.2 Mzy)
      linarith
    have s : ⟪q, x 4 - x 5⟫ = ⟪q, x 4 - x 2⟫ + ⟪q, x 2 - x 5⟫ := by rw [← inner_add_right]; congr 1; abel
    linarith
  -- the view next to `M`
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ³, v = fun s => dir x (b 2 1 + s) (-(d 2)) (b 2 3 + s) := ⟨_, rfl⟩
  have vc : ∀ z : ℝ³, Continuous fun s => ⟪v s, z⟫ := fun z => by
    simp only [hv, dir, inner_add_left, real_inner_smul_left]; fun_prop
  have v0 : v 0 = D d b 2 1 3 • q := by
    rw [hq, F.T.cj.eq, hv]; simp only [dir, add_zero]; module
  have at0 : ∀ z : ℝ³, 0 < ⟪q, z⟫ → 0 < ⟪v 0, z⟫ := fun z h => by
    rw [v0, real_inner_smul_left]; exact mul_pos D2 h
  have g1' : 0 < d 1 * (b 3 2 * S0 + -(d 2)) - (1 - d 3 + b 3 2) * (b 1 2 * S0 + -(d 2)) + b 2 1 * (b 1 2 - b 3 2) := by linear_combination g1
  have g2' : 0 < d 1 * (-(d 2)) - d 1 * S0 * (1 - d 3 + b 3 1) + b 3 1 * (b 1 2 * S0 + -(d 2)) + b 2 1 * (b 1 2 + 1 - d 3 + b 3 1) := by linear_combination g2
  have T0 : 0 < d 1 * (b 3 2 * S0 + -(d 2)) + b 3 1 * (b 1 2 * S0 + -(d 2)) - b 2 1 * (b 3 2 - b 1 2) := by
    have k1 := mul_nonneg B32.le (sub_nonneg.2 hσ)
    have k2 : d 2 < b 1 2 * S0 := by
      have := mul_le_mul_of_nonneg_left hσ B12.le
      have := F.T.ij
      exact lt_of_mul_lt_mul_left (a := d 1) (by linarith) d10.le
    have k3 := mul_pos B31 (sub_pos.2 k2)
    have k4 : d 1 * d 2 < b 1 2 * b 2 1 := by
      have := F.T.ij
      linarith
    linarith
  have key : ∀ᶠ s in 𝓝[>] (0 : ℝ), False := by
    have c : ∀ φ : ℝ → ℝ, Continuous φ → 0 < φ 0 → ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < φ s := fun φ hφ h => ev0 hφ h
    have k2 : d 2 < b 1 2 * S0 := by
      have := mul_le_mul_of_nonneg_left hσ B12.le
      have := F.T.ij
      exact lt_of_mul_lt_mul_left (a := d 1) (by linarith) d10.le
    filter_upwards [pos_right,
      c (fun s => d 3 * (S0 + 2 * s) - (b 2 3 + s)) (by fun_prop) (by simpa using hc),
      c (fun s => ⟪v s, x 1 - x 4⟫) (vc _) (at0 _ h1), c (fun s => ⟪v s, x 6 - x 4⟫) (vc _) (at0 _ h6), c (fun s => ⟪v s, x 3 - x 4⟫) (vc _) (at0 _ h3),
      c (fun s => ⟪v s, x 4 - x 5⟫) (vc _) (at0 _ h5), c (fun s => ⟪v s, x 4 - x 2⟫) (vc _) (at0 _ h2),
      c (fun s => d 1 * (b 3 2 * (S0 + 2 * s) + -(d 2)) + b 3 1 * (b 1 2 * (S0 + 2 * s) + -(d 2)) - (b 2 1 + s) * (b 3 2 - b 1 2)) (by fun_prop) (by simpa using T0),
      c (fun s => (d 1 + d 3 - 1 - b 3 2) * (b 1 2 * (S0 + 2 * s) + -(d 2)) + (b 3 2 - b 1 2) * (d 1 * (S0 + 2 * s) - (b 2 1 + s))) (by fun_prop) (by
        simp only [mul_zero, add_zero]; linear_combination g1),
      c (fun s => (d 1 + b 3 1) * (b 1 2 * (S0 + 2 * s) + -(d 2)) - (1 + b 3 1 - d 3 + b 1 2) * (d 1 * (S0 + 2 * s) - (b 2 1 + s))) (by fun_prop) (by
        simp only [mul_zero, add_zero]; linear_combination g2)]
      with s s0 p124 u1' u6 u3 n5 n2 gT G1 G2
    obtain ⟨⟨S123, S035, S025, S036, S016⟩, S024, S014, S235, S136, S124⟩ := signs hS F (b 2 1 + s) (-(d 2)) (b 2 3 + s)
    have sum : b 2 1 + s + -(d 2) + (b 2 3 + s) = S0 + 2 * s := by rw [hS0]; ring
    rw [sum] at S123 S235 S136 S124
    have p123 : 0 < S0 + 2 * s := by linarith only [S00, s0]
    have p235 : 0 < d 1 * (S0 + 2 * s) - (b 2 1 + s) := by
      have := mul_pos (show 0 < 2 * d 1 - 1 by linarith only [d11]) s0
      linarith
    have p136 : 0 < d 2 * (S0 + 2 * s) - -(d 2) := by
      have := mul_pos d20 p123
      linarith
    have n035 : -(b 1 2 * (b 2 1 + s)) - d 1 * -(d 2) < 0 := by
      have := F.T.ij
      have := mul_pos B12 s0
      linarith
    have n025 : -(b 1 3 * (b 2 1 + s)) - d 1 * (b 2 3 + s) < 0 := by
      have := mul_pos B13 (add_pos B21 s0)
      have := mul_pos d10 (add_pos B23 s0)
      linarith
    have n036 : -(d 2 * (b 2 1 + s)) - b 2 1 * -(d 2) < 0 := by linarith only [mul_pos d20 s0]
    have n016 : -(d 2 * (b 2 3 + s)) - b 2 3 * -(d 2) < 0 := by linarith only [mul_pos d20 s0]
    have n024 : -(d 3 * (b 2 1 + s)) - b 3 1 * (b 2 3 + s) < 0 := by
      have := mul_pos d30 (add_pos B21 s0)
      have := mul_pos B31 (add_pos B23 s0)
      linarith
    have n014 : -(d 3 * -(d 2)) - b 3 2 * (b 2 3 + s) < 0 := by
      have := F.T.jk
      have := mul_pos B32 s0
      linarith
    have ev : v s = dir x (b 2 1 + s) (-(d 2)) (b 2 3 + s) := by rw [hv]
    have O : HasOutline x (dir x (b 2 1 + s) (-(d 2)) (b 2 3 + s)) ![4, 1, 6, 3, 5, 2] := by
      refine ⟨dir_ne F (add_pos B21 s0).ne', fun i => ?_⟩
      fin_cases i
      exacts [side_of_signs S124 S014 p124 n014 4 1, side_of_signs S136 S016 p136 n016 1 6, side_of_signs S136 S036 p136 n036 6 3,
        side_of_signs S235 S035 p235 n035 3 5, side_of_signs S235 S025 p235 n025 5 2, side_of_signs S124 S024 p124 n024 2 4]
    rw [← ev] at O
    have gap : ∀ i j : Fin 7, 0 < ⟪v s, x i - x j⟫ → ⟪v s, x j⟫ < ⟪v s, x i⟫ := fun i j h => by
      rw [inner_sub_right] at h; exact sub_pos.1 h
    -- the line at the level of `4`
    obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = MinimalityExtra.det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) := ⟨_, rfl⟩
    have Δ0 : 0 < Δ ^ 2 := by
      have : Δ ≠ 0 := hΔ ▸ frame_det3_ne F
      positivity
    obtain ⟨G, hG⟩ : ∃ G, G = (-Δ) • MinimalityExtra.cross (v s) (x 5 - x 3) := ⟨_, rfl⟩
    have Gz : ∀ z, ⟪G, z⟫ = -Δ * MinimalityExtra.det3 (x 5 - x 3) z (v s) := fun z => by
      rw [hG, real_inner_smul_left, LevelLine.det_eq_inner]
    have eP : D d b 1 2 3 • (x 5 - x 3) = dir x (-(d 1)) (b 1 2) (d 1 - b 1 2 - 1) := by
      have : x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) := by abel
      rw [this, smul_sub, F.T.ci.eq, eD1, dir]; module
    have eT : D d b 3 1 2 • (x 4 - x 3) = dir x (b 3 1) (b 3 2) (-1 - b 3 1 - b 3 2) := by
      have : x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) := by abel
      rw [this, smul_sub, F.T.ck.eq, eD3, dir]; module
    have e1 : D d b 3 1 2 • (x 1 - x 4) = dir x (1 - d 3 + b 3 2) (-(b 3 2)) (d 3) := by
      have : x 1 - x 4 = (x 1 - x 0) - (x 4 - x 0) := by abel
      rw [this, smul_sub, F.T.ck.eq, eD3, dir]; module
    have e2 : D d b 3 1 2 • (x 2 - x 4) = dir x (-(b 3 1)) (1 - d 3 + b 3 1) (d 3) := by
      have : x 2 - x 4 = (x 2 - x 0) - (x 4 - x 0) := by abel
      rw [this, smul_sub, F.T.ck.eq, eD3, dir]; module
    have scale : ∀ (z : ℝ³) (p q r c : ℝ), D d b 3 1 2 • z = dir x p q r →
        -(d 1) * (q * (b 2 3 + s) - r * -(d 2)) - b 1 2 * (p * (b 2 3 + s) - r * (b 2 1 + s)) + (d 1 - b 1 2 - 1) * (p * -(d 2) - q * (b 2 1 + s)) = c →
        D d b 1 2 3 * D d b 3 1 2 * ⟪G, z⟫ = -(c * Δ ^ 2) := fun z p q r c hz hc' => by
      have m : D d b 1 2 3 * D d b 3 1 2 * MinimalityExtra.det3 (x 5 - x 3) z (v s) =
          MinimalityExtra.det3 (D d b 1 2 3 • (x 5 - x 3)) (D d b 3 1 2 • z) (v s) := by
        simp only [MinimalityExtra.det3, PiLp.smul_apply, smul_eq_mul]; ring
      rw [eP, hz, ev, det3_dir, hc', ← hΔ, ← ev] at m
      rw [Gz]; linear_combination (-Δ) * m
    have pos : ∀ (z : ℝ³) (c : ℝ), D d b 1 2 3 * D d b 3 1 2 * ⟪G, z⟫ = -(c * Δ ^ 2) → c < 0 → 0 < ⟪G, z⟫ := fun z c h hc' =>
      pos_of_mul_pos_right (a := D d b 1 2 3 * D d b 3 1 2) (by rw [h]; exact neg_pos.2 (mul_neg_of_neg_of_pos hc' Δ0)) (mul_pos D1 D3).le
    have neg : ∀ (z : ℝ³) (c : ℝ), D d b 1 2 3 * D d b 3 1 2 * ⟪G, z⟫ = -(c * Δ ^ 2) → 0 < c → ⟪G, z⟫ ≤ 0 := fun z c h hc' =>
      (neg_of_mul_neg_right (a := D d b 1 2 3 * D d b 3 1 2) (by rw [h]; exact neg_neg_of_pos (mul_pos hc' Δ0)) (mul_pos D1 D3).le).le
    have gT' : 0 < ⟪G, x 4 - x 3⟫ := by
      refine pos _ _ (scale _ _ _ _ (-(d 1 * (b 3 2 * (S0 + 2 * s) + -(d 2)) + b 3 1 * (b 1 2 * (S0 + 2 * s) + -(d 2)) - (b 2 1 + s) * (b 3 2 - b 1 2))) eT ?_) (neg_neg_of_pos gT)
      rw [hS0]; ring
    have k1 : ⟪G, x 1 - x 4⟫ ≤ 0 := by
      refine neg _ _ (scale _ _ _ _ _ e1 ?_) G1
      rw [hS0]; ring
    have k2' : ⟪G, x 2 - x 4⟫ ≤ 0 := by
      refine neg _ _ (scale _ _ _ _ _ e2 ?_) G2
      rw [hS0]; ring
    have inj : Function.Injective ![(4 : Fin 7), 1, 6, 3, 5, 2] := by decide
    refine hN (HubInFront.level (k := 5) (a := 3) (g := G) inj O (by norm_num) (by norm_num) (fun i i1 i2 => ?_) (fun i i1 i2 => ?_) ?_ ?_ gT' k1 k2')
    · interval_cases i
      exacts [gap 1 4 u1', gap 6 4 u6, gap 3 4 u3]
    · interval_cases i
      exacts [gap 4 5 n5, gap 4 2 n2]
    · rw [Gz]; simp only [MinimalityExtra.det3]; ring
    · show ⟪G, x 5 - x 3⟫ = 0
      rw [Gz]; simp only [MinimalityExtra.det3]; ring
  exact key.exists.elim fun _ h => h

/-- **What is left.** A solid of this shape with `b₂₁ ≤ d₁ (b₂₁ - d₂ + b₂₃)` that is not locally Rupert has a determinant which is not positive (with `w = x 3 - x 0`,
`r = β (x 3 - x 2) - (x 3 - x 1)`, `n = b₃₂ (x 3 - x 2) + b₃₁ (x 3 - x 1)`), and
* `4` is above `2` and not below `6` in the direction `6`, and the determinant of `TricappedWithOneDeterminant` is not positive; or
* `4` is above `2` and below `6` in this direction, and one of the two guards of `level_at_W` fails; or
* `4` is not above `2` in this direction, and the conditions of `CapNotBeyondTheMiddleCorner.of_frame` fail. -/
theorem of_not_locallyRupert (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 < d 1) (h13 : b 1 3 < d 1) (h23 : b 2 3 < d 2) (hb : 1 ≤ d 2) (hc : 1 ≤ d 3)
    (hσ : b 2 1 ≤ d 1 * (b 2 1 - d 2 + b 2 3)) (hN : ¬ IsLocallyRupert (univ.image x)) :
    ⟪x 3 - x 0, x 3 - x 0⟫ * ⟪(b 1 2 / d 1) • (x 3 - x 2) - (x 3 - x 1), b 3 2 • (x 3 - x 2) + b 3 1 • (x 3 - x 1)⟫ ≤
        ⟪x 3 - x 0, (b 1 2 / d 1) • (x 3 - x 2) - (x 3 - x 1)⟫ * ⟪x 3 - x 0, b 3 2 • (x 3 - x 2) + b 3 1 • (x 3 - x 1)⟫ ∧
      ((0 < ⟪x 6 - x 0, x 4 - x 2⟫ ∧ ⟪x 6 - x 0, x 6 - x 4⟫ ≤ 0 ∧
          ⟪x 2 - x 0, x 2 - x 0⟫ * ⟪zv x - (1 - b 1 3 / d 1) • yv x, x 6 - x 0⟫ ≤
            ⟪x 2 - x 0, zv x - (1 - b 1 3 / d 1) • yv x⟫ * ⟪x 2 - x 0, x 6 - x 0⟫) ∨
        (0 < ⟪x 6 - x 0, x 4 - x 2⟫ ∧ 0 < ⟪x 6 - x 0, x 6 - x 4⟫ ∧
          ((d 1 + d 3 - 1 - b 3 2) * (b 1 2 * (b 2 1 - d 2 + b 2 3) - d 2) + (b 3 2 - b 1 2) * (d 1 * (b 2 1 - d 2 + b 2 3) - b 2 1) ≤ 0 ∨
            (d 1 + b 3 1) * (b 1 2 * (b 2 1 - d 2 + b 2 3) - d 2) - (1 + b 3 1 - d 3 + b 1 2) * (d 1 * (b 2 1 - d 2 + b 2 3) - b 2 1) ≤ 0)) ∨
        (⟪x 6 - x 0, x 4 - x 2⟫ ≤ 0 ∧ (d 1 - b 1 3) * b 3 1 + d 1 * b 3 2 ≤ b 3 1 ∧ b 1 2 < 1 ∧
          d 2 * b 3 1 * b 3 2 * (b 1 2 + b 1 3 - d 1) < d 3 * b 1 2 * (1 + b 1 3 - d 1) * (d 2 * b 3 1 + (d 2 - b 2 3) * b 3 2))) := by
  have u1 : d 2 < b 2 1 := by
    have k := mul_lt_mul_of_pos_left h12 F.T.cj.b0
    have := F.T.ij
    exact lt_of_mul_lt_mul_right (by linarith only [this, k]) F.T.ci.d0.le
  have S00 : 0 < b 2 1 - d 2 + b 2 3 := by linarith only [u1, F.T.cj.b1]
  have d11 : 1 < d 1 := by
    have : b 2 1 - d 2 + b 2 3 < b 2 1 := by linarith only [h23]
    by_contra h
    have := mul_le_mul_of_nonneg_right (not_lt.1 h) S00.le
    linarith only [this, hσ, ‹b 2 1 - d 2 + b 2 3 < b 2 1›]
  have S := sizes hS F hN h12 h13 h23 hb d11
  refine ⟨not_lt.1 fun h => hN (CapNotBeyondTheMiddleCorner.of_determinant hS F h12 h13 h23 hb hc d11 h), ?_⟩
  rcases lt_or_ge 0 ⟪x 6 - x 0, x 4 - x 2⟫ with hW | hW
  · rcases le_or_gt ⟪x 6 - x 0, x 6 - x 4⟫ 0 with hM | hM
    · exact .inl ⟨hW, hM, not_lt.1 fun det => OneDeterminant.frame hS F S hN det⟩
    · refine .inr (.inl ⟨hW, hM, ?_⟩)
      by_contra h
      rw [not_or, not_le, not_le] at h
      have hc' : b 2 3 < d 3 * (b 2 1 - d 2 + b 2 3) := by
        have := mul_le_mul_of_nonneg_right hc S00.le
        linarith only [this, u1]
      exact hN (level_at_W hS F S hσ hc' hW hM h.1 h.2)
  · refine .inr (.inr ⟨hW, ?_⟩)
    by_contra h
    refine hN (CapNotBeyondTheMiddleCorner.of_frame hS F h12 h13 h23 hb hc d11 (fun h9 => ⟨hσ, ?_⟩) (fun _ => hW))
    rcases le_or_gt 1 (b 1 2) with k | k
    · exact .inl k
    · exact .inr (not_lt.1 fun k' => h ⟨h9, k, k'⟩)

/-- The hypotheses of `level_at_W` can be satisfied. -/
example : IsLocallyRupert (univ.image CapNotBeyondTheMiddleCorner.exS) := by
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame CapNotBeyondTheMiddleCorner.exS_solid
  obtain ⟨n1, n2, n3⟩ := CapNotBeyondTheMiddleCorner.exS_numbers
  obtain ⟨e1, e2, e3⟩ := numbers F.T n1
  obtain ⟨e4, e5, e6⟩ := numbers F.T.rot.swap n2
  obtain ⟨e7, e8, e9⟩ := numbers F.T.rot n3
  have S : Sizes d b := by
    constructor <;> simp only [← e1, ← e2, ← e3, ← e4, ← e5, ← e6] <;> norm_num
  refine level_at_W CapNotBeyondTheMiddleCorner.exS_solid F S ?_ ?_ CapNotBeyondTheMiddleCorner.exS_not_below ?_ ?_ ?_
  all_goals simp only [← e1, ← e2, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, inner3]
  all_goals norm_num [CapNotBeyondTheMiddleCorner.exS, CapNotBeyondTheMiddleCorner.exT]

end Minimality.CapLevelAndOneDeterminant
