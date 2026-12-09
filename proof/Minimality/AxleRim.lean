import Minimality.TailEVT

set_option autoImplicit false

/-!
# Axle-rim form of Theorem 8.10 (`isRupert_of_edgeView_axleRim`)

At an edge view `u` with axle end `w = p 0 - h • u` (`h > 0`), strictly convex quadrilateral rim
`p : ZMod 4 → ℝ³`, middles `M` over `[p 3, p 0]` on the far side (`δ > 0`), parallel pair `(1, 0)`
depth-separated (`p 1` above `p 0`, `p 2, p 3` below), we tilt `u + ε • d(η)` with
`d(η) = (p 3 - p 0) + η • (p 0 - p 1)` so that `w` is exposed as a fifth rim vertex
`rim5 p w = ![p 0, p 1, p 2, p 3, w]`. Choosing `η ∈ {η_max / 3, 2 * η_max / 3}` ensures nonzero
pair torque on the pentagon without any torque / no-HDN hypothesis at `u`.
-/

namespace Minimality.AxleRim

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

/-- The tilted pentagon rim `p 0, p 1, p 2, p 3, w` (the axle end `w` inserted between `p 3` and `p 0`). -/
noncomputable def rim5 (p : ZMod 4 → ℝ³) (w : ℝ³) : ZMod 5 → ℝ³ := ![p 0, p 1, p 2, p 3, w]

/-- The tilt: `d = (p 3 - p 0) + η (p 0 - p 1)`. -/
noncomputable def tiltDir (p : ZMod 4 → ℝ³) (η : ℝ) : ℝ³ := (p 3 - p 0) + η • (p 0 - p 1)

private lemma zmod5_cases (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private lemma inner_Wv_self_neg {e c u : ℝ³} (h : det3 e c u ≠ 0) :
    ⟪Wv e c, c⟫ < 0 := by
  rw [inner_Wv]
  have he0 : e ≠ 0 := by
    intro h0; apply h; rw [h0]; simp [det3_expand]
  have hee : 0 < ⟪e, e⟫ :=
    lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr he0))
  have hsq : 0 ≤ ⟪⟪e, e⟫ • c - ⟪c, e⟫ • e, ⟪e, e⟫ • c - ⟪c, e⟫ • e⟫ := real_inner_self_nonneg
  have hexp : ⟪⟪e, e⟫ • c - ⟪c, e⟫ • e, ⟪e, e⟫ • c - ⟪c, e⟫ • e⟫ =
      ⟪e, e⟫ * (⟪e, e⟫ * ⟪c, c⟫ - ⟪c, e⟫ * ⟪c, e⟫) := by
    have hcomm : ⟪e, c⟫ = ⟪c, e⟫ := real_inner_comm c e
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, hcomm]
    ring
  rw [hexp] at hsq
  have hnonneg : 0 ≤ ⟪e, e⟫ * ⟪c, c⟫ - ⟪c, e⟫ * ⟪c, e⟫ :=
    (mul_nonneg_iff_of_pos_left hee).mp hsq
  have hne : ⟪e, e⟫ * ⟪c, c⟫ - ⟪c, e⟫ * ⟪c, e⟫ ≠ 0 := by
    intro heq
    have hzero : ⟪⟪e, e⟫ • c - ⟪c, e⟫ • e, ⟪e, e⟫ • c - ⟪c, e⟫ • e⟫ = 0 := by
      rw [hexp, heq, mul_zero]
    have hvec : ⟪e, e⟫ • c - ⟪c, e⟫ • e = 0 := inner_self_eq_zero.mp hzero
    have hc : ⟪e, e⟫ • c = ⟪c, e⟫ • e := sub_eq_zero.mp hvec
    have hdet0 : det3 e (⟪e, e⟫ • c) u = 0 := by
      rw [hc]; simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
    have hdet1 : det3 e (⟪e, e⟫ • c) u = ⟪e, e⟫ * det3 e c u := by
      simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hdet1] at hdet0
    exact h ((mul_eq_zero.mp hdet0).resolve_left hee.ne')
  have hpos : 0 < ⟪e, e⟫ * ⟪c, c⟫ - ⟪c, e⟫ * ⟪c, e⟫ := lt_of_le_of_ne hnonneg hne.symm
  have hcomm : ⟪e, c⟫ = ⟪c, e⟫ := real_inner_comm c e
  rw [hcomm]
  linarith

/-- **Axle-rim form of Theorem 8.10 (s122).**  Edge view `u` along the edge `p 0 – w`
(`w = p 0 - h u`, `h > 0`), strictly convex rim `p` (a quadrilateral), the pair (edge `[p 1, p 2]`,
corner `p 0`) depth separated with `p 1` above `p 0` and `p 2`, `p 3` below, middles of the face over
`[p 3, p 0]` on the far side of the chord (`δ > 0`), every other point strictly inside.
No torque / no-HDN hypothesis: the tilt `u + ε (tiltDir p η)` exposes `w` next to `p 0`, and the
pentagon's pair torque `⟪Wv e c, u⟫ + ε ⟪Wv e c, d⟫` is nonzero for one of two values of `η`
(slope `⟪Wv e c, p 0 - p 1⟫ = ⟪c,e⟫² - |e|²|c|² < 0`). -/
theorem isRupert_of_edgeView_axleRim (V M : Finset ℝ³) (u : ℝ³) (hu : u ≠ 0)
    (p : ZMod 4 → ℝ³) (h : ℝ) (hh : 0 < h) (hwV : p 0 - h • u ∈ V) (hpV : ∀ i, p i ∈ V)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (p (i + 1) - p i) (p j - p i) u)
    (hrest : ∀ v ∈ V, v ∉ M → v ≠ p 0 - h • u → (∀ j, v ≠ p j) → ∀ i,
      0 < det3 (p (i + 1) - p i) (v - p i) u)
    (hM : ∀ m ∈ M, ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ 0 < δ ∧ m = p 3 + s • (p 0 - p 3) + δ • u)
    (hpp : ParPairAt p u 1 0)
    (hz1 : ⟪p 0, u⟫ < ⟪p 1, u⟫) (hz2 : ⟪p 2, u⟫ < ⟪p 0, u⟫) (hz3 : ⟪p 3, u⟫ < ⟪p 0, u⟫) :
    IsRupert V := by
  let w : ℝ³ := p 0 - h • u
  let p5 : ZMod 5 → ℝ³ := rim5 p w
  have hp5V : ∀ i : ZMod 5, p5 i ∈ V := by
    intro i; fin_cases i
    · exact hpV 0
    · exact hpV 1
    · exact hpV 2
    · exact hpV 3
    · exact hwV
  have hz11 : (1 + 1 : ZMod 4) = 2 := by decide
  have hz21 : (2 + 1 : ZMod 4) = 3 := by decide
  have hz31 : (3 + 1 : ZMod 4) = 0 := by decide
  have hD012 : 0 < det3 (p 1 - p 0) (p 2 - p 0) u := hcyc 0 2 (by decide) (by decide)
  have hD013 : 0 < det3 (p 1 - p 0) (p 3 - p 0) u := hcyc 0 3 (by decide) (by decide)
  have hD120 : 0 < det3 (p 2 - p 1) (p 0 - p 1) u := by simpa [hz11] using hcyc 1 0 (by decide) (by decide)
  have hD123 : 0 < det3 (p 2 - p 1) (p 3 - p 1) u := by simpa [hz11] using hcyc 1 3 (by decide) (by decide)
  have hD230 : 0 < det3 (p 3 - p 2) (p 0 - p 2) u := by simpa [hz21] using hcyc 2 0 (by decide) (by decide)
  have hD231 : 0 < det3 (p 3 - p 2) (p 1 - p 2) u := by simpa [hz21] using hcyc 2 1 (by decide) (by decide)
  have hD301 : 0 < det3 (p 0 - p 3) (p 1 - p 3) u := by simpa [hz31] using hcyc 3 1 (by decide) (by decide)
  have hD302 : 0 < det3 (p 0 - p 3) (p 2 - p 3) u := by simpa [hz31] using hcyc 3 2 (by decide) (by decide)
  have hpar2 : det3 (p 2 - p 1) (p 2 - p 0) u < 0 := by
    have hp2 : det3 (p 2 - p 1) (p 2 - p 0) u * det3 (p 2 - p 1) (p 0 - p 1) u < 0 := by
      simpa [hz11] using hpp 2 (by decide)
    exact (mul_neg_iff.mp hp2).elim (fun h => absurd h.2 hD120.not_gt) (fun h => h.1)
  have hpar3 : det3 (p 2 - p 1) (p 3 - p 0) u < 0 := by
    have hp3 : det3 (p 2 - p 1) (p 3 - p 0) u * det3 (p 2 - p 1) (p 0 - p 1) u < 0 := by
      simpa [hz11] using hpp 3 (by decide)
    exact (mul_neg_iff.mp hp3).elim (fun h => absurd h.2 hD120.not_gt) (fun h => h.1)
  have hpar1 : det3 (p 2 - p 1) (p 1 - p 0) u < 0 := by
    have hp1 : det3 (p 2 - p 1) (p 1 - p 0) u * det3 (p 2 - p 1) (p 0 - p 1) u < 0 := by
      simpa [hz11] using hpp 1 (by decide)
    exact (mul_neg_iff.mp hp1).elim (fun h => absurd h.2 hD120.not_gt) (fun h => h.1)
  let A_par : ℝ := -det3 (p 2 - p 1) (p 3 - p 0) u
  let B_par : ℝ := det3 (p 2 - p 1) (p 0 - p 1) u
  have hA_par : 0 < A_par := neg_pos.mpr hpar3
  have hB_par : 0 < B_par := hD120
  let η_max : ℝ := A_par / B_par
  have hη_max : 0 < η_max := div_pos hA_par hB_par
  let η₁ : ℝ := η_max / 3
  let η₂ : ℝ := 2 * η_max / 3
  let W : ℝ³ := Wv (p 2 - p 1) (p 0 - p 1)
  let η : ℝ := if ⟪W, tiltDir p η₁⟫ = 0 then η₂ else η₁
  have hη_pos : 0 < η := by
    dsimp [η]; split_ifs <;> dsimp [η₁, η₂] <;> linarith
  have hη_lt : η < η_max := by
    dsimp [η]; split_ifs <;> dsimp [η₁, η₂] <;> linarith
  have hAB_pos : 0 < A_par - η * B_par := by
    have hmul : η * B_par < η_max * B_par := mul_lt_mul_of_pos_right hη_lt hB_par
    have hmaxB : η_max * B_par = A_par := div_mul_cancel₀ A_par hB_par.ne'
    linarith
  have hW_slope : ⟪W, p 0 - p 1⟫ < 0 := inner_Wv_self_neg hD120.ne'
  have hW_d : ⟪W, tiltDir p η⟫ ≠ 0 := by
    dsimp [η]
    split_ifs with h0
    · intro h2
      have hsub : ⟪W, tiltDir p η₂⟫ - ⟪W, tiltDir p η₁⟫ = 0 := by rw [h0, h2, sub_zero]
      have hlin : (η₂ - η₁) * ⟪W, p 0 - p 1⟫ = 0 := by
        calc (η₂ - η₁) * ⟪W, p 0 - p 1⟫
            = (⟪W, p 3 - p 0⟫ + η₂ * ⟪W, p 0 - p 1⟫) -
              (⟪W, p 3 - p 0⟫ + η₁ * ⟪W, p 0 - p 1⟫) := by ring
          _ = ⟪W, tiltDir p η₂⟫ - ⟪W, tiltDir p η₁⟫ := by
              simp [tiltDir, inner_add_right, real_inner_smul_right]
          _ = 0 := hsub
      rcases mul_eq_zero.mp hlin with hdiff | hs
      · dsimp [η₁, η₂] at hdiff; linarith
      · exact hW_slope.ne hs
    · exact h0
  let d : ℝ³ := tiltDir p η
  have hcyc5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 →
      0 < det3 (p5 (i + 1) - p5 i) (p5 j - p5 i) (u + ε • d) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases hji : j = i
    · simp [hji]
    · by_cases hji1 : j = i + 1
      · simp [hji1]
      · simp only [det3_add_smul]
        refine Eventually.mono (eventually_pos_affine ?_) (fun ε hε _ _ => hε)
        have h501 : (0 + 1 : ZMod 5) = 1 := by decide
        have h511 : (1 + 1 : ZMod 5) = 2 := by decide
        have h521 : (2 + 1 : ZMod 5) = 3 := by decide
        have h531 : (3 + 1 : ZMod 5) = 4 := by decide
        have h541 : (4 + 1 : ZMod 5) = 0 := by decide
        rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
          rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
          (try exact absurd rfl hji) <;>
          (try exact absurd (by decide) hji1)
        · -- i = 0, j = 2
          left; rw [h501]; dsimp [p5, rim5]; exact hD012
        · -- i = 0, j = 3
          left; rw [h501]; dsimp [p5, rim5]; exact hD013
        · -- i = 0, j = 4
          right; rw [h501]
          refine ⟨?_, ?_⟩
          · dsimp [p5, rim5, w]
            simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          · have hB : det3 (p5 1 - p5 0) (p5 4 - p5 0) d =
                h * det3 (p 1 - p 0) (p 3 - p 0) u := by
              dsimp [p5, rim5, w, d, tiltDir]
              simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            rw [hB]; exact mul_pos hh hD013
        · -- i = 1, j = 0
          left; rw [h511]; dsimp [p5, rim5]; exact hD120
        · -- i = 1, j = 3
          left; rw [h511]; dsimp [p5, rim5]; exact hD123
        · -- i = 1, j = 4
          left; rw [h511]
          have hA : det3 (p5 2 - p5 1) (p5 4 - p5 1) u =
              det3 (p 2 - p 1) (p 0 - p 1) u := by
            dsimp [p5, rim5, w]
            simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hA]; exact hD120
        · -- i = 2, j = 0
          left; rw [h521]; dsimp [p5, rim5]; exact hD230
        · -- i = 2, j = 1
          left; rw [h521]; dsimp [p5, rim5]; exact hD231
        · -- i = 2, j = 4
          left; rw [h521]
          have hA : det3 (p5 3 - p5 2) (p5 4 - p5 2) u =
              det3 (p 3 - p 2) (p 0 - p 2) u := by
            dsimp [p5, rim5, w]
            simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hA]; exact hD230
        · -- i = 3, j = 0
          right; rw [h531]
          refine ⟨?_, ?_⟩
          · dsimp [p5, rim5, w]
            simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          · have hB : det3 (p5 4 - p5 3) (p5 0 - p5 3) d =
                h * η * det3 (p 1 - p 0) (p 3 - p 0) u := by
              dsimp [p5, rim5, w, d, tiltDir]
              simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            rw [hB]; exact mul_pos (mul_pos hh hη_pos) hD013
        · -- i = 3, j = 1
          left; rw [h531]
          have hA : det3 (p5 4 - p5 3) (p5 1 - p5 3) u =
              det3 (p 0 - p 3) (p 1 - p 3) u := by
            dsimp [p5, rim5, w]
            simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hA]; exact hD301
        · -- i = 3, j = 2
          left; rw [h531]
          have hA : det3 (p5 4 - p5 3) (p5 2 - p5 3) u =
              det3 (p 0 - p 3) (p 2 - p 3) u := by
            dsimp [p5, rim5, w]
            simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hA]; exact hD302
        · -- i = 4, j = 1
          right; rw [h541]
          refine ⟨?_, ?_⟩
          · dsimp [p5, rim5, w]
            simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          · have hB : det3 (p5 0 - p5 4) (p5 1 - p5 4) d =
                h * det3 (p 1 - p 0) (p 3 - p 0) u := by
              dsimp [p5, rim5, w, d, tiltDir]
              simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            rw [hB]; exact mul_pos hh hD013
        · -- i = 4, j = 2
          right; rw [h541]
          refine ⟨?_, ?_⟩
          · dsimp [p5, rim5, w]
            simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          · have hB : det3 (p5 0 - p5 4) (p5 2 - p5 4) d =
                h * (det3 (p 3 - p 2) (p 0 - p 2) u + η * det3 (p 1 - p 0) (p 2 - p 0) u) := by
              dsimp [p5, rim5, w, d, tiltDir]
              simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            rw [hB]; exact mul_pos hh (add_pos hD230 (mul_pos hη_pos hD012))
        · -- i = 4, j = 3
          right; rw [h541]
          refine ⟨?_, ?_⟩
          · dsimp [p5, rim5, w]
            simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          · have hB : det3 (p5 0 - p5 4) (p5 3 - p5 4) d =
                h * η * det3 (p 1 - p 0) (p 3 - p 0) u := by
              dsimp [p5, rim5, w, d, tiltDir]
              simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            rw [hB]; exact mul_pos (mul_pos hh hη_pos) hD013
  have hpp5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ParPairAt p5 (u + ε • d) 1 0 := by
    have h511 : (1 + 1 : ZMod 5) = 2 := by decide
    have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < det3 (p5 (1 + 1) - p5 1) (p5 0 - p5 1) (u + ε • d) := by
      simp only [det3_add_smul]
      apply eventually_pos_affine
      left
      dsimp [p5, rim5]
      rw [h511]
      exact hD120
    have hneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j : ZMod 5, j ≠ 0 →
        det3 (p5 (1 + 1) - p5 1) (p5 j - p5 0) (u + ε • d) < 0 := by
      rw [Filter.eventually_all]
      intro j
      by_cases hj0 : j = 0
      · simp [hj0]
      · have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            0 < (-det3 (p5 (1 + 1) - p5 1) (p5 j - p5 0) u) +
              ε * (-det3 (p5 (1 + 1) - p5 1) (p5 j - p5 0) d) := by
          apply eventually_pos_affine
          rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hj0
          · left; dsimp [p5, rim5]; rw [h511]; exact neg_pos.mpr hpar1
          · left; dsimp [p5, rim5]; rw [h511]; exact neg_pos.mpr hpar2
          · left; dsimp [p5, rim5]; rw [h511]; exact neg_pos.mpr hpar3
          · right; rw [h511]
            refine ⟨?_, ?_⟩
            · dsimp [p5, rim5, w]
              simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
            · have hB : -det3 (p5 2 - p5 1) (p5 4 - p5 0) d = h * (A_par - η * B_par) := by
                dsimp [p5, rim5, w, d, tiltDir, A_par, B_par]
                simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
                ring
              rw [hB]; exact mul_pos hh hAB_pos
        refine Eventually.mono hlt (fun ε hε _ => ?_)
        rw [det3_add_smul]
        linarith only [hε]
    filter_upwards [hpos, hneg] with ε hεp hεn j hj
    exact mul_neg_of_neg_of_pos (hεn j hj) hεp
  have hz5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), DepthSepZ (fun i => ⟪p5 i, u + ε • d⟫) 1 0 := by
    have hlt_ev : ∀ (a b : ℝ³), ⟪b, u⟫ < ⟪a, u⟫ →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪b, u + ε • d⟫ < ⟪a, u + ε • d⟫ := by
      intro a b hab
      have haff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (⟪a, u⟫ - ⟪b, u⟫) + ε * (⟪a, d⟫ - ⟪b, d⟫) :=
        eventually_pos_affine (Or.inl (sub_pos.mpr hab))
      filter_upwards [haff] with ε hε
      simp only [inner_add_right, real_inner_smul_right] at hε ⊢
      linarith only [hε]
    have h01 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪p5 0, u + ε • d⟫ < ⟪p5 1, u + ε • d⟫ :=
      hlt_ev (p5 1) (p5 0) (by dsimp [p5, rim5]; exact hz1)
    have h20 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪p5 2, u + ε • d⟫ < ⟪p5 0, u + ε • d⟫ :=
      hlt_ev (p5 0) (p5 2) (by dsimp [p5, rim5]; exact hz2)
    have h30 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪p5 3, u + ε • d⟫ < ⟪p5 0, u + ε • d⟫ :=
      hlt_ev (p5 0) (p5 3) (by dsimp [p5, rim5]; exact hz3)
    have h40 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪p5 4, u + ε • d⟫ < ⟪p5 0, u + ε • d⟫ := by
      have huu : 0 < ⟪u, u⟫ :=
        lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_eq_zero.not.mpr hu))
      apply hlt_ev (p5 0) (p5 4)
      dsimp [p5, rim5, w]
      simp only [inner_sub_left, real_inner_smul_left]
      linarith [mul_pos hh huu]
    filter_upwards [h01, h20, h30, h40] with ε h1 h2 h3 h4
    left
    refine ⟨?_, ?_⟩
    · intro s hs1 hs2
      have hval : ((1 : ZMod 5) - 0).val = 1 := by decide
      rw [hval] at hs2
      have hs : s = 1 := by omega
      subst hs; simpa using h1
    · intro s hs1 hs2
      have hval : ((1 : ZMod 5) - 0).val = 1 := by decide
      rw [hval] at hs1
      interval_cases s
      · simpa using h2
      · simpa using h3
      · simpa using h4
  have hrest5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ V, (∀ j : ZMod 5, v ≠ p5 j) → ∀ i : ZMod 5,
      0 < det3 (p5 (i + 1) - p5 i) (v - p5 i) (u + ε • d) := by
    refine Filter.eventually_all_finset V |>.2 fun v hvV => ?_
    by_cases hvp : ∀ j : ZMod 5, v ≠ p5 j
    · simp only [det3_add_smul]
      refine Eventually.mono ?_ (fun ε hε _ => hε)
      rw [Filter.eventually_all]
      intro i
      apply eventually_pos_affine
      have hvw : v ≠ w := hvp 4
      have hv4 : ∀ j : ZMod 4, v ≠ p j := by
        intro j; fin_cases j
        · exact hvp 0
        · exact hvp 1
        · exact hvp 2
        · exact hvp 3
      have h501 : (0 + 1 : ZMod 5) = 1 := by decide
      have h511 : (1 + 1 : ZMod 5) = 2 := by decide
      have h521 : (2 + 1 : ZMod 5) = 3 := by decide
      have h531 : (3 + 1 : ZMod 5) = 4 := by decide
      have h541 : (4 + 1 : ZMod 5) = 0 := by decide
      have hi := zmod5_cases i
      by_cases hvM : v ∈ M
      · obtain ⟨s, δ, hs0, hs1, hδ0, rfl⟩ := hM v hvM
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · -- i = 0
          left; rw [h501]
          have hA : det3 (p5 1 - p5 0) ((p 3 + s • (p 0 - p 3) + δ • u) - p5 0) u =
              (1 - s) * det3 (p 1 - p 0) (p 3 - p 0) u := by
            dsimp [p5, rim5]
            simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hA]; exact mul_pos (sub_pos.mpr hs1) hD013
        · -- i = 1
          left; rw [h511]
          have hA : det3 (p5 2 - p5 1) ((p 3 + s • (p 0 - p 3) + δ • u) - p5 1) u =
              (1 - s) * det3 (p 2 - p 1) (p 3 - p 1) u + s * det3 (p 2 - p 1) (p 0 - p 1) u := by
            dsimp [p5, rim5]
            simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hA]; exact add_pos (mul_pos (sub_pos.mpr hs1) hD123) (mul_pos hs0 hD120)
        · -- i = 2
          left; rw [h521]
          have hA : det3 (p5 3 - p5 2) ((p 3 + s • (p 0 - p 3) + δ • u) - p5 2) u =
              s * det3 (p 3 - p 2) (p 0 - p 2) u := by
            dsimp [p5, rim5]
            simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hA]; exact mul_pos hs0 hD230
        · -- i = 3
          right; rw [h531]
          refine ⟨?_, ?_⟩
          · dsimp [p5, rim5, w]
            simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          · have hB : det3 (p5 4 - p5 3) ((p 3 + s • (p 0 - p 3) + δ • u) - p5 3) d =
                (δ + h * s) * η * det3 (p 1 - p 0) (p 3 - p 0) u := by
              dsimp [p5, rim5, w, d, tiltDir]
              simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            rw [hB]
            exact mul_pos (mul_pos (add_pos hδ0 (mul_pos hh hs0)) hη_pos) hD013
        · -- i = 4
          right; rw [h541]
          refine ⟨?_, ?_⟩
          · dsimp [p5, rim5, w]
            simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          · have hB : det3 (p5 0 - p5 4) ((p 3 + s • (p 0 - p 3) + δ • u) - p5 4) d =
                h * (1 - s) * η * det3 (p 1 - p 0) (p 3 - p 0) u := by
              dsimp [p5, rim5, w, d, tiltDir]
              simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            rw [hB]
            exact mul_pos (mul_pos (mul_pos hh (sub_pos.mpr hs1)) hη_pos) hD013
      · -- v ∉ M
        have hv_pos := hrest v hvV hvM hvw hv4
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · left; rw [h501]; dsimp [p5, rim5]; simpa using hv_pos 0
        · left; rw [h511]; dsimp [p5, rim5]; simpa [hz11] using hv_pos 1
        · left; rw [h521]; dsimp [p5, rim5]; simpa [hz21] using hv_pos 2
        · left; rw [h531]
          have hA : det3 (p5 4 - p5 3) (v - p5 3) u =
              det3 (p 0 - p 3) (v - p 3) u := by
            dsimp [p5, rim5, w]
            simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hA]; simpa [hz31] using hv_pos 3
        · right; rw [h541]
          refine ⟨?_, ?_⟩
          · dsimp [p5, rim5, w]
            simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          · have hB : det3 (p5 0 - p5 4) (v - p5 4) d =
                h * (det3 (p 0 - p 3) (v - p 3) u + η * det3 (p 1 - p 0) (v - p 0) u) := by
              dsimp [p5, rim5, w, d, tiltDir]
              simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            have hpos3 : 0 < det3 (p 0 - p 3) (v - p 3) u := by simpa [hz31] using hv_pos 3
            have hpos0 : 0 < det3 (p 1 - p 0) (v - p 0) u := by simpa using hv_pos 0
            rw [hB]; exact mul_pos hh (add_pos hpos3 (mul_pos hη_pos hpos0))
    · exact Eventually.of_forall fun _ h => absurd h hvp
  have h511 : (1 + 1 : ZMod 5) = 2 := by decide
  have hW_p5 : ⟪Wv (p5 (1 + 1) - p5 1) (p5 0 - p5 1), d⟫ ≠ 0 := by
    rw [h511]
    exact hW_d
  exact isRupert_rimTilt_torque V (by decide : 3 ≤ 5) p5 hp5V hu hpp5 hz5 hcyc5 hrest5
    (Or.inr hW_p5)

end Minimality.AxleRim

#print axioms Minimality.AxleRim.isRupert_of_edgeView_axleRim
