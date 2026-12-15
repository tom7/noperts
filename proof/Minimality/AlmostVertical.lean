module

public import Minimality.GenericLeaves

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset

namespace Minimality.Gen

open Minimality Minimality.Split

/-- **Almost-Vertical Edge-Plane Lemma (Carbon A463 `[THEOREM-H2-ALMOST-VERTICAL]`).**
On a rim `lab` with `StrictRimN`, `HiddenInTriangles`, and rim edge `a` having `D = ⟪x (lab (a+1)) - x (lab a), w⟫ ≠ 0`:
if every other rim edge `i ≠ a` has `Dl i ≠ 0`, there is a single transition vertex `tstar` where the vertical
condition `0 < c * Dl i + s * edgePlaneSpin` holds, and every other `(i, j)` satisfies the depth-order
separation `0 < σ_z * (ζ tstar - ζ j)` (when `0 < Dl i`) and `0 < σ_z * (ζ j - ζ tstar)` (when `Dl i < 0`),
then `EdgePlaneAny x` holds with explicit `(α, μ, s) = (c + M * σ_z * ζ tstar, -(M * σ_z) / D, s)` for
`M > 0` sufficiently large. -/
theorem edgePlaneAny_of_almostVertical {n k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (x : Fin n → ℝ³) (w : ℝ³) (lab : ZMod k → Fin n)
    (hinj : Function.Injective lab) (hrim : StrictRimN x w lab) (hhid : HiddenInTriangles x w lab)
    (a tstar : ZMod k) (hD : ⟪x (lab (a + 1)) - x (lab a), w⟫ ≠ 0)
    (σ_z c s : ℝ)
    (hDl : ∀ i : ZMod k, i ≠ a →
      Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w ≠ 0)
    (hplus : ∀ i j : ZMod k, i ≠ a → (j = i ∨ j = i + 1) → j ≠ tstar →
      0 < Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w →
      0 < σ_z * ((⟪x (lab tstar) - x (lab a), w⟫ / ⟪x (lab (a + 1)) - x (lab a), w⟫) -
                 (⟪x (lab j) - x (lab a), w⟫ / ⟪x (lab (a + 1)) - x (lab a), w⟫)))
    (hminus : ∀ i j : ZMod k, i ≠ a → (j = i ∨ j = i + 1) → j ≠ tstar →
      Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w < 0 →
      0 < σ_z * ((⟪x (lab j) - x (lab a), w⟫ / ⟪x (lab (a + 1)) - x (lab a), w⟫) -
                 (⟪x (lab tstar) - x (lab a), w⟫ / ⟪x (lab (a + 1)) - x (lab a), w⟫)))
    (htstar : ∀ i j : ZMod k, i ≠ a → (j = i ∨ j = i + 1) → j = tstar →
      0 < c * Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w +
          s * edgePlaneSpin (fun i => x (lab i)) w a i j) :
    EdgePlaneAny x := by
  set D := ⟪x (lab (a + 1)) - x (lab a), w⟫
  set ζ : ZMod k → ℝ := fun j => ⟪x (lab j) - x (lab a), w⟫ / D
  set Dl : ZMod k → ℝ := fun i =>
    Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w
  set sp : ZMod k → ZMod k → ℝ := fun i j => edgePlaneSpin (fun i => x (lab i)) w a i j
  -- Finite upper bound M₀ on -(c * Dl i + s * sp i j) / (σ_z * (ζ tstar - ζ j) * Dl i) for j ≠ tstar
  let P : ZMod k × ZMod k → Prop := fun p => p.1 ≠ a ∧ (p.2 = p.1 ∨ p.2 = p.1 + 1) ∧ p.2 ≠ tstar
  have hpos : ∀ p : ZMod k × ZMod k, P p → 0 < σ_z * (ζ tstar - ζ p.2) * Dl p.1 := by
    rintro ⟨i, j⟩ ⟨hia, hji, hjt⟩
    rcases lt_or_gt_of_ne (hDl i hia) with hneg | hposDl
    · have hm := hminus i j hia hji hjt hneg
      have h1 : σ_z * (ζ tstar - ζ j) = -(σ_z * (ζ j - ζ tstar)) := by ring
      rw [h1]
      dsimp [Dl]
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hm) hneg
    · dsimp [Dl]
      exact mul_pos (hplus i j hia hji hjt hposDl) hposDl
  let S : Finset (ZMod k × ZMod k) := Finset.univ
  let f : ZMod k × ZMod k → ℝ := fun p =>
    -(c * Dl p.1 + s * sp p.1 p.2) / (σ_z * (ζ tstar - ζ p.2) * Dl p.1)
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ p ∈ S, f p < M :=
    ⟨max 1 (S.sup' (⟨(a, a), Finset.mem_univ _⟩) f + 1),
      lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun p hp => by linarith [Finset.le_sup' f hp, le_max_right (1 : ℝ) (S.sup' (⟨(a, a), Finset.mem_univ _⟩) f + 1)]⟩
  refine ⟨k, inferInstance, lab, w, a, s, c + M * (σ_z * ζ tstar), -(M * σ_z) / D,
    hk, hinj, hrim, hhid, hD, ?_⟩
  intro i j hia hji
  have halg : (c + M * (σ_z * ζ tstar) + (-(M * σ_z) / D) * ⟪x (lab j) - x (lab a), w⟫) * Dl i +
      s * sp i j = (c * Dl i + s * sp i j) + M * (σ_z * (ζ tstar - ζ j) * Dl i) := by
    have hzj : ⟪x (lab j) - x (lab a), w⟫ = ζ j * D := by
      dsimp [ζ]; exact (div_mul_cancel₀ _ hD).symm
    rw [hzj]
    field_simp [hD]
    ring
  change 0 < (c + M * (σ_z * ζ tstar) + (-(M * σ_z) / D) * ⟪x (lab j) - x (lab a), w⟫) * Dl i + s * sp i j
  rw [halg]
  by_cases hjt : j = tstar
  · rw [hjt, sub_self, mul_zero, zero_mul, mul_zero, add_zero]
    simpa [Dl, sp, hjt] using htstar i j hia hji hjt
  · have hP : P (i, j) := ⟨hia, hji, hjt⟩
    have hcoef : 0 < σ_z * (ζ tstar - ζ j) * Dl i := hpos (i, j) hP
    have hlt := hM (i, j) (Finset.mem_univ (i, j))
    dsimp [f] at hlt
    rw [div_lt_iff₀ hcoef] at hlt
    linarith

/-- **Almost-Vertical Edge-Plane Lemma (midpoint `y_mid` form).**
States the `tstar` separation directly in terms of `y_{i,j} = edgePlaneSpin / Dl i` being separated
by `y_mid` with orientation `σ_y` (`0 < σ_y * (y_{i,tstar} - y_mid)` for `Dl i > 0` and
`0 < σ_y * (y_mid - y_{i,tstar})` for `Dl i < 0`). -/
theorem edgePlaneAny_of_almostVertical_mid {n k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (x : Fin n → ℝ³) (w : ℝ³) (lab : ZMod k → Fin n)
    (hinj : Function.Injective lab) (hrim : StrictRimN x w lab) (hhid : HiddenInTriangles x w lab)
    (a tstar : ZMod k) (hD : ⟪x (lab (a + 1)) - x (lab a), w⟫ ≠ 0)
    (σ_z σ_y y_mid : ℝ)
    (hDl : ∀ i : ZMod k, i ≠ a →
      Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w ≠ 0)
    (hplus : ∀ i j : ZMod k, i ≠ a → (j = i ∨ j = i + 1) → j ≠ tstar →
      0 < Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w →
      0 < σ_z * ((⟪x (lab tstar) - x (lab a), w⟫ / ⟪x (lab (a + 1)) - x (lab a), w⟫) -
                 (⟪x (lab j) - x (lab a), w⟫ / ⟪x (lab (a + 1)) - x (lab a), w⟫)))
    (hminus : ∀ i j : ZMod k, i ≠ a → (j = i ∨ j = i + 1) → j ≠ tstar →
      Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w < 0 →
      0 < σ_z * ((⟪x (lab j) - x (lab a), w⟫ / ⟪x (lab (a + 1)) - x (lab a), w⟫) -
                 (⟪x (lab tstar) - x (lab a), w⟫ / ⟪x (lab (a + 1)) - x (lab a), w⟫)))
    (htstar_plus : ∀ i j : ZMod k, i ≠ a → (j = i ∨ j = i + 1) → j = tstar →
      0 < Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w →
      0 < σ_y * (edgePlaneSpin (fun i => x (lab i)) w a i j /
          Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w - y_mid))
    (htstar_minus : ∀ i j : ZMod k, i ≠ a → (j = i ∨ j = i + 1) → j = tstar →
      Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w < 0 →
      0 < σ_y * (y_mid - edgePlaneSpin (fun i => x (lab i)) w a i j /
          Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w)) :
    EdgePlaneAny x := by
  refine edgePlaneAny_of_almostVertical hk x w lab hinj hrim hhid a tstar hD
    σ_z (-σ_y * y_mid) σ_y hDl hplus hminus ?_
  intro i j hia hji hjt
  set Dl := Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w
  set sp := edgePlaneSpin (fun i => x (lab i)) w a i j
  rcases lt_or_gt_of_ne (hDl i hia) with hneg | hpos
  · have hm := htstar_minus i j hia hji hjt hneg
    have hmul : 0 < (-Dl) * (σ_y * (y_mid - sp / Dl)) := mul_pos (neg_pos.mpr hneg) hm
    have hdiv : Dl * (sp / Dl) = sp := mul_div_cancel₀ sp (ne_of_lt hneg)
    have heq : (-Dl) * (σ_y * (y_mid - sp / Dl)) = (-σ_y * y_mid) * Dl + σ_y * sp := by
      calc (-Dl) * (σ_y * (y_mid - sp / Dl))
          = (-σ_y * y_mid) * Dl + σ_y * (Dl * (sp / Dl)) := by ring
        _ = (-σ_y * y_mid) * Dl + σ_y * sp := by rw [hdiv]
    linarith
  · have hp := htstar_plus i j hia hji hjt hpos
    have hmul : 0 < Dl * (σ_y * (sp / Dl - y_mid)) := mul_pos hpos hp
    have hdiv : Dl * (sp / Dl) = sp := mul_div_cancel₀ sp (ne_of_gt hpos)
    have heq : Dl * (σ_y * (sp / Dl - y_mid)) = (-σ_y * y_mid) * Dl + σ_y * sp := by
      calc Dl * (σ_y * (sp / Dl - y_mid))
          = (-σ_y * y_mid) * Dl + σ_y * (Dl * (sp / Dl)) := by ring
        _ = (-σ_y * y_mid) * Dl + σ_y * sp := by rw [hdiv]
    linarith

theorem isRupert_of_almostVertical {n k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (x : Fin n → ℝ³) (w : ℝ³) (lab : ZMod k → Fin n)
    (hinj : Function.Injective lab) (hrim : StrictRimN x w lab) (hhid : HiddenInTriangles x w lab)
    (a tstar : ZMod k) (hD : ⟪x (lab (a + 1)) - x (lab a), w⟫ ≠ 0)
    (σ_z c s : ℝ)
    (hDl : ∀ i : ZMod k, i ≠ a →
      Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w ≠ 0)
    (hplus : ∀ i j : ZMod k, i ≠ a → (j = i ∨ j = i + 1) → j ≠ tstar →
      0 < Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w →
      0 < σ_z * ((⟪x (lab tstar) - x (lab a), w⟫ / ⟪x (lab (a + 1)) - x (lab a), w⟫) -
                 (⟪x (lab j) - x (lab a), w⟫ / ⟪x (lab (a + 1)) - x (lab a), w⟫)))
    (hminus : ∀ i j : ZMod k, i ≠ a → (j = i ∨ j = i + 1) → j ≠ tstar →
      Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w < 0 →
      0 < σ_z * ((⟪x (lab j) - x (lab a), w⟫ / ⟪x (lab (a + 1)) - x (lab a), w⟫) -
                 (⟪x (lab tstar) - x (lab a), w⟫ / ⟪x (lab (a + 1)) - x (lab a), w⟫)))
    (htstar : ∀ i j : ZMod k, i ≠ a → (j = i ∨ j = i + 1) → j = tstar →
      0 < c * Split.det3 (x (lab (i + 1)) - x (lab i)) (x (lab (a + 1)) - x (lab a)) w +
          s * edgePlaneSpin (fun i => x (lab i)) w a i j) :
    IsRupert (univ.image x) :=
  edgePlaneAny_isRupert
    (edgePlaneAny_of_almostVertical hk x w lab hinj hrim hhid a tstar hD σ_z c s hDl hplus hminus htstar)


end Minimality.Gen
