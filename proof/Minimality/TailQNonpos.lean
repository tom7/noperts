module

public import Minimality.Type24Z0
public import Minimality.ResidueRows
public import Minimality.Type24TailCerts

@[expose] public section

/-!
# Tail `Q < 0` -> `FacetCellF` at Facet `346` (`TailQNonpos.lean`, HT161(c))

Formalizes `fable160_DESIGN205.md` §3 and §6 item (1):
* **`facetCellF_of_Q_neg`**: from `F : S0xFac 9 s0x_S24 x`, `hs, ht, hx3`, and
  `Q < 0` (where `Q = (a + b + c - 1) - t * ((a - 1) * (e + f) - (d - 1) * (b + c))`
  in `Y = frameY x 1 0 2 6`), constructs the explicit view
  `u = (x 4 - x 0) + ε • (x 6 - x 4) + ε • (x 3 - x 4)` witnessing `FacetCellF F` at facet
  `8` (`346`, `nb 8 = {3, 4, 7}`).
  Key identity: `d0 - d4 = Q`, so `d4 * ⟪F.N 7, x 4 - x 0⟫ = (-Q) * F.f 7 (x 4) < 0`.
* **`not_facetCell346_of_Q_eq_zero`**: at the boundary `Q = 0`, `α • N3 + β • N4 + N7 = 0`
  with `α, β > 0`, so no `u` can make `⟪F.N s, u⟫ < 0` for all `s ∈ nb 8 = {3, 4, 7}`.
-/

namespace Minimality.TailQNonpos

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Z0
  Minimality.T24.ResidueRows Minimality.T24.TailCerts Minimality.Frame

/-- The tail discriminant `Q = (a + b + c - 1) - t * ((a - 1) * (e + f) - (d - 1) * (b + c))`. -/
def Qval (Y : Fin 7 → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
    t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2))

private lemma N7_x40_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    let Y := frameY x 1 0 2 6
    let d4 := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det
    d4 * ⟪F.N 7, x 4 - x 0⟫ = (-Qval Y t) * F.f 7 (x 4) := by
  intro Y d4
  have H := facts_of_fac F hs ht hx3
  have hE := frameE_det_ne_of_fac F
  let d0 := (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det
  let α := (Matrix.of ![Y 0 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det
  let β := (Matrix.of ![Y 3 - Y 2, Y 0 - Y 2, Y 4 - Y 2]).det
  have hY_comb : d4 • (Y 0 - Y 2) - d0 • (Y 4 - Y 2) =
      α • (Y 3 - Y 2) + β • (Y 6 - Y 2) := by
    ext i
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;>
      (dsimp [d4, d0, α, β]
       simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
       ring)
  have hx_comb : d4 • (x 0 - x 2) - d0 • (x 4 - x 2) =
      α • (x 3 - x 2) + β • (x 6 - x 2) := by
    have hmul : ∀ v : Fin 7,
        WithLp.ofLp (x v - x 1) = (frameE x 1 0 2 6) *ᵥ (Y v) := by
      intro v
      have hv := congrArg WithLp.ofLp (frame_eq (x := x) 1 0 2 6 hE v)
      simp only [WithLp.ofLp_add, Minimality.RimCell.emb] at hv
      rw [WithLp.ofLp_sub, hv]
      abel
    have hdiff : ∀ a b : Fin 7,
        WithLp.ofLp (x a - x b) = (frameE x 1 0 2 6) *ᵥ (Y a - Y b) := by
      intro a b
      rw [show x a - x b = (x a - x 1) - (x b - x 1) by abel, WithLp.ofLp_sub,
        hmul a, hmul b, Matrix.mulVec_sub]
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, hdiff,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_sub, ← Matrix.mulVec_add, hY_comb]
  have hdot : d4 * ⟪F.N 7, x 0 - x 2⟫ - d0 * ⟪F.N 7, x 4 - x 2⟫ = 0 := by
    have h := congrArg (fun v => ⟪F.N 7, v⟫) hx_comb
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right] at h
    have hz2 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
      rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_zero]
    have hz6 : ⟪F.N 7, x 6 - x 2⟫ = 0 := by
      rw [F.inner_sub, F.zero 7 6 (by decide), F.zero 7 2 (by decide), sub_zero]
    rw [hz2, hz6, mul_zero, mul_zero, add_zero] at h
    exact h
  have hQ_id : d0 - d4 = Qval Y t := by
    have hY0 : Y 0 = ![1, 0, 0] := H.hY0
    have hY2 : Y 2 = ![0, 1, 0] := H.hY2
    have hY6 : Y 6 = ![0, 0, 1] := H.hY6
    have h3 : Y 3 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) + Y 0 := eq_add_of_sub_eq H.hx3
    dsimp [d0, d4, Qval]
    rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, hY0, hY2, hY6]
    ring
  have h40 : ⟪F.N 7, x 4 - x 0⟫ = ⟪F.N 7, x 4 - x 2⟫ - ⟪F.N 7, x 0 - x 2⟫ := by
    rw [show x 4 - x 0 = (x 4 - x 2) - (x 0 - x 2) by abel, inner_sub_right]
  have h74 : ⟪F.N 7, x 4 - x 2⟫ = F.f 7 (x 4) := by
    rw [F.inner_sub, F.zero 7 2 (by decide), sub_zero]
  calc d4 * ⟪F.N 7, x 4 - x 0⟫
      = d4 * ⟪F.N 7, x 4 - x 2⟫ - d4 * ⟪F.N 7, x 0 - x 2⟫ := by rw [h40]; ring
    _ = (d4 - d0) * ⟪F.N 7, x 4 - x 2⟫ := by linarith [hdot]
    _ = (-Qval Y t) * F.f 7 (x 4) := by rw [h74, ← hQ_id]; ring

/-- **HT161(c) (`facetCellF_of_Q_neg`)**:
For `F : S0xFac 9 s0x_S24 x` with `hs, ht, hx3`, if `Q < 0`, then `FacetCellF F` holds at
facet `8` (`346`, `nb 8 = {3, 4, 7}`) with explicit view
`u = (x 4 - x 0) + ε • (x 6 - x 4) + ε • (x 3 - x 4)`. -/
theorem facetCellF_of_Q_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hQ : Qval (frameY x 1 0 2 6) t < 0) :
    FacetCellF F := by
  obtain ⟨Y, hY_eq⟩ : ∃ Y, Y = frameY x 1 0 2 6 := ⟨_, rfl⟩
  have H : Facts Y s t := hY_eq ▸ facts_of_fac F hs ht hx3
  have hd4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := H.d4
  have hmul_eq : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det * ⟪F.N 7, x 4 - x 0⟫ =
      (-Qval Y t) * F.f 7 (x 4) := hY_eq ▸ N7_x40_eq F hs ht hx3
  have h74_neg : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have hN7_40_neg : ⟪F.N 7, x 4 - x 0⟫ < 0 := by
    have hprod : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det * ⟪F.N 7, x 4 - x 0⟫ < 0 := by
      rw [hmul_eq]
      exact mul_neg_of_pos_of_neg (neg_pos.mpr (hY_eq ▸ hQ)) h74_neg
    by_contra hge
    push Not at hge
    linarith [mul_nonneg hd4.le hge]
  let c : ℝ := ⟪F.N 7, x 6 - x 4⟫ + ⟪F.N 7, x 3 - x 4⟫
  let ε : ℝ := (-⟪F.N 7, x 4 - x 0⟫) / (2 * (|c| + 1))
  have hε : 0 < ε := div_pos (neg_pos.mpr hN7_40_neg) (by positivity)
  let u : ℝ³ := (x 4 - x 0) + ε • (x 6 - x 4) + ε • (x 3 - x 4)
  refine ⟨8, u, ?_, fun k hk => ?_⟩
  · dsimp [u]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h8_40 : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
      rw [F.inner_sub, F.zero 8 4 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 8 0 (by decide))
    have h8_64 : ⟪F.N 8, x 6 - x 4⟫ = 0 := by
      rw [F.inner_sub, F.zero 8 6 (by decide), F.zero 8 4 (by decide), sub_self]
    have h8_34 : ⟪F.N 8, x 3 - x 4⟫ = 0 := by
      rw [F.inner_sub, F.zero 8 3 (by decide), F.zero 8 4 (by decide), sub_self]
    rw [h8_64, h8_34, mul_zero, add_zero, add_zero]
    exact h8_40
  · have hk' : k = 3 ∨ k = 4 ∨ k = 7 := by
      simpa [nb] using hk
    rcases hk' with rfl | rfl | rfl
    · dsimp [u]
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have h3_40 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
        rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide), sub_self]
      have h3_34 : ⟪F.N 3, x 3 - x 4⟫ = 0 := by
        rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 4 (by decide), sub_self]
      have h3_64 : ⟪F.N 3, x 6 - x 4⟫ < 0 := by
        rw [F.inner_sub, F.zero 3 4 (by decide), sub_zero]
        exact F.neg 3 6 (by decide)
      rw [h3_40, h3_34, mul_zero, zero_add, add_zero]
      exact mul_neg_of_pos_of_neg hε h3_64
    · dsimp [u]
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have h4_40 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
        rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 0 (by decide), sub_self]
      have h4_64 : ⟪F.N 4, x 6 - x 4⟫ = 0 := by
        rw [F.inner_sub, F.zero 4 6 (by decide), F.zero 4 4 (by decide), sub_self]
      have h4_34 : ⟪F.N 4, x 3 - x 4⟫ < 0 := by
        rw [F.inner_sub, F.zero 4 4 (by decide), sub_zero]
        exact F.neg 4 3 (by decide)
      rw [h4_40, h4_64, mul_zero, zero_add, zero_add]
      exact mul_neg_of_pos_of_neg hε h4_34
    · dsimp [u]
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hsum : ε * ⟪F.N 7, x 6 - x 4⟫ + ε * ⟪F.N 7, x 3 - x 4⟫ = ε * c := by
        dsimp [c]; ring
      have hbound : ε * c ≤ (-⟪F.N 7, x 4 - x 0⟫) / 2 := by
        have h1 : ε * c ≤ ε * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) hε.le
        have h2 : ε * |c| < (-⟪F.N 7, x 4 - x 0⟫) / 2 := by
          have hden : 0 < |c| + 1 := by positivity
          have hrat : |c| / (|c| + 1) < 1 := (div_lt_one hden).mpr (by linarith)
          calc ε * |c|
              = ((-⟪F.N 7, x 4 - x 0⟫) / 2) * (|c| / (|c| + 1)) := by
                dsimp [ε, c]; field_simp [hden.ne']
            _ < ((-⟪F.N 7, x 4 - x 0⟫) / 2) * 1 :=
                mul_lt_mul_of_pos_left hrat (half_pos (neg_pos.mpr hN7_40_neg))
            _ = (-⟪F.N 7, x 4 - x 0⟫) / 2 := mul_one _
        linarith
      linarith

/-- Boundary remark: at `Q = 0`, `FacetCellF` at facet `8` (`346`) cannot hold, because
`N7` is a negative linear combination of `N3` and `N4` on `span(x4 - x0, x6 - x4, x3 - x4) = ℝ³`. -/
theorem not_facetCell346_of_Q_eq_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hQ : Qval (frameY x 1 0 2 6) t = 0) :
    ¬ ∃ u : ℝ³, 0 < ⟪F.N 8, u⟫ ∧ ∀ k ∈ nb 8, ⟪F.N k, u⟫ < 0 := by
  obtain ⟨Y, hY_eq⟩ : ∃ Y, Y = frameY x 1 0 2 6 := ⟨_, rfl⟩
  have H : Facts Y s t := hY_eq ▸ facts_of_fac F hs ht hx3
  have hE := frameE_det_ne_of_fac F
  have hd4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det := H.d4
  have hmul_eq : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det * ⟪F.N 7, x 4 - x 0⟫ =
      (-Qval Y t) * F.f 7 (x 4) := hY_eq ▸ N7_x40_eq F hs ht hx3
  have hQ0 : Qval Y t = 0 := hY_eq ▸ hQ
  rw [hQ0, neg_zero, zero_mul] at hmul_eq
  have hN7_40 : ⟪F.N 7, x 4 - x 0⟫ = 0 := (mul_eq_zero.mp hmul_eq).resolve_left hd4.ne'
  have h3_64 : ⟪F.N 3, x 6 - x 4⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), sub_zero]; exact F.neg 3 6 (by decide)
  have h4_34 : ⟪F.N 4, x 3 - x 4⟫ < 0 := by
    rw [F.inner_sub, F.zero 4 4 (by decide), sub_zero]; exact F.neg 4 3 (by decide)
  have h7_64 : 0 < ⟪F.N 7, x 6 - x 4⟫ := by
    rw [F.inner_sub, F.zero 7 6 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 7 4 (by decide))
  have h7_34 : 0 < ⟪F.N 7, x 3 - x 4⟫ := by
    rw [F.inner_sub, F.zero 7 3 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 7 4 (by decide))
  let α : ℝ := -⟪F.N 7, x 6 - x 4⟫ / ⟪F.N 3, x 6 - x 4⟫
  let β : ℝ := -⟪F.N 7, x 3 - x 4⟫ / ⟪F.N 4, x 3 - x 4⟫
  have hα : 0 < α := div_pos_of_neg_of_neg (neg_lt_zero.mpr h7_64) h3_64
  have hβ : 0 < β := div_pos_of_neg_of_neg (neg_lt_zero.mpr h7_34) h4_34
  let v : ℝ³ := α • F.N 3 + β • F.N 4 + F.N 7
  have hv_40 : ⟪v, x 4 - x 0⟫ = 0 := by
    have h3_40 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
      rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide), sub_self]
    have h4_40 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
      rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 0 (by decide), sub_self]
    dsimp [v]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      h3_40, h4_40, hN7_40, mul_zero, mul_zero, add_zero, add_zero]
  have hv_64 : ⟪v, x 6 - x 4⟫ = 0 := by
    have h4_64 : ⟪F.N 4, x 6 - x 4⟫ = 0 := by
      rw [F.inner_sub, F.zero 4 6 (by decide), F.zero 4 4 (by decide), sub_self]
    have hcancel : α * ⟪F.N 3, x 6 - x 4⟫ = -⟪F.N 7, x 6 - x 4⟫ :=
      div_mul_cancel₀ _ h3_64.ne
    dsimp [v]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, h4_64,
      mul_zero, add_zero, hcancel]
    ring
  have hv_34 : ⟪v, x 3 - x 4⟫ = 0 := by
    have h3_34 : ⟪F.N 3, x 3 - x 4⟫ = 0 := by
      rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 4 (by decide), sub_self]
    have hcancel : β * ⟪F.N 4, x 3 - x 4⟫ = -⟪F.N 7, x 3 - x 4⟫ :=
      div_mul_cancel₀ _ h4_34.ne
    dsimp [v]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, h3_34,
      mul_zero, zero_add, hcancel]
    ring
  rintro ⟨u, _hu8, hu_nb⟩
  let E := frameE x 1 0 2 6
  have hmul : ∀ w : Fin 7, WithLp.ofLp (x w - x 1) = E *ᵥ (Y w) := by
    intro w
    have hw := congrArg WithLp.ofLp (frame_eq (x := x) 1 0 2 6 hE w)
    simp only [WithLp.ofLp_add, Minimality.RimCell.emb] at hw
    rw [WithLp.ofLp_sub, hw, hY_eq]
    abel
  have hdiff : ∀ a b : Fin 7, WithLp.ofLp (x a - x b) = E *ᵥ (Y a - Y b) := by
    intro a b
    rw [show x a - x b = (x a - x 1) - (x b - x 1) by abel, WithLp.ofLp_sub,
      hmul a, hmul b, Matrix.mulVec_sub]
  let uY : Fin 3 → ℝ := E⁻¹ *ᵥ WithLp.ofLp u
  have hu_eq : WithLp.ofLp u = E *ᵥ uY := by
    dsimp [uY]
    have hmul_inv : E *ᵥ (E⁻¹ *ᵥ WithLp.ofLp u) = (E * E⁻¹) *ᵥ WithLp.ofLp u :=
      Matrix.mulVec_mulVec (WithLp.ofLp u) E E⁻¹
    rw [hmul_inv, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hE), Matrix.one_mulVec]
  let e0 := (Matrix.of ![Y 4 - Y 0, Y 6 - Y 4, Y 3 - Y 4]).det
  have he0_id : e0 = -(Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det := by
    dsimp [e0]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
    ring
  have he0 : e0 < 0 := by rw [he0_id]; exact neg_lt_zero.mpr H.e0
  let c1 := (Matrix.of ![uY, Y 6 - Y 4, Y 3 - Y 4]).det
  let c2 := (Matrix.of ![Y 4 - Y 0, uY, Y 3 - Y 4]).det
  let c3 := (Matrix.of ![Y 4 - Y 0, Y 6 - Y 4, uY]).det
  have hcram : e0 • uY = c1 • (Y 4 - Y 0) + c2 • (Y 6 - Y 4) + c3 • (Y 3 - Y 4) := by
    ext i
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;>
      (dsimp [e0, c1, c2, c3]
       simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
       ring)
  have hx_u : e0 • u = c1 • (x 4 - x 0) + c2 • (x 6 - x 4) + c3 • (x 3 - x 4) := by
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_smul, WithLp.ofLp_add, hdiff, hu_eq,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_add, hcram]
  have hvu : e0 * ⟪v, u⟫ = 0 := by
    have h := congrArg (fun w => ⟪v, w⟫) hx_u
    simp only [inner_add_right, real_inner_smul_right, hv_40, hv_64, hv_34,
      mul_zero, add_zero] at h
    exact h
  have hvu0 : ⟪v, u⟫ = 0 := (mul_eq_zero.mp hvu).resolve_left he0.ne
  have h3u : ⟪F.N 3, u⟫ < 0 := hu_nb 3 (by simp [nb])
  have h4u : ⟪F.N 4, u⟫ < 0 := hu_nb 4 (by simp [nb])
  have h7u : ⟪F.N 7, u⟫ < 0 := hu_nb 7 (by simp [nb])
  dsimp [v] at hvu0
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hvu0
  nlinarith [mul_neg_of_pos_of_neg hα h3u, mul_neg_of_pos_of_neg hβ h4u]

end Minimality.TailQNonpos

