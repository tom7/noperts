module

public import MinimalityExtra.PentagonCycle
public import Minimality.Unimodal

@[expose] public section

/-!
# Task 44 wired end-to-end: Pentagon face-arc product test to `IsLocallyRupert`

Wires `MinimalityExtra.PentagonCycle` directly into
`Minimality.exists_firstOrderInward_of_unimodal` and
`MinimalityExtra.TransverseSectionComplete.hasInwardMotion_of_subset_normals`:

1. `pentagon_one_descent_isCyclicUnimodal`: For `z : ZMod 5 → ℝ` with
   `z 0 < z 1`, `z 2 < z 3`, `z 3 < z 4`, `z 4 < z 0`, proves
   `IsCyclicUnimodal z` directly (unique peak at `1 = B`, all five depths
   strictly distinct).
2. `pentagon_unimodal_subset_isLocallyRupert`: Given a strict pentagon
   `W = image x univ ⊆ V` whose shadow covers `V` along `e₃ = (0, 0, 1)`,
   with one descending edge `1 → 2` (`BC`) and no horizontal double normal,
   wires `exists_firstOrderInward_of_unimodal` +
   `hasInwardMotion_of_subset_normals` to conclude `IsLocallyRupert V`!
   (Allows omitted vertices of `V` over the edge `EA` across face `F`.)
3. `three_rays_product_isLocallyRupert`: Wires `three_rays_product_test`
   directly to `IsLocallyRupert V`: if `b₀ * b₁ * b₂ < a₀ * a₁ * a₂` and
   each face arc yields `IsLocallyRupert V` whenever `λᵢ₋₁ * bᵢ < λᵢ * aᵢ`,
   then `IsLocallyRupert V` holds for **all** positive sizes `λ₀, λ₁, λ₂ > 0`.
4. `three_rays_4_3_isLocallyRupert`: Wires `three_rays_max_lambda` directly
   to `IsLocallyRupert V` for all positive sizes when `0 < bᵢ < aᵢ`.
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.PentagonCycle
open MinimalityExtra.TransverseSectionComplete

namespace MinimalityExtra.PentagonCycleComplete

/-- **One descending edge `1 → 2` (`BC`) on a pentagon gives `IsCyclicUnimodal`:**
With `z 0 < z 1`, `z 2 < z 3`, `z 3 < z 4`, `z 4 < z 0`, all five depths are
strictly distinct (`z 2 < z 3 < z 4 < z 0 < z 1`) and `1` is the unique cyclic peak. -/
theorem pentagon_one_descent_isCyclicUnimodal {z : ZMod 5 → ℝ}
    (h01 : z 0 < z 1) (h23 : z 2 < z 3) (h34 : z 3 < z 4) (h40 : z 4 < z 0) :
    IsCyclicUnimodal z := by
  have ⟨_, _, _, _, h21⟩ := pentagon_one_descent_order h01 h23 h34 h40
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hmem : ∀ k : ZMod 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide
    rcases hmem i with rfl | rfl | rfl | rfl | rfl <;>
    rcases hmem j with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; linarith)
  · have hfilt : Finset.univ.filter
        (fun i : ZMod 5 => z (i - 1) < z i ∧ z (i + 1) < z i) = {1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i
      · constructor
        · rintro ⟨_, h⟩; change z 1 < z 0 at h; linarith
        · intro h; cases h
      · exact ⟨fun _ => rfl, fun _ => ⟨by change z 0 < z 1; linarith,
                                      by change z 2 < z 1; linarith⟩⟩
      · constructor
        · rintro ⟨_, h⟩; change z 3 < z 2 at h; linarith
        · intro h; cases h
      · constructor
        · rintro ⟨_, h⟩; change z 4 < z 3 at h; linarith
        · intro h; cases h
      · constructor
        · rintro ⟨_, h⟩; change z 0 < z 4 at h; linarith
        · intro h; cases h
    rw [hfilt, Finset.card_singleton]

/-- **Pentagon one-descending-edge theorem wired to `IsLocallyRupert V` (Task 44):**
Given a strict CCW pentagon `x : ZMod 5 → ℝ³` with `W = Finset.univ.image x ⊆ V`,
shadow covering `V` along `e₃ = (0, 0, 1)`, strictly ascending edges
`0→1, 2→3, 3→4, 4→0`, and no horizontal double normal on `W`, applies
`exists_firstOrderInward_of_unimodal` on `W` and transfers the strict motion
to `V` via `hasInwardMotion_of_subset_normals` (allowing omitted vertices of `V`
over the edge `4→0`). -/
theorem pentagon_one_descent_isLocallyRupert
    {V : Finset ℝ³} (x : ZMod 5 → ℝ³)
    (hWV : Finset.univ.image x ⊆ V)
    (hp : IsCcwPolygon (fun i => proj_xy (x i)))
    (hsh : ∀ v ∈ V, ∃ s : ℝ, v + s • (WithLp.toLp 2 ![0, 0, 1] : ℝ³) ∈
      convexHull ℝ ((Finset.univ.image x : Finset ℝ³) : Set ℝ³))
    (h01 : x 0 2 < x 1 2) (h23 : x 2 2 < x 3 2)
    (h34 : x 3 2 < x 4 2) (h40 : x 4 2 < x 0 2)
    (hnd : ¬ HasHorizontalDoubleNormal (fun i => proj_xy (x i)) (fun i => x i 2)) :
    IsLocallyRupert V := by
  classical
  let W : Finset ℝ³ := Finset.univ.image x
  have hxW : ∀ i : ZMod 5, x i ∈ W := fun i => Finset.mem_image_of_mem x (Finset.mem_univ i)
  have hinW : ∀ v ∈ W, (∀ i : ZMod 5, v ≠ x i) →
      proj_xy v ∈ interior (convexHull ℝ (Set.range fun i => proj_xy (x i))) := by
    intro v hv hne
    simp only [W, Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨i, rfl⟩ := hv
    exact (hne i rfl).elim
  have hz : IsCyclicUnimodal (fun i => x i 2) :=
    pentagon_one_descent_isCyclicUnimodal h01 h23 h34 h40
  obtain ⟨ω, τ, hfoi⟩ := exists_firstOrderInward_of_unimodal W x hxW hp hinW hz hnd
  let e3 : ℝ³ := WithLp.toLp 2 ![0, 0, 1]
  have hnondeg : ∃ p ∈ W, ∃ q ∈ W, ∃ r ∈ W, det3 (q - p) (r - p) e3 ≠ 0 := by
    refine ⟨x 0, hxW 0, x 1, hxW 1, x 2, hxW 2, ?_⟩
    have hside := hp.2 (0 : ZMod 5) (2 : ZMod 5) (by decide) (by decide)
    have hdet : det3 (x 1 - x 0) (x 2 - x 0) e3 =
        cross2 (proj_xy (x 1) - proj_xy (x 0)) (proj_xy (x 2) - proj_xy (x 0)) := by
      simp [det3, cross2, proj_xy, e3]
    rw [hdet]
    exact ne_of_gt hside
  refine (hasInwardMotion_of_subset_normals (V := V) (W := W) (d := e3)
    (ω := ω) (τ := τ) hWV hnondeg hsh ?_).isLocallyRupert
  intro v hv n hn0 hnd_orth hmax
  have hn2 : n 2 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at hnd_orth
    simpa [e3, star_trivial] using hnd_orth
  let n2 : ℝ² := WithLp.toLp 2 ![n 0, n 1]
  have hn2_ne : n2 ≠ 0 := by
    intro h0
    have h00 : n 0 = 0 := by simpa [n2] using congrArg (fun q : ℝ² => q 0) h0
    have h01' : n 1 = 0 := by simpa [n2] using congrArg (fun q : ℝ² => q 1) h0
    exact hn0 (by ext i; fin_cases i <;> simp [h00, h01', hn2])
  have hmem_nc : n2 ∈ normalConeAt (proj_xy '' convexHull ℝ (W : Set ℝ³)) (proj_xy v) := by
    rw [show (proj_xy : ℝ³ → ℝ²) = projL from rfl, LinearMap.image_convexHull]
    intro p hp_hull
    refine convexHull_min (t := {q : ℝ² | ⟪n2, q - proj_xy v⟫ ≤ 0})
      (fun q hq_img => by
        obtain ⟨y, hyW, rfl⟩ := hq_img
        have := hmax y hyW
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at this
        change ⟪n2, projL y - proj_xy v⟫ ≤ 0
        rw [inner_sub_right,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [n2, proj_xy, projL, star_trivial, hn2] at this ⊢
        linarith)
      (by
        refine convex_iff_forall_pos.2 fun a ha b hb s t hs ht hst => ?_
        have hlin : ⟪n2, (s • a + t • b) - proj_xy v⟫ =
            s * ⟪n2, a - proj_xy v⟫ + t * ⟪n2, b - proj_xy v⟫ := by
          have : (s • a + t • b) - proj_xy v = s • (a - proj_xy v) + t • (b - proj_xy v) := by
            calc (s • a + t • b) - proj_xy v
                = (s • a + t • b) - (s + t) • proj_xy v := by rw [hst, one_smul]
              _ = s • (a - proj_xy v) + t • (b - proj_xy v) := by module
          rw [this, inner_add_right, real_inner_smul_right, real_inner_smul_right]
        show ⟪n2, (s • a + t • b) - proj_xy v⟫ ≤ 0
        rw [hlin]
        change ⟪n2, a - proj_xy v⟫ ≤ 0 at ha
        change ⟪n2, b - proj_xy v⟫ ≤ 0 at hb
        nlinarith) hp_hull
  obtain ⟨ε, hε, hint_pt⟩ := hfoi v hv
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint_pt
  let δ := r / (2 * (‖n2‖ + 1))
  have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
  have hpert_mem : proj_xy v + ε • screenVel ω τ v + δ • n2 ∈
      proj_xy '' convexHull ℝ (W : Set ℝ³) := by
    refine interior_subset (hr_ball ?_)
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : proj_xy v + ε • screenVel ω τ v + δ • n2 - (proj_xy v + ε • screenVel ω τ v) =
        δ • n2 := by abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hmul : δ * (‖n2‖ + 1) = r / 2 := by
      dsimp [δ]; field_simp [(by positivity : ‖n2‖ + 1 ≠ 0)]
    nlinarith [norm_nonneg n2]
  have hnc_ineq := hmem_nc _ hpert_mem
  have hsub_eq : proj_xy v + ε • screenVel ω τ v + δ • n2 - proj_xy v =
      ε • screenVel ω τ v + δ • n2 := by abel
  rw [hsub_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hnc_ineq
  have hn2_pos : 0 < ⟪n2, n2⟫ := real_inner_self_pos.mpr hn2_ne
  have hlt : ⟪n2, screenVel ω τ v⟫ < 0 := by nlinarith [mul_pos hδ_pos hn2_pos]
  have hmatch : ⟪n, cross ω v + τ⟫ = ⟪n2, screenVel ω τ v⟫ := by
    have hcm : ∀ i : Fin 3, ((Matrix.toEuclideanLin (crossMatrix ω)) v) i = (cross ω v) i := by
      intro i; fin_cases i <;>
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
              Fin.sum_univ_three, crossMatrix, cross] <;> ring
    simp only [screenVel, n2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_two, star_trivial, hn2,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.add_apply, proj_xy, hcm]
    ring
  rw [hmatch]
  exact hlt

/-- **Three-ray product test wired to `IsLocallyRupert V` (Task 44):**
For positive sizes `λ₀, λ₁, λ₂ > 0`, `a₀, a₁, a₂ > 0`, and `b₀, b₁, b₂ ≥ 0`:
if `b₀ * b₁ * b₂ < a₀ * a₁ * a₂` and each face arc proves `IsLocallyRupert V`
whenever `λᵢ₋₁ * bᵢ < λᵢ * aᵢ`, then `IsLocallyRupert V` holds for **every**
choice of positive sizes! -/
theorem three_rays_product_isLocallyRupert
    {V : Finset ℝ³}
    {lam0 lam1 lam2 a0 a1 a2 b0 b1 b2 : ℝ}
    (hL0 : 0 < lam0) (hL1 : 0 < lam1) (hL2 : 0 < lam2)
    (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1)
    (hprod : b0 * b1 * b2 < a0 * a1 * a2)
    (h0 : lam2 * b0 < lam0 * a0 → IsLocallyRupert V)
    (h1 : lam0 * b1 < lam1 * a1 → IsLocallyRupert V)
    (h2 : lam1 * b2 < lam2 * a2 → IsLocallyRupert V) :
    IsLocallyRupert V := by
  rcases three_rays_product_test hL0 hL1 hL2 ha1 ha2 hb0 hb1 hprod with hc | hc | hc
  · exact h0 hc
  · exact h1 hc
  · exact h2 hc

/-- **Rounded-E4 `4:3` theorem wired to `IsLocallyRupert V` (Task 44):**
For positive sizes `λ₀, λ₁, λ₂ > 0`, if `0 < bᵢ < aᵢ` for all `i ∈ {0, 1, 2}`
and each face arc proves `IsLocallyRupert V` whenever `λᵢ₋₁ * bᵢ < λᵢ * aᵢ`,
then `IsLocallyRupert V` holds for **every** choice of positive sizes! -/
theorem three_rays_4_3_isLocallyRupert
    {V : Finset ℝ³}
    {lam0 lam1 lam2 a0 a1 a2 b0 b1 b2 : ℝ}
    (hL0 : 0 < lam0) (hL1 : 0 < lam1) (hL2 : 0 < lam2)
    (hb0 : 0 < b0) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (h01 : b0 < a0) (h11 : b1 < a1) (h21 : b2 < a2)
    (h0 : lam2 * b0 < lam0 * a0 → IsLocallyRupert V)
    (h1 : lam0 * b1 < lam1 * a1 → IsLocallyRupert V)
    (h2 : lam1 * b2 < lam2 * a2 → IsLocallyRupert V) :
    IsLocallyRupert V := by
  rcases three_rays_max_lambda hL0 hL1 hL2 hb0 hb1 hb2 h01 h11 h21 with hc | hc | hc
  · exact h0 hc
  · exact h1 hc
  · exact h2 hc

end MinimalityExtra.PentagonCycleComplete
