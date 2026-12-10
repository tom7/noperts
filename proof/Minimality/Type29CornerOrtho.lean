module

public import Minimality.Type29Hole
public import Minimality.Tilt

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality.H29

open Minimality Minimality.H29K1

private theorem inner_E1_E2_eq_zero_of_corner34_35 {x : Fin 7 → ℝ³} (N : NF29 x)
    (h34 : ⟪x 3 - x 6, x 4 - x 6⟫ = 0) (h35 : ⟪x 3 - x 6, x 5 - x 6⟫ = 0) :
    ⟪N.E₁, x 3 - x 6⟫ = 0 ∧ ⟪N.E₂, x 3 - x 6⟫ = 0 := by
  have hst : 1 - N.s - N.t ≠ 0 := by linarith [N.hst]
  have e1 : (1 - N.t) • (x 4 - x 6) + N.t • (x 5 - x 6) = (1 - N.s - N.t) • N.E₁ := by
    nf29_vec N
  have e2 : N.s • (x 4 - x 6) + (1 - N.s) • (x 5 - x 6) = (1 - N.s - N.t) • N.E₂ := by
    nf29_vec N
  have h43 : ⟪x 4 - x 6, x 3 - x 6⟫ = 0 := by rw [real_inner_comm]; exact h34
  have h53 : ⟪x 5 - x 6, x 3 - x 6⟫ = 0 := by rw [real_inner_comm]; exact h35
  have h1 : (1 - N.s - N.t) * ⟪N.E₁, x 3 - x 6⟫ = 0 := by
    calc
      (1 - N.s - N.t) * ⟪N.E₁, x 3 - x 6⟫ = ⟪(1 - N.s - N.t) • N.E₁, x 3 - x 6⟫ := by
        rw [real_inner_smul_left]
      _ = ⟪(1 - N.t) • (x 4 - x 6) + N.t • (x 5 - x 6), x 3 - x 6⟫ := by rw [e1]
      _ = (1 - N.t) * ⟪x 4 - x 6, x 3 - x 6⟫ + N.t * ⟪x 5 - x 6, x 3 - x 6⟫ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      _ = 0 := by rw [h43, h53]; ring
  have h2 : (1 - N.s - N.t) * ⟪N.E₂, x 3 - x 6⟫ = 0 := by
    calc
      (1 - N.s - N.t) * ⟪N.E₂, x 3 - x 6⟫ = ⟪(1 - N.s - N.t) • N.E₂, x 3 - x 6⟫ := by
        rw [real_inner_smul_left]
      _ = ⟪N.s • (x 4 - x 6) + (1 - N.s) • (x 5 - x 6), x 3 - x 6⟫ := by rw [e2]
      _ = N.s * ⟪x 4 - x 6, x 3 - x 6⟫ + (1 - N.s) * ⟪x 5 - x 6, x 3 - x 6⟫ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      _ = 0 := by rw [h43, h53]; ring
  exact ⟨(mul_eq_zero.mp h1).resolve_left hst, (mul_eq_zero.mp h2).resolve_left hst⟩

private theorem zmod5_cases (i : ZMod 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  revert i; decide

private theorem fin7_cases (k : Fin 7) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
  revert k; decide

private theorem isCyclicUnimodal_pentPos {z : ZMod 5 → ℝ} (hinj : Function.Injective z)
    (h21 : z 2 < z 1) (h10 : z 1 < z 0) (h04 : z 0 < z 4) (h03 : z 0 < z 3) :
    IsCyclicUnimodal z := by
  refine ⟨hinj, ?_⟩
  have hne : z 3 ≠ z 4 := fun h => by have := hinj h; contradiction
  rcases lt_or_gt_of_ne hne with h34 | h43
  · have hf : Finset.univ.filter (fun i : ZMod 5 => z (i - 1) < z i ∧ z (i + 1) < z i) = {4} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
      · exact ⟨fun h => absurd h.1 (by rw [show (0 - 1 : ZMod 5) = 4 from rfl] at h; linarith),
          fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h.1 (by rw [show (1 - 1 : ZMod 5) = 0 from rfl] at h; linarith),
          fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h.2 (by rw [show (2 + 1 : ZMod 5) = 3 from rfl] at h; linarith),
          fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h.2 (by rw [show (3 + 1 : ZMod 5) = 4 from rfl] at h; linarith),
          fun h => absurd h (by decide)⟩
      · exact ⟨fun _ => rfl, fun _ => by
          rw [show (4 - 1 : ZMod 5) = 3 from rfl, show (4 + 1 : ZMod 5) = 0 from rfl]
          constructor <;> linarith⟩
    rw [hf, Finset.card_singleton]
  · have hf : Finset.univ.filter (fun i : ZMod 5 => z (i - 1) < z i ∧ z (i + 1) < z i) = {3} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
      · exact ⟨fun h => absurd h.1 (by rw [show (0 - 1 : ZMod 5) = 4 from rfl] at h; linarith),
          fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h.1 (by rw [show (1 - 1 : ZMod 5) = 0 from rfl] at h; linarith),
          fun h => absurd h (by decide)⟩
      · exact ⟨fun h => absurd h.2 (by rw [show (2 + 1 : ZMod 5) = 3 from rfl] at h; linarith),
          fun h => absurd h (by decide)⟩
      · exact ⟨fun _ => rfl, fun _ => by
          rw [show (3 - 1 : ZMod 5) = 2 from rfl, show (3 + 1 : ZMod 5) = 4 from rfl]
          constructor <;> linarith⟩
      · exact ⟨fun h => absurd h.1 (by rw [show (4 - 1 : ZMod 5) = 3 from rfl] at h; linarith),
          fun h => absurd h (by decide)⟩
    rw [hf, Finset.card_singleton]

private theorem isCyclicUnimodal_pentNeg {z : ZMod 5 → ℝ} (hinj : Function.Injective z)
    (h40 : z 4 < z 0) (h30 : z 3 < z 0) (h01 : z 0 < z 1) (h12 : z 1 < z 2) :
    IsCyclicUnimodal z := by
  refine ⟨hinj, ?_⟩
  have hf : Finset.univ.filter (fun i : ZMod 5 => z (i - 1) < z i ∧ z (i + 1) < z i) = {2} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun h => absurd h.2 (by rw [show (0 + 1 : ZMod 5) = 1 from rfl] at h; linarith),
        fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h.2 (by rw [show (1 + 1 : ZMod 5) = 2 from rfl] at h; linarith),
        fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => rfl, fun _ => by
        rw [show (2 - 1 : ZMod 5) = 1 from rfl, show (2 + 1 : ZMod 5) = 3 from rfl]
        constructor <;> linarith⟩
    · exact ⟨fun h => absurd h.1 (by rw [show (3 - 1 : ZMod 5) = 2 from rfl] at h; linarith),
        fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h.2 (by rw [show (4 + 1 : ZMod 5) = 0 from rfl] at h; linarith),
        fun h => absurd h (by decide)⟩
  rw [hf, Finset.card_singleton]

private theorem isOpen_pentPos :
    IsOpen {z : ZMod 5 → ℝ | z 2 < z 1 ∧ z 1 < z 0 ∧ z 0 < z 4 ∧ z 0 < z 3} := by
  have h1 : IsOpen {z : ZMod 5 → ℝ | z 2 < z 1} :=
    isOpen_lt (continuous_apply 2) (continuous_apply 1)
  have h2 : IsOpen {z : ZMod 5 → ℝ | z 1 < z 0} :=
    isOpen_lt (continuous_apply 1) (continuous_apply 0)
  have h3 : IsOpen {z : ZMod 5 → ℝ | z 0 < z 4} :=
    isOpen_lt (continuous_apply 0) (continuous_apply 4)
  have h4 : IsOpen {z : ZMod 5 → ℝ | z 0 < z 3} :=
    isOpen_lt (continuous_apply 0) (continuous_apply 3)
  exact h1.inter (h2.inter (h3.inter h4))

private theorem isOpen_pentNeg :
    IsOpen {z : ZMod 5 → ℝ | z 4 < z 0 ∧ z 3 < z 0 ∧ z 0 < z 1 ∧ z 1 < z 2} := by
  have h1 : IsOpen {z : ZMod 5 → ℝ | z 4 < z 0} :=
    isOpen_lt (continuous_apply 4) (continuous_apply 0)
  have h2 : IsOpen {z : ZMod 5 → ℝ | z 3 < z 0} :=
    isOpen_lt (continuous_apply 3) (continuous_apply 0)
  have h3 : IsOpen {z : ZMod 5 → ℝ | z 0 < z 1} :=
    isOpen_lt (continuous_apply 0) (continuous_apply 1)
  have h4 : IsOpen {z : ZMod 5 → ℝ | z 1 < z 2} :=
    isOpen_lt (continuous_apply 1) (continuous_apply 2)
  exact h1.inter (h2.inter (h3.inter h4))

private theorem eventually_lt_tilt {a b u v : ℝ³} (h : ⟪a, u⟫ < ⟪b, u⟫) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪a, u + ε • v⟫ < ⟪b, u + ε • v⟫ := by
  have hc : Continuous fun ε : ℝ => ⟪a, u + ε • v⟫ - ⟪b, u + ε • v⟫ := by fun_prop
  have h0 : (fun ε : ℝ => ⟪a, u + ε • v⟫ - ⟪b, u + ε • v⟫) 0 < 0 := by simpa using sub_lt_zero.mpr h
  exact (hc.continuousAt.eventually (isOpen_Iio.mem_nhds h0)).filter_mono nhdsWithin_le_nhds |>.mono
    fun _ hε => sub_lt_zero.mp hε

private theorem eventually_lt_tilt_eq {a b u v : ℝ³} (hu : ⟪a, u⟫ = ⟪b, u⟫)
    (hv : ⟪a, v⟫ < ⟪b, v⟫) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪a, u + ε • v⟫ < ⟪b, u + ε • v⟫ := by
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [inner_add_right, real_inner_smul_right, hu]
  linarith [mul_lt_mul_of_pos_left hv hε]

private theorem corner34_35_pent_dets {x : Fin 7 → ℝ³} (N : NF29 x) (hb0 : 0 < N.b0)
    (ha0' : N.a0 + N.h0 * N.s < 0) (hb2' : N.b2 + N.h2 * N.t < 0)
    (h504' : N.a0 + N.b0 + N.h0 * (N.s + N.t) < 1)
    (h245' : N.a2 + N.b2 + N.h2 * (N.s + N.t) < 1)
    (h502' : 0 < (N.a0 + N.h0 * N.s) * (N.b2 + N.h2 * N.t - 1) -
      (N.a2 + N.h2 * N.s) * (N.b0 + N.h0 * N.t - 1))
    (h652' : 0 < N.s * (1 - N.b2) + N.a2 * (N.t - 1) - N.h2 * N.s)
    (h021' : 0 < (N.a0 + N.h0 * N.s) * (N.b2 + N.h2 * N.t) -
      (N.a2 + N.h2 * N.s) * (N.b0 + N.h0 * N.t))
    (σ : ℝ) (hσD : 0 < σ * (-det3 N.E₁ N.E₂ N.E₃)) :
    let p : ZMod 5 → ℝ³ := ![x 4, x 6, x 5, x 0, x 2]
    let u₀ : ℝ³ := x 3 - x 6
    (∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 → 0 < det3 (p (i + 1) - p i) (p j - p i) (σ • u₀)) ∧
    (∀ i : ZMod 5, 0 < det3 (p (i + 1) - p i) (x 1 - p i) (σ • u₀)) ∧
    (0 < det3 (p (2 + 1) - p 2) (x 3 - p 2) (σ • u₀)) ∧
    (0 < det3 (p (3 + 1) - p 3) (x 3 - p 3) (σ • u₀)) ∧
    (0 < det3 (p (4 + 1) - p 4) (x 3 - p 4) (σ • u₀)) := by
  dsimp only
  set p : ZMod 5 → ℝ³ := ![x 4, x 6, x 5, x 0, x 2]
  set u₀ : ℝ³ := x 3 - x 6
  have hp0 : p 0 = x 4 := rfl
  have hp1 : p 1 = x 6 := rfl
  have hp2 : p 2 = x 5 := rfl
  have hp3 : p 3 = x 0 := rfl
  have hp4 : p 4 = x 2 := rfl
  have hDet : ∀ (a b : ℝ³) (c : ℝ),
      det3 a b (σ • u₀) = c * (σ * (-det3 N.E₁ N.E₂ N.E₃)) → 0 < c →
      0 < det3 a b (σ • u₀) := fun a b c he hc => by rw [he]; exact mul_pos hc hσD
  have h465 : 0 < N.s + N.t - 1 := by linarith only [N.hst]
  have h650 : 0 < N.s * (1 - N.b0) + N.a0 * (N.t - 1) - N.h0 * N.s := by linarith only [N.d035]
  have h502 : 0 < (N.a0 + N.h0 * N.s) * (N.b2 + N.h2 * N.t - 1) -
      (N.a2 + N.h2 * N.s) * (N.b0 + N.h0 * N.t - 1) := h502'
  have h024 : 0 < (N.a0 + N.h0 * N.s) * (N.b2 + N.h2 * N.t) -
      (N.a2 + N.h2 * N.s) * (N.b0 + N.h0 * N.t) +
      ((N.b0 + N.h0 * N.t) - (N.b2 + N.h2 * N.t)) := by
    have hb0' : 0 < N.b0 + N.h0 * N.t := add_pos hb0 (mul_pos N.hh0 N.ht)
    linarith only [h021', hb2', hb0']
  have h246 : 0 < N.b2 * N.s + (1 - N.h2 - N.a2) * N.t - N.b2 := N.d234
  have h460 : 0 < (N.s - 1) * N.b0 + N.t * (1 - N.a0 - N.h0) := by
    have h1ah : N.b0 < 1 - N.a0 - N.h0 := by linarith only [N.t345_0]
    nlinarith [N.hst, N.ht, hb0]
  have h462 : 0 < N.b2 * N.s + (1 - N.h2 - N.a2) * N.t - N.b2 := N.d234
  have h652 : 0 < N.s * (1 - N.b2) + N.a2 * (N.t - 1) - N.h2 * N.s := h652'
  have h504 : 0 < 1 - N.a0 - N.b0 - N.h0 * (N.s + N.t) := by linarith only [h504']
  have h245 : 0 < 1 - N.a2 - N.b2 - N.h2 * (N.s + N.t) := by linarith only [h245']
  have h026 : 0 < N.a0 * N.b2 - N.a2 * N.b0 +
      N.s * (N.b0 * (1 - N.h2) - N.b2 * (1 - N.h0)) +
      N.t * (N.a2 * (1 - N.h0) - N.a0 * (1 - N.h2)) := N.d023
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hji hji1
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      (try exact absurd rfl hji) <;> (try exact absurd rfl hji1) <;>
      simp only [show (0 + 1 : ZMod 5) = 1 from rfl, show (1 + 1 : ZMod 5) = 2 from rfl,
        show (2 + 1 : ZMod 5) = 3 from rfl, show (3 + 1 : ZMod 5) = 4 from rfl,
        show (4 + 1 : ZMod 5) = 0 from rfl, hp0, hp1, hp2, hp3, hp4]
    · exact hDet _ _ _ (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h465
    · exact hDet _ _ _ (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h460
    · exact hDet _ _ _ (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h462
    · exact hDet _ _ _ (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h465
    · exact hDet _ _ _ (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h650
    · exact hDet _ _ _ (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h652
    · exact hDet _ _ _ (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h504
    · exact hDet _ _ _ (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h650
    · exact hDet _ _ _ (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h502
    · exact hDet _ _ _ (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h024
    · exact hDet _ _ _ (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h026
    · exact hDet _ _ _ (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h502
    · exact hDet _ _ _ (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h246
    · exact hDet _ _ _ (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h245
    · exact hDet _ _ _ (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h024
  · intro i
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp only [show (0 + 1 : ZMod 5) = 1 from rfl, show (1 + 1 : ZMod 5) = 2 from rfl,
        show (2 + 1 : ZMod 5) = 3 from rfl, show (3 + 1 : ZMod 5) = 4 from rfl,
        show (4 + 1 : ZMod 5) = 0 from rfl, hp0, hp1, hp2, hp3, hp4]
    · exact hDet _ _ N.t (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) N.ht
    · exact hDet _ _ N.s (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) N.hs
    · exact hDet _ _ (-(N.a0 + N.h0 * N.s))
        (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring)
        (neg_pos.mpr ha0')
    · exact hDet _ _ ((N.a0 + N.h0 * N.s) * (N.b2 + N.h2 * N.t) -
        (N.a2 + N.h2 * N.s) * (N.b0 + N.h0 * N.t))
        (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h021'
    · exact hDet _ _ (-(N.b2 + N.h2 * N.t))
        (by simp only [u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring)
        (neg_pos.mpr hb2')
  · exact hDet _ _ _ (by simp only [show (2 + 1 : ZMod 5) = 3 from rfl, hp2, hp3, u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h650
  · exact hDet _ _ _ (by simp only [show (3 + 1 : ZMod 5) = 4 from rfl, hp3, hp4, u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h026
  · exact hDet _ _ _ (by simp only [show (4 + 1 : ZMod 5) = 0 from rfl, hp4, hp0, u₀, det3_smul_right]; nf29_simp N; simp only [det3c]; ring) h246

/-- **Right-angle corner stratum `36 ⊥ 46, 36 ⊥ 56` (projected pentagon regime)**:
when edge `x 3 - x 6` is perpendicular to `x 4 - x 6` and `x 5 - x 6` (with `x 4 - x 6` and
`x 5 - x 6` obtuse) and the `x 3 - x 6` projection of `(4, 6, 5, 0, 2)` is a strictly convex
pentagon enclosing `x 1`, tilting `±(x 3 - x 6)` yields a Rupert view via
`isRupert_of_tilted_unimodal'`. -/
theorem isRupert_of_corner34_35_pent {x : Fin 7 → ℝ³} (N : NF29 x) (hb0 : 0 < N.b0)
    (h34 : ⟪x 3 - x 6, x 4 - x 6⟫ = 0) (h35 : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (h45 : ⟪x 4 - x 6, x 5 - x 6⟫ < 0)
    (ha0' : N.a0 + N.h0 * N.s < 0) (hb2' : N.b2 + N.h2 * N.t < 0)
    (h504' : N.a0 + N.b0 + N.h0 * (N.s + N.t) < 1)
    (h245' : N.a2 + N.b2 + N.h2 * (N.s + N.t) < 1)
    (h502' : 0 < (N.a0 + N.h0 * N.s) * (N.b2 + N.h2 * N.t - 1) -
      (N.a2 + N.h2 * N.s) * (N.b0 + N.h0 * N.t - 1))
    (h652' : 0 < N.s * (1 - N.b2) + N.a2 * (N.t - 1) - N.h2 * N.s)
    (h021' : 0 < (N.a0 + N.h0 * N.s) * (N.b2 + N.h2 * N.t) -
      (N.a2 + N.h2 * N.s) * (N.b0 + N.h0 * N.t)) :
    IsRupert (univ.image x) := by
  classical
  set u₀ : ℝ³ := x 3 - x 6
  have hu₀ : u₀ ≠ 0 := sub_ne_zero.mpr (N.inj.ne (by decide))
  have hu₀_pos : 0 < ⟪u₀, u₀⟫ := real_inner_self_pos.mpr hu₀
  obtain ⟨hE1, hE2⟩ := inner_E1_E2_eq_zero_of_corner34_35 N h34 h35
  have hE3 : ⟪-N.E₃, u₀⟫ = ⟪u₀, u₀⟫ := by
    have e3 : -N.E₃ = u₀ + N.s • N.E₁ + N.t • N.E₂ := by dsimp only [u₀]; nf29_vec N
    rw [e3, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hE1, hE2]
    ring
  have h16 : ⟪x 1 - x 6, u₀⟫ = 0 := by
    have e : x 1 - x 6 = (-N.s) • N.E₁ + (-N.t) • N.E₂ := by nf29_vec N
    rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, hE1, hE2]; ring
  have h46 : ⟪x 4 - x 6, u₀⟫ = 0 := by rw [real_inner_comm]; exact h34
  have h56 : ⟪x 5 - x 6, u₀⟫ = 0 := by rw [real_inner_comm]; exact h35
  have h06 : ⟪x 0 - x 6, u₀⟫ = N.h0 * ⟪u₀, u₀⟫ := by
    have e : x 0 - x 6 = (N.a0 - N.s) • N.E₁ + (N.b0 - N.t) • N.E₂ + N.h0 • (-N.E₃) := by
      nf29_vec N
    rw [e, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hE1, hE2, hE3]
    ring
  have h26 : ⟪x 2 - x 6, u₀⟫ = N.h2 * ⟪u₀, u₀⟫ := by
    have e : x 2 - x 6 = (N.a2 - N.s) • N.E₁ + (N.b2 - N.t) • N.E₂ + N.h2 • (-N.E₃) := by
      nf29_vec N
    rw [e, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hE1, hE2, hE3]
    ring
  have hd4 : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  have hd5 : 0 < ⟪x 6 - x 5, x 6 - x 5⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  have ha : ⟪x 6 - x 4, x 6 - x 5⟫ < 0 := by
    have e : ⟪x 6 - x 4, x 6 - x 5⟫ = ⟪x 4 - x 6, x 5 - x 6⟫ := by
      have e1 : x 6 - x 4 = -(x 4 - x 6) := by abel
      have e2 : x 6 - x 5 = -(x 5 - x 6) := by abel
      rw [e1, e2, inner_neg_neg]
    linarith
  set δ : ℝ := min ((-⟪x 6 - x 4, x 6 - x 5⟫) / (2 * ⟪x 6 - x 4, x 6 - x 4⟫))
    (⟪x 6 - x 5, x 6 - x 5⟫ / (2 * (-⟪x 6 - x 4, x 6 - x 5⟫)))
  have hδ : 0 < δ := lt_min (div_pos (neg_pos.mpr ha) (by positivity))
    (div_pos hd5 (mul_pos (by norm_num) (neg_pos.mpr ha)))
  set v₀ : ℝ³ := (x 6 - x 5) + δ • (x 6 - x 4)
  have hv4 : ⟪x 6 - x 4, v₀⟫ < 0 := by
    have hδ1 : δ ≤ (-⟪x 6 - x 4, x 6 - x 5⟫) / (2 * ⟪x 6 - x 4, x 6 - x 4⟫) := min_le_left _ _
    have hδ1' : δ * (2 * ⟪x 6 - x 4, x 6 - x 4⟫) ≤ -⟪x 6 - x 4, x 6 - x 5⟫ :=
      (le_div_iff₀ (by positivity)).mp hδ1
    rw [inner_add_right, real_inner_smul_right]
    nlinarith
  have hv5 : 0 < ⟪x 6 - x 5, v₀⟫ := by
    have hδ2 : δ ≤ ⟪x 6 - x 5, x 6 - x 5⟫ / (2 * (-⟪x 6 - x 4, x 6 - x 5⟫)) := min_le_right _ _
    have hδ2' : δ * (2 * (-⟪x 6 - x 4, x 6 - x 5⟫)) ≤ ⟪x 6 - x 5, x 6 - x 5⟫ :=
      (le_div_iff₀ (mul_pos (by norm_num) (neg_pos.mpr ha))).mp hδ2
    have hc : ⟪x 6 - x 5, x 6 - x 4⟫ = ⟪x 6 - x 4, x 6 - x 5⟫ := real_inner_comm _ _
    rw [inner_add_right, real_inner_smul_right, hc]
    nlinarith
  have hDneg : -det3 N.E₁ N.E₂ N.E₃ ≠ 0 := neg_ne_zero.mpr N.hD
  set p : ZMod 5 → ℝ³ := ![x 4, x 6, x 5, x 0, x 2]
  have hp0 : p 0 = x 4 := rfl
  have hp1 : p 1 = x 6 := rfl
  have hp2 : p 2 = x 5 := rfl
  have hp3 : p 3 = x 0 := rfl
  have hp4 : p 4 = x 2 := rfl
  have hpV : ∀ i, p i ∈ univ.image x := fun i => by
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      exact mem_image_of_mem x (mem_univ _)
  have hdet_pos := fun σ hσD =>
    corner34_35_pent_dets N hb0 ha0' hb2' h504' h245' h502' h652' h021' σ hσD
  rcases lt_or_gt_of_ne hDneg with hDn | hDp
  · set u : ℝ³ := (-1 : ℝ) • u₀
    set v : ℝ³ := (-1 : ℝ) • v₀
    have hu : u ≠ 0 := smul_ne_zero (by norm_num) hu₀
    have hσD : 0 < (-1 : ℝ) * (-det3 N.E₁ N.E₂ N.E₃) := by linarith
    obtain ⟨hcyc0, h1_0, h3_2, h3_3, h3_4⟩ := hdet_pos (-1) hσD
    refine isRupert_of_tilted_unimodal' (univ.image x) u v hu (by norm_num) p hpV
      (fun i j h1 h2 => Or.inl (hcyc0 i j h1 h2)) ?_
      (fun z => z 4 < z 0 ∧ z 3 < z 0 ∧ z 0 < z 1 ∧ z 1 < z 2) isOpen_pentNeg
      (fun z c hc ⟨a1, a2, a3, a4⟩ => ⟨mul_lt_mul_of_pos_left a1 hc,
        mul_lt_mul_of_pos_left a2 hc, mul_lt_mul_of_pos_left a3 hc,
        mul_lt_mul_of_pos_left a4 hc⟩) ?_
      (fun z hz ⟨a1, a2, a3, a4⟩ => isCyclicUnimodal_pentNeg hz a1 a2 a3 a4)
    · intro y hy hyx i
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hyx 3 rfl)
      · exact Or.inl (h1_0 i)
      · exact False.elim (hyx 4 rfl)
      · rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
          (try simp only [show (0 + 1 : ZMod 5) = 1 from rfl, show (1 + 1 : ZMod 5) = 2 from rfl])
        · refine Or.inr ⟨?_, ?_⟩
          · have e : x 3 - x 4 = (x 6 - x 4) + u₀ := by dsimp only [u₀]; abel
            rw [hp1, hp0, e]
            simp only [u, u₀, det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
              smul_eq_mul]; ring
          · have e2 : det3 (x 6 - x 4) (x 3 - x 4) v =
                det3 (x 6 - x 4) (x 5 - x 4) u := by
              simp only [u, v, v₀, u₀, det3_expand, PiLp.add_apply, PiLp.sub_apply,
                PiLp.smul_apply, smul_eq_mul]; ring
            rw [hp1, hp0, e2]
            exact hcyc0 0 2 (by decide) (by decide)
        · refine Or.inr ⟨?_, ?_⟩
          · rw [hp2, hp1]
            simp only [u, u₀, det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          · have e2 : det3 (x 5 - x 6) (x 3 - x 6) v =
                δ * det3 (x 6 - x 4) (x 5 - x 4) u := by
              simp only [u, v, v₀, u₀, det3_expand, PiLp.add_apply, PiLp.sub_apply,
                PiLp.smul_apply, smul_eq_mul]; ring
            rw [hp2, hp1, e2]
            exact mul_pos hδ (hcyc0 0 2 (by decide) (by decide))
        · exact Or.inl h3_2
        · exact Or.inl h3_3
        · exact Or.inl h3_4
      · exact False.elim (hyx 0 rfl)
      · exact False.elim (hyx 2 rfl)
      · exact False.elim (hyx 1 rfl)
    · have h0u : ⟪p 0, u⟫ = ⟪p 1, u⟫ := by
        rw [hp0, hp1]
        have : ⟪x 4, u⟫ - ⟪x 6, u⟫ = -⟪x 4 - x 6, u₀⟫ := by
          simp only [u, inner_sub_left, real_inner_smul_right]; ring
        linarith
      have h1u : ⟪p 1, u⟫ = ⟪p 2, u⟫ := by
        rw [hp1, hp2]
        have : ⟪x 6, u⟫ - ⟪x 5, u⟫ = ⟪x 5 - x 6, u₀⟫ := by
          simp only [u, inner_sub_left, real_inner_smul_right]; ring
        linarith
      have h40 : ⟪p 4, u⟫ < ⟪p 0, u⟫ := by
        rw [hp4, hp0]
        have : ⟪x 2, u⟫ - ⟪x 4, u⟫ = ⟪x 4 - x 6, u₀⟫ - ⟪x 2 - x 6, u₀⟫ := by
          simp only [u, inner_sub_left, real_inner_smul_right]; ring
        have hpos : 0 < N.h2 * ⟪u₀, u₀⟫ := mul_pos N.hh2 hu₀_pos
        linarith
      have h30 : ⟪p 3, u⟫ < ⟪p 0, u⟫ := by
        rw [hp3, hp0]
        have : ⟪x 0, u⟫ - ⟪x 4, u⟫ = ⟪x 4 - x 6, u₀⟫ - ⟪x 0 - x 6, u₀⟫ := by
          simp only [u, inner_sub_left, real_inner_smul_right]; ring
        have hpos : 0 < N.h0 * ⟪u₀, u₀⟫ := mul_pos N.hh0 hu₀_pos
        linarith
      have h0v : ⟪p 0, v⟫ < ⟪p 1, v⟫ := by
        rw [hp0, hp1]
        have : ⟪x 4, v⟫ - ⟪x 6, v⟫ = ⟪x 6 - x 4, v₀⟫ := by
          simp only [v, inner_sub_left, real_inner_smul_right]; ring
        linarith
      have h1v : ⟪p 1, v⟫ < ⟪p 2, v⟫ := by
        rw [hp1, hp2]
        have : ⟪x 6, v⟫ - ⟪x 5, v⟫ = -⟪x 6 - x 5, v₀⟫ := by
          simp only [v, inner_sub_left, real_inner_smul_right]; ring
        linarith
      exact (eventually_lt_tilt h40).and ((eventually_lt_tilt h30).and
        ((eventually_lt_tilt_eq h0u h0v).and (eventually_lt_tilt_eq h1u h1v)))
  · set u : ℝ³ := u₀
    set v : ℝ³ := v₀
    have hu : u ≠ 0 := hu₀
    have hσD : 0 < (1 : ℝ) * (-det3 N.E₁ N.E₂ N.E₃) := by linarith
    obtain ⟨hcyc0, h1_0, h3_2, h3_3, h3_4⟩ := hdet_pos 1 hσD
    simp only [one_smul] at hcyc0 h1_0 h3_2 h3_3 h3_4
    refine isRupert_of_tilted_unimodal' (univ.image x) u v hu (by norm_num) p hpV
      (fun i j h1 h2 => Or.inl (hcyc0 i j h1 h2)) ?_
      (fun z => z 2 < z 1 ∧ z 1 < z 0 ∧ z 0 < z 4 ∧ z 0 < z 3) isOpen_pentPos
      (fun z c hc ⟨a1, a2, a3, a4⟩ => ⟨mul_lt_mul_of_pos_left a1 hc,
        mul_lt_mul_of_pos_left a2 hc, mul_lt_mul_of_pos_left a3 hc,
        mul_lt_mul_of_pos_left a4 hc⟩) ?_
      (fun z hz ⟨a1, a2, a3, a4⟩ => isCyclicUnimodal_pentPos hz a1 a2 a3 a4)
    · intro y hy hyx i
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      rcases fin7_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hyx 3 rfl)
      · exact Or.inl (h1_0 i)
      · exact False.elim (hyx 4 rfl)
      · rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
          (try simp only [show (0 + 1 : ZMod 5) = 1 from rfl, show (1 + 1 : ZMod 5) = 2 from rfl])
        · refine Or.inr ⟨?_, ?_⟩
          · have e : x 3 - x 4 = (x 6 - x 4) + u₀ := by dsimp only [u₀]; abel
            rw [hp1, hp0, e]
            simp only [u, u₀, det3_expand, PiLp.add_apply, PiLp.sub_apply]; ring
          · have e2 : det3 (x 6 - x 4) (x 3 - x 4) v =
                det3 (x 6 - x 4) (x 5 - x 4) u := by
              simp only [u, v, v₀, u₀, det3_expand, PiLp.add_apply, PiLp.sub_apply,
                PiLp.smul_apply, smul_eq_mul]; ring
            rw [hp1, hp0, e2]
            exact hcyc0 0 2 (by decide) (by decide)
        · refine Or.inr ⟨?_, ?_⟩
          · rw [hp2, hp1]
            simp only [u, u₀, det3_expand, PiLp.sub_apply]; ring
          · have e2 : det3 (x 5 - x 6) (x 3 - x 6) v =
                δ * det3 (x 6 - x 4) (x 5 - x 4) u := by
              simp only [u, v, v₀, u₀, det3_expand, PiLp.add_apply, PiLp.sub_apply,
                PiLp.smul_apply, smul_eq_mul]; ring
            rw [hp2, hp1, e2]
            exact mul_pos hδ (hcyc0 0 2 (by decide) (by decide))
        · exact Or.inl h3_2
        · exact Or.inl h3_3
        · exact Or.inl h3_4
      · exact False.elim (hyx 0 rfl)
      · exact False.elim (hyx 2 rfl)
      · exact False.elim (hyx 1 rfl)
    · have h2u : ⟪p 2, u⟫ = ⟪p 1, u⟫ := by
        rw [hp2, hp1]
        have : ⟪x 5, u⟫ - ⟪x 6, u⟫ = ⟪x 5 - x 6, u₀⟫ := by
          simp only [u, inner_sub_left]
        linarith
      have h1u : ⟪p 1, u⟫ = ⟪p 0, u⟫ := by
        rw [hp1, hp0]
        have : ⟪x 6, u⟫ - ⟪x 4, u⟫ = -⟪x 4 - x 6, u₀⟫ := by
          simp only [u, inner_sub_left]; ring
        linarith
      have h04 : ⟪p 0, u⟫ < ⟪p 4, u⟫ := by
        rw [hp0, hp4]
        have : ⟪x 2, u⟫ - ⟪x 4, u⟫ = ⟪x 2 - x 6, u₀⟫ - ⟪x 4 - x 6, u₀⟫ := by
          simp only [u, inner_sub_left]; ring
        have hpos : 0 < N.h2 * ⟪u₀, u₀⟫ := mul_pos N.hh2 hu₀_pos
        linarith
      have h03 : ⟪p 0, u⟫ < ⟪p 3, u⟫ := by
        rw [hp0, hp3]
        have : ⟪x 0, u⟫ - ⟪x 4, u⟫ = ⟪x 0 - x 6, u₀⟫ - ⟪x 4 - x 6, u₀⟫ := by
          simp only [u, inner_sub_left]; ring
        have hpos : 0 < N.h0 * ⟪u₀, u₀⟫ := mul_pos N.hh0 hu₀_pos
        linarith only [this, h06, h46, hpos]
      have h2v : ⟪p 2, v⟫ < ⟪p 1, v⟫ := by
        rw [hp2, hp1]
        have : ⟪x 5, v⟫ - ⟪x 6, v⟫ = -⟪x 6 - x 5, v₀⟫ := by
          simp only [v, inner_sub_left]; ring
        linarith only [this, hv5]
      have h1v : ⟪p 1, v⟫ < ⟪p 0, v⟫ := by
        rw [hp1, hp0]
        have : ⟪x 6, v⟫ - ⟪x 4, v⟫ = ⟪x 6 - x 4, v₀⟫ := by
          simp only [v, inner_sub_left]
        linarith only [this, hv4]
      exact (eventually_lt_tilt_eq h2u h2v).and ((eventually_lt_tilt_eq h1u h1v).and
        ((eventually_lt_tilt h04).and (eventually_lt_tilt h03)))

/-- `isRupert_of_corner34_35_pent` under `¬ Z29` and `OB6` (in `K1a`, `0 < N.b0`). -/
theorem isRupert_of_corner34_35_pent_OB6 {x : Fin 7 → ℝ³} (N : NF29 x) (hb0 : 0 < N.b0)
    (hZ : ¬ Z29 x) (hOB : OB6 x)
    (h34 : ⟪x 3 - x 6, x 4 - x 6⟫ = 0) (h35 : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (ha0' : N.a0 + N.h0 * N.s < 0) (hb2' : N.b2 + N.h2 * N.t < 0)
    (h504' : N.a0 + N.b0 + N.h0 * (N.s + N.t) < 1)
    (h245' : N.a2 + N.b2 + N.h2 * (N.s + N.t) < 1)
    (h502' : 0 < (N.a0 + N.h0 * N.s) * (N.b2 + N.h2 * N.t - 1) -
      (N.a2 + N.h2 * N.s) * (N.b0 + N.h0 * N.t - 1))
    (h652' : 0 < N.s * (1 - N.b2) + N.a2 * (N.t - 1) - N.h2 * N.s)
    (h021' : 0 < (N.a0 + N.h0 * N.s) * (N.b2 + N.h2 * N.t) -
      (N.a2 + N.h2 * N.s) * (N.b0 + N.h0 * N.t)) :
    IsRupert (univ.image x) :=
  isRupert_of_corner34_35_pent N hb0 h34 h35
    (lt_of_le_of_ne hOB.2.2 (fun hz => hZ ⟨h34, h35, hz⟩))
    ha0' hb2' h504' h245' h502' h652' h021'

end Minimality.H29

#print axioms Minimality.H29.isRupert_of_corner34_35_pent
#print axioms Minimality.H29.isRupert_of_corner34_35_pent_OB6
