module

public import MinimalityExtra.CubeViews
public import MinimalityExtra.TruncatedPrism
public import Minimality.Type08Rd

/-!
# Solids of the type of the cube with four parallel edges

If four faces of a combinatorial cube are parallel to a line, it is locally Rupert (`Cube.prism`). Let `e` be the direction
of the line, so the solid is a prism with two ends, which may be tilted.

* If an end is perpendicular to `e`, see `MinimalityExtra.isLocallyRupert_truncatedPrism` (`Cube.right_prism`).
* Otherwise tilt the view `e` such that two neighboring sides become visible. The rim has one peak, unless a lowest corner of
  the upper end or a highest corner of the lower end is at the wrong place (`Upright.near`). One of the four choices works,
  unless the two ends have level edges at the same side `c 0`, and the solid gets longer from there to the opposite side.
* In this case there is a view that shows one face or two faces, or one that shows three faces close to `e`
  (`Upright.wedge`).
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

namespace Minimality.CubeType

/-! ### Algebra -/

theorem cross_expand (x y : ℝ³) (z : ℝ³) : ⟪cross x y, z⟫ = det3 x y z := rfl

/-- The coordinates in an orthogonal frame. -/
theorem parseval {e c p : ℝ³} (he : e ≠ 0) (hc : c ≠ 0) (hp : p ≠ 0) (h1 : ⟪e, c⟫ = 0) (h2 : ⟪e, p⟫ = 0)
    (h3 : ⟪c, p⟫ = 0) (x y : ℝ³) :
    ⟪x, y⟫ = ⟪x, e⟫ * ⟪y, e⟫ / ⟪e, e⟫ + ⟪x, c⟫ * ⟪y, c⟫ / ⟪c, c⟫ + ⟪x, p⟫ * ⟪y, p⟫ / ⟪p, p⟫ := by
  have e0 := (real_inner_self_pos.2 he).ne'
  have c0 := (real_inner_self_pos.2 hc).ne'
  have p0 := (real_inner_self_pos.2 hp).ne'
  have g : det3 e c p * det3 e c p = ⟪e, e⟫ * ⟪c, c⟫ * ⟪p, p⟫ := by
    have : det3 e c p * det3 e c p = ⟪e, e⟫ * ⟪c, c⟫ * ⟪p, p⟫ + 2 * ⟪e, c⟫ * ⟪c, p⟫ * ⟪e, p⟫ -
        ⟪e, e⟫ * ⟪c, p⟫ * ⟪c, p⟫ - ⟪c, c⟫ * ⟪e, p⟫ * ⟪e, p⟫ - ⟪p, p⟫ * ⟪e, c⟫ * ⟪e, c⟫ := by
      simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
    rw [this, h1, h2, h3]; ring
  have D : det3 e c p ≠ 0 := by
    intro h; rw [h, zero_mul] at g
    exact mul_ne_zero (mul_ne_zero e0 c0) p0 g.symm
  let z := y - ((⟪y, e⟫ / ⟪e, e⟫) • e + (⟪y, c⟫ / ⟪c, c⟫) • c + (⟪y, p⟫ / ⟪p, p⟫) • p)
  have z1 : ⟪e, z⟫ = 0 := by
    simp only [z, inner_sub_right, inner_add_right, real_inner_smul_right, h1, h2]
    rw [real_inner_comm]; field_simp; ring
  have z2 : ⟪c, z⟫ = 0 := by
    simp only [z, inner_sub_right, inner_add_right, real_inner_smul_right, h3, real_inner_comm e c, h1]
    rw [real_inner_comm]; field_simp; ring
  have z3 : ⟪p, z⟫ = 0 := by
    simp only [z, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_comm e p, real_inner_comm c p, h2, h3]
    rw [real_inner_comm]; field_simp; ring
  have z0 : z = 0 := by
    have := cramer e c p z
    rw [z1, z2, z3] at this
    simpa [D] using this
  have hy : y = (⟪y, e⟫ / ⟪e, e⟫) • e + (⟪y, c⟫ / ⟪c, c⟫) • c + (⟪y, p⟫ / ⟪p, p⟫) • p := sub_eq_zero.1 z0
  conv_lhs => rw [hy]
  simp only [inner_add_right, real_inner_smul_right]
  ring

/-- Small `ε`: Positive numbers stay positive, and a linear function that is not zero has no zero. -/
theorem exists_eps {p₁ p₂ p₃ : ℝ} (g₁ g₂ g₃ : ℝ) {A B : ℝ} (h1 : 0 < p₁) (h2 : 0 < p₂) (h3 : 0 < p₃)
    (h : A ≠ 0 ∨ B ≠ 0) : ∃ ε : ℝ, 0 < ε ∧ 0 < p₁ + ε * g₁ ∧ 0 < p₂ + ε * g₂ ∧ 0 < p₃ + ε * g₃ ∧ A + ε * B ≠ 0 := by
  have pos : ∀ {p : ℝ} (g : ℝ), 0 < p → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < p + ε * g := by
    intro p g hp
    have : ContinuousAt (fun ε : ℝ => p + ε * g) 0 := by fun_prop
    exact (this.eventually (lt_mem_nhds (by simpa using hp))).filter_mono nhdsWithin_le_nhds
  have hAB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), A + ε * B ≠ 0 := by
    by_cases hA : A = 0
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [hA, zero_add]
      exact mul_ne_zero (ne_of_gt hε) (h.resolve_left (fun x => x hA))
    · have : ContinuousAt (fun ε : ℝ => A + ε * B) 0 := by fun_prop
      exact (this.eventually_ne (by simpa using hA)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, h0, a, b, c, d⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and ((pos g₁ h1).and
    ((pos g₂ h2).and ((pos g₃ h3).and hAB)))).exists
  exact ⟨ε, h0, a, b, c, d⟩

/-- If `b` and `c` are perpendicular to `e`, their product is parallel to `e`. -/
theorem cross_of_perp {b c e : ℝ³} (h1 : ⟪b, e⟫ = 0) (h2 : ⟪c, e⟫ = 0) :
    ⟪e, e⟫ • cross b c = det3 b c e • e := by
  have hn : ∀ x : ℝ³, ⟪x, e⟫ = x 0 * e 0 + x 1 * e 1 + x 2 * e 2 := fun x => by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  have : ⟪e, e⟫ • cross b c = det3 b c e • e + ⟪c, e⟫ • cross b e - ⟪b, e⟫ • cross c e := by
    rw [hn, hn, hn]
    ext i
    fin_cases i <;>
    · simp [det3_expand, cross]; ring
  rw [this, h1, h2]; simp

theorem cross_self_left {x y : ℝ³} (h : cross x y = 0) (z : ℝ³) : ⟪x, x⟫ * ⟪y, z⟫ = ⟪x, y⟫ * ⟪x, z⟫ := by
  have e : ⟪x, x⟫ * ⟪y, z⟫ = ⟪x, y⟫ * ⟪x, z⟫ + ⟪cross x y, cross x z⟫ := by
    simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [e, h, inner_zero_left, add_zero]

namespace Cube
variable {V : Finset ℝ³} {v : Fin 2 → Fin 2 → Fin 2 → ℝ³} {a b c : Fin 2 → ℝ³}

theorem ne0 (C : Cube V v a b c) : (∀ i, a i ≠ 0) ∧ (∀ j, b j ≠ 0) ∧ ∀ k, c k ≠ 0 := by
  refine ⟨fun i h => C.det_ne i 0 0 ?_, fun i h => C.det_ne 0 i 0 ?_, fun i h => C.det_ne 0 0 i ?_⟩ <;>
    rw [h] <;> simp [det3_expand]

/-- The edges between the faces `b` and `c` are parallel to `e`, if these faces are. -/
theorem side (C : Cube V v a b c) {e : ℝ³} (he : e ≠ 0) (hb : ∀ j, ⟪b j, e⟫ = 0) (hc : ∀ k, ⟪c k, e⟫ = 0) (j k : Fin 2) :
    ∃ l : ℝ, v 0 j k - v 1 j k = l • e := by
  obtain ⟨l, hl⟩ := C.edge j k
  have n := (real_inner_self_pos.2 he).ne'
  refine ⟨-(l * (det3 (b j) (c k) e / ⟪e, e⟫)), ?_⟩
  have h2 : cross (b j) (c k) = (det3 (b j) (c k) e / ⟪e, e⟫) • e := by
    rw [div_eq_inv_mul, mul_smul, ← cross_of_perp (hb j) (hc k), smul_smul, inv_mul_cancel₀ n, one_smul]
  rw [← neg_sub, hl, neg_smul, mul_smul, ← h2]

set_option maxHeartbeats 600000 in
/-- **The solids without unimodal views**: prisms with one perpendicular end `a 0`. -/
theorem right_prism (C : Cube V v a b c) {e : ℝ³} (he : e ≠ 0) (hb : ∀ j, ⟪b j, e⟫ = 0) (hc : ∀ k, ⟪c k, e⟫ = 0)
    (ha : cross (a 0) e = 0) : IsLocallyRupert V := by
  classical
  have pos : ∀ {v : Fin 2 → Fin 2 → Fin 2 → ℝ³} {b c : Fin 2 → ℝ³} (_ : Cube V v a b c), (∀ j, ⟪b j, e⟫ = 0) →
      (∀ k, ⟪c k, e⟫ = 0) → 0 < det3 (a 0) (b 0) (c 0) → IsLocallyRupert V := by
    intro v b c C hb hc hd
    set A := a 0 with hA
    have hA0 : A ≠ 0 := C.ne0.1 0
    have eA : ∀ x, ⟪x, e⟫ = 0 → ⟪x, A⟫ = 0 := by
      intro x hx
      have := cross_self_left ha x
      rw [show ⟪e, x⟫ = 0 by rw [real_inner_comm]; exact hx] at this
      have h1 : ⟪A, e⟫ ≠ 0 := by
        intro h0
        have h2 := cross_self_left ha e
        rw [h0, zero_mul] at h2
        exact mul_ne_zero (real_inner_self_pos.2 hA0).ne' (real_inner_self_pos.2 he).ne' h2
      rw [mul_zero] at this
      rw [real_inner_comm]
      exact (mul_eq_zero.1 this.symm).resolve_left h1
    have hbA := fun j => eA _ (hb j)
    have hcA := fun k => eA _ (hc k)
    -- the frame
    set N := (-(‖A‖)⁻¹) • A with hN
    set S := (‖b 0‖)⁻¹ • b 0 with hS
    have nA : 0 < ‖A‖ := norm_pos_iff.2 hA0
    have nb : 0 < ‖b 0‖ := norm_pos_iff.2 (C.ne0.2.1 0)
    have SS : ⟪S, S⟫ = 1 := by
      rw [hS, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
    have NN : ⟪N, N⟫ = 1 := by
      rw [hN, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
    have SN : ⟪S, N⟫ = 0 := by rw [hS, hN, real_inner_smul_left, real_inner_smul_right, hbA]; ring
    have hF : Minimality.IsFrame S (cross S N) N := by
      refine ⟨SS, ?_, NN, ?_, SN, ?_⟩
      · have : ⟪cross S N, cross S N⟫ = ⟪S, S⟫ * ⟪N, N⟫ - ⟪S, N⟫ * ⟪S, N⟫ := by
          simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        rw [this, SS, NN, SN]; ring
      · rw [inner_cross, det3_self_left]
      · rw [cross_expand, det3_self_right]
    refine Minimality.isLocallyRupert_of_frame_image V (v := v 0 0 0) hF ?_
    -- the polygon
    let q : ZMod 4 → ℝ³ := ![v 0 0 1, v 0 0 0, v 0 1 0, v 0 1 1]
    let q' : ZMod 4 → ℝ³ := ![v 1 0 1, v 1 0 0, v 1 1 0, v 1 1 1]
    let P : ZMod 4 → ℝ² := fun j => !₂[⟪q j - v 0 0 0, S⟫, ⟪q j - v 0 0 0, cross S N⟫]
    have cs : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    have crossP : ∀ i j, cross2 (P (i + 1) - P i) (P j - P i) = (‖A‖)⁻¹ * det3 (q (i + 1) - q i) (q j - q i) A := by
      intro i j
      have e1 : ∀ x y : ℝ³, ⟪x, S⟫ * ⟪y, cross S N⟫ - ⟪x, cross S N⟫ * ⟪y, S⟫ =
          -(det3 x y N * ⟪S, S⟫) + ⟪S, N⟫ * det3 x y S := by
        intro x y
        simp only [det3_expand, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      have e2 := e1 (q (i + 1) - q i) (q j - q i)
      have e3 : det3 (q (i + 1) - q i) (q j - q i) N = -(‖A‖)⁻¹ * det3 (q (i + 1) - q i) (q j - q i) A := by
        rw [hN]; exact real_inner_smul_right _ _ _
      rw [SS, SN, e3] at e2
      have e4 : ∀ i j, (P j - P i) 0 = ⟪q j - q i, S⟫ ∧ (P j - P i) 1 = ⟪q j - q i, cross S N⟫ := by
        intro i j
        constructor <;> simp [P, inner_sub_left]
      rw [cross2, (e4 _ _).1, (e4 _ _).2, (e4 _ _).1, (e4 _ _).2, e2]; ring
    have side : ∀ {G x y z : ℝ³}, Step V A G x y → ⟪G, A⟫ = 0 → ⟪G, z - x⟫ < 0 → 0 < det3 (y - x) (z - x) A := by
      intro G x y z s h0 h1
      obtain ⟨l, hl, e⟩ := s.dir
      have : det3 (l • cross A G) (z - x) A = l * det3 (cross A G) (z - x) A := by
        simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e, this, det3_cross_left, h0, mul_zero, zero_sub]
      exact mul_pos hl (neg_pos.2 (mul_neg_of_neg_of_pos h1 (real_inner_self_pos.2 hA0)))
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have s0 : Step V A (b 0) (v 0 0 1) (v 0 0 0) := C.stepC 0 0 h01.symm hd
    have s1 : Step V A (c 0) (v 0 0 0) (v 0 1 0) := (C.stepB 0 0 h01.symm (det_r hd)).symm
    have s2 : Step V A (b 1) (v 0 1 0) (v 0 1 1) := C.stepC 0 1 h01 (C.det_two_bc h01 h01 hd)
    have s3 : Step V A (c 1) (v 0 1 1) (v 0 0 1) := (C.stepB 1 0 h01 (det_r (C.det_two_bc h01 h01 hd))).symm
    have hP : IsCcwPolygon P := by
      refine ⟨by norm_num, fun i j h1 h2 => ?_⟩
      rw [crossP]
      refine mul_pos (inv_pos.2 nA) ?_
      have t0 := side s0 (hbA 0) (C.b1 0 0 1 1 0 0 h01.symm)
      have t0' := side s0 (hbA 0) (C.b1 0 0 1 1 0 1 h01.symm)
      have t1 := side s1 (hcA 0) (C.c1 0 0 0 1 0 0 h01.symm)
      have t1' := side s1 (hcA 0) (C.c1 0 0 0 1 0 1 h01.symm)
      have t2 := side s2 (hbA 1) (C.b1 0 1 0 0 0 1 h01)
      have t2' := side s2 (hbA 1) (C.b1 0 1 0 0 0 0 h01)
      have t3 := side s3 (hcA 1) (C.c1 0 1 1 0 0 0 h01)
      have t3' := side s3 (hcA 1) (C.c1 0 1 1 0 0 1 h01)
      rcases cs i with rfl | rfl | rfl | rfl <;> rcases cs j with rfl | rfl | rfl | rfl
      exacts [absurd rfl h1, absurd (by decide) h2, t0, t0', t1, absurd rfl h1, absurd (by decide) h2, t1',
        t2, t2', absurd rfl h1, absurd (by decide) h2, absurd (by decide) h2, t3, t3', absurd rfl h1]
    have hh : ∀ j, 0 < ⟪q' j - v 0 0 0, N⟫ := by
      have : ∀ j k, 0 < ⟪v 1 j k - v 0 0 0, N⟫ := by
        intro j k
        have := C.a1 0 1 0 0 j k h01.symm
        rw [hN, real_inner_smul_right, real_inner_comm]
        exact mul_pos_of_neg_of_neg (neg_neg_of_pos (inv_pos.2 nA)) this
      intro j; rcases cs j with rfl | rfl | rfl | rfl <;> exact this _ _
    have L := MinimalityExtra.isLocallyRupert_truncatedPrism P hP (fun j => ⟪q' j - v 0 0 0, N⟫) hh
    have top : ∀ j k, ⟪v 0 j k - v 0 0 0, N⟫ = 0 := by
      intro j k
      rw [hN, real_inner_smul_right, real_inner_comm, C.a0, mul_zero]
    have ver : ∀ j k (n : ℝ³), ⟪n, e⟫ = 0 → ⟪v 1 j k - v 0 0 0, n⟫ = ⟪v 0 j k - v 0 0 0, n⟫ := by
      intro j k n hn
      obtain ⟨l, hl⟩ := C.side he hb hc j k
      have : ⟪v 0 j k - v 1 j k, n⟫ = 0 := by rw [hl, real_inner_smul_left, real_inner_comm, hn, mul_zero]
      have e : v 0 j k - v 0 0 0 = (v 0 j k - v 1 j k) + (v 1 j k - v 0 0 0) := by abel
      rw [e, inner_add_left, this, zero_add]
    have Se : ⟪S, e⟫ = 0 := by rw [hS, real_inner_smul_left, hb, mul_zero]
    have Te : ⟪cross S N, e⟫ = 0 := by
      have : cross S N = (-(‖A‖)⁻¹ * (‖b 0‖)⁻¹) • cross (b 0) A := by
        rw [hS, hN]; ext i; fin_cases i <;> simp [cross] <;> ring
      rw [this, real_inner_smul_left, cross_expand, ← det3_rot, det3, ha, inner_zero_left, mul_zero]
    convert L using 1
    ext z
    simp only [MinimalityExtra.truncatedPrism, mem_image, mem_union, mem_univ, true_and, Minimality.orthoFrameMat_apply]
    have E0 : ∀ i : ZMod 4, ∃ j k, q i = v 0 j k ∧ q' i = v 1 j k := by
      intro i; rcases cs i with rfl | rfl | rfl | rfl
      exacts [⟨0, 1, rfl, rfl⟩, ⟨0, 0, rfl, rfl⟩, ⟨1, 0, rfl, rfl⟩, ⟨1, 1, rfl, rfl⟩]
    have E1 : ∀ j k : Fin 2, ∃ i : ZMod 4, q i = v 0 j k ∧ q' i = v 1 j k := by
      intro j k
      fin_cases j <;> fin_cases k
      exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩, ⟨2, rfl, rfl⟩, ⟨3, rfl, rfl⟩]
    have T0 : ∀ i j k, q i = v 0 j k → liftPt (P i) 0 = Minimality.pt ⟪v 0 j k - v 0 0 0, S⟫ ⟪v 0 j k - v 0 0 0, cross S N⟫
        ⟪v 0 j k - v 0 0 0, N⟫ := by
      intro i j k h
      rw [top, ← h]; ext t; fin_cases t <;> simp [liftPt, P, Minimality.pt]
    have T1 : ∀ i j k, q i = v 0 j k → q' i = v 1 j k → liftPt (P i) ⟪q' i - v 0 0 0, N⟫ =
        Minimality.pt ⟪v 1 j k - v 0 0 0, S⟫ ⟪v 1 j k - v 0 0 0, cross S N⟫ ⟪v 1 j k - v 0 0 0, N⟫ := by
      intro i j k h h'
      rw [ver j k _ Se, ver j k _ Te, ← h, ← h']; ext t; fin_cases t <;> simp [liftPt, P, Minimality.pt]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, j, k, rfl⟩ := (C.mem x).1 hx
      obtain ⟨t, h1, h2⟩ := E1 j k
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact Or.inl ⟨t, T0 t j k h1⟩
      · exact Or.inr ⟨t, T1 t j k h1 h2⟩
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> obtain ⟨j, k, h1, h2⟩ := E0 t
      · exact ⟨_, C.mem_v 0 j k, (T0 t j k h1).symm⟩
      · exact ⟨_, C.mem_v 1 j k, (T1 t j k h1 h2).symm⟩
  rcases (C.det_ne 0 0 0).lt_or_gt with hd | hd
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    have := C.rot.det_flip' (i := 0) (i' := 1) h01 (j := 0) (k := 0) (by rwa [det3_rot])
    rw [det3_rot] at this
    exact pos C.flipB (fun j => hb _) hc this
  · exact pos C hb hc hd

end Cube

theorem eq_zero_of_perp {b c e z : ℝ³} (h : det3 b c e ≠ 0) (h1 : ⟪b, z⟫ = 0) (h2 : ⟪c, z⟫ = 0) (h3 : ⟪e, z⟫ = 0) :
    z = 0 := by
  have := cramer b c e z
  rw [h1, h2, h3] at this
  simpa [h] using this

theorem cross_eq_zero_of_sq {x y : ℝ³} (h : ⟪x, x⟫ * ⟪y, y⟫ = ⟪x, y⟫ * ⟪x, y⟫) : cross x y = 0 := by
  have : ⟪cross x y, cross x y⟫ = ⟪x, x⟫ * ⟪y, y⟫ - ⟪x, y⟫ * ⟪x, y⟫ := by
    simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [h, sub_self] at this
  exact inner_self_eq_zero.1 this

namespace Cube
variable {V : Finset ℝ³} {v : Fin 2 → Fin 2 → Fin 2 → ℝ³} {a b c : Fin 2 → ℝ³} {e d : ℝ³}

/-- A prism whose faces `b` and `c` are parallel to `e`. The end `a 0` is above. -/
structure Upright (V : Finset ℝ³) (v : Fin 2 → Fin 2 → Fin 2 → ℝ³) (a b c : Fin 2 → ℝ³) (e : ℝ³) : Prop
    extends Cube V v a b c where
  b_e : ∀ j, ⟪b j, e⟫ = 0
  c_e : ∀ k, ⟪c k, e⟫ = 0
  up : 0 < ⟪a 0, e⟫

namespace Upright

theorem ne (C : Upright V v a b c e) : e ≠ 0 := by
  rintro rfl; have := C.up; simp at this

theorem height (C : Upright V v a b c e) (j k : Fin 2) : ⟪v 1 j k, e⟫ < ⟪v 0 j k, e⟫ := by
  obtain ⟨l, hl⟩ := C.side C.ne C.b_e C.c_e j k
  have h1 := C.a1 0 1 j k j k (by decide)
  rw [← neg_sub, hl, inner_neg_right, real_inner_smul_right] at h1
  have h2 : 0 < l := by
    by_contra h; push Not at h
    linarith [mul_nonneg (neg_nonneg.2 h) C.up.le]
  have h3 : ⟪v 0 j k - v 1 j k, e⟫ = l * ⟪e, e⟫ := by rw [hl, real_inner_smul_left]
  rw [inner_sub_left] at h3
  linarith [mul_pos h2 (real_inner_self_pos.2 C.ne)]

theorem down (C : Upright V v a b c e) : ⟪a 1, e⟫ < 0 := by
  obtain ⟨l, hl⟩ := C.side C.ne C.b_e C.c_e 0 0
  have h1 := C.a1 1 0 0 0 0 0 (by decide)
  have h3 : ⟪v 0 0 0 - v 1 0 0, e⟫ = l * ⟪e, e⟫ := by rw [hl, real_inner_smul_left]
  rw [inner_sub_left] at h3
  have h2 : 0 < l := by
    by_contra h; push Not at h
    linarith [mul_nonneg (neg_nonneg.2 h) (real_inner_self_pos.2 C.ne).le, C.height 0 0]
  rw [hl, real_inner_smul_right] at h1
  by_contra h; push Not at h
  linarith [mul_nonneg h2.le h]

theorem swap (C : Upright V v a b c e) : Upright V (fun i j k => v i k j) a c b e := ⟨C.toCube.swap, C.c_e, C.b_e, C.up⟩

theorem flipB (C : Upright V v a b c e) : Upright V (fun i j k => v i (1 - j) k) a (fun j => b (1 - j)) c e :=
  ⟨C.toCube.flipB, fun _ => C.b_e _, C.c_e, C.up⟩

theorem flipC (C : Upright V v a b c e) : Upright V (fun i j k => v i j (1 - k)) a b (fun k => c (1 - k)) e :=
  ⟨C.toCube.flipC, C.b_e, fun _ => C.c_e _, C.up⟩

/-- Views close to `e` that show `a 0`, `b j` and `c k`. The tilt is `d`. -/
theorem near (C : Upright V v a b c e) {j j' k k' : Fin 2} (hj : j ≠ j') (hk : k ≠ k') (h1 : 0 < ⟪b j, d⟫)
    (h2 : ⟪b j', d⟫ < 0) (h3 : 0 < ⟪c k, d⟫) (h4 : ⟪c k', d⟫ < 0)
    (ht : ⟪v 0 j k', e⟫ < ⟪v 0 j' k', e⟫ ∨ ⟪v 0 j' k, e⟫ < ⟪v 0 j' k', e⟫ ∨
      ⟪v 0 j k', e⟫ = ⟪v 0 j' k', e⟫ ∧ ⟪v 0 j k', d⟫ < ⟪v 0 j' k', d⟫)
    (hb : ⟪v 1 j k, e⟫ < ⟪v 1 j k', e⟫ ∨ ⟪v 1 j k, e⟫ < ⟪v 1 j' k, e⟫) : IsLocallyRupert V := by
  classical
  obtain ⟨w, hw, -⟩ := EdgeShadow.exists_generic_view
    ({a 0, -a 1, b j, -b j', c k, -c k', v 0 j' k' - v 0 j k', v 0 j' k' - v 0 j' k, v 1 j k' - v 1 j k,
      v 1 j' k - v 1 j k, v 0 j k' - v 1 j k', v 0 j' k - v 1 j' k} : Finset ℝ³) e d
  have pos : ∀ {x y : ℝ³}, ⟪y, e⟫ < ⟪x, e⟫ ∨ ⟪y, e⟫ = ⟪x, e⟫ ∧ ⟪y, d⟫ < ⟪x, d⟫ →
      0 < ⟪x - y, e⟫ ∨ ⟪x - y, e⟫ = 0 ∧ 0 < ⟪x - y, d⟫ := fun h => by
    simp only [inner_sub_left, sub_pos, sub_eq_zero]
    exact h.imp id (fun h => ⟨h.1.symm, h.2⟩)
  have bw : ∀ {x y : ℝ³}, 0 < ⟪x - y, w⟫ → ⟪y, w⟫ < ⟪x, w⟫ := fun h => by rwa [inner_sub_left, sub_pos] at h
  have ne := fun (x : ℝ³) (h : 0 < ⟪-x, w⟫) => (by rwa [inner_neg_left, neg_pos] at h : ⟪x, w⟫ < 0)
  have a1 := hw (a 0) (by simp) (Or.inl C.up)
  have a2 := ne _ (hw (-a 1) (by simp) (Or.inl (by rw [inner_neg_left]; linarith [C.down])))
  have a3 := hw (b j) (by simp) (Or.inr ⟨C.b_e j, h1⟩)
  have a4 := ne _ (hw (-b j') (by simp) (Or.inr ⟨by rw [inner_neg_left, C.b_e, neg_zero], by rw [inner_neg_left]; linarith⟩))
  have a5 := hw (c k) (by simp) (Or.inr ⟨C.c_e k, h3⟩)
  have a6 := ne _ (hw (-c k') (by simp) (Or.inr ⟨by rw [inner_neg_left, C.c_e, neg_zero], by rw [inner_neg_left]; linarith⟩))
  have s1 := bw (hw (v 0 j k' - v 1 j k') (by simp) (pos (Or.inl (C.height _ _))))
  have s2 := bw (hw (v 0 j' k - v 1 j' k) (by simp) (pos (Or.inl (C.height _ _))))
  have t : ⟪v 0 j k', w⟫ < ⟪v 0 j' k', w⟫ ∨ ⟪v 0 j' k, w⟫ < ⟪v 0 j' k', w⟫ := by
    rcases ht with h | h | h
    · exact Or.inl (bw (hw _ (by simp) (pos (Or.inl h))))
    · exact Or.inr (bw (hw _ (by simp) (pos (Or.inl h))))
    · exact Or.inl (bw (hw _ (by simp) (pos (Or.inr h))))
  have b' : ⟪v 1 j k, w⟫ < ⟪v 1 j k', w⟫ ∨ ⟪v 1 j k, w⟫ < ⟪v 1 j' k, w⟫ := by
    rcases hb with h | h
    · exact Or.inl (bw (hw _ (by simp) (pos (Or.inl h))))
    · exact Or.inr (bw (hw _ (by simp) (pos (Or.inl h))))
  refine C.toCube.three (i := 0) (i' := 1) (by decide) hj hk a1 a2 a3 a4 a5 a6 ?_
  rcases t with t | t <;> rcases b' with b' | b' <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro x1 x2 x3 x4 <;> linarith

/-- The face `c 0` meets both ends in edges perpendicular to `e`, and the solid gets longer from there to `c 1`. -/
theorem wedge (C : Upright V v a b c e) (t0 : ⟪v 0 0 0, e⟫ = ⟪v 0 1 0, e⟫) (b0 : ⟪v 1 0 0, e⟫ = ⟪v 1 1 0, e⟫)
    (t1 : ⟪v 0 0 0, e⟫ < ⟪v 0 0 1, e⟫) (t2 : ⟪v 0 1 0, e⟫ < ⟪v 0 1 1, e⟫)
    (b1 : ⟪v 1 0 1, e⟫ < ⟪v 1 0 0, e⟫) (b2 : ⟪v 1 1 1, e⟫ < ⟪v 1 1 0, e⟫) : IsLocallyRupert V := by
  classical
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have en := C.ne
  have ep := real_inner_self_pos.2 en
  -- the edge of `c 0` on the end `a 0`
  let p := v 0 1 0 - v 0 0 0
  have pe : ⟪e, p⟫ = 0 := by rw [real_inner_comm]; simp only [p, inner_sub_left]; linarith
  have pc : ⟪c 0, p⟫ = 0 := C.c0 _ _ _ _ _
  have pa : ⟪a 0, p⟫ = 0 := C.a0 _ _ _ _ _
  have pb0 : ⟪b 0, p⟫ < 0 := C.b1 _ _ _ _ _ _ h01.symm
  have pb1 : 0 < ⟪b 1, p⟫ := by
    have := C.b1 0 1 0 0 0 0 h01
    rw [← neg_sub, inner_neg_right] at this; simpa [p] using this
  have pn : p ≠ 0 := by intro h; rw [h] at pb1; simp at pb1
  have c0n := C.ne0.2.2 0
  have cp := real_inner_self_pos.2 c0n
  have pp := real_inner_self_pos.2 pn
  have ec : ⟪e, c 0⟫ = 0 := by rw [real_inner_comm]; exact C.c_e 0
  have P := parseval en c0n pn ec pe pc
  -- the edge from there to `c 1`
  let q := v 0 0 1 - v 0 0 0
  have qe : 0 < ⟪q, e⟫ := by simp only [q, inner_sub_left]; linarith
  have qc0 : ⟪c 0, q⟫ < 0 := C.c1 _ _ _ _ _ _ h01.symm
  have qc1 : 0 < ⟪c 1, q⟫ := by
    have := C.c1 0 0 1 0 0 0 h01
    rw [← neg_sub, inner_neg_right] at this; simpa [q] using this
  have qb : ⟪b 0, q⟫ = 0 := C.b0 _ _ _ _ _
  have qa : ⟪a 0, q⟫ = 0 := C.a0 _ _ _ _ _
  -- the ends lean toward `c 0`
  have A0 : 0 < ⟪a 0, c 0⟫ := by
    have := P (a 0) q
    rw [qa, pa, zero_mul, zero_div, add_zero] at this
    have h1 : 0 < ⟪a 0, e⟫ * ⟪q, e⟫ / ⟪e, e⟫ := div_pos (mul_pos C.up qe) ep
    have h2 : ⟪a 0, c 0⟫ * ⟪q, c 0⟫ < 0 := by
      by_contra h; push Not at h
      linarith [div_nonneg h cp.le]
    rw [real_inner_comm (c 0) q] at h2
    exact pos_of_mul_neg_left h2 qc0.le
  have p1 : ⟪a 1, p⟫ = 0 := by
    have h := P (a 1) (v 1 1 0 - v 1 0 0)
    have h1 : ⟪v 1 1 0 - v 1 0 0, e⟫ = 0 := by rw [inner_sub_left]; linarith only [b0]
    have h2 : ⟪v 1 1 0 - v 1 0 0, c 0⟫ = 0 := by rw [real_inner_comm]; exact C.c0 _ _ _ _ _
    rw [h1, h2, C.a0] at h
    have h3 : ⟪v 1 1 0 - v 1 0 0, p⟫ ≠ 0 := by
      intro h3
      have h4 := P (b 1) (v 1 1 0 - v 1 0 0)
      rw [h1, h2, h3] at h4
      have := C.b1 1 1 0 0 1 0 h01
      rw [← neg_sub, inner_neg_right, h4] at this; simp at this
    have h5 : ⟪a 1, p⟫ * ⟪v 1 1 0 - v 1 0 0, p⟫ / ⟪p, p⟫ = 0 := by
      simp only [mul_zero, zero_div, zero_add] at h; exact h.symm
    rw [div_eq_zero_iff, mul_eq_zero] at h5
    exact (h5.resolve_right pp.ne').resolve_right h3
  have A1 : 0 < ⟪a 1, c 0⟫ := by
    have := P (a 1) (v 1 0 1 - v 1 0 0)
    rw [C.a0, p1, zero_mul, zero_div, add_zero] at this
    have h1 : 0 < ⟪a 1, e⟫ * ⟪v 1 0 1 - v 1 0 0, e⟫ / ⟪e, e⟫ :=
      div_pos (mul_pos_of_neg_of_neg C.down (by rw [inner_sub_left]; linarith)) ep
    have h2 : ⟪a 1, c 0⟫ * ⟪v 1 0 1 - v 1 0 0, c 0⟫ < 0 := by
      by_contra h; push Not at h
      linarith [div_nonneg h cp.le]
    rw [real_inner_comm (c 0) (v 1 0 1 - v 1 0 0)] at h2
    exact pos_of_mul_neg_left h2 (C.c1 _ _ _ _ _ _ h01.symm).le
  by_cases hD : det3 (b 0) (b 1) e = 0
  · -- `b 0` and `b 1` are parallel
    have bpar : cross (b 0) (b 1) = 0 := by
      have := cross_of_perp (C.b_e 0) (C.b_e 1)
      rw [hD, zero_smul] at this
      exact (smul_eq_zero.1 this).resolve_left ep.ne'
    have par := cross_self_left bpar
    have b0p := real_inner_self_pos.2 (C.ne0.2.1 0)
    have b01 : ⟪b 0, b 1⟫ < 0 := by
      have := par p
      by_contra h; push Not at h
      linarith only [this, mul_pos b0p pb1, mul_nonneg h (neg_pos.2 pb0).le]
    have b1q : ⟪b 1, q⟫ = 0 := by
      have := par q
      rw [qb, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left b0p.ne'
    -- an acute angle at `c 0`
    have acute : ∀ {v : Fin 2 → Fin 2 → Fin 2 → ℝ³} {b : Fin 2 → ℝ³} (_ : Upright V v a b c e), ⟪b 0, b 1⟫ < 0 →
        ⟪b 0, v 0 1 0 - v 0 0 0⟫ < 0 → ⟪v 0 0 0, e⟫ = ⟪v 0 1 0, e⟫ → ⟪v 1 0 1, e⟫ < ⟪v 1 0 0, e⟫ →
        ⟪b 0, c 0⟫ < 0 → ⟪b 1, v 0 0 1 - v 0 0 0⟫ = 0 → IsLocallyRupert V := by
      intro v b C b01 pb0 t0 b1 hbc b1q
      have pe : ⟪e, v 0 1 0 - v 0 0 0⟫ = 0 := by rw [real_inner_comm, inner_sub_left]; linarith only [t0]
      have pc : ⟪c 0, v 0 1 0 - v 0 0 0⟫ = 0 := C.c0 _ _ _ _ _
      have pn : v 0 1 0 - v 0 0 0 ≠ 0 := by intro h; rw [h] at pb0; simp at pb0
      have qc0 : ⟪c 0, v 0 0 1 - v 0 0 0⟫ < 0 := C.c1 _ _ _ _ _ _ h01.symm
      have qc1 : 0 < ⟪c 1, v 0 0 1 - v 0 0 0⟫ := by
        have := C.c1 0 0 1 0 0 0 h01
        rw [← neg_sub, inner_neg_right] at this; linarith
      have qb : ⟪b 0, v 0 0 1 - v 0 0 0⟫ = 0 := C.b0 _ _ _ _ _
      have pq : 0 < ⟪v 0 1 0 - v 0 0 0, v 0 0 1 - v 0 0 0⟫ := by
        have h := parseval en c0n pn ec pe pc (b 0) (v 0 0 1 - v 0 0 0)
        rw [qb, C.b_e, zero_mul, zero_div, zero_add] at h
        have h1 : 0 < ⟪b 0, c 0⟫ * ⟪v 0 0 1 - v 0 0 0, c 0⟫ / ⟪c 0, c 0⟫ :=
          div_pos (mul_pos_of_neg_of_neg hbc (by rw [real_inner_comm]; exact qc0)) cp
        have h2 : ⟪b 0, v 0 1 0 - v 0 0 0⟫ * ⟪v 0 0 1 - v 0 0 0, v 0 1 0 - v 0 0 0⟫ < 0 := by
          by_contra h; push Not at h
          linarith [div_nonneg h (real_inner_self_pos.2 pn).le]
        rw [real_inner_comm]
        exact pos_of_mul_neg_right h2 pb0.le
      obtain ⟨ε, ε0, x1, x2, -⟩ := exists_eps ⟪c 1, b 0⟫ ⟪v 0 1 0 - v 0 0 0, b 0⟫ 0 qc1 pq one_pos (A := 1) (B := 0)
        (Or.inl one_ne_zero)
      refine C.near (d := (v 0 0 1 - v 0 0 0) + ε • b 0) (j := 0) (j' := 1) (k := 1) (k' := 0) h01 h01.symm
        ?_ ?_ ?_ ?_ (Or.inr (Or.inr ⟨t0, ?_⟩)) (Or.inl b1)
      · rw [inner_add_right, real_inner_smul_right, qb, zero_add]
        exact mul_pos ε0 (real_inner_self_pos.2 (C.ne0.2.1 0))
      · rw [inner_add_right, real_inner_smul_right, b1q, zero_add, real_inner_comm]
        exact mul_neg_of_pos_of_neg ε0 b01
      · rw [inner_add_right, real_inner_smul_right]; exact x1
      · rw [inner_add_right, real_inner_smul_right, real_inner_comm (b 0)]
        linarith only [qc0, mul_neg_of_pos_of_neg ε0 hbc]
      · rw [← sub_pos, ← inner_sub_left, inner_add_right, real_inner_smul_right]; exact x2
    rcases lt_trichotomy ⟪b 0, c 0⟫ 0 with hbc | hbc | hbc
    · exact acute C b01 pb0 t0 b1 hbc b1q
    · -- `b` is perpendicular to `a` and `c 0`
      have b1c : ⟪b 1, c 0⟫ = 0 := by
        have := par (c 0)
        rw [hbc, mul_zero] at this
        exact (mul_eq_zero.1 this).resolve_left b0p.ne'
      have qp : ⟪q, p⟫ = 0 := by
        have h := P (b 0) q
        rw [qb, C.b_e, hbc] at h
        have : ⟪b 0, p⟫ * ⟪q, p⟫ / ⟪p, p⟫ = 0 := by
          simp only [zero_mul, zero_div, zero_add] at h; exact h.symm
        rw [div_eq_zero_iff, mul_eq_zero] at this
        exact (this.resolve_right pp.ne').resolve_left pb0.ne
      have cc : ⟪c 1, c 0⟫ < 0 := by
        have h := P (c 1) q
        rw [qp, C.c_e, zero_mul, mul_zero, zero_div, zero_div, add_zero, zero_add] at h
        have h2 : 0 < ⟪c 1, c 0⟫ * ⟪q, c 0⟫ := by
          by_contra h'; push Not at h'
          linarith [div_nonneg (neg_nonneg.2 h') cp.le, neg_div ⟪c 0, c 0⟫ (⟪c 1, c 0⟫ * ⟪q, c 0⟫)]
        rw [real_inner_comm (c 0) q] at h2
        exact neg_of_mul_pos_left h2 qc0.le
      by_cases hc : ⟪c 1, p⟫ = 0
      · -- a right prism over `b 0`
        refine C.toCube.rot.right_prism (e := p) pn (fun k => ?_) (fun i => ?_) ?_
        · fin_cases k; exacts [pc, hc]
        · fin_cases i; exacts [pa, p1]
        · refine cross_eq_zero_of_sq ?_
          have h2 := P (b 0) (b 0)
          rw [C.b_e, hbc, mul_zero, zero_div, zero_div, zero_add, zero_add, eq_div_iff pp.ne'] at h2
          exact h2
      · have foot : ∀ {v : Fin 2 → Fin 2 → Fin 2 → ℝ³} {b : Fin 2 → ℝ³} (_ : Upright V v a b c e), ⟪b 0, b 1⟫ < 0 →
            ⟪b 0, c 0⟫ = 0 → ⟪b 1, c 0⟫ = 0 → ⟪e, v 0 1 0 - v 0 0 0⟫ = 0 → ⟪c 1, v 0 1 0 - v 0 0 0⟫ < 0 →
            IsLocallyRupert V := by
          intro v b C b01 b0c b1c pe c1p
          have pc : ⟪c 0, v 0 1 0 - v 0 0 0⟫ = 0 := C.c0 _ _ _ _ _
          have pb1 : 0 < ⟪b 1, v 0 1 0 - v 0 0 0⟫ := by
            have := C.b1 0 1 0 0 0 0 h01
            rw [← neg_sub, inner_neg_right] at this; linarith
          have pn : v 0 1 0 - v 0 0 0 ≠ 0 := by intro h; rw [h] at pb1; simp at pb1
          have pp := real_inner_self_pos.2 pn
          have P := parseval en c0n pn ec pe pc
          have r : ∀ i, ⟪v i 1 1, c 0⟫ < ⟪v i 0 1, c 0⟫ := by
            intro i
            have h1 := P (b 1) (v i 1 1 - v i 0 1)
            have h2 := P (c 1) (v i 1 1 - v i 0 1)
            have h3 := C.b1 i 1 0 1 i 1 h01
            rw [← neg_sub, inner_neg_right, neg_lt_zero, h1, C.b_e, b1c, zero_mul, zero_mul, zero_div, zero_div, zero_add,
              zero_add, div_pos_iff_of_pos_right pp] at h3
            have h4 := pos_of_mul_pos_right h3 pb1.le
            rw [C.c0, C.c_e, zero_mul, zero_div, zero_add] at h2
            have h5 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos c1p h4) pp
            have h6 : 0 < ⟪c 1, c 0⟫ * ⟪v i 1 1 - v i 0 1, c 0⟫ := by
              rw [← div_pos_iff_of_pos_right cp]; linarith
            have h7 := neg_of_mul_pos_right h6 cc.le
            rw [inner_sub_left] at h7; linarith only [h7]
          obtain ⟨w, hw, hw0⟩ := EdgeShadow.exists_generic_view
            ({-a 0, -a 1, b 0, -b 1, c 1, -c 0, v 0 1 1 - v 0 0 1, v 1 1 1 - v 1 0 1, v 0 0 1 - v 1 0 1} : Finset ℝ³) (-c 0) (b 0)
          have ne := fun (x : ℝ³) (h : 0 < ⟪-x, w⟫) => (by rwa [inner_neg_left, neg_pos] at h : ⟪x, w⟫ < 0)
          have a1 := ne _ (hw (-a 0) (by simp) (Or.inl (by rw [inner_neg_neg]; exact A0)))
          have a2 := ne _ (hw (-a 1) (by simp) (Or.inl (by rw [inner_neg_neg]; exact A1)))
          have a3 := hw (b 0) (by simp) (Or.inr ⟨by rw [inner_neg_right, b0c, neg_zero], real_inner_self_pos.2 (C.ne0.2.1 0)⟩)
          have a4 := ne _ (hw (-b 1) (by simp) (Or.inr ⟨by rw [inner_neg_neg, b1c],
            by rw [inner_neg_left, real_inner_comm]; linarith only [b01]⟩))
          have a5 := hw (c 1) (by simp) (Or.inl (by rw [inner_neg_right]; linarith only [cc]))
          have a6 := ne _ (hw (-c 0) (by simp) (Or.inl (by rw [inner_neg_neg]; exact cp)))
          have r' : ∀ i, ⟪v i 0 1, w⟫ < ⟪v i 1 1, w⟫ := by
            intro i
            have : 0 < ⟪v i 1 1 - v i 0 1, w⟫ := hw _ (by fin_cases i <;> simp)
              (Or.inl (by rw [inner_neg_right, inner_sub_left]; linarith [r i]))
            rwa [inner_sub_left, sub_pos] at this
          have n := hw0 (v 0 0 1 - v 1 0 1) (by simp) (sub_ne_zero.2 (by simp [C.inj]))
          rw [inner_sub_left, sub_ne_zero] at n
          rcases n.lt_or_gt with n | n
          · exact C.toCube.rot.two (i := 0) (i' := 1) (j := 1) (j' := 0) (k := 1) (k' := 0) h01 h01.symm h01.symm
              a3 a4 a5 a6 a2 a1 n (Or.inr (r' 0))
          · exact C.toCube.rot.two (i := 0) (i' := 1) (j := 1) (j' := 0) (k := 0) (k' := 1) h01 h01.symm h01
              a3 a4 a5 a6 a1 a2 n (Or.inr (r' 1))
        rcases lt_or_gt_of_ne hc with h | h
        · exact foot C b01 hbc b1c pe h
        · refine foot C.flipB ?_ b1c hbc ?_ ?_
          · show ⟪b 1, b 0⟫ < 0; rw [real_inner_comm]; exact b01
          · show ⟪e, v 0 0 0 - v 0 1 0⟫ = 0
            rw [← neg_sub, inner_neg_right]; simp only [p] at pe; rw [pe, neg_zero]
          · show ⟪c 1, v 0 0 0 - v 0 1 0⟫ < 0
            rw [← neg_sub, inner_neg_right]; simp only [p] at h; linarith
    · -- the other angle is acute
      have h1 : ⟪b 1, c 0⟫ < 0 := by
        have := par (c 0)
        by_contra h; push Not at h
        linarith [mul_nonneg b0p.le h, mul_neg_of_neg_of_pos b01 hbc]
      refine acute C.flipB ?_ ?_ ?_ ?_ h1 ?_
      · show ⟪b 1, b 0⟫ < 0; rw [real_inner_comm]; exact b01
      · show ⟪b 1, v 0 0 0 - v 0 1 0⟫ < 0
        exact C.b1 _ _ _ _ _ _ h01
      · exact t0.symm
      · exact b2
      · show ⟪b 0, v 0 1 1 - v 0 1 0⟫ = 0
        have h := par (v 0 1 1 - v 0 1 0)
        rw [C.b0, mul_zero] at h
        exact (mul_eq_zero.1 h.symm).resolve_left b01.ne
  · -- `b 0` and `b 1` are independent
    have comb : ∀ k, ∃ X Y : ℝ, ∀ z, ⟪c k, z⟫ = X * ⟪b 0, z⟫ + Y * ⟪b 1, z⟫ := by
      intro k
      have h : ∀ z, det3 (b 0) (b 1) e * ⟪c k, z⟫ = det3 (c k) (b 1) e * ⟪b 0, z⟫ + det3 (b 0) (c k) e * ⟪b 1, z⟫ +
          det3 (b 0) (b 1) (c k) * ⟪e, z⟫ := by
        intro z
        simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
      have h0 := h e
      rw [C.c_e, C.b_e, C.b_e] at h0
      have h1 : det3 (b 0) (b 1) (c k) = 0 := (mul_eq_zero.1 (by linarith)).resolve_right ep.ne'
      refine ⟨det3 (c k) (b 1) e / det3 (b 0) (b 1) e, det3 (b 0) (c k) e / det3 (b 0) (b 1) e, fun z => ?_⟩
      have := h z
      rw [h1] at this
      field_simp
      linarith
    -- the two coefficients have the same sign
    have sgn : ∀ {s t x y : ℝ}, s < 0 → 0 < t → x * s + y * t = 0 → (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0) := by
      intro s t x y hs ht h
      refine ⟨⟨fun g => ?_, fun g => ?_⟩, ⟨fun g => ?_, fun g => ?_⟩⟩
      · exact pos_of_mul_pos_left (by linarith [mul_neg_of_pos_of_neg g hs]) ht.le
      · exact pos_of_mul_neg_left (by linarith [mul_pos g ht]) hs.le
      · exact neg_of_mul_neg_left (by linarith [mul_pos_of_neg_of_neg g hs]) ht.le
      · exact neg_of_mul_pos_left (by linarith [mul_neg_of_neg_of_pos g ht]) hs.le
    obtain ⟨X, Y, e0⟩ := comb 0
    obtain ⟨X', Y', e1⟩ := comb 1
    have s0 := sgn pb0 pb1 (by rw [← e0, pc])
    have s1 : (0 < X' ↔ 0 < Y') ∧ (X' < 0 ↔ Y' < 0) := by
      refine sgn (s := ⟪b 0, v 0 1 1 - v 0 0 1⟫) (t := ⟪b 1, v 0 1 1 - v 0 0 1⟫) (C.b1 _ _ _ _ _ _ h01.symm) ?_
        (by rw [← e1, C.c0])
      have := C.b1 0 1 0 1 0 1 h01
      rw [← neg_sub, inner_neg_right] at this; linarith
    have q0 := e0 q
    have q1 := e1 q
    rw [qb, mul_zero, zero_add] at q0 q1
    have yy : Y * Y' < 0 := by
      by_contra h; push Not at h
      have := mul_neg_of_neg_of_pos qc0 qc1
      rw [q0, q1] at this
      linarith [mul_nonneg h (mul_self_nonneg ⟪b 1, q⟫)]
    obtain ⟨d₀, x0, x1⟩ := MinimalityExtra.PlaneView.exists_inner_eq hD (-1) (-1)
    let d := d₀ - (⟪d₀, e⟫ / ⟪e, e⟫) • e
    have de : ⟪d, e⟫ = 0 := by
      simp only [d, inner_sub_left, real_inner_smul_left]; field_simp; ring
    have d0 : ⟪b 0, d⟫ = -1 := by simp only [d, inner_sub_right, real_inner_smul_right, C.b_e, x0]; ring
    have d1 : ⟪b 1, d⟫ = -1 := by simp only [d, inner_sub_right, real_inner_smul_right, C.b_e, x1]; ring
    have c0d := e0 d
    have c1d := e1 d
    rw [d0, d1] at c0d c1d
    rcases mul_neg_iff.1 yy with ⟨y0, y1⟩ | ⟨y0, y1⟩
    · have x0 := s0.1.2 y0
      have x1 := s1.2.2 y1
      have hneg : ∀ i, 0 < ⟪a i, c 0⟫ → ⟪a i, p⟫ = 0 → ⟪a i, d⟫ < 0 := by
        intro i h1 h2
        rw [P (a i) d, de, h2, mul_zero, zero_mul, zero_div, zero_div, zero_add, add_zero]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 (by rw [real_inner_comm]; linarith)) cp
      exact C.toCube.one (i := 0) (i' := 1) (j := 0) (j' := 1) h01 h01 1 (u := d) (by linarith)
        (hneg 0 A0 pa) (hneg 1 A1 p1) (by linarith) (by linarith)
    · have x0 := s0.2.2 y0
      have x1 := s1.1.2 y1
      obtain ⟨w, hw, hw0⟩ := EdgeShadow.exists_generic_view
        ({a 0, -a 1, -b 0, -b 1, c 0, -c 1, v 0 0 1 - v 0 0 0, v 0 1 1 - v 0 1 0, v 0 1 0 - v 0 0 0} : Finset ℝ³) e d
      have ne := fun (x : ℝ³) (h : 0 < ⟪-x, w⟫) => (by rwa [inner_neg_left, neg_pos] at h : ⟪x, w⟫ < 0)
      have a1 := hw (a 0) (by simp) (Or.inl C.up)
      have a2 := ne _ (hw (-a 1) (by simp) (Or.inl (by rw [inner_neg_left]; linarith [C.down])))
      have a3 := ne _ (hw (-b 0) (by simp) (Or.inr ⟨by rw [inner_neg_left, C.b_e, neg_zero], by rw [inner_neg_left]; linarith⟩))
      have a4 := ne _ (hw (-b 1) (by simp) (Or.inr ⟨by rw [inner_neg_left, C.b_e, neg_zero], by rw [inner_neg_left]; linarith only [d1]⟩))
      have a5 := hw (c 0) (by simp) (Or.inr ⟨C.c_e 0, by linarith⟩)
      have a6 := ne _ (hw (-c 1) (by simp) (Or.inr ⟨by rw [inner_neg_left, C.c_e, neg_zero], by rw [inner_neg_left]; linarith⟩))
      have r0 := hw (v 0 0 1 - v 0 0 0) (by simp) (Or.inl (by rw [inner_sub_left]; linarith))
      have r1 := hw (v 0 1 1 - v 0 1 0) (by simp) (Or.inl (by rw [inner_sub_left]; linarith))
      have n := hw0 (v 0 1 0 - v 0 0 0) (by simp) pn
      rw [inner_sub_left, sub_pos] at r0 r1
      rw [inner_sub_left, sub_ne_zero] at n
      rcases n.lt_or_gt with n | n
      · exact C.toCube.swap.two (i := 0) (i' := 1) (j := 0) (j' := 1) (k := 0) (k' := 1) h01 h01 h01
          a1 a2 a5 a6 a3 a4 n (Or.inl r1)
      · exact C.toCube.swap.two (i := 0) (i' := 1) (j := 0) (j' := 1) (k := 1) (k' := 0) h01 h01 h01.symm
          a1 a2 a5 a6 a4 a3 n (Or.inl r0)

/-- An end on which all corners have the same height is perpendicular to the side edges. -/
theorem level (C : Upright V v a b c e) (i : Fin 2) (h1 : ⟪v i 1 0, e⟫ = ⟪v i 0 0, e⟫) (h2 : ⟪v i 0 1, e⟫ = ⟪v i 0 0, e⟫) :
    cross (a i) e = 0 := by
  have x1 : ⟪v i 1 0 - v i 0 0, e⟫ = 0 := by rw [inner_sub_left]; linarith
  have y1 : ⟪v i 0 1 - v i 0 0, e⟫ = 0 := by rw [inner_sub_left]; linarith
  have x2 : ⟪v i 1 0 - v i 0 0, a i⟫ = 0 := by rw [real_inner_comm]; exact C.a0 _ _ _ _ _
  have y2 : ⟪v i 0 1 - v i 0 0, a i⟫ = 0 := by rw [real_inner_comm]; exact C.a0 _ _ _ _ _
  have x3 : ⟪v i 1 0 - v i 0 0, b 0⟫ < 0 := by rw [real_inner_comm]; exact C.b1 _ _ _ _ _ _ (by decide)
  have y3 : ⟪v i 0 1 - v i 0 0, c 0⟫ < 0 := by rw [real_inner_comm]; exact C.c1 _ _ _ _ _ _ (by decide)
  have y4 : ⟪v i 0 1 - v i 0 0, b 0⟫ = 0 := by rw [real_inner_comm]; exact C.b0 _ _ _ _ _
  generalize v i 1 0 - v i 0 0 = x at *
  generalize v i 0 1 - v i 0 0 = y at *
  have n := (real_inner_self_pos.2 C.ne).ne'
  have e1 := cross_of_perp x1 y1
  have hX : cross x y ≠ 0 := by
    intro h
    have := det3_cross_left x y (b 0) (c 0)
    rw [h, y4, zero_mul, sub_zero] at this
    have h2 : det3 0 (b 0) (c 0) = 0 := by simp [det3_expand]
    rw [h2] at this
    exact (mul_pos_of_neg_of_neg x3 y3).ne this
  have hd : det3 x y e ≠ 0 := by
    intro h0; rw [h0, zero_smul] at e1; exact hX ((smul_eq_zero.1 e1).resolve_left n)
  have h3 : cross (a i) (cross x y) = 0 := by
    have : cross (a i) (cross x y) = ⟪y, a i⟫ • x - ⟪x, a i⟫ • y := by
      ext t
      fin_cases t <;> simp [cross, PiLp.inner_apply, Fin.sum_univ_three] <;> ring
    rw [this, x2, y2]; simp
  have sm : ∀ (r : ℝ) (z : ℝ³), cross (a i) (r • z) = r • cross (a i) z := fun r z => by
    ext t; fin_cases t <;> simp [cross] <;> ring
  have h4 := congrArg (cross (a i)) e1
  rw [sm, sm, h3, smul_zero] at h4
  exact (smul_eq_zero.1 h4.symm).resolve_left hd

/-- All prisms with four parallel side edges. -/
theorem rupert (C : Upright V v a b c e) : IsLocallyRupert V := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  by_cases A0 : cross (a 0) e = 0
  · exact C.toCube.right_prism C.ne C.b_e C.c_e A0
  by_cases A1 : cross (a 1) e = 0
  · exact C.toCube.flip.right_prism C.ne C.b_e C.c_e A1
  by_contra hV
  -- two opposite corners of the top are not both lowest corners, and the same for the bottom
  have T : ∀ j j' k k' : Fin 2, j ≠ j' → k ≠ k' → ⟪v 0 j k, e⟫ ≤ ⟪v 0 j' k, e⟫ → ⟪v 0 j k, e⟫ ≤ ⟪v 0 j k', e⟫ →
      ⟪v 0 j' k', e⟫ ≤ ⟪v 0 j' k, e⟫ → ⟪v 0 j' k', e⟫ ≤ ⟪v 0 j k', e⟫ → False := by
    intro j j' k k' hj hk h1 h2 h3 h4
    obtain ⟨q1, q2, q3⟩ := C.toCube.rot.alt hj.symm hk 0 h1 h3 h2 h4
    have all : ∀ j₁ k₁, ⟪v 0 j₁ k₁, e⟫ = ⟪v 0 j' k, e⟫ := by
      intro j₁ k₁
      rcases (by omega : j₁ = j ∨ j₁ = j') with rfl | rfl <;> rcases (by omega : k₁ = k ∨ k₁ = k') with rfl | rfl
      exacts [q1, q3, rfl, q2]
    exact A0 (C.level 0 (by rw [all, all 0 0]) (by rw [all, all 0 0]))
  have B : ∀ j j' k k' : Fin 2, j ≠ j' → k ≠ k' → ⟪v 1 j' k, e⟫ ≤ ⟪v 1 j k, e⟫ → ⟪v 1 j k', e⟫ ≤ ⟪v 1 j k, e⟫ →
      ⟪v 1 j' k, e⟫ ≤ ⟪v 1 j' k', e⟫ → ⟪v 1 j k', e⟫ ≤ ⟪v 1 j' k', e⟫ → False := by
    intro j j' k k' hj hk h1 h2 h3 h4
    obtain ⟨q1, q2, q3⟩ := C.toCube.rot.alt hj hk 1 h1 h2 h3 h4
    have all : ∀ j₁ k₁, ⟪v 1 j₁ k₁, e⟫ = ⟪v 1 j k, e⟫ := by
      intro j₁ k₁
      rcases (by omega : j₁ = j ∨ j₁ = j') with rfl | rfl <;> rcases (by omega : k₁ = k ∨ k₁ = k') with rfl | rfl
      exacts [rfl, q2, q1, q3]
    exact A1 (C.level 1 (by rw [all, all 0 0]) (by rw [all, all 0 0]))
  -- the views close to `e`
  have N : ∀ j j' k k' : Fin 2, j ≠ j' → k ≠ k' →
      (⟪v 0 j' k', e⟫ ≤ ⟪v 0 j k', e⟫ ∧ ⟪v 0 j' k', e⟫ ≤ ⟪v 0 j' k, e⟫) ∨
      (⟪v 1 j k', e⟫ ≤ ⟪v 1 j k, e⟫ ∧ ⟪v 1 j' k, e⟫ ≤ ⟪v 1 j k, e⟫) := by
    intro j j' k k' hj hk
    by_contra h
    rw [not_or, not_and_or, not_and_or, not_le, not_le, not_le, not_le] at h
    have d1 := C.b1 0 j j' k 0 k' hj.symm
    have d2 := C.b1 0 j' j k' 0 k hj
    have d3 := C.c1 0 j k k' 0 j' hk.symm
    have d4 := C.c1 0 j' k' k 0 j hk
    rw [← neg_sub, inner_neg_right, neg_lt_zero] at d1 d3
    exact hV (C.near (d := v 0 j k - v 0 j' k') hj hk d1 d2 d3 d4 (h.1.imp id Or.inl) h.2)
  have t1 := T 0 1 0 1 h01 h01
  have t2 := T 0 1 1 0 h01 h01.symm
  have b1 := B 0 1 0 1 h01 h01
  have b2 := B 0 1 1 0 h01 h01.symm
  have n1 := N 0 1 0 1 h01 h01
  have n2 := N 1 0 1 0 h01.symm h01.symm
  have n3 := N 0 1 1 0 h01 h01.symm
  have n4 := N 1 0 0 1 h01.symm h01
  have w1 := C.wedge
  have w2 := C.flipC.wedge
  have w3 := C.swap.wedge
  have w4 := C.flipB.swap.wedge
  simp only [sub_zero, sub_self] at w2 w4
  generalize ⟪v 0 0 0, e⟫ = p00 at *
  generalize ⟪v 0 0 1, e⟫ = p01 at *
  generalize ⟪v 0 1 0, e⟫ = p10 at *
  generalize ⟪v 0 1 1, e⟫ = p11 at *
  generalize ⟪v 1 0 0, e⟫ = q00 at *
  generalize ⟪v 1 0 1, e⟫ = q01 at *
  generalize ⟪v 1 1 0, e⟫ = q10 at *
  generalize ⟪v 1 1 1, e⟫ = q11 at *
  have lt : ∀ {x y : ℝ}, x ≤ y → (y ≤ x → False) → x < y := fun h1 h2 => lt_of_le_of_ne h1 fun h => h2 h.ge
  have D1 : (p00 ≤ p10 ∧ p00 ≤ p01 ∧ q10 ≤ q00 ∧ q01 ≤ q00) ∨ (p11 ≤ p10 ∧ p11 ≤ p01 ∧ q10 ≤ q11 ∧ q01 ≤ q11) := by
    rcases n1 with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rcases n2 with ⟨x3, x4⟩ | ⟨x3, x4⟩
    · exact (t1 (by assumption) (by assumption) (by assumption) (by assumption)).elim
    · exact Or.inr ⟨by assumption, by assumption, by assumption, by assumption⟩
    · exact Or.inl ⟨by assumption, by assumption, by assumption, by assumption⟩
    · exact (b1 (by assumption) (by assumption) (by assumption) (by assumption)).elim
  have D2 : (p01 ≤ p11 ∧ p01 ≤ p00 ∧ q11 ≤ q01 ∧ q00 ≤ q01) ∨ (p10 ≤ p11 ∧ p10 ≤ p00 ∧ q11 ≤ q10 ∧ q00 ≤ q10) := by
    rcases n3 with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rcases n4 with ⟨x3, x4⟩ | ⟨x3, x4⟩
    · exact (t2 (by assumption) (by assumption) (by assumption) (by assumption)).elim
    · exact Or.inr ⟨by assumption, by assumption, by assumption, by assumption⟩
    · exact Or.inl ⟨by assumption, by assumption, by assumption, by assumption⟩
    · exact (b2 (by assumption) (by assumption) (by assumption) (by assumption)).elim
  rcases D1 with ⟨x1, x2, x3, x4⟩ | ⟨x1, x2, x3, x4⟩ <;> rcases D2 with ⟨y1, y2, y3, y4⟩ | ⟨y1, y2, y3, y4⟩
  · refine hV (w3 (by linarith) (by linarith) (lt (by linarith) fun h => ?_) (lt (by linarith) fun h => ?_)
      (lt (by linarith) fun h => ?_) (lt (by linarith) fun h => ?_)) <;>
    first | exact t1 (by linarith) (by linarith) (by linarith) (by linarith) | exact t2 (by linarith) (by linarith) (by linarith) (by linarith) | exact b1 (by linarith) (by linarith) (by linarith) (by linarith) | exact b2 (by linarith) (by linarith) (by linarith) (by linarith)
  · refine hV (w1 (by linarith) (by linarith) (lt (by linarith) fun h => ?_) (lt (by linarith) fun h => ?_)
      (lt (by linarith) fun h => ?_) (lt (by linarith) fun h => ?_)) <;>
    first | exact t1 (by linarith) (by linarith) (by linarith) (by linarith) | exact t2 (by linarith) (by linarith) (by linarith) (by linarith) | exact b1 (by linarith) (by linarith) (by linarith) (by linarith) | exact b2 (by linarith) (by linarith) (by linarith) (by linarith)
  · refine hV (w2 (by linarith) (by linarith) (lt (by linarith) fun h => ?_) (lt (by linarith) fun h => ?_)
      (lt (by linarith) fun h => ?_) (lt (by linarith) fun h => ?_)) <;>
    first | exact t1 (by linarith) (by linarith) (by linarith) (by linarith) | exact t2 (by linarith) (by linarith) (by linarith) (by linarith) | exact b1 (by linarith) (by linarith) (by linarith) (by linarith) | exact b2 (by linarith) (by linarith) (by linarith) (by linarith)
  · refine hV (w4 (by linarith) (by linarith) (lt (by linarith) fun h => ?_) (lt (by linarith) fun h => ?_)
      (lt (by linarith) fun h => ?_) (lt (by linarith) fun h => ?_)) <;>
    first | exact t1 (by linarith) (by linarith) (by linarith) (by linarith) | exact t2 (by linarith) (by linarith) (by linarith) (by linarith) | exact b1 (by linarith) (by linarith) (by linarith) (by linarith) | exact b2 (by linarith) (by linarith) (by linarith) (by linarith)

end Upright

/-- **Prisms.** If four faces are parallel to a line, the solid is locally Rupert. -/
theorem prism (C : Cube V v a b c) (he : e ≠ 0) (hb : ∀ j, ⟪b j, e⟫ = 0) (hc : ∀ k, ⟪c k, e⟫ = 0) :
    IsLocallyRupert V := by
  rcases lt_trichotomy ⟪a 0, e⟫ 0 with h | h | h
  · exact Upright.rupert (e := -e) ⟨C, fun j => by rw [inner_neg_right, hb, neg_zero],
      fun k => by rw [inner_neg_right, hc, neg_zero], by rw [inner_neg_right]; linarith⟩
  · exact (he (eq_zero_of_perp (C.det_ne 0 0 0) h (hb 0) (hc 0))).elim
  · exact Upright.rupert ⟨C, hb, hc, h⟩

end Cube

end Minimality.CubeType
