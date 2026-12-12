module

public import Mathlib
public import Minimality.PivotSpinOB1

@[expose] public section

/-!
# Parallel Strip Lemma (s646, spec: fable160/w641/REPORT641.md, LEMMA A)

Two parallel opposite rim sides: slide along the common direction at a rate affine in depth,
and spin to separate the two parallel sides.

Frame coordinates (`PivotSpinOB1`): points `y : Fin 3 → ℝ` realised as `emb E y`, Gram matrix
`G = Eᵀ E`, view `v`.  The rim (at view `v`) is the cycle `x0 → x5 → x2 → x6 → x4 → x0`, whose
sides `x5 x2` and `x6 x4` are parallel and opposite: `x4 - x6 = λ (x5 - x2)`, `λ > 0`; every other
point of `Y` lies strictly inside a triangle of `Y` (`SpinTri`).  With `u = x5 - x2`,
`ζ(y) = v ⬝ G y` (the depth `⟪E v, E y⟫`) and `φ(y) = det(u, Gu × Gy, v)`:
if some level `ζ*` separates `x2, x6` (below) from `x0, x4, x5` (above) and `φ(x5) ≠ φ(x4)`,
then the solid is Rupert.

Motion (frame form): spin `σ_ε = u × v + ε s G u`, translation `τ_ε = ζ* u + ε c (x6 - x2)`, with
`s = φ4 - φ5` and `c D = s (φ4 + φ5) / 2`, `D = det(x6 - x2, u, v) > 0`.  By BAC-CAB,
`(u × v) × Gy = (u ⬝ G y) v - ζ(y) u`, so at first order a vertex slides along `u` at rate
`ζ* - ζ(y)`: the rows over the non-parallel sides are `(ζ* - ζ(y)) det(p, u, v) > 0`, the rows
over the two parallel sides vanish at first order and their `ε` terms are both `s² / 2 > 0`.
-/

set_option autoImplicit false

namespace Minimality.ParallelStrip

open Finset Matrix Filter Topology
open Minimality Minimality.RimCell Minimality.CornerEQ

/-- depth `ζ(y) = v ⬝ G y` in frame coordinates (`= ⟪E v, E y⟫` for `G = Eᵀ E`) -/
def psDepth (G : Matrix (Fin 3) (Fin 3) ℝ) (v y : Fin 3 → ℝ) : ℝ := v ⬝ᵥ (G *ᵥ y)

/-- spin coefficient `φ(y) = det(u, G u × G y, v)` -/
noncomputable def psPhi (G : Matrix (Fin 3) (Fin 3) ℝ) (u v y : Fin 3 → ℝ) : ℝ :=
  fdet u (crossF (G *ᵥ u) (G *ᵥ y)) v

/-- the frame velocity coefficient of the strip motion at the vertex with `G y = gy` -/
def psVel (u v w gu : Fin 3 → ℝ) (ζs s c ε : ℝ) (gy : Fin 3 → ℝ) : Fin 3 → ℝ :=
  crossF (crossF u v + (ε * s) • gu) gy + (ζs • u + (ε * c) • w)

theorem psVel_row (p u v w gu gy : Fin 3 → ℝ) (ζs s c ε : ℝ) :
    fdet p (psVel u v w gu ζs s c ε gy) v =
      (ζs - v ⬝ᵥ gy) * fdet p u v + ε * (s * fdet p (crossF gu gy) v + c * fdet p w v) := by
  simp [psVel, fdet_eq, crossF, dotProduct, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
  ring

theorem ps_zero_neg (a u v : Fin 3 → ℝ) : fdet (a - (a + u)) u v = 0 := by
  simp [fdet_eq]; ring

theorem ps_zero_pos (a u v : Fin 3 → ℝ) (l : ℝ) : fdet (a + l • u - a) u v = 0 := by
  simp [fdet_eq]; ring

theorem ps_B_neg (a u v w gu gy : Fin 3 → ℝ) (s c : ℝ) :
    s * fdet (a - (a + u)) (crossF gu gy) v + c * fdet (a - (a + u)) w v =
      -(s * fdet u (crossF gu gy) v) - c * fdet u w v := by
  simp [fdet_eq]; ring

theorem ps_B_pos (a u v w gu gy : Fin 3 → ℝ) (s c l : ℝ) :
    s * fdet (a + l • u - a) (crossF gu gy) v + c * fdet (a + l • u - a) w v =
      l * (s * fdet u (crossF gu gy) v + c * fdet u w v) := by
  simp [fdet_eq]; ring

theorem ps_shift1 (u v gu gy : Fin 3 → ℝ) :
    fdet u (crossF gu (gy + gu)) v = fdet u (crossF gu gy) v := by
  simp [fdet_eq, crossF]; ring

theorem ps_shiftk (u v gu gy : Fin 3 → ℝ) (k : ℝ) :
    fdet u (crossF gu (gy + k • gu)) v = fdet u (crossF gu gy) v := by
  simp [fdet_eq, crossF]; ring

theorem ps_swap (a b v : Fin 3 → ℝ) : fdet a b v = -fdet b a v := by
  simp [fdet_eq]; ring

theorem ps_F5 (x0 x2 u v : Fin 3 → ℝ) :
    fdet (x2 - (x2 + u)) (x0 - (x2 + u)) v = -fdet (x2 + u - x0) u v := by
  simp [fdet_eq]; ring

theorem ps_F4 (x0 x6 u v : Fin 3 → ℝ) (l : ℝ) :
    fdet (x0 - (x6 + l • u)) (x6 - (x6 + l • u)) v = -(l * fdet (x0 - (x6 + l • u)) u v) := by
  simp [fdet_eq]; ring

theorem ps_h6 (x2 x6 u v : Fin 3 → ℝ) (l : ℝ) :
    fdet (x6 + l • u - x6) (x2 - x6) v = l * fdet (x6 - x2) u v := by
  simp [fdet_eq]; ring

/-- frame identity for a free translation `T` (variant of `CornerEQ.tilt_row`) -/
theorem tilt_rowT (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det) (σ T y p v : Fin 3 → ℝ) :
    Minimality.det3 (emb E p)
      (Minimality.cross (WithLp.toLp 2 ((Eᵀ)⁻¹ *ᵥ σ)) (emb E y) + emb E (E.det⁻¹ • T))
        (emb E v) = fdet p (crossF σ ((Eᵀ * E) *ᵥ y) + T) v := by
  rw [cross_emb E hE, emb_add, det3_emb, ← smul_add]
  show E.det * fdet p _ v = _
  rw [fdet_smul_mid, ← mul_assoc, mul_inv_cancel₀ hE.ne', one_mul]

theorem ps_ev {f : ℝ → ℝ} {A B : ℝ} (hf : ∀ ε, f ε = A + ε * B)
    (h : 0 < A ∨ (A = 0 ∧ 0 < B)) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < f ε := by
  filter_upwards [eventually_pos_affine h] with ε hε
  rw [hf]; exact hε

/-- **Parallel Strip Lemma.**  Two parallel opposite rim sides: slide along the common direction
at a rate affine in depth, and spin to separate the two parallel sides.

Rim at view `v` (frame coordinates, `TiltCert` orientation, each corner `prev → y → next` with
`0 < det(next - y, prev - y, v)`): `x0 → x5 → x2 → x6 → x4 → x0`, sides `x5 x2 ∥ x6 x4` opposite
(`x4 - x6 = λ (x5 - x2)`, `λ > 0`).  The corner condition at `x6` is implied (`= λ · h2`).
Depth `ζ(y) = v ⬝ G y`, `G = Eᵀ E`; a level `ζs` with `ζ(x2), ζ(x6) < ζs < ζ(x0), ζ(x4), ζ(x5)`;
spin condition `φ(x5) ≠ φ(x4)`, `φ(y) = det(u, G u × G y, v)`, `u = x5 - x2`. -/
theorem isRupert_parallelStrip (Y : Finset (Fin 3 → ℝ)) (E : Matrix (Fin 3) (Fin 3) ℝ)
    (hE : 0 < E.det) (v x0 x5 x2 x6 x4 : Fin 3 → ℝ) (lam ζs : ℝ)
    (hm0 : x0 ∈ Y) (hm5 : x5 ∈ Y) (hm2 : x2 ∈ Y) (hm6 : x6 ∈ Y) (hm4 : x4 ∈ Y)
    (hrest : ∀ y ∈ Y, y = x0 ∨ y = x5 ∨ y = x2 ∨ y = x6 ∨ y = x4 ∨ SpinTri Y v y)
    (hlam : 0 < lam) (hpar : x4 - x6 = lam • (x5 - x2))
    (h0 : 0 < fdet (x5 - x0) (x4 - x0) v) (h5 : 0 < fdet (x2 - x5) (x0 - x5) v)
    (h2 : 0 < fdet (x6 - x2) (x5 - x2) v) (h4 : 0 < fdet (x0 - x4) (x6 - x4) v)
    (hz2 : psDepth (Eᵀ * E) v x2 < ζs) (hz6 : psDepth (Eᵀ * E) v x6 < ζs)
    (hz0 : ζs < psDepth (Eᵀ * E) v x0) (hz5 : ζs < psDepth (Eᵀ * E) v x5)
    (hz4 : ζs < psDepth (Eᵀ * E) v x4)
    (hφ : psPhi (Eᵀ * E) (x5 - x2) v x5 ≠ psPhi (Eᵀ * E) (x5 - x2) v x4) :
    IsRupert (Y.image (emb E)) := by
  classical
  obtain ⟨G, hG⟩ : ∃ G, G = Eᵀ * E := ⟨_, rfl⟩
  rw [← hG] at hz2 hz6 hz0 hz5 hz4 hφ
  obtain ⟨u, rfl⟩ : ∃ u, x5 = x2 + u := ⟨x5 - x2, by abel⟩
  simp only [add_sub_cancel_left] at hpar h2 hφ
  have hx4 : x4 = x6 + lam • u := by rw [← hpar]; abel
  subst hx4
  simp only [psDepth] at hz2 hz6 hz0 hz5 hz4
  simp only [psPhi, Matrix.mulVec_add, Matrix.mulVec_smul, ps_shift1, ps_shiftk] at hφ
  -- named quantities
  obtain ⟨gu, hgu⟩ : ∃ gu, gu = G *ᵥ u := ⟨_, rfl⟩
  rw [← hgu] at hφ
  obtain ⟨D, hDdef⟩ : ∃ D, D = fdet (x6 - x2) u v := ⟨_, rfl⟩
  have hD : 0 < D := by rw [hDdef]; exact h2
  obtain ⟨φ5, hφ5⟩ : ∃ φ5, φ5 = fdet u (crossF gu (G *ᵥ x2)) v := ⟨_, rfl⟩
  obtain ⟨φ4, hφ4⟩ : ∃ φ4, φ4 = fdet u (crossF gu (G *ᵥ x6)) v := ⟨_, rfl⟩
  obtain ⟨s, hs_def⟩ : ∃ s, s = φ4 - φ5 := ⟨_, rfl⟩
  have hs : s ≠ 0 := by
    rw [hs_def, sub_ne_zero, hφ4, hφ5]; exact fun h => hφ h.symm
  have hs2 : 0 < s ^ 2 := lt_of_le_of_ne (sq_nonneg s) (Ne.symm (pow_ne_zero 2 hs))
  obtain ⟨c, hc_def⟩ : ∃ c, c = s * (φ4 + φ5) / 2 / D := ⟨_, rfl⟩
  have hcD : c * D = s * (φ4 + φ5) / 2 := by rw [hc_def, div_mul_cancel₀ _ hD.ne']
  have hBneg : 0 < -(s * φ5) - c * -D := by
    have : -(s * φ5) - c * -D = s ^ 2 / 2 := by
      rw [mul_neg, sub_neg_eq_add, hcD, hs_def]; ring
    rw [this]; positivity
  have hBpos : 0 < lam * (s * φ4 + c * -D) := by
    have : s * φ4 + c * -D = s ^ 2 / 2 := by
      rw [mul_neg, ← sub_eq_add_neg, hcD, hs_def]; ring
    rw [this]; positivity
  have hF5 : fdet (x2 + u - x0) u v < 0 := by
    have := ps_F5 x0 x2 u v; linarith
  have hF4 : fdet (x0 - (x6 + lam • u)) u v < 0 := by
    have h := ps_F4 x0 x6 u v lam
    rw [h] at h4
    by_contra hc; push Not at hc; nlinarith
  have hv : v ≠ 0 := by
    rintro rfl; simp [fdet_eq] at hD hDdef; linarith
  have hGx5 : G *ᵥ (x2 + u) = G *ᵥ x2 + gu := by rw [Matrix.mulVec_add, hgu]
  have hGx4 : G *ᵥ (x6 + lam • u) = G *ᵥ x6 + lam • gu := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hgu]
  have hsw : fdet u (x6 - x2) v = -D := by rw [ps_swap, hDdef]
  -- the ten rows
  set V : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun ε gy => psVel u v (x6 - x2) gu ζs s c ε gy
    with hV
  have r0a : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < fdet (x2 + u - x0) (V ε (G *ᵥ x0)) v :=
    ps_ev (fun ε => psVel_row _ _ _ _ _ _ _ _ _ ε)
      (Or.inl (mul_pos_of_neg_of_neg (by linarith) hF5))
  have r0b : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < fdet (x0 - (x6 + lam • u)) (V ε (G *ᵥ x0)) v :=
    ps_ev (fun ε => psVel_row _ _ _ _ _ _ _ _ _ ε)
      (Or.inl (mul_pos_of_neg_of_neg (by linarith) hF4))
  have r5a : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < fdet (x2 - (x2 + u)) (V ε (G *ᵥ (x2 + u))) v :=
    ps_ev (fun ε => psVel_row _ _ _ _ _ _ _ _ _ ε)
      (Or.inr ⟨by rw [ps_zero_neg, mul_zero], by
        rw [ps_B_neg, hGx5, ps_shift1, ← hφ5, hsw]; exact hBneg⟩)
  have r5b : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < fdet (x2 + u - x0) (V ε (G *ᵥ (x2 + u))) v :=
    ps_ev (fun ε => psVel_row _ _ _ _ _ _ _ _ _ ε)
      (Or.inl (mul_pos_of_neg_of_neg (by linarith) hF5))
  have r2a : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < fdet (x6 - x2) (V ε (G *ᵥ x2)) v :=
    ps_ev (fun ε => psVel_row _ _ _ _ _ _ _ _ _ ε)
      (Or.inl (mul_pos (by linarith) h2))
  have r2b : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < fdet (x2 - (x2 + u)) (V ε (G *ᵥ x2)) v :=
    ps_ev (fun ε => psVel_row _ _ _ _ _ _ _ _ _ ε)
      (Or.inr ⟨by rw [ps_zero_neg, mul_zero], by
        rw [ps_B_neg, ← hφ5, hsw]; exact hBneg⟩)
  have r6a : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < fdet (x6 + lam • u - x6) (V ε (G *ᵥ x6)) v :=
    ps_ev (fun ε => psVel_row _ _ _ _ _ _ _ _ _ ε)
      (Or.inr ⟨by rw [ps_zero_pos, mul_zero], by
        rw [ps_B_pos, ← hφ4, hsw]; exact hBpos⟩)
  have r6b : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < fdet (x6 - x2) (V ε (G *ᵥ x6)) v :=
    ps_ev (fun ε => psVel_row _ _ _ _ _ _ _ _ _ ε)
      (Or.inl (mul_pos (by linarith) h2))
  have r4a : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < fdet (x0 - (x6 + lam • u)) (V ε (G *ᵥ (x6 + lam • u))) v :=
    ps_ev (fun ε => psVel_row _ _ _ _ _ _ _ _ _ ε)
      (Or.inl (mul_pos_of_neg_of_neg (by linarith) hF4))
  have r4b : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < fdet (x6 + lam • u - x6) (V ε (G *ᵥ (x6 + lam • u))) v :=
    ps_ev (fun ε => psVel_row _ _ _ _ _ _ _ _ _ ε)
      (Or.inr ⟨by rw [ps_zero_pos, mul_zero], by
        rw [ps_B_pos, hGx4, ps_shiftk, ← hφ4, hsw]; exact hBpos⟩)
  obtain ⟨ε, e0a, e0b, e5a, e5b, e2a, e2b, e6a, e6b, e4a, e4b⟩ :=
    (r0a.and (r0b.and (r5a.and (r5b.and (r2a.and (r2b.and (r6a.and (r6b.and
      (r4a.and r4b))))))))).exists
  -- assemble the tilt certificate
  have hw : emb E v ≠ 0 := fun h =>
    hv (emb_injective hE.ne' (by rw [h]; ext j; simp [emb_apply]))
  refine isRupert_of_tiltCert _ (emb E v) hw
    (WithLp.toLp 2 ((Eᵀ)⁻¹ *ᵥ (crossF u v + (ε * s) • gu)))
    (emb E (E.det⁻¹ • (ζs • u + (ε * c) • (x6 - x2)))) ?_
  have hrow : ∀ p y, Minimality.det3 (emb E p)
      (Minimality.cross (WithLp.toLp 2 ((Eᵀ)⁻¹ *ᵥ (crossF u v + (ε * s) • gu))) (emb E y) +
        emb E (E.det⁻¹ • (ζs • u + (ε * c) • (x6 - x2)))) (emb E v) =
      fdet p (V ε (G *ᵥ y)) v := fun p y => by
    rw [tilt_rowT E hE, ← hG]; rfl
  have hcorner : ∀ a b y, 0 < fdet (b - y) (a - y) v →
      Minimality.det3 (emb E b - emb E y) (emb E a - emb E y) (emb E v) > 0 := by
    intro a b y h
    rw [← emb_sub, ← emb_sub, det3_emb]; exact mul_pos hE h
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  rcases hrest y hy with h | h | h | h | h | ⟨a, ha, b, hb, c', hc', t1, t2, t3, t4⟩
  · rw [h]
    left
    refine ⟨emb E (x6 + lam • u), Finset.mem_image_of_mem _ hm4, emb E (x2 + u),
      Finset.mem_image_of_mem _ hm5, hcorner _ _ _ h0, ?_, ?_⟩
    · rw [← emb_sub, hrow]; exact e0a
    · rw [← emb_sub, hrow]; exact e0b
  · rw [h]
    left
    refine ⟨emb E x0, Finset.mem_image_of_mem _ hm0, emb E x2,
      Finset.mem_image_of_mem _ hm2, hcorner _ _ _ h5, ?_, ?_⟩
    · rw [← emb_sub, hrow]; exact e5a
    · rw [← emb_sub, hrow]; exact e5b
  · rw [h]
    left
    refine ⟨emb E (x2 + u), Finset.mem_image_of_mem _ hm5, emb E x6,
      Finset.mem_image_of_mem _ hm6, hcorner _ _ _ (by simpa using h2), ?_, ?_⟩
    · rw [← emb_sub, hrow]; exact e2a
    · rw [← emb_sub, hrow]; exact e2b
  · rw [h]
    left
    refine ⟨emb E x2, Finset.mem_image_of_mem _ hm2, emb E (x6 + lam • u),
      Finset.mem_image_of_mem _ hm4, hcorner _ _ _ (by rw [ps_h6]; exact mul_pos hlam h2), ?_, ?_⟩
    · rw [← emb_sub, hrow]; exact e6a
    · rw [← emb_sub, hrow]; exact e6b
  · rw [h]
    left
    refine ⟨emb E x6, Finset.mem_image_of_mem _ hm6, emb E x0,
      Finset.mem_image_of_mem _ hm0, hcorner _ _ _ h4, ?_, ?_⟩
    · rw [← emb_sub, hrow]; exact e4a
    · rw [← emb_sub, hrow]; exact e4b
  · right
    refine ⟨emb E a, Finset.mem_image_of_mem _ ha, emb E b, Finset.mem_image_of_mem _ hb,
      emb E c', Finset.mem_image_of_mem _ hc', ?_, ?_, ?_, ?_⟩ <;>
      simp only [← emb_sub, det3_emb] <;> exact mul_pos hE ‹_›


/-- Non-vacuity: Euclidean frame `E = 1`, view `e₃`, `λ = 1/2`, `ζs = 1/2`
(`φ(x5) = 0`, `φ(x4) = 4`). -/
example : IsRupert ((({![5/2, -1/2, 1], ![2, 0, 4], ![0, 0, 0], ![0, -1, -1], ![1, -1, 1]} :
    Finset (Fin 3 → ℝ))).image (emb 1)) := by
  classical
  refine isRupert_parallelStrip _ 1 (by simp) ![0, 0, 1] ![5/2, -1/2, 1] ![2, 0, 4] ![0, 0, 0]
    ![0, -1, -1] ![1, -1, 1] (1/2) (1/2) (by simp) (by simp) (by simp) (by simp) (by simp)
    ?_ (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    tauto
  · ext i; fin_cases i <;> norm_num
  all_goals norm_num [fdet_eq, psDepth, psPhi, crossF, dotProduct, Fin.sum_univ_three,
    Matrix.transpose_one, Matrix.vecHead, Matrix.vecTail]

end Minimality.ParallelStrip
