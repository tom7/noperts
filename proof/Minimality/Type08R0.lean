module

public import Minimality.Type08Rd

@[expose] public section

/-!
# Type 08: Lemma R0 of A.10 (`FEWER-FACES-PROOFS.md` §10 addendum)

Theorem R (`Type08Rd.lean`) takes the conditions (H1)–(H4) of A.10 as the hypothesis
`RdRim`.  Lemma R0 derives them on `R_d`: the named closing `K_v` (rim `v f g_f g_v` at the
view `u = v − w` along the axle `w → v`) has no weak saddle and the other closing `K_w`
(`w f g_f g_v`) has one, the far edge `g = [g_v, g_f]` is parallel to the realizing face
`F_j ∋ w, v, f`, not parallel to the chord `[v, f]`, and carries a horizontal double normal
perpendicular to `F_j` from the open chord `(v, f)` to the open edge `(g_v, g_f)`, and the
five-corner rim `v m f g_f g_v` (with the middle `m` of `F_j` over the chord `[v, f]`) has
distinct depths and is not strictly unimodal (`RdCond`).

* `IsFrame.decomp`, `IsFrame.inner_eq`, `IsFrame.det3_T`, `IsFrame.det3_eq`,
  `exists_rdFrame`: orthonormal frames, and the frame of A.10 (`T` along the axle, `N`
  normal to `F_j`, `s_f > 0`, `g` at `ν = −h < 0`).
* `two_peaks`, `rd_depths` (**(H1)**): `m` and `g_v` are the two peaks and
  `t_m, t₁ > 0 > t_f, t₂`, from the unimodal `K_v`, the weak saddle of `K_w` with the claim
  of Lemma 9.3 (one weighted inequality `A z_w + B z_{g_f} < C z_f + E z_{g_v}`,
  `A + B = C + E`), `m` over the chord, and the foot of the double normal.
* `rd_coords` (**(H2)**, and (H4) in the form `D(v) > 0 > D(f)`), in coordinates.
* `RdCond`, `rdRim_of_R0` (**Lemma R0**, abstract form): with also the face `Φ ∋ m, f, g_f`
  (an affine function vanishing there and negative at `v`, `g_v`: (H2)) and `g_v`, `w`
  weakly on one side of the plane `v f g_f` ((H4); strictly, since `g ∦ [v, f]`), `RdRim`
  holds.
* `quad_edge_claim`, `t4_claim`: the claims of Lemmas 9.3 and 5 as one weighted inequality.
* `isRupert_quad_edge_middle_rdCond` (N2–`K_c`) and `isRupert_t4b_rdCond` (T4–`K_b`):
  Lemma R0 with Theorem R for the two closings of A.10's table; `Φ` is `Q_ab`, resp.
  `a'b'c`.
* `type08_rd_sides` ((H4) from Lemma 9.7 / (T2), `κ_a > 0`): `b'`, `a'` on one side of the
  plane `c b c'` (N2) and `a'`, `c'` on opposite sides of the plane `b c b'` (T4; with the
  convex `Q_bc`, `d` and `c'` on one side).
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### Orthonormal frames -/

/-- The decomposition of a vector in an orthonormal frame. -/
private theorem IsFrame.decomp {S T N : ℝ³} (h : IsFrame S T N) (x : ℝ³) :
    x = ⟪x, S⟫ • S + ⟪x, T⟫ • T + ⟪x, N⟫ • N := by
  have hA : orthoFrameMat S T N ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr h.mul_transpose
  have hAA := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hA
  have E := fun j k => congrFun (congrFun hAA j) k
  have e00 : S 0 * S 0 + T 0 * T 0 + N 0 * N 0 = 1 := by
    have := E 0 0; simp [orthoFrameMat, Matrix.mul_apply, Fin.sum_univ_three] at this; linarith
  have e01 : S 0 * S 1 + T 0 * T 1 + N 0 * N 1 = 0 := by
    have := E 0 1; simp [orthoFrameMat, Matrix.mul_apply, Fin.sum_univ_three] at this; linarith
  have e02 : S 0 * S 2 + T 0 * T 2 + N 0 * N 2 = 0 := by
    have := E 0 2; simp [orthoFrameMat, Matrix.mul_apply, Fin.sum_univ_three] at this; linarith
  have e11 : S 1 * S 1 + T 1 * T 1 + N 1 * N 1 = 1 := by
    have := E 1 1; simp [orthoFrameMat, Matrix.mul_apply, Fin.sum_univ_three] at this; linarith
  have e12 : S 1 * S 2 + T 1 * T 2 + N 1 * N 2 = 0 := by
    have := E 1 2; simp [orthoFrameMat, Matrix.mul_apply, Fin.sum_univ_three] at this; linarith
  have e22 : S 2 * S 2 + T 2 * T 2 + N 2 * N 2 = 1 := by
    have := E 2 2; simp [orthoFrameMat, Matrix.mul_apply, Fin.sum_univ_three] at this; linarith
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · linear_combination (-(x 0)) * e00 - x 1 * e01 - x 2 * e02
  · linear_combination (-(x 0)) * e01 - x 1 * e11 - x 2 * e12
  · linear_combination (-(x 0)) * e02 - x 1 * e12 - x 2 * e22

/-- Parseval in an orthonormal frame. -/
theorem IsFrame.inner_eq {S T N : ℝ³} (h : IsFrame S T N) (a b : ℝ³) :
    ⟪a, b⟫ = ⟪a, S⟫ * ⟪b, S⟫ + ⟪a, T⟫ * ⟪b, T⟫ + ⟪a, N⟫ * ⟪b, N⟫ := by
  conv_lhs => rw [h.decomp b]
  simp only [inner_add_right, real_inner_smul_right]
  ring

private theorem inner_smul_self_inv_norm {x : ℝ³} (hx : x ≠ 0) : ⟪‖x‖⁻¹ • x, ‖x‖⁻¹ • x⟫ = 1 := by
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp

/-- **A frame for `R_d`**: `T = u / ‖u‖`, `N` normal to `u` and `w` (a multiple of
`u × w`, oriented so that `P` is on its negative side), and `S` the unit vector in the plane
of `u`, `w` orthogonal to `u` with `⟪w, S⟫ > 0`. -/
theorem exists_rdFrame {u w P : ℝ³} (hP : det3 u w P ≠ 0) :
    ∃ S N : ℝ³, IsFrame S (‖u‖⁻¹ • u) N ∧ 0 < ⟪w, S⟫ ∧ ⟪u, S⟫ = 0 ∧
      ∃ r : ℝ, r ≠ 0 ∧ (∀ X, ⟪X, N⟫ = r * det3 u w X) ∧ ⟪P, N⟫ < 0 := by
  have hdet : ∀ a b c : ℝ³, det3 a b c = ⟪cross a b, c⟫ := fun _ _ _ => rfl
  have hu : u ≠ 0 := by
    rintro rfl; apply hP; simp [det3_expand]
  have huu : 0 < ⟪u, u⟫ := real_inner_self_pos.mpr hu
  set n := cross u w with hn
  have hnX : ∀ X, ⟪X, n⟫ = det3 u w X := fun X => by rw [real_inner_comm]; rfl
  have hn0 : n ≠ 0 := by
    intro h0; apply hP; rw [← hnX, h0, inner_zero_right]
  have hnu : ⟪u, n⟫ = 0 := by rw [hnX]; simp only [det3_expand]; ring
  have hnw : ⟪w, n⟫ = 0 := by rw [hnX]; simp only [det3_expand]; ring
  set k := ⟪w, u⟫ / ⟪u, u⟫ with hk
  set q := w - k • u with hq
  have hqu : ⟪q, u⟫ = 0 := by
    rw [hq, inner_sub_left, real_inner_smul_left, hk]; field_simp; ring
  have hq0 : q ≠ 0 := by
    intro h0
    have : w = k • u := by rw [← sub_eq_zero]; exact h0
    apply hP; rw [this]; simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
  have hqn : ⟪q, n⟫ = 0 := by rw [hq, inner_sub_left, real_inner_smul_left, hnw, hnu]; ring
  -- the orientation of `N`
  obtain ⟨σ, hσ, hσP⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * det3 u w P < 0 := by
    rcases lt_or_gt_of_ne hP with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hnn : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn0
  have hqq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  refine ⟨‖q‖⁻¹ • q, (σ * ‖n‖⁻¹) • n, ⟨inner_smul_self_inv_norm hq0, inner_smul_self_inv_norm hu,
    ?_, ?_, ?_, ?_⟩, ?_, ?_, σ * ‖n‖⁻¹, mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num)
      (inv_ne_zero hnn), fun X => ?_, ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp; linear_combination hσσ
  · rw [real_inner_smul_left, real_inner_smul_right, hqu]; ring
  · rw [real_inner_smul_left, real_inner_smul_right, hqn]; ring
  · rw [real_inner_smul_left, real_inner_smul_right, hnu]; ring
  · have : ⟪w, q⟫ = ⟪q, q⟫ := by
      have hw : w = q + k • u := by rw [hq]; abel
      conv_lhs => rw [hw]
      rw [inner_add_left, real_inner_smul_left, real_inner_comm q u, hqu]; ring
    rw [real_inner_smul_right, this]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hq0)) (real_inner_self_pos.mpr hq0)
  · rw [real_inner_smul_right, real_inner_comm, hqu, mul_zero]
  · rw [real_inner_smul_right, hnX]
  · rw [real_inner_smul_right, hnX, mul_comm σ, mul_assoc]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hn0)) hσP

/-! ### (H1): the depths -/

/-- A cyclic sequence of five distinct depths that is not strictly unimodal has two
strict local maxima. -/
theorem two_peaks {z : ZMod 5 → ℝ} (hinj : Function.Injective z) (h : ¬ StrictUnimodal z) :
    ∃ i j : ZMod 5, i ≠ j ∧ (z (i - 1) < z i ∧ z (i + 1) < z i) ∧
      (z (j - 1) < z j ∧ z (j + 1) < z j) := by
  classical
  have hne : ∀ i : ZMod 5, z i ≠ z (i + 1) := by
    intro i hi
    have key : ∀ i : ZMod 5, i ≠ i + 1 := by decide
    exact key i (hinj hi)
  have hcard : (univ.filter fun i => z (i - 1) < z i ∧ z (i + 1) < z i).card ≠ 1 :=
    fun hc => h ⟨hne, hc⟩
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image (univ : Finset (ZMod 5)) z univ_nonempty
  have hi₀ : i₀ ∈ univ.filter fun i => z (i - 1) < z i ∧ z (i + 1) < z i := by
    simp only [mem_filter, mem_univ, true_and]
    have h1 : i₀ - 1 ≠ i₀ := (by decide : ∀ i : ZMod 5, i - 1 ≠ i) i₀
    have h2 : i₀ + 1 ≠ i₀ := (by decide : ∀ i : ZMod 5, i + 1 ≠ i) i₀
    exact ⟨lt_of_le_of_ne (hmax _ (mem_univ _)) (fun e => h1 (hinj e)),
      lt_of_le_of_ne (hmax _ (mem_univ _)) (fun e => h2 (hinj e))⟩
  have h2 : 1 < (univ.filter fun i => z (i - 1) < z i ∧ z (i + 1) < z i).card := by
    have := Finset.card_pos.mpr ⟨i₀, hi₀⟩
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h2
  simp only [mem_filter, mem_univ, true_and] at hi hj
  exact ⟨i, j, hij, hi, hj⟩

/-- **(H1) of Lemma R0, the depths.**  Depths `z` of `v, m, f, g_f, g_v` and of the other axle
end `w`: `m` lies over the chord `[v, f]` (`z_m = z_v + s (z_f − z_v) + D`, `0 < s < 1`,
`D > 0`), `K_v` (`v f g_f g_v`) has no weak saddle and `K_w` (`w f g_f g_v`) has one, the claim
of Lemma 9.3 holds (`A z_w + B z_{g_f} < C z_f + E z_{g_v}` with positive weights,
`A + B = C + E`), the five-corner rim `v m f g_f g_v` has distinct depths and is not
strictly unimodal, and the foot of the double normal is at one depth on the open chord
`(v, f)` and the open edge `(g_v, g_f)`.  Then `m` and `g_v` are the peaks of the rim
and `z_f, z_{g_f} < z_v`: `t_m, t₁ > 0 > t_f, t₂`. -/
theorem rd_depths {zv zm zf zgf zgv zw s D A B C E lam mu : ℝ}
    (hm : zm = zv + s * (zf - zv) + D) (hs0 : 0 < s) (hs1 : s < 1) (hD : 0 < D)
    (hNv : NWS4 (quad zv zf zgf zgv)) (hNw : ¬ NWS4 (quad zw zf zgf zgv))
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hE : 0 < E) (hsum : A + B = C + E)
    (hlow : A * zw + B * zgf < C * zf + E * zgv)
    (hinj : Function.Injective (quint zv zm zf zgf zgv))
    (h5 : ¬ StrictUnimodal (quint zv zm zf zgf zgv))
    (hl0 : 0 < lam) (hl1 : lam < 1) (hmu0 : 0 < mu) (hmu1 : mu < 1)
    (hcr : lam * (zf - zv) = (1 - mu) * (zgv - zv) + mu * (zgf - zv)) :
    zv < zm ∧ zf < zm ∧ zv < zgv ∧ zgf < zgv ∧ zf < zv ∧ zgf < zv := by
  simp only [NWS4, quad_0, quad_1, quad_2, quad_3] at hNv hNw
  -- `m` is not a valley
  have hval : ¬ (zm < zv ∧ zm < zf) := by
    rintro ⟨h1, h2⟩
    linarith only [mul_pos hs0 (sub_pos.mpr h2), mul_pos (sub_pos.mpr hs1) (sub_pos.mpr h1), hm,
      hD, hs0, h2, hs1, h1]
  have hfv : zm < zf → zv < zf := by
    intro h; by_contra hc; push Not at hc
    linarith only [mul_nonneg (sub_pos.mpr hs1).le (sub_nonneg.mpr hc), hm, hD, h, hs1, hc]
  have hvf : zm < zv → zf < zv := by
    intro h; by_contra hc; push Not at hc
    linarith only [mul_nonneg hs0.le (sub_nonneg.mpr hc), hm, hD, h, hs0, hc]
  -- `g_f` is not a peak (`K_w` has a weak saddle, and the claim)
  have hgf : ¬ (zf < zgf ∧ zgv < zgf) := by
    rintro ⟨h1, h2⟩
    have hw : zf ≤ zw ∧ zgv ≤ zw := by
      by_contra hc
      simp only [not_and_or, not_le] at hc
      exact hNw ⟨by rcases hc with h | h <;> simp [h], Or.inr (Or.inr (Or.inl h1))⟩
    rcases le_total zf zgv with h | h
    · have := congrArg (fun t => t * zgv) hsum
      linarith [mul_le_mul_of_nonneg_left hw.2 hA.le, mul_lt_mul_of_pos_left h2 hB,
        mul_le_mul_of_nonneg_left h hC.le]
    · have := congrArg (fun t => t * zf) hsum
      linarith [mul_le_mul_of_nonneg_left hw.1 hA.le, mul_lt_mul_of_pos_left h1 hB,
        mul_le_mul_of_nonneg_left h hE.le]
  -- the two peaks are `m` and `g_v`
  obtain ⟨i, j, hij, hi, hj⟩ := two_peaks hinj h5
  obtain ⟨b0, b1, b2, b3, b4⟩ := zmod5_add_one
  obtain ⟨c0, c1, c2, c3, c4⟩ := zmod5_sub_one
  have hpk : zv < zm ∧ zf < zm ∧ zv < zgv ∧ zgf < zgv := by
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    simp only [b0, b1, b2, b3, b4, c0, c1, c2, c3, c4, quint_0, quint_1, quint_2, quint_3,
      quint_4] at hi hj <;>
    first
    | exact absurd rfl hij
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
    | (exfalso; apply hval; constructor <;> linarith)
    | (exfalso; apply hgf; constructor <;> linarith)
    | (exfalso; have := hfv (by linarith)
       rcases hNv.2 with h | h | h | h <;> linarith)
  obtain ⟨p1, p2, p3, p4⟩ := hpk
  -- the foot of the double normal: `z_f < z_v`, then `z_{g_f} < z_v`
  have hfv' : zf < zv := by
    rcases lt_or_gt_of_ne (show zf ≠ zv from fun e => absurd (@hinj 2 0 e) (by decide)) with h | h
    · exact h
    exfalso
    have hgf' : zf < zgf := by
      have hne : zf ≠ zgf := fun e => absurd (@hinj 2 3 e) (by decide)
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact h'
      · rcases hNv.2 with hh | hh | hh | hh <;> linarith
    linarith only [mul_pos (sub_pos.mpr hl1) (sub_pos.mpr h),
      mul_nonneg hmu0.le (sub_pos.mpr hgf').le,
      mul_nonneg (sub_pos.mpr hmu1).le (sub_pos.mpr p4).le, hcr, hgf', hl1, h, hmu1, p4]
  refine ⟨p1, p2, p3, p4, hfv', ?_⟩
  nlinarith only [mul_pos hl0 (sub_pos.mpr hfv'), mul_pos (sub_pos.mpr hmu1) (sub_pos.mpr p3), hcr,
    hs0, hl0, hfv', hmu1, p3, hs1, hmu0]

/-! ### (H2)–(H4) in coordinates -/

private theorem det3_pt_e1 (a b c a' b' c' : ℝ) :
    det3 (pt a b c) (pt a' b' c') (pt 0 1 0) = c * a' - a * c' := by
  simp only [det3_expand, pt_zero, pt_one, pt_two]; ring

/-- Determinants against `T` in an orthonormal frame `S, T, N`. -/
theorem IsFrame.det3_T {S T N : ℝ³} (hF : IsFrame S T N) (X Y : ℝ³) :
    det3 X Y T = det3 S T N * (⟪X, N⟫ * ⟪Y, S⟫ - ⟪X, S⟫ * ⟪Y, N⟫) := by
  have h1 := det3_frameCoords S T N X Y T
  have hsq := hF.det3_sq
  obtain ⟨-, hTT, -, hST, -, hTN⟩ := hF
  rw [real_inner_comm S T, hST, hTT, hTN, det3_pt_e1] at h1
  linear_combination (-(det3 S T N)) * h1 - det3 X Y T * hsq

theorem inner_foot {D a b c : ℝ³} {lam mu : ℝ} (h : D = lam • a - b - mu • (c - b)) (X : ℝ³) :
    ⟪D, X⟫ = lam * ⟪a, X⟫ - ⟪b, X⟫ - mu * (⟪c, X⟫ - ⟪b, X⟫) := by
  subst h; simp only [inner_sub_left, real_inner_smul_left]

/-- Determinants in an orthonormal frame. -/
theorem IsFrame.det3_eq {S T N : ℝ³} (hF : IsFrame S T N) (X Y Z : ℝ³) :
    det3 X Y Z = det3 S T N * det3 (pt ⟪X, S⟫ ⟪X, T⟫ ⟪X, N⟫) (pt ⟪Y, S⟫ ⟪Y, T⟫ ⟪Y, N⟫)
      (pt ⟪Z, S⟫ ⟪Z, T⟫ ⟪Z, N⟫) := by
  rw [det3_frameCoords, ← mul_assoc, hF.det3_sq, one_mul]

/-! ### Lemma R0 -/

/-! ### The two type-08 closings -/

theorem det3_cyc' (a b c : ℝ³) : det3 a b c = det3 b c a := by
  simp only [det3_expand]; ring

/-! ### (H4) from the Gale diagram -/

end Minimality

end
