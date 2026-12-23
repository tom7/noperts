module

public import Minimality.OpenSeven

@[expose] public section

/-!
# S522: band theorem with ties (hs1 = 0, hs2 = 0 allowed)
-/

namespace Minimality.TailBandTies

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.Frame Minimality.T24 Minimality.T24.TailCerts
  Minimality.T24.SAT Minimality.T24.ResidueRows Minimality.TailSplit Minimality.T24.Corner
  Minimality.TailLam2Split

/-! ### Band quantities and identities (S1) -/

/-- `hs1`. -/
noncomputable def b1 (x : Fin 7 → ℝ³) : ℝ := det3 (x 2 - x 0) (x 4 - x 6) (x 6 - x 3)
/-- `hs2`. -/
noncomputable def b2 (x : Fin 7 → ℝ³) : ℝ := det3 (x 6 - x 2) (x 0 - x 4) (x 6 - x 3)
/-- `o5x = det3 (x4-x2, x6-x2, x0-x2)`. -/
noncomputable def o5 (x : Fin 7 → ℝ³) : ℝ := det3 (x 4 - x 2) (x 6 - x 2) (x 0 - x 2)
/-- `o3x = det3 (x4-x2, x0-x2, x3-x2)`. -/
noncomputable def o3 (x : Fin 7 → ℝ³) : ℝ := det3 (x 4 - x 2) (x 0 - x 2) (x 3 - x 2)

section ident
variable (x : Fin 7 → ℝ³)

theorem I1 : det3 (x 2 - x 0) (x 4 - x 6) (x 2 - x 3) = o5 x + b1 x := by
  simp only [det3_expand, PiLp.sub_apply, o5, b1]; ring
theorem I2 : det3 (x 2 - x 0) (x 4 - x 6) (x 4 - x 3) = b1 x := by
  simp only [det3_expand, PiLp.sub_apply, b1]; ring
theorem I3 : det3 (x 2 - x 0) (x 4 - x 3) (x 4 - x 6) = -b1 x := by
  simp only [det3_expand, PiLp.sub_apply, b1]; ring
theorem I4 : det3 (x 2 - x 0) (x 4 - x 3) (x 2 - x 6) = -(o3 x + b1 x) := by
  simp only [det3_expand, PiLp.sub_apply, o3, b1]; ring
theorem J1 : det3 (x 6 - x 2) (x 0 - x 4) (x 4 - x 3) = o5 x + b2 x := by
  simp only [det3_expand, PiLp.sub_apply, o5, b2]; ring
theorem J2 : det3 (x 6 - x 2) (x 0 - x 4) (x 2 - x 3) = b2 x := by
  simp only [det3_expand, PiLp.sub_apply, b2]; ring
theorem J3 : det3 (x 3 - x 2) (x 0 - x 4) (x 4 - x 6) = -(b2 x + o3 x) := by
  simp only [det3_expand, PiLp.sub_apply, o3, b2]; ring
theorem J4 : det3 (x 3 - x 2) (x 0 - x 4) (x 2 - x 6) = -b2 x := by
  simp only [det3_expand, PiLp.sub_apply, b2]; ring

-- general rewriting rules (valid for every third argument)
end ident

/-! ### frame to coordinates: signs of `o5x`, `o3x` against `R36x` -/

theorem det_mulVec3 (E : Matrix (Fin 3) (Fin 3) ℝ) (p q r : Fin 3 → ℝ) :
    (Matrix.of ![E.mulVec p, E.mulVec q, E.mulVec r]).det = E.det * (Matrix.of ![p, q, r]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem det3_eq_matrix (a b c : ℝ³) :
    det3 a b c = (Matrix.of ![a.ofLp, b.ofLp, c.ofLp]).det := by
  simp only [det3_expand, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem det3_frame {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) (a b c d : Fin 7) :
    det3 (x a - x b) (x c - x b) (x d - x b) =
      (frameE x 1 0 2 6).det *
        (Matrix.of ![frameY x 1 0 2 6 a - frameY x 1 0 2 6 b,
          frameY x 1 0 2 6 c - frameY x 1 0 2 6 b,
          frameY x 1 0 2 6 d - frameY x 1 0 2 6 b]).det := by
  have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
  have hmul : ∀ i, (frameE x 1 0 2 6).mulVec (frameY x 1 0 2 6 i) = (x i - x 1).ofLp := by
    intro i
    unfold frameY
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hd : ∀ i j, (x i - x j).ofLp =
      (frameE x 1 0 2 6).mulVec (frameY x 1 0 2 6 i - frameY x 1 0 2 6 j) := by
    intro i j
    rw [Matrix.mulVec_sub, hmul, hmul]
    ext k; simp
  rw [det3_eq_matrix, hd a b, hd c b, hd d b, det_mulVec3]

/-! ### eventual signs (S3) -/

theorem ev_lin_neg {h m : ℝ} (H : h < 0 ∨ (h = 0 ∧ m < 0)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), h + ε * m < 0 := by
  rcases H with H | ⟨h0, H⟩
  · have hc : Continuous (fun ε : ℝ => h + ε * m) := by fun_prop
    have ht : Filter.Tendsto (fun ε : ℝ => h + ε * m) (𝓝[>] (0 : ℝ)) (𝓝 h) := by
      simpa using (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    exact ht.eventually (Iio_mem_nhds H)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [h0, zero_add]; exact mul_neg_of_pos_of_neg hε H

theorem ev_lin_pos {h m : ℝ} (H : 0 < h ∨ (h = 0 ∧ 0 < m)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < h + ε * m := by
  rcases H with H | ⟨h0, H⟩
  · have hc : Continuous (fun ε : ℝ => h + ε * m) := by fun_prop
    have ht : Filter.Tendsto (fun ε : ℝ => h + ε * m) (𝓝[>] (0 : ℝ)) (𝓝 h) := by
      simpa using (hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))).tendsto
    exact ht.eventually (Ioi_mem_nhds H)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [h0, zero_add]; exact mul_pos hε H

section facts
variable (x : Fin 7 → ℝ³)

end facts

end Minimality.TailBandTies
