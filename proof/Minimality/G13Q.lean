module

public import Minimality.G13Tie

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13Q: A366 Section 1, `q > 1` on `BoxR3 /\ LC012Fail(mirror)` (and `r > 1`, C2, C3)

Pure real lemmas first (`hX_pos`, `id_q`, `r_gt_one_pure`, `h3_lt_one_pure`), then frame forms.
Everything is proved at the point `y` (the mirror side of A366); `q_gt_one_of_boxR3_fail` is `y = x ∘ pi24`.
-/

namespace Minimality.G13Q

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails6 Minimality.ChainTails13
  Minimality.ViewA Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.W7Circle
  Minimality.G13Generic Minimality.G13Kill Minimality.G13Assembly2 Minimality.G13Tie

/-- A 4-cycle `(u, v, w, z)` is alternating in either direction (the shape of every `LC012Fail` quad). -/
def Alt4Q (u v w z : ℝ) : Prop :=
  (u < v ∧ w < v ∧ w < z ∧ u < z) ∨ (v < u ∧ v < w ∧ z < w ∧ z < u)

/-- The five quads of the rim `2,5,3,4,6` (heights `h2..h6`). -/
def Q012 (h2 h3 h4 h5 h6 : ℝ) : Prop :=
  Alt4Q h2 h3 h4 h6 ∨ Alt4Q h2 h5 h3 h6 ∨ Alt4Q h2 h5 h3 h4 ∨ Alt4Q h2 h5 h4 h6 ∨ Alt4Q h5 h3 h4 h6

/-! ### Pure real lemmas -/

/-- `[ID-H45']` (A366), in the `y` labelling: `f (1 - h4) - c (1 - h5) = f (o5 c - (a + b - 1)) > 0`. -/
theorem hX_pos {a b c d e f o5 h4 h5 mu : ℝ} (hf : 0 < f)
    (he5 : d + e - o5 * f = 1) (hl : a + b - o5 * c < 1)
    (hh4 : h4 = a + b - c * mu) (hh5 : h5 = d + e - f * mu) :
    0 < f * (1 - h4) - c * (1 - h5) := by
  have : f * (1 - h4) - c * (1 - h5) = f * (o5 * c - (a + b - 1)) := by
    rw [hh4, hh5]; linear_combination c * he5
  rw [this]; exact mul_pos hf (by linarith)

/-- `[ID-Q-GT-1]` (A366), in the `y` labelling. -/
theorem id_q {c f r s t h3 h4 h5 : ℝ} (hr : r = s * c + t * f)
    (hL : h3 - 1 = s * (h4 - 1) + t * (h5 - 1)) :
    f * (h3 - h4) = (1 - s) * (f * (1 - h4) - c * (1 - h5)) + (c - r) * (1 - h5) := by
  linear_combination f * hL + (1 - h5) * hr

theorem alt_a {s t h3 h4 h5 : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hL : h3 - 1 = s * (h4 - 1) + t * (h5 - 1)) (h1 : 1 ≤ h3) (h34 : h3 < h4) (h35 : h3 < h5) :
    False := by
  nlinarith [mul_pos hs (sub_pos.mpr h34), mul_pos ht (sub_pos.mpr h35),
    mul_nonneg (sub_pos.mpr hst).le (sub_nonneg.mpr h1)]

theorem alt_a2 {s t h3 h4 h5 : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hL : h3 - 1 = s * (h4 - 1) + t * (h5 - 1)) (h4' : h4 < 1) (h5' : h5 < 1)
    (h43 : h4 < h3) (h53 : h5 < h3) : False := by
  have h3' : h3 < 1 := by nlinarith
  nlinarith [mul_pos hs (sub_pos.mpr h43), mul_pos ht (sub_pos.mpr h53),
    mul_pos (sub_pos.mpr hst) (sub_pos.mpr h3')]

/-- Key step (`r <= 1` world): `h3 < h4` together with `h3 < 1` or `h3 < h5` is impossible. -/
theorem key34 {c f r s t h3 h4 h5 : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hf : 0 < f)
    (hr : r = s * c + t * f) (hcr : r < c) (hs1 : s < 1)
    (hX : 0 < f * (1 - h4) - c * (1 - h5))
    (hL : h3 - 1 = s * (h4 - 1) + t * (h5 - 1)) (h34 : h3 < h4) (hh : h3 < 1 ∨ h3 < h5) :
    False := by
  have hid := id_q hr hL
  by_cases h5le : h5 ≤ 1
  · have : 0 ≤ (c - r) * (1 - h5) := mul_nonneg (by linarith) (by linarith)
    have : 0 < (1 - s) * (f * (1 - h4) - c * (1 - h5)) := mul_pos (by linarith) hX
    nlinarith
  · push Not at h5le
    by_cases h4le : h4 ≤ 1
    · nlinarith [mul_pos ht (sub_pos.mpr h5le), mul_nonneg (sub_pos.mpr hs1).le (sub_nonneg.mpr h4le)]
    · push Not at h4le
      rcases hh with h31 | h35
      · nlinarith [mul_pos hs (sub_pos.mpr h4le), mul_pos ht (sub_pos.mpr h5le)]
      · rcases le_total h4 h5 with h45 | h54
        · nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h45), mul_pos (sub_pos.mpr hst) (sub_pos.mpr h4le),
            mul_pos ht (sub_pos.mpr h5le)]
        · nlinarith [mul_nonneg ht.le (sub_nonneg.mpr h54), mul_pos (sub_pos.mpr hst) (sub_pos.mpr h5le),
            mul_pos hs (sub_pos.mpr h4le)]

/-- **A366 sec. 1 core, pure:** `r <= 1` is impossible on a quad failure when `c > 1`, `f <= r`, and
`not (h5 < 1 /\ h5 < h3)`.  (`h2 = 1`, `h6 = -mu`.) -/
theorem r_gt_one_pure {a b c d e f r s t o5 h3 h4 h5 mu : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hf : 0 < f) (hd : 0 < d) (he : 0 < e)
    (hc : 1 < c) (hfr : f ≤ r) (hr : r = s * c + t * f)
    (he5 : d + e - o5 * f = 1) (hl : a + b - o5 * c < 1) (hmu : 0 ≤ mu)
    (hh4 : h4 = a + b - c * mu) (hh5 : h5 = d + e - f * mu)
    (hL : h3 - 1 = s * (h4 - 1) + t * (h5 - 1))
    (hK : ¬ (h5 < 1 ∧ h5 < h3)) (hD : Q012 1 h3 h4 h5 (-mu)) : 1 < r := by
  by_contra hr1
  push Not at hr1
  have hcr : r < c := by linarith
  have hs1 : s < 1 := by nlinarith [mul_pos ht hf]
  have hX := hX_pos hf he5 hl hh4 hh5
  have hf1 : f ≤ 1 := by linarith
  have h56 : -mu < h5 := by rw [hh5]; nlinarith [mul_nonneg hmu (sub_nonneg.mpr hf1)]
  have hfc : f < c := by linarith
  unfold Q012 Alt4Q at hD
  rcases hD with (⟨_, _, _, h⟩ | ⟨h1, h2, h3', h4'⟩) | (⟨_, _, _, h⟩ | ⟨h1, h2, h3', h4'⟩) |
    (⟨h1, h2, h3', h4'⟩ | ⟨h1, h2, h3', h4'⟩) | (⟨h1, h2, h3', h4'⟩ | ⟨h1, h2, h3', h4'⟩) |
    (⟨h1, h2, h3', h4'⟩ | ⟨h1, h2, h3', h4'⟩)
  · linarith
  · exact key34 hs ht hst hf hr hcr hs1 hX hL h2 (Or.inl h1)
  · linarith
  · exact hK ⟨h1, h2⟩
  · exact alt_a hs ht hst hL (by nlinarith [mul_pos hs (sub_pos.mpr h4'), mul_pos ht (sub_pos.mpr h1)]) h3' h2
  · exact alt_a2 hs ht hst hL h4' h1 h3' h2
  · linarith
  · nlinarith [mul_pos hf (sub_pos.mpr h2), mul_pos (sub_pos.mpr hfc) (sub_pos.mpr h1)]
  · linarith
  · exact key34 hs ht hst hf hr hcr hs1 hX hL h2 (Or.inr h1)

/-- **A366 C2, pure:** `h3 < 1` and `h6 < h4` on any quad failure, given `not (h5 < 1 /\ h5 < h3)`. -/
theorem h3_lt_one_pure {s t h3 h4 h5 mu : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (hmu : 0 ≤ mu)
    (hL : h3 - 1 = s * (h4 - 1) + t * (h5 - 1))
    (hK : ¬ (h5 < 1 ∧ h5 < h3)) (hD : Q012 1 h3 h4 h5 (-mu)) : h3 < 1 ∧ -mu < h4 := by
  unfold Q012 Alt4Q at hD
  constructor
  · by_contra h31
    push Not at h31
    have h51 : 1 ≤ h5 := by
      by_contra h; push Not at h; exact hK ⟨h, by linarith⟩
    rcases hD with (⟨_, _, _, h⟩ | ⟨h1, h2, h3', h4'⟩) | (⟨_, _, _, h⟩ | ⟨h1, h2, h3', h4'⟩) |
      (⟨h1, h2, h3', h4'⟩ | ⟨h1, h2, h3', h4'⟩) | (⟨h1, h2, h3', h4'⟩ | ⟨h1, h2, h3', h4'⟩) |
      (⟨h1, h2, h3', h4'⟩ | ⟨h1, h2, h3', h4'⟩)
    · linarith
    · linarith
    · linarith
    · linarith
    · exact alt_a hs ht hst hL h31 h3' h2
    · linarith
    · linarith
    · linarith
    · linarith
    · exact alt_a hs ht hst hL h31 h2 h1
  · by_contra h46
    push Not at h46
    rcases hD with (⟨_, _, _, h⟩ | ⟨h1, h2, h3', h4'⟩) | (⟨_, _, _, h⟩ | ⟨h1, h2, h3', h4'⟩) |
      (⟨h1, h2, h3', h4'⟩ | ⟨h1, h2, h3', h4'⟩) | (⟨h1, h2, h3', h4'⟩ | ⟨h1, h2, h3', h4'⟩) |
      (⟨h1, h2, h3', h4'⟩ | ⟨h1, h2, h3', h4'⟩)
    · linarith
    · linarith
    · linarith
    · exact hK ⟨h1, h2⟩
    · linarith
    · exact hK ⟨h1, h2⟩
    · linarith
    · linarith
    · exact hK ⟨by linarith, h1⟩
    · linarith

/-! ### Frame forms -/

theorem hfr_of_core {x : Fin 7 → ℝ³} {s t : ℝ}
    (hch : Chamber24 x s t) : Yf x 5 2 ≤ Yf x 3 2 := by
  have := hch.noCell.1.2.2.2.2.1
  have hq := hch.cham.qc
  simp only [Minimality.NoCell24.cfgY, Minimality.NoCell24.Cfg.r] at this
  simp only [Yf]; linarith

/-- Fail inside `BoxL3`: forces `N7.V < 0` and a quad failure. -/
theorem fail_in_boxL3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hB : BoxL3 x F)
    (hF : LC012Fail x F) :
    ⟪F.N 7, V012 x⟫ < 0 ∧ Q012 (h012 x 2) (h012 x 3) (h012 x 4) (h012 x 5) (h012 x 6) := by
  obtain ⟨h4, h7⟩ := hB
  rw [lc012Fail_iff] at hF
  simp only at hF
  unfold Q012
  rcases hF with ⟨_, _, _, a7, _, hq⟩ | ⟨_, _, _, a7, _⟩ | ⟨_, _, _, a7, _⟩ | ⟨_, _, _, a7, _, hq⟩ |
    ⟨_, a4, _⟩ | ⟨_, a4, _⟩ | ⟨_, _, _, a7, _, hq⟩ | ⟨_, a4, _⟩
  · exact ⟨a7, Or.inl hq⟩
  · linarith
  · linarith
  · exact ⟨a7, Or.inr (Or.inl hq)⟩
  · linarith
  · linarith
  · refine ⟨a7, ?_⟩
    rcases hq with q1 | q2 | q3 | q4 | q5
    · exact Or.inr (Or.inr (Or.inl q1))
    · exact Or.inr (Or.inl q2)
    · exact Or.inr (Or.inr (Or.inr (Or.inl q3)))
    · exact Or.inl q4
    · exact Or.inr (Or.inr (Or.inr (Or.inr q5)))
  · linarith

/-- **C1 (A366 sec. 1), at `y`:** `BoxL3 /\ LC012Fail` gives `r > 1`. -/
theorem r_gt_one_of_boxL3_fail {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hB : BoxL3 x F) (hF : LC012Fail x F) : 1 < Yf x 3 2 := by
  obtain ⟨h7, hQ⟩ := fail_in_boxL3 F hB hF
  have hc1 := c_gt_one_of_fail F hCR ⟨hB.1, h7⟩ hF
  have hch := chamber24_of_hole hCR
  have hfr := hfr_of_core hch
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have hMne : M22_012 x ≠ 0 := by
    obtain ⟨_, _, hM22, _⟩ := v012_pos_of_ob1 F hO
    rw [M22_012_eq]; exact hM22.ne'
  obtain ⟨h0, h2, h6⟩ := h012_026 F hMne
  obtain ⟨_, _, _, hmu⟩ := v012_pos_of_ob1 F hO
  have hmu_nn : 0 ≤ mu012 x := by rw [mu012_eq]; exact hmu
  have hL := h012_L F hMne hx3
  rw [h2] at hL
  rw [h2, h6] at hQ
  have hc := hch.cham
  exact r_gt_one_pure (a := Yf x 4 0) (b := Yf x 4 1) (c := Yf x 4 2) (d := Yf x 5 0)
    (e := Yf x 5 1) (f := Yf x 5 2) (s := s) (t := t)
    (o5 := omega5 x) (mu := mu012 x) hs ht hch.hst hc.pc5 hc.pa5 hc.pb5 hc1 hfr hc.qc hc.e5
    hc.l025_4 hmu_nn (h012_eq F hMne 4) (h012_eq F hMne 5) (by linarith)
    (no_h5_lt_h3_at F hMne hx3 hch hfr) hQ

/-- **C2 (A366 sec. 1):** `BoxL3 /\ LC012Fail` gives `h3 < 1` and `h6 < h4` (heights at `V012`). -/
theorem h3_lt_one_of_boxL3_fail {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hB : BoxL3 x F) (hF : LC012Fail x F) :
    h012 x 3 < 1 ∧ h012 x 6 < h012 x 4 := by
  obtain ⟨_, hQ⟩ := fail_in_boxL3 F hB hF
  have hch := chamber24_of_hole hCR
  have hfr := hfr_of_core hch
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have hMne : M22_012 x ≠ 0 := by
    obtain ⟨_, _, hM22, _⟩ := v012_pos_of_ob1 F hO
    rw [M22_012_eq]; exact hM22.ne'
  obtain ⟨h0, h2, h6⟩ := h012_026 F hMne
  obtain ⟨_, _, _, hmu⟩ := v012_pos_of_ob1 F hO
  have hmu_nn : 0 ≤ mu012 x := by rw [mu012_eq]; exact hmu
  have hL := h012_L F hMne hx3
  rw [h2] at hL
  rw [h2, h6] at hQ
  rw [h6]
  exact h3_lt_one_pure hs ht hch.hst hmu_nn hL (no_h5_lt_h3_at F hMne hx3 hch hfr) hQ

/-- Mirror coordinates (copy of the private `ChainTails.yf_pi24_swapQ`). -/
theorem yf_pi24_swapQ {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (u v : Fin 7)
    (huv : (x ∘ pi24) u = x v) :
    Yf (x ∘ pi24) u 0 = Yf x v 0 ∧ Yf (x ∘ pi24) u 1 = Yf x v 2 ∧
    Yf (x ∘ pi24) u 2 = Yf x v 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hE' := Minimality.T24.TailCerts.frameE_det_ne_of_fac (sym24 F)
  have hu' := Minimality.Frame.frame_eq (x ∘ pi24) 1 0 2 6 hE' u
  have hv := Minimality.Frame.frame_eq x 1 0 2 6 hE v
  have hemb : Minimality.RimCell.emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) u) =
      Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x v) := by
    have h1x : (x ∘ pi24) 1 = x 1 := rfl
    rw [huv, h1x] at hu'
    exact add_left_cancel (hu'.symm.trans hv)
  have hmul : Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) u) =
      Matrix.mulVec (frameE x 1 0 2 6) (Yf x v) := congrArg WithLp.ofLp hemb
  let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) u 0, Yf (x ∘ pi24) u 2, Yf (x ∘ pi24) u 1]
  have hz : Matrix.mulVec (frameE x 1 0 2 6) z =
      Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) u) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
      Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  have hzu : z = Yf x v := by
    have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
    have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
  exact ⟨congrFun hzu 0, congrFun hzu 2, congrFun hzu 1⟩

/-- **A366 sec. 1 (main): `q > 1`** on `BoxR3 /\ LC012Fail(mirror)`. -/
theorem q_gt_one_of_boxR3_fail {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hB : BoxR3 x F) (hF : LC012Fail (x ∘ pi24) (sym24 F)) :
    1 < Yf x 3 1 := by
  have hR : ¬ IsRupert (univ.image x) := fun h => hCR.2.2.2.2.2.2.2 (Or.inl h)
  have := r_gt_one_of_boxL3_fail (coreRest_mirror hCR hR) hB hF
  rwa [(yf_pi24_swapQ F 3 3 rfl).2.2] at this

/-- **C3:** `BoxR3 /\ LC012Fail(mirror)` gives `h'3 < 1` and `h'6 < h'4` at the mirror `V012`
(= `h'3(V016) < 1`, `h'5(V016) > h'2(V016)` in A366 labels). -/
theorem h3_lt_one_of_boxR3_fail {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hB : BoxR3 x F) (hF : LC012Fail (x ∘ pi24) (sym24 F)) :
    h012 (x ∘ pi24) 3 < 1 ∧ h012 (x ∘ pi24) 6 < h012 (x ∘ pi24) 4 := by
  have hR : ¬ IsRupert (univ.image x) := fun h => hCR.2.2.2.2.2.2.2 (Or.inl h)
  exact h3_lt_one_of_boxL3_fail (coreRest_mirror hCR hR) hB hF

end Minimality.G13Q
