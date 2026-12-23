module

public import Minimality.Type24OffOB1R25z

/-!
# Type 24 off-`OB1`: the chord-`03` slide of `0345` on the whole `J64` `5`-valley (job OFF03L)

nopert229 notes/OFFGLW-SPEC.md, notes/RESMAP-OFFOB1.md section OFF03L.

Premises (the valley premises, nothing piece-specific): the `64` tie (`h4`, `h5`), the right angle `hra` at `4`
and `hv3`.  Base view `n03 = |x4 - x3|^2 (x4 - x0) + |x4 - x0|^2 (x4 - x3)`, the in-plane perpendicular of the
chord `03` of `0345`.  Along `n03`: `046`, `346` up, `025`, `235` down, `z6 = z4` the top, `z3 = z0` (all derived,
`off03_core`).  Eight rims by the letters of `012 016 126 236`; the engine is `r25z_faceChordView_slide_cr`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.OSpec

open Minimality.T24.Mer

variable {x : Fin 7 → ℝ³}

/-- The base view: the in-plane perpendicular of the chord `03` of `0345`, pointing to `4`. -/
noncomputable def off03_n (x : Fin 7 → ℝ³) : ℝ³ :=
  ⟪x 4 - x 3, x 4 - x 3⟫ • (x 4 - x 0) + ⟪x 4 - x 0, x 4 - x 0⟫ • (x 4 - x 3)

/-! ## Scalar identities -/

private theorem off03_ids {e4 e5 E : ℝ³} {s t : ℝ} (hE : E = (1 - s) • e4 - t • e5) (hra : ⟪e4, E⟫ = 0) :
    (1 - s) * ⟪e4, e4⟫ = t * ⟪e4, e5⟫ ∧
    ⟪E, E⟫ + (1 - s) * ⟪e4, e4⟫ = t * ⟪e5, s • e4 + t • e5⟫ ∧
    (1 - t) * ⟪E, E⟫ + (1 - s - t) * ⟪e4, e4⟫ = t * ⟪s • e4 + t • e5, (1 - t) • e5 - s • e4⟫ := by
  have hc : ⟪e5, e4⟫ = ⟪e4, e5⟫ := real_inner_comm _ _
  subst hE
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hc] at hra ⊢
  have R1 : (1 - s) * ⟪e4, e4⟫ = t * ⟪e4, e5⟫ := by linarith
  refine ⟨R1, ?_, ?_⟩
  · linear_combination (2 - s) * R1
  · linear_combination (2 - s - 2 * t) * R1

/-- Sign transfer along a line: `N` and `v` both parallel to `L`, `⟪N, v⟫ > 0`, `⟪N, y⟫ < 0` give `⟪v, y⟫ < 0`. -/
private theorem off03_par_sign (L N v y : ℝ³) (hL : 0 < ⟪L, L⟫) (hN : ⟪L, L⟫ • N = ⟪N, L⟫ • L)
    (hv : ⟪L, L⟫ • v = ⟪v, L⟫ • L) (hv0 : v ≠ 0) (hNv : 0 < ⟪N, v⟫) (hNy : ⟪N, y⟫ < 0) : ⟪v, y⟫ < 0 := by
  have a1 : ⟪L, L⟫ * ⟪N, y⟫ = ⟪N, L⟫ * ⟪L, y⟫ := by
    have := congrArg (fun z => ⟪z, y⟫) hN
    simpa only [real_inner_smul_left] using this
  have a2 : ⟪L, L⟫ * ⟪v, y⟫ = ⟪v, L⟫ * ⟪L, y⟫ := by
    have := congrArg (fun z => ⟪z, y⟫) hv
    simpa only [real_inner_smul_left] using this
  have a3 : ⟪L, L⟫ * ⟪N, v⟫ = ⟪N, L⟫ * ⟪v, L⟫ := by
    have := congrArg (fun z => ⟪z, v⟫) hN
    simp only [real_inner_smul_left] at this
    rw [this, real_inner_comm L v]
  have hq : ⟪v, L⟫ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hv
    exact hv0 ((smul_eq_zero.mp hv).resolve_left hL.ne')
  have key : ⟪L, L⟫ * (⟪L, L⟫ * (⟪v, y⟫ * ⟪N, v⟫)) = ⟪L, L⟫ * (⟪v, L⟫ ^ 2 * ⟪N, y⟫) := by
    linear_combination (⟪L, L⟫ * ⟪N, v⟫) * a2 + (⟪v, L⟫ * ⟪L, y⟫) * a3 - ⟪v, L⟫ ^ 2 * a1
  have key2 := mul_left_cancel₀ hL.ne' key
  have hq2 : 0 < ⟪v, L⟫ ^ 2 := by positivity
  have hneg : ⟪L, L⟫ * (⟪v, y⟫ * ⟪N, v⟫) < 0 := by
    rw [key2]; exact mul_neg_of_pos_of_neg hq2 hNy
  have h3 : ⟪v, y⟫ * ⟪N, v⟫ < 0 := by
    by_contra h; push Not at h; linarith only [mul_nonneg hL.le h, hneg]
  by_contra h; push Not at h; linarith only [mul_nonneg h hNv.le, h3]

/-! ## The derived facts at the base view -/

structure Off03Core {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop where
  perp3 : ⟪F.N 3, off03_n x⟫ = 0
  D0 : ⟪x 3 - x 0, off03_n x⟫ = 0
  n_ne : off03_n x ≠ 0
  d2 : ⟪F.N 2, off03_n x⟫ < 0
  d6 : ⟪F.N 6, off03_n x⟫ < 0
  d4 : 0 < ⟪F.N 4, off03_n x⟫
  d8 : 0 < ⟪F.N 8, off03_n x⟫
  lt4 : ∀ q, q ∉ s0x_S24 4 → q ∉ s0x_S24 8 → ⟪x q, off03_n x⟫ < ⟪x 4, off03_n x⟫
  z64 : ⟪x 6, off03_n x⟫ = ⟪x 4, off03_n x⟫
  z04 : ⟪x 0, off03_n x⟫ < ⟪x 4, off03_n x⟫
  z30 : ⟪x 3, off03_n x⟫ = ⟪x 0, off03_n x⟫

set_option maxHeartbeats 1600000 in
theorem off03_core (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) : Off03Core F := by
  obtain ⟨s, t, hs, ht, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hE : x 4 - x 3 = (1 - s) • (x 4 - x 0) - t • (x 5 - x 0) := by
    have : x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) := by abel
    rw [this, hdec]; module
  have hraE : ⟪x 4 - x 0, x 4 - x 3⟫ = 0 := by
    have h1 : x 0 - x 4 = -(x 4 - x 0) := by abel
    have h2 : x 3 - x 4 = -(x 4 - x 3) := by abel
    rw [h1, h2, inner_neg_neg] at hra; exact hra
  have hcomm : ⟪x 4 - x 3, x 4 - x 0⟫ = 0 := by rw [real_inner_comm]; exact hraE
  obtain ⟨R1, Q, P⟩ := off03_ids hE hraE
  have hx53 : x 5 - x 3 = (1 - t) • (x 5 - x 0) - s • (x 4 - x 0) := by
    have : x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) := by abel
    rw [this, hdec]; module
  rw [← hdec, ← hx53] at P
  rw [← hdec] at Q
  have hA : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have hEE : 0 < ⟪x 4 - x 3, x 4 - x 3⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have hC5 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have hK : ⟪x 5 - x 0, x 5 - x 0⟫ ≤ ⟪x 5 - x 0, x 3 - x 0⟫ := by
    have e1 : x 3 - x 0 = (x 3 - x 5) + (x 5 - x 0) := by abel
    rw [e1, inner_add_right]
    have : 0 ≤ ⟪x 5 - x 0, x 3 - x 5⟫ := by
      rw [real_inner_comm (x 3 - x 5) (x 5 - x 0), inner_sub_left]; linarith
    linarith
  have hKpos : 0 < ⟪x 5 - x 0, x 3 - x 0⟫ := lt_of_lt_of_le hC5 hK
  have hPneg : ⟪x 3 - x 0, x 5 - x 3⟫ < 0 := by
    have e1 : x 3 - x 0 = (x 3 - x 5) + (x 5 - x 0) := by abel
    have e2 : x 5 - x 3 = -(x 3 - x 5) := by abel
    have hp : 0 < ⟪x 3 - x 5, x 3 - x 5⟫ :=
      real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
    have hg : 0 ≤ ⟪x 3 - x 5, x 5 - x 0⟫ := by rw [inner_sub_left]; linarith
    rw [e1, e2, inner_add_left, inner_neg_right, inner_neg_right, real_inner_comm (x 3 - x 5) (x 5 - x 0)]
    linarith
  have hNn : ∀ N : ℝ³, ⟪N, off03_n x⟫ =
      ⟪x 4 - x 3, x 4 - x 3⟫ * ⟪N, x 4 - x 0⟫ + ⟪x 4 - x 0, x 4 - x 0⟫ * ⟪N, x 4 - x 3⟫ := by
    intro N; unfold off03_n; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hNE : ∀ N : ℝ³, ⟪N, x 4 - x 3⟫ = (1 - s) * ⟪N, x 4 - x 0⟫ - t * ⟪N, x 5 - x 0⟫ := by
    intro N; rw [hE, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  -- facet inner products
  have n4e : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 0 (by decide), sub_self]
  have n4E : 0 < ⟪F.N 4, x 4 - x 3⟫ := by
    rw [F.inner_sub, F.zero 4 4 (by decide)]; linarith [F.neg 4 3 (by decide)]
  have n8E : ⟪F.N 8, x 4 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 4 (by decide), F.zero 8 3 (by decide), sub_self]
  have n8e : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
    rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]
  have n3e : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide), sub_self]
  have n3E : ⟪F.N 3, x 4 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 3 (by decide), sub_self]
  have n2e : ⟪F.N 2, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
  have n2e5 : ⟪F.N 2, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide), sub_self]
  have n6g : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
    rw [F.inner_sub, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]
  have n6x : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 5 (by decide), sub_self]
  -- the signs along n03
  have hperp3 : ⟪F.N 3, off03_n x⟫ = 0 := by rw [hNn, n3e, n3E]; ring
  have hd4 : 0 < ⟪F.N 4, off03_n x⟫ := by
    rw [hNn, n4e]; linarith only [mul_pos hA n4E]
  have hd8 : 0 < ⟪F.N 8, off03_n x⟫ := by
    rw [hNn, n8E]; linarith only [mul_pos hEE n8e]
  have hd2 : ⟪F.N 2, off03_n x⟫ < 0 := by
    rw [hNn (F.N 2), hNE (F.N 2), n2e5]
    have : ⟪x 4 - x 3, x 4 - x 3⟫ * ⟪F.N 2, x 4 - x 0⟫ +
        ⟪x 4 - x 0, x 4 - x 0⟫ * ((1 - s) * ⟪F.N 2, x 4 - x 0⟫ - t * 0) =
        ⟪F.N 2, x 4 - x 0⟫ * (t * ⟪x 5 - x 0, x 3 - x 0⟫) := by linear_combination ⟪F.N 2, x 4 - x 0⟫ * Q
    rw [this]; exact mul_neg_of_neg_of_pos n2e (mul_pos ht hKpos)
  have hd6 : ⟪F.N 6, off03_n x⟫ < 0 := by
    have h6 : s * ⟪F.N 6, x 4 - x 0⟫ = (1 - t) * ⟪F.N 6, x 5 - x 0⟫ := by
      have e : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
        have : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
        rw [this, hdec]; module
      rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right] at n6x
      linarith
    have key : s * ⟪F.N 6, off03_n x⟫ =
        ⟪F.N 6, x 5 - x 0⟫ * (t * ⟪x 3 - x 0, x 5 - x 3⟫) := by
      rw [hNn (F.N 6), hNE (F.N 6)]
      linear_combination (⟪x 4 - x 3, x 4 - x 3⟫ + ⟪x 4 - x 0, x 4 - x 0⟫ * (1 - s)) * h6 +
        ⟪F.N 6, x 5 - x 0⟫ * P
    have hneg : s * ⟪F.N 6, off03_n x⟫ < 0 := by
      rw [key]; exact mul_neg_of_pos_of_neg n6g (mul_neg_of_pos_of_neg ht hPneg)
    by_contra h; push Not at h; linarith only [mul_nonneg hs.le h, hneg]
  have hn_ne : off03_n x ≠ 0 := by
    intro h; rw [h, inner_zero_right] at hd4; exact lt_irrefl _ hd4
  have hD0 : ⟪x 3 - x 0, off03_n x⟫ = 0 := by
    have : x 3 - x 0 = (x 4 - x 0) - (x 4 - x 3) := by abel
    rw [this, inner_sub_left, hNn (x 4 - x 0), hNn (x 4 - x 3), hraE, hcomm]; ring
  have hz04' : 0 < ⟪x 4 - x 0, off03_n x⟫ := by
    rw [hNn (x 4 - x 0), hraE]; linarith only [mul_pos hEE hA]
  have hz04 : ⟪x 0, off03_n x⟫ < ⟪x 4, off03_n x⟫ := by
    rw [inner_sub_left] at hz04'; linarith
  have hz30 : ⟪x 3, off03_n x⟫ = ⟪x 0, off03_n x⟫ := by
    have := hD0; rw [inner_sub_left] at this; linarith
  have hwE : ⟪x 6 - x 4, x 4 - x 3⟫ = 0 := by rw [hNE, h4, h5]; ring
  have hz64 : ⟪x 6, off03_n x⟫ = ⟪x 4, off03_n x⟫ := by
    have : ⟪x 6 - x 4, off03_n x⟫ = 0 := by rw [hNn (x 6 - x 4), h4, hwE]; ring
    rw [inner_sub_left] at this; linarith
  refine ⟨hperp3, hD0, hn_ne, hd2, hd6, hd4, hd8, ?_, hz64, hz04, hz30⟩
  -- lt4
  intro q hq4 hq8
  have hEw : ⟪x 4 - x 3, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hwE
  have hew : ⟪x 4 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h4
  have hE0 : x 4 - x 3 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have he0 : x 4 - x 0 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have hw0 : x 6 - x 4 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have hL1 : 0 < ⟪cross (x 4 - x 3) (x 6 - x 4), cross (x 4 - x 3) (x 6 - x 4)⟫ :=
    real_inner_self_pos.mpr (r25z_cross_ne hE0 hw0 hEw)
  have hL2 : 0 < ⟪cross (x 4 - x 0) (x 6 - x 4), cross (x 4 - x 0) (x 6 - x 4)⟫ :=
    real_inner_self_pos.mpr (r25z_cross_ne he0 hw0 hew)
  have n8w : ⟪F.N 8, x 6 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 6 (by decide), F.zero 8 4 (by decide), sub_self]
  have n4w : ⟪F.N 4, x 6 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 6 (by decide), F.zero 4 4 (by decide), sub_self]
  have s1 : ⟪x 4 - x 0, x q - x 4⟫ < 0 :=
    off03_par_sign _ (F.N 8) _ _ hL1 (r25z_par n8E n8w) (r25z_par hraE hew) he0 n8e
      (by rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 q hq8])
  have s2 : ⟪x 4 - x 3, x q - x 4⟫ < 0 :=
    off03_par_sign _ (F.N 4) _ _ hL2 (r25z_par n4e n4w) (r25z_par hcomm hEw) hE0 n4E
      (by rw [F.inner_sub, F.zero 4 4 (by decide)]; linarith [F.neg 4 q hq4])
  have : ⟪x q - x 4, off03_n x⟫ < 0 := by
    rw [hNn (x q - x 4), real_inner_comm (x 4 - x 0) (x q - x 4), real_inner_comm (x 4 - x 3) (x q - x 4)]
    have m1 := mul_neg_of_pos_of_neg hEE s1
    have m2 := mul_neg_of_pos_of_neg hA s2
    linarith
  rw [inner_sub_left] at this; linarith

/-! ## Mid, off-facet transversality, distinct depths, far vertex -/

theorem off03_mid {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F) (q : Fin 7) (hq : q ∈ s0x_S24 3)
    (hq0 : q ≠ 0) (hq3 : q ≠ 3) :
    ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧ x q = x 0 + s • (x 3 - x 0) + δ • off03_n x := by
  have hq' : q = 4 ∨ q = 5 := by revert q; decide
  rcases hq' with rfl | rfl
  · exact (chord_middle_iff_facet_signs F (off03_n x) 3 4 8 0 3 4 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hC.perp3).2
      (mul_pos hC.d4 hC.d8)
  · exact (chord_middle_iff_facet_signs F (off03_n x) 3 2 6 0 3 5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hC.perp3).2
      (mul_pos_of_neg_of_neg hC.d2 hC.d6)

theorem off03_hoff {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F) (w : Fin 7)
    (hw : ⟪x w, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫) : ⟪F.N 3, cross (x 3 - x 0) (x w - x 0)⟫ ≠ 0 :=
  r25z_det_ne (ViewGen.N_ne_zero F 3) (ViewGen.sub_ne_zero_of_ne F (by decide)) hC.n_ne (r25z_N3_e F)
    hC.perp3 hC.D0 (by rw [real_inner_comm, inner_sub_left]; exact sub_ne_zero.mpr hw)

/-- The `f3` letters of the three vertices off `0345`. -/
def Off03F3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  F.f 3 (x 2) ≠ F.f 3 (x 6) ∧ F.f 3 (x 1) ≠ F.f 3 (x 2) ∧ F.f 3 (x 1) ≠ F.f 3 (x 6)

private theorem off03_f3 {F : S0xFac 9 s0x_S24 x} (hf : Off03F3 F) (p q : Fin 7) (hpq : p ≠ q)
    (hp : p ∉ s0x_S24 3) (hq : q ∉ s0x_S24 3) : F.f 3 (x p) ≠ F.f 3 (x q) := by
  have h16 : ∀ p : Fin 7, p ∉ s0x_S24 3 → p = 1 ∨ p = 2 ∨ p = 6 := by decide
  rcases h16 p hp with rfl | rfl | rfl <;> rcases h16 q hq with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq
    | exact hf.1
    | exact hf.1.symm
    | exact hf.2.1
    | exact hf.2.1.symm
    | exact hf.2.2
    | exact hf.2.2.symm

theorem off03_lt6 {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F) :
    ⟪x 0, off03_n x⟫ < ⟪x 6, off03_n x⟫ ∧ ⟪x 1, off03_n x⟫ < ⟪x 6, off03_n x⟫ ∧
      ⟪x 2, off03_n x⟫ < ⟪x 6, off03_n x⟫ ∧ ⟪x 3, off03_n x⟫ < ⟪x 6, off03_n x⟫ := by
  have h1 := hC.lt4 1 (by decide) (by decide)
  have h2 := hC.lt4 2 (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hC.z64, hC.z04, hC.z30]

private theorem off03_dist {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F) (h10 : ⟪x 1, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫)
    (h20 : ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫) (h12 : ⟪x 1, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫)
    (p q : Fin 7) (hp : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 6) (hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 6)
    (hpq : p ≠ q) (hn : ¬ ((p = 0 ∧ q = 3) ∨ (p = 3 ∧ q = 0))) : ⟪x p, off03_n x⟫ ≠ ⟪x q, off03_n x⟫ := by
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq
    | exact absurd (Or.inl ⟨rfl, rfl⟩) hn
    | exact absurd (Or.inr ⟨rfl, rfl⟩) hn
    | (intro h; first | linarith | exact h10 (by linarith) | exact h20 (by linarith) | exact h12 (by linarith))

private theorem off03_far {k : ℕ} [NeZero k] (F : S0xFac 9 s0x_S24 x) (r : ZMod k → Fin 7) (a : ZMod k)
    (hinj : Function.Injective r) (hr0 : r a = 0) (hr1 : r (a + 1) = 3)
    (hex : ∃ i, r i ∉ s0x_S24 3)
    (hf : ∀ p q : Fin 7, p ≠ q → p ∉ s0x_S24 3 → q ∉ s0x_S24 3 → F.f 3 (x p) ≠ F.f 3 (x q))
    (hoff : ∀ p, p ∉ s0x_S24 3 → ⟪F.N 3, cross (x 3 - x 0) (x p - x 0)⟫ ≠ 0) :
    ∃ w, r w ∉ s0x_S24 3 ∧
      (∀ m, m ≠ w → r m ∉ s0x_S24 3 → F.f 3 (x (r w)) < F.f 3 (x (r m))) ∧
      (⟪F.N 3, cross (x (r (a + 1)) - x (r a)) (x (r w) - x (r a))⟫ ≠ 0 ∨
        ⟪x (r w) - x (r a), x (r (a + 1)) - x (r a)⟫ < 0 ∨
        ⟪x (r w) - x (r (a + 1)), x (r a) - x (r (a + 1))⟫ < 0) := by
  classical
  obtain ⟨i0, hi0⟩ := hex
  have hne : ((Finset.univ : Finset (ZMod k)).filter (fun i => r i ∉ s0x_S24 3)).Nonempty :=
    ⟨i0, by simp [hi0]⟩
  obtain ⟨w, hwS, hmin⟩ := Finset.exists_min_image _ (fun i => F.f 3 (x (r i))) hne
  have hw : r w ∉ s0x_S24 3 := (Finset.mem_filter.mp hwS).2
  refine ⟨w, hw, ?_, Or.inl ?_⟩
  · intro m hm hmT
    have hle := hmin m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmT⟩)
    exact lt_of_le_of_ne hle (hf _ _ (fun h => hm (hinj h).symm) hw hmT)
  · rw [hr0, hr1]; exact hoff _ hw

/-! ## Unimodality of a cycle without two local maxima -/

private theorem off03_su_gen {k : ℕ} [NeZero k] (z : ZMod k → ℝ) (hadj : ∀ i, z i ≠ z (i + 1))
    (huniq : ∀ i j, i ≠ j → ¬ ((z (i - 1) < z i ∧ z (i + 1) < z i) ∧ (z (j - 1) < z j ∧ z (j + 1) < z j))) :
    Minimality.StrictUnimodal z := by
  refine ⟨hadj, ?_⟩
  obtain ⟨i0, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod k)) z ⟨0, Finset.mem_univ _⟩
  have hmx : ∀ i, z i ≤ z i0 := fun i => hmax i (Finset.mem_univ _)
  have hM : z (i0 - 1) < z i0 ∧ z (i0 + 1) < z i0 := by
    constructor
    · have h1 := hadj (i0 - 1)
      rw [sub_add_cancel] at h1
      exact lt_of_le_of_ne (hmx _) h1
    · exact lt_of_le_of_ne (hmx _) (hadj i0).symm
  rw [Finset.card_eq_one]
  refine ⟨i0, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hi; by_contra hne; exact huniq i i0 hne ⟨hi, hM⟩
  · rintro rfl; exact hM

theorem off03_su4 (z : ZMod 4 → ℝ) (d01 : z 0 ≠ z 1) (d12 : z 1 ≠ z 2) (d23 : z 2 ≠ z 3) (d30 : z 3 ≠ z 0)
    (n02 : ¬ ((z 3 < z 0 ∧ z 1 < z 0) ∧ (z 1 < z 2 ∧ z 3 < z 2)))
    (n13 : ¬ ((z 0 < z 1 ∧ z 2 < z 1) ∧ (z 2 < z 3 ∧ z 0 < z 3))) : Minimality.StrictUnimodal z := by
  obtain ⟨p0, p1, p2, p3, m0, m1, m2, m3⟩ : (0 : ZMod 4) + 1 = 1 ∧ (1 : ZMod 4) + 1 = 2 ∧
      (2 : ZMod 4) + 1 = 3 ∧ (3 : ZMod 4) + 1 = 0 ∧ (0 : ZMod 4) - 1 = 3 ∧ (1 : ZMod 4) - 1 = 0 ∧
      (2 : ZMod 4) - 1 = 1 ∧ (3 : ZMod 4) - 1 = 2 := by decide
  refine off03_su_gen z ?_ ?_
  · intro i
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> simp only [p0, p1, p2, p3]
    · exact d01
    · exact d12
    · exact d23
    · exact d30
  · intro i j hij
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      try exact absurd rfl hij
    all_goals simp only [p0, p1, p2, p3, m0, m1, m2, m3]
    all_goals first
      | exact n02 | exact fun h => n02 h.symm
      | exact n13 | exact fun h => n13 h.symm
      | (rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; linarith)

set_option maxHeartbeats 3200000 in
theorem off03_su5 (z : ZMod 5 → ℝ) (d01 : z 0 ≠ z 1) (d12 : z 1 ≠ z 2) (d23 : z 2 ≠ z 3) (d34 : z 3 ≠ z 4)
    (d40 : z 4 ≠ z 0)
    (n02 : ¬ ((z 4 < z 0 ∧ z 1 < z 0) ∧ (z 1 < z 2 ∧ z 3 < z 2)))
    (n03 : ¬ ((z 4 < z 0 ∧ z 1 < z 0) ∧ (z 2 < z 3 ∧ z 4 < z 3)))
    (n13 : ¬ ((z 0 < z 1 ∧ z 2 < z 1) ∧ (z 2 < z 3 ∧ z 4 < z 3)))
    (n14 : ¬ ((z 0 < z 1 ∧ z 2 < z 1) ∧ (z 3 < z 4 ∧ z 0 < z 4)))
    (n24 : ¬ ((z 1 < z 2 ∧ z 3 < z 2) ∧ (z 3 < z 4 ∧ z 0 < z 4))) : Minimality.StrictUnimodal z := by
  obtain ⟨p0, p1, p2, p3, p4, m0, m1, m2, m3, m4⟩ : (0 : ZMod 5) + 1 = 1 ∧ (1 : ZMod 5) + 1 = 2 ∧
      (2 : ZMod 5) + 1 = 3 ∧ (3 : ZMod 5) + 1 = 4 ∧ (4 : ZMod 5) + 1 = 0 ∧ (0 : ZMod 5) - 1 = 4 ∧
      (1 : ZMod 5) - 1 = 0 ∧ (2 : ZMod 5) - 1 = 1 ∧ (3 : ZMod 5) - 1 = 2 ∧ (4 : ZMod 5) - 1 = 3 := by decide
  refine off03_su_gen z ?_ ?_
  · intro i
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> simp only [p0, p1, p2, p3, p4]
    · exact d01
    · exact d12
    · exact d23
    · exact d34
    · exact d40
  · intro i j hij
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;> try exact absurd rfl hij
    all_goals simp only [p0, p1, p2, p3, p4, m0, m1, m2, m3, m4]
    all_goals first
      | exact n02 | exact fun h => n02 h.symm
      | exact n03 | exact fun h => n03 h.symm
      | exact n13 | exact fun h => n13 h.symm
      | exact n14 | exact fun h => n14 h.symm
      | exact n24 | exact fun h => n24 h.symm
      | (rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; linarith)

theorem off03_ev_cmp (n w a b : ℝ³) (h : ⟪a, n⟫ ≠ ⟪b, n⟫) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (⟪a, n⟫ < ⟪b, n⟫ ∧ ⟪a, n + t • w⟫ < ⟪b, n + t • w⟫) ∨
      (⟪b, n⟫ < ⟪a, n⟫ ∧ ⟪b, n + t • w⟫ < ⟪a, n + t • w⟫) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (r25z_ev_lt (w := w) h).mono fun t ht => Or.inl ⟨h, ht⟩
  · exact (r25z_ev_lt (w := w) h).mono fun t ht => Or.inr ⟨h, ht⟩

theorem off03_dep {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F) (t σ : ℝ) :
    ⟪x 3, off03_n x + t • (σ • (x 3 - x 0))⟫ - ⟪x 0, off03_n x + t • (σ • (x 3 - x 0))⟫ =
      t * σ * ⟪x 3 - x 0, x 3 - x 0⟫ := by
  rw [← inner_sub_left, inner_add_right, hC.D0, real_inner_smul_right, real_inner_smul_right]; ring

/-- **The slide engine for the chord `03` at the base view** (everything but the facet signs of the rim edges
and the depth shape along the slide is derived from `Off03Core` and the letters). -/
theorem off03_slide {k : ℕ} [NeZero k] (hk : 3 ≤ k) {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (h10 : ⟪x 1, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫) (h20 : ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫)
    (h12 : ⟪x 1, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫) (hf : Off03F3 F) (σ : ℝ) (hσ : σ ≠ 0)
    (r : ZMod k → Fin 7) (tn tp sp : ZMod k → Fin 9) (hcert : Minimality.T24.Mer.RimCert 3 r 0 tn tp sp)
    (hr0 : r 0 = 0) (hr1 : r (0 + 1) = 3)
    (hrim : ∀ i, r i = 0 ∨ r i = 1 ∨ r i = 2 ∨ r i = 3 ∨ r i = 6) (hex : ∃ i, r i ∉ s0x_S24 3)
    (hsg : ∀ i, i ≠ 0 → ⟪F.N (tn i), off03_n x⟫ < 0 ∧ 0 < ⟪F.N (tp i), off03_n x⟫)
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), UniOrSep (fun i => x (r i)) (off03_n x + t • (σ • (x 3 - x 0)))) :
    FaceChordView F 3 := by
  have hz' : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      UniOrSep (fun i => x (r i)) (off03_n x + t • (σ • (x (r (0 + 1)) - x (r 0)))) := by
    rw [hr1, hr0]; exact hz
  have hz6 : ∀ p : Fin 7, p ∉ s0x_S24 3 → ⟪x p, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫ := by
    have h16 : ∀ p : Fin 7, p ∉ s0x_S24 3 → p = 1 ∨ p = 2 ∨ p = 6 := by decide
    intro p hp
    rcases h16 p hp with rfl | rfl | rfl
    · exact h10
    · exact h20
    · exact (off03_lt6 hC).1.ne'
  refine r25z_faceChordView_slide_cr hk F 3 (off03_n x) σ r 0 tn tp sp hcert hC.perp3 hsg ?_ ?_ ?_ hσ hz' ?_
  · rw [hr1, hr0]
    exact r25z_cross_ne hC.n_ne (ViewGen.sub_ne_zero_of_ne F (by decide))
      (by rw [real_inner_comm]; exact hC.D0)
  · intro q hq hqr
    rw [hr1, hr0]
    exact off03_mid hC q hq (fun h => hqr 0 (by rw [hr0]; exact h)) (fun h => hqr (0 + 1) (by rw [hr1]; exact h))
  · intro i j hij hp
    refine off03_dist hC h10 h20 h12 (r i) (r j) (hrim i) (hrim j) (fun h => hij (hcert.1 h)) ?_
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hi : i = 0 := hcert.1 (h1.trans hr0.symm)
      have hj : j = 0 + 1 := hcert.1 (h2.trans hr1.symm)
      exact hp (by rw [hi, hj])
    · have hi : i = 0 + 1 := hcert.1 (h1.trans hr1.symm)
      have hj : j = 0 := hcert.1 (h2.trans hr0.symm)
      exact hp (by rw [hi, hj]; exact Finset.pair_comm _ _)
  · exact off03_far F r 0 hcert.1 hr0 hr1 hex (off03_f3 hf) (fun p hp => off03_hoff hC p (hz6 p hp))

/-! ## The four new rims (`5`-cycles and `k = 4` rims through `6`) -/

def off03Rim261 : ZMod 5 → Fin 7 := ![0, 3, 2, 6, 1]
def off03Tn261 : ZMod 5 → Fin 9 := ![3, 6, 5, 5, 0]
def off03Tp261 : ZMod 5 → Fin 9 := ![3, 7, 7, 1, 1]
def off03Sp261 : ZMod 5 → Fin 9 := ![0, 8, 2, 4, 5]
def off03Rim621 : ZMod 5 → Fin 7 := ![0, 3, 6, 2, 1]
def off03Tn621 : ZMod 5 → Fin 9 := ![3, 7, 7, 0, 0]
def off03Tp621 : ZMod 5 → Fin 9 := ![3, 8, 5, 5, 1]
def off03Sp621 : ZMod 5 → Fin 9 := ![0, 6, 4, 2, 5]
def off03Rim26 : ZMod 4 → Fin 7 := ![0, 3, 2, 6]
def off03Tn26 : ZMod 4 → Fin 9 := ![3, 6, 5, 1]
def off03Tp26 : ZMod 4 → Fin 9 := ![3, 7, 7, 4]
def off03Sp26 : ZMod 4 → Fin 9 := ![0, 8, 2, 5]
def off03Rim62 : ZMod 4 → Fin 7 := ![0, 3, 6, 2]
def off03Tn62 : ZMod 4 → Fin 9 := ![3, 7, 7, 2]
def off03Tp62 : ZMod 4 → Fin 9 := ![3, 8, 5, 0]
def off03Sp62 : ZMod 4 → Fin 9 := ![0, 6, 4, 5]

set_option synthInstance.maxSize 1024 in
theorem off03_cert261 : Minimality.T24.Mer.RimCert 3 off03Rim261 0 off03Tn261 off03Tp261 off03Sp261 := by decide
set_option synthInstance.maxSize 1024 in
theorem off03_cert621 : Minimality.T24.Mer.RimCert 3 off03Rim621 0 off03Tn621 off03Tp621 off03Sp621 := by decide
set_option synthInstance.maxSize 1024 in
theorem off03_cert26 : Minimality.T24.Mer.RimCert 3 off03Rim26 0 off03Tn26 off03Tp26 off03Sp26 := by decide
set_option synthInstance.maxSize 1024 in
theorem off03_cert62 : Minimality.T24.Mer.RimCert 3 off03Rim62 0 off03Tn62 off03Tp62 off03Sp62 := by decide
/-- **Rim `0 3 2 1`, slide `σ = -1`** (`126`, `236` up, `012` down, `016` up) unless `z1 < z0 < z2`
(then two local maxima occur, and `off03_fcv_21p` slides the other way). -/
private theorem off03_fcv_21m
    {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (h10 : ⟪x 1, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫) (h20 : ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫)
    (h12 : ⟪x 1, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫) (hf : Off03F3 F)
    (hN0 : ⟪F.N 0, off03_n x⟫ < 0) (hN1 : 0 < ⟪F.N 1, off03_n x⟫) (hN5 : 0 < ⟪F.N 5, off03_n x⟫)
    (hN7 : 0 < ⟪F.N 7, off03_n x⟫)
    (hnb : ⟪x 0, off03_n x⟫ < ⟪x 1, off03_n x⟫ ∨ ⟪x 2, off03_n x⟫ < ⟪x 0, off03_n x⟫) :
    FaceChordView F 3 := by
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  have z3ne : ⟪x 3, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫ := by rw [z30]; exact h20.symm
  have r0 : r25zRim2 0 = 0 := rfl
  have r1 : r25zRim2 1 = 3 := rfl
  have r2 : r25zRim2 2 = 2 := rfl
  have r3 : r25zRim2 3 = 1 := rfl
  refine off03_slide (k := 4) (by norm_num) hC h10 h20 h12 hf (-1 : ℝ) (by norm_num) r25zRim2 r25zTn2 r25zTp2
    r25zSp2 r25z_cert2 rfl (by decide) (by decide) (by decide) ?_ ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hC.d6, hN7⟩
    · exact ⟨hN0, hN5⟩
    · exact ⟨hN0, hN1⟩
  · filter_upwards [self_mem_nhdsWithin, off03_ev_cmp _ ((-1 : ℝ) • (x 3 - x 0)) _ _ z3ne,
      off03_ev_cmp _ ((-1 : ℝ) • (x 3 - x 0)) _ _ h10,
      off03_ev_cmp _ ((-1 : ℝ) • (x 3 - x 0)) _ _ h12] with t ht c1 c2 c3
    have hd := off03_dep hC t (-1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    rcases c1 with ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> rcases c2 with ⟨e2, c2⟩ | ⟨e2, c2⟩ <;>
      rcases c3 with ⟨e3, c3⟩ | ⟨e3, c3⟩ <;> rcases hnb with hnb | hnb <;>
      refine Or.inl (off03_su4 _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3] <;>
      (intro h; linarith)

/-- **Rim `0 3 2 1`, slide `σ = 1`** for `z1 < z0 < z2`. -/
private theorem off03_fcv_21p
    {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (h10 : ⟪x 1, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫) (h20 : ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫)
    (h12 : ⟪x 1, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫) (hf : Off03F3 F)
    (hN0 : ⟪F.N 0, off03_n x⟫ < 0) (hN1 : 0 < ⟪F.N 1, off03_n x⟫) (hN5 : 0 < ⟪F.N 5, off03_n x⟫)
    (hN7 : 0 < ⟪F.N 7, off03_n x⟫)
    (hb1 : ⟪x 1, off03_n x⟫ < ⟪x 0, off03_n x⟫) (hb2 : ⟪x 0, off03_n x⟫ < ⟪x 2, off03_n x⟫) :
    FaceChordView F 3 := by
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have z30 := hC.z30
  have r0 : r25zRim2 0 = 0 := rfl
  have r1 : r25zRim2 1 = 3 := rfl
  have r2 : r25zRim2 2 = 2 := rfl
  have r3 : r25zRim2 3 = 1 := rfl
  refine off03_slide (k := 4) (by norm_num) hC h10 h20 h12 hf (1 : ℝ) one_ne_zero r25zRim2 r25zTn2 r25zTp2
    r25zSp2 r25z_cert2 rfl (by decide) (by decide) (by decide) ?_ ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hC.d6, hN7⟩
    · exact ⟨hN0, hN5⟩
    · exact ⟨hN0, hN1⟩
  · filter_upwards [self_mem_nhdsWithin, r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) hb1,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) (show ⟪x 3, off03_n x⟫ < ⟪x 2, off03_n x⟫ by linarith),
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) (show ⟪x 1, off03_n x⟫ < ⟪x 2, off03_n x⟫ by linarith)]
      with t ht c1 c2 c3
    have hd := off03_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    refine Or.inl (off03_su4 _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3] <;>
      (intro h; linarith)

/-- **Rim `0 3 2 1`** (`126`, `236` up, `012` down, `016` up; no order letter: the slide sign follows the order
of `z0` against `z1`, `z2`). -/
theorem off03_fcv_21
    {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (h10 : ⟪x 1, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫) (h20 : ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫)
    (h12 : ⟪x 1, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫) (hf : Off03F3 F)
    (hN0 : ⟪F.N 0, off03_n x⟫ < 0) (hN1 : 0 < ⟪F.N 1, off03_n x⟫) (hN5 : 0 < ⟪F.N 5, off03_n x⟫)
    (hN7 : 0 < ⟪F.N 7, off03_n x⟫) : FaceChordView F 3 := by
  rcases lt_or_gt_of_ne h10 with a | a <;> rcases lt_or_gt_of_ne h20 with b | b
  · exact off03_fcv_21m hC h10 h20 h12 hf hN0 hN1 hN5 hN7 (Or.inr b)
  · exact off03_fcv_21p hC h10 h20 h12 hf hN0 hN1 hN5 hN7 a b
  · exact off03_fcv_21m hC h10 h20 h12 hf hN0 hN1 hN5 hN7 (Or.inl a)
  · exact off03_fcv_21m hC h10 h20 h12 hf hN0 hN1 hN5 hN7 (Or.inl a)

/-- **Rim `0 3 6 1`** (`126`, `236` down, `012` down, `016` up): slide `σ = 1`. -/
theorem off03_fcv_61
    {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (h10 : ⟪x 1, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫) (h20 : ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫)
    (h12 : ⟪x 1, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫) (hf : Off03F3 F)
    (hN0 : ⟪F.N 0, off03_n x⟫ < 0) (hN1 : 0 < ⟪F.N 1, off03_n x⟫) (hN5 : ⟪F.N 5, off03_n x⟫ < 0) (hN7 : ⟪F.N 7, off03_n x⟫ < 0) : FaceChordView F 3 := by
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  have r0 : r25zRim6 0 = 0 := rfl
  have r1 : r25zRim6 1 = 3 := rfl
  have r2 : r25zRim6 2 = 6 := rfl
  have r3 : r25zRim6 3 = 1 := rfl
  refine off03_slide (k := 4) (by norm_num) hC h10 h20 h12 hf (1 : ℝ) one_ne_zero r25zRim6 r25zTn6 r25zTp6 r25zSp6
    r25z_cert6 rfl (by decide) (by decide) (by decide) ?_ ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hC.d8⟩
    · exact ⟨hN5, hN1⟩
    · exact ⟨hN0, hN1⟩
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l3,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l1,
      off03_ev_cmp _ ((1 : ℝ) • (x 3 - x 0)) _ _ h10]
      with t ht c0 c1 c2
    have hd := off03_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    rcases c2 with ⟨-, c2⟩ | ⟨-, c2⟩ <;>
    refine Or.inl (off03_su4 _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3] <;>
      (intro h; linarith)

/-- **Rim `0 3 2`** (`012` up, `236` up; `1` hidden): slide `σ = 1`. -/
theorem off03_fcv_32
    {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (h10 : ⟪x 1, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫) (h20 : ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫)
    (h12 : ⟪x 1, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫) (hf : Off03F3 F)
    (hN0 : 0 < ⟪F.N 0, off03_n x⟫) (hN7 : 0 < ⟪F.N 7, off03_n x⟫) : FaceChordView F 3 := by
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  have z3ne : ⟪x 3, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫ := by rw [z30]; exact h20.symm
  have r0 : r25zRim32 0 = 0 := rfl
  have r1 : r25zRim32 1 = 3 := rfl
  have r2 : r25zRim32 2 = 2 := rfl
  refine off03_slide (k := 3) (by norm_num) hC h10 h20 h12 hf (1 : ℝ) one_ne_zero r25zRim32 r25zTn32 r25zTp32 r25zSp32
    r25z_cert32 rfl (by decide) (by decide) (by decide) ?_ ?_
  · intro i hi
    rcases r25z_zmod3 i with rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hC.d6, hN7⟩
    · exact ⟨hC.d2, hN0⟩
  · filter_upwards [self_mem_nhdsWithin,
      off03_ev_cmp _ ((1 : ℝ) • (x 3 - x 0)) _ _ z3ne,
      off03_ev_cmp _ ((1 : ℝ) • (x 3 - x 0)) _ _ h20]
      with t ht c0 c1
    have hd := off03_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    rcases c0 with ⟨-, c0⟩ | ⟨-, c0⟩ <;>
    rcases c1 with ⟨-, c1⟩ | ⟨-, c1⟩ <;>
    refine Or.inl (r25z_strictUnimodal_three _ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2] <;>
      (intro h; linarith)

/-- **Rim `0 3 6`** (`016` down, `236` down; `1` hidden): slide `σ = 1`. -/
theorem off03_fcv_36
    {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (h10 : ⟪x 1, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫) (h20 : ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫)
    (h12 : ⟪x 1, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫) (hf : Off03F3 F)
    (hN1 : ⟪F.N 1, off03_n x⟫ < 0) (hN7 : ⟪F.N 7, off03_n x⟫ < 0) : FaceChordView F 3 := by
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  have r0 : r25zRim36 0 = 0 := rfl
  have r1 : r25zRim36 1 = 3 := rfl
  have r2 : r25zRim36 2 = 6 := rfl
  refine off03_slide (k := 3) (by norm_num) hC h10 h20 h12 hf (1 : ℝ) one_ne_zero r25zRim36 r25zTn36 r25zTp36 r25zSp36
    r25z_cert36 rfl (by decide) (by decide) (by decide) ?_ ?_
  · intro i hi
    rcases r25z_zmod3 i with rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hC.d8⟩
    · exact ⟨hN1, hC.d4⟩
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l3,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l0]
      with t ht c0 c1
    have hd := off03_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    refine Or.inl (r25z_strictUnimodal_three _ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2] <;>
      (intro h; linarith)

/-- **Rim `0 3 2 6 1`** (`126` down, `236` up, `012` down, `016` up, `z0 < z1`): slide `σ = -1`. -/
theorem off03_fcv_261
    {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (h10 : ⟪x 1, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫) (h20 : ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫)
    (h12 : ⟪x 1, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫) (hf : Off03F3 F)
    (hN0 : ⟪F.N 0, off03_n x⟫ < 0) (hN1 : 0 < ⟪F.N 1, off03_n x⟫) (hN5 : ⟪F.N 5, off03_n x⟫ < 0) (hN7 : 0 < ⟪F.N 7, off03_n x⟫)
    (h01 : ⟪x 0, off03_n x⟫ < ⟪x 1, off03_n x⟫) : FaceChordView F 3 := by
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  have z3ne : ⟪x 3, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫ := by rw [z30]; exact h20.symm
  have r0 : off03Rim261 0 = 0 := rfl
  have r1 : off03Rim261 1 = 3 := rfl
  have r2 : off03Rim261 2 = 2 := rfl
  have r3 : off03Rim261 3 = 6 := rfl
  have r4 : off03Rim261 4 = 1 := rfl
  refine off03_slide (k := 5) (by norm_num) hC h10 h20 h12 hf (-1 : ℝ) (by norm_num) off03Rim261 off03Tn261 off03Tp261 off03Sp261
    off03_cert261 rfl (by decide) (by decide) (by decide) ?_ ?_
  · intro i hi
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hC.d6, hN7⟩
    · exact ⟨hN5, hN7⟩
    · exact ⟨hN5, hN1⟩
    · exact ⟨hN0, hN1⟩
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 0)) h01,
      off03_ev_cmp _ ((-1 : ℝ) • (x 3 - x 0)) _ _ z3ne,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 0)) l2,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 0)) l1]
      with t ht c0 c1 c2 c3
    have hd := off03_dep hC t (-1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    rcases c1 with ⟨-, c1⟩ | ⟨-, c1⟩ <;>
    refine Or.inl (off03_su5 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3, r4] <;>
      (intro h; linarith)

/-- **Rim `0 3 6 2 1`** (`126` up, `236` down, `012` down, `016` up, `z1 < z0`): slide `σ = 1`. -/
theorem off03_fcv_621
    {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (h10 : ⟪x 1, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫) (h20 : ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫)
    (h12 : ⟪x 1, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫) (hf : Off03F3 F)
    (hN0 : ⟪F.N 0, off03_n x⟫ < 0) (hN1 : 0 < ⟪F.N 1, off03_n x⟫) (hN5 : 0 < ⟪F.N 5, off03_n x⟫) (hN7 : ⟪F.N 7, off03_n x⟫ < 0)
    (h10' : ⟪x 1, off03_n x⟫ < ⟪x 0, off03_n x⟫) : FaceChordView F 3 := by
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  have r0 : off03Rim621 0 = 0 := rfl
  have r1 : off03Rim621 1 = 3 := rfl
  have r2 : off03Rim621 2 = 6 := rfl
  have r3 : off03Rim621 3 = 2 := rfl
  have r4 : off03Rim621 4 = 1 := rfl
  refine off03_slide (k := 5) (by norm_num) hC h10 h20 h12 hf (1 : ℝ) one_ne_zero off03Rim621 off03Tn621 off03Tp621 off03Sp621
    off03_cert621 rfl (by decide) (by decide) (by decide) ?_ ?_
  · intro i hi
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hC.d8⟩
    · exact ⟨hN7, hN5⟩
    · exact ⟨hN0, hN5⟩
    · exact ⟨hN0, hN1⟩
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l3,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l2,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) h10',
      off03_ev_cmp _ ((1 : ℝ) • (x 3 - x 0)) _ _ h12.symm]
      with t ht c0 c1 c2 c3
    have hd := off03_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    rcases c3 with ⟨-, c3⟩ | ⟨-, c3⟩ <;>
    refine Or.inl (off03_su5 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3, r4] <;>
      (intro h; linarith)

/-- **Rim `0 3 2 6`** (`126` down, `236` up, `016` down): slide `σ = -1`. -/
theorem off03_fcv_26
    {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (h10 : ⟪x 1, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫) (h20 : ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫)
    (h12 : ⟪x 1, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫) (hf : Off03F3 F)
    (hN1 : ⟪F.N 1, off03_n x⟫ < 0) (hN5 : ⟪F.N 5, off03_n x⟫ < 0) (hN7 : 0 < ⟪F.N 7, off03_n x⟫) : FaceChordView F 3 := by
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  have z3ne : ⟪x 3, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫ := by rw [z30]; exact h20.symm
  have r0 : off03Rim26 0 = 0 := rfl
  have r1 : off03Rim26 1 = 3 := rfl
  have r2 : off03Rim26 2 = 2 := rfl
  have r3 : off03Rim26 3 = 6 := rfl
  refine off03_slide (k := 4) (by norm_num) hC h10 h20 h12 hf (-1 : ℝ) (by norm_num) off03Rim26 off03Tn26 off03Tp26 off03Sp26
    off03_cert26 rfl (by decide) (by decide) (by decide) ?_ ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hC.d6, hN7⟩
    · exact ⟨hN5, hN7⟩
    · exact ⟨hN1, hC.d4⟩
  · filter_upwards [self_mem_nhdsWithin,
      off03_ev_cmp _ ((-1 : ℝ) • (x 3 - x 0)) _ _ z3ne,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 0)) l2,
      r25z_ev_lt (w := (-1 : ℝ) • (x 3 - x 0)) l0]
      with t ht c0 c1 c2
    have hd := off03_dep hC t (-1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    rcases c0 with ⟨-, c0⟩ | ⟨-, c0⟩ <;>
    refine Or.inl (off03_su4 _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3] <;>
      (intro h; linarith)

/-- **Rim `0 3 6 2`** (`126` up, `236` down, `012` up): slide `σ = 1`. -/
theorem off03_fcv_62
    {F : S0xFac 9 s0x_S24 x} (hC : Off03Core F)
    (h10 : ⟪x 1, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫) (h20 : ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫)
    (h12 : ⟪x 1, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫) (hf : Off03F3 F)
    (hN0 : 0 < ⟪F.N 0, off03_n x⟫) (hN5 : 0 < ⟪F.N 5, off03_n x⟫) (hN7 : ⟪F.N 7, off03_n x⟫ < 0) : FaceChordView F 3 := by
  have hee : 0 < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  obtain ⟨l0, l1, l2, l3⟩ := off03_lt6 hC
  have z30 := hC.z30
  have r0 : off03Rim62 0 = 0 := rfl
  have r1 : off03Rim62 1 = 3 := rfl
  have r2 : off03Rim62 2 = 6 := rfl
  have r3 : off03Rim62 3 = 2 := rfl
  refine off03_slide (k := 4) (by norm_num) hC h10 h20 h12 hf (1 : ℝ) one_ne_zero off03Rim62 off03Tn62 off03Tp62 off03Sp62
    off03_cert62 rfl (by decide) (by decide) (by decide) ?_ ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hC.d8⟩
    · exact ⟨hN7, hN5⟩
    · exact ⟨hC.d2, hN0⟩
  · filter_upwards [self_mem_nhdsWithin,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l3,
      r25z_ev_lt (w := (1 : ℝ) • (x 3 - x 0)) l2,
      off03_ev_cmp _ ((1 : ℝ) • (x 3 - x 0)) _ _ h20]
      with t ht c0 c1 c2
    have hd := off03_dep hC t (1 : ℝ)
    have htp : 0 < t * ⟪x 3 - x 0, x 3 - x 0⟫ := mul_pos ht hee
    rcases c2 with ⟨-, c2⟩ | ⟨-, c2⟩ <;>
    refine Or.inl (off03_su4 _ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      simp only [r0, r1, r2, r3] <;>
      (intro h; linarith)


/-! ## The Let Prop, the region theorem, the cut -/

/-- The letters of the chord-`03` slide on the `J64` `5`-valley: the `≠` letters of `x 1`, `x 2` against `x 0`
along `n03` and the `f3` letters of `1`, `2`, `6`, and per rim the facet letters of `012 016 126 236` (the
other facet signs and `z6 = z4` are derived in `off03_core`). -/
def Off03Let {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  (⟪x 1, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫ ∧ ⟪x 2, off03_n x⟫ ≠ ⟪x 0, off03_n x⟫ ∧
      ⟪x 1, off03_n x⟫ ≠ ⟪x 2, off03_n x⟫ ∧ Off03F3 F) ∧
    ((0 < ⟪F.N 5, off03_n x⟫ ∧ 0 < ⟪F.N 7, off03_n x⟫ ∧ ⟪F.N 0, off03_n x⟫ < 0 ∧
        0 < ⟪F.N 1, off03_n x⟫) ∨
      (⟪F.N 5, off03_n x⟫ < 0 ∧ ⟪F.N 7, off03_n x⟫ < 0 ∧ ⟪F.N 0, off03_n x⟫ < 0 ∧
        0 < ⟪F.N 1, off03_n x⟫) ∨
      (0 < ⟪F.N 0, off03_n x⟫ ∧ 0 < ⟪F.N 7, off03_n x⟫) ∨
      (⟪F.N 1, off03_n x⟫ < 0 ∧ ⟪F.N 7, off03_n x⟫ < 0) ∨
      (⟪F.N 5, off03_n x⟫ < 0 ∧ 0 < ⟪F.N 7, off03_n x⟫ ∧ ⟪F.N 0, off03_n x⟫ < 0 ∧
        0 < ⟪F.N 1, off03_n x⟫ ∧ ⟪x 0, off03_n x⟫ < ⟪x 1, off03_n x⟫) ∨
      (0 < ⟪F.N 5, off03_n x⟫ ∧ ⟪F.N 7, off03_n x⟫ < 0 ∧ ⟪F.N 0, off03_n x⟫ < 0 ∧
        0 < ⟪F.N 1, off03_n x⟫ ∧ ⟪x 1, off03_n x⟫ < ⟪x 0, off03_n x⟫) ∨
      (⟪F.N 5, off03_n x⟫ < 0 ∧ 0 < ⟪F.N 7, off03_n x⟫ ∧ ⟪F.N 1, off03_n x⟫ < 0) ∨
      (0 < ⟪F.N 5, off03_n x⟫ ∧ ⟪F.N 7, off03_n x⟫ < 0 ∧ 0 < ⟪F.N 0, off03_n x⟫))

/-- [PROVED] **`OFF03L`: on the `J64` `5`-valley (the `64` tie, the right angle at `4`, `hv3`) the letters
`Off03Let` give `FaceChordView F 3`** (the chord-`03` slide of `0345` at the view `n03`; eight rims). -/
theorem off03_faceChordView (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) (hL : Off03Let F) : FaceChordView F 3 := by
  have hC := off03_core F h4 h5 hra hv3
  obtain ⟨⟨h10, h20, h12, hf⟩, hR⟩ := hL
  rcases hR with ⟨a5, a7, a0, a1⟩ | ⟨a5, a7, a0, a1⟩ | ⟨a0, a7⟩ | ⟨a1, a7⟩ |
    ⟨a5, a7, a0, a1, a01⟩ | ⟨a5, a7, a0, a1, a10⟩ | ⟨a5, a7, a1⟩ | ⟨a5, a7, a0⟩
  · exact off03_fcv_21 hC h10 h20 h12 hf a0 a1 a5 a7
  · exact off03_fcv_61 hC h10 h20 h12 hf a0 a1 a5 a7
  · exact off03_fcv_32 hC h10 h20 h12 hf a0 a7
  · exact off03_fcv_36 hC h10 h20 h12 hf a1 a7
  · exact off03_fcv_261 hC h10 h20 h12 hf a0 a1 a5 a7 a01
  · exact off03_fcv_621 hC h10 h20 h12 hf a0 a1 a5 a7 a10
  · exact off03_fcv_26 hC h10 h20 h12 hf a1 a5 a7
  · exact off03_fcv_62 hC h10 h20 h12 hf a0 a5 a7

/-- [PROVED] **Off a face chord, `Off03Let` fails on the valley**. -/
private theorem off03_not_let (F : S0xFac 9 s0x_S24 x) (hA : ¬ Gen.AnyFaceChord F)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) : ¬ Off03Let F :=
  fun hL => hA ⟨3, off03_faceChordView F h4 h5 hra hv3 hL⟩

/-- **`Off03Cut`**: on the `J64` `5`-valley the chord-`03` slide letters fail.  Only the four valley premises
are used (`h4`, `h5`, the right angle at `4`, `hv3`). -/
def Off03Cut {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
    ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫ → ¬ Off03Let F

/-- [PROVED] **On the hole, `Off03Cut` holds on both sides** (`F` and, through `π24`, `sym24 F`). -/
theorem off03Cut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F) :
    Off03Cut F ∧ Off03Cut (Sym.sym24 F) := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  refine ⟨fun h4 h5 hra hv3 => off03_not_let F hA h4 h5 hra hv3, ?_⟩
  intro h4 h5 hra hv3 hL
  exact hA ⟨_, faceChordView_sym F (off03_faceChordView (Sym.sym24 F) h4 h5 hra hv3 hL)⟩

end Minimality.T24.OSpec
