module

public import Minimality.QuadFacets
public import Minimality.SlideDS

@[expose] public section

/-!
# Type 08: `R_d` is Rupert

Lemma H of the addendum closes a one-circle closing `K_v` that has a horizontal double
normal perpendicular to its only realizing face `F_j` by sliding along the other face
`F_k`: at the views `u′_η` of `F_k`'s great circle the middle `m` of `F_j` pokes out
and the rim is the five-corner rim `v m f g_f g_v`.  When that rim is two-peaked
(the open piece `R_d` of type (d): the far edge `g = [g_v, g_f]` is parallel to `F_j`)
Theorem 7.3 does not apply, but A.10 shows that the rim is still first-order free for
all small `η > 0`, from one explicit slot-weight certificate of the `η → 0` limit system
(Lemma R2).  Here that certificate becomes a motion `(ω, τ)` that is strictly inward at
every slot (`TiltCert`) at a view exactly in `F_k`'s plane, and `isRupert_of_chords`
(Proposition 8.8 with `F_k`'s middles) concludes.

*Coordinates* (as in A.10): `v` is the origin, the depth `t` is the second coordinate
(the view `u₀` along the axle is `(0, 1, 0)`), `F_j` is the plane `ν = 0` (third
coordinate), `m = (s_m, t_m, 0)`, `f = (s_f, t_f, 0)`, `g_v = (s₁, t₁, −h)`,
`g_f = (s₂, t₂, −h)` with `h > 0`.  The view is `u₀ + κ (s₁, 0, −h)`, in the plane of
`F_k` (through the axle and `g_v`).  With `ρ = (s₂ − s₁) / (t₂ − t₁)` (the inverse slope
of `g`), `s₀ = s₁ − ρ t₁` and `D(P) = s_P − s₀ − ρ t_P`, the hypotheses (H1)–(H4) of
Lemma R0 read: `t_m, t₁ > 0 > t_f, t₂` (H1); `σ_mf < σ_g` (H2); `D(v) > 0 > D(f)` (H4);
(H3) is not needed beyond (H4).

* `rd_limit_cert` (**Lemma R2**): the ten slot weights of the limit system are positive
  for one choice of the certificate's parameters (`t* = −θ`, `δ = θ`, `λ = −ρ M`, with
  `M` balancing the two slots of `[m, f]`).
* `eventually_det3_lin`, `eventually_slot`: a slot test along the tilt,
  `det3 e (V₀ + κ V₁) (u₀ + κ u₁)`, is positive for small `κ > 0` if its value at `0` is
  positive (side slots), or zero with a positive first-order term (top and bottom slots:
  the limit system's weight).  This replaces the paper's rescaled limit (Lemma R1).
* `isRupert_rd_std` (**Theorem R**, in the coordinates above): the point set is Rupert.
  The motion is `ω = (κ h (ρ − M), κ h (1 + ρ M), ρ M)`,
  `τ = (−ρ M θ, 0, κ h (s₀ + θ − M θ))`; the middles of `F_k` (the other end `w` of the
  axle, and `F_k`'s other vertices) are given by their coordinates in `F_k`'s plane;
  every other point is strictly hidden at `u₀` (`RdHidden`).  `η` is not uniform: the
  statement is "for all small `κ > 0`", obtained from `Filter.Eventually`.
* `isRupert_rd`: the same for any orthonormal frame `S, T, N` (`IsFrame`, either
  orientation), by the isometry to the coordinates above (`isRupert_of_frame_image`,
  `RdHidden.frame`); `isRupert_of_rdRim`: with the view along an edge vector `e` and the
  conditions bundled as `RdRim`.
* The two type-08 closings of A.10's table: `isRupert_quad_edge_middle_rd` (N2–`K_c`,
  rim `c 2 b c' b'`, circle `a'b'c`; the hidden `a` lies strictly inside a triangle of the
  rim, `rdHidden_quad_edge`) and `isRupert_t4b_rd` (T4–`K_b`, rim `b a' c b' c'`, circle
  `Q_ab` with the middles `2`, `a`).  `Type08Gen.slideN2c`, `slideT4b` accept `R_d` as a
  third alternative (`RdCond`, via Lemma R0).

(H1)–(H4) are hypotheses here (`RdRim`); Lemma R0, that they hold on `R_d` off `Σ`, is
`Type08R0.lean` (`rdRim_of_R0`).
-/

namespace Minimality

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter

/-- A point of `ℝ³` by its coordinates. -/
noncomputable def pt (a b c : ℝ) : ℝ³ := !₂[a, b, c]

@[simp] theorem pt_zero (a b c : ℝ) : pt a b c 0 = a := rfl
@[simp] theorem pt_one (a b c : ℝ) : pt a b c 1 = b := rfl
@[simp] theorem pt_two (a b c : ℝ) : pt a b c 2 = c := rfl

/-- The determinant expansion used for the slot tests in coordinates. -/
macro "rd_simp" : tactic => `(tactic| simp only [det3_expand, cross_apply_zero, cross_apply_one,
  cross_apply_two, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
  pt_zero, pt_one, pt_two])

-- Unfold the named view, motion and rim of `isRupert_rd_std` and expand the determinants.
set_option hygiene false in
macro "rd_unfold" : tactic =>
  `(tactic| (simp only [hu₀, hu₁, hω₀, hω₁, hτ₀, hτ₁, hv_def, hm_def, hf_def, hgf_def,
    hgv_def] ; rd_simp))

/-- An orthonormal frame `S, T, N` (any orientation). -/
def IsFrame (S T N : ℝ³) : Prop :=
  ⟪S, S⟫ = 1 ∧ ⟪T, T⟫ = 1 ∧ ⟪N, N⟫ = 1 ∧ ⟪S, T⟫ = 0 ∧ ⟪S, N⟫ = 0 ∧ ⟪T, N⟫ = 0

/-- The matrix with rows `S`, `T`, `N`. -/
noncomputable def orthoFrameMat (S T N : ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![S 0, S 1, S 2], ![T 0, T 1, T 2], ![N 0, N 1, N 2]]

theorem orthoFrameMat_apply (S T N x : ℝ³) :
    (orthoFrameMat S T N).toEuclideanLin x = pt ⟪x, S⟫ ⟪x, T⟫ ⟪x, N⟫ := by
  ext i; fin_cases i <;>
    simp [orthoFrameMat, pt, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, PiLp.inner_apply]

theorem IsFrame.mul_transpose {S T N : ℝ³} (h : IsFrame S T N) :
    orthoFrameMat S T N * (orthoFrameMat S T N)ᵀ = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h1 h2 h3 h4 h5 h6
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [orthoFrameMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | linear_combination h1 | linear_combination h2 | linear_combination h3 |
      linear_combination h4 | linear_combination h5 | linear_combination h6

/-- Rupert-ness transported back from the frame coordinates `x ↦ (⟪x − v, S⟫, ⟪x − v, T⟫,
⟪x − v, N⟫)` (an isometry, possibly orientation-reversing). -/
theorem isRupert_of_frame_image (V : Finset ℝ³) {v S T N : ℝ³} (hF : IsFrame S T N)
    (h : IsRupert (V.image fun x => (orthoFrameMat S T N).toEuclideanLin (x - v))) : IsRupert V := by
  classical
  set A := orthoFrameMat S T N
  have hA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr hF.mul_transpose
  have hAA : Aᵀ * A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hA
  have hAt : Aᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]; exact hAA
  have := Noperts.Pipeline.isRupert_image_similarity v 1 one_pos Aᵀ hAt _ h
  rw [Finset.image_image] at this
  have hcomp : ((fun x => v + (1 : ℝ) • Aᵀ.toEuclideanLin x) ∘
      fun x => A.toEuclideanLin (x - v)) = id := by
    funext x
    simp only [Function.comp_apply, one_smul, id]
    have : Aᵀ.toEuclideanLin (A.toEuclideanLin (x - v)) = x - v := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hAA]
    rw [this]; abel
  rwa [hcomp, Finset.image_id] at this

/-! ### The `R_d` conditions along an edge view, and the two type-08 closings -/

end Minimality

end
