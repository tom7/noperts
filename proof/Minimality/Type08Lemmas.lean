module

public import Minimality.Oct9Gale
public import Minimality.UnimodalCert

@[expose] public section

/-!
# Type 08: the lemmas for Theorem 10.1

Type 08 is the octahedron `O = K − 2` with a *cap* `2` (here `d`): with `O`'s
opposite pairs `(a, a')`, `(b, b')`, `(c, c')`, the cap is the common point of the
planes of `abc'`, `ab'c`, `a'bc`, strictly beyond the face `abc` and strictly
beneath the other four faces (`IsCap`).  The three planes become `K`'s
quadrilaterals `Q_ab = (d, a, c', b)`, `Q_ac = (d, a, b', c)`, `Q_bc = (d, b, a', c)`.

The Gale calculus is that of `Oct9Gale.lean`: `galeD G.l G.m s t` is `[s t]`.

* Tools: affine functions with linear parts, `eq_of_affine3` (three affine
  functions with a nonsingular matrix on a frame separate points),
  `coords_of_affine3` (coordinates in a plane read off two affine functions).
* **Lemma 3** (single-plane form of Lemma 9.5) — `not_bad_of_crossing`
  (coefficient form) and `not_bad_of_inTri` (the projection along `p' − p` in
  determinant form).
* **Lemma 4** (the cap in the axis view) — `inTri_cap_BD`, `inTri_cap_AB` in
  determinant form `S X Y = det3 (X − c) (Y − c) e`, with the facts (i)–(iii)
  of its proof as hypotheses; `IsCap.axis_facts` proves (i)–(iii) for a cap and
  `axis_quad_signs` the convex quadrilateral `C D A B` around `O` (every octahedron).
* Lemma 9.7 in dependency form — `inTri_of_dep`.  With Lemmas 4 and 3:
  `type08_t4_not_bad` (the T4 edge of Theorem 10.1 is not bad).
* **Lemma 1 (a), (b)** (far ends at a QQ edge, Gale form) — `far_end_Qbc_iff`,
  `far_end_Qab_iff`, from `facet_lt_iff_of_dep` (Lemma 9.6 as an equivalence).
* **Lemma 1 (c)** (the rim is a planar convex quadrilateral, hence unimodal) —
  `nws4_of_planar_quad`, `IsCap.Qac_nws4`, with the convex coordinates of `Q_ac` in
  `IsCap.Qac_coords'` (of `Q_ab`, `Q_bc` by the `S3` symmetry `IsCap.perm₁₂`,
  `IsCap.perm₂₃`).
* **Lemma 2** (the cap is a middle) — `IsCap.middle_Qbc`.
* **Lemma 6** (a non-quad pair) — `type08_lemma6`.
* **Lemma 7** (the Gale chain) — `type08_lemma7`, from the sign table
  `type08_signs` of the labelling of Lemma 6.
The cases of Theorem 10.1 are in `Type08Cases.lean`, `Type08T4.lean`, and the
theorem in `Type08.lean`.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### Tools -/

/-- `det3 N₀ N₁ N₂ · det3 e₀ e₁ e₂` is the determinant of the inner products. -/
theorem det3_mul_det3 (N₀ N₁ N₂ e₀ e₁ e₂ : ℝ³) :
    det3 N₀ N₁ N₂ * det3 e₀ e₁ e₂ =
      ⟪N₀, e₀⟫ * (⟪N₁, e₁⟫ * ⟪N₂, e₂⟫ - ⟪N₁, e₂⟫ * ⟪N₂, e₁⟫) -
      ⟪N₀, e₁⟫ * (⟪N₁, e₀⟫ * ⟪N₂, e₂⟫ - ⟪N₁, e₂⟫ * ⟪N₂, e₀⟫) +
      ⟪N₀, e₂⟫ * (⟪N₁, e₀⟫ * ⟪N₂, e₁⟫ - ⟪N₁, e₁⟫ * ⟪N₂, e₀⟫) := by
  simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial]
  ring

/-- A vector orthogonal to three independent vectors vanishes. -/
theorem eq_zero_of_inner3 {N₀ N₁ N₂ w : ℝ³} (hD : det3 N₀ N₁ N₂ ≠ 0) (h₀ : ⟪N₀, w⟫ = 0)
    (h₁ : ⟪N₁, w⟫ = 0) (h₂ : ⟪N₂, w⟫ = 0) : w = 0 := by
  have hc := congrArg (fun v => ⟪v, w⟫) (cramer N₀ N₁ N₂ w)
  simp only [real_inner_smul_left, inner_add_left, h₀, h₁, h₂, mul_zero, add_zero] at hc
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hD)

/-! ### Lemma 3: the single-plane form of Lemma 9.5 -/

/-! ### Lemma 4: the cap in the axis view -/

/-! ### Lemma 9.6 as an equivalence; Lemma 1 (a), (b) -/

/-- **Lemma 9.6 (one facet), both directions.** -/
theorem facet_lt_iff_of_dep {x x' y y' p p' : ℝ³} {L : ℝ³ → ℝ} (hL : IsDep x x' y y' p p' L)
    {V : Finset ℝ³} (G : FacetFn V x' y' p) (hxV : x ∈ V) (hyV : y ∈ V)
    (hnd : [x, x', y, y', p, p'].Nodup) (h0 : L p' = 0) (hLx : L x ≠ 0) :
    G.f x < G.f y ↔ L x * (L x + L y) < 0 := by
  refine ⟨fun h => ?_, fun h => facet_lt_of_dep hL G hxV hyV hnd h0 h⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hxx', hxy, hxy', hxp, hxp'⟩, ⟨hx'y, hx'y', hx'p, hx'p'⟩, ⟨hyy', hyp, hyp'⟩,
    ⟨hy'p, hy'p'⟩, hpp', -⟩ := hnd
  have r := hL.apply G.hN
  rw [G.hP, G.hQ, G.hR, h0] at r
  have ny := G.neg y hyV (Ne.symm hx'y) hyy' hyp
  have e : L x * L x * (G.f x - G.f y) = -(L x * (L x + L y)) * G.f y := by
    linear_combination L x * r
  have hsq : 0 < L x * L x := mul_self_pos.mpr hLx
  have h1 : L x * L x * (G.f x - G.f y) < 0 := mul_neg_of_pos_of_neg hsq (by linarith)
  by_contra hc; push Not at hc
  nlinarith

/-- **Lemma 1 (a) of §10, Gale form.**  At the view along the edge `d b` of the
cap, the far end of `Q_bc` is `a'` (rather than `c`) iff `a'` is farther than `c`
from the plane of `abc'`; in the Gale diagram, iff `|[b' c]| > |[b' a']|`. -/
theorem far_end_Qbc_iff {a a' b b' c c' : ℝ³} (F : OctFacets a a' b b' c c')
    (G : GaleData a a' b b' c c') (hκb : galeD G.l G.m b b' ≠ 0) :
    F.abc'.f a' < F.abc'.f c ↔
      galeD G.l G.m b' a' * (galeD G.l G.m b' a' + galeD G.l G.m b' c) < 0 := by
  obtain ⟨d1, -, -⟩ := pole_signs F.perm₁₂.swap₁ (G.hl.galeD G.hm b').perm₁₂.swap₁
    (galeD_self _ _ b') (by rw [galeD_anti]; exact neg_ne_zero.mpr hκb)
  have hne : galeD G.l G.m b' a' ≠ 0 := by intro h; rw [h, mul_zero] at d1; exact lt_irrefl _ d1
  exact facet_lt_iff_of_dep (G.hl.galeD G.hm b').swap₁.perm₂₃ (F.swap₁.perm₂₃).a'b'c
    (by simp) (by simp) (F.swap₁.perm₂₃).nodup (galeD_self _ _ b') hne

/-! ### The normalized labelling (Lemma 6) and the Gale chain (Lemma 7) -/

/-! ### The cap -/

/-- The oriented area of the triangle `x y w`, seen from `w`. -/
theorem det3_rot3 (x y w e : ℝ³) : det3 (y - x) (w - x) e = det3 (x - w) (y - w) e := by
  simp only [det3_expand, PiLp.sub_apply]; ring

end Minimality

end
