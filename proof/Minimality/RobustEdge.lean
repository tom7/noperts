module

public import Minimality.EdgePair
public import Minimality.OctAxis
public import Minimality.RobustAxis
public import Minimality.RobustCert

@[expose] public section

/-!
# Lemma E with ties, and general position up to single ties

Lemma E (`edgePair_not_both`, `EdgePair.lean`) says that at an edge crossing along `v w` whose
closings have the 4-corner rims `(v, a, c, b)`, `(w, a, c, b)`, with `[a b c v] [a b c w] ≤ 0`,
the two rims are not both depth-separated, so with distinct depths one closing is unimodal.
Here ties are allowed: unless the three far depths are equal, one rim has diagonals that are
not even *weakly* separated (`edgePair_nws`), hence is robustly unimodal (§18.0), whatever its
other ties (`edgePair_robust`; Lemma 18.4 for edge pairs, with a stronger conclusion).  The
proof is the depth chain of Lemma E: over the crossing of the diagonals, `d_v ≤ e ≤ d_w` in
depth, with `e` strictly inside `[a, b]` and `d_v`, `d_w` strictly inside `[v, c]`, `[w, c]`
(the diagonals of a strictly convex quadrilateral cross at interior points, `segMeet_strict`).
So `(v, a, c, b)` can fail only with `{a, b}` weakly above `{v, c}`, `(w, a, c, b)` only with
`{w, c}` weakly above `{a, b}`, and both give `a = c = b` (`edgePair_nws_core`).

* `NWS4.isRobustUnimodal`: a 4-cycle whose diagonals are not weakly separated is robustly
  unimodal, whatever its ties.
* **Lemma E with ties**: `edgePair_nws_core`, `edgePair_nws`, `edgePair_robust`; the Rupert forms
  `isRupert_quad_rim_int_robust`, `isRupert_edgePair_closing_nws`, **`isRupert_edgePair_robust`**
  (Corollary 14.1: only `¬ (z_a = z_c = z_b)`), `isRupert_edgeTri_robust` (a triangle closing:
  only `¬ (z_v = z_a = z_b)`), `isRupert_quad_uniform_nws`, `isRupert_edgePair_uniform_robust`
  (with the uniform tilt of Lemma 16.27).
* **The octahedral quads of tiers Q and H with ties** (Lemma 9.3 / Lemma 2 of §12):
  `nws4_closing_x_tie`, `isRupert_quad_edge_lift_core_tie`, `isRupert_quad_edge_lift_tie`: the
  closing of Lemma 9.3 is `NWS4`, so the only depth condition left is that the far ends are not
  both at the depth of `y'` (two ties).
* `nws4_of_planar_quad_tie`: a planar 4-corner rim is `NWS4` unless three corners are at one
  depth.
* **General position up to single ties**: `OneTieAt V u` (at most one tied pair at the view
  `u`), `GenPosTie V` (no two segments parallel, and `OneTieAt` at the view along each segment;
  both failures have codimension 2), `GenPos.genPosTie`, `GenPosTie.ne_smul`,
  `GenPosTie.noTriple`, `GenPosTie.touch_oct`, `OneTieAt.rim`.
* **Robust unimodality by perturbation** (Lemma 18.4 (α) for an explicit family):
  `isRobustUnimodal_of_perturb`: a rim with at most one tied pair is robustly unimodal if it is
  unimodal with distinct depths and, along some direction separating the tied pair, every small
  perturbation with distinct depths is unimodal (used for the five-corner rim of type 21's
  `Y`, `type21_Y_robust`); `isRobustUnimodal_of_nhds`: the same from an open criterion (a
  condition holding near the sequence that makes every distinct sequence unimodal; the
  pentagons of type 16's `Ω`); `IsRobustUnimodal.neg`, `eventually_lt_near`,
  `eventually_entry_lt`, `OneTieAt.rim5`.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### Robust 4-cycles -/

/-- **A 4-cycle whose diagonals are not weakly separated is robustly unimodal**: it has no
three equal entries and no level edge inside a monotone run (either would make the diagonals
weakly separated). -/
theorem NWS4.isRobustUnimodal {z₀ z₁ z₂ z₃ : ℝ} (h : NWS4 (quad z₀ z₁ z₂ z₃)) :
    IsRobustUnimodal (quad z₀ z₁ z₂ z₃) := by
  simp only [NWS4, quad_0, quad_1, quad_2, quad_3] at h
  obtain ⟨h1, h2⟩ := h
  refine isRobustUnimodal_quad ?_ ?_ ?_
  · unfold QuadTie
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hc <;>
      rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;>
      linarith [hc.1, hc.2]
  · rw [max_lt_iff, lt_min_iff, lt_min_iff]
    rintro ⟨⟨k1, k2⟩, k3, k4⟩
    rcases h1 with h1 | h1 | h1 | h1 <;> linarith
  · rw [max_lt_iff, lt_min_iff, lt_min_iff]
    rintro ⟨⟨k1, k2⟩, k3, k4⟩
    rcases h2 with h2 | h2 | h2 | h2 <;> linarith

/-! ### Lemma E with ties: the depth core -/

/-- **Lemma E with ties, depth core.**  The far depths `a, c, b`, the axle ends `v`, `w`, and
three depths on the diagonals: `E` strictly inside `[a, b]` (or equal to both ends), `Dv`
strictly inside `[v, c]`, `Dw` strictly inside `[w, c]`, with `Dv ≤ E ≤ Dw`.  Unless
`a = c = b`, one of the 4-cycles `(v, a, c, b)`, `(w, a, c, b)` has diagonals that are not
weakly separated (`NWS4`).  Indeed `(v, a, c, b)` can only fail with `{a, b}` weakly above
`{v, c}` (the reverse would force `max (a, b) = E = Dv = min (v, c)`, hence `a = b = v = c`),
`(w, a, c, b)` only with `{w, c}` weakly above `{a, b}`; both together give
`c ≤ min (a, b) ≤ max (a, b) ≤ c`. -/
theorem edgePair_nws_core {v w a b c E Dv Dw : ℝ} (h1 : Dv ≤ E) (h2 : E ≤ Dw)
    (hE : (a < E ∧ E < b) ∨ (b < E ∧ E < a) ∨ (a = E ∧ E = b))
    (hv : (v < Dv ∧ Dv < c) ∨ (c < Dv ∧ Dv < v) ∨ (v = Dv ∧ Dv = c))
    (hw : (w < Dw ∧ Dw < c) ∨ (c < Dw ∧ Dw < w) ∨ (w = Dw ∧ Dw = c))
    (h3 : ¬ (a = c ∧ c = b)) :
    NWS4 (quad v a c b) ∨ NWS4 (quad w a c b) := by
  -- `{a, b}` is not weakly below `{v, c}`
  have H1 : ¬ (a ≤ v ∧ b ≤ v ∧ a ≤ c ∧ b ≤ c) := by
    rintro ⟨k1, k2, k3, k4⟩
    rcases hE with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rcases hv with ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
      first | linarith | exact h3 ⟨by linarith, by linarith⟩
  -- `{a, b}` is not weakly above `{w, c}`
  have H2 : ¬ (w ≤ a ∧ w ≤ b ∧ c ≤ a ∧ c ≤ b) := by
    rintro ⟨k1, k2, k3, k4⟩
    rcases hE with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rcases hw with ⟨f1, f2⟩ | ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
      first | linarith | exact h3 ⟨by linarith, by linarith⟩
  simp only [NWS4, quad_0, quad_1, quad_2, quad_3]
  by_cases hup : v ≤ a ∧ v ≤ b ∧ c ≤ a ∧ c ≤ b
  · obtain ⟨k1, k2, k3, k4⟩ := hup
    right
    refine ⟨?_, ?_⟩
    · by_contra hc
      simp only [not_or, not_lt] at hc
      exact h3 ⟨le_antisymm hc.2.2.1 k3, le_antisymm k4 hc.2.2.2⟩
    · by_contra hc
      simp only [not_or, not_lt] at hc
      exact H2 ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  · left
    refine ⟨?_, ?_⟩
    · by_contra hc
      simp only [not_or, not_lt] at hc
      exact H1 ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
    · by_contra hc
      simp only [not_or, not_lt] at hc
      exact hup ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩

/-! ### Lemma E with ties, Euclidean form -/

/-- **The diagonals of a strictly convex quadrilateral cross at interior points**: a crossing
of the projections of `[p, q]` and `[r, s]` (`SegMeet`) with the four triangles nondegenerate
has both parameters strictly between `0` and `1`. -/
private theorem segMeet_strict {p q r s u : ℝ³} (hm : SegMeet p q r s u)
    (hr : det3 (q - p) (r - p) u ≠ 0) (hs : det3 (q - p) (s - p) u ≠ 0)
    (hp : det3 (s - r) (p - r) u ≠ 0) (hq : det3 (s - r) (q - r) u ≠ 0) :
    ∃ l t μ : ℝ, 0 < l ∧ l < 1 ∧ 0 < t ∧ t < 1 ∧
      (r + t • (s - r)) - (p + l • (q - p)) = μ • u := by
  obtain ⟨l, t, μ, hl0, hl1, ht0, ht1, h⟩ := hm
  have e1 : (1 - t) * det3 (q - p) (r - p) u + t * det3 (q - p) (s - p) u = 0 := by
    have := congrArg (fun X => det3 (q - p) X u) h
    simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] at this ⊢
    linear_combination this
  have e2 : (1 - l) * det3 (s - r) (p - r) u + l * det3 (s - r) (q - r) u = 0 := by
    have := congrArg (fun X => det3 (s - r) X u) h
    simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] at this ⊢
    linear_combination -this
  refine ⟨l, t, μ, lt_of_le_of_ne hl0 ?_, lt_of_le_of_ne hl1 ?_, lt_of_le_of_ne ht0 ?_,
    lt_of_le_of_ne ht1 ?_, h⟩
  · rintro rfl; apply hp; linarith
  · rintro rfl; apply hq; linarith
  · rintro rfl; apply hr; linarith
  · rintro rfl; apply hs; linarith

private theorem between_of_param {x y t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (x < x + t * (y - x) ∧ x + t * (y - x) < y) ∨ (y < x + t * (y - x) ∧ x + t * (y - x) < x) ∨
      (x = x + t * (y - x) ∧ x + t * (y - x) = y) := by
  rcases lt_trichotomy x y with h | rfl | h
  · left; constructor <;> nlinarith
  · right; right; constructor <;> ring
  · right; left; constructor <;> nlinarith

/-- **Lemma E with ties** (§14 with §18.4).  An edge crossing along `v w` (view `u = w − v`)
whose shadow is the strictly convex counterclockwise quadrilateral `(q, P a, P c, P b)`
(`q₁`–`q₄`), with `v`, `w` weakly on opposite sides of the plane `abc` (Lemma E (iii), or a
planar closing).  Unless the three far depths are equal, one of the rims `(v, a, c, b)`,
`(w, a, c, b)` has diagonals that are not weakly separated, so it is robustly unimodal
(`NWS4.isRobustUnimodal`): any other tie is allowed. -/
theorem edgePair_nws {v w a b c : ℝ³}
    (q₁ : 0 < det3 (a - v) (c - v) (w - v)) (q₂ : 0 < det3 (c - a) (b - a) (w - v))
    (q₃ : 0 < det3 (b - c) (v - c) (w - v)) (q₄ : 0 < det3 (v - b) (a - b) (w - v))
    (hE : det3 (b - a) (c - a) (v - a) * det3 (b - a) (c - a) (w - a) ≤ 0)
    (h3 : ¬ (⟪a, w - v⟫ = ⟪c, w - v⟫ ∧ ⟪c, w - v⟫ = ⟪b, w - v⟫)) :
    NWS4 (quad ⟪v, w - v⟫ ⟪a, w - v⟫ ⟪c, w - v⟫ ⟪b, w - v⟫) ∨
      NWS4 (quad ⟪w, w - v⟫ ⟪a, w - v⟫ ⟪c, w - v⟫ ⟪b, w - v⟫) := by
  have i1 : det3 (c - v) (a - v) (w - v) = -det3 (a - v) (c - v) (w - v) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have i2 : det3 (c - v) (b - v) (w - v) = det3 (b - c) (v - c) (w - v) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have i3 : det3 (b - a) (v - a) (w - v) = det3 (v - b) (a - b) (w - v) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have i4 : det3 (b - a) (c - a) (w - v) = -det3 (c - a) (b - a) (w - v) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hsm : SegMeet v c a b (w - v) := by
    refine segMeet_of_sides ?_ ?_
    · rw [i1, i2]; nlinarith
    · rw [i3, i4]; nlinarith
  have hL : det3 (b - a) (c - a) (w - v) ≠ 0 := by rw [i4]; linarith
  obtain ⟨s, t, μ, hs0, hs1, ht0, ht1, h⟩ := segMeet_strict hsm (by rw [i1]; linarith)
    (by rw [i2]; linarith) (by rw [i3]; linarith) (by rw [i4]; linarith)
  obtain ⟨hμ0, hμ1⟩ := edgePair_param hs1.le h hL hE
  set u := w - v with hu
  have hu0 : u ≠ 0 := by
    intro h0; apply hL; rw [h0]; simp only [det3, inner_zero_right]
  have huu : 0 < ⟪u, u⟫ := real_inner_self_pos.mpr hu0
  have hw : ⟪w, u⟫ = ⟪v, u⟫ + ⟪u, u⟫ := by
    conv_rhs => rw [hu]
    rw [inner_sub_left]; ring
  have i5 := congrArg (fun x => ⟪x, u⟫) h
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at i5
  refine edgePair_nws_core (E := ⟪a, u⟫ + t * (⟪b, u⟫ - ⟪a, u⟫))
    (Dv := ⟪v, u⟫ + s * (⟪c, u⟫ - ⟪v, u⟫)) (Dw := ⟪w, u⟫ + s * (⟪c, u⟫ - ⟪w, u⟫)) ?_ ?_
    (between_of_param ht0 ht1) (between_of_param hs0 hs1) (between_of_param hs0 hs1) h3
  · nlinarith [mul_nonneg hμ0 huu.le]
  · rw [hw]; nlinarith [mul_nonneg (show 0 ≤ 1 - s - μ by linarith) huu.le]

/-! ### Corollary 14.1 with ties -/

/-- **A 4-corner edge-view rim with ties** (`isRupert_quad_rim_int` with Theorem 18.3): as
there, with robustly unimodal depths in place of distinct depths and `NWS4`. -/
private theorem isRupert_quad_rim_int_robust (V M : Finset ℝ³) (u : ℝ³) (hu : u ≠ 0) {w y y' A B : ℝ³}
    (h : ℝ) (hh : h ≠ 0) (hw : w = y - h • u) (hwV : w ∈ V) (hyV : y ∈ V) (hy'V : y' ∈ V)
    (hAV : A ∈ V) (hBV : B ∈ V) (hyM : y ∉ M) (hAM : A ∉ M) (hy'M : y' ∉ M) (hBM : B ∉ M)
    (t1 : 0 < det3 (A - y) (y' - y) u) (t2 : 0 < det3 (A - y) (B - y) u)
    (t3 : 0 < det3 (y' - A) (B - A) u) (t4 : 0 < det3 (y' - A) (y - A) u)
    (t5 : 0 < det3 (B - y') (y - y') u) (t6 : 0 < det3 (B - y') (A - y') u)
    (t7 : 0 < det3 (y - B) (A - B) u) (t8 : 0 < det3 (y - B) (y' - B) u)
    (hrest : ∀ z ∈ V, z ∉ M → z ≠ w → z ≠ y → z ≠ A → z ≠ y' → z ≠ B →
      0 < det3 (A - y) (z - y) u ∧ 0 < det3 (y' - A) (z - A) u ∧
      0 < det3 (B - y') (z - y') u ∧ 0 < det3 (y - B) (z - B) u)
    (hz : IsRobustUnimodal (quad ⟪y, u⟫ ⟪A, u⟫ ⟪y', u⟫ ⟪B, u⟫))
    (hM : ∀ m ∈ M, EdgeMiddle u y w A B h m) (hnd : NoHDNAt (V.erase w) u) : IsRupert V := by
  obtain ⟨a0, a1, a2, a3⟩ := zmod4_add_one
  refine isRupert_of_edgeView_robust V M u hu (k := 4) (by norm_num) (quad y A y' B) 0 w h hwV
    (by simp only [quad_0]; exact hw) hh ?_ ?_ ?_ ?_ ?_ hnd ?_
  · intro i; rcases zmod4_cases i with rfl | rfl | rfl | rfl
    exacts [hyV, hAV, hy'V, hBV]
  · intro i; rcases zmod4_cases i with rfl | rfl | rfl | rfl
    exacts [hyM, hAM, hy'M, hBM]
  · intro i j hi hj
    rcases zmod4_pairs i j hi hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [a0, a1, a2, a3, quad_0, quad_1, quad_2, quad_3]
    exacts [t1, t2, t3, t4, t5, t6, t7, t8]
  · intro z hz hzM hzw hzx i
    obtain ⟨r1, r2, r3, r4⟩ := hrest z hz hzM hzw (hzx 0) (hzx 1) (hzx 2) (hzx 3)
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
      simp only [a0, a1, a2, a3, quad_0, quad_1, quad_2, quad_3]
    exacts [r1, r2, r3, r4]
  · rw [quad_inner]; exact hz
  · rw [zmod4_zero_add_one, zmod4_zero_sub_one]
    simpa only [quad_0, quad_1, quad_3] using hM

/-- **One closing with ties** (`isRupert_edgePair_closing` with `NWS4` in place of distinct
depths and non-separated diagonals). -/
theorem isRupert_edgePair_closing_nws (V M : Finset ℝ³) {u y o a b c : ℝ³} {h : ℝ}
    (hh : h ≠ 0) (ho : o = y - h • u) (hu : u ≠ 0) (hoV : o ∈ V) (hyV : y ∈ V) (haV : a ∈ V)
    (hbV : b ∈ V) (hcV : c ∈ V) (hyM : y ∉ M) (haM : a ∉ M) (hbM : b ∉ M) (hcM : c ∉ M)
    (q₁ : 0 < det3 (a - y) (c - y) u) (q₂ : 0 < det3 (c - a) (b - a) u)
    (q₃ : 0 < det3 (b - c) (y - c) u) (q₄ : 0 < det3 (y - b) (a - b) u)
    (hrest : ∀ z ∈ V, z ∉ M → z ≠ o → z ≠ y → z ≠ a → z ≠ c → z ≠ b → EdgeHidden u y a c b z)
    (hN : NWS4 (quad ⟪y, u⟫ ⟪a, u⟫ ⟪c, u⟫ ⟪b, u⟫))
    (hM : ∀ m ∈ M, EdgeMiddle u y o a b h m) (hnd : NoHDNAt (V.erase o) u) : IsRupert V := by
  have i2 : det3 (a - y) (b - y) u = det3 (y - b) (a - b) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have i4 : det3 (c - a) (y - a) u = det3 (a - y) (c - y) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have i6 : det3 (b - c) (a - c) u = det3 (c - a) (b - a) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have i8 : det3 (y - b) (c - b) u = det3 (b - c) (y - c) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  exact isRupert_quad_rim_int_robust V M u hu h hh ho hoV hyV hcV haV hbV hyM haM hcM hbM q₁
    (by rw [i2]; exact q₄) q₂ (by rw [i4]; exact q₁) q₃ (by rw [i6]; exact q₂) q₄
    (by rw [i8]; exact q₃) hrest hN.isRobustUnimodal hM hnd

/-- **Corollary 14.1 with ties** (`isRupert_edgePair` with Lemma E with ties): as
`isRupert_edgePair`, with the distinct depths on both rims replaced by "the three far depths
are not all equal". -/
theorem isRupert_edgePair_robust {v w a b c : ℝ³} (V : Finset ℝ³)
    (hvV : v ∈ V) (hwV : w ∈ V) (haV : a ∈ V) (hbV : b ∈ V) (hcV : c ∈ V)
    (q₁ : 0 < det3 (a - v) (c - v) (w - v)) (q₂ : 0 < det3 (c - a) (b - a) (w - v))
    (q₃ : 0 < det3 (b - c) (v - c) (w - v)) (q₄ : 0 < det3 (v - b) (a - b) (w - v))
    (hE : det3 (b - a) (c - a) (v - a) * det3 (b - a) (c - a) (w - a) ≤ 0)
    (h3 : ¬ (⟪a, w - v⟫ = ⟪c, w - v⟫ ∧ ⟪c, w - v⟫ = ⟪b, w - v⟫))
    (hV : ∀ z ∈ V, z = v ∨ z = w ∨ z = a ∨ z = b ∨ z = c ∨ EdgeMid v w a b z ∨
      EdgeHidden (w - v) v a c b z)
    (hnd₁ : NoHDNAt (V.erase w) (w - v)) (hnd₂ : NoHDNAt (V.erase v) (w - v)) :
    IsRupert V := by
  classical
  set M := V.filter (fun z => EdgeMid v w a b z ∧ z ≠ v ∧ z ≠ w ∧ z ≠ a ∧ z ≠ b ∧ z ≠ c)
    with hM
  have hu : w - v ≠ 0 := by
    intro h0; rw [h0] at q₁; simp only [det3, inner_zero_right, lt_irrefl] at q₁
  have nM : ∀ z, z = v ∨ z = w ∨ z = a ∨ z = b ∨ z = c → z ∉ M := by
    intro z hz hzM
    obtain ⟨-, -, h1, h2, h3, h4, h5⟩ := mem_filter.mp hzM
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp_all
  have rest : ∀ z ∈ V, z ∉ M → z ≠ v → z ≠ w → z ≠ a → z ≠ c → z ≠ b →
      EdgeHidden (w - v) v a c b z := by
    intro z hz hzM h1 h2 h3 h4 h5
    rcases hV z hz with e | e | e | e | e | hmid | hid
    · exact absurd e h1
    · exact absurd e h2
    · exact absurd e h3
    · exact absurd e h5
    · exact absurd e h4
    · exact absurd (mem_filter.mpr ⟨hz, hmid, h1, h2, h3, h5, h4⟩) hzM
    · exact hid
  rcases edgePair_nws q₁ q₂ q₃ q₄ hE h3 with hN | hN
  · -- `K_v`
    refine isRupert_edgePair_closing_nws V M (y := v) (o := w) (h := -1) (by norm_num)
      (by rw [neg_one_smul, sub_neg_eq_add]; abel) hu hwV hvV haV hbV hcV (nM v (by tauto))
      (nM a (by tauto)) (nM b (by tauto)) (nM c (by tauto)) q₁ q₂ q₃ q₄ ?_ hN ?_ hnd₁
    · intro z hz hzM h1 h2 h3 h4 h5
      exact rest z hz hzM h2 h1 h3 h4 h5
    · intro m hm
      exact (mem_filter.mp hm).2.1.edgeMiddle_v
  · -- `K_w`
    refine isRupert_edgePair_closing_nws V M (y := w) (o := v) (h := 1) one_ne_zero
      (by rw [one_smul]; abel) hu hvV hwV haV hbV hcV (nM w (by tauto)) (nM a (by tauto))
      (nM b (by tauto)) (nM c (by tauto)) (by rw [det3_vw_both]; exact q₁) q₂
      (by rw [det3_vw_right]; exact q₃) (by rw [det3_vw_left]; exact q₄) ?_ hN ?_ hnd₂
    · intro z hz hzM h1 h2 h3 h4 h5
      exact (rest z hz hzM h1 h2 h3 h4 h5).shift
    · intro m hm
      exact (mem_filter.mp hm).2.1.edgeMiddle_w

/-! ### Lemma 9.3 / Lemma 2 of §12 with ties (the octahedral quads of tiers Q and H) -/

/-! ### Corollary 14.1 with the uniform tilt and ties -/

/-! ### General position up to single ties -/

/-- **At most one tie at the view `u`**: two pairs of distinct points of `V` with equal depths
along `u` are the same pair. -/
def OneTieAt (V : Finset ℝ³) (u : ℝ³) : Prop :=
  ∀ s ∈ V, ∀ t ∈ V, ∀ s' ∈ V, ∀ t' ∈ V, s ≠ t → s' ≠ t' → ⟪s, u⟫ = ⟪t, u⟫ →
    ⟪s', u⟫ = ⟪t', u⟫ → (s = s' ∧ t = t') ∨ (s = t' ∧ t = s')

/-- **General position up to single ties** (the replacement of `GenPos` in the tie-tolerant
entry theorems): no two segments between points of `V` are parallel (the first clause of
`GenPos`), and at the view along each segment at most one pair of points has equal depths
(`GenPos` asks for none).  Both failures are of codimension 2: a segment parallel to another,
or a segment orthogonal to two others. -/
structure GenPosTie (V : Finset ℝ³) : Prop where
  par : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V, a ≠ b → c ≠ d → ({a, b} : Finset ℝ³) ≠ {c, d} →
    ∀ t : ℝ, b - a ≠ t • (d - c)
  tie : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → OneTieAt V (w - v)

/-! ### Robust unimodality by perturbation (Lemma 18.4 (α) for an explicit family) -/

theorem IsRobustUnimodal.neg {k : ℕ} {z : ZMod k → ℝ} (hz : IsRobustUnimodal z) :
    IsRobustUnimodal (fun i => -z i) where
  noPeaks B a b c d hab hbc hcd hdk h := by
    simp only [neg_lt_neg_iff] at h
    exact hz.noPeaks' B hab hbc hcd hdk ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  noTriple i j l hij hjl hil e1 e2 := hz.noTriple i j l hij hjl hil (neg_inj.mp e1) (neg_inj.mp e2)
  noLevelRun B a b c d hab hbc hcd hdk e := by
    have := hz.noLevelRun B a b c d hab hbc hcd hdk (neg_inj.mp e)
    simp only [neg_lt_neg_iff]
    exact ⟨fun h => this.2 ⟨h.1, h.2⟩, fun h => this.1 ⟨h.1, h.2⟩⟩

end Minimality

end
