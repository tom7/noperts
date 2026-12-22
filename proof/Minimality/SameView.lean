module

public import Minimality.RobustEdge
public import Mathlib
public import Minimality.Type24Corner
public import Minimality.Prism
public import Minimality.SlideDS
public import Minimality.RimHDN
public import Minimality.Type24DS
public import Minimality.Type24Circle

@[expose] public section

/-!
# The front diagonal and the same-view pair (Lemmas 20.25–20.27)

`FEWER-FACES-PROOFS.md` §20, continued (4), §38 and §42 (cu15 and its referee, 2026-10-22,
scratch `referee_cu15/`), at `K`'s own metric: the depth at a view `u` is `⟪·, u⟫`.  Since the
hypotheses are affine (rims, determinant signs, a segment through a triangle), this is the
paper's "at every metric" (§14.0: a metric `G` is the own metric of an affine image).

* **Lemma 20.26 (the front diagonal)** (`FrontDiag`, `FrontDiag.not_back`, `FrontDiag.fails4`):
  if over the crossing of the diagonals of a 4-corner rim the point of `[d₀, d₁]` lies in front
  of the point of `[e₀, e₁]` (their difference is `γ u` with `γ > 0`), the rim can fail only by
  `{d₀, d₁}` weakly above `{e₀, e₁}`.  No exclusion: the depth chain
  `z(Q_e) ≥ min e ≥ max d ≥ z(Q_d)` contradicts `z(Q_d) − z(Q_e) = γ ‖u‖² > 0` even at ties.
  The coplanar case `γ = 0` (`fails4_eq_of_meet`): a failure forces the four depths equal (this is
  Corollary 20.19 in crossing form; `planarQuad_fails4` is the coefficient form).
  The Cramer form (`frontDiag_of_rim`, `QuadTestR'.frontDiag`): for a strictly convex rim
  `(y, a, c, b)`, `{y, c}` is the front diagonal iff `[c − y, b − a, y − a]` has the sign of
  `[c − y, b − a, u]` (which is positive for a counterclockwise rim).
* **4-corner tests with ties** (`QuadTestR`, `QuadTestR'`, `QuadTestR'.isRupert`): `QuadTest`
  without the distinct depths; a test whose diagonals are not weakly separated (`¬ Fails4`,
  i.e. `NWS4`) is robustly unimodal (Theorem 18.3), so it certifies `V`.  `QuadTest` gives
  `QuadTestR` (`QuadTest'.toR`).
* **Lemma 20.26, Rupert form** (`isRupert_frontDiag`): a test with front diagonal `{y, c}`
  certifies `V` as soon as the forced order `{y, c} ≥ {a, b}` is violated.
* **Lemma 20.27 (the same-view pair)** (`isRupert_sameView_robust`, `isRupert_sameView`): two
  4-corner tests at one view `u` with front diagonals `F`, `F′` and back diagonals `B`, `B′`, with
  `p ∈ F ∩ B′` and `q ∈ B ∩ F′`: one of them does not fail, so `V` is Rupert.  With ties the only
  exclusion is `z_p = z_q`; with distinct rim depths (`QuadTest'`) there is none.  No metric
  hypothesis, no octant, no LP.
* **Corollary 20.27′ (the piercing form) is Lemma E** (§14, `isRupert_edgePair_robust`).  The two
  closings `K_v`, `K_w` of an edge crossing along `v w` have the same view `w − v` and the rims
  `(v, a, c, b)`, `(w, a, c, b)`; 20.27′'s rims `(y, a, b, c)`, `(x, a, b, c)` are these with
  `(x, y, a, b, c) ↦ (w, v, a, c, b)`, and "the segment `ac` pierces the triangle `xyb`" is Lemma
  E (ii), "`[a, b]` meets the triangle `(v, w, c)`".  Lemma E with ties (`edgePair_nws`) is
  stronger than 20.27′: the closed triangle, and only the three far depths equal excluded.
  Here: the piercing hypothesis as stated (`SegMeetsTri`, `isRupert_pierce`), either orientation
  of the rim (`isRupert_pierce'`).
* **Type 24** (§42's commonest pairs): **`isRupert_type24_pierce36`**, the edge crossing along
  `36` (faces `236`, `346`; closings `236/346-3` with the rim `(6, 4, 0, 2)` and `236/346-6` with
  the rim `(3, 4, 0, 2)`): if the segment `42` meets the triangle `360`, `K` is Rupert (census
  4,584 classes); its mirror **`isRupert_type24_pierce23`** (`2 ↔ 6`, `4 ↔ 5`: edge `23`, faces
  `236`, `235`, rims `(2, 5, 0, 6)`, `(3, 5, 0, 6)`, the segment `56` through the triangle `320`;
  census 2,707).  The rims (with `1` and `5`, resp. `1` and `4`, hidden) are hypotheses, as for
  every type-24 test; no `Type24` hypothesis is needed.  Exclusions: the three far depths equal,
  and a horizontal double normal of either closing.

Not formalized: Lemma 20.25 (the obtuse covectors), Theorem 20.21 and Lemmas 20.22–20.24, the
four piercing instances along the edges `34`, `35`, `05`, `04` of the quad `0345` (whose
closings have middles), the counts.  Ties and HDNs are explicit (the limit machinery of
`LimitRim.lean` is not used).
-/

namespace Minimality

open Finset
open scoped RealInnerProductSpace

/-! ### Lemma 20.26: the front diagonal -/

/-- **The diagonal `[d₀, d₁]` passes in front of `[e₀, e₁]` along `u`**: a point of `[d₀, d₁]`
minus a point of `[e₀, e₁]` is a positive multiple `γ u` of the view (Lemma 20.26: `γ > 0`,
`Q₁₃ − Q₂₄ = γ d`). -/
def FrontDiag (d₀ d₁ e₀ e₁ u : ℝ³) : Prop :=
  ∃ s t γ : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ 0 < γ ∧
    (d₀ + s • (d₁ - d₀)) - (e₀ + t • (e₁ - e₀)) = γ • u

theorem FrontDiag.swap_e {d₀ d₁ e₀ e₁ u : ℝ³} (h : FrontDiag d₀ d₁ e₀ e₁ u) :
    FrontDiag d₀ d₁ e₁ e₀ u := by
  obtain ⟨s, t, γ, hs0, hs1, ht0, ht1, hγ, he⟩ := h
  refine ⟨s, 1 - t, γ, hs0, hs1, by linarith, by linarith, hγ, ?_⟩
  rw [← he]; module

/-- **Lemma 20.26, depth form.**  If `[d₀, d₁]` passes in front of `[e₀, e₁]` along `u ≠ 0`,
then `{d₀, d₁}` is never weakly below `{e₀, e₁}` at `u`, whatever the ties. -/
theorem FrontDiag.not_back {d₀ d₁ e₀ e₁ u : ℝ³} (h : FrontDiag d₀ d₁ e₀ e₁ u) (hu : u ≠ 0) :
    ¬ (max ⟪d₀, u⟫ ⟪d₁, u⟫ ≤ min ⟪e₀, u⟫ ⟪e₁, u⟫) := by
  obtain ⟨s, t, γ, hs0, hs1, ht0, ht1, hγ, he⟩ := h
  intro hle
  simp only [max_le_iff, le_min_iff] at hle
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hle
  have huu : 0 < ⟪u, u⟫ := real_inner_self_pos.mpr hu
  have i5 := congrArg (fun x => ⟪x, u⟫) he
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at i5
  set D0 := ⟪d₀, u⟫
  set D1 := ⟪d₁, u⟫
  set E0 := ⟪e₀, u⟫
  set E1 := ⟪e₁, u⟫
  have k0 : D0 + s * (D1 - D0) ≤ E0 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr h1),
      mul_nonneg hs0 (sub_nonneg.mpr h2)]
  have k1 : D0 + s * (D1 - D0) ≤ E1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr h3),
      mul_nonneg hs0 (sub_nonneg.mpr h4)]
  have k2 : D0 + s * (D1 - D0) ≤ E0 + t * (E1 - E0) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr k0),
      mul_nonneg ht0 (sub_nonneg.mpr k1)]
  nlinarith [mul_pos hγ huu]

/-- **Lemma 20.26, failure form**: a closed failure of a 4-corner rim with front diagonal
`{d₀, d₁}` is `{d₀, d₁}` weakly above `{e₀, e₁}` (the forced orders hold even at ties). -/
theorem FrontDiag.fails4 {d₀ d₁ e₀ e₁ u : ℝ³} (h : FrontDiag d₀ d₁ e₀ e₁ u) (hu : u ≠ 0)
    (hF : Fails4 d₀ d₁ e₀ e₁ u) : max ⟪e₀, u⟫ ⟪e₁, u⟫ ≤ min ⟪d₀, u⟫ ⟪d₁, u⟫ :=
  hF.resolve_left (h.not_back hu)

/-- **Lemma 20.26, Cramer form** (`γ` as a determinant quotient).  For a strictly convex
counterclockwise rim `(y, a, c, b)` at `u`, the diagonal `[y, c]` is in front if
`[c − y, b − a, y − a] > 0` and `[a, b]` is in front if it is `< 0`.  (Over the crossing,
`(a + t (b − a)) − (y + s (c − y)) = μ u` with `μ [c − y, b − a, u] = −[c − y, b − a, y − a]`,
and `[c − y, b − a, u] > 0` is the rim's area.) -/
theorem frontDiag_of_rim {y a c b u : ℝ³}
    (q₁ : 0 < det3 (a - y) (c - y) u) (q₂ : 0 < det3 (c - a) (b - a) u)
    (q₃ : 0 < det3 (b - c) (y - c) u) (q₄ : 0 < det3 (y - b) (a - b) u) :
    (0 < det3 (c - y) (b - a) (y - a) → FrontDiag y c a b u) ∧
      (det3 (c - y) (b - a) (y - a) < 0 → FrontDiag a b y c u) := by
  have i1 : det3 (c - y) (a - y) u = -det3 (a - y) (c - y) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have i2 : det3 (c - y) (b - y) u = det3 (b - c) (y - c) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have i3 : det3 (b - a) (y - a) u = det3 (y - b) (a - b) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have i4 : det3 (b - a) (c - a) u = -det3 (c - a) (b - a) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hsm : SegMeet y c a b u := by
    refine segMeet_of_sides ?_ ?_
    · rw [i1, i2]; nlinarith
    · rw [i3, i4]; nlinarith
  obtain ⟨s, t, μ, hs0, hs1, ht0, ht1, h⟩ := hsm
  have hΔ : det3 (c - y) (b - a) u = det3 (a - y) (c - y) u + det3 (b - c) (y - c) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hΔ0 : 0 < det3 (c - y) (b - a) u := by rw [hΔ]; linarith
  have key : μ * det3 (c - y) (b - a) u = -det3 (c - y) (b - a) (y - a) := by
    have e := congrArg (fun X => det3 (c - y) (b - a) X) h
    simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] at e ⊢
    linear_combination -e
  constructor
  · intro hΓ
    have hμ : μ < 0 := by
      by_contra hn; push Not at hn; nlinarith [mul_nonneg hn hΔ0.le]
    refine ⟨s, t, -μ, hs0, hs1, ht0, ht1, by linarith, ?_⟩
    rw [neg_smul, ← h]; abel
  · intro hΓ
    have hμ : 0 < μ := by
      by_contra hn; push Not at hn; nlinarith [mul_nonneg (neg_nonneg.mpr hn) hΔ0.le]
    exact ⟨t, s, μ, ht0, ht1, hs0, hs1, hμ, h⟩

/-! ### 4-corner tests with ties -/

/-- **A 4-corner test with ties allowed**: `QuadTest` without the distinct depths.  The rim
`(y, a, c, b)` at the view `u` is strictly convex and counterclockwise, every point of `V` other
than the corners, the middles `M` and the doubles `D` is strictly inside, the middles lie over
sides of the rim and the doubles over its corners, and the rim has no horizontal double
normal. -/
def QuadTestR (V : Finset ℝ³) (u y a c b : ℝ³) : Prop :=
  ∃ M D Wn : Finset ℝ³, u ≠ 0 ∧ y ∈ V ∧ a ∈ V ∧ b ∈ V ∧ c ∈ V ∧ y ∉ M ∧ a ∉ M ∧ b ∉ M ∧
    c ∉ M ∧ 0 < det3 (a - y) (c - y) u ∧ 0 < det3 (c - a) (b - a) u ∧
    0 < det3 (b - c) (y - c) u ∧ 0 < det3 (y - b) (a - b) u ∧
    (∀ z ∈ V, z ∉ M → z ∉ D → z ≠ y → z ≠ a → z ≠ c → z ≠ b → EdgeHidden u y a c b z) ∧
    (∀ m ∈ M, ∃ i : ZMod 4, ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      m = quad y a c b i + s • (quad y a c b (i + 1) - quad y a c b i) + δ • u) ∧
    (∀ d ∈ D, ∃ i : ZMod 4, ∃ h : ℝ, h ≠ 0 ∧ d = quad y a c b i - h • u) ∧
    NoHDNAt Wn u ∧ y ∈ Wn ∧ a ∈ Wn ∧ c ∈ Wn ∧ b ∈ Wn

/-- A 4-corner test with ties allowed, with the rim `(y, a, c, b)` in either orientation. -/
def QuadTestR' (V : Finset ℝ³) (u y a c b : ℝ³) : Prop :=
  QuadTestR V u y a c b ∨ QuadTestR V u y b c a

theorem QuadTest.toR {V : Finset ℝ³} {u y a c b : ℝ³} (h : QuadTest V u y a c b) :
    QuadTestR V u y a c b := by
  obtain ⟨M, D, Wn, hu, hyV, haV, hbV, hcV, hyM, haM, hbM, hcM, q₁, q₂, q₃, q₄, hrest, -, hM,
    hD, hnd, hW⟩ := h
  exact ⟨M, D, Wn, hu, hyV, haV, hbV, hcV, hyM, haM, hbM, hcM, q₁, q₂, q₃, q₄, hrest, hM, hD,
    hnd, hW⟩

theorem QuadTest'.toR {V : Finset ℝ³} {u y a c b : ℝ³} (h : QuadTest' V u y a c b) :
    QuadTestR' V u y a c b :=
  h.imp QuadTest.toR QuadTest.toR

theorem QuadTestR.ne_zero {V : Finset ℝ³} {u y a c b : ℝ³} (h : QuadTestR V u y a c b) :
    u ≠ 0 := by
  obtain ⟨-, -, -, hu, -⟩ := h
  exact hu

theorem QuadTestR'.ne_zero {V : Finset ℝ³} {u y a c b : ℝ³} (h : QuadTestR' V u y a c b) :
    u ≠ 0 := by
  rcases h with h | h
  exacts [h.ne_zero, h.ne_zero]

/-- A 4-corner rim whose diagonals are not weakly separated (`¬ Fails4`) is `NWS4`. -/
theorem nws4_of_not_fails4 {y a c b u : ℝ³} (hF : ¬ Fails4 y c a b u) :
    NWS4 (quad ⟪y, u⟫ ⟪a, u⟫ ⟪c, u⟫ ⟪b, u⟫) := by
  simp only [NWS4, quad_0, quad_1, quad_2, quad_3]
  refine ⟨?_, ?_⟩
  · by_contra hc
    simp only [not_or, not_lt] at hc
    obtain ⟨k1, k2, k3, k4⟩ := hc
    exact hF (Or.inr (by
      simp only [max_le_iff, le_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩))
  · by_contra hc
    simp only [not_or, not_lt] at hc
    obtain ⟨k1, k2, k3, k4⟩ := hc
    exact hF (Or.inl (by
      simp only [max_le_iff, le_min_iff]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩))

/-- **A 4-corner test with ties certifies `V`** when its diagonals are not weakly separated
(Theorem 8.9 / Proposition 8.8 / Lemma 17.15 with Theorem 18.3 and Lemma 16.27′). -/
theorem QuadTestR.isRupert {V : Finset ℝ³} {u y a c b : ℝ³} (h : QuadTestR V u y a c b)
    (hF : ¬ Fails4 y c a b u) : IsRupert V := by
  obtain ⟨M, D, Wn, hu, hyV, haV, hbV, hcV, hyM, haM, hbM, hcM, q₁, q₂, q₃, q₄, hrest, hM, hD,
    hnd, hW⟩ := h
  have hN := nws4_of_not_fails4 hF
  have i2 : det3 (a - y) (b - y) u = det3 (y - b) (a - b) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have i4 : det3 (c - a) (y - a) u = det3 (a - y) (c - y) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have i6 : det3 (b - c) (a - c) u = det3 (c - a) (b - a) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have i8 : det3 (y - b) (c - b) u = det3 (b - c) (y - c) u := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  obtain ⟨a0, a1, a2, a3⟩ := zmod4_add_one
  refine isRupert_of_edgeView_uniform_robust V M D Wn u hu (k := 4) (by norm_num)
    (quad y a c b) ?_ ?_ ?_ ?_ ?_ hnd ?_ hM hD
  · intro i; rcases zmod4_cases i with rfl | rfl | rfl | rfl
    exacts [hyV, haV, hcV, hbV]
  · intro i; rcases zmod4_cases i with rfl | rfl | rfl | rfl
    exacts [hyM, haM, hcM, hbM]
  · intro i j hi hj
    rcases zmod4_pairs i j hi hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [a0, a1, a2, a3, quad_0, quad_1, quad_2, quad_3]
    exacts [q₁, by rw [i2]; exact q₄, q₂, by rw [i4]; exact q₁, q₃, by rw [i6]; exact q₂, q₄,
      by rw [i8]; exact q₃]
  · intro z hz hzM hzD hzx i
    obtain ⟨r1, r2, r3, r4⟩ := hrest z hz hzM hzD (hzx 0) (hzx 1) (hzx 2) (hzx 3)
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
      simp only [a0, a1, a2, a3, quad_0, quad_1, quad_2, quad_3]
    exacts [r1, r2, r3, r4]
  · rw [quad_inner]; exact hN.isRobustUnimodal
  · intro i; rcases zmod4_cases i with rfl | rfl | rfl | rfl
    exacts [hW.1, hW.2.1, hW.2.2.1, hW.2.2.2]

/-- **A test with ties that does not fail certifies `V`** (either orientation). -/
theorem QuadTestR'.isRupert {V : Finset ℝ³} {u y a c b : ℝ³} (h : QuadTestR' V u y a c b)
    (hF : ¬ Fails4 y c a b u) : IsRupert V := by
  rcases h with h | h
  · exact h.isRupert hF
  · exact h.isRupert (fun h' => hF (fails4_swap.mp h'))

/-- **Lemma 20.26, Cramer form, either orientation**: for a 4-corner test `(y, a, c, b)`,
`{y, c}` is the front diagonal when `[c − y, b − a, y − a]` and `[c − y, b − a, u]` have the
same sign (both products flip with the orientation). -/
theorem QuadTestR'.frontDiag {V : Finset ℝ³} {u y a c b : ℝ³} (h : QuadTestR' V u y a c b)
    (hΓ : 0 < det3 (c - y) (b - a) (y - a) * det3 (c - y) (b - a) u) :
    FrontDiag y c a b u := by
  rcases h with ⟨-, -, -, -, -, -, -, -, -, -, -, -, q₁, q₂, q₃, q₄, -⟩ |
    ⟨-, -, -, -, -, -, -, -, -, -, -, -, q₁, q₂, q₃, q₄, -⟩
  · have hΔ : det3 (c - y) (b - a) u = det3 (a - y) (c - y) u + det3 (b - c) (y - c) u := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    have hΔ0 : 0 < det3 (c - y) (b - a) u := by rw [hΔ]; linarith
    exact (frontDiag_of_rim q₁ q₂ q₃ q₄).1 (pos_of_mul_pos_left hΓ hΔ0.le)
  · have hΔ : det3 (c - y) (a - b) u = det3 (b - y) (c - y) u + det3 (a - c) (y - c) u := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    have hΔ0 : 0 < det3 (c - y) (a - b) u := by rw [hΔ]; linarith
    have e1 : det3 (c - y) (a - b) u = -det3 (c - y) (b - a) u := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    have e2 : det3 (c - y) (a - b) (y - b) = -det3 (c - y) (b - a) (y - a) := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    have hΓ' : 0 < det3 (c - y) (a - b) (y - b) := by
      rw [e2]; rw [e1] at hΔ0; nlinarith
    exact ((frontDiag_of_rim q₁ q₂ q₃ q₄).1 hΓ').swap_e

/-! ### Lemma 20.27: the same-view pair -/

/-! ### Corollary 20.27′ (the piercing form) = Lemma E -/

/-- The segment `[a, b]` meets the closed triangle `(v, w, c)` iff `[b, a]` does. -/
theorem SegMeetsTri.swap {a b v w c : ℝ³} (h : SegMeetsTri a b v w c) : SegMeetsTri b a v w c := by
  obtain ⟨t, α, β, γ, ht0, ht1, hα, hβ, hγ, hsum, he⟩ := h
  refine ⟨1 - t, α, β, γ, by linarith, by linarith, hα, hβ, hγ, hsum, ?_⟩
  rw [← he]; module

/-! ### Type 24: the pairs along `36` and `23` -/

end Minimality

end
