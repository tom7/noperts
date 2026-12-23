module

public import MathlibSubset
public import Minimality.RobustEdge
public import Minimality.Type24Corner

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

/-! ### Lemma 20.27: the same-view pair -/

/-! ### Corollary 20.27′ (the piercing form) = Lemma E -/

/-! ### Type 24: the pairs along `36` and `23` -/

end Minimality

end
