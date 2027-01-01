module

public import MinimalityExtra.LargeCoordinates
public import MinimalityExtra.HeightsAlongABaseEdge
public import MinimalityExtra.DirectedCorners

/-!
# A linear row for the three angles at the tip

The solid is `tipAndTwoTriangles p q`, with the faces of `HasFacesAroundTheTip` and the tenth face `A 0`, `A 1`, `A 2`. Here `p l` are the
edges at the tip, `A i = ∑ m, q i m • p m`, and `n i` is the normal of the face `p i`, `A j`, `A k`. The statement is `TipArcRowLocally`.

- `side_of_one`, `side_of_one'`: the orientation of an edge of the outline between two faces that do not contain the tip.
- `minors`: the signs of the determinants that give these orientations.
- `exists_view_numbers`: the two numbers `s`, `t` of the view `p j - s • p i - t • p k`.
- `core`: the three outlines, for `i`, `j`, `k = 0`, `1`, `2`.
- `tipArcRowLocally`: the statement.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

/-- **A linear row for the three angles at the tip.** The solid is `tipAndTwoTriangles p q`, the type of the Septopert. The numbers `n` and `c` describe the nine faces around the tip and the vertices next to it
(`HasFacesAroundTheTip`), and `∑ l, H l * v l = 1` is the plane of the tenth face `A 0`, `A 1`, `A 2`. The coefficients outside the diagonal are smaller than `1`. Take `i`, `j`, `k` in any order. If `n i j` is positive and the product
of `p k` with `p j - n i j • p i` is positive, then the solid is locally Rupert. So a solid of this type that is not locally Rupert satisfies `⟪p k, p j⟫ ≤ n i j * ⟪p k, p i⟫`.

The Septopert with right angles at the tip is on the boundary: There both products are `0`.

Why: Suppose that the solid is not locally Rupert. Look along `u = p j - s • p i - t • p k`, with `s` a little smaller than `n i j` and then `t` positive and small. The heights satisfy `p i < tip < p k < A i` and
`p i < A j`: The angles at the tip are not acute, the product of `p k` with `u` is positive by assumption, and the comparison of `A i` with `p k` is a positive combination of `HeightAtDirectedCornerOfNotLocally` and
`HeightsAlongBaseEdgeBelowOne`. The outline is `p i`, tip, `p k`, then `A j` or `A i`, `A j` or `A i`, `A k`, `A j`, as the face with the normal `n k` and the face `A 0`, `A 1`, `A 2` are seen from the front or from behind. In the last case
`A k` is higher than `A j`, which follows from the equations of the two faces. So all three outlines are unimodal (`UnimodalOutlineNextToViewLocally`). -/
def TipArcRowLocally : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q n : Fin 3 → Fin 3 → ℝ) (c H : Fin 3 → ℝ) (i j k : Fin 3), LinearIndependent ℝ p → HasFacesAroundTheTip q n c → (∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) →
    (∀ i l, i ≠ l → q i l < 1) → i ≠ j → j ≠ k → i ≠ k → 0 < n i j → 0 < ⟪p k, p j - n i j • p i⟫ → IsLocallyRupert (tipAndTwoTriangles p q)

namespace TipArcRow

open TipPiercing AcuteBase LargeCoordinates

/-- An edge between two faces that do not contain the tip. The point `w` is on the hidden face and not on the visible one. -/
theorem side_of_one {F G a b w : ℝ³} (Fa : ⟪F, a⟫ = 1) (Fb : ⟪F, b⟫ = 1) (Ga : ⟪G, a⟫ = 1) (Gb : ⟪G, b⟫ = 1) (Gw : ⟪G, w⟫ = 1) (Fw : ⟪F, w⟫ < 1)
    (h : 0 < det3 a w b) : 0 < det3 F G (b - a) := by
  refine TipPiercing.orient (p := a) (q := w - a) (by rw [inner_sub_right, Fa, Fb, sub_self]) (by rw [inner_sub_right, Ga, Gb, sub_self]) ?_
  have e : det3 a (w - a) (b - a) = det3 a w b := by
    simp only [det3, PiLp.sub_apply]; ring
  rw [e, inner_sub_right, inner_sub_right, Fa, Ga, Gw, sub_self, mul_zero, zero_sub, mul_one]
  exact mul_pos (by linarith only [Fw]) h

/-- An edge between two faces that do not contain the tip. The point `w` is on the visible face and not on the hidden one. -/
theorem side_of_one' {F G a b w : ℝ³} (Fa : ⟪F, a⟫ = 1) (Fb : ⟪F, b⟫ = 1) (Ga : ⟪G, a⟫ = 1) (Gb : ⟪G, b⟫ = 1) (Fw : ⟪F, w⟫ = 1) (Gw : ⟪G, w⟫ < 1)
    (h : 0 < det3 a b w) : 0 < det3 F G (b - a) := by
  refine TipPiercing.orient (p := a) (q := w - a) (by rw [inner_sub_right, Fa, Fb, sub_self]) (by rw [inner_sub_right, Ga, Gb, sub_self]) ?_
  have e : det3 a (w - a) (b - a) = -det3 a b w := by
    simp only [det3, PiLp.sub_apply]; ring
  rw [e, inner_sub_right, inner_sub_right, Fa, Ga, Fw, sub_self, zero_mul, sub_zero, one_mul]
  exact mul_pos_of_neg_of_neg (by linarith only [Gw]) (neg_neg_of_pos h)

/-- The product of two coefficients outside the diagonal is larger than the product of the diagonal ones. -/
theorem minors {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f : Fin 3 → ℝ³} (H : Cap x q t f) :
    q 0 0 * q 1 1 < q 0 1 * q 1 0 ∧ q 0 0 * q 2 2 < q 0 2 * q 2 0 ∧ q 1 1 * q 2 2 < q 1 2 * q 2 1 := by
  obtain ⟨⟨R0, R1, R2⟩, ⟨a01, a02⟩, ⟨a10, a12⟩, a20, a21⟩ := H.excess
  obtain ⟨⟨p0, p01, p02⟩, ⟨p10, p1, p12⟩, p20, p21, p2⟩ := H.pos
  have key : ∀ a b c d R S : ℝ, 0 < R → 0 < S → 0 < a → 0 < b → 0 < d → R * b < c * S → S * a < d * R → a * b < c * d := by
    intro a b c d R S hR hS ha hb hd h1 h2
    have := mul_lt_mul'' h1 h2 (mul_pos hR hb).le (mul_pos hS ha).le
    exact lt_of_mul_lt_mul_right (a := R * S) (by linear_combination this) (mul_pos hR hS).le
  exact ⟨key _ _ _ _ _ _ R0 R1 p0 p1 p10 a01 a10, key _ _ _ _ _ _ R0 R2 p0 p2 p20 a02 a20, key _ _ _ _ _ _ R1 R2 p1 p2 p21 a12 a21⟩

theorem ev_pos {a b : ℝ} (h : 0 < a) : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < a - t * b := by
  have : Tendsto (fun t : ℝ => a - t * b) (𝓝 0) (𝓝 a) := by
    have := (tendsto_const_nhds (x := a)).sub ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const b)
    simpa using this
  exact nhdsWithin_le_nhds (this.eventually (lt_mem_nhds h))

/-- The numbers `s` and `t` of the view. Here `a - s * b` is the height of `p k`, and `h1 - s * h0` is the value of the face `A 0`, `A 1`, `A 2` at `t = 0`. -/
theorem exists_view_numbers {n a b h0 h1 : ℝ} (n0 : 0 < n) (hK : 0 < a - n * b) (hH : h1 = n * h0 → 0 < h0) :
    ∃ s, 0 < s ∧ s < n ∧ 0 < a - s * b ∧ (0 < h1 - s * h0 ∨ h1 - s * h0 < 0 ∧ h1 - n * h0 < 0) := by
  have tend : ∀ a b : ℝ, Tendsto (fun s : ℝ => a - s * b) (𝓝[<] n) (𝓝 (a - n * b)) := fun a b =>
    ((tendsto_const_nhds.sub (tendsto_id.mul_const b))).mono_left nhdsWithin_le_nhds
  have base : ∀ᶠ s in 𝓝[<] n, 0 < s ∧ s < n ∧ 0 < a - s * b := by
    refine Filter.Eventually.and (nhdsWithin_le_nhds (lt_mem_nhds n0)) (Filter.Eventually.and self_mem_nhdsWithin ?_)
    exact (tend a b).eventually (lt_mem_nhds hK)
  have sign : ∀ᶠ s in 𝓝[<] n, 0 < h1 - s * h0 ∨ h1 - s * h0 < 0 ∧ h1 - n * h0 < 0 := by
    rcases lt_trichotomy (h1 - n * h0) 0 with h | h | h
    · filter_upwards [(tend h1 h0).eventually (gt_mem_nhds h)] with s hs using .inr ⟨hs, h⟩
    · have p := hH (by linarith only [h])
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < n)
      exact .inl (by linarith only [h, mul_lt_mul_of_pos_right hs p])
    · filter_upwards [(tend h1 h0).eventually (lt_mem_nhds h)] with s hs using .inl hs
  obtain ⟨s, ⟨s1, s2, s3⟩, s4⟩ := (base.and sign).exists
  exact ⟨s, s1, s2, s3, s4⟩

variable {x : Fin 7 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {c h : Fin 3 → ℝ} {t f g : Fin 3 → ℝ³} {m : ℝ³}

/-- The three outlines, for `i`, `j`, `k = 0`, `1`, `2`. -/
theorem core (M : Model x q n c h t f g m) (B : ∀ i l, i ≠ l → q i l < 1) (n0 : 0 < n 0 1)
    (hK : 0 < ⟪x 2 - x 6, (x 1 - x 6) - n 0 1 • (x 0 - x 6)⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have H := M.solid
  have faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m := by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨⟨_, H.t0⟩, ⟨_, H.t1⟩, ⟨_, H.t2⟩, ⟨_, H.f0⟩, ⟨_, H.f1⟩, ⟨_, H.f2⟩, ⟨_, H.g0⟩, ⟨_, H.g1⟩, ⟨_, H.g2⟩, ⟨_, M.top⟩⟩
  have hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6) := by
    intro i; rw [Fin.sum_univ_three]
    fin_cases i
    exacts [H.a0, H.a1, H.a2]
  -- the two comparisons of the literature
  have C1 : 0 < ⟪x 1 - x 6, x 3 - x 2⟫ := heightAtDirectedCornerOfNotLocally x q faces hq B hN 2 1 0 (by decide) (by decide) (by decide)
  have C2 : ⟪x 2 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ < ⟪x 3 - x 6, (x 1 - x 6) - (x 0 - x 6)⟫ := by
    have := (BaseEdgeHeights.heights_along x q faces hq B hN 0 1 2 (by decide) (by decide) (by decide) _ rfl).2
    rwa [show ![x 0, x 1, x 2] 1 - ![x 0, x 1, x 2] 0 = (x 1 - x 6) - (x 0 - x 6) from (sub_sub_sub_cancel_right _ _ _).symm] at this
  have p01 : ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0 := no_acute_perm (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) H M.top hN B
  have p02 : ⟪x 0 - x 6, x 2 - x 6⟫ ≤ 0 := no_acute_perm (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) H M.top hN B
  have p12 : ⟪x 1 - x 6, x 2 - x 6⟫ ≤ 0 := no_acute_perm (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) H M.top hN B
  have q01 : 1 < q 0 1 + q 0 2 := H.toCap.one hN
  have nz : ∀ l : Fin 7, l ≠ 6 → x l - x 6 ≠ 0 := fun l hl => sub_ne_zero.2 (H.injective.ne hl)
  have W0 : 0 < ⟪x 0 - x 6, x 0 - x 6⟫ := real_inner_self_pos.2 (nz 0 (by decide))
  have W1 : 0 < ⟪x 1 - x 6, x 1 - x 6⟫ := real_inner_self_pos.2 (nz 1 (by decide))
  -- the numbers of the ten faces
  obtain ⟨⟨t12, t13⟩, ⟨t21, t23⟩, t31, t32⟩ := H.tip
  have nt0 := H.nt0; have nt1 := H.nt1; have nt2 := H.nt2
  obtain ⟨⟨f02, f10, f21⟩, ⟨d0, -, -⟩, ⟨φ0, φ1, φ2⟩, ⟨k1, -⟩, -⟩ := H.next
  have f01 := H.nf0; have f12 := H.nf1; have f20 := H.nf2
  obtain ⟨g00, g01, g02⟩ := M.gn 0
  obtain ⟨g10, g11, g12⟩ := M.gn 1
  obtain ⟨g20, g21, g22⟩ := M.gn 2
  obtain ⟨m0, m1, m2⟩ := M.mn
  rw [M.shape.one] at g00 g11 g22
  have n01 := (M.shape.face 0 1 (by decide))
  have n02 := (M.shape.face 0 2 (by decide))
  have n10 := (M.shape.face 1 0 (by decide)).1
  have n20 := (M.shape.face 2 0 (by decide)).1
  rw [Fin.sum_univ_three, M.shape.one, one_mul] at n01 n02
  have m3 : ⟪m, x 3 - x 6⟫ = 1 := M.ntop
  have m4 : ⟪m, x 4 - x 6⟫ = 1 := (same M.top (i := 3) (by decide) (by decide)).trans M.ntop
  have m5 : ⟪m, x 5 - x 6⟫ = 1 := (same M.top (i := 3) (by decide) (by decide)).trans M.ntop
  have mlt : ∀ l : Fin 7, l ∉ ({3, 4, 5} : Finset (Fin 7)) → l ≠ 6 → ⟪m, x l - x 6⟫ < 1 := fun l hl _ =>
    (less M.top (i := 3) (by decide) hl).trans_eq M.ntop
  have h0lt : h 0 < 1 := m0 ▸ mlt 0 (by decide) (by decide)
  have h1lt : h 1 < 1 := m1 ▸ mlt 1 (by decide) (by decide)
  have h2lt : h 2 < 1 := m2 ▸ mlt 2 (by decide) (by decide)
  have Y := m4; rw [H.a1, comb, m0, m1, m2] at Y
  have Z := m5; rw [H.a2, comb, m0, m1, m2] at Z
  obtain ⟨-, ⟨-, q11p, q12p⟩, -, -, q22p⟩ := H.pos
  obtain ⟨⟨q00p, q01p, q02p⟩, ⟨q10p, -, -⟩, q20p, q21p, -⟩ := H.pos
  obtain ⟨M01, M02, M12⟩ := minors H.toCap
  have n1 : n 0 1 < 1 := n01.1
  -- the view
  have hH : h 1 = n 0 1 * h 0 → 0 < h 0 := by
    intro e
    have k : h 0 * (q 1 0 + n 0 1 * q 1 1) = 1 - h 2 * q 1 2 := by rw [e] at Y; linear_combination Y
    have : h 2 * q 1 2 < 1 := by
      nlinarith only [mul_lt_mul_of_pos_right h2lt q12p, B 1 2 (by decide)]
    exact pos_of_mul_pos_left (b := q 1 0 + n 0 1 * q 1 1) (by linarith only [k, this]) (by positivity)
  rw [inner_sub_right, real_inner_smul_right] at hK
  obtain ⟨s, s0, sn, sK, sH⟩ := exists_view_numbers n0 hK hH
  have s1 : s < 1 := sn.trans n1
  have A0 : 0 < s * ⟪x 0 - x 6, x 0 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫ := by linarith only [mul_pos s0 W0, p01]
  have XK : 0 < ⟪x 3 - x 6 - (x 2 - x 6), (x 1 - x 6) - s • (x 0 - x 6)⟫ := by
    have a : 0 < ⟪x 3 - x 6 - (x 2 - x 6), x 1 - x 6⟫ := by
      rw [sub_sub_sub_cancel_right, real_inner_comm]; exact C1
    have b : 0 < ⟪x 3 - x 6 - (x 2 - x 6), (x 1 - x 6) - (x 0 - x 6)⟫ := by rw [inner_sub_left]; linarith only [C2]
    have e : (x 1 - x 6) - s • (x 0 - x 6) = (1 - s) • (x 1 - x 6) + s • ((x 1 - x 6) - (x 0 - x 6)) := by module
    rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_pos (mul_pos (sub_pos.2 s1) a) (mul_pos s0 b)
  have g1s : 0 < 1 - s * n 1 0 := by
    nlinarith only [mul_lt_mul_of_pos_left n10 s0, s1]
  have ev : ∀ᶠ e : ℝ in 𝓝[>] 0, (0 < e ∧ e < 1) ∧
      0 < (s * ⟪x 0 - x 6, x 0 - x 6⟫ - ⟪x 0 - x 6, x 1 - x 6⟫) - e * (-⟪x 0 - x 6, x 2 - x 6⟫) ∧
      0 < (⟪x 2 - x 6, x 1 - x 6⟫ - s * ⟪x 2 - x 6, x 0 - x 6⟫) - e * ⟪x 2 - x 6, x 2 - x 6⟫ ∧
      0 < ⟪x 3 - x 6 - (x 2 - x 6), (x 1 - x 6) - s • (x 0 - x 6)⟫ - e * ⟪x 3 - x 6 - (x 2 - x 6), x 2 - x 6⟫ ∧
      0 < (n 0 1 - s) - e * n 0 2 ∧ 0 < (1 - s * n 1 0) - e * n 1 2 ∧
      (0 < n 2 1 - s * n 2 0 → 0 < (n 2 1 - s * n 2 0) - e * 1) ∧
      (0 < h 1 - s * h 0 → 0 < (h 1 - s * h 0) - e * h 2) ∧ (h 1 - s * h 0 < 0 → 0 < -(h 1 - s * h 0) - e * (-h 2)) := by
    have imp : ∀ {P : Prop} {a b : ℝ}, (P → 0 < a) → ∀ᶠ e : ℝ in 𝓝[>] 0, P → 0 < a - e * b := by
      intro P a b ha
      by_cases k : P
      · exact (ev_pos (ha k)).mono fun _ h _ => h
      · exact .of_forall fun _ h => absurd h k
    refine (Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (gt_mem_nhds one_pos))).and ?_
    refine (ev_pos A0).and ((ev_pos sK).and ((ev_pos XK).and
      ((ev_pos (sub_pos.2 sn)).and ((ev_pos g1s).and ((imp id).and ((imp id).and (imp fun k => neg_pos.2 k)))))))
  obtain ⟨e, ⟨e0, e1⟩, hI, hk, hX, hg0, hg1, hg2, hm1, hm2⟩ := ev.exists
  set u : ℝ³ := (x 1 - x 6) - s • (x 0 - x 6) - e • (x 2 - x 6) with hu
  have val : ∀ F : ℝ³, ⟪F, u⟫ = ⟪F, x 1 - x 6⟫ - s * ⟪F, x 0 - x 6⟫ - e * ⟪F, x 2 - x 6⟫ := fun F => by
    rw [hu, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  -- the heights
  have Iu : ⟪x 0 - x 6, u⟫ < 0 := by rw [val]; linarith only [hI]
  have Ku : 0 < ⟪x 2 - x 6, u⟫ := by rw [val]; exact hk
  have Ju : 0 < ⟪x 1 - x 6, u⟫ := by
    rw [val, real_inner_comm (x 0 - x 6) (x 1 - x 6)]
    linarith only [W1, mul_nonpos_of_nonneg_of_nonpos s0.le p01, mul_nonpos_of_nonneg_of_nonpos e0.le p12]
  have XKu : ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫ := by
    have : ⟪x 3 - x 6 - (x 2 - x 6), u⟫ = ⟪x 3 - x 6 - (x 2 - x 6), (x 1 - x 6) - s • (x 0 - x 6)⟫ - e * ⟪x 3 - x 6 - (x 2 - x 6), x 2 - x 6⟫ := by
      rw [hu, inner_sub_right, real_inner_smul_right]
    rw [← sub_pos, ← inner_sub_left, this]; exact hX
  have height : ∀ (a b c : ℝ), ⟪a • (x 0 - x 6) + b • (x 1 - x 6) + c • (x 2 - x 6), u⟫ =
      a * ⟪x 0 - x 6, u⟫ + b * ⟪x 1 - x 6, u⟫ + c * ⟪x 2 - x 6, u⟫ := fun a b c => comb' _ _ _ _ _ _ _
  have YI : ⟪x 0 - x 6, u⟫ < ⟪x 4 - x 6, u⟫ := by
    rw [H.a1, height]
    have := mul_pos_of_neg_of_neg (sub_neg.2 (B 1 0 (by decide))) Iu
    linarith only [this, mul_pos q11p Ju, mul_pos q12p Ku]
  have u0 : u ≠ 0 := fun k => by rw [k, inner_zero_right] at Ku; exact lt_irrefl _ Ku
  have T : ⟪x 6 - x 6, u⟫ = 0 := by rw [sub_self, inner_zero_left]
  -- the sides that occur in all three outlines
  have side : ∀ {a b : Fin 7} {F G : ℝ³} {S S' : Finset (Fin 7)}, IsOuterNormal x S F → IsOuterNormal x S' G → S ∩ S' = {a, b} →
      0 < det3 F G (x b - x a) → 0 < ⟪F, u⟫ → ⟪G, u⟫ < 0 → Side x u 0 a b :=
    fun hF hG hS hd p r => ⟨_, _, _, _, hF, hG, hS, hd, .inl p, .inl r⟩
  have ut0 : ⟪t 0, u⟫ = s := by rw [val, nt0, t12, t13]; ring
  have ut1 : ⟪t 1, u⟫ = -1 := by rw [val, nt1, t21, t23]; ring
  have ut2 : ⟪t 2, u⟫ = e := by rw [val, nt2, t31, t32]; ring
  have D := M.det
  have S1 : Side x u 0 0 6 := by
    refine side H.t2 H.t1 (by decide) ?_ (ut2 ▸ e0) (ut1 ▸ neg_one_lt_zero)
    refine TipPiercing.orient (p := x 1 - x 6) (q := x 2 - x 6) (by rw [← neg_sub, inner_neg_right, t31, neg_zero])
      (by rw [← neg_sub, inner_neg_right, t21, neg_zero]) ?_
    have d : det3 (x 1 - x 6) (x 2 - x 6) (x 6 - x 0) = -det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by
      simp only [det3, PiLp.sub_apply]; ring
    rw [d, t32, t23, nt2, nt1]; linarith only [D]
  have S2 : Side x u 0 6 2 := by
    refine side H.t0 H.t1 (by decide) ?_ (ut0 ▸ s0) (ut1 ▸ neg_one_lt_zero)
    refine TipPiercing.orient (p := x 0 - x 6) (q := x 1 - x 6) t13 t23 ?_
    rw [nt0, t21, t12, nt1]; linarith only [D]
  -- determinants
  have det : ∀ {X k : ℝ}, X = k * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) → 0 < k → 0 < X := fun e k => e ▸ mul_pos k D
  have sub : ∀ a b : Fin 7, x b - x a = (x b - x 6) - (x a - x 6) := fun a b => (sub_sub_sub_cancel_right _ _ _).symm
  have f03 : ⟪f 0, x 3 - x 6⟫ = 1 := (same H.f0 (i := 1) (by decide) (by decide)).trans f01
  have f04 : ⟪f 0, x 4 - x 6⟫ < 1 := (less H.f0 (i := 1) (j := 4) (by decide) (by decide)).trans_eq f01
  have f14 : ⟪f 1, x 4 - x 6⟫ = 1 := (same H.f1 (i := 2) (by decide) (by decide)).trans f12
  have g03 : ∀ l : Fin 7, l ∈ ({0, 4, 5} : Finset (Fin 7)) → ⟪g 0, x l - x 6⟫ = 1 := fun l hl => (same H.g0 (i := 0) (by decide) hl).trans g00
  have g13 : ∀ l : Fin 7, l ∈ ({1, 3, 5} : Finset (Fin 7)) → ⟪g 1, x l - x 6⟫ = 1 := fun l hl => (same H.g1 (i := 1) (by decide) hl).trans g11
  have g23 : ∀ l : Fin 7, l ∈ ({2, 3, 4} : Finset (Fin 7)) → ⟪g 2, x l - x 6⟫ = 1 := fun l hl => (same H.g2 (i := 2) (by decide) hl).trans g22
  have uf1 : ⟪f 1, u⟫ < 0 := by
    have : q 1 1 * ⟪f 1, x 1 - x 6⟫ < 0 := by
      have := H.next.2.1.2.1
      have k := H.toCap.excess.1.2.1
      have l : 1 < q 1 0 + q 1 2 := by
        have := (H.cycle.toCap).one (not_cycle hN)
        simpa [add_comm] using this
      linarith only [this, l]
    have neg : ⟪f 1, x 1 - x 6⟫ < 0 := neg_of_mul_neg_right this q11p.le
    rw [val, f10, f12]; linarith only [neg, s0, e0]
  have ug0 : 0 < ⟪g 0, u⟫ := by rw [val, g00, g01, g02]; linarith only [hg0]
  have ug1 : 0 < ⟪g 1, u⟫ := by rw [val, g10, g11, g12]; linarith only [hg1]
  have uf0 : 0 < ⟪f 0, u⟫ := by
    have : q 0 0 * ⟪f 0, x 0 - x 6⟫ < 0 := by linarith only [d0, q01]
    have neg : ⟪f 0, x 0 - x 6⟫ < 0 := neg_of_mul_neg_right this q00p.le
    rw [val, f01, f02]; linarith only [mul_neg_of_pos_of_neg s0 neg, e1]
  have ug2 : ⟪g 2, u⟫ = n 2 1 - s * n 2 0 - e := by rw [val, g20, g21, g22, mul_one]
  have um : ⟪m, u⟫ = h 1 - s * h 0 - e * h 2 := by rw [val, m0, m1, m2]
  have S5 : Side x u 0 4 0 := by
    refine side H.g0 H.f1 (by decide) (by
      rw [sub 4 0]
      refine side_of_one (w := x 2 - x 6) (g03 4 (by decide)) (g03 0 (by decide)) f14 ((same H.f1 (i := 2) (by decide) (by decide)).trans f12)
       f12 (by rw [g02]; exact n02.1) ?_
      exact det (k := q 1 1) (by rw [H.a1]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring) q11p
      ) ug0 uf1
  have g2v : 0 < ⟪g 2, u⟫ ∨ ⟪g 2, u⟫ < 0 := by
    rw [ug2]
    by_cases k : 0 < n 2 1 - s * n 2 0
    · exact .inl (by linarith only [hg2 k])
    · exact .inr (by linarith only [k, e0])
  rcases g2v with v | v
  · -- the outline with four corners
    have S3 : Side x u 0 2 4 := by
      refine side H.g2 H.f1 (by decide) (by
      rw [sub 2 4]
      refine side_of_one (w := x 0 - x 6) (g23 2 (by decide)) (g23 4 (by decide)) ((same H.f1 (i := 2) (by decide) (by decide)).trans f12) f14
         f10 (by rw [g20]; exact n20) ?_
      exact det (k := q 1 1) (by rw [H.a1]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring) q11p
      ) v uf1
    refine hN (rim4 H.injective u0 0 6 2 4 (by decide) S1 S2 S3 S5 (fun a _ _ _ => ?_) fun _ b _ _ => ?_)
    · rw [T] at a; exact absurd a (not_le.2 Iu)
    · rw [T] at b; exact absurd b (not_le.2 Ku)
  have S3 : Side x u 0 2 3 := by
    refine side H.f0 H.g2 (by decide) (by
      rw [sub 2 3]
      refine side_of_one (w := x 4 - x 6) ((same H.f0 (i := 1) (by decide) (by decide)).trans f01) f03 (g23 2 (by decide)) (g23 3 (by decide))
       (g23 4 (by decide)) f04 ?_
      exact det (k := q 1 0 * q 0 1 - q 1 1 * q 0 0) (by rw [H.a0, H.a1]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring) (by linear_combination M01)
      ) uf0 v
  rcases sH with mp | ⟨mneg, mn0⟩
  · -- the outline with five corners
    have um0 : 0 < ⟪m, u⟫ := by rw [um]; exact hm1 mp
    have S4 : Side x u 0 3 4 := by
      refine side M.top H.g2 (by decide) (by
      rw [sub 3 4]
      refine side_of_one (w := x 2 - x 6) m3 m4 (g23 3 (by decide)) (g23 4 (by decide)) (g23 2 (by decide))
         (by rw [m2]; exact h2lt) ?_
      exact det (k := q 1 0 * q 0 1 - q 1 1 * q 0 0) (by rw [H.a0, H.a1]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring) (by linear_combination M01)
      ) um0 v
    refine hN (rim5' H.injective u0 0 6 2 3 4 (by decide) S1 S2 S3 S4 S5 ?_ ?_ XKu)
    · exact YI
    · rw [T]; exact Ku
  -- the outline with six corners
  have um0 : ⟪m, u⟫ < 0 := by rw [um]; linarith only [hm2 mneg]
  have S4 : Side x u 0 3 5 := by
    refine side H.g1 M.top (by decide) (by
      rw [sub 3 5]
      refine side_of_one' (w := x 1 - x 6) (g13 3 (by decide)) (g13 5 (by decide)) m3 m5 (g13 1 (by decide))
       (by rw [m1]; exact h1lt) ?_
      exact det (k := q 0 2 * q 2 0 - q 0 0 * q 2 2) (by rw [H.a0, H.a2]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring) (by linear_combination M02)
      ) ug1 um0
  have S6 : Side x u 0 5 4 := by
    refine side H.g0 M.top (by decide) (by
      rw [sub 5 4]
      refine side_of_one' (w := x 0 - x 6) (g03 5 (by decide)) (g03 4 (by decide)) m5 m4 (g03 0 (by decide))
       (by rw [m0]; exact h0lt) ?_
      exact det (k := q 2 1 * q 1 2 - q 2 2 * q 1 1) (by rw [H.a1, H.a2]; simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring) (by linear_combination M12)
      ) ug0 um0
  -- the point `A 2` is higher than `A 1`
  have key : (h 1 - n 0 1 * h 0) * (q 2 1 * q 1 2 - q 1 1 * q 2 2) = (1 - h 0) * (q 1 2 - q 2 2) := by
    have a : q 1 0 = 1 - n 0 1 * q 1 1 - n 0 2 * q 1 2 := by linear_combination n01.2
    have b : q 2 0 = 1 - n 0 1 * q 2 1 - n 0 2 * q 2 2 := by linear_combination n02.2
    rw [a] at Y; rw [b] at Z
    linear_combination q 1 2 * Z - q 2 2 * Y
  have lf : q 1 2 < q 2 2 := by
    have := mul_neg_of_neg_of_pos mn0 (show 0 < q 2 1 * q 1 2 - q 1 1 * q 2 2 by linear_combination M12)
    rw [key] at this
    exact sub_neg.1 (neg_of_mul_neg_right this (sub_pos.2 h0lt).le)
  have he : q 1 1 < q 2 1 := by
    have a : q 1 1 * q 1 2 < q 2 1 * q 1 2 := by
      linarith only [M12, mul_lt_mul_of_pos_left lf q11p]
    exact lt_of_mul_lt_mul_right a q12p.le
  have gd : q 2 0 < q 1 0 := by
    have a : q 1 0 - q 2 0 = n 0 1 * (q 2 1 - q 1 1) + n 0 2 * (q 2 2 - q 1 2) := by linear_combination n01.2 - n02.2
    rcases le_or_gt 0 (n 0 2) with r | r
    · linarith only [a, mul_pos n0 (sub_pos.2 he), mul_nonneg r (sub_pos.2 lf).le]
    · have k : q 1 1 * (q 1 0 - q 2 0) = (1 - q 1 0) * (q 2 1 - q 1 1) - n 0 2 * (q 1 2 * q 2 1 - q 1 1 * q 2 2) := by
        linear_combination q 1 1 * a + (q 2 1 - q 1 1) * n01.2
      have : 0 < q 1 1 * (q 1 0 - q 2 0) := by
        rw [k]
        linarith only [mul_pos (sub_pos.2 (B 1 0 (by decide))) (sub_pos.2 he), mul_neg_of_neg_of_pos r (sub_pos.2 M12)]
      exact sub_pos.1 (pos_of_mul_pos_right this q11p.le)
  have ZY : ⟪x 4 - x 6, u⟫ < ⟪x 5 - x 6, u⟫ := by
    rw [H.a1, H.a2, height, height]
    linarith only [mul_neg_of_pos_of_neg (sub_pos.2 gd) Iu, mul_pos (sub_pos.2 he) Ju, mul_pos (sub_pos.2 lf) Ku]
  -- only the corners `A 0` and `A 2` can be higher than both neighbors
  have hs : ∀ i : Fin 6, Side x u 0 ((![0, 6, 2, 3, 5, 4] : Fin 6 → Fin 7) i) ((![0, 6, 2, 3, 5, 4] : Fin 6 → Fin 7) (i + 1)) := by
    intro i; fin_cases i
    exacts [S1, S2, S3, S4, S6, S5]
  have hn : Function.Injective (![0, 6, 2, 3, 5, 4] : Fin 6 → Fin 7) := by decide
  refine hN (rim H.injective u0 6 (by norm_num) (![0, 6, 2, 3, 5, 4] : Fin 6 → Fin 7) hn hs ?_)
  intro i j e1 e2 e3 a1 a2 b1 b2
  have peak : ∀ i : Fin 6, ⟪x ((![0, 6, 2, 3, 5, 4] : Fin 6 → Fin 7) (i - 1)), u⟫ ≤ ⟪x ((![0, 6, 2, 3, 5, 4] : Fin 6 → Fin 7) i), u⟫ →
      ⟪x ((![0, 6, 2, 3, 5, 4] : Fin 6 → Fin 7) (i + 1)), u⟫ ≤ ⟪x ((![0, 6, 2, 3, 5, 4] : Fin 6 → Fin 7) i), u⟫ → i = 3 ∨ i = 4 := by
    intro i a b
    have a' := (TipPiercing.heights _ _).1 a
    have b' := (TipPiercing.heights _ _).1 b
    fin_cases i
    · exact absurd (show ⟪x 6 - x 6, u⟫ ≤ ⟪x 0 - x 6, u⟫ from b') (by rw [T]; exact not_le.2 Iu)
    · exact absurd (show ⟪x 2 - x 6, u⟫ ≤ ⟪x 6 - x 6, u⟫ from b') (by rw [T]; exact not_le.2 Ku)
    · exact absurd (show ⟪x 3 - x 6, u⟫ ≤ ⟪x 2 - x 6, u⟫ from b') (not_le.2 XKu)
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd (show ⟪x 5 - x 6, u⟫ ≤ ⟪x 4 - x 6, u⟫ from a') (not_le.2 ZY)
  rcases peak i a1 a2 with rfl | rfl <;> rcases peak j b1 b2 with rfl | rfl
  exacts [e1 rfl, e2 rfl, e3 rfl, e1 rfl]

theorem _root_.MinimalityExtra.tipArcRowLocally : TipArcRowLocally := by
  intro p q n c H i j k hp S hH B hij hjk hik n0 hK
  refine of_order hp (shape_of S) hH hij hjk hik (fun π p' => 0 < ⟪p' 2, p' 1 - n (π 0) (π 1) • p' 0⟫) ?_ ?_ ?_
  · intro π p' k
    have e : -p' 1 - n (π 0) (π 1) • -p' 0 = -(p' 1 - n (π 0) (π 1) • p' 0) := by module
    change 0 < ⟪-p' 2, -p' 1 - n (π 0) (π 1) • -p' 0⟫
    rw [e, inner_neg_neg]; exact k
  · rintro π rfl rfl rfl
    exact hK
  · rintro π p' rfl rfl rfl k t f g m M
    have e : ∀ l, pts p' (fun i j => q (π i) (π j)) l - pts p' (fun i j => q (π i) (π j)) 6 = pts p' (fun i j => q (π i) (π j)) l := fun l => sub_zero _
    refine core M (fun a b h => B _ _ (π.injective.ne h)) n0 ?_
    rw [e, e, e]
    exact k

/-! ## An example -/

/-- The coefficients of the Septopert. -/
noncomputable def sept : Fin 3 → Fin 3 → ℝ := ![![2 / 7, 11 / 14, 11 / 14], ![11 / 14, 2 / 7, 11 / 14], ![11 / 14, 11 / 14, 2 / 7]]

/-- The edges at the tip of the example: right angles, except that `p 2` leans away from `p 0`. -/
noncomputable def lean2 : Fin 3 → ℝ³ := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[-(1 / 4), 0, 1]]

/-- The statement applies to this solid, with `i`, `j`, `k = 0`, `1`, `2`: The three angles at the tip are not acute. -/
example : IsLocallyRupert (tipAndTwoTriangles lean2 sept) := by
  refine tipArcRowLocally lean2 sept ![![1, 1 / 5, 1 / 5], ![1 / 5, 1, 1 / 5], ![1 / 5, 1 / 5, 1]] ![1 / 3, 1 / 3, 1 / 3] ![7 / 13, 7 / 13, 7 / 13] 0 1 2
    ?_ ?_ ?_ ?_ (by decide) (by decide) (by decide) (by norm_num) ?_
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fin.sum_univ_three] at ha
    have h0 := congrArg (fun v : ℝ³ => v 0) ha
    have h1 := congrArg (fun v : ℝ³ => v 1) ha
    have h2 := congrArg (fun v : ℝ³ => v 2) ha
    simp [lean2] at h0 h1 h2
    intro i; fin_cases i
    · change a 0 = 0; rw [h2] at h0; linarith
    · exact h1
    · exact h2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [sept]
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i <;> norm_num [sept, Fin.sum_univ_three]
    · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [sept, Fin.sum_univ_three]
    · intro i; fin_cases i <;> rfl
    · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [sept, Fin.sum_univ_three]
    · intro i; fin_cases i <;> norm_num [sept, Fin.sum_univ_three]
  · intro l; fin_cases l <;> norm_num [sept, Fin.sum_univ_three]
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [sept]
  · norm_num [lean2, PiLp.inner_apply, Fin.sum_univ_three]

end TipArcRow

end MinimalityExtra
