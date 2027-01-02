module

public import MinimalityExtra.LongEdges.ShortTipEdgeNumbers
public import MinimalityExtra.LongSide
public import MinimalityExtra.NopertWidth
public import MinimalityExtra.SameFacesBelowOne
public import MinimalityExtra.CappedOctahedron.Statements16

/-!
# A capped octahedron with a short edge at the tip

A solid with a tip, in the parallelepiped of three edges at the tip. If no angle between the edges is acute, if the triangle of their ends is acute, and if one edge
is five times as long as another one, then the solid is Rupert.

- `parseval`: inner products in an orthonormal frame.
- `long_mid_short`, `rupert_of_ratio`, `rupert_of_sides`: the passage, with two perpendicular chords of the triangle of the ends.
- `in_parallelepiped`: an octahedron with one capped face is in the parallelepiped, if its coordinates are below one.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.ShortTipEdge

/-! ## The passage -/

theorem parseval {e f g : ℝ³} (ee : ⟪e, e⟫ = 1) (ff : ⟪f, f⟫ = 1) (gg : ⟪g, g⟫ = 1) (ef : ⟪e, f⟫ = 0) (eg : ⟪e, g⟫ = 0) (fg : ⟪f, g⟫ = 0) (v w : ℝ³) :
    ⟪v, w⟫ = ⟪e, v⟫ * ⟪e, w⟫ + ⟪f, v⟫ * ⟪f, w⟫ + ⟪g, v⟫ * ⟪g, w⟫ := by
  have o : Orthonormal ℝ ![e, f, g] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    exacts [ee, ef, eg, (real_inner_comm _ _).trans ef, ff, fg, (real_inner_comm _ _).trans eg, (real_inner_comm _ _).trans fg, gg]
  let b := (basisOfOrthonormalOfCardEqFinrank o (by simp)).toOrthonormalBasis (by simpa using o)
  have h := b.sum_inner_mul_inner v w
  have hb : ∀ i, b i = ![e, f, g] i := fun i => by simp [b]
  rw [← h, Fin.sum_univ_three, hb, hb, hb, real_inner_comm _ v, real_inner_comm _ v, real_inner_comm _ v]
  rfl

/-- A frame for two vectors and a third one: `f` and `g` are perpendicular to `u`, the second vector is in the plane of `u` and `f`, and three of the coordinates are not negative
or not positive. -/
theorem exists_frame {u v w : ℝ³} (h : ∀ f g : ℝ³, ⟪f, f⟫ = 1 → ⟪g, g⟫ = 1 → ⟪f, u⟫ = 0 → ⟪g, u⟫ = 0 → ⟪f, g⟫ = 0 → ⟪g, v⟫ = 0 → 0 < ⟪f, v⟫ → ⟪f, w⟫ ≤ 0) :
    ∃ f g : ℝ³, ⟪f, f⟫ = 1 ∧ ⟪g, g⟫ = 1 ∧ ⟪f, u⟫ = 0 ∧ ⟪g, u⟫ = 0 ∧ ⟪f, g⟫ = 0 ∧ ⟪g, v⟫ = 0 ∧ 0 ≤ ⟪f, v⟫ ∧ ⟪f, w⟫ ≤ 0 ∧ 0 ≤ ⟪g, w⟫ := by
  obtain ⟨g, gg, gu, gv, gw⟩ : ∃ g : ℝ³, ⟪g, g⟫ = 1 ∧ ⟪g, u⟫ = 0 ∧ ⟪g, v⟫ = 0 ∧ 0 ≤ ⟪g, w⟫ := by
    obtain ⟨g, gg, gu, gv⟩ := NopertWidth.exists_unit_orth u v
    rcases le_total 0 ⟪g, w⟫ with c | c
    · exact ⟨g, gg, gu, gv, c⟩
    · exact ⟨-g, by rwa [inner_neg_neg], by rw [inner_neg_left, gu, neg_zero], by rw [inner_neg_left, gv, neg_zero], by rw [inner_neg_left]; linarith⟩
  obtain ⟨f, ff, fu, fg⟩ := NopertWidth.exists_unit_orth u g
  have ff' : ⟪-f, -f⟫ = 1 := by rwa [inner_neg_neg]
  have fu' : ⟪-f, u⟫ = 0 := by rw [inner_neg_left, fu, neg_zero]
  have fg' : ⟪-f, g⟫ = 0 := by rw [inner_neg_left, fg, neg_zero]
  rcases lt_trichotomy ⟪f, v⟫ 0 with c | c | c
  · have c' : 0 < ⟪-f, v⟫ := by rw [inner_neg_left]; linarith
    exact ⟨-f, g, ff', gg, fu', gu, fg', gv, c'.le, h _ _ ff' gg fu' gu fg' gv c', gw⟩
  · rcases le_total ⟪f, w⟫ 0 with d | d
    · exact ⟨f, g, ff, gg, fu, gu, fg, gv, c.ge, d, gw⟩
    · exact ⟨-f, g, ff', gg, fu', gu, fg', gv, by rw [inner_neg_left, c, neg_zero], by rw [inner_neg_left]; linarith, gw⟩
  · exact ⟨f, g, ff, gg, fu, gu, fg, gv, c.le, h _ _ ff gg fu gu fg gv c, gw⟩

section Passage

variable {V : Finset ℝ³} {T : ℝ³} {p : Fin 3 → ℝ³}

/-- The edge `i` is the longest one, and the edge `k` is short. -/
theorem long_mid_short (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (hp : ∀ l, T + p l ∈ V)
    (hV : ∀ v ∈ V, ∃ m : Fin 3 → ℝ, (∀ l, 0 ≤ m l ∧ m l ≤ 1) ∧ v - T = ∑ l, m l • p l) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ij : ⟪p i, p j⟫ ≤ 0) (ik : ⟪p i, p k⟫ ≤ 0) (jk : ⟪p j, p k⟫ ≤ 0) (Di : 0 < ⟪p j - p i, p k - p i⟫) (Dj : 0 < ⟪p i - p j, p k - p j⟫)
    (Dk : 0 < ⟪p i - p k, p j - p k⟫)
    (hj : ‖p j‖ ≤ ‖p i‖) (hk : 5 * ‖p k‖ ≤ ‖p i‖) : IsRupert V := by
  obtain ⟨L, hL⟩ : ∃ L, L = ‖p i‖ := ⟨_, rfl⟩
  rw [← hL] at hj hk
  have L0 : 0 < L := by
    rcases (hL ▸ norm_nonneg (p i) : 0 ≤ L).eq_or_lt with e | e
    · have h1 : p i = 0 := norm_eq_zero.1 (by rw [← hL, ← e])
      have h2 : p k = 0 := norm_le_zero_iff.1 (by linarith)
      simp [h1, h2] at Di
    · exact e
  obtain ⟨e, he⟩ : ∃ e, e = L⁻¹ • p i := ⟨_, rfl⟩
  have LL : ⟪p i, p i⟫ = L ^ 2 := by rw [real_inner_self_eq_norm_sq, hL]
  have ee : ⟪e, e⟫ = 1 := by rw [he, real_inner_smul_left, real_inner_smul_right, LL]; field_simp
  have ei : ⟪e, p i⟫ = L := by rw [he, real_inner_smul_left, LL]; field_simp
  have perp : ∀ f : ℝ³, ⟪f, p i⟫ = 0 → ⟪e, f⟫ = 0 := fun f hf => by rw [he, real_inner_smul_left, real_inner_comm, hf, mul_zero]
  have et : ∀ w, ⟪e, w⟫ = L⁻¹ * ⟪p i, w⟫ := fun w => by rw [he, real_inner_smul_left]
  have tj : ⟪e, p j⟫ ≤ 0 := by rw [et]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) ij
  have tk : ⟪e, p k⟫ ≤ 0 := by rw [et]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) ik
  obtain ⟨f, g, ff, gg, fi, gi, fg, gj, fj, fk, gk⟩ := exists_frame (u := p i) (v := p j) (w := p k) fun f g ff gg fi gi fg gj fj => by
    have h := parseval ee ff gg (perp f fi) (perp g gi) fg (p j) (p k)
    rw [gj, zero_mul, add_zero] at h
    exact nonpos_of_mul_nonpos_right (by linarith [mul_nonneg_of_nonpos_of_nonpos tj tk]) fj
  have E := parseval ee ff gg (perp f fi) (perp g gi) fg
  obtain ⟨t, ht⟩ : ∃ t, t = -⟪e, p j⟫ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = -⟪e, p k⟫ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = ⟪f, p j⟫ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = -⟪f, p k⟫ := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = ⟪g, p k⟫ := ⟨_, rfl⟩
  have ej : ⟪e, p j⟫ = -t := by rw [ht, neg_neg]
  have ek : ⟪e, p k⟫ = -r := by rw [hr, neg_neg]
  have fk' : ⟪f, p k⟫ = -b := by rw [hb, neg_neg]
  have t0 : 0 ≤ t := by linarith
  have r0 : 0 ≤ r := by linarith
  have a0 : 0 ≤ a := by rw [ha]; exact fj
  have b0 : 0 ≤ b := by linarith
  have h0 : 0 ≤ h := by rw [hh]; exact gk
  have Ejj : t ^ 2 + a ^ 2 ≤ L ^ 2 := by
    have h1 := E (p j) (p j)
    rw [ej, ← ha, gj, real_inner_self_eq_norm_sq] at h1
    linarith [pow_le_pow_left₀ (norm_nonneg _) hj 2]
  have Ekk : 25 * (b ^ 2 + h ^ 2) ≤ L ^ 2 := by
    have h1 := E (p k) (p k)
    rw [ek, fk', ← hh, real_inner_self_eq_norm_sq] at h1
    linarith [pow_le_pow_left₀ (by positivity) hk 2, sq_nonneg r]
  -- the two chords
  have Di' : 0 < ⟪p k - p i, p j - p i⟫ := by rw [real_inner_comm]; exact Di
  have Dj' : 0 < ⟪p k - p j, p i - p j⟫ := by rw [real_inner_comm]; exact Dj
  have sub (v w : ℝ³) : (T + v) - (T + w) = v - w := add_sub_add_left_eq_sub _ _ _
  obtain ⟨z, hz, z0, z2⟩ := LongSide.foot (P := T + p k) (Q := T + p i) (S := T + p j) (u := ⟪p i - p k, p j - p k⟫) (v := ⟪p k - p i, p j - p i⟫)
    (w := ⟪p k - p j, p i - p j⟫) (by rw [sub, sub]) (by rw [sub, sub]) (by rw [sub, sub]) Di' Dj'
  rw [sub] at z0
  obtain ⟨s, hs⟩ : ∃ s, s = ‖p j - p i‖ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = ‖T + p k - z‖ := ⟨_, rfl⟩
  rw [← hH] at z2
  have s2 : s ^ 2 = (L + t) ^ 2 + a ^ 2 := by
    rw [hs, ← real_inner_self_eq_norm_sq, E]
    simp only [inner_sub_right, ei, ej, ← ha, fi, gi, gj]
    ring
  have s0 : 0 < s := by
    refine (hs ▸ norm_nonneg _ : 0 ≤ s).lt_of_ne fun h1 => ?_
    rw [← h1] at s2
    nlinarith
  have H2 : H ^ 2 * s ^ 2 = h ^ 2 * s ^ 2 + (a * r + L * a + (L + t) * b) ^ 2 := by
    have e1 : s ^ 2 = ⟪p k - p i, p j - p i⟫ + ⟪p k - p j, p i - p j⟫ := by
      rw [hs, ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_comm (p i) (p j)]
      ring
    conv_lhs => rw [e1, z2]
    rw [s2]
    simp only [E (_ - _) (_ - _), inner_sub_right, ei, ej, ek, ← ha, fk', ← hh, fi, gi, gj]
    ring
  have H3 : h ^ 2 * s ^ 2 + (L * (a + b)) ^ 2 ≤ H ^ 2 * s ^ 2 := by
    rw [H2]
    have : L * (a + b) ≤ a * r + L * a + (L + t) * b := by linarith [mul_nonneg a0 r0, mul_nonneg t0 b0]
    linarith [pow_le_pow_left₀ (by positivity) this 2]
  have H0 : 0 < H := by
    refine (hH ▸ norm_nonneg _ : 0 ≤ H).lt_of_ne fun h1 => ?_
    have := add_pos (add_pos (mul_pos Dk Di') (mul_pos Di' Dj')) (mul_pos Dj' Dk)
    rw [← z2] at this
    rw [← h1] at this
    simp at this
  have hz' : z ∈ convexHull ℝ (V : Set ℝ³) := (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_coe.2 (hp i))) (subset_convexHull ℝ _ (mem_coe.2 (hp j))) hz
  have hull : ∀ l, T + p l ∈ convexHull ℝ (V : Set ℝ³) := fun l => subset_convexHull ℝ _ (mem_coe.2 (hp l))
  have o : ⟪(T + p j) - (T + p i), (T + p k) - z⟫ = 0 := by rw [sub, real_inner_comm]; exact z0
  -- the box
  have box : ∀ v ∈ V, ⟪f, T⟫ - b ≤ ⟪f, v⟫ ∧ ⟪f, v⟫ ≤ ⟪f, T⟫ - b + (a + b) ∧ ⟪g, T⟫ ≤ ⟪g, v⟫ ∧ ⟪g, v⟫ ≤ ⟪g, T⟫ + h := fun v hv => by
    obtain ⟨m, hm, e1⟩ := hV v hv
    rw [SameFaces.sum_three hij hjk hik] at e1
    have f1 := congrArg (fun w => ⟪f, w⟫) e1
    have g1 := congrArg (fun w => ⟪g, w⟫) e1
    simp only [inner_sub_right, TipPiercing.comb, fi, gi, gj, ← ha, fk', ← hh] at f1 g1
    have q1 := mul_nonneg (hm j).1 a0
    have q2 := mul_nonneg (hm k).1 b0
    have q3 := mul_nonneg (hm k).1 h0
    have q4 := mul_le_mul_of_nonneg_right (hm j).2 a0
    have q5 := mul_le_mul_of_nonneg_right (hm k).2 b0
    have q6 := mul_le_mul_of_nonneg_right (hm k).2 h0
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rcases numbers_scaled L0 a0 t0 b0 h0 (by linarith) Ekk s0 s2 H0 H3 with c | c
  · refine isRupert_of_perpendicular_chords V hsol _ _ _ _ (hull i) (hull j) hz' (hull k) o f g ff gg fg _ _ _ _ box ?_
    rw [← hH, sub, ← hs]; exact c
  · refine isRupert_of_perpendicular_chords V hsol _ _ _ _ (hull i) (hull j) hz' (hull k) o g f gg ff (by rw [real_inner_comm]; exact fg) _ _ _ _
      (fun v hv => ⟨(box v hv).2.2.1, (box v hv).2.2.2, (box v hv).1, (box v hv).2.1⟩) ?_
    rw [← hH, sub, ← hs]; exact c

theorem rupert_of_ratio (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (hp : ∀ l, T + p l ∈ V)
    (hV : ∀ v ∈ V, ∃ m : Fin 3 → ℝ, (∀ l, 0 ≤ m l ∧ m l ≤ 1) ∧ v - T = ∑ l, m l • p l) (tip : ∀ i j, i ≠ j → ⟪p i, p j⟫ ≤ 0)
    (acute : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < ⟪p j - p i, p k - p i⟫) (a b : Fin 3) (hab : 5 * ‖p b‖ ≤ ‖p a‖) : IsRupert V := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun l => ‖p l‖
  obtain ⟨k, hk⟩ := Finite.exists_min fun l => ‖p l‖
  have h1 : 5 * ‖p k‖ ≤ ‖p i‖ := by linarith [hi a, hk b]
  have hik : i ≠ k := by
    rintro rfl
    have h2 : p i = 0 := norm_le_zero_iff.1 (by linarith)
    obtain ⟨j, k, hij, hjk, hik⟩ := RightAngledComparison.others i
    have h3 := acute i j k hij hjk hik
    rw [h2, sub_zero, sub_zero] at h3
    exact h3.not_ge (tip j k hjk)
  obtain ⟨j, hkj, hij⟩ := RightAngledComparison.third hik
  exact long_mid_short hsol hp hV hij hkj.symm hik (tip i j hij) (tip i k hik) (tip j k hkj.symm) (acute i j k hij hkj.symm hik) (acute j i k hij.symm hik hkj.symm)
    (acute k i j hik.symm hij hkj) (hi j) h1

/-- If one side of the triangle of the ends is `17 / 4` times as long as another one, then one edge is five times as long as another one. -/
theorem ratio_of_sides (tip : ∀ i j, i ≠ j → ⟪p i, p j⟫ ≤ 0) (acute : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < ⟪p j - p i, p k - p i⟫) (a b c d : Fin 3) (hab : a ≠ b)
    (h : 17 / 4 * ‖p a - p b‖ ≤ ‖p c - p d‖) : ∃ a b, 5 * ‖p b‖ ≤ ‖p a‖ := by
  by_contra! hN
  have pos : ∀ l, 0 < ‖p l‖ := fun l => by
    have h1 := hN l l
    linarith [norm_nonneg (p l)]
  have side : 0 < ‖p a - p b‖ := by
    obtain ⟨k, hbk, hak⟩ := RightAngledComparison.third hab
    have h1 := acute a b k hab hbk hak
    refine norm_pos_iff.2 fun h2 => ?_
    rw [← neg_sub (p a), h2, neg_zero, inner_zero_left] at h1
    exact lt_irrefl _ h1
  have key : ∀ l m n : Fin 3, l ≠ m → 17 / 4 * ‖p l - p m‖ ≤ ‖p l - p n‖ → False := fun l m n hlm h1 => by
    have h2 : ‖p l‖ ^ 2 + ‖p m‖ ^ 2 ≤ ‖p l - p m‖ ^ 2 := by
      rw [norm_sub_sq_real]; linarith [tip l m hlm]
    refine sides (pos l) (pos m) (pos n) (hN n l) (hN n m) ?_
    have h3 := pow_le_pow_left₀ (by positivity) (h1.trans (norm_sub_le _ _)) 2
    rw [mul_pow] at h3
    linarith
  have cases : ∀ a b c d : Fin 3, a ≠ b → c = d ∨ (c = a ∨ d = a) ∨ (c = b ∨ d = b) := by decide
  rcases cases a b c d hab with rfl | (rfl | rfl) | (rfl | rfl)
  · rw [sub_self, norm_zero] at h
    linarith
  · exact key _ _ _ hab h
  · exact key _ _ c hab (by rwa [norm_sub_rev (p d) (p c)])
  · exact key _ _ d hab.symm (by rwa [norm_sub_rev (p c) (p a)])
  · exact key _ _ c hab.symm (by rwa [norm_sub_rev (p d) (p a), norm_sub_rev (p d) (p c)])

end Passage

theorem _root_.MinimalityExtra.solidInParallelepipedWithAnEdgeFiveTimesAnother : SolidInParallelepipedWithAnEdgeFiveTimesAnother :=
  fun _ _ _ hsol hp hV tip acute a b h => rupert_of_ratio hsol hp hV tip acute a b h

/-! ## The capped octahedron -/

open TipPiercing

theorem _root_.MinimalityExtra.diagonalCoordinatesBelowOne : DiagonalCoordinatesBelowOne := by
  intro x q nine hq B hs i
  obtain ⟨t, f, g, H⟩ := exists_solid nine hq
  obtain ⟨j, k, hij, hjk, hik⟩ := RightAngledComparison.others i
  exact H.nums.diag_lt_one hij hjk hik hs (B j i hij.symm) (B k i hik.symm)

section Solid

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ}

/-- What we use about a solid that is not locally Rupert. The edges at the tip are `p l`. -/
structure Facts (x : Fin 7 → ℝ³) (p : Fin 3 → ℝ³) : Prop where
  solid : (interior (convexHull ℝ ((univ.image x : Finset ℝ³) : Set ℝ³))).Nonempty
  ends : ∀ l, x 6 + p l ∈ univ.image x
  inside : ∀ v ∈ univ.image x, ∃ m : Fin 3 → ℝ, (∀ l, 0 ≤ m l ∧ m l ≤ 1) ∧ v - x 6 = ∑ l, m l • p l
  tip : ∀ i j, i ≠ j → ⟪p i, p j⟫ ≤ 0
  acute : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < ⟪p j - p i, p k - p i⟫

theorem facts (ten : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (B : ∀ i l, i ≠ l → q i l < 1) (hN : ¬ IsLocallyRupert (univ.image x))
    {p : Fin 3 → ℝ³} (hp : p = fun l => ![x 0, x 1, x 2] l - x 6) : Facts x p := by
  obtain ⟨t, f, g, H⟩ := exists_solid (AcuteBase.nine_of_ten ten) hq
  obtain ⟨n, hn⟩ := ten {3, 4, 5} (by decide)
  have diag := diagonalCoordinatesBelowOne x q (AcuteBase.nine_of_ten ten) hq B (Below.sum_le H.toCap (not_opens hN))
  have unit : ∀ k : Fin 3, ∃ m : Fin 3 → ℝ, (∀ l, 0 ≤ m l ∧ m l ≤ 1) ∧ ![x 0, x 1, x 2] k - x 6 = ∑ l, m l • p l := fun k => by
    refine ⟨fun l => if l = k then 1 else 0, fun l => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp [hp]
  have cap : ∀ k : Fin 3, ∃ m : Fin 3 → ℝ, (∀ l, 0 ≤ m l ∧ m l ≤ 1) ∧ ![x 3, x 4, x 5] k - x 6 = ∑ l, m l • p l := fun k => by
    refine ⟨q k, fun l => ⟨(H.nums.pos k l).le, ?_⟩, by rw [hq, hp]⟩
    rcases eq_or_ne k l with rfl | h
    exacts [(diag k).le, (B k l h).le]
  refine ⟨LongSide.solid_interior H, fun l => ?_, fun v hv => ?_, fun i j hij => ?_, fun i j k hij hjk hik => ?_⟩
  · rw [hp]
    fin_cases l <;> simp
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    fin_cases i
    exacts [unit 0, unit 1, unit 2, cap 0, cap 1, cap 2, ⟨fun _ => 0, fun _ => by norm_num, by simp⟩]
  · obtain ⟨k, hjk, hik⟩ := RightAngledComparison.third hij
    rw [hp]; exact AcuteBase.no_acute_perm hij hjk hik H hn hN B
  · rw [hp]
    simpa only [sub_sub_sub_cancel_right] using (baseIsAcuteForCoordinatesBelowOne x q ten hq B hN i j k hij hjk hik).2

theorem _root_.MinimalityExtra.cappedOctahedronWithATipEdgeFiveTimesAnother : CappedOctahedronWithATipEdgeFiveTimesAnother := by
  intro x q ten hq B a b h
  by_contra hR
  have F := facts ten hq B (fun h => hR h.isRupert) rfl
  exact hR (rupert_of_ratio F.solid F.ends F.inside F.tip F.acute a b h)

theorem _root_.MinimalityExtra.cappedOctahedronWithABaseSideFourTimesAnother : CappedOctahedronWithABaseSideFourTimesAnother := by
  intro x q ten hq B a b c d hab h
  by_contra hR
  have F := facts ten hq B (fun h => hR h.isRupert) rfl
  obtain ⟨m, n, h1⟩ := ratio_of_sides F.tip F.acute a b c d hab (by simpa only [sub_sub_sub_cancel_right] using h)
  exact hR (rupert_of_ratio F.solid F.ends F.inside F.tip F.acute m n h1)

end Solid

/-! ## An example -/

/-- A solid with all ten faces. The edges at the tip have the lengths `100`, `20` and `1` (almost), and one angle at the tip is almost flat. -/
noncomputable def flatExample : Fin 7 → ℝ³ :=
  ![!₂[100, 0, 1], !₂[-20, 0, 1 / 5], !₂[0, 1, 0], !₂[50 / 3, 5 / 6, 1 / 2], !₂[230 / 3, 5 / 6, 9 / 10], !₂[200 / 3, 1 / 3, 1], !₂[0, 0, 0]]

theorem flatExample_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))),
    ∃ m, IsOuterNormal flatExample t m := by
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨!₂[-1 / 200, 0, -1 / 2], normal_of_values 0 ?_⟩
    intro j; fin_cases j <;> simp [flatExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[1 / 40, 0, -5 / 2], normal_of_values 0 ?_⟩
    intro j; fin_cases j <;> simp [flatExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[0, -1, 0], normal_of_values 0 ?_⟩
    intro j; fin_cases j <;> simp [flatExample, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[-7 / 200, 1, 3 / 2], normal_of_values 1 ?_⟩
    intro j; fin_cases j <;> simp [flatExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[11 / 200, 1, -9 / 2], normal_of_values 1 ?_⟩
    intro j; fin_cases j <;> simp [flatExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[-1 / 50, -2, 3], normal_of_values 1 ?_⟩
    intro j; fin_cases j <;> simp [flatExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[1 / 100, 1, 6], normal_of_values 7 ?_⟩
    intro j; fin_cases j <;> simp [flatExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[-17 / 100, 1, 18], normal_of_values 7 ?_⟩
    intro j; fin_cases j <;> simp [flatExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[-1 / 50, 7, 3], normal_of_values 7 ?_⟩
    intro j; fin_cases j <;> simp [flatExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[-1 / 50, 1, 3], normal_of_values 2 ?_⟩
    intro j; fin_cases j <;> simp [flatExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem flatExample_coordinates (i : Fin 3) : ![flatExample 3, flatExample 4, flatExample 5] i - flatExample 6 =
    ∑ j, LongSide.longExampleCoordinates i j • (![flatExample 0, flatExample 1, flatExample 2] j - flatExample 6) := by
  rw [Fin.sum_univ_three]
  ext n
  fin_cases i <;> fin_cases n <;> simp [flatExample, LongSide.longExampleCoordinates] <;> norm_num

theorem flatExample_below (i l : Fin 3) (h : i ≠ l) : LongSide.longExampleCoordinates i l < 1 := by
  simp only [LongSide.longExampleCoordinates, ite_eq_right h]
  norm_num

/-- The conditions of `DiagonalCoordinatesBelowOne` can be satisfied. -/
example : ∀ i, LongSide.longExampleCoordinates i i < 1 :=
  diagonalCoordinatesBelowOne flatExample _ (AcuteBase.nine_of_ten flatExample_faces) flatExample_coordinates flatExample_below
    (by simp [LongSide.longExampleCoordinates, Fin.sum_univ_three]; norm_num)

/-- The conditions of `CappedOctahedronWithATipEdgeFiveTimesAnother` can be satisfied. -/
example : IsRupert (univ.image flatExample) := by
  refine cappedOctahedronWithATipEdgeFiveTimesAnother flatExample _ flatExample_faces flatExample_coordinates flatExample_below 0 2 ?_
  have h2 : ‖flatExample 2 - flatExample 6‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [flatExample]
  have h0 : 5 ≤ ‖flatExample 0 - flatExample 6‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.le_sqrt_of_sq_le ?_
    simp [flatExample]; norm_num
  show 5 * ‖flatExample 2 - flatExample 6‖ ≤ ‖flatExample 0 - flatExample 6‖
  linarith

/-- The conditions of `CappedOctahedronWithABaseSideFourTimesAnother` can be satisfied. -/
example : IsRupert (univ.image flatExample) := by
  refine cappedOctahedronWithABaseSideFourTimesAnother flatExample _ flatExample_faces flatExample_coordinates flatExample_below 1 2 0 1 (by decide) ?_
  have h2 : ‖flatExample 1 - flatExample 2‖ ≤ 21 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    simp [flatExample]; norm_num
  have h0 : 120 ≤ ‖flatExample 0 - flatExample 1‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.le_sqrt_of_sq_le ?_
    simp [flatExample]; norm_num
  show 17 / 4 * ‖flatExample 1 - flatExample 2‖ ≤ ‖flatExample 0 - flatExample 1‖
  linarith

end MinimalityExtra.ShortTipEdge

/-- info: 'MinimalityExtra.diagonalCoordinatesBelowOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.diagonalCoordinatesBelowOne

/-- info: 'MinimalityExtra.solidInParallelepipedWithAnEdgeFiveTimesAnother' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.solidInParallelepipedWithAnEdgeFiveTimesAnother

/-- info: 'MinimalityExtra.cappedOctahedronWithATipEdgeFiveTimesAnother' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cappedOctahedronWithATipEdgeFiveTimesAnother

/-- info: 'MinimalityExtra.cappedOctahedronWithABaseSideFourTimesAnother' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cappedOctahedronWithABaseSideFourTimesAnother
