module

public import MinimalityExtra
public import MinimalityExtra.LargestRatio
public import MinimalityExtra.FacesFromAbove
public import MinimalityExtra.LevelRows

@[expose] public section

/-!
# Two parallel faces in level position

Proofs of `EdgeWithParallelSupportLineIsLocallyRupert`, `TwoParallelFacesInLevelPositionIsLocallyRupert` and `TwoParallelFacesNotLocallyRupert`. The free views are computed in
`MinimalityExtra.LevelRows`.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.LevelPosition

open ParallelFaces TouchingChords LargestRatio Minimality.LevelRows

theorem cross_neg_left (n l : ℝ³) : cross (-n) l = -cross n l := by ext i; fin_cases i <;> simp [cross] <;> ring

/-! ### Faces side by side -/

/-- `F` comes before `G` at both ends. One tie is allowed at the deep end, if the vertex of `G` is deeper. -/
theorem sides_aux {F G : Finset ℝ³} {n l x₁ x₂ y₁ y₂ : ℝ³} {a b : ℝ} (hV : ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³)) (hab : a ≠ b)
    (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b) (hnl : ⟪n, l⟫ = 0) (hx₁ : x₁ ∈ F) (hx₂ : x₂ ∈ F) (hy₁ : y₁ ∈ G) (hy₂ : y₂ ∈ G)
    (wF : ⟪cross n l, x₁⟫ < ⟪cross n l, x₂⟫) (wG : ⟪cross n l, y₁⟫ < ⟪cross n l, y₂⟫)
    (h1 : ∀ x ∈ F, ∀ y ∈ G, (∀ v ∈ F, ⟪cross n l, v⟫ ≤ ⟪cross n l, x⟫) → (∀ v ∈ G, ⟪cross n l, v⟫ ≤ ⟪cross n l, y⟫) →
      ⟪l, x⟫ < ⟪l, y⟫ ∨ ⟪l, x⟫ = ⟪l, y⟫ ∧ ⟪cross n l, x⟫ < ⟪cross n l, y⟫)
    (h2 : ∀ x ∈ F, ∀ y ∈ G, (∀ v ∈ F, ⟪cross n l, x⟫ ≤ ⟪cross n l, v⟫) → (∀ v ∈ G, ⟪cross n l, y⟫ ≤ ⟪cross n l, v⟫) → ⟪l, x⟫ < ⟪l, y⟫) :
    IsLocallyRupert (F ∪ G) := by
  have hN : 0 < ⟪n, n⟫ := by
    refine real_inner_self_pos.2 ?_
    rintro rfl
    have h1 := hF _ hx₁
    have h2 := hG _ hy₁
    simp only [inner_zero_left] at h1 h2
    exact hab (h1.symm.trans h2)
  set d := cross n l with hd
  obtain ⟨pT, pB, hp⟩ := exists_isEnd ⟨x₁, hx₁⟩ d (cross n d)
  obtain ⟨qT, qB, hq⟩ := exists_isEnd ⟨x₁, hx₁⟩ (-d) (cross n d)
  obtain ⟨rT, rB, hr⟩ := exists_isEnd ⟨y₁, hy₁⟩ d (cross n d)
  obtain ⟨sT, sB, hs⟩ := exists_isEnd ⟨y₁, hy₁⟩ (-d) (cross n d)
  have q' : ∀ x ∈ F, ⟪d, qB⟫ ≤ ⟪d, x⟫ := fun x hx => by
    have a := hq.le x hx
    have b := hq.eq
    simp only [inner_neg_left] at a b; linarith
  have s' : ∀ x ∈ G, ⟪d, sB⟫ ≤ ⟪d, x⟫ := fun x hx => by
    have a := hs.le x hx
    have b := hs.eq
    simp only [inner_neg_left] at a b; linarith
  have e : ∀ x, ⟪cross n d, x⟫ = -(⟪n, n⟫ * ⟪l, x⟫) := inner_cross_cross hnl
  refine of_turn_tie (l := d) hV hab hF hG (inner_left_cross n l) hp hq hr hs ?_ ?_ ?_ (Or.inl ?_)
  · linarith [q' x₁ hx₁, hp.le x₂ hx₂]
  · linarith [s' y₁ hy₁, hr.le y₂ hy₂]
  · rw [e, e]
    rcases h1 pT hp.memT rT hr.memT hp.le hr.le with h | ⟨h, h'⟩
    · left; linarith [mul_lt_mul_of_pos_left h hN]
    · right; exact ⟨by rw [h], h'⟩
  · rw [e, e]
    linarith [mul_lt_mul_of_pos_left (h2 qB hq.memB sB hs.memB q' s') hN]

theorem ne_zero_of_planes {F G : Finset ℝ³} {n x y : ℝ³} {a b : ℝ} (hab : a ≠ b) (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b)
    (hx : x ∈ F) (hy : y ∈ G) : n ≠ 0 := by
  rintro rfl
  have h1 := hF _ hx
  have h2 := hG _ hy
  simp only [inner_zero_left] at h1 h2
  exact hab (h1.symm.trans h2)

/-- A face with three vertices has two vertices with different values of `⟪m, x⟫`. -/
theorem exists_lt {V G : Finset ℝ³} {n m : ℝ³} {b : ℝ} (hV : ConvexIndependent ℝ ((↑) : ↥V → ℝ³)) (hGV : G ⊆ V) (hG : ∀ x ∈ G, ⟪n, x⟫ = b)
    (hcard : 3 ≤ G.card) (hn : n ≠ 0) (hm : m ≠ 0) (hnm : ⟪n, m⟫ = 0) : ∃ x ∈ G, ∃ y ∈ G, ⟪m, x⟫ < ⟪m, y⟫ := by
  have w := width_pos hG hcard hn hm hnm fun x hx y hy z hz =>
    Minimality.EdgeShadow.cross_ne_zero_of_convexIndependent hV x (hGV hx) y (hGV hy) z (hGV hz)
  obtain ⟨T, B, h⟩ := exists_isEnd (nonempty_of_width w) m m
  obtain ⟨T', B', h'⟩ := exists_isEnd (nonempty_of_width w) (-m) m
  rw [h.width h'] at w
  exact ⟨B', h'.memB, T, h.memT, sub_pos.1 w⟩

theorem cross_ne_zero {n l : ℝ³} (hn : n ≠ 0) (hl : l ≠ 0) (hnl : ⟪n, l⟫ = 0) : cross n l ≠ 0 := by
  rw [← real_inner_self_pos, inner_cross_self, hnl]
  have := mul_pos (real_inner_self_pos.2 hn) (real_inner_self_pos.2 hl)
  linarith

/-- `F` is before `G` in the direction `l`. The last vertices of `F` have the depth `c`, and `G` has vertices on both sides of this depth. -/
theorem before {F G : Finset ℝ³} {n l y₁ y₂ : ℝ³} {a b c : ℝ} (hV : ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³)) (hab : a ≠ b)
    (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b) (hnl : ⟪n, l⟫ = 0) (hl : l ≠ 0) (cF : 3 ≤ F.card)
    (hle : ∀ x ∈ F, ∀ y ∈ G, ⟪l, x⟫ ≤ ⟪l, y⟫) (he : ∀ x ∈ F, (∀ v ∈ F, ⟪l, v⟫ ≤ ⟪l, x⟫) → ⟪cross n l, x⟫ = c)
    (hy₁ : y₁ ∈ G) (hy₂ : y₂ ∈ G) (k1 : ⟪cross n l, y₁⟫ < c) (k2 : c < ⟪cross n l, y₂⟫) : IsLocallyRupert (F ∪ G) := by
  have neF : F.Nonempty := card_pos.1 (by omega)
  have hn := ne_zero_of_planes hab hF hG neF.choose_spec hy₁
  obtain ⟨x₁, hx₁, x₂, hx₂, wF⟩ := exists_lt hV subset_union_left hF cF hn (cross_ne_zero hn hl hnl) (inner_left_cross n l)
  -- a tie is at the depth `c`
  have tie : ∀ x ∈ F, ∀ y ∈ G, ¬ ⟪l, x⟫ < ⟪l, y⟫ → ⟪l, x⟫ = ⟪l, y⟫ ∧ ⟪cross n l, x⟫ = c := fun x hx y hy h => by
    have e := le_antisymm (hle x hx y hy) (not_lt.1 h)
    exact ⟨e, he x hx fun v hv => (hle v hv y hy).trans e.ge⟩
  by_cases h : ∃ x ∈ F, ∃ y ∈ G, (∀ v ∈ F, ⟪cross n l, x⟫ ≤ ⟪cross n l, v⟫) ∧ ¬ ⟪l, x⟫ < ⟪l, y⟫
  · -- the tie is at the other end: change the sign of `n`
    obtain ⟨x, hx, y, hy, h1, h2⟩ := h
    have h3 := (tie x hx y hy h2).2
    refine sides_aux (n := -n) (l := l) (a := -a) (b := -b) hV (fun h => hab (neg_injective h)) (fun x hx => by rw [inner_neg_left, hF x hx])
      (fun x hx => by rw [inner_neg_left, hG x hx]) (by rw [inner_neg_left, hnl, neg_zero]) hx₂ hx₁ hy₂ hy₁ ?_ ?_ ?_ ?_ <;> simp only [inner_cross_neg, neg_lt_neg_iff, neg_le_neg_iff]
    · exact wF
    · linarith
    · intro u hu v hv _ g2
      by_cases h4 : ⟪l, u⟫ < ⟪l, v⟫
      · exact Or.inl h4
      · obtain ⟨e1, e2⟩ := tie u hu v hv h4
        exact Or.inr ⟨e1, by rw [e2]; exact (g2 y₁ hy₁).trans_lt k1⟩
    · intro u hu v hv g1 _
      by_contra h4
      have := (tie u hu v hv h4).2
      linarith [h1 x₁ hx₁, g1 x₂ hx₂]
  · push Not at h
    refine sides_aux hV hab hF hG hnl hx₁ hx₂ hy₁ hy₂ wF (k1.trans k2) (fun u hu v hv _ g2 => ?_) fun u hu v hv g1 _ => h u hu v hv g1
    by_cases h4 : ⟪l, u⟫ < ⟪l, v⟫
    · exact Or.inl h4
    · obtain ⟨e1, e2⟩ := tie u hu v hv h4
      exact Or.inr ⟨e1, by rw [e2]; exact k2.trans_le (g2 y₂ hy₂)⟩

/-! ### The frame of the view -/

theorem exists_frame {n l : ℝ³} (hn : n ≠ 0) (hl : l ≠ 0) (hnl : ⟪n, l⟫ = 0) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ Frame ((α * β) • cross n l) (β • l) (-α • n) := by
  have hN := real_inner_self_pos.2 hn
  have hL := real_inner_self_pos.2 hl
  have a0 : 0 < ‖n‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hn)
  have b0 : 0 < ‖l‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hl)
  have a1 : ‖n‖⁻¹ * ‖n‖⁻¹ * ⟪n, n⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]; have := norm_ne_zero_iff.2 hn; field_simp
  have b1 : ‖l‖⁻¹ * ‖l‖⁻¹ * ⟪l, l⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]; have := norm_ne_zero_iff.2 hl; field_simp
  generalize ‖n‖⁻¹ = α at a0 a1
  generalize ‖l‖⁻¹ = β at b0 b1
  have sl : ∀ (r : ℝ) (x y : ℝ³), Minimality.cross (r • x) y = r • cross x y := fun r x y => by
    ext i; fin_cases i <;> simp [cross, Minimality.cross] <;> ring
  have sr : ∀ (r : ℝ) (x y : ℝ³), cross x (r • y) = r • cross x y := fun r x y => by
    ext i; fin_cases i <;> simp [cross] <;> ring
  have e1 : cross (cross n l) l = ⟪n, l⟫ • l - ⟪l, l⟫ • n := by
    rw [real_inner_eq n l, real_inner_eq l l]
    ext i; fin_cases i <;> simp [cross] <;> ring
  have e2 : cross n (cross n l) = ⟪n, l⟫ • n - ⟪n, n⟫ • l := by
    rw [real_inner_eq n l, real_inner_eq n n]
    ext i; fin_cases i <;> simp [cross] <;> ring
  have e3 : cross l n = -cross n l := by ext i; fin_cases i <;> simp [cross] <;> ring
  have o1 := inner_left_cross n l
  have o2 := inner_right_cross n l
  refine ⟨α, β, a0, b0, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [real_inner_smul_left, real_inner_smul_right, inner_cross_self, hnl]; linear_combination (β * β * ⟪l, l⟫) * a1 + b1
  · rw [real_inner_smul_left, real_inner_smul_right]; linear_combination b1
  · rw [real_inner_smul_left, real_inner_smul_right]; linear_combination a1
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, o2]; ring
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, o1]; ring
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, hnl]; ring
  · rw [sl, sr, e1, hnl, zero_smul, zero_sub, smul_neg, smul_neg, smul_smul, smul_smul, neg_smul]
    congr 2; linear_combination α * b1
  · rw [sl, sr, e3, smul_neg, smul_neg, neg_smul, smul_neg, neg_neg, smul_smul, mul_comm]
  · rw [sl, sr, e2, hnl, zero_smul, zero_sub, smul_neg, smul_neg, smul_smul, smul_smul, ← neg_smul]
    congr 1; linear_combination β * a1

/-! ### One end of `G` is a single vertex -/

theorem single_aux {F G : Finset ℝ³} {n l m p q g g' s : ℝ³} {a b c : ℝ} (hab : a ≠ b) (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b) (hnl : ⟪n, l⟫ = 0)
    (hp : p ∈ F) (hq : q ∈ F) (hg : g ∈ G) (hg' : g' ∈ G) (hs : s ∈ G)
    (bF : ∀ x ∈ F, ⟪l, q⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, p⟫ ∧ (⟪l, x⟫ = ⟪l, p⟫ → ⟪cross n l, x⟫ = c) ∧ (⟪l, x⟫ = ⟪l, q⟫ → ⟪cross n l, x⟫ = c))
    (bG : ∀ x ∈ G, ⟪l, s⟫ ≤ ⟪l, x⟫) (k2 : c < ⟪cross n l, s⟫) (one : ∀ x ∈ G, x ≠ g → ⟪l, x⟫ < ⟪l, g⟫) (dg : ⟪cross n l, g⟫ = c)
    (h1 : ⟪l, g⟫ ≤ ⟪l, p⟫) (h2 : ⟪l, q⟫ < ⟪l, s⟫) (hnm : ⟪n, m⟫ = 0) (hm : 0 < ⟪m, cross n l⟫) (hne : g' ≠ g) (e : ⟪m, g'⟫ = ⟪m, g⟫)
    (tG : ∀ x ∈ G, ⟪m, x⟫ ≤ ⟪m, g⟫) (tF : ∀ x ∈ F, ⟪m, q⟫ ≤ ⟪m, x⟫) : IsLocallyRupert (F ∪ G) := by
  have hn := ne_zero_of_planes hab hF hG hp hg
  have hl : l ≠ 0 := by rintro rfl; simp at h2
  obtain ⟨α, β, ha, hb, f⟩ := exists_frame hn hl hnl
  have hαβ := mul_pos ha hb
  set i := (α * β) • cross n l with hi
  set j := β • l with hj
  have ix : ∀ x, ⟪i, x⟫ = α * β * ⟪cross n l, x⟫ := fun x => by rw [hi, real_inner_smul_left]
  have jx : ∀ x, ⟪j, x⟫ = β * ⟪l, x⟫ := fun x => by rw [hj, real_inner_smul_left]
  have kx : ∀ x, ⟪-α • n, x⟫ = -α * ⟪n, x⟫ := fun x => by rw [real_inner_smul_left]
  have jle : ∀ {x y : ℝ³}, ⟪l, x⟫ ≤ ⟪l, y⟫ → ⟪j, x⟫ ≤ ⟪j, y⟫ := fun h => by rw [jx, jx]; exact mul_le_mul_of_nonneg_left h hb.le
  have jlt : ∀ {x y : ℝ³}, ⟪l, x⟫ < ⟪l, y⟫ → ⟪j, x⟫ < ⟪j, y⟫ := fun h => by rw [jx, jx]; exact mul_lt_mul_of_pos_left h hb
  have jeq : ∀ {x y : ℝ³}, ⟪j, x⟫ = ⟪j, y⟫ → ⟪l, x⟫ = ⟪l, y⟫ := fun h => by rw [jx, jx] at h; exact mul_left_cancel₀ hb.ne' h
  have m1 : 0 < ⟪m, i⟫ := by rw [hi, real_inner_smul_right]; exact mul_pos hαβ hm
  clear_value i j
  -- the normal `m` in the frame
  have mk : ⟪m, -α • n⟫ = 0 := by rw [real_inner_smul_right, real_inner_comm, hnm, mul_zero]
  have mx : ∀ x, ⟪m, x⟫ = ⟪m, i⟫ * ⟪i, x⟫ + ⟪m, j⟫ * ⟪j, x⟫ := fun x => by
    conv_lhs => rw [f.expand x]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, mk]; ring
  have hsg : s ≠ g := by rintro rfl; exact k2.ne' dg
  have is : ⟪i, g⟫ < ⟪i, s⟫ := by rw [ix, ix, dg]; exact mul_lt_mul_of_pos_left k2 hαβ
  have m2 : 0 < ⟪m, j⟫ := by
    by_contra! h
    have h3 := tG s hs
    rw [mx, mx g] at h3
    have := mul_nonneg (neg_nonneg.2 h) (sub_pos.2 (jlt (one s hs hsg))).le
    have := mul_pos m1 (sub_pos.2 is)
    linarith
  set ν := ⟪m, j⟫ / ⟪m, i⟫ with hν
  have hν0 : 0 < ν := div_pos m2 m1
  have mν : ⟪m, i⟫ * ν = ⟪m, j⟫ := mul_div_cancel₀ _ m1.ne'
  have mx' : ∀ x, ⟪m, x⟫ = ⟪m, i⟫ * (⟪i, x⟫ + ν * ⟪j, x⟫) := fun x => by rw [mx, ← mν]; ring
  have ig : ⟪i, g⟫ = α * β * c := by rw [ix, dg]
  have iq : ⟪i, q⟫ = α * β * c := by rw [ix, (bF q hq).2.2.2 rfl]
  have eg : ⟪i, g'⟫ + ν * ⟪j, g'⟫ = α * β * c + ν * ⟪j, g⟫ := by
    rw [mx', mx' g, ig] at e
    exact mul_left_cancel₀ m1.ne' e
  have h : -α * b - -α * a ≠ 0 := by
    have := mul_ne_zero ha.ne' (sub_ne_zero.2 hab)
    intro h; apply this; linarith
  refine of_single (a₁ := p) (a₂ := q) (b₂ := s) (b₃ := g) (b' := g') (X₀ := α * β * c) (g := -α * a) (h := -α * b - -α * a) (ν := ν) (μ := ν) f h
    (fun x hx => by rw [kx, hF x hx]) (fun x hx => by rw [kx, hG x hx]; ring) hp hq
    (fun x hx => ⟨jle (bF x hx).1, jle (bF x hx).2.1, fun h => by rw [ix, (bF x hx).2.2.1 (jeq h)], fun h => by rw [ix, (bF x hx).2.2.2 (jeq h)]⟩)
    hs hg hg' (fun x hx => ⟨jle (bG x hx), ?_⟩) (by rw [← ig]; exact is) ig ?_ (jlt h2) (jle h1) (jlt (h2.trans (one s hs hsg))) hν0 eg (fun x hx => ?_) (fun x hx => ?_) ?_
  · by_cases hxg : x = g
    · rw [hxg]
    · exact jle (one x hx hxg).le
  · have := mul_pos hν0 (sub_pos.2 (jlt (one g' hg' hne)))
    linarith
  · have := tG x hx
    rw [mx', mx' g, ig] at this
    exact le_of_mul_le_mul_left this m1
  · have := tF x hx
    rw [mx', mx' x, iq] at this
    exact le_of_mul_le_mul_left this m1
  · have := mul_pos hν0 (mul_pos (sub_pos.2 (jlt h2)) (sub_pos.2 (jlt (h2.trans (one s hs hsg)))))
    linarith

theorem _root_.MinimalityExtra.edgeWithParallelSupportLineIsLocallyRupert : EdgeWithParallelSupportLineIsLocallyRupert := by
  intro F G n l m p q g g' s₁ s₂ a b c hab hF hG hnl hp hq hg hg' hs₁ hs₂ bF bG es d1 d2 one dg h1 h2 hnm hm hne e tG tF
  have hn := ne_zero_of_planes hab hF hG hp hg
  have hl : l ≠ 0 := by rintro rfl; simp at h2
  rcases lt_trichotomy ⟪m, cross n l⟫ 0 with h | h | h
  · refine single_aux (n := -n) (s := s₁) (a := -a) (b := -b) (c := -c) (fun h => hab (neg_injective h)) (fun x hx => by rw [inner_neg_left, hF x hx])
      (fun x hx => by rw [inner_neg_left, hG x hx]) (by rw [inner_neg_left, hnl, neg_zero]) hp hq hg hg' hs₁
      (fun x hx => ⟨(bF x hx).1, (bF x hx).2.1, fun h => by rw [inner_cross_neg, (bF x hx).2.2.1 h], fun h => by rw [inner_cross_neg, (bF x hx).2.2.2 h]⟩)
      bG (by rw [inner_cross_neg]; linarith) one (by rw [inner_cross_neg, dg]) h1 h2 (by rw [inner_neg_left, hnm, neg_zero])
      (by rw [cross_neg_left, inner_neg_right]; linarith) hne e tG tF
  · -- `m` is a multiple of `l`
    exfalso
    obtain ⟨κ, hκ⟩ := exists_smul (n := n) (l := cross n l) (w := m) (cross_ne_zero hn (cross_ne_zero hn hl hnl) (inner_left_cross n l)) hnm (by rw [real_inner_comm]; exact h)
    have e' : ∀ x, ⟪m, x⟫ = -(κ * ⟪n, n⟫) * ⟪l, x⟫ := fun x => by rw [hκ, real_inner_smul_left, inner_cross_cross hnl]; ring
    rw [e', e' g] at e
    refine hm ?_
    by_contra hm0
    have hκ0 : κ ≠ 0 := by rintro rfl; exact hm0 (by rw [hκ, zero_smul])
    exact (one g' hg' hne).ne (mul_left_cancel₀ (neg_ne_zero.2 (mul_ne_zero hκ0 (real_inner_self_pos.2 hn).ne')) e)
  · exact single_aux hab hF hG hnl hp hq hg hg' hs₂ bF (fun x hx => by rw [es]; exact bG x hx) d2 one dg h1 (by rw [es]; exact h2) hnm h hne e tG tF

/-! ### Both ends of `G` are edges -/

theorem edges_aux {F G : Finset ℝ³} {n l p q r s : ℝ³} {a b c : ℝ} (hab : a ≠ b) (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b) (hnl : ⟪n, l⟫ = 0)
    (hp : p ∈ F) (hq : q ∈ F) (hr : r ∈ G) (hs : s ∈ G)
    (bF : ∀ x ∈ F, ⟪l, q⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, p⟫ ∧ (⟪l, x⟫ = ⟪l, p⟫ → ⟪cross n l, x⟫ = c) ∧ (⟪l, x⟫ = ⟪l, q⟫ → ⟪cross n l, x⟫ = c))
    (bG : ∀ x ∈ G, ⟪l, s⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, r⟫) (k1 : c < ⟪cross n l, r⟫) (k2 : c < ⟪cross n l, s⟫)
    (h1 : ⟪l, r⟫ < ⟪l, p⟫) (h2 : ⟪l, q⟫ < ⟪l, s⟫) : IsLocallyRupert (F ∪ G) := by
  have hn := ne_zero_of_planes hab hF hG hp hr
  have hl : l ≠ 0 := by rintro rfl; simp at h2
  obtain ⟨α, β, ha, hb, f⟩ := exists_frame hn hl hnl
  have hαβ := mul_pos ha hb
  set i := (α * β) • cross n l with hi
  set j := β • l with hj
  have ix : ∀ x, ⟪i, x⟫ = α * β * ⟪cross n l, x⟫ := fun x => by rw [hi, real_inner_smul_left]
  have jx : ∀ x, ⟪j, x⟫ = β * ⟪l, x⟫ := fun x => by rw [hj, real_inner_smul_left]
  have kx : ∀ x, ⟪-α • n, x⟫ = -α * ⟪n, x⟫ := fun x => by rw [real_inner_smul_left]
  have jle : ∀ {x y : ℝ³}, ⟪l, x⟫ ≤ ⟪l, y⟫ → ⟪j, x⟫ ≤ ⟪j, y⟫ := fun h => by rw [jx, jx]; exact mul_le_mul_of_nonneg_left h hb.le
  have jlt : ∀ {x y : ℝ³}, ⟪l, x⟫ < ⟪l, y⟫ → ⟪j, x⟫ < ⟪j, y⟫ := fun h => by rw [jx, jx]; exact mul_lt_mul_of_pos_left h hb
  have jeq : ∀ {x y : ℝ³}, ⟪j, x⟫ = ⟪j, y⟫ → ⟪l, x⟫ = ⟪l, y⟫ := fun h => by rw [jx, jx] at h; exact mul_left_cancel₀ hb.ne' h
  have h : -α * b - -α * a ≠ 0 := by
    have := mul_ne_zero ha.ne' (sub_ne_zero.2 hab)
    intro h; apply this; linarith
  exact of_edges (a₁ := p) (a₂ := q) (b₂ := s) (b₄ := r) (X₀ := α * β * c) (g := -α * a) (h := -α * b - -α * a) f h
    (fun x hx => by rw [kx, hF x hx]) (fun x hx => by rw [kx, hG x hx]; ring) hp hq
    (fun x hx => ⟨jle (bF x hx).1, jle (bF x hx).2.1, fun h => by rw [ix, (bF x hx).2.2.1 (jeq h)], fun h => by rw [ix, (bF x hx).2.2.2 (jeq h)]⟩)
    hs hr (fun x hx => ⟨jle (bG x hx).1, jle (bG x hx).2⟩) (by rw [ix]; exact mul_lt_mul_of_pos_left k2 hαβ) (by rw [ix]; exact mul_lt_mul_of_pos_left k1 hαβ) (jlt h2) (jlt h1)

/-! ### The level position -/

/-- The points of an end are between its extreme vertices. -/
theorem end_between {F : Finset ℝ³} {l d T B x : ℝ³} (h : IsEnd F l d T B) (hx : x ∈ endToward F l) : ⟪d, B⟫ ≤ ⟪d, x⟫ ∧ ⟪d, x⟫ ≤ ⟪d, T⟫ := by
  have hs : ∀ y ∈ {x | x ∈ F ∧ ∀ v ∈ F, ⟪l, v⟫ ≤ ⟪l, x⟫}, ⟪d, B⟫ ≤ ⟪d, y⟫ ∧ ⟪d, y⟫ ≤ ⟪d, T⟫ := fun y hy =>
    h.depth y hy.1 (le_antisymm (h.le y hy.1) (hy.2 T h.memT))
  exact ⟨convexHull_min (t := {y : ℝ³ | ⟪d, B⟫ ≤ ⟪d, y⟫}) (fun y hy => (hs y hy).1) (convex_halfSpace_ge (innerₛₗ ℝ d).isLinear _) hx,
    convexHull_min (t := {y : ℝ³ | ⟪d, y⟫ ≤ ⟪d, T⟫}) (fun y hy => (hs y hy).2) (convex_halfSpace_le (innerₛₗ ℝ d).isLinear _) hx⟩

/-- An end whose vertices have only one depth is a single vertex. -/
theorem unique_of_depth {G : Finset ℝ³} {n l T B : ℝ³} {b : ℝ} (hn : n ≠ 0) (hl : l ≠ 0) (hnl : ⟪n, l⟫ = 0) (hG : ∀ x ∈ G, ⟪n, x⟫ = b)
    (h : IsEnd G l (cross n l) T B) (e : ⟪cross n l, B⟫ = ⟪cross n l, T⟫) : ∀ x ∈ G, x ≠ T → ⟪l, x⟫ < ⟪l, T⟫ := by
  intro x hx hne
  refine lt_of_le_of_ne (h.le x hx) fun hl' => hne ?_
  have hd := h.depth x hx hl'
  obtain ⟨κ, hκ⟩ := exists_smul (w := x - T) (cross_ne_zero hn hl hnl) (by rw [inner_sub_right, hG x hx, hG T h.memT, sub_self]) (by rw [inner_sub_right, hl', sub_self])
  have h0 : ⟪cross n l, x - T⟫ = 0 := by rw [inner_sub_right]; linarith [hd.1, hd.2]
  refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
  nth_rewrite 1 [hκ]
  rw [real_inner_smul_left, h0, mul_zero]

/-- The end of `G` in the direction `l` is a single vertex. -/
theorem level_single {F G : Finset ℝ³} {n l p q r s₁ s₂ : ℝ³} {a b c : ℝ} (hab : a ≠ b) (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b) (hnl : ⟪n, l⟫ = 0)
    (hp : p ∈ F) (hq : q ∈ F) (hr : r ∈ G) (hs₁ : s₁ ∈ G) (hs₂ : s₂ ∈ G)
    (bF : ∀ x ∈ F, ⟪l, q⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, p⟫ ∧ (⟪l, x⟫ = ⟪l, p⟫ → ⟪cross n l, x⟫ = c) ∧ (⟪l, x⟫ = ⟪l, q⟫ → ⟪cross n l, x⟫ = c))
    (bG : ∀ x ∈ G, ⟪l, s₁⟫ ≤ ⟪l, x⟫) (es : ⟪l, s₂⟫ = ⟪l, s₁⟫) (d1 : ⟪cross n l, s₁⟫ < c) (d2 : c < ⟪cross n l, s₂⟫)
    (one : ∀ x ∈ G, x ≠ r → ⟪l, x⟫ < ⟪l, r⟫) (dr : ⟪cross n l, r⟫ = c) (h1 : ⟪l, r⟫ ≤ ⟪l, p⟫)
    (H : ¬ ((∃ r₁ ∈ G, ∃ r₂ ∈ G, r₁ ≠ r₂ ∧ ⟪-l, r₁⟫ = ⟪-l, r₂⟫ ∧ (∀ x ∈ G, ⟪-l, x⟫ ≤ ⟪-l, r₁⟫) ∧ ∀ x ∈ F, ⟪-l, x⟫ ≤ ⟪-l, r₁⟫) ∨
      ∃ g ∈ G, ∃ q ∈ F, (∀ x ∈ G, x ≠ g → ⟪l, x⟫ < ⟪l, g⟫) ∧ (∀ x ∈ F, ⟪l, q⟫ ≤ ⟪l, x⟫) ∧
        ∀ k : ℝ³, ∀ g' ∈ G, k ≠ 0 → ⟪n, k⟫ = 0 → g' ≠ g → ⟪k, g'⟫ = ⟪k, g⟫ → (∀ x ∈ G, ⟪k, x⟫ ≤ ⟪k, g⟫) → ∃ x ∈ F, ⟪k, x⟫ < ⟪k, q⟫)) :
    IsLocallyRupert (F ∪ G) := by
  push Not at H
  obtain ⟨H1, H2⟩ := H
  have h2 : ⟪l, q⟫ < ⟪l, s₁⟫ := by
    obtain ⟨x, hx, h⟩ := H1 s₁ hs₁ s₂ hs₂ (by rintro rfl; exact lt_asymm d1 d2) (by rw [inner_neg_left, inner_neg_left, es])
      (fun x hx => by simp only [inner_neg_left]; exact neg_le_neg (bG x hx))
    simp only [inner_neg_left, neg_lt_neg_iff] at h
    exact (bF x hx).1.trans_lt h
  obtain ⟨m, g', hg', hm, hnm, hne, e, tG, tF⟩ := H2 r hr q hq one fun x hx => (bF x hx).1
  exact edgeWithParallelSupportLineIsLocallyRupert F G n l m p q r g' s₁ s₂ a b c hab hF hG hnl hp hq hr hg' hs₁ hs₂ bF bG es d1 d2 one dr h1 h2 hnm hm hne e tG tF

theorem _root_.MinimalityExtra.twoParallelFacesInLevelPositionIsLocallyRupert : TwoParallelFacesInLevelPositionIsLocallyRupert := by
  intro F G n l a b hV hab hF hG hnl cF cG hlev hopen
  have neF : F.Nonempty := card_pos.1 (by omega)
  have neG : G.Nonempty := card_pos.1 (by omega)
  have hn := ne_zero_of_planes hab hF hG neF.choose_spec neG.choose_spec
  have hrest := fun h1 h2 h3 => hopen ⟨hlev, h1, h2, h3⟩
  obtain ⟨c, c1, c2, ⟨r', hr', s', hs', rise⟩, ⟨r'', hr'', s'', hs'', fall⟩, ⟨r₀, hr₀, dr₀, altR⟩, s₀, hs₀, ds₀, altS⟩ := hlev
  have hl : l ≠ 0 := by
    rintro rfl
    have : cross n (0 : ℝ³) = 0 := by ext i; fin_cases i <;> simp [cross]
    rw [this, inner_zero_left, inner_zero_left] at rise
    exact lt_irrefl _ rise
  obtain ⟨pT, pB, hp⟩ := exists_isEnd neF l (cross n l)
  obtain ⟨qT, qB, hq⟩ := exists_isEnd neF (-l) (cross n l)
  obtain ⟨rT, rB, hr⟩ := exists_isEnd neG l (cross n l)
  obtain ⟨sT, sB, hs⟩ := exists_isEnd neG (-l) (cross n l)
  have eq := hq.eq
  have es := hs.eq
  have er := hr.eq
  have lq := hq.le
  have ls := hs.le
  simp only [inner_neg_left, neg_inj, neg_le_neg_iff] at eq es lq ls
  have eF : ∀ x ∈ F, (∀ v ∈ F, ⟪l, v⟫ ≤ ⟪l, x⟫) → ⟪cross n l, x⟫ = c := fun x hx h => c1 x (subset_convexHull ℝ _ ⟨hx, h⟩)
  have eF' : ∀ x ∈ F, (∀ v ∈ F, ⟪l, x⟫ ≤ ⟪l, v⟫) → ⟪cross n l, x⟫ = c := fun x hx h =>
    c2 x (subset_convexHull ℝ _ ⟨hx, fun v hv => by simp only [inner_neg_left]; exact neg_le_neg (h v hv)⟩)
  have bF : ∀ x ∈ F, ⟪l, qT⟫ ≤ ⟪l, x⟫ ∧ ⟪l, x⟫ ≤ ⟪l, pT⟫ ∧ (⟪l, x⟫ = ⟪l, pT⟫ → ⟪cross n l, x⟫ = c) ∧ (⟪l, x⟫ = ⟪l, qT⟫ → ⟪cross n l, x⟫ = c) :=
    fun x hx => ⟨lq x hx, hp.le x hx, fun h => eF x hx fun v hv => by rw [h]; exact hp.le v hv, fun h => eF' x hx fun v hv => by rw [h]; exact lq v hv⟩
  -- the depths at the ends of `G`
  have rise' : ⟪cross n l, sB⟫ < ⟪cross n l, rT⟫ := by linarith [(end_between hr hr').2, (end_between hs hs').1]
  have fall' : ⟪cross n l, rB⟫ < ⟪cross n l, sT⟫ := by linarith [(end_between hr hr'').1, (end_between hs hs'').2]
  have rc := end_between hr hr₀
  have sc := end_between hs hs₀
  rw [dr₀] at rc
  rw [ds₀] at sc
  have altR' : ⟪cross n l, rB⟫ < c ∧ c < ⟪cross n l, rT⟫ ∨ ⟪l, rT⟫ ≤ ⟪l, pT⟫ := by
    rcases altR with ⟨r₁, h1, r₂, h2, h3, h4⟩ | h
    · exact Or.inl ⟨(end_between hr h1).1.trans_lt h3, h4.trans_le (end_between hr h2).2⟩
    · right; rw [← end_side hr hr₀]; exact h _ (mem_end hp).1
  have altS' : ⟪cross n l, sB⟫ < c ∧ c < ⟪cross n l, sT⟫ ∨ ⟪l, qT⟫ ≤ ⟪l, sT⟫ := by
    rcases altS with ⟨r₁, h1, r₂, h2, h3, h4⟩ | h
    · exact Or.inl ⟨(end_between hs h1).1.trans_lt h3, h4.trans_le (end_between hs h2).2⟩
    · right
      have := end_side hs hs₀
      simp only [inner_neg_left, neg_inj] at this
      rw [← this]; exact h _ (mem_end hq).1
  obtain ⟨y₁, hy₁, y₂, hy₂, wG⟩ := exists_lt hV subset_union_right hG cG hn hl hnl
  have wG' : ⟪l, sT⟫ < ⟪l, rT⟫ := by linarith [ls y₁ hy₁, hr.le y₂ hy₂]
  by_cases side1 : ∃ x ∈ F, ∃ y ∈ G, ⟪l, y⟫ < ⟪l, x⟫
  swap
  · push Not at side1
    have h := (altR'.resolve_right fun h => by linarith [side1 _ hp.memT _ hs.memT])
    exact before hV hab hF hG hnl hl cF side1 eF hr.memB hr.memT h.1 h.2
  by_cases side2 : ∃ x ∈ F, ∃ y ∈ G, ⟪l, x⟫ < ⟪l, y⟫
  swap
  · push Not at side2
    have h := (altS'.resolve_right fun h => by linarith [side2 _ hq.memT _ hr.memT])
    refine before (l := -l) (c := -c) hV hab hF hG (by rw [inner_neg_right, hnl, neg_zero]) (neg_ne_zero.2 hl) cF
      (fun x hx y hy => by simp only [inner_neg_left]; exact neg_le_neg (side2 x hx y hy)) (fun x hx h => ?_) hs.memT hs.memB ?_ ?_ <;>
      rw [cross_neg_right, inner_neg_left]
    · rw [eF' x hx fun v hv => by simpa only [inner_neg_left, neg_le_neg_iff] using h v hv]
    · linarith [h.2]
    · linarith [h.1]
  have H := hrest side1 side2
  -- an edge is less far out than the end of `F`
  have stagR : ⟪cross n l, rB⟫ < ⟪cross n l, rT⟫ → ⟪l, rT⟫ < ⟪l, pT⟫ := fun h => by
    by_contra! h'
    exact H (Or.inl ⟨l, Or.inl rfl, rT, hr.memT, rB, hr.memB, by rintro h0; rw [h0] at h; exact lt_irrefl _ h, er.symm, hr.le, fun x hx => (hp.le x hx).trans h'⟩)
  have stagS : ⟪cross n l, sB⟫ < ⟪cross n l, sT⟫ → ⟪l, qT⟫ < ⟪l, sT⟫ := fun h => by
    by_contra! h'
    refine H (Or.inl ⟨-l, Or.inr rfl, sT, hs.memT, sB, hs.memB, by rintro h0; rw [h0] at h; exact lt_irrefl _ h, hs.eq.symm, hs.le, fun x hx => ?_⟩)
    simp only [inner_neg_left]
    exact neg_le_neg (h'.trans (lq x hx))
  have hnl' : ⟪n, -l⟫ = 0 := by rw [inner_neg_right, hnl, neg_zero]
  rcases (rc.1.trans rc.2).lt_or_eq with hR | hR
  · rcases (sc.1.trans sc.2).lt_or_eq with hS | hS
    · -- two edges
      have h1 := stagR hR
      have h2 := stagS hS
      by_cases h3 : c < ⟪cross n l, rT⟫ ∧ c < ⟪cross n l, sT⟫
      · exact edges_aux hab hF hG hnl hp.memT hq.memT hr.memT hs.memT bF (fun x hx => ⟨ls x hx, hr.le x hx⟩) h3.1 h3.2 h1 h2
      · have h4 : ⟪cross n l, rB⟫ < c ∧ ⟪cross n l, sB⟫ < c := by
          by_cases h5 : c < ⟪cross n l, rT⟫
          · have h6 : ⟪cross n l, sT⟫ ≤ c := not_lt.1 fun h => h3 ⟨h5, h⟩
            exact ⟨by linarith, by linarith⟩
          · exact ⟨by linarith, by linarith⟩
        refine edges_aux (n := -n) (r := rB) (s := sB) (a := -a) (b := -b) (c := -c) (fun h => hab (neg_injective h)) (fun x hx => by rw [inner_neg_left, hF x hx])
          (fun x hx => by rw [inner_neg_left, hG x hx]) (by rw [inner_neg_left, hnl, neg_zero]) hp.memT hq.memT hr.memB hs.memB
          (fun x hx => ⟨(bF x hx).1, (bF x hx).2.1, fun h => by rw [inner_cross_neg, (bF x hx).2.2.1 h], fun h => by rw [inner_cross_neg, (bF x hx).2.2.2 h]⟩)
          (fun x hx => ⟨by rw [es]; exact ls x hx, by rw [er]; exact hr.le x hx⟩) ?_ ?_ (by rw [er]; exact h1) (by rw [es]; exact h2)
        · rw [inner_cross_neg]; linarith [h4.1]
        · rw [inner_cross_neg]; linarith [h4.2]
    · -- the end in the direction `-l` is a single vertex
      have dn : ∀ x, ⟪cross n (-l), x⟫ = -⟪cross n l, x⟫ := fun x => by rw [cross_neg_right, inner_neg_left]
      have hs' : IsEnd G (-l) (cross n (-l)) sB sT := by rw [cross_neg_right]; exact hs.flip
      refine level_single (l := -l) (p := qT) (q := pT) (r := sB) (s₁ := rT) (s₂ := rB) (c := -c) hab hF hG hnl' hq.memT hp.memT hs.memB hr.memT hr.memB ?_ ?_ ?_ ?_ ?_
        (unique_of_depth hn (neg_ne_zero.2 hl) hnl' hG hs' (by rw [dn, dn, hS])) ?_ ?_ ?_
      · intro x hx
        simp only [dn, inner_neg_left, neg_le_neg_iff, neg_inj]
        exact ⟨(bF x hx).2.1, (bF x hx).1, (bF x hx).2.2.2, (bF x hx).2.2.1⟩
      · intro x hx; simp only [inner_neg_left]; exact neg_le_neg (hr.le x hx)
      · simp only [inner_neg_left, er]
      · rw [dn]; linarith
      · rw [dn]; linarith
      · rw [dn]; linarith
      · simp only [inner_neg_left, es]
        exact neg_le_neg (altS'.resolve_left fun h => by linarith [h.1, h.2])
      · rw [neg_neg]
        exact fun h => H (h.imp (fun h => ⟨l, Or.inl rfl, h⟩) fun h => ⟨-l, Or.inr rfl, h⟩)
  · -- the end in the direction `l` is a single vertex
    exact level_single (s₁ := sB) (s₂ := sT) hab hF hG hnl hp.memT hq.memT hr.memT hs.memB hs.memT bF (fun x hx => by rw [es]; exact ls x hx) es.symm (by linarith)
      (by linarith) (unique_of_depth hn hl hnl hG hr hR) (by linarith) (altR'.resolve_left fun h => by linarith [h.1, h.2])
      fun h => H (h.imp (fun h => ⟨-l, Or.inr rfl, h⟩) fun h => ⟨l, Or.inl rfl, h⟩)

/-- What is left at a largest ratio of the widths, for every distance of the planes. -/
theorem openLevelPosition_of_largestRatio {F G : Finset ℝ³} {n l : ℝ³} {a b : ℝ} (hV : ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³)) (hab : a ≠ b)
    (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b) (cF : 3 ≤ F.card) (cG : 3 ≤ G.card) (hnl : ⟪n, l⟫ = 0) (hl : l ≠ 0)
    (hloc : IsLocalMaxOn (fun m => widthAlong F m / widthAlong G m) {m | ⟪n, m⟫ = 0} l) (hR : ¬ IsLocallyRupert (F ∪ G)) :
    IsOpenLevelPosition F G n l := by
  have neF : F.Nonempty := card_pos.1 (by omega)
  have neG : G.Nonempty := card_pos.1 (by omega)
  have hn := ne_zero_of_planes hab hF hG neF.choose_spec neG.choose_spec
  have line : ∀ x ∈ F ∪ G, ∀ y ∈ F ∪ G, ∀ z ∈ F ∪ G, x ≠ y → x ≠ z → y ≠ z → Minimality.cross (y - x) (z - x) ≠ 0 :=
    Minimality.EdgeShadow.cross_ne_zero_of_convexIndependent hV
  by_contra h
  refine hR (twoParallelFacesAtALargestRatioIsLocallyRupert F G n l a b hV hab hF hG hnl ?_ ?_ (fun m c hm hc => ?_) hloc fun hlev =>
    hR (twoParallelFacesInLevelPositionIsLocallyRupert F G n l a b hV hab hF hG hnl cF cG hlev h))
  · exact width_pos hF cF hn hl hnl fun x hx y hy z hz => line x (mem_union_left _ hx) y (mem_union_left _ hy) z (mem_union_left _ hz)
  · exact width_pos hG cG hn hl hnl fun x hx y hy z hz => line x (mem_union_right _ hx) y (mem_union_right _ hy) z (mem_union_right _ hz)
  · by_contra hm0
    obtain ⟨x, hx, y, hy, hlt⟩ := exists_lt hV subset_union_left hF cF hn hm0 (by rw [real_inner_comm]; exact hm)
    rw [hc x (mem_union_left _ hx), hc y (mem_union_left _ hy)] at hlt
    exact lt_irrefl _ hlt

theorem _root_.MinimalityExtra.twoParallelFacesNotLocallyRupert : TwoParallelFacesNotLocallyRupert := by
  intro F G n l a b hV hab hF hG cF cG hnl hl hloc hR
  have hne : a ≠ b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  refine ⟨openLevelPosition_of_largestRatio hV hne hF hG cF cG hnl hl hloc hR, fun k hk => ?_⟩
  by_contra! h
  have neF : F.Nonempty := card_pos.1 (by omega)
  have neG : G.Nonempty := card_pos.1 (by omega)
  have hn := ne_zero_of_planes hne hF hG neF.choose_spec neG.choose_spec
  have hcard : 3 ≤ (F ∪ G).card := cF.trans (card_le_card subset_union_left)
  have memF : ∀ x ∈ F ∪ G, ⟪n, x⟫ = a → x ∈ F := fun x hx h => (mem_union.1 hx).resolve_right fun h' => hne (h.symm.trans (hG x h'))
  have memG : ∀ x ∈ F ∪ G, ⟪n, x⟫ = b → x ∈ G := fun x hx h => (mem_union.1 hx).resolve_left fun h' => hne ((hF x h').symm.trans h)
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hR (twoParallelFacesFromAboveIsLocallyRupert _ n k hV hcard hn (fun v hv => (mem_union.1 hv).symm.imp (hG v) (hF v)) hk
      fun g hg f hf g0 f1 hs => h f (memF f hf f1) g (memG g hg g0) hs)
  · refine hR (twoParallelFacesFromAboveIsLocallyRupert _ n (-k) hV hcard hn (fun v hv => (mem_union.1 hv).imp (hF v) (hG v)) (by rw [inner_neg_left, hk, neg_zero]) ?_)
    rintro f hf g hg f0 g1 ⟨m, m0, m1, m2, m3⟩
    have := h f (memF f hf f0) g (memG g hg g1) ⟨m, m0, m1, m2.symm, fun x hx => by rw [← m2]; exact m3 x hx⟩
    rw [inner_sub_right] at this ⊢
    simp only [inner_neg_left]
    linarith

end MinimalityExtra.LevelPosition

end
