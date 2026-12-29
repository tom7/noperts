module

public import MinimalityExtra
public import MinimalityExtra.UnimodalOutline

/-!
# Proofs for the view perpendicular to a triangle of consecutive corners
-/

@[expose] public section

namespace Minimality.LevelTriangle
open MinimalityExtra CubeType
open scoped RealInnerProductSpace


variable {k : ℕ}

/-- A natural number between `0` and `k` is not zero in `ZMod k`. -/
private theorem cast_ne {m : ℕ} (h0 : 0 < m) (h1 : m < k) : (m : ZMod k) ≠ 0 := fun h => by
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd h0 h) (by omega)

/-- The facts about the outline of a strict view in the plane perpendicular to it: `N i` is the outer normal
of the `i`-th side of the shadow. -/
structure Shadow (u : ℝ³) (r N : ZMod k → ℝ³) : Prop where
  perp : ∀ i, ⟪N i, u⟫ = 0
  side : ∀ i, ⟪N i, r (i + 1) - r i⟫ = 0
  below : ∀ i j, j ≠ i → j ≠ i + 1 → ⟪N i, r j - r i⟫ < 0

/-- The shadow of the outline of a strict view. -/
private theorem shadow_of_outline {V : Finset ℝ³} {u : ℝ³} {r F G : ZMod k → ℝ³} (hinj : Function.Injective r)
    (hr : ∀ i, r i ∈ V ∧ ⟪F i, r (i + 1) - r i⟫ = 0 ∧ ⟪G i, r (i + 1) - r i⟫ = 0)
    (hV : ∀ i, ∀ w ∈ V, ⟪F i, w - r i⟫ ≤ 0 ∧ ⟪G i, w - r i⟫ ≤ 0 ∧
      (⟪F i, w - r i⟫ = 0 → ⟪G i, w - r i⟫ = 0 → w = r i ∨ w = r (i + 1)))
    (hu : ∀ i, 0 < ⟪F i, u⟫ ∧ ⟪G i, u⟫ < 0) :
    Shadow u r (fun i => ⟪F i, u⟫ • G i - ⟪G i, u⟫ • F i) := by
  have e : ∀ i (x : ℝ³), ⟪⟪F i, u⟫ • G i - ⟪G i, u⟫ • F i, x⟫ = ⟪F i, u⟫ * ⟪G i, x⟫ - ⟪G i, u⟫ * ⟪F i, x⟫ := by
    intro i x
    simp only [inner_sub_left, real_inner_smul_left]
  refine ⟨fun i => ?_, fun i => ?_, fun i j h1 h2 => ?_⟩
  · rw [e]; ring
  · rw [e, (hr i).2.1, (hr i).2.2]; ring
  · rw [e]
    obtain ⟨f, g, z⟩ := hV i (r j) (hr j).1
    obtain ⟨a, b⟩ := hu i
    rcases f.lt_or_eq with f' | f'
    · nlinarith [mul_pos_of_neg_of_neg b f', mul_nonpos_of_nonneg_of_nonpos a.le g]
    · rcases g.lt_or_eq with g' | g'
      · rw [f']
        nlinarith [mul_neg_of_pos_of_neg a g']
      · rcases z f' g' with h | h
        · exact absurd (hinj h) h1
        · exact absurd (hinj h) h2

theorem Shadow.le {u : ℝ³} {r N : ZMod k → ℝ³} (s : Shadow u r N) (i j : ZMod k) : ⟪N i, r j - r i⟫ ≤ 0 := by
  by_cases h1 : j = i
  · simp [h1]
  by_cases h2 : j = i + 1
  · rw [h2, s.side]
  exact (s.below i j h1 h2).le

/-- The normal of the side that ends at the corner `i`, applied to the differences from `i`. -/
private theorem Shadow.prev {u : ℝ³} {r N : ZMod k → ℝ³} (s : Shadow u r N) (i : ZMod k) (x : ℝ³) :
    ⟪N (i - 1), x - r i⟫ = ⟪N (i - 1), x - r (i - 1)⟫ := by
  have h := s.side (i - 1)
  rw [sub_add_cancel, inner_sub_right] at h
  rw [inner_sub_right, inner_sub_right]
  linarith

/-- **The corner `i`.** The two sides at `i` and the view form a basis, and every other corner has positive
coefficients at the sides. -/
theorem Shadow.corner {u : ℝ³} {r N : ZMod k → ℝ³} (s : Shadow u r N) (hk : 3 ≤ k) (hu : u ≠ 0) (i : ZMod k) :
    (∀ W : ℝ³, ⟪W, r (i - 1) - r i⟫ = 0 → ⟪W, r (i + 1) - r i⟫ = 0 → ⟪W, u⟫ = 0 → W = 0) ∧
    ∀ j, j ≠ i → j ≠ i - 1 → j ≠ i + 1 → ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧
      r j - r i = a • (r (i - 1) - r i) + b • (r (i + 1) - r i) + c • u := by
  have h1 : (1 : ZMod k) ≠ 0 := by exact_mod_cast cast_ne (k := k) (m := 1) one_pos (by omega)
  have h2 : (2 : ZMod k) ≠ 0 := by exact_mod_cast cast_ne (k := k) (m := 2) two_pos (by omega)
  set e₁ := r (i - 1) - r i with he₁
  set e₂ := r (i + 1) - r i with he₂
  have a1 : ⟪N (i - 1), e₁⟫ = 0 := by rw [he₁, s.prev, sub_self, inner_zero_right]
  have a2 : ⟪N (i - 1), e₂⟫ < 0 := by
    rw [he₂, s.prev]
    refine s.below _ _ (fun h => h2 ?_) (fun h => h1 ?_)
    · linear_combination h
    · linear_combination h
  have b2 : ⟪N i, e₂⟫ = 0 := s.side i
  have b1 : ⟪N i, e₁⟫ < 0 := by
    refine s.below _ _ (fun h => h1 ?_) (fun h => h2 ?_)
    · linear_combination -h
    · linear_combination -h
  have li : LinearIndependent ℝ ![e₁, e₂, u] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have p := congrArg (fun x => ⟪N (i - 1), x⟫) hg
    have q := congrArg (fun x => ⟪N i, x⟫) hg
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, a1, s.perp, mul_zero, zero_add,
      add_zero] at p
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, b2, s.perp, mul_zero,
      add_zero] at q
    have g1 : g 1 = 0 := (mul_eq_zero.mp p).resolve_right a2.ne
    have g0 : g 0 = 0 := (mul_eq_zero.mp q).resolve_right b1.ne
    rw [g0, g1, zero_smul, zero_smul, zero_add, zero_add] at hg
    have g2 : g 2 = 0 := (smul_eq_zero.mp hg).resolve_right hu
    intro m
    fin_cases m <;> assumption
  have sp : Submodule.span ℝ (Set.range ![e₁, e₂, u]) = ⊤ :=
    li.span_eq_top_of_card_eq_finrank (by simp)
  have comb : ∀ x : ℝ³, ∃ a b c : ℝ, x = a • e₁ + b • e₂ + c • u := by
    intro x
    have hx : x ∈ Submodule.span ℝ (Set.range ![e₁, e₂, u]) := by rw [sp]; trivial
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
    refine ⟨g 0, g 1, g 2, ?_⟩
    rw [← hg]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨fun W w1 w2 w3 => ?_, fun j j0 jm jp => ?_⟩
  · obtain ⟨a, b, c, h⟩ := comb W
    have : ⟪W, W⟫ = 0 := by
      conv_lhs => arg 3; rw [h]
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, w1, w2, w3]
      ring
    exact inner_self_eq_zero.mp this
  · obtain ⟨a, b, c, h⟩ := comb (r j - r i)
    have p := congrArg (fun x => ⟪N (i - 1), x⟫) h
    have q := congrArg (fun x => ⟪N i, x⟫) h
    simp only [inner_add_right, real_inner_smul_right, a1, s.perp, mul_zero, zero_add, add_zero] at p
    simp only [inner_add_right, real_inner_smul_right, b2, s.perp, mul_zero, add_zero] at q
    have p' : ⟪N (i - 1), r j - r i⟫ < 0 := by
      rw [s.prev]
      exact s.below _ _ jm (by rwa [sub_add_cancel])
    have q' : ⟪N i, r j - r i⟫ < 0 := s.below _ _ j0 jp
    refine ⟨a, b, c, ?_, ?_, h⟩
    · exact pos_of_mul_neg_left (q ▸ q') b1.le
    · exact pos_of_mul_neg_left (p ▸ p') a2.le

/-- **A linear function on a convex polygon is unimodal.** -/
private theorem Shadow.unimodal_outline {u : ℝ³} {r N : ZMod k → ℝ³} (s : Shadow u r N) (hk : 3 ≤ k) (hu : u ≠ 0)
    {W : ℝ³} (hW : W ≠ 0) (hWu : ⟪W, u⟫ = 0) {i j : ZMod k} (h1 : j ≠ i) (h2 : j ≠ i + 1) (h3 : i ≠ j + 1)
    (a : ⟪W, r (i - 1)⟫ ≤ ⟪W, r i⟫) (b : ⟪W, r (i + 1)⟫ ≤ ⟪W, r i⟫)
    (c : ⟪W, r (j - 1)⟫ ≤ ⟪W, r j⟫) (d : ⟪W, r (j + 1)⟫ ≤ ⟪W, r j⟫) : False := by
  have key : ∀ i j : ZMod k, j ≠ i → j ≠ i + 1 → i ≠ j + 1 →
      ⟪W, r (i - 1)⟫ ≤ ⟪W, r i⟫ → ⟪W, r (i + 1)⟫ ≤ ⟪W, r i⟫ →
      ⟪W, r j⟫ ≤ ⟪W, r i⟫ ∧ (⟪W, r i⟫ ≤ ⟪W, r j⟫ →
        ⟪W, r (i - 1) - r i⟫ = 0 ∧ ⟪W, r (i + 1) - r i⟫ = 0) := by
    intro i j h1 h2 h3 a b
    obtain ⟨x, y, z, hx, hy, h⟩ := (s.corner hk hu i).2 j h1 (fun h => h3 (by rw [h, sub_add_cancel])) h2
    have e := congrArg (fun v => ⟪W, v⟫) h
    simp only [inner_add_right, real_inner_smul_right, hWu, mul_zero, add_zero] at e
    have a' : ⟪W, r (i - 1) - r i⟫ ≤ 0 := by rw [inner_sub_right]; linarith
    have b' : ⟪W, r (i + 1) - r i⟫ ≤ 0 := by rw [inner_sub_right]; linarith
    have m1 := mul_nonpos_of_nonneg_of_nonpos hx.le a'
    have m2 := mul_nonpos_of_nonneg_of_nonpos hy.le b'
    have e' := inner_sub_right (𝕜 := ℝ) W (r j) (r i)
    refine ⟨by linarith, fun le => ?_⟩
    have n1 : x * ⟪W, r (i - 1) - r i⟫ = 0 := by linarith
    have n2 : y * ⟪W, r (i + 1) - r i⟫ = 0 := by linarith
    exact ⟨(mul_eq_zero.mp n1).resolve_left hx.ne', (mul_eq_zero.mp n2).resolve_left hy.ne'⟩
  have h4 : i ≠ j := Ne.symm h1
  obtain ⟨le, z⟩ := key i j h1 h2 h3 a b
  obtain ⟨le', -⟩ := key j i h4 h3 h2 c d
  obtain ⟨z1, z2⟩ := z le'
  exact hW ((s.corner hk hu i).1 W z1 z2 hWu)

/-- **A view and a second order.** The outline of a strict view `u`, tilted a little by `W`, has its heights
ordered first along `u` and then along `W`. Unimodality in this order is enough. -/
private theorem lex {V : Finset ℝ³} {u : ℝ³} {r F G : ZMod k → ℝ³} (hk : 4 ≤ k) (hinj : Function.Injective r)
    (hr : ∀ i, r i ∈ V ∧ ⟪F i, r (i + 1) - r i⟫ = 0 ∧ ⟪G i, r (i + 1) - r i⟫ = 0 ∧ 0 < MinimalityExtra.det3 (F i) (G i) (r (i + 1) - r i))
    (hV : ∀ i, ∀ w ∈ V, ⟪F i, w - r i⟫ ≤ 0 ∧ ⟪G i, w - r i⟫ ≤ 0 ∧
      (⟪F i, w - r i⟫ = 0 → ⟪G i, w - r i⟫ = 0 → w = r i ∨ w = r (i + 1)))
    (hu : ∀ i, 0 < ⟪F i, u⟫ ∧ ⟪G i, u⟫ < 0) (W : ℝ³) (P : ZMod k → Prop)
    (hP : ∀ i, (∀ j, j = i - 1 ∨ j = i + 1 →
      ⟪r j, u⟫ < ⟪r i, u⟫ ∨ ⟪r j, u⟫ = ⟪r i, u⟫ ∧ ⟪W, r j⟫ ≤ ⟪W, r i⟫) → P i)
    (unimodal : ∀ i j, j ≠ i → j ≠ i + 1 → i ≠ j + 1 → P i → P j → False) :
    IsLocallyRupert V := by
  have : NeZero k := ⟨by omega⟩
  have small : ∀ a b : ℝ, 0 < a → ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < a + t * b := by
    intro a b ha
    have c : Filter.Tendsto (fun t : ℝ => a + t * b) (nhds 0) (nhds (a + 0 * b)) :=
      tendsto_const_nhds.add (Filter.tendsto_id.mul_const b)
    rw [zero_mul, add_zero] at c
    exact (c.eventually_const_lt ha).filter_mono nhdsWithin_le_nhds
  have inn : ∀ (t : ℝ) (x : ℝ³), ⟪x, u + t • W⟫ = ⟪x, u⟫ + t * ⟪x, W⟫ := by
    intro t x
    rw [inner_add_right, real_inner_smul_right]
  have eF : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i, 0 < ⟪F i, u + t • W⟫ ∧ ⟪G i, u + t • W⟫ < 0 := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [small _ ⟪F i, W⟫ (hu i).1, small _ (-⟪G i, W⟫) (neg_pos.mpr (hu i).2)] with t a b
    rw [inn, inn]
    exact ⟨a, by linarith⟩
  have eh : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i j, ⟪r i, u⟫ < ⟪r j, u⟫ → ⟪r i, u + t • W⟫ < ⟪r j, u + t • W⟫ := by
    simp only [Filter.eventually_all]
    intro i j h
    filter_upwards [small _ (⟪r j, W⟫ - ⟪r i, W⟫) (sub_pos.mpr h)] with t a
    rw [inn, inn]
    linarith
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := ((eF.and eh).and self_mem_nhdsWithin).exists
  have ht : (0 : ℝ) < t := ht
  have hu' : u + t • W ≠ 0 := fun h => by
    have := (ht1 0).1
    rw [h, inner_zero_right] at this
    exact lt_irrefl _ this
  have low : ∀ i j, ⟪r j, u + t • W⟫ ≤ ⟪r i, u + t • W⟫ →
      ⟪r j, u⟫ < ⟪r i, u⟫ ∨ ⟪r j, u⟫ = ⟪r i, u⟫ ∧ ⟪W, r j⟫ ≤ ⟪W, r i⟫ := by
    intro i j h
    rcases lt_trichotomy ⟪r j, u⟫ ⟪r i, u⟫ with c | c | c
    · exact Or.inl c
    · refine Or.inr ⟨c, ?_⟩
      rw [inn, inn, c] at h
      rw [real_inner_comm, real_inner_comm (r i)]
      exact le_of_mul_le_mul_left (by linarith) ht
    · exact absurd (ht2 i j c) (not_lt.mpr h)
  have peak : ∀ i, ⟪r (i - 1), u + t • W⟫ ≤ ⟪r i, u + t • W⟫ → ⟪r (i + 1), u + t • W⟫ ≤ ⟪r i, u + t • W⟫ →
      P i := by
    intro i a b
    refine hP i fun j hj => ?_
    rcases hj with rfl | rfl
    · exact low _ _ a
    · exact low _ _ b
  exact unimodalOutlineNextToAViewIsLocallyRupert V (u + t • W) 0 k r F G hu' hk hinj hr hV
    (fun i => Or.inl (ht1 i).1) (fun i => Or.inl (ht1 i).2)
    fun i j h1 h2 h3 a b c d => unimodal i j h1 h2 h3 (peak i a b) (peak j c d)

theorem _root_.MinimalityExtra.unimodalLevelTriangleIsLocallyRupert :
    UnimodalLevelTriangleIsLocallyRupert := by
  intro V u k r F G hk hinj hr hV hu h0 h2 hp hs H1 H2
  have h1k : (1 : ZMod k) ≠ 0 := by exact_mod_cast cast_ne (k := k) (m := 1) one_pos (by omega)
  have h2k : (2 : ZMod k) ≠ 0 := by exact_mod_cast cast_ne (k := k) (m := 2) two_pos (by omega)
  have h3k : (3 : ZMod k) ≠ 0 := by exact_mod_cast cast_ne (k := k) (m := 3) three_pos (by omega)
  have s := shadow_of_outline hinj (fun i => ⟨(hr i).1, (hr i).2.1, (hr i).2.2.1⟩) hV hu
  set N : ZMod k → ℝ³ := fun i => ⟪F i, u⟫ • G i - ⟪G i, u⟫ • F i with hN
  -- the normals of the two sides inside the block
  have a1 : ⟪N 1, r 0 - r 1⟫ < 0 := s.below 1 0 (fun h => h1k (by linear_combination -h))
    (fun h => h2k (by linear_combination -h))
  have a0 : ⟪N 0, r 1 - r 0⟫ = 0 := by
    have := s.side 0
    rwa [zero_add] at this
  have b1 : ⟪N 1, r 2 - r 1⟫ = 0 := by
    have := s.side 1
    rwa [one_add_one_eq_two] at this
  have b0 : ⟪N 0, r 2 - r 0⟫ < 0 := s.below 0 2 h2k (by rw [zero_add]; exact fun h => h1k (by linear_combination h))
  -- the tilt: `σ = 1` for increasing and `σ = -1` for decreasing heights
  have tilt : ∃ σ : ℝ, (σ = 1 ∧ ¬(⟪r 3, u⟫ < ⟪r 1, u⟫ ∧ ⟪r 1, u⟫ < ⟪r (-1), u⟫)) ∨
      (σ = -1 ∧ ⟪r 3, u⟫ < ⟪r 1, u⟫ ∧ ⟪r 1, u⟫ < ⟪r (-1), u⟫) := by
    by_cases h : ⟪r 3, u⟫ < ⟪r 1, u⟫ ∧ ⟪r 1, u⟫ < ⟪r (-1), u⟫
    · exact ⟨-1, Or.inr ⟨rfl, h⟩⟩
    · exact ⟨1, Or.inl ⟨rfl, h⟩⟩
  obtain ⟨σ, hσ⟩ := tilt
  set W := σ • (N 1 - N 0) with hW
  have w01 : ⟪W, r 0⟫ - ⟪W, r 1⟫ = σ * ⟪N 1, r 0 - r 1⟫ := by
    have : ⟪N 0, r 0 - r 1⟫ = 0 := by
      rw [← neg_sub, inner_neg_right, a0, neg_zero]
    rw [← inner_sub_right, hW, real_inner_smul_left, inner_sub_left, this, sub_zero]
  have w21 : ⟪W, r 2⟫ - ⟪W, r 1⟫ = -(σ * ⟪N 0, r 2 - r 0⟫) := by
    have : ⟪N 0, r 2 - r 1⟫ = ⟪N 0, r 2 - r 0⟫ := by
      rw [show r 2 - r 1 = (r 2 - r 0) - (r 1 - r 0) by abel, inner_sub_right, a0, sub_zero]
    rw [← inner_sub_right, hW, real_inner_smul_left, inner_sub_left, b1, this]
    ring
  refine lex hk hinj hr hV hu W (fun i => (∀ j, j = i - 1 ∨ j = i + 1 →
      ⟪r j, u⟫ < ⟪r i, u⟫ ∨ ⟪r j, u⟫ = ⟪r i, u⟫ ∧ ⟪W, r j⟫ ≤ ⟪W, r i⟫)) (fun i h => h) ?_
  intro i j hji hji1 hij Pi Pj
  have le : ∀ i, (∀ j, j = i - 1 ∨ j = i + 1 →
      ⟪r j, u⟫ < ⟪r i, u⟫ ∨ ⟪r j, u⟫ = ⟪r i, u⟫ ∧ ⟪W, r j⟫ ≤ ⟪W, r i⟫) →
      ⟪r (i - 1), u⟫ ≤ ⟪r i, u⟫ ∧ ⟪r (i + 1), u⟫ ≤ ⟪r i, u⟫ := by
    intro i h
    constructor
    · rcases h _ (Or.inl rfl) with c | c
      exacts [c.le, c.1.le]
    · rcases h _ (Or.inr rfl) with c | c
      exacts [c.le, c.1.le]
  -- the only peak among the three corners is `r 2`, if both neighbors of the block are lower
  have block : ∀ i, (i = 0 ∨ i = 1 ∨ i = 2) → (∀ j, j = i - 1 ∨ j = i + 1 →
      ⟪r j, u⟫ < ⟪r i, u⟫ ∨ ⟪r j, u⟫ = ⟪r i, u⟫ ∧ ⟪W, r j⟫ ≤ ⟪W, r i⟫) →
      i = 2 ∧ ⟪r (-1), u⟫ < ⟪r 1, u⟫ ∧ ⟪r 3, u⟫ < ⟪r 1, u⟫ := by
    intro i hi P
    have e21 : (2 : ZMod k) - 1 = 1 := by ring
    have e23 : (2 : ZMod k) + 1 = 3 := by ring
    have e10 : (1 : ZMod k) - 1 = 0 := sub_self 1
    have e12 : (1 : ZMod k) + 1 = 2 := one_add_one_eq_two
    have n01 := mul_neg_of_pos_of_neg (a := (1 : ℝ)) one_pos a1
    rcases hσ with ⟨rfl, hc⟩ | ⟨rfl, c3, cm⟩
    · rcases hi with rfl | rfl | rfl
      · have q := P 1 (Or.inr (zero_add _).symm)
        rcases q with q | q
        · linarith
        · linarith [q.2]
      · have q := P 2 (Or.inr e12.symm)
        rcases q with q | q
        · linarith
        · linarith [q.2]
      · have q := P 3 (Or.inr e23.symm)
        have q' := P 1 (Or.inl e21.symm)
        have c3 : ⟪r 3, u⟫ < ⟪r 1, u⟫ := by
          rcases q with q | q
          · linarith
          · exact absurd (q.1.trans h2) hs
        refine ⟨rfl, lt_of_le_of_ne (not_lt.mp fun c => hc ⟨c3, c⟩) hp, c3⟩
    · rcases hi with rfl | rfl | rfl
      · have q := P (-1) (Or.inl (zero_sub _).symm)
        rcases q with q | q <;> linarith [q]
      · have q := P 0 (Or.inl e10.symm)
        rcases q with q | q
        · linarith
        · linarith [q.2]
      · have q := P 1 (Or.inl e21.symm)
        rcases q with q | q
        · linarith
        · linarith [q.2]
  -- one peak in the block and one outside
  have mixed : ∀ i j : ZMod k, (i = 0 ∨ i = 1 ∨ i = 2) → ¬(j = 0 ∨ j = 1 ∨ j = 2) → j ≠ i + 1 →
      (∀ m, m = i - 1 ∨ m = i + 1 →
        ⟪r m, u⟫ < ⟪r i, u⟫ ∨ ⟪r m, u⟫ = ⟪r i, u⟫ ∧ ⟪W, r m⟫ ≤ ⟪W, r i⟫) →
      (∀ m, m = j - 1 ∨ m = j + 1 →
        ⟪r m, u⟫ < ⟪r j, u⟫ ∨ ⟪r m, u⟫ = ⟪r j, u⟫ ∧ ⟪W, r m⟫ ≤ ⟪W, r j⟫) → False := by
    intro i j hi hj adj Pi Pj
    obtain ⟨rfl, cm, c3⟩ := block i hi Pi
    simp only [not_or] at hj
    have j3 : j ≠ 3 := fun h => adj (by rw [h]; ring)
    obtain ⟨u1, u2⟩ := le j Pj
    by_cases jm : j = -1
    · have : j + 1 = 0 := by rw [jm]; ring
      rw [this, h0, jm] at u2
      linarith
    · exact H2 j hj.1 hj.2.1 hj.2.2 j3 jm u1 u2 cm.le c3.le
  by_cases bi : i = 0 ∨ i = 1 ∨ i = 2
  · by_cases bj : j = 0 ∨ j = 1 ∨ j = 2
    · exact hji ((block j bj Pj).1.trans (block i bi Pi).1.symm)
    · exact mixed i j bi bj hji1 Pi Pj
  · by_cases bj : j = 0 ∨ j = 1 ∨ j = 2
    · exact mixed j i bj bi hij Pj Pi
    · simp only [not_or] at bi bj
      exact H1 i j bi.1 bi.2.1 bi.2.2 bj.1 bj.2.1 bj.2.2 hji hji1 hij (le i Pi).1 (le i Pi).2 (le j Pj).1 (le j Pj).2

theorem _root_.MinimalityExtra.levelTriangleWithAtMostFiveCornersIsLocallyRupert :
    LevelTriangleWithAtMostFiveCornersIsLocallyRupert := by
  intro V u k r F G hk hk5 hinj hr hV hu h0 h2
  have : NeZero k := ⟨by omega⟩
  have h1k : (1 : ZMod k) ≠ 0 := by exact_mod_cast cast_ne (k := k) (m := 1) one_pos (by omega)
  have h2k : (2 : ZMod k) ≠ 0 := by exact_mod_cast cast_ne (k := k) (m := 2) two_pos (by omega)
  have h3k : (3 : ZMod k) ≠ 0 := by exact_mod_cast cast_ne (k := k) (m := 3) three_pos (by omega)
  have s := shadow_of_outline hinj (fun i => ⟨(hr i).1, (hr i).2.1, (hr i).2.2.1⟩) hV hu
  set N : ZMod k → ℝ³ := fun i => ⟪F i, u⟫ • G i - ⟪G i, u⟫ • F i with hN
  have hu0 : u ≠ 0 := fun h => by
    have := (hu 0).1
    rw [h, inner_zero_right] at this
    exact lt_irrefl _ this
  have all : ∀ x : ZMod k, ∃ m < k, x = (m : ZMod k) := fun x =>
    ⟨x.val, ZMod.val_lt x, (ZMod.natCast_zmod_val x).symm⟩
  -- all corners level: any tilt will do
  have level : (∀ i, ⟪r i, u⟫ = ⟪r 1, u⟫) → IsLocallyRupert V := by
    intro h
    have hN0 : N 0 ≠ 0 := fun c => by
      have := s.below 0 2 h2k (by rw [zero_add]; exact fun e => h1k (by linear_combination e))
      rw [c, inner_zero_left] at this
      exact lt_irrefl _ this
    refine lex hk hinj hr hV hu (N 0) (fun i => ⟪N 0, r (i - 1)⟫ ≤ ⟪N 0, r i⟫ ∧ ⟪N 0, r (i + 1)⟫ ≤ ⟪N 0, r i⟫)
      (fun i P => ?_) (fun i j a b c Pi Pj => s.unimodal_outline (by omega) hu0 hN0 (s.perp 0) a b c Pi.1 Pi.2 Pj.1 Pj.2)
    have q : ∀ j, j = i - 1 ∨ j = i + 1 → ⟪N 0, r j⟫ ≤ ⟪N 0, r i⟫ := by
      intro j hj
      rcases P j hj with c | c
      · rw [h j, h i] at c
        exact absurd c (lt_irrefl _)
      · exact c.2
    exact ⟨q _ (Or.inl rfl), q _ (Or.inr rfl)⟩
  -- both neighbors of the three corners at another height
  have other : ⟪r (-1), u⟫ ≠ ⟪r 1, u⟫ → ⟪r 3, u⟫ ≠ ⟪r 1, u⟫ → IsLocallyRupert V := by
    intro hp hs
    have out : ∀ i : ZMod k, i ≠ 0 → i ≠ 1 → i ≠ 2 → i = 3 ∨ i = -1 := by
      intro i a b c
      obtain ⟨m, hm, rfl⟩ := all i
      have : m ≠ 0 := by rintro rfl; exact a Nat.cast_zero
      have : m ≠ 1 := by rintro rfl; exact b Nat.cast_one
      have : m ≠ 2 := by rintro rfl; exact c Nat.cast_ofNat
      rcases (show m = 3 ∨ m + 1 = k by omega) with rfl | h
      · exact Or.inl Nat.cast_ofNat
      · refine Or.inr (eq_neg_of_add_eq_zero_left ?_)
        rw [← Nat.cast_add_one, h, ZMod.natCast_self]
    refine unimodalLevelTriangleIsLocallyRupert V u k r F G hk hinj hr hV hu h0 h2 hp hs ?_ ?_
    · intro i j a b c d e f g g1 g2
      exfalso
      have h4 : (-1 : ZMod k) = 3 ∨ (-1 : ZMod k) = 3 + 1 := by
        rcases (show k = 4 ∨ k = 5 by omega) with rfl | rfl
        · exact Or.inl (by decide)
        · exact Or.inr (by decide)
      rcases out i a b c with rfl | rfl <;> rcases out j d e f with rfl | rfl
      · exact g rfl
      · rcases h4 with h | h
        exacts [g h, g1 h]
      · rcases h4 with h | h
        exacts [g h.symm, g2 h]
      · exact g rfl
    · intro i a b c d e
      exact absurd (out i a b c) (not_or.mpr ⟨d, e⟩)
  -- four level corners of a pentagon, the fifth at another height
  have four : k = 5 → ∀ j : ZMod k, ⟪r j, u⟫ = ⟪r 1, u⟫ → ⟪r (j + 1), u⟫ = ⟪r 1, u⟫ →
      ⟪r (j + 2), u⟫ = ⟪r 1, u⟫ → ⟪r (j + 3), u⟫ = ⟪r 1, u⟫ → ⟪r (j + 4), u⟫ ≠ ⟪r 1, u⟫ →
      IsLocallyRupert V := by
    intro k5 j l0 l1 l2 l3 l4
    subst k5
    have around : ∀ i : ZMod 5, i = j ∨ i = j + 1 ∨ i = j + 2 ∨ i = j + 3 ∨ i = j + 4 := by
      intro i
      have : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
      rcases this (i - j) with h | h | h | h | h
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (Or.inl (by linear_combination h))
      · exact Or.inr (Or.inr (Or.inl (by linear_combination h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by linear_combination h))))
    have d : ∀ a b : ZMod 5, a ≠ b → j + a ≠ j + b := fun a b h c => h (add_left_cancel c)
    have d0 : ∀ a : ZMod 5, a ≠ 0 → j + a ≠ j := fun a h c => h (add_left_cancel (c.trans (add_zero j).symm))
    have m1 : j - 1 = j + 4 := by
      rw [sub_eq_add_neg, show (-1 : ZMod 5) = 4 by decide]
    have m2 : j + 1 - 1 = j := add_sub_cancel_right _ _
    have m3 : j + 2 - 1 = j + 1 := by ring
    have m4 : j + 3 - 1 = j + 2 := by ring
    have m5 : j + 4 - 1 = j + 3 := by ring
    have p1 : j + 1 + 1 = j + 2 := by ring
    have p2 : j + 2 + 1 = j + 3 := by ring
    have p3 : j + 3 + 1 = j + 4 := by ring
    have p4 : j + 4 + 1 = j := by
      rw [add_assoc, show (4 : ZMod 5) + 1 = 0 by decide, add_zero]
    -- `E` exposes the corner `j`
    set E := N (j - 1) + N j with hE
    have Eu : ⟪E, u⟫ = 0 := by rw [hE, inner_add_left, s.perp, s.perp, add_zero]
    have top : ∀ i, i ≠ j → ⟪E, r i⟫ < ⟪E, r j⟫ := by
      intro i hi
      have a := s.prev j (r i)
      have c : ⟪E, r i - r j⟫ < 0 := by
        rw [hE, inner_add_left, a]
        by_cases h : i = j + 1
        · have : ⟪N (j - 1), r i - r (j - 1)⟫ < 0 := by
            refine s.below _ _ ?_ (by rwa [sub_add_cancel])
            rw [h, m1]
            exact d _ _ (by decide)
          linarith [s.le j i]
        · linarith [s.below j i hi h, s.le (j - 1) i]
      rw [inner_sub_right] at c
      linarith
    have E0 : E ≠ 0 := fun c => by
      have := top (j + 1) (d0 _ (by decide))
      rw [c, inner_zero_left, inner_zero_left] at this
      exact lt_irrefl _ this
    have low : ∀ (W : ℝ³) (i m : ZMod 5), (⟪r m, u⟫ < ⟪r i, u⟫ ∨ ⟪r m, u⟫ = ⟪r i, u⟫ ∧ ⟪W, r m⟫ ≤ ⟪W, r i⟫) →
        ⟪r m, u⟫ = ⟪r 1, u⟫ → ⟪r i, u⟫ = ⟪r 1, u⟫ → ⟪W, r m⟫ ≤ ⟪W, r i⟫ := by
      intro W i m h a b
      rcases h with c | c
      · rw [a, b] at c
        exact absurd c (lt_irrefl _)
      · exact c.2
    have not_higher : ∀ (W : ℝ³) (i m : ZMod 5), (⟪r m, u⟫ < ⟪r i, u⟫ ∨ ⟪r m, u⟫ = ⟪r i, u⟫ ∧ ⟪W, r m⟫ ≤ ⟪W, r i⟫) →
        ⟪r i, u⟫ < ⟪r m, u⟫ → False := by
      intro W i m h a
      rcases h with c | c
      · exact lt_asymm a c
      · exact a.ne' c.1
    rcases lt_or_gt_of_ne l4 with c | c
    · -- the fifth corner is lower
      refine lex hk hinj hr hV hu (-E) (fun i => (∀ m, m = i - 1 ∨ m = i + 1 →
        ⟪r m, u⟫ < ⟪r i, u⟫ ∨ ⟪r m, u⟫ = ⟪r i, u⟫ ∧ ⟪-E, r m⟫ ≤ ⟪-E, r i⟫)) (fun i h => h) ?_
      intro a b h1 h2 h3 Pa Pb
      have cand : ∀ i, (∀ m, m = i - 1 ∨ m = i + 1 →
          ⟪r m, u⟫ < ⟪r i, u⟫ ∨ ⟪r m, u⟫ = ⟪r i, u⟫ ∧ ⟪-E, r m⟫ ≤ ⟪-E, r i⟫) →
          i = j + 1 ∨ i = j + 2 ∨ i = j + 3 := by
        intro i P
        rcases around i with hi | h | h | h | rfl
        · rw [hi] at P
          have q := low _ _ _ (P _ (Or.inr rfl)) l1 l0
          rw [inner_neg_left, inner_neg_left] at q
          linarith [top (j + 1) (d0 _ (by decide))]
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact (not_higher _ _ _ (P _ (Or.inl m5.symm)) (by rw [l3]; exact c)).elim
      have no : (∀ m, m = j + 1 - 1 ∨ m = j + 1 + 1 →
            ⟪r m, u⟫ < ⟪r (j + 1), u⟫ ∨ ⟪r m, u⟫ = ⟪r (j + 1), u⟫ ∧ ⟪-E, r m⟫ ≤ ⟪-E, r (j + 1)⟫) →
          (∀ m, m = j + 3 - 1 ∨ m = j + 3 + 1 →
            ⟪r m, u⟫ < ⟪r (j + 3), u⟫ ∨ ⟪r m, u⟫ = ⟪r (j + 3), u⟫ ∧ ⟪-E, r m⟫ ≤ ⟪-E, r (j + 3)⟫) → False := by
        intro P Q
        have q1 := low _ _ _ (P _ (Or.inr p1.symm)) l2 l1
        have q3 := low _ _ _ (Q _ (Or.inl m4.symm)) l2 l3
        rw [inner_neg_left, inner_neg_left] at q1 q3
        refine s.unimodal_outline (W := E) (i := j) (j := j + 2) (by omega) hu0 E0 Eu (d0 _ (by decide))
          (d _ _ (by decide)) (fun h => ?_) (by rw [m1]; exact (top _ (d0 _ (by decide))).le)
          (top _ (d0 _ (by decide))).le (by rw [m3]; linarith) (by rw [p2]; linarith)
        rw [add_assoc] at h
        exact d0 (2 + 1) (by decide) h.symm
      rcases cand a Pa with rfl | rfl | rfl <;> rcases cand b Pb with rfl | rfl | rfl
      · exact h1 rfl
      · exact h2 p1.symm
      · exact no Pa Pb
      · exact h3 p1.symm
      · exact h1 rfl
      · exact h2 p2.symm
      · exact no Pb Pa
      · exact h3 p2.symm
      · exact h1 rfl
    · -- the fifth corner is higher
      refine lex hk hinj hr hV hu E (fun i => (∀ m, m = i - 1 ∨ m = i + 1 →
        ⟪r m, u⟫ < ⟪r i, u⟫ ∨ ⟪r m, u⟫ = ⟪r i, u⟫ ∧ ⟪E, r m⟫ ≤ ⟪E, r i⟫)) (fun i h => h) ?_
      intro a b h1 h2 h3 Pa Pb
      have only : ∀ i, (∀ m, m = i - 1 ∨ m = i + 1 →
          ⟪r m, u⟫ < ⟪r i, u⟫ ∨ ⟪r m, u⟫ = ⟪r i, u⟫ ∧ ⟪E, r m⟫ ≤ ⟪E, r i⟫) → i = j + 4 := by
        intro i P
        rcases around i with h | h | h | h | h
        · rw [h] at P
          exact (not_higher _ _ _ (P _ (Or.inl m1.symm)) (by rw [l0]; exact c)).elim
        · rw [h] at P
          have q := low _ _ _ (P _ (Or.inl m2.symm)) l0 l1
          linarith [top (j + 1) (d0 _ (by decide))]
        · rw [h] at P
          have q1 := low _ _ _ (P _ (Or.inl m3.symm)) l1 l2
          have q3 := low _ _ _ (P _ (Or.inr p2.symm)) l3 l2
          refine (s.unimodal_outline (W := E) (i := j) (j := j + 2) (by omega) hu0 E0 Eu (d0 _ (by decide))
            (d _ _ (by decide)) (fun h => ?_) (by rw [m1]; exact (top _ (d0 _ (by decide))).le)
            (top _ (d0 _ (by decide))).le (by rwa [m3]) (by rwa [p2])).elim
          rw [add_assoc] at h
          exact d0 (2 + 1) (by decide) h.symm
        · rw [h] at P
          exact (not_higher _ _ _ (P _ (Or.inr p3.symm)) (by rw [l3]; exact c)).elim
        · exact h
      exact h1 ((only b Pb).trans (only a Pa).symm)
  have flat : ⟪r 3, u⟫ = ⟪r 1, u⟫ → (k = 5 → ⟪r 4, u⟫ = ⟪r 1, u⟫) → IsLocallyRupert V := by
    intro l3 l4
    refine level fun i => ?_
    obtain ⟨m, hm, rfl⟩ := all i
    have : m < 5 := by omega
    interval_cases m
    · rw [Nat.cast_zero]; exact h0
    · rw [Nat.cast_one]
    · rw [Nat.cast_ofNat]; exact h2
    · rw [Nat.cast_ofNat]; exact l3
    · rw [Nat.cast_ofNat]; exact l4 (by omega)
  by_cases hs : ⟪r 3, u⟫ = ⟪r 1, u⟫ <;> by_cases hp : ⟪r (-1), u⟫ = ⟪r 1, u⟫
  · refine flat hs fun k5 => ?_
    subst k5
    rwa [show (4 : ZMod 5) = -1 by decide]
  · rcases (show k = 4 ∨ k = 5 by omega) with k4 | k5
    · subst k4
      exact absurd (show ⟪r (-1), u⟫ = ⟪r 1, u⟫ by rwa [show (-1 : ZMod 4) = 3 by decide]) hp
    · subst k5
      refine four rfl 0 h0 ?_ ?_ ?_ ?_
      · rw [zero_add]
      · rwa [zero_add]
      · rwa [zero_add]
      · rwa [zero_add, show (4 : ZMod 5) = -1 by decide]
  · rcases (show k = 4 ∨ k = 5 by omega) with k4 | k5
    · subst k4
      exact absurd (show ⟪r 3, u⟫ = ⟪r 1, u⟫ by rwa [show (3 : ZMod 4) = -1 by decide]) hs
    · subst k5
      refine four rfl (-1) hp ?_ ?_ ?_ ?_
      · rwa [neg_add_cancel]
      · rw [show (-1 : ZMod 5) + 2 = 1 by decide]
      · rwa [show (-1 : ZMod 5) + 3 = 2 by decide]
      · rwa [show (-1 : ZMod 5) + 4 = 3 by decide]
  · exact other hp hs

end Minimality.LevelTriangle
