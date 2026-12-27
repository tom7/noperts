module

public import MinimalityExtra.EdgeShadow
public import MinimalityExtra.PlaneView
public import Minimality.CornerFrame

/-!
# Solids of the type of the cube: normals, rims, and views with one visible face

The proofs about these solids only use the outer normals of the faces. An edge between the faces with the normals `F` and
`G` is parallel to `F × G`, so at the view `u` it rises or falls with the sign of `det (F, G, u)`. A face is visible if its
normal has a positive product with `u`.

* `hasInwardMotion_of_normalRim`: A cycle of edges, each between a visible and a hidden face, is the rim. If no two
  vertices of the rim that are not neighbors are both peaks (not lower than either neighbor), then there is an inward motion.
  Ties are allowed, for the faces and for the heights.
* `Cube.oneFace`: If only one face is visible, the solid has an inward motion.
* `Cube.pair`: Otherwise, looking along `F × G` for two neighboring faces, one of the two faces opposite to them is
  visible and the other is hidden, up to ties.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality MinimalityExtra.LexView

namespace Minimality.CubeType

/-! ### Algebra -/

theorem det3_cross_left (F G z w : ℝ³) :
    det3 (cross F G) z w = ⟪F, z⟫ * ⟪G, w⟫ - ⟪G, z⟫ * ⟪F, w⟫ := by
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Cramer's rule. -/
theorem cramer (F G H e : ℝ³) :
    det3 F G H • e = ⟪F, e⟫ • cross G H + ⟪G, e⟫ • cross H F + ⟪H, e⟫ • cross F G := by
  ext i
  fin_cases i <;>
  · simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]
    ring

theorem inner_cross (x y z : ℝ³) : ⟪z, cross x y⟫ = det3 x y z := real_inner_comm _ _

/-- The three-term relation of the determinants with a fixed vector `x`. -/
theorem threeTerm (x j k l u : ℝ³) :
    det3 x k u * det3 x j l = det3 x j u * det3 x k l + det3 x l u * det3 x j k := by
  simp only [det3_expand]; ring

/-- The view `u` in terms of the determinants at a vertex. -/
theorem norm_view (x y z u : ℝ³) :
    ⟪z, u⟫ * det3 x y u + ⟪x, u⟫ * det3 y z u + ⟪y, u⟫ * det3 z x u = det3 x y z * ⟪u, u⟫ := by
  simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

theorem det3_swap₁₂ (x y z : ℝ³) : det3 y x z = -det3 x y z := by simp only [det3_expand]; ring

theorem det3_rot (x y z : ℝ³) : det3 y z x = det3 x y z := by simp only [det3_expand]; ring

theorem det3_self_left (x y : ℝ³) : det3 x y x = 0 := by simp only [det3_expand]; ring

theorem det3_self_right (x y : ℝ³) : det3 x y y = 0 := by simp only [det3_expand]; ring

theorem det3_neg₁ (x y z : ℝ³) : det3 (-x) y z = -det3 x y z := by
  simp only [det3_expand, PiLp.neg_apply]; ring

theorem det3_neg₂ (x y z : ℝ³) : det3 x (-y) z = -det3 x y z := by
  simp only [det3_expand, PiLp.neg_apply]; ring

theorem det3_neg₃ (x y z : ℝ³) : det3 x y (-z) = -det3 x y z := by
  simp only [det3_expand, PiLp.neg_apply]; ring

theorem det3_cross (x y : ℝ³) : det3 x y (cross x y) = ⟪cross x y, cross x y⟫ := rfl

/-- `det (x, y, z × t)` is symmetric in the two pairs. This is where the metric enters. -/
theorem det3_cross_comm (x y z t : ℝ³) : det3 x y (cross z t) = det3 z t (cross x y) :=
  real_inner_comm _ _

theorem cross_ne_zero {x y z : ℝ³} (h : det3 x y z ≠ 0) : cross x y ≠ 0 := by
  intro h0; exact h (by rw [det3, h0, inner_zero_left])

theorem det3_neg_neg (x y z : ℝ³) : det3 (-x) (-y) z = det3 x y z := by rw [det3_neg₁, det3_neg₂, neg_neg]

theorem det3_neg_swap (x y z : ℝ³) : det3 y (-x) z = det3 x y z := by rw [det3_neg₂, det3_swap₁₂, neg_neg]

/-- In `y p = x q + z r` with positive `p`, `q`, `r`, the signs of `x`, `y`, `z` are not `+ - +`. -/
theorem not_pnp {x y z p q r : ℝ} (e : y * p = x * q + z * r) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hx : 0 ≤ x) (hy : y ≤ 0) (hz : 0 ≤ z) (h : 0 < x ∨ y < 0 ∨ 0 < z) : False := by
  have h1 := mul_nonneg hx hq.le
  have h2 := mul_nonneg hz hr.le
  have h3 := mul_nonneg (neg_nonneg.2 hy) hp.le
  rcases h with h | h | h
  · linarith [mul_pos h hq]
  · linarith [mul_pos (neg_pos.2 h) hp]
  · linarith [mul_pos h hr]

theorem not_npn {x y z p q r : ℝ} (e : y * p = x * q + z * r) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hx : x ≤ 0) (hy : 0 ≤ y) (hz : z ≤ 0) (h : x < 0 ∨ 0 < y ∨ z < 0) : False :=
  not_pnp (x := -x) (y := -y) (z := -z) (by linarith) hp hq hr (by linarith) (by linarith) (by linarith)
    (by simpa using h)

/-! ### A rim given by normals -/

/-- Positive at the view, or zero there and positive after the tilt. -/
def Lex (p q : ℝ) : Prop := 0 < p ∨ p = 0 ∧ 0 < q

/-- `xy` is an edge of the solid between the faces with the outer normals `F` and `G`, and points along `F × G`. -/
structure Step (V : Finset ℝ³) (F G x y : ℝ³) : Prop where
  left : x ∈ V
  right : y ∈ V
  dir : ∃ l : ℝ, 0 < l ∧ y - x = l • cross F G
  leF : ∀ z ∈ V, ⟪F, z - x⟫ ≤ 0
  leG : ∀ z ∈ V, ⟪G, z - x⟫ ≤ 0
  eq : ∀ z ∈ V, ⟪F, z - x⟫ = 0 → ⟪G, z - x⟫ = 0 → z = x ∨ z = y

/-- A step whose face `F` is visible and whose face `G` is hidden, at the view `u` tilted toward `v`. -/
structure RimStep (V : Finset ℝ³) (u v F G x y : ℝ³) : Prop extends Step V F G x y where
  vis : Lex ⟪F, u⟫ ⟪F, v⟫
  hid : Lex (-⟪G, u⟫) (-⟪G, v⟫)

section
variable {V : Finset ℝ³} {F G x y u v : ℝ³}

theorem Step.symm (h : Step V F G x y) : Step V G F y x := by
  obtain ⟨hx, hy, ⟨l, hl, e⟩, h1, h2, h3⟩ := h
  have f0 : ⟪F, y - x⟫ = 0 := by rw [e, real_inner_smul_right, inner_cross, det3_self_left, mul_zero]
  have g0 : ⟪G, y - x⟫ = 0 := by rw [e, real_inner_smul_right, inner_cross, det3_self_right, mul_zero]
  have f1 : ∀ z, ⟪F, z - y⟫ = ⟪F, z - x⟫ := fun z => by
    rw [show z - y = (z - x) - (y - x) by abel, inner_sub_right, f0, sub_zero]
  have g1 : ∀ z, ⟪G, z - y⟫ = ⟪G, z - x⟫ := fun z => by
    rw [show z - y = (z - x) - (y - x) by abel, inner_sub_right, g0, sub_zero]
  refine ⟨hy, hx, ⟨l, hl, ?_⟩, fun z hz => ?_, fun z hz => ?_, fun z hz a b => ?_⟩
  · rw [← neg_sub, e, ← smul_neg]
    congr 1
    ext i
    fin_cases i <;> simp [cross] <;> ring
  · rw [g1]; exact h2 z hz
  · rw [f1]; exact h1 z hz
  · rw [f1] at b; rw [g1] at a
    exact (h3 z hz b a).symm

theorem Step.height_nonpos (h : Step V F G x y) (hu : ⟪y - x, u⟫ ≤ 0) : det3 F G u ≤ 0 := by
  obtain ⟨l, hl, e⟩ := h.dir
  rw [e, real_inner_smul_left] at hu
  exact nonpos_of_mul_nonpos_right hu hl

theorem Step.height_nonneg (h : Step V F G x y) (hu : ⟪x - y, u⟫ ≤ 0) : 0 ≤ det3 F G u := by
  obtain ⟨l, hl, e⟩ := h.dir
  rw [← neg_sub, e, inner_neg_left, real_inner_smul_left, neg_nonpos] at hu
  exact nonneg_of_mul_nonneg_right hu hl

theorem lex_comb {A B f f' g g' : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A ≠ 0 ∨ B ≠ 0) (hf : Lex f f')
    (hg : Lex g g') : Lex (A * g + B * f) (A * g' + B * f') := by
  have f0 : 0 ≤ f := by rcases hf with h | h; exacts [h.le, h.1.ge]
  have g0 : 0 ≤ g := by rcases hg with h | h; exacts [h.le, h.1.ge]
  rcases (add_nonneg (mul_nonneg hA g0) (mul_nonneg hB f0)).lt_or_eq with h | h
  · exact Or.inl h
  have h1 : A * g = 0 := by linarith [mul_nonneg hA g0, mul_nonneg hB f0]
  have h2 : B * f = 0 := by linarith [mul_nonneg hA g0, mul_nonneg hB f0]
  have pA : 0 ≤ A * g' ∧ (A ≠ 0 → 0 < A * g') := by
    rcases eq_or_ne A 0 with r | r
    · simp [r]
    · have g1 : g = 0 := (mul_eq_zero.1 h1).resolve_left r
      have : 0 < A * g' := mul_pos (lt_of_le_of_ne hA r.symm) (hg.resolve_left (by simp [g1])).2
      exact ⟨this.le, fun _ => this⟩
  have pB : 0 ≤ B * f' ∧ (B ≠ 0 → 0 < B * f') := by
    rcases eq_or_ne B 0 with r | r
    · simp [r]
    · have g1 : f = 0 := (mul_eq_zero.1 h2).resolve_left r
      have : 0 < B * f' := mul_pos (lt_of_le_of_ne hB r.symm) (hf.resolve_left (by simp [g1])).2
      exact ⟨this.le, fun _ => this⟩
  refine Or.inr ⟨h.symm, ?_⟩
  rcases hAB with r | r
  · linarith [pA.2 r, pB.1]
  · linarith [pA.1, pB.2 r]

/-- All other points are strictly to the left of an edge between a visible and a hidden face. -/
theorem RimStep.lexPos (h : RimStep V u v F G x y) {z : ℝ³} (hz : z ∈ V) (h1 : z ≠ x) (h2 : z ≠ y) (t : ℝ³) :
    LexPos3 (det3 (y - x) (z - x) u) (det3 (y - x) (z - x) v) (det3 (y - x) (z - x) t) := by
  obtain ⟨l, hl, e⟩ := h.dir
  have key : ∀ w, det3 (y - x) (z - x) w = l * ((-⟪F, z - x⟫) * (-⟪G, w⟫) + (-⟪G, z - x⟫) * ⟪F, w⟫) := by
    intro w
    have : det3 (l • cross F G) (z - x) w = l * det3 (cross F G) (z - x) w := by
      simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e, this, det3_cross_left]; ring
  have := lex_comb (A := -⟪F, z - x⟫) (B := -⟪G, z - x⟫) (by linarith [h.leF z hz]) (by linarith [h.leG z hz])
    (by
      by_contra hc
      push Not at hc
      rcases h.eq z hz (by linarith [hc.1]) (by linarith [hc.2]) with r | r
      · exact h1 r
      · exact h2 r) h.vis h.hid
  rw [key, key]
  rcases this with r | ⟨r, s⟩
  · exact Or.inl (mul_pos hl r)
  · exact Or.inr ⟨by rw [r, mul_zero], Or.inl (mul_pos hl s)⟩

end

/-- **A rim given by normals.** The points `r i` form a cycle of edges, each between a visible and a hidden face, at
the view `u` tilted toward `v`. If no two points of the cycle that are not neighbors are both peaks (not lower than
either neighbor, at the view `u`), then there is an inward motion. -/
theorem hasInwardMotion_of_normalRim {V : Finset ℝ³} {u v : ℝ³} (hu : u ≠ 0) {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (n2 : (2 : ZMod k) ≠ 0) (n3 : (3 : ZMod k) ≠ 0) {r : ZMod k → ℝ³} (hinj : Function.Injective r)
    (hs : ∀ i, ∃ F G, RimStep V u v F G (r i) (r (i + 1)))
    (hp : ∀ i j, j ≠ i → j ≠ i + 1 → i ≠ j + 1 → ⟪r (i - 1) - r i, u⟫ ≤ 0 → ⟪r (i + 1) - r i, u⟫ ≤ 0 →
      ⟪r (j - 1) - r j, u⟫ ≤ 0 → ⟪r (j + 1) - r j, u⟫ ≤ 0 → False) :
    HasInwardMotion V := by
  have n1 : (1 : ZMod k) ≠ 0 := fun h => n2 (by rw [← one_add_one_eq_two, h, add_zero])
  let P : ZMod k → Prop := fun i => ⟪r (i - 1) - r i, u⟫ ≤ 0 ∧ ⟪r (i + 1) - r i, u⟫ ≤ 0
  have low : ∀ i, ¬ P i → 0 < ⟪r (i - 1) - r i, u⟫ ∨ 0 < ⟪r (i + 1) - r i, u⟫ := by
    intro i hi
    by_contra hc
    push Not at hc
    exact hi hc
  have near : ∀ i j, P i → P j → j ≠ i → j ≠ i + 1 → i = j + 1 := by
    intro i j hi hj h1 h2
    by_contra h3
    exact hp i j h1 h2 h3 hi.1 hi.2 hj.1 hj.2
  have fin : ∀ t : ℝ³, (∃ p, ∀ i, i ≠ p →
      LexPos3 (⟪r (i - 1) - r i, u⟫) (⟪r (i - 1) - r i, v⟫) (⟪r (i - 1) - r i, t⟫) ∨
      LexPos3 (⟪r (i + 1) - r i, u⟫) (⟪r (i + 1) - r i, v⟫) (⟪r (i + 1) - r i, t⟫)) →
      HasInwardMotion V := by
    intro t ht
    refine hasInwardMotion_of_lexView V u v t hu hk r (fun i => ?_) (fun i j h1 h2 => ?_)
      (fun y hy h i => ?_) ht
    · obtain ⟨F, G, h⟩ := hs i; exact h.left
    · obtain ⟨F, G, h⟩ := hs i
      obtain ⟨F', G', h'⟩ := hs j
      exact h.lexPos h'.left (fun e => h1 (hinj e)) (fun e => h2 (hinj e)) t
    · obtain ⟨F, G, h'⟩ := hs i
      exact h'.lexPos hy (h i) (h (i + 1)) t
  by_cases hm : ∃ m, P m ∧ P (m + 1)
  · -- two neighboring peaks at the same height; the tilt decides
    obtain ⟨m, h1, h2⟩ := hm
    have oth : ∀ i, i ≠ m → i ≠ m + 1 → ¬ P i := by
      intro i a b hi
      have e1 := near m i h1 hi a b
      have e2 : i ≠ m + 1 + 1 := by
        intro e
        apply n3
        have : m + 3 = m := by
          calc m + 3 = m + 1 + 1 + 1 := by ring
            _ = m := by rw [← e, ← e1]
        simpa using this
      have e3 := near (m + 1) i h2 hi b e2
      exact a (add_right_cancel e3).symm
    have h0 : ⟪r (m + 1) - r m, u⟫ = 0 := by
      have := h2.1
      rw [add_sub_cancel_right, ← neg_sub, inner_neg_left] at this
      exact le_antisymm h1.2 (by linarith)
    have hne : r (m + 1) - r m ≠ 0 := sub_ne_zero.2 fun e => n1 (by simpa using hinj e)
    have hpos : 0 < ⟪r (m + 1) - r m, r (m + 1) - r m⟫ := real_inner_self_pos.2 hne
    refine fin (r (m + 1) - r m) ?_
    rcases lt_or_ge ⟪r (m + 1) - r m, v⟫ 0 with hv | hv
    · refine ⟨m, fun i hi => ?_⟩
      by_cases hi' : i = m + 1
      · left
        rw [hi', add_sub_cancel_right, ← neg_sub, inner_neg_left, inner_neg_left, h0]
        exact Or.inr ⟨neg_zero, Or.inl (by linarith)⟩
      · exact (low i (oth i hi hi')).imp Or.inl Or.inl
    · refine ⟨m + 1, fun i hi => ?_⟩
      by_cases hi' : i = m
      · right
        rw [hi', h0]
        rcases hv.lt_or_eq with h | h
        · exact Or.inr ⟨rfl, Or.inl h⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨h.symm, hpos⟩⟩
      · exact (low i (oth i hi' hi)).imp Or.inl Or.inl
  · by_cases hm' : ∃ m, P m
    · obtain ⟨m, h1⟩ := hm'
      refine fin 0 ⟨m, fun i hi => (low i fun h => hm ?_).imp Or.inl Or.inl⟩
      by_cases e : i = m + 1
      · exact ⟨m, h1, e ▸ h⟩
      · exact ⟨i, h, near m i h1 h hi e ▸ h1⟩
    · push Not at hm'
      exact fin 0 ⟨0, fun i _ => (low i (hm' i)).imp Or.inl Or.inl⟩

/-- `hasInwardMotion_of_normalRim` for a quadrilateral. The heights enter as determinants. -/
theorem hasInwardMotion_of_quad {V : Finset ℝ³} {u v r₀ r₁ r₂ r₃ F₀ F₁ F₂ F₃ G₀ G₁ G₂ G₃ : ℝ³}
    (hu : u ≠ 0) (hnd : [r₀, r₁, r₂, r₃].Nodup)
    (s₀ : RimStep V u v F₀ G₀ r₀ r₁) (s₁ : RimStep V u v F₁ G₁ r₁ r₂) (s₂ : RimStep V u v F₂ G₂ r₂ r₃)
    (s₃ : RimStep V u v F₃ G₃ r₃ r₀)
    (h02 : 0 ≤ det3 F₃ G₃ u → det3 F₀ G₀ u ≤ 0 → 0 ≤ det3 F₁ G₁ u → det3 F₂ G₂ u ≤ 0 → False)
    (h13 : 0 ≤ det3 F₀ G₀ u → det3 F₁ G₁ u ≤ 0 → 0 ≤ det3 F₂ G₂ u → det3 F₃ G₃ u ≤ 0 → False) :
    HasInwardMotion V := by
  let r : ZMod 4 → ℝ³ := ![r₀, r₁, r₂, r₃]
  have cs : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hinj : Function.Injective r := by
    have : Function.Injective (![r₀, r₁, r₂, r₃] : Fin 4 → ℝ³) := by
      have := List.nodup_ofFn.1 (by simpa [List.ofFn_succ] using hnd :
        (List.ofFn (![r₀, r₁, r₂, r₃] : Fin 4 → ℝ³)).Nodup)
      exact this
    exact this
  refine hasInwardMotion_of_normalRim (r := r) (v := v) hu (by norm_num) (by decide) (by decide) hinj ?_ ?_
  · intro i
    rcases cs i with rfl | rfl | rfl | rfl
    exacts [⟨_, _, s₀⟩, ⟨_, _, s₁⟩, ⟨_, _, s₂⟩, ⟨_, _, s₃⟩]
  · have p0 : ⟪r (0 - 1) - r 0, u⟫ ≤ 0 → ⟪r (0 + 1) - r 0, u⟫ ≤ 0 → 0 ≤ det3 F₃ G₃ u ∧ det3 F₀ G₀ u ≤ 0 :=
      fun a b => ⟨s₃.height_nonneg a, s₀.height_nonpos b⟩
    have p1 : ⟪r (1 - 1) - r 1, u⟫ ≤ 0 → ⟪r (1 + 1) - r 1, u⟫ ≤ 0 → 0 ≤ det3 F₀ G₀ u ∧ det3 F₁ G₁ u ≤ 0 :=
      fun a b => ⟨s₀.height_nonneg a, s₁.height_nonpos b⟩
    have p2 : ⟪r (2 - 1) - r 2, u⟫ ≤ 0 → ⟪r (2 + 1) - r 2, u⟫ ≤ 0 → 0 ≤ det3 F₁ G₁ u ∧ det3 F₂ G₂ u ≤ 0 :=
      fun a b => ⟨s₁.height_nonneg a, s₂.height_nonpos b⟩
    have p3 : ⟪r (3 - 1) - r 3, u⟫ ≤ 0 → ⟪r (3 + 1) - r 3, u⟫ ≤ 0 → 0 ≤ det3 F₂ G₂ u ∧ det3 F₃ G₃ u ≤ 0 :=
      fun a b => ⟨s₂.height_nonneg a, s₃.height_nonpos b⟩
    intro i j a b c h1 h2 h3 h4
    rcases cs i with rfl | rfl | rfl | rfl <;> rcases cs j with rfl | rfl | rfl | rfl <;>
      first
      | exact a (by decide)
      | exact b (by decide)
      | exact c (by decide)
      | exact h02 (p0 h1 h2).1 (p0 h1 h2).2 (p2 h3 h4).1 (p2 h3 h4).2
      | exact h02 (p0 h3 h4).1 (p0 h3 h4).2 (p2 h1 h2).1 (p2 h1 h2).2
      | exact h13 (p1 h1 h2).1 (p1 h1 h2).2 (p3 h3 h4).1 (p3 h3 h4).2
      | exact h13 (p1 h3 h4).1 (p1 h3 h4).2 (p3 h1 h2).1 (p3 h1 h2).2

/-- `hasInwardMotion_of_normalRim` for a hexagon. The heights enter as determinants `dᵢ`: The edge from `rᵢ` to the
next point rises if `dᵢ > 0`. So `rᵢ` is a peak if `dᵢ₋₁ ≥ 0` and `dᵢ ≤ 0`. -/
theorem hasInwardMotion_of_hexagon {V : Finset ℝ³}
    {u v r₀ r₁ r₂ r₃ r₄ r₅ F₀ F₁ F₂ F₃ F₄ F₅ G₀ G₁ G₂ G₃ G₄ G₅ : ℝ³} {d₀ d₁ d₂ d₃ d₄ d₅ : ℝ}
    (hu : u ≠ 0) (hnd : [r₀, r₁, r₂, r₃, r₄, r₅].Nodup)
    (s₀ : RimStep V u v F₀ G₀ r₀ r₁) (s₁ : RimStep V u v F₁ G₁ r₁ r₂) (s₂ : RimStep V u v F₂ G₂ r₂ r₃)
    (s₃ : RimStep V u v F₃ G₃ r₃ r₄) (s₄ : RimStep V u v F₄ G₄ r₄ r₅) (s₅ : RimStep V u v F₅ G₅ r₅ r₀)
    (e₀ : det3 F₀ G₀ u = d₀) (e₁ : det3 F₁ G₁ u = d₁) (e₂ : det3 F₂ G₂ u = d₂) (e₃ : det3 F₃ G₃ u = d₃)
    (e₄ : det3 F₄ G₄ u = d₄) (e₅ : det3 F₅ G₅ u = d₅)
    (h02 : 0 ≤ d₅ → d₀ ≤ 0 → 0 ≤ d₁ → d₂ ≤ 0 → False) (h03 : 0 ≤ d₅ → d₀ ≤ 0 → 0 ≤ d₂ → d₃ ≤ 0 → False)
    (h04 : 0 ≤ d₅ → d₀ ≤ 0 → 0 ≤ d₃ → d₄ ≤ 0 → False) (h13 : 0 ≤ d₀ → d₁ ≤ 0 → 0 ≤ d₂ → d₃ ≤ 0 → False)
    (h14 : 0 ≤ d₀ → d₁ ≤ 0 → 0 ≤ d₃ → d₄ ≤ 0 → False) (h15 : 0 ≤ d₀ → d₁ ≤ 0 → 0 ≤ d₄ → d₅ ≤ 0 → False)
    (h24 : 0 ≤ d₁ → d₂ ≤ 0 → 0 ≤ d₃ → d₄ ≤ 0 → False) (h25 : 0 ≤ d₁ → d₂ ≤ 0 → 0 ≤ d₄ → d₅ ≤ 0 → False)
    (h35 : 0 ≤ d₂ → d₃ ≤ 0 → 0 ≤ d₄ → d₅ ≤ 0 → False) :
    HasInwardMotion V := by
  let r : ZMod 6 → ℝ³ := ![r₀, r₁, r₂, r₃, r₄, r₅]
  let d : ZMod 6 → ℝ := ![d₀, d₁, d₂, d₃, d₄, d₅]
  have cs : ∀ i : ZMod 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  have hinj : Function.Injective r := by
    have : Function.Injective (![r₀, r₁, r₂, r₃, r₄, r₅] : Fin 6 → ℝ³) :=
      List.nodup_ofFn.1 (by simpa [List.ofFn_succ] using hnd)
    exact this
  subst e₀ e₁ e₂ e₃ e₄ e₅
  refine hasInwardMotion_of_normalRim (r := r) (v := v) hu (by norm_num) (by decide) (by decide) hinj ?_ ?_
  · intro i
    rcases cs i with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨_, _, s₀⟩, ⟨_, _, s₁⟩, ⟨_, _, s₂⟩, ⟨_, _, s₃⟩, ⟨_, _, s₄⟩, ⟨_, _, s₅⟩]
  · have pk : ∀ i, ⟪r (i - 1) - r i, u⟫ ≤ 0 → ⟪r (i + 1) - r i, u⟫ ≤ 0 → 0 ≤ d (i - 1) ∧ d i ≤ 0 := by
      intro i a b
      rcases cs i with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨s₅.height_nonneg a, s₀.height_nonpos b⟩, ⟨s₀.height_nonneg a, s₁.height_nonpos b⟩,
        ⟨s₁.height_nonneg a, s₂.height_nonpos b⟩, ⟨s₂.height_nonneg a, s₃.height_nonpos b⟩,
        ⟨s₃.height_nonneg a, s₄.height_nonpos b⟩, ⟨s₄.height_nonneg a, s₅.height_nonpos b⟩]
    intro i j a b c h1 h2 h3 h4
    obtain ⟨x1, x2⟩ := pk i h1 h2
    obtain ⟨x3, x4⟩ := pk j h3 h4
    clear h1 h2 h3 h4 pk
    rcases cs i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases cs j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact a (by decide)
      | exact b (by decide)
      | exact c (by decide)
      | exact h02 x1 x2 x3 x4
      | exact h03 x1 x2 x3 x4
      | exact h04 x1 x2 x3 x4
      | exact h13 x1 x2 x3 x4
      | exact h14 x1 x2 x3 x4
      | exact h15 x1 x2 x3 x4
      | exact h24 x1 x2 x3 x4
      | exact h25 x1 x2 x3 x4
      | exact h35 x1 x2 x3 x4
      | exact h02 x3 x4 x1 x2
      | exact h03 x3 x4 x1 x2
      | exact h04 x3 x4 x1 x2
      | exact h13 x3 x4 x1 x2
      | exact h14 x3 x4 x1 x2
      | exact h15 x3 x4 x1 x2
      | exact h24 x3 x4 x1 x2
      | exact h25 x3 x4 x1 x2
      | exact h35 x3 x4 x1 x2

/-! ### The cube through its normals -/

/-- The points `v i j k` are the vertices of a combinatorial cube, and `a i`, `b j`, `c k` are the outer normals of its faces. -/
structure Cube (V : Finset ℝ³) (v : Fin 2 → Fin 2 → Fin 2 → ℝ³) (a b c : Fin 2 → ℝ³) : Prop where
  mem : ∀ x, x ∈ V ↔ ∃ i j k, x = v i j k
  a0 : ∀ i j k j' k', ⟪a i, v i j' k' - v i j k⟫ = 0
  a1 : ∀ i i' j k j' k', i' ≠ i → ⟪a i, v i' j' k' - v i j k⟫ < 0
  b0 : ∀ i j k i' k', ⟪b j, v i' j k' - v i j k⟫ = 0
  b1 : ∀ i j j' k i' k', j' ≠ j → ⟪b j, v i' j' k' - v i j k⟫ < 0
  c0 : ∀ i j k i' j', ⟪c k, v i' j' k - v i j k⟫ = 0
  c1 : ∀ i j k k' i' j', k' ≠ k → ⟪c k, v i' j' k' - v i j k⟫ < 0

namespace Cube
variable {V : Finset ℝ³} {v : Fin 2 → Fin 2 → Fin 2 → ℝ³} {a b c : Fin 2 → ℝ³}

/-- The three pairs of faces can be rotated. -/
theorem rot (C : Cube V v a b c) : Cube V (fun i j k => v k i j) b c a :=
  ⟨fun x => (C.mem x).trans ⟨fun ⟨i, j, k, h⟩ => ⟨j, k, i, h⟩, fun ⟨i, j, k, h⟩ => ⟨k, i, j, h⟩⟩,
    fun _ _ _ _ _ => C.b0 _ _ _ _ _, fun _ _ _ _ _ _ h => C.b1 _ _ _ _ _ _ h,
    fun _ _ _ _ _ => C.c0 _ _ _ _ _, fun _ _ _ _ _ _ h => C.c1 _ _ _ _ _ _ h,
    fun _ _ _ _ _ => C.a0 _ _ _ _ _, fun _ _ _ _ _ _ h => C.a1 _ _ _ _ _ _ h⟩

/-- The names of two opposite faces can be exchanged. -/
theorem flip (C : Cube V v a b c) : Cube V (fun i j k => v (1 - i) j k) (fun i => a (1 - i)) b c :=
  ⟨fun x => (C.mem x).trans ⟨fun ⟨i, j, k, h⟩ => ⟨1 - i, j, k, by rw [sub_sub_cancel]; exact h⟩,
      fun ⟨i, j, k, h⟩ => ⟨1 - i, j, k, h⟩⟩,
    fun _ _ _ _ _ => C.a0 _ _ _ _ _, fun _ _ _ _ _ _ h => C.a1 _ _ _ _ _ _ (fun e => h (sub_right_injective e)),
    fun _ _ _ _ _ => C.b0 _ _ _ _ _, fun _ _ _ _ _ _ h => C.b1 _ _ _ _ _ _ h,
    fun _ _ _ _ _ => C.c0 _ _ _ _ _, fun _ _ _ _ _ _ h => C.c1 _ _ _ _ _ _ h⟩

/-- The mirror image in a point. -/
theorem neg (C : Cube V v a b c) :
    Cube (V.image Neg.neg) (fun i j k => -v i j k) (fun i => -a i) (fun i => -b i) (fun i => -c i) := by
  have e : ∀ n x y : ℝ³, ⟪-n, -x - -y⟫ = ⟪n, x - y⟫ := fun n x y => by
    rw [show -x - -y = -(x - y) by abel, inner_neg_neg]
  refine ⟨fun x => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, j, k, rfl⟩ := (C.mem y).1 hy
      exact ⟨i, j, k, rfl⟩
    · rintro ⟨i, j, k, rfl⟩
      exact ⟨_, (C.mem _).2 ⟨i, j, k, rfl⟩, rfl⟩
  all_goals simp only [e]
  exacts [C.a0, C.a1, C.b0, C.b1, C.c0, C.c1]

theorem mem_v (C : Cube V v a b c) (i j k : Fin 2) : v i j k ∈ V := (C.mem _).2 ⟨i, j, k, rfl⟩

theorem inj (C : Cube V v a b c) {i j k i' j' k' : Fin 2} : v i j k = v i' j' k' ↔ i = i' ∧ j = j' ∧ k = k' := by
  refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ => by rw [h1, h2, h3]⟩ <;> by_contra hn
  · have := C.a1 i' i j' k' j k hn
    simp [h] at this
  · have := C.b1 i' j' j k' i k hn
    simp [h] at this
  · have := C.c1 i' j' k' k i j hn
    simp [h] at this

/-- The normals of three faces at a vertex: Going to the opposite face changes the orientation. -/
theorem det_flip (C : Cube V v a b c) {i i' : Fin 2} (h : i ≠ i') {j k : Fin 2} (hd : 0 < det3 (a i) (b j) (c k)) :
    det3 (a i') (b j) (c k) < 0 := by
  have e := congrArg (fun x => ⟪a i', x⟫) (cramer (a i) (b j) (c k) (v i' j k - v i j k))
  simp only [C.b0, C.c0, zero_smul, add_zero, real_inner_smul_right, inner_cross] at e
  have h1 := C.a1 i i' j k j k h.symm
  have h2 := C.a1 i' i j k j k h
  rw [← neg_sub, inner_neg_right] at h2
  have h3 := mul_pos hd (neg_neg_iff_pos.1 h2)
  rw [e, det3_rot] at h3
  exact neg_of_mul_pos_right h3 h1.le

/-- The normals of three faces at a vertex are independent. -/
theorem det_ne (C : Cube V v a b c) (i j k : Fin 2) : det3 (a i) (b j) (c k) ≠ 0 := by
  intro h
  have hn : ∀ i : Fin 2, i + 1 ≠ i := by decide
  have e := cramer (a i) (b j) (c k) (v i j (k + 1) - v i j k)
  rw [h, zero_smul, C.a0, C.b0, zero_smul, zero_smul, zero_add, zero_add] at e
  have h0 : cross (a i) (b j) = 0 := (smul_eq_zero.1 e.symm).resolve_left (C.c1 i j k (k + 1) i j (hn k)).ne
  have h1 := det3_cross_left (a i) (b j) (v (i + 1) j k - v i j k) (v i (j + 1) k - v i j k)
  rw [h0, C.b0, zero_mul, sub_zero] at h1
  have h2 : det3 0 (v (i + 1) j k - v i j k) (v i (j + 1) k - v i j k) = 0 := by simp [det3_expand]
  rw [h2] at h1
  exact (mul_pos_of_neg_of_neg (C.a1 i (i + 1) j k j k (hn i)) (C.b1 i j (j + 1) k i k (hn j))).ne h1

theorem det_flip' (C : Cube V v a b c) {i i' : Fin 2} (h : i ≠ i') {j k : Fin 2} (hd : det3 (a i) (b j) (c k) < 0) :
    0 < det3 (a i') (b j) (c k) := by
  have := C.neg.det_flip h (j := j) (k := k) (by simp only [det3_neg₁, det3_neg₂, det3_neg₃]; linarith)
  simp only [det3_neg₁, det3_neg₂, det3_neg₃] at this
  linarith

/-- The edge between `a i` and `b j`, in the direction in which `c k'` grows. -/
theorem stepC (C : Cube V v a b c) (i j : Fin 2) {k k' : Fin 2} (h : k ≠ k') (hd : 0 < det3 (a i) (b j) (c k')) :
    Step V (a i) (b j) (v i j k) (v i j k') := by
  have hc := C.c1 i j k' k i j h
  rw [← neg_sub, inner_neg_right] at hc
  refine ⟨C.mem_v _ _ _, C.mem_v _ _ _, ⟨(det3 (a i) (b j) (c k'))⁻¹ * ⟪c k', v i j k' - v i j k⟫,
    mul_pos (inv_pos.2 hd) (by linarith), ?_⟩, ?_, ?_, ?_⟩
  · have e := cramer (a i) (b j) (c k') (v i j k' - v i j k)
    rw [C.a0, C.b0, zero_smul, zero_smul, zero_add, zero_add] at e
    rw [mul_smul, ← e, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
  · intro z hz
    obtain ⟨i₁, j₁, k₁, rfl⟩ := (C.mem z).1 hz
    by_cases r : i₁ = i
    · rw [r, C.a0]
    · exact (C.a1 _ _ _ _ _ _ r).le
  · intro z hz
    obtain ⟨i₁, j₁, k₁, rfl⟩ := (C.mem z).1 hz
    by_cases r : j₁ = j
    · rw [r, C.b0]
    · exact (C.b1 _ _ _ _ _ _ r).le
  · intro z hz h1 h2
    obtain ⟨i₁, j₁, k₁, rfl⟩ := (C.mem z).1 hz
    have r1 : i₁ = i := by by_contra r; exact (C.a1 _ _ _ _ _ _ r).ne h1
    have r2 : j₁ = j := by by_contra r; exact (C.b1 _ _ _ _ _ _ r).ne h2
    rw [r1, r2]
    rcases (by omega : k₁ = k ∨ k₁ = k') with r | r <;> simp [r]

theorem stepA (C : Cube V v a b c) (j k : Fin 2) {i i' : Fin 2} (h : i ≠ i') (hd : 0 < det3 (b j) (c k) (a i')) :
    Step V (b j) (c k) (v i j k) (v i' j k) := C.rot.stepC j k h hd

theorem stepB (C : Cube V v a b c) (k i : Fin 2) {j j' : Fin 2} (h : j ≠ j') (hd : 0 < det3 (c k) (a i) (b j')) :
    Step V (c k) (a i) (v i j k) (v i j' k) := C.rot.rot.stepC k i h hd

/-- **One visible face.** If the face `c k` is visible and its four neighbors are hidden, the solid has an inward motion.
Ties are resolved by the tilt `t`. -/
theorem oneFace (C : Cube V v a b c) {i i' j j' : Fin 2} (hi : i ≠ i') (hj : j ≠ j') (k : Fin 2) {u t : ℝ³}
    (hd : 0 < det3 (a i) (b j) (c k)) (h : Lex ⟪c k, u⟫ ⟪c k, t⟫)
    (h1 : Lex (-⟪a i, u⟫) (-⟪a i, t⟫)) (h2 : Lex (-⟪a i', u⟫) (-⟪a i', t⟫))
    (h3 : Lex (-⟪b j, u⟫) (-⟪b j, t⟫)) (h4 : Lex (-⟪b j', u⟫) (-⟪b j', t⟫)) : HasInwardMotion V := by
  classical
  have d2 := C.det_flip hi hd
  have d3 : det3 (a i) (b j') (c k) < 0 := by
    have := C.rot.det_flip (i := j) (i' := j') hj (j := k) (k := i) (by rwa [det3_rot])
    rwa [det3_rot] at this
  have d4 : 0 < det3 (a i') (b j') (c k) := by
    refine lt_of_le_of_ne (le_of_not_gt fun r => ?_) (C.det_ne i' j' k).symm
    have := C.det_flip' hi.symm r
    linarith
  -- a view near `u` without ties
  obtain ⟨w, hw, hw0⟩ := EdgeShadow.exists_generic_view
    {c k, -a i, -a i', -b j, -b j', cross (c k) (a i)} u t
  have lx : ∀ x : ℝ³, Lex (-⟪x, u⟫) (-⟪x, t⟫) → 0 < ⟪-x, u⟫ ∨ ⟪-x, u⟫ = 0 ∧ 0 < ⟪-x, t⟫ := fun x h => by
    rw [inner_neg_left, inner_neg_left]; exact h
  have w0 := hw _ (by simp) h
  have w1 := hw _ (by simp) (lx _ h1)
  have w2 := hw _ (by simp) (lx _ h2)
  have w3 := hw _ (by simp) (lx _ h3)
  have w4 := hw _ (by simp) (lx _ h4)
  have w5 : det3 (c k) (a i) w ≠ 0 := hw0 _ (by simp)
    (cross_ne_zero (z := b j) (by rw [det3_rot, det3_rot]; exact hd.ne'))
  rw [inner_neg_left] at w1 w2 w3 w4
  have hw' : w ≠ 0 := by rintro rfl; simp at w0
  have c1 : 0 < det3 (c k) (a i) (b j) := by rw [det3_rot, det3_rot]; exact hd
  have c2 : 0 < det3 (c k) (b j) (a i') := by
    rw [det3_swap₁₂, det3_rot]; linarith
  have c3 : 0 < det3 (c k) (a i') (b j') := by rw [det3_rot, det3_rot]; exact d4
  have c4 : 0 < det3 (c k) (b j') (a i) := by
    rw [det3_swap₁₂, det3_rot]; linarith
  -- the heights of a quadrilateral have one peak
  have key : ∀ {p0 p1 p2 p3 g01 g12 g23 g30 g02 : ℝ}, 0 < g01 → 0 < g12 → 0 < g23 → 0 < g30 →
      p1 * g02 = p0 * g12 + p2 * g01 → p3 * (-g02) = p2 * g30 + p0 * g23 →
      p0 ≤ 0 → 0 ≤ p1 → p2 ≤ 0 → 0 ≤ p3 → p0 = 0 := by
    intro p0 p1 p2 p3 g01 g12 g23 g30 g02 a1 a2 a3 a4 e1 e2 b0 b1 b2 b3
    by_contra hne
    have hlt : p0 < 0 := lt_of_le_of_ne b0 hne
    rcases le_total 0 g02 with g | g
    · linarith only [e1, mul_nonneg b1 g, mul_pos (neg_pos.2 hlt) a2, mul_nonneg (neg_nonneg.2 b2) a1.le]
    · linarith only [e2, mul_nonneg b3 (neg_nonneg.2 g), mul_pos (neg_pos.2 hlt) a3, mul_nonneg (neg_nonneg.2 b2) a4.le]
  have E1 := threeTerm (c k) (a i) (b j) (a i') w
  have E2 := threeTerm (c k) (a i') (b j') (a i) w
  rw [show det3 (c k) (a i') (a i) = -det3 (c k) (a i) (a i') by simp only [det3_expand]; ring] at E2
  refine hasInwardMotion_of_quad (v := 0) (F₀ := c k) (F₁ := c k) (F₂ := c k) (F₃ := c k) (G₀ := a i) (G₁ := b j)
    (G₂ := a i') (G₃ := b j') (r₀ := v i j' k) (r₁ := v i j k) (r₂ := v i' j k) (r₃ := v i' j' k) hw' ?_
    ⟨C.stepB k i hj.symm c1, Or.inl w0, Or.inl w1⟩ ⟨(C.stepA j k hi.symm ?_).symm, Or.inl w0, Or.inl w3⟩
    ⟨C.stepB k i' hj c3, Or.inl w0, Or.inl w2⟩ ⟨(C.stepA j' k hi ?_).symm, Or.inl w0, Or.inl w4⟩ ?_ ?_
  · simp [C.inj, hi, hj, hj.symm]
  · rw [det3_rot]; exact hd
  · rw [det3_rot]; exact d4
  · intro x1 x2 x3 x4
    exact w5 (key c1 c2 c3 c4 E1 E2 x2 x3 x4 x1)
  · intro x1 x2 x3 x4
    refine w5 (neg_eq_zero.1 (key (p0 := -det3 (c k) (a i) w) (p1 := -det3 (c k) (b j) w)
      (p2 := -det3 (c k) (a i') w) (p3 := -det3 (c k) (b j') w)
      (g02 := det3 (c k) (a i) (a i')) c1 c2 c3 c4 (by linarith) (by linarith)
      ?_ ?_ ?_ ?_)) <;> linarith

/-- **Two neighboring faces.** If there is no inward motion, then at the view `a i × b j` one of the two faces
opposite to `a i` and `b j` is visible and the other one is hidden. -/
theorem pair (C : Cube V v a b c) (hV : ¬ HasInwardMotion V) {i i' j j' : Fin 2} (hi : i ≠ i') (hj : j ≠ j')
    (h1 : det3 (a i) (b j) (a i') ≠ 0) (h2 : det3 (a i) (b j) (b j') ≠ 0) :
    det3 (a i) (b j) (a i') * det3 (a i) (b j) (b j') < 0 := by
  have h0 := C.det_ne
  -- one face `c k`, for a view `s • a i × b j`
  have one : ∀ (s : ℝ) (k : Fin 2), s ≠ 0 → 0 < s * det3 (a i) (b j) (c k) → s * det3 (a i) (b j) (a i') < 0 →
      s * det3 (a i) (b j) (b j') < 0 → False := by
    intro s k hs a1 a2 a3
    obtain ⟨t, t1, t2⟩ := MinimalityExtra.PlaneView.exists_inner_eq h1 (-1) (-1)
    have I : ∀ x, ⟪x, s • cross (a i) (b j)⟫ = s * det3 (a i) (b j) x := fun x => by
      rw [real_inner_smul_right, inner_cross]
    have L0 : Lex ⟪c k, s • cross (a i) (b j)⟫ ⟪c k, t⟫ := Or.inl (by rw [I]; exact a1)
    have L1 : Lex (-⟪a i, s • cross (a i) (b j)⟫) (-⟪a i, t⟫) :=
      Or.inr ⟨by rw [I, det3_self_left]; simp, by rw [t1]; norm_num⟩
    have L2 : Lex (-⟪a i', s • cross (a i) (b j)⟫) (-⟪a i', t⟫) := Or.inl (by rw [I]; linarith)
    have L3 : Lex (-⟪b j, s • cross (a i) (b j)⟫) (-⟪b j, t⟫) :=
      Or.inr ⟨by rw [I, det3_self_right]; simp, by rw [t2]; norm_num⟩
    have L4 : Lex (-⟪b j', s • cross (a i) (b j)⟫) (-⟪b j', t⟫) := Or.inl (by rw [I]; linarith)
    rcases (h0 i j k).lt_or_gt with d | d
    · exact hV (C.oneFace hi.symm hj k (C.det_flip' hi d) L0 L2 L1 L3 L4)
    · exact hV (C.oneFace hi hj k d L0 L1 L2 L3 L4)
  have hk : ∀ s : ℝ, s ≠ 0 → ∃ k, 0 < s * det3 (a i) (b j) (c k) := by
    intro s hs
    by_contra hc
    push Not at hc
    have a0 := lt_of_le_of_ne (hc 0) (mul_ne_zero hs (h0 i j 0))
    have a1 := lt_of_le_of_ne (hc 1) (mul_ne_zero hs (h0 i j 1))
    rcases (h0 i j 0).lt_or_gt with d | d
    · have := C.rot.rot.det_flip' (i := 0) (i' := 1) (by decide) (j := i) (k := j) (by rwa [det3_rot, det3_rot])
      rw [det3_rot, det3_rot] at this
      nlinarith [mul_pos (neg_pos.2 d) this]
    · have := C.rot.rot.det_flip (i := 0) (i' := 1) (by decide) (j := i) (k := j) (by rwa [det3_rot, det3_rot])
      rw [det3_rot, det3_rot] at this
      nlinarith [mul_pos d (neg_pos.2 this)]
  obtain ⟨k, hk1⟩ := hk 1 one_ne_zero
  obtain ⟨k', hk2⟩ := hk (-1) (by norm_num)
  rcases h1.lt_or_gt with x | x <;> rcases h2.lt_or_gt with y | y
  · exact (one 1 k one_ne_zero hk1 (by linarith) (by linarith)).elim
  · exact mul_neg_of_neg_of_pos x y
  · exact mul_neg_of_pos_of_neg x y
  · exact (one (-1) k' (by norm_num) hk2 (by linarith) (by linarith)).elim

/-- Exchange of the names of `b 0` and `b 1`. -/
theorem flipB (C : Cube V v a b c) : Cube V (fun i j k => v i (1 - j) k) a (fun j => b (1 - j)) c :=
  C.rot.flip.rot.rot

theorem flipC (C : Cube V v a b c) : Cube V (fun i j k => v i j (1 - k)) a b (fun k => c (1 - k)) :=
  C.rot.rot.flip.rot

/-- The edge between `b j` and `c k` is parallel to the product of the normals. -/
theorem edge (C : Cube V v a b c) (j k : Fin 2) : ∃ l : ℝ, v 1 j k - v 0 j k = l • cross (b j) (c k) := by
  have h : det3 (b j) (c k) (a 0) ≠ 0 := by rw [det3_rot]; exact C.det_ne 0 j k
  have e := cramer (b j) (c k) (a 0) (v 1 j k - v 0 j k)
  rw [C.b0, C.c0, zero_smul, zero_smul, zero_add, zero_add] at e
  exact ⟨(det3 (b j) (c k) (a 0))⁻¹ * ⟪a 0, v 1 j k - v 0 j k⟫, by
    rw [mul_smul, ← e, smul_smul, inv_mul_cancel₀ h, one_smul]⟩

end Cube

/-- Independent linear forms have independent normals. -/
theorem det3_ne_zero_of_forms {f g h : ℝ³ →ₗ[ℝ] ℝ} {a b c : ℝ³} (hf : ∀ x, f x = ⟪a, x⟫) (hg : ∀ x, g x = ⟪b, x⟫)
    (hh : ∀ x, h x = ⟪c, x⟫) (hli : LinearIndependent ℝ ![f, g, h]) : det3 a b c ≠ 0 := by
  have h3 : LinearIndependent ℝ ![a, b, c] := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro m hm
    refine hli m (LinearMap.ext fun x => ?_)
    have := congrArg (fun y => ⟪y, x⟫) hm
    simpa [Fin.sum_univ_three, inner_add_left, real_inner_smul_left, hf, hg, hh] using this
  have h4 := h3.map' (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap
    (LinearMap.ker_eq_bot.2 (EuclideanSpace.equiv (Fin 3) ℝ).injective)
  have h5 := (Matrix.linearIndependent_row_iff_isUnit
    (A := Matrix.of ((EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap ∘ ![a, b, c]))).1 h4
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h5
  intro h0
  refine h5 ?_
  rw [← h0, det3_expand, Matrix.det_fin_three]
  simp; ring

end Minimality.CubeType
