module

public import MinimalityExtra
public import MinimalityExtra.EdgeShadow
public import MinimalityExtra.PlaneView
public import Minimality.CornerFrame

/-!
# Solids of the type of the cube

A solid of the type of the cube, in general position, is locally Rupert
(`MinimalityExtra.combinatorialCubeIsLocallyRupert`).

The proof only uses the outer normals of the faces. An edge between the faces with the normals `F` and `G` is
parallel to `F × G`, so at the view `u` it rises or falls with the sign of `det (F, G, u)`. A face is visible if its
normal has a positive product with `u`.

1. `hasInwardMotion_of_normalRim`: A cycle of edges, each between a visible and a hidden face, is the rim. If no two
   vertices of the rim that are not neighbors are both peaks (not lower than either neighbor), then there is an inward motion.
   Ties are allowed, for the faces and for the heights.
2. `Cube.oneFace`: If only one face is visible, the solid is locally Rupert.
3. `Cube.pair`: Hence, looking along `F × G` for two neighboring faces, one of the two faces opposite to them is
   visible and the other is hidden. This determines the signs of the determinants of three normals, up to the names and a mirror image:
   With `q₁ … q₆ = a₀, -a₁, b₀, -b₁, c₀, -c₁` all `det (qᵢ, qⱼ, qₖ)`, `i < j < k`, are positive.
4. `Cube.main`: Then there is a view with one hill next to `q₁ × q₄`, `q₂ × q₅` or `q₄ × q₅`.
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
    · nlinarith [mul_nonneg b1 g, mul_pos (neg_pos.2 hlt) a2, mul_nonneg (neg_nonneg.2 b2) a1.le]
    · nlinarith [mul_nonneg b3 (neg_nonneg.2 g), mul_pos (neg_pos.2 hlt) a3, mul_nonneg (neg_nonneg.2 b2) a4.le]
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

end Cube

/-! ### The three views -/

/-- The signs of the normals in normal form: The determinants of three of the vectors, in this order, are positive. -/
structure Pos (q₁ q₂ q₃ q₄ q₅ q₆ : ℝ³) : Prop where
  h123 : 0 < det3 q₁ q₂ q₃
  h124 : 0 < det3 q₁ q₂ q₄
  h125 : 0 < det3 q₁ q₂ q₅
  h126 : 0 < det3 q₁ q₂ q₆
  h134 : 0 < det3 q₁ q₃ q₄
  h135 : 0 < det3 q₁ q₃ q₅
  h136 : 0 < det3 q₁ q₃ q₆
  h145 : 0 < det3 q₁ q₄ q₅
  h146 : 0 < det3 q₁ q₄ q₆
  h156 : 0 < det3 q₁ q₅ q₆
  h234 : 0 < det3 q₂ q₃ q₄
  h235 : 0 < det3 q₂ q₃ q₅
  h236 : 0 < det3 q₂ q₃ q₆
  h245 : 0 < det3 q₂ q₄ q₅
  h246 : 0 < det3 q₂ q₄ q₆
  h256 : 0 < det3 q₂ q₅ q₆
  h345 : 0 < det3 q₃ q₄ q₅
  h346 : 0 < det3 q₃ q₄ q₆
  h356 : 0 < det3 q₃ q₅ q₆
  h456 : 0 < det3 q₄ q₅ q₆

/-- Reorders a determinant of (negated) vectors and closes the goal with the positive one given. -/
local macro "sg " h:term : tactic =>
  `(tactic| (have hh := $h; simp only [det3_expand, PiLp.neg_apply] at hh ⊢; linarith))

/-- Three-term relations up to the order of the vectors. -/
local macro "tt" : tactic => `(tactic| (simp only [det3_expand]; ring))

section views
variable {V : Finset ℝ³} {v : Fin 2 → Fin 2 → Fin 2 → ℝ³} {q₁ q₂ q₃ q₄ q₅ q₆ : ℝ³}

/-- **The view along the edge of `a₀` and `b₁`**, tilted such that exactly `a₁` and `c₀` are visible. If it has two
peaks, then one of them is the lower end of the edge between `a₁` and `c₀`. -/
theorem view₁₄ (C : Cube V v ![q₁, -q₂] ![q₃, -q₄] ![q₅, -q₆]) (p : Pos q₁ q₂ q₃ q₄ q₅ q₆) (hV : ¬ HasInwardMotion V)
    (hs : det3 q₂ q₅ (cross q₁ q₄) ≠ 0) :
    det3 q₄ q₅ (cross q₁ q₄) ≤ 0 ∧ (0 < det3 q₂ q₅ (cross q₁ q₄) → det3 q₄ q₅ (cross q₁ q₄) < 0) := by
  obtain ⟨t, t1, t4⟩ := MinimalityExtra.PlaneView.exists_inner_eq p.h145.ne' (-1) 1
  have hu : cross q₁ q₄ ≠ 0 := cross_ne_zero p.h145.ne'
  have i1 : ⟪q₁, cross q₁ q₄⟫ = 0 := by rw [inner_cross, det3_self_left]
  have i4 : ⟪q₄, cross q₁ q₄⟫ = 0 := by rw [inner_cross, det3_self_right]
  have i2 : ⟪q₂, cross q₁ q₄⟫ < 0 := by rw [inner_cross]; sg p.h124
  have i3 : ⟪q₃, cross q₁ q₄⟫ < 0 := by rw [inner_cross]; sg p.h134
  have i5 : 0 < ⟪q₅, cross q₁ q₄⟫ := by rw [inner_cross]; exact p.h145
  have i6 : 0 < ⟪q₆, cross q₁ q₄⟫ := by rw [inner_cross]; exact p.h146
  have M1 := norm_view q₂ q₄ q₅ (cross q₁ q₄)
  have M2 := norm_view q₂ q₃ q₅ (cross q₁ q₄)
  have O1 : det3 q₂ q₅ (cross q₁ q₄) * det3 q₂ q₃ q₆ = det3 q₂ q₃ (cross q₁ q₄) * det3 q₂ q₅ q₆ +
    det3 q₂ q₆ (cross q₁ q₄) * det3 q₂ q₃ q₅ := threeTerm _ _ _ _ _
  have O2 : det3 q₂ q₄ (cross q₁ q₄) * det3 q₂ q₃ q₆ = det3 q₂ q₃ (cross q₁ q₄) * det3 q₂ q₄ q₆ +
    det3 q₂ q₆ (cross q₁ q₄) * det3 q₂ q₃ q₄ := threeTerm _ _ _ _ _
  have O3 : det3 q₂ q₅ (cross q₁ q₄) * det3 q₁ q₄ q₅ = det3 q₁ q₅ (cross q₁ q₄) * det3 q₂ q₄ q₅ +
    det3 q₄ q₅ (cross q₁ q₄) * det3 q₁ q₂ q₅ := by generalize cross q₁ q₄ = u; tt
  have O4 : det3 q₃ q₅ (cross q₁ q₄) * det3 q₂ q₄ q₅ = det3 q₂ q₅ (cross q₁ q₄) * det3 q₃ q₄ q₅ +
    det3 q₄ q₅ (cross q₁ q₄) * det3 q₂ q₃ q₅ := by generalize cross q₁ q₄ = u; tt
  rw [i4, zero_mul, add_zero] at M1
  rw [show det3 q₅ q₂ (cross q₁ q₄) = -det3 q₂ q₅ (cross q₁ q₄) from det3_swap₁₂ _ _ _] at M2
  have n0 := real_inner_self_pos.2 hu
  have M1' := mul_pos p.h245 n0
  have M2' := mul_pos p.h235 n0
  rw [← M1] at M1'
  rw [← M2] at M2'
  have v2 : Lex ⟪-q₂, cross q₁ q₄⟫ ⟪-q₂, t⟫ := Or.inl (by rw [inner_neg_left]; linarith)
  have v5 : Lex ⟪q₅, cross q₁ q₄⟫ ⟪q₅, t⟫ := Or.inl i5
  have w3 : Lex (-⟪q₃, cross q₁ q₄⟫) (-⟪q₃, t⟫) := Or.inl (by linarith)
  have w6 : Lex (-⟪-q₆, cross q₁ q₄⟫) (-⟪-q₆, t⟫) := Or.inl (by rw [inner_neg_left]; linarith)
  have w1 : Lex (-⟪q₁, cross q₁ q₄⟫) (-⟪q₁, t⟫) := Or.inr ⟨by rw [i1, neg_zero], by rw [t1]; norm_num⟩
  have w4 : Lex (-⟪-q₄, cross q₁ q₄⟫) (-⟪-q₄, t⟫) :=
    Or.inr ⟨by rw [inner_neg_left, i4]; simp, by rw [inner_neg_left, t4]; norm_num⟩
  have H := hasInwardMotion_of_hexagon (r₀ := v 0 0 0) (r₁ := v 1 0 0) (r₂ := v 1 0 1) (r₃ := v 1 1 1)
    (r₄ := v 1 1 0) (r₅ := v 0 1 0) (d₀ := -det3 q₃ q₅ (cross q₁ q₄)) (d₁ := -det3 q₂ q₃ (cross q₁ q₄))
    (d₂ := det3 q₂ q₆ (cross q₁ q₄)) (d₃ := det3 q₂ q₄ (cross q₁ q₄)) (d₄ := det3 q₄ q₅ (cross q₁ q₄))
    (d₅ := -det3 q₁ q₅ (cross q₁ q₄)) hu (by simp [C.inj])
    ⟨(C.stepA 0 0 (i := 1) (i' := 0) (by decide) (by show 0 < det3 q₃ q₅ q₁; sg p.h135)).symm, v5, w3⟩
    ⟨C.stepC 1 0 (k := 0) (k' := 1) (by decide) (by show 0 < det3 (-q₂) q₃ (-q₆); sg p.h236), v2, w3⟩
    ⟨(C.stepB 1 1 (j := 1) (j' := 0) (by decide) (by show 0 < det3 (-q₆) (-q₂) q₃; sg p.h236)).symm, v2, w6⟩
    ⟨C.stepC 1 1 (k := 1) (k' := 0) (by decide) (by show 0 < det3 (-q₂) (-q₄) q₅; sg p.h245), v2, w4⟩
    ⟨(C.stepA 1 0 (i := 0) (i' := 1) (by decide) (by show 0 < det3 (-q₄) q₅ (-q₂); sg p.h245)).symm, v5, w4⟩
    ⟨C.stepB 0 0 (j := 1) (j' := 0) (by decide) (by show 0 < det3 q₅ q₁ q₃; sg p.h135), v5, w1⟩
    (det3_swap₁₂ _ _ _) (det3_neg₁ _ _ _) (det3_neg_neg _ _ _) (det3_neg_neg _ _ _)
    (det3_neg_swap _ _ _) (det3_swap₁₂ _ _ _)
  clear v2 v5 w1 w3 w4 w6 M1 M2
  generalize cross q₁ q₄ = u at *
  obtain ⟨p123, p124, p125, p126, p134, p135, p136, p145, p146, p156, p234, p235, p236, p245, p246, p256, p345,
    p346, p356, p456⟩ := p
  -- the bad cases
  have bad : (0 < det3 q₂ q₅ u → det3 q₃ q₅ u ≤ 0 → 0 ≤ det3 q₂ q₃ u → False) →
      (det3 q₂ q₅ u < 0 → 0 ≤ det3 q₂ q₄ u → det3 q₄ q₅ u ≤ 0 → False) → False := by
    intro b1 b2
    apply hV
    apply H <;> intro x1 x2 x3 x4 <;> rcases hs.lt_or_gt with s | s
    -- 02
    · linarith [mul_nonneg i5.le x3, mul_nonneg (neg_nonneg.2 i2.le) (neg_nonneg.2 x2), mul_pos_of_neg_of_neg i3 s]
    · exact not_npn O1 p236 p256 p235 (by linarith) s.le x4 (Or.inr (Or.inl s))
    -- 03
    · have : 0 < det3 q₂ q₃ u := by
        by_contra h
        push Not at h
        linarith [mul_nonneg i5.le (neg_nonneg.2 h), mul_nonneg (neg_nonneg.2 i2.le) (neg_nonneg.2 x2),
          mul_pos_of_neg_of_neg i3 s]
      exact not_pnp O2 p236 p246 p234 this.le x4 x3 (Or.inl this)
    · have : det3 q₄ q₅ u ≤ 0 := by
        by_contra h
        push Not at h
        linarith [mul_nonneg i5.le (neg_nonneg.2 x4), mul_pos (neg_pos.2 i2) h]
      exact not_npn O3 p145 p245 p125 (by linarith) s.le this (Or.inr (Or.inl s))
    -- 04
    · exact b2 s x3 x4
    · exact not_npn O3 p145 p245 p125 (by linarith) s.le x4 (Or.inr (Or.inl s))
    -- 13
    · exact not_pnp O1 p236 p256 p235 (by linarith) s.le x3 (Or.inr (Or.inl s))
    · exact b1 s (by linarith) (by linarith)
    -- 14
    · exact b2 s x3 x4
    · exact b1 s (by linarith) (by linarith)
    -- 15
    · exact not_pnp O3 p145 p245 p125 (by linarith) s.le x3 (Or.inr (Or.inl s))
    · exact b1 s (by linarith) (by linarith)
    -- 24
    · exact b2 s x3 x4
    · exact not_npn O1 p236 p256 p235 (by linarith) s.le x2 (Or.inr (Or.inl s))
    -- 25
    · exact not_pnp O3 p145 p245 p125 (by linarith) s.le x3 (Or.inr (Or.inl s))
    · exact not_npn O1 p236 p256 p235 (by linarith) s.le x2 (Or.inr (Or.inl s))
    -- 35
    · exact not_pnp O3 p145 p245 p125 (by linarith) s.le x3 (Or.inr (Or.inl s))
    · linarith [mul_nonneg i5.le (neg_nonneg.2 x2), mul_nonneg (neg_nonneg.2 i2.le) x3]
  clear H
  have pos : 0 < det3 q₂ q₅ u → det3 q₄ q₅ u < 0 := by
    intro s
    by_contra h
    push Not at h
    refine bad (fun _ x1 x2 => ?_) (fun s' => absurd s' s.not_gt)
    exact not_pnp O4 p245 p345 p235 s.le x1 h (Or.inl s)
  refine ⟨?_, pos⟩
  rcases hs.lt_or_gt with s | s
  · by_contra h
    push Not at h
    exact bad (fun s' => absurd s' s.not_gt) (fun _ _ x2 => absurd h x2.not_gt)
  · exact (pos s).le

/-- **The view along the edge of `a₁` and `c₀`**, tilted such that exactly `a₀` and `b₁` are visible. If it has two
peaks, then one of them is the lower end of the edge between `a₀` and `b₁`. -/
theorem view₂₅ (C : Cube V v ![q₁, -q₂] ![q₃, -q₄] ![q₅, -q₆]) (p : Pos q₁ q₂ q₃ q₄ q₅ q₆) (hV : ¬ HasInwardMotion V)
    (hs : det3 q₁ q₄ (cross q₂ q₅) ≠ 0) :
    0 ≤ det3 q₄ q₅ (cross q₂ q₅) ∧ (0 < det3 q₁ q₄ (cross q₂ q₅) → 0 < det3 q₄ q₅ (cross q₂ q₅)) := by
  obtain ⟨t, t2, t5⟩ := MinimalityExtra.PlaneView.exists_inner_eq p.h256.ne' 1 (-1)
  have hu : cross q₂ q₅ ≠ 0 := cross_ne_zero p.h256.ne'
  have i2 : ⟪q₂, cross q₂ q₅⟫ = 0 := by rw [inner_cross, det3_self_left]
  have i5 : ⟪q₅, cross q₂ q₅⟫ = 0 := by rw [inner_cross, det3_self_right]
  have i1 : 0 < ⟪q₁, cross q₂ q₅⟫ := by rw [inner_cross]; sg p.h125
  have i3 : ⟪q₃, cross q₂ q₅⟫ < 0 := by rw [inner_cross]; sg p.h235
  have i4 : ⟪q₄, cross q₂ q₅⟫ < 0 := by rw [inner_cross]; sg p.h245
  have i6 : 0 < ⟪q₆, cross q₂ q₅⟫ := by rw [inner_cross]; exact p.h256
  have M1 := norm_view q₁ q₄ q₅ (cross q₂ q₅)
  have M2 := norm_view q₁ q₄ q₆ (cross q₂ q₅)
  have O1 : det3 q₁ q₄ (cross q₂ q₅) * det3 q₁ q₃ q₆ = det3 q₁ q₃ (cross q₂ q₅) * det3 q₁ q₄ q₆ +
    det3 q₁ q₆ (cross q₂ q₅) * det3 q₁ q₃ q₄ := threeTerm _ _ _ _ _
  have O2 : det3 q₁ q₅ (cross q₂ q₅) * det3 q₁ q₃ q₆ = det3 q₁ q₃ (cross q₂ q₅) * det3 q₁ q₅ q₆ +
    det3 q₁ q₆ (cross q₂ q₅) * det3 q₁ q₃ q₅ := threeTerm _ _ _ _ _
  have O3 : -det3 q₁ q₄ (cross q₂ q₅) * det3 q₂ q₄ q₅ = det3 q₄ q₅ (cross q₂ q₅) * det3 q₁ q₂ q₄ +
    -det3 q₂ q₄ (cross q₂ q₅) * det3 q₁ q₄ q₅ := by generalize cross q₂ q₅ = u; tt
  have O4 : det3 q₄ q₆ (cross q₂ q₅) * det3 q₂ q₄ q₅ = det3 q₄ q₅ (cross q₂ q₅) * det3 q₂ q₄ q₆ +
    -det3 q₂ q₄ (cross q₂ q₅) * det3 q₄ q₅ q₆ := by generalize cross q₂ q₅ = u; tt
  have O5 : det3 q₄ q₆ (cross q₂ q₅) * det3 q₁ q₄ q₅ = det3 q₄ q₅ (cross q₂ q₅) * det3 q₁ q₄ q₆ +
    -det3 q₁ q₄ (cross q₂ q₅) * det3 q₄ q₅ q₆ := by generalize cross q₂ q₅ = u; tt
  rw [i5, zero_mul, zero_add, show det3 q₅ q₁ (cross q₂ q₅) = -det3 q₁ q₅ (cross q₂ q₅) from det3_swap₁₂ _ _ _] at M1
  rw [show det3 q₆ q₁ (cross q₂ q₅) = -det3 q₁ q₆ (cross q₂ q₅) from det3_swap₁₂ _ _ _] at M2
  have n0 := real_inner_self_pos.2 hu
  have M1' := mul_pos p.h145 n0
  have M2' := mul_pos p.h146 n0
  rw [← M1] at M1'
  rw [← M2] at M2'
  have v1 : Lex ⟪q₁, cross q₂ q₅⟫ ⟪q₁, t⟫ := Or.inl i1
  have v4 : Lex ⟪-q₄, cross q₂ q₅⟫ ⟪-q₄, t⟫ := Or.inl (by rw [inner_neg_left]; linarith)
  have w3 : Lex (-⟪q₃, cross q₂ q₅⟫) (-⟪q₃, t⟫) := Or.inl (by linarith)
  have w6 : Lex (-⟪-q₆, cross q₂ q₅⟫) (-⟪-q₆, t⟫) := Or.inl (by rw [inner_neg_left]; linarith)
  have w5 : Lex (-⟪q₅, cross q₂ q₅⟫) (-⟪q₅, t⟫) := Or.inr ⟨by rw [i5, neg_zero], by rw [t5]; norm_num⟩
  have w2 : Lex (-⟪-q₂, cross q₂ q₅⟫) (-⟪-q₂, t⟫) :=
    Or.inr ⟨by rw [inner_neg_left, i2]; simp, by rw [inner_neg_left, t2]; norm_num⟩
  have H := hasInwardMotion_of_hexagon (r₀ := v 0 0 0) (r₁ := v 0 1 0) (r₂ := v 1 1 0) (r₃ := v 1 1 1)
    (r₄ := v 0 1 1) (r₅ := v 0 0 1) (d₀ := det3 q₁ q₅ (cross q₂ q₅)) (d₁ := -det3 q₄ q₅ (cross q₂ q₅))
    (d₂ := -det3 q₂ q₄ (cross q₂ q₅)) (d₃ := det3 q₄ q₆ (cross q₂ q₅)) (d₄ := -det3 q₁ q₆ (cross q₂ q₅))
    (d₅ := det3 q₁ q₃ (cross q₂ q₅)) hu (by simp [C.inj])
    ⟨(C.stepB 0 0 (j := 1) (j' := 0) (by decide) (by show 0 < det3 q₅ q₁ q₃; sg p.h135)).symm, v1, w5⟩
    ⟨C.stepA 1 0 (i := 0) (i' := 1) (by decide) (by show 0 < det3 (-q₄) q₅ (-q₂); sg p.h245), v4, w5⟩
    ⟨(C.stepC 1 1 (k := 1) (k' := 0) (by decide) (by show 0 < det3 (-q₂) (-q₄) q₅; sg p.h245)).symm, v4, w2⟩
    ⟨C.stepA 1 1 (i := 1) (i' := 0) (by decide) (by show 0 < det3 (-q₄) (-q₆) q₁; sg p.h146), v4, w6⟩
    ⟨(C.stepB 1 0 (j := 0) (j' := 1) (by decide) (by show 0 < det3 (-q₆) q₁ (-q₄); sg p.h146)).symm, v1, w6⟩
    ⟨C.stepC 0 0 (k := 1) (k' := 0) (by decide) (by show 0 < det3 q₁ q₃ q₅; sg p.h135), v1, w3⟩
    rfl (det3_neg₁ _ _ _) ((det3_neg_neg _ _ _).trans (det3_swap₁₂ _ _ _)) (det3_neg_neg _ _ _) (det3_neg₂ _ _ _) rfl
  clear v1 v4 w2 w3 w5 w6 M1 M2
  generalize cross q₂ q₅ = u at *
  obtain ⟨p123, p124, p125, p126, p134, p135, p136, p145, p146, p156, p234, p235, p236, p245, p246, p256, p345,
    p346, p356, p456⟩ := p
  -- `M1'` says that one of the first two edges rises toward their common end
  have m1 : det3 q₁ q₅ u ≤ 0 → 0 < det3 q₄ q₅ u := by
    intro h
    by_contra h'
    push Not at h'
    linarith [mul_nonneg i1.le (neg_nonneg.2 h'), mul_nonneg_of_nonpos_of_nonpos i4.le h]
  have m2 : det3 q₄ q₅ u ≤ 0 → 0 < det3 q₁ q₅ u := by
    intro h
    by_contra h'
    push Not at h'
    exact absurd (m1 h') h.not_gt
  have bad : (0 < det3 q₁ q₄ u → 0 ≤ det3 q₄ q₆ u → 0 ≤ det3 q₁ q₆ u → False) →
      (det3 q₁ q₄ u < 0 → 0 ≤ det3 q₁ q₅ u → 0 ≤ det3 q₄ q₅ u → False) → False := by
    intro b1 b2
    apply hV
    apply H <;> intro x1 x2 x3 x4 <;> rcases hs.lt_or_gt with s | s
    -- 02
    · linarith [m1 x2]
    · linarith [m1 x2]
    -- 03
    · exact not_pnp O4 p245 p246 p456 (m1 x2).le x4 x3 (Or.inl (m1 x2))
    · exact not_pnp O4 p245 p246 p456 (m1 x2).le x4 x3 (Or.inl (m1 x2))
    -- 04
    · exact not_pnp O1 p136 p146 p134 x1 s.le (by linarith) (Or.inr (Or.inl s))
    · exact b1 s x3 (by linarith)
    -- 13
    · exact b2 s x1 (by linarith)
    · exact not_pnp O3 p245 p124 p145 (by linarith) (by linarith) x3 (Or.inr (Or.inl (by linarith)))
    -- 14
    · exact b2 s x1 (by linarith)
    · exact b1 s x3 (by linarith)
    -- 15
    · exact b2 s x1 (by linarith)
    · exact not_npn O1 p136 p146 p134 x4 s.le (by linarith) (Or.inr (Or.inl s))
    -- 24
    · exact not_npn O3 p245 p124 p145 (by linarith) (by linarith) x2 (Or.inr (Or.inl (by linarith)))
    · exact b1 s x3 (by linarith)
    -- 25
    · have := m2 (by linarith)
      exact not_npn O2 p136 p156 p135 x4 this.le (by linarith) (Or.inr (Or.inl this))
    · exact not_npn O1 p136 p146 p134 x4 s.le (by linarith) (Or.inr (Or.inl s))
    -- 35
    · linarith [mul_pos i6 (neg_pos.2 s), mul_nonneg i1.le (neg_nonneg.2 x2), mul_nonneg (neg_nonneg.2 i4.le) x3]
    · exact not_npn O1 p136 p146 p134 x4 s.le (by linarith) (Or.inr (Or.inl s))
  clear H
  have pos : 0 < det3 q₁ q₄ u → 0 < det3 q₄ q₅ u := by
    intro s
    by_contra h
    push Not at h
    refine bad (fun _ x1 x2 => ?_) (fun s' => absurd s' s.not_gt)
    exact not_npn O5 p145 p146 p456 h x1 (by linarith) (Or.inr (Or.inr (by linarith)))
  refine ⟨?_, pos⟩
  rcases hs.lt_or_gt with s | s
  · by_contra h
    push Not at h
    exact bad (fun s' => absurd s' s.not_gt) (fun _ _ x2 => absurd h x2.not_gt)
  · exact (pos s).le

/-- **The view along the edge of `b₁` and `c₀`**, tilted such that exactly `a₀`, `b₀` and `c₀` are visible. Three
consecutive edges of the rim rise. If the view has two peaks, the other three fall, rise and fall, and this is impossible. -/
theorem view₄₅ (C : Cube V v ![q₁, -q₂] ![q₃, -q₄] ![q₅, -q₆]) (p : Pos q₁ q₂ q₃ q₄ q₅ q₆)
    (h1 : det3 q₁ q₄ (cross q₄ q₅) < 0) (h2 : 0 < det3 q₂ q₅ (cross q₄ q₅)) : HasInwardMotion V := by
  obtain ⟨t, t4, t5⟩ := MinimalityExtra.PlaneView.exists_inner_eq p.h456.ne' 1 1
  have hu : cross q₄ q₅ ≠ 0 := cross_ne_zero p.h456.ne'
  have i4 : ⟪q₄, cross q₄ q₅⟫ = 0 := by rw [inner_cross, det3_self_left]
  have i5 : ⟪q₅, cross q₄ q₅⟫ = 0 := by rw [inner_cross, det3_self_right]
  have i1 : 0 < ⟪q₁, cross q₄ q₅⟫ := by rw [inner_cross]; sg p.h145
  have i2 : 0 < ⟪q₂, cross q₄ q₅⟫ := by rw [inner_cross]; sg p.h245
  have i3 : 0 < ⟪q₃, cross q₄ q₅⟫ := by rw [inner_cross]; sg p.h345
  have i6 : 0 < ⟪q₆, cross q₄ q₅⟫ := by rw [inner_cross]; exact p.h456
  have h3 : 0 < det3 q₄ q₅ (cross q₄ q₅) := by rw [det3_cross]; exact real_inner_self_pos.2 hu
  have O1 : det3 q₃ q₆ (cross q₄ q₅) * det3 q₁ q₄ q₆ = det3 q₁ q₆ (cross q₄ q₅) * det3 q₃ q₄ q₆ +
    det3 q₄ q₆ (cross q₄ q₅) * det3 q₁ q₃ q₆ := by generalize cross q₄ q₅ = u; tt
  have O2 : det3 q₄ q₆ (cross q₄ q₅) * det3 q₁ q₄ q₅ = det3 q₄ q₅ (cross q₄ q₅) * det3 q₁ q₄ q₆ +
    -det3 q₁ q₄ (cross q₄ q₅) * det3 q₄ q₅ q₆ := by generalize cross q₄ q₅ = u; tt
  have v1 : Lex ⟪q₁, cross q₄ q₅⟫ ⟪q₁, t⟫ := Or.inl i1
  have v3 : Lex ⟪q₃, cross q₄ q₅⟫ ⟪q₃, t⟫ := Or.inl i3
  have v5 : Lex ⟪q₅, cross q₄ q₅⟫ ⟪q₅, t⟫ := Or.inr ⟨i5, by rw [t5]; norm_num⟩
  have w2 : Lex (-⟪-q₂, cross q₄ q₅⟫) (-⟪-q₂, t⟫) := Or.inl (by rw [inner_neg_left]; linarith)
  have w6 : Lex (-⟪-q₆, cross q₄ q₅⟫) (-⟪-q₆, t⟫) := Or.inl (by rw [inner_neg_left]; linarith)
  have w4 : Lex (-⟪-q₄, cross q₄ q₅⟫) (-⟪-q₄, t⟫) :=
    Or.inr ⟨by rw [inner_neg_left, i4]; simp, by rw [inner_neg_left, t4]; norm_num⟩
  refine hasInwardMotion_of_hexagon (r₀ := v 0 1 0) (r₁ := v 0 1 1) (r₂ := v 0 0 1) (r₃ := v 1 0 1)
    (r₄ := v 1 0 0) (r₅ := v 1 1 0) (d₀ := -det3 q₁ q₄ (cross q₄ q₅)) (d₁ := -det3 q₁ q₆ (cross q₄ q₅))
    (d₂ := -det3 q₃ q₆ (cross q₄ q₅)) (d₃ := det3 q₂ q₃ (cross q₄ q₅)) (d₄ := det3 q₂ q₅ (cross q₄ q₅))
    (d₅ := det3 q₄ q₅ (cross q₄ q₅)) hu (by simp [C.inj])
    ⟨C.stepC 0 1 (k := 0) (k' := 1) (by decide) (by show 0 < det3 q₁ (-q₄) (-q₆); sg p.h146), v1, w4⟩
    ⟨(C.stepB 1 0 (j := 0) (j' := 1) (by decide) (by show 0 < det3 (-q₆) q₁ (-q₄); sg p.h146)).symm, v1, w6⟩
    ⟨C.stepA 0 1 (i := 0) (i' := 1) (by decide) (by show 0 < det3 q₃ (-q₆) (-q₂); sg p.h236), v3, w6⟩
    ⟨(C.stepC 1 0 (k := 0) (k' := 1) (by decide) (by show 0 < det3 (-q₂) q₃ (-q₆); sg p.h236)).symm, v3, w2⟩
    ⟨C.stepB 0 1 (j := 0) (j' := 1) (by decide) (by show 0 < det3 q₅ (-q₂) (-q₄); sg p.h245), v5, w2⟩
    ⟨(C.stepA 1 0 (i := 0) (i' := 1) (by decide) (by show 0 < det3 (-q₄) q₅ (-q₂); sg p.h245)).symm, v5, w4⟩
    (det3_neg₂ _ _ _) (det3_neg₂ _ _ _) (det3_neg₂ _ _ _) (det3_neg_swap _ _ _) (det3_neg_swap _ _ _)
    (det3_neg_swap _ _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro x1 x2 x3 x4
  · linarith
  · linarith
  · linarith
  · have : det3 q₄ q₆ (cross q₄ q₅) ≤ 0 := by
      by_contra h
      push Not at h
      exact not_pnp O1 p.h146 p.h346 p.h136 (by linarith) (by linarith) h.le (Or.inr (Or.inr h))
    exact not_pnp O2 p.h145 p.h146 p.h456 h3.le this (by linarith) (Or.inl h3)
  all_goals linarith

/-- The theorem for normals in normal form. Only three products of edge directions must not be zero. -/
theorem of_pos (C : Cube V v ![q₁, -q₂] ![q₃, -q₄] ![q₅, -q₆]) (p : Pos q₁ q₂ q₃ q₄ q₅ q₆)
    (h1 : det3 q₂ q₅ (cross q₁ q₄) ≠ 0) (h2 : det3 q₄ q₅ (cross q₁ q₄) ≠ 0) (h3 : det3 q₄ q₅ (cross q₂ q₅) ≠ 0) :
    HasInwardMotion V := by
  by_contra hV
  have a1 := lt_of_le_of_ne (view₁₄ C p hV h1).1 h2
  have a2 := lt_of_le_of_ne (view₂₅ C p hV (by rwa [det3_cross_comm])).1 h3.symm
  rw [det3_cross_comm] at a1 a2
  exact hV (view₄₅ C p a1 a2)

end views

/-! ### General position and the names of the faces -/

/-- The normals of two opposite faces and a third face are independent, and edges of different families are not
perpendicular. -/
structure General (a b c : Fin 2 → ℝ³) : Prop where
  ab : ∀ s, det3 (a 0) (a 1) (b s) ≠ 0
  ac : ∀ s, det3 (a 0) (a 1) (c s) ≠ 0
  ba : ∀ s, det3 (b 0) (b 1) (a s) ≠ 0
  bc : ∀ s, det3 (b 0) (b 1) (c s) ≠ 0
  ca : ∀ s, det3 (c 0) (c 1) (a s) ≠ 0
  cb : ∀ s, det3 (c 0) (c 1) (b s) ≠ 0
  pab : ∀ j k i' k', det3 (b j) (c k) (cross (c k') (a i')) ≠ 0
  pac : ∀ j k i' j', det3 (b j) (c k) (cross (a i') (b j')) ≠ 0
  pbc : ∀ k i i' j', det3 (c k) (a i) (cross (a i') (b j')) ≠ 0

section
variable {V : Finset ℝ³} {v : Fin 2 → Fin 2 → Fin 2 → ℝ³} {a b c : Fin 2 → ℝ³}

theorem General.rot (g : General a b c) : General b c a :=
  ⟨g.bc, g.ba, g.cb, g.ca, g.ab, g.ac, fun j k i' k' => g.pbc j k k' i',
    fun j k i' j' => by rw [det3_cross_comm]; exact g.pab i' j' k j,
    fun k i i' j' => by rw [det3_cross_comm]; exact g.pac i' j' k i⟩

theorem General.flip (g : General a b c) : General (fun i => a (1 - i)) b c :=
  ⟨fun s => by show det3 (a 1) (a 0) (b s) ≠ 0; rw [det3_swap₁₂]; exact neg_ne_zero.2 (g.ab s),
    fun s => by show det3 (a 1) (a 0) (c s) ≠ 0; rw [det3_swap₁₂]; exact neg_ne_zero.2 (g.ac s),
    fun _ => g.ba _, g.bc, fun _ => g.ca _, g.cb, fun _ _ _ _ => g.pab _ _ _ _, fun _ _ _ _ => g.pac _ _ _ _,
    fun _ _ _ _ => g.pbc _ _ _ _⟩

theorem cross_neg_neg (x y : ℝ³) : cross (-x) (-y) = cross x y := by
  ext i; fin_cases i <;> simp [cross]

theorem General.neg (g : General a b c) : General (fun i => -a i) (fun i => -b i) (fun i => -c i) := by
  constructor <;> intros <;> simp only [det3_neg₁, det3_neg₂, det3_neg₃, neg_neg, cross_neg_neg, neg_ne_zero]
  exacts [g.ab _, g.ac _, g.ba _, g.bc _, g.ca _, g.cb _, g.pab _ _ _ _, g.pac _ _ _ _, g.pbc _ _ _ _]

/-- The four determinants of two opposite normals `a` and one `b`, or one `a` and two opposite `b`. One sign determines the others. -/
theorem signs (C : Cube V v a b c) (g : General a b c) (hV : ¬ HasInwardMotion V) :
    det3 (a 0) (a 1) (b 0) * det3 (a 0) (a 1) (b 1) < 0 ∧ 0 < det3 (a 0) (a 1) (b 0) * det3 (b 0) (b 1) (a 0) ∧
      det3 (a 0) (a 1) (b 0) * det3 (b 0) (b 1) (a 1) < 0 := by
  have e1 : ∀ i j, det3 (a i) (b j) (a (1 - i)) ≠ 0 := by
    intro i j
    fin_cases i
    · show det3 (a 0) (b j) (a 1) ≠ 0
      rw [← det3_rot, det3_swap₁₂]
      have := g.ab j
      rw [← det3_rot] at this
      intro h; apply this
      simp only [det3_expand] at h ⊢; linarith
    · show det3 (a 1) (b j) (a 0) ≠ 0
      rw [det3_rot]; exact g.ab j
  have e2 : ∀ i j, det3 (a i) (b j) (b (1 - j)) ≠ 0 := by
    intro i j
    have := g.ba i
    fin_cases j
    · show det3 (a i) (b 0) (b 1) ≠ 0
      rwa [← det3_rot]
    · show det3 (a i) (b 1) (b 0) ≠ 0
      intro h; apply this
      simp only [det3_expand] at h ⊢; linarith
  have h00 := C.pair hV (i := 0) (i' := 1) (j := 0) (j' := 1) (by decide) (by decide) (e1 0 0) (e2 0 0)
  have h01 := C.pair hV (i := 0) (i' := 1) (j := 1) (j' := 0) (by decide) (by decide) (e1 0 1) (e2 0 1)
  have h10 := C.pair hV (i := 1) (i' := 0) (j := 0) (j' := 1) (by decide) (by decide) (e1 1 0) (e2 1 0)
  have r1 : det3 (a 0) (b 0) (a 1) = -det3 (a 0) (a 1) (b 0) := by tt
  have r2 : det3 (a 0) (b 0) (b 1) = det3 (b 0) (b 1) (a 0) := by tt
  have r3 : det3 (a 0) (b 1) (a 1) = -det3 (a 0) (a 1) (b 1) := by tt
  have r4 : det3 (a 0) (b 1) (b 0) = -det3 (b 0) (b 1) (a 0) := by tt
  have r5 : det3 (a 1) (b 0) (a 0) = det3 (a 0) (a 1) (b 0) := by tt
  have r6 : det3 (a 1) (b 0) (b 1) = det3 (b 0) (b 1) (a 1) := by tt
  rw [r1, r2] at h00
  rw [r3, r4] at h01
  rw [r5, r6] at h10
  generalize det3 (a 0) (a 1) (b 0) = x at *
  generalize det3 (a 0) (a 1) (b 1) = y at *
  generalize det3 (b 0) (b 1) (a 0) = z at *
  generalize det3 (b 0) (b 1) (a 1) = w at *
  refine ⟨?_, by linarith, h10⟩
  have h : 0 < (x * y) * (-(z * z)) := by nlinarith [mul_pos (by linarith : 0 < x * z) (by linarith : 0 < -(y * z))]
  exact neg_of_mul_pos_left h (by nlinarith [mul_self_nonneg z])

/-- Exchange of the names of `b 0` and `b 1`. -/
theorem Cube.flipB (C : Cube V v a b c) : Cube V (fun i j k => v i (1 - j) k) a (fun j => b (1 - j)) c :=
  C.rot.flip.rot.rot

theorem Cube.flipC (C : Cube V v a b c) : Cube V (fun i j k => v i j (1 - k)) a b (fun k => c (1 - k)) :=
  C.rot.rot.flip.rot

theorem General.flipB (g : General a b c) : General a (fun j => b (1 - j)) c := g.rot.flip.rot.rot

theorem General.flipC (g : General a b c) : General a b (fun k => c (1 - k)) := g.rot.rot.flip.rot

/-- The signs of all determinants for normals named suitably. -/
theorem of_neg (C : Cube V v a b c) (g : General a b c) (hd : 0 < det3 (a 0) (b 0) (c 0))
    (hx : det3 (a 0) (a 1) (b 0) < 0) (hy : det3 (a 0) (a 1) (c 0) < 0) (hz : det3 (b 0) (b 1) (c 0) < 0) :
    HasInwardMotion V := by
  by_contra hV
  obtain ⟨x1, x2, x3⟩ := signs C g hV
  obtain ⟨z1, z2, z3⟩ := signs C.rot g.rot hV
  obtain ⟨y1, y2, y3⟩ := signs C.rot.rot g.rot.rot hV
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have ab1 := pos_of_mul_neg_right x1 hx.le
  have ba0 := neg_of_mul_pos_right x2 hx.le
  have ba1 := pos_of_mul_neg_right x3 hx.le
  have bc1 := pos_of_mul_neg_right z1 hz.le
  have cb0 := neg_of_mul_pos_right z2 hz.le
  have cb1 := pos_of_mul_neg_right z3 hz.le
  have ca0 := neg_of_mul_pos_left y2 hy.le
  have ca1 := pos_of_mul_neg_right y1 ca0.le
  have ac1 := pos_of_mul_neg_right y3 ca0.le
  have d100 := C.det_flip h01 hd
  have d010 := C.rot.det_flip h01 (by rwa [det3_rot] : 0 < det3 (b 0) (c 0) (a 0))
  have d001 := C.rot.rot.det_flip h01 (by rwa [det3_rot, det3_rot] : 0 < det3 (c 0) (a 0) (b 0))
  have d110 := C.rot.det_flip' h01 (by rwa [det3_rot] : det3 (b 0) (c 0) (a 1) < 0)
  have d101 := C.rot.rot.det_flip' h01 (by rwa [det3_rot, det3_rot] : det3 (c 0) (a 1) (b 0) < 0)
  have d011 := C.rot.rot.det_flip' h01 (by rwa [det3_rot] : det3 (c 0) (a 0) (b 1) < 0)
  have d111 := C.rot.rot.det_flip h01 (by rwa [det3_rot] : 0 < det3 (c 0) (a 1) (b 1))
  have C' : Cube V v ![a 0, -(-a 1)] ![b 0, -(-b 1)] ![c 0, -(-c 1)] := by
    have e : ∀ n : Fin 2 → ℝ³, ![n 0, -(-n 1)] = n := fun n => by ext i : 1; fin_cases i <;> simp
    rw [e, e, e]; exact C
  have p : Pos (a 0) (-a 1) (b 0) (-b 1) (c 0) (-c 1) :=
    ⟨by sg hx, by sg ab1, by sg hy, by sg ac1, by sg ba0, hd, by sg d001, by sg d010, by sg d011, by sg ca0,
      by sg ba1, by sg d100, by sg d101, by sg d110, by sg d111, by sg ca1, by sg hz, by sg bc1, by sg cb0, by sg cb1⟩
  have n1 : ∀ x y : ℝ³, cross x (-y) = -cross x y := fun x y => by ext i; fin_cases i <;> simp [cross] <;> ring
  have n2 : ∀ x y : ℝ³, cross (-x) y = -cross x y := fun x y => by ext i; fin_cases i <;> simp [cross] <;> ring
  refine hV (of_pos C' p ?_ ?_ ?_) <;>
    simp only [n1, n2, det3_neg₁, det3_neg₃, neg_neg]
  · rw [det3_swap₁₂]; exact neg_ne_zero.2 (g.pbc _ _ _ _)
  · exact g.pac _ _ _ _
  · have := g.pab 1 0 1 0
    intro h; apply this
    rw [show cross (c 0) (a 1) = -cross (a 1) (c 0) by ext i; fin_cases i <;> simp [cross] <;> ring, det3_neg₃, h, neg_zero]

/-- The orientation of `a 0`, `b 0`, `c 0` does not matter, since all opposite faces can be exchanged. -/
theorem of_neg' (C : Cube V v a b c) (g : General a b c)
    (hx : det3 (a 0) (a 1) (b 0) < 0) (hy : det3 (a 0) (a 1) (c 0) < 0) (hz : det3 (b 0) (b 1) (c 0) < 0) :
    HasInwardMotion V := by
  rcases (C.det_ne 0 0 0).lt_or_gt with hd | hd
  · by_contra hV
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have ab1 := pos_of_mul_neg_right (signs C g hV).1 hx.le
    have bc1 := pos_of_mul_neg_right (signs C.rot g.rot hV).1 hz.le
    obtain ⟨y1, y2, y3⟩ := signs C.rot.rot g.rot.rot hV
    have ac1 := pos_of_mul_neg_right y3 (neg_of_mul_pos_left y2 hy.le).le
    have d100 := C.det_flip' h01 hd
    have d110 := C.rot.det_flip h01 (by rwa [det3_rot] : 0 < det3 (b 0) (c 0) (a 1))
    have d111 := C.rot.rot.det_flip' h01 (by rwa [det3_rot] : det3 (c 0) (a 1) (b 1) < 0)
    refine hV (of_neg C.flip.flipB.flipC g.flip.flipB.flipC ?_ ?_ ?_ ?_)
    · show 0 < det3 (a 1) (b 1) (c 1); rwa [det3_rot, det3_rot] at d111
    · show det3 (a 1) (a 0) (b 1) < 0; rw [det3_swap₁₂]; linarith
    · show det3 (a 1) (a 0) (c 1) < 0; rw [det3_swap₁₂]; linarith
    · show det3 (b 1) (b 0) (c 1) < 0; rw [det3_swap₁₂]; linarith
  · exact of_neg C g hd hx hy hz

/-- One of the two mirror images. -/
theorem of_prod_neg (C : Cube V v a b c) (g : General a b c)
    (h : det3 (a 0) (a 1) (b 0) * det3 (a 0) (a 1) (c 0) * det3 (b 0) (b 1) (c 0) < 0) : HasInwardMotion V := by
  by_contra hV
  have x1 := (signs C g hV).1
  have z1 := (signs C.rot g.rot hV).1
  obtain ⟨y1, y2, y3⟩ := signs C.rot.rot g.rot.rot hV
  rcases (g.ab 0).lt_or_gt with hx | hx <;> rcases (g.ac 0).lt_or_gt with hy | hy <;>
    rcases (g.bc 0).lt_or_gt with hz | hz
  · exact hV (of_neg' C g hx hy hz)
  · exact absurd h (mul_pos (mul_pos_of_neg_of_neg hx hy) hz).not_gt
  · exact absurd h (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hx hy) hz).not_gt
  · have ac1 := neg_of_mul_neg_right y3 (pos_of_mul_pos_left y2 hy.le).le
    exact hV (of_neg' C.flipC g.flipC hx ac1 (neg_of_mul_neg_right z1 hz.le))
  · exact absurd h (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hx hy) hz).not_gt
  · refine hV (of_neg' C.flipB g.flipB (neg_of_mul_neg_right x1 hx.le) hy ?_)
    show det3 (b 1) (b 0) (c 0) < 0; rw [det3_swap₁₂]; linarith
  · refine hV (of_neg' C.flip g.flip ?_ ?_ hz)
    · show det3 (a 1) (a 0) (b 0) < 0; rw [det3_swap₁₂]; linarith
    · show det3 (a 1) (a 0) (c 0) < 0; rw [det3_swap₁₂]; linarith
  · exact absurd h (mul_pos (mul_pos hx hy) hz).not_gt

/-- A combinatorial cube whose normals are in general position is locally Rupert. -/
theorem Cube.isLocallyRupert (C : Cube V v a b c) (g : General a b c) : IsLocallyRupert V := by
  rcases (mul_ne_zero (mul_ne_zero (g.ab 0) (g.ac 0)) (g.bc 0)).lt_or_gt with h | h
  · exact (of_prod_neg C g h).isLocallyRupert
  · refine _root_.Minimality.Frame.isLocallyRupert_neg V (of_prod_neg C.neg g.neg ?_).isLocallyRupert
    simp only [det3_neg₁, det3_neg₂, det3_neg₃]
    linarith

/-- The edge between `b j` and `c k` is parallel to the product of the normals. -/
theorem Cube.edge (C : Cube V v a b c) (j k : Fin 2) : ∃ l : ℝ, v 1 j k - v 0 j k = l • cross (b j) (c k) := by
  have h : det3 (b j) (c k) (a 0) ≠ 0 := by rw [det3_rot]; exact C.det_ne 0 j k
  have e := cramer (b j) (c k) (a 0) (v 1 j k - v 0 j k)
  rw [C.b0, C.c0, zero_smul, zero_smul, zero_add, zero_add] at e
  exact ⟨(det3 (b j) (c k) (a 0))⁻¹ * ⟪a 0, v 1 j k - v 0 j k⟫, by
    rw [mul_smul, ← e, smul_smul, inv_mul_cancel₀ h, one_smul]⟩

end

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

theorem _root_.MinimalityExtra.combinatorialCubeIsLocallyRupert :
    MinimalityExtra.CombinatorialCubeIsLocallyRupert := by
  intro v a b c h ab ac ba bc ca cb pab pac pbc
  have nrm : ∀ f : ℝ³ →ᵃ[ℝ] ℝ, ∃ N : ℝ³, (∀ y z, f y - f z = ⟪N, y - z⟫) ∧ ∀ x, f.linear x = ⟪N, x⟫ := by
    intro f
    obtain ⟨N, hN⟩ := exists_normal_of_affine f
    refine ⟨N, hN, fun x => ?_⟩
    have h1 := hN x 0
    have h2 := f.linear_apply_vsub x 0
    simp only [vsub_eq_sub, sub_zero] at h1 h2
    rw [h2, h1]
  choose A A1 A2 using fun s => nrm (a s)
  choose B B1 B2 using fun s => nrm (b s)
  choose D D1 D2 using fun s => nrm (c s)
  have C : Cube (univ.image fun e : Fin 2 × Fin 2 × Fin 2 => v e.1 e.2.1 e.2.2) v A B D := by
    refine ⟨fun x => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [eq_comm]
    · intro i j k j' k'
      rw [← A1, (h i j' k' i).1 rfl, (h i j k i).1 rfl, sub_zero]
    · intro i i' j k j' k' hi
      rw [← A1, (h i j k i).1 rfl, sub_zero]; exact (h i' j' k' i).2.1 hi
    · intro i j k i' k'
      rw [← B1, (h i' j k' j).2.2.1 rfl, (h i j k j).2.2.1 rfl, sub_zero]
    · intro i j j' k i' k' hj
      rw [← B1, (h i j k j).2.2.1 rfl, sub_zero]; exact (h i' j' k' j).2.2.2.1 hj
    · intro i j k i' j'
      rw [← D1, (h i' j' k k).2.2.2.2.1 rfl, (h i j k k).2.2.2.2.1 rfl, sub_zero]
    · intro i j k k' i' j' hk
      rw [← D1, (h i j k k).2.2.2.2.1 rfl, sub_zero]; exact (h i' j' k' k).2.2.2.2.2 hk
  have perp : ∀ {x y p q : ℝ³}, (∃ l : ℝ, x = l • p) → (∃ l : ℝ, y = l • q) → ⟪x, y⟫ ≠ 0 → ⟪p, q⟫ ≠ 0 := by
    rintro x y p q ⟨l, rfl⟩ ⟨m, rfl⟩ h1 h2
    exact h1 (by rw [real_inner_smul_left, real_inner_smul_right, h2]; ring)
  exact C.isLocallyRupert
    ⟨fun s => det3_ne_zero_of_forms (A2 0) (A2 1) (B2 s) (ab s), fun s => det3_ne_zero_of_forms (A2 0) (A2 1) (D2 s) (ac s),
      fun s => det3_ne_zero_of_forms (B2 0) (B2 1) (A2 s) (ba s), fun s => det3_ne_zero_of_forms (B2 0) (B2 1) (D2 s) (bc s),
      fun s => det3_ne_zero_of_forms (D2 0) (D2 1) (A2 s) (ca s), fun s => det3_ne_zero_of_forms (D2 0) (D2 1) (B2 s) (cb s),
      fun j k i' k' => perp (C.edge j k) (C.rot.edge k' i') (pab j k i' k'),
      fun j k i' j' => perp (C.edge j k) (C.rot.rot.edge i' j') (pac j k i' j'),
      fun k i i' j' => perp (C.rot.edge k i) (C.rot.rot.edge i' j') (pbc i k i' j')⟩

end Minimality.CubeType
