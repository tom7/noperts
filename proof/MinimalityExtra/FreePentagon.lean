module

public import MinimalityExtra.LexView
public import MinimalityExtra.CubeBasic

/-!
# A free view whose shadow is a pentagon

- `hasInwardMotion_of_outline`: a rigid motion that moves every corner of the shadow strictly between its two sides. The other points are strictly inside the shadow, so they need no condition.
- `hasInwardMotion_of_pentagon`: a shadow with the corners `T`, `B`, `F`, `D`, `L`. The solid can have any number of points.
- `hasInwardMotion_of_pentagon_next`: the same for a view next to a given view.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality.FreePentagon

open CubeType
open MinimalityExtra.LexView (LexPos3)

/-- **An explicit motion of the outline.** The closed path `r` is the outline in the direction `u`, in counterclockwise order. If the velocity `ω × r i + τ` of each corner points strictly to the left of both sides at the corner,
then the motion is strictly inward. -/
theorem hasInwardMotion_of_outline (V : Finset ℝ³) {u : ℝ³} (hu : u ≠ 0) {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → ℝ³) (hr : ∀ i, r i ∈ V)
    (hinj : Function.Injective r) (ho : ∀ i, ∀ x ∈ V, x ≠ r i → x ≠ r (i + 1) → 0 < det3 (r (i + 1) - r i) (x - r i) u) (ω τ : ℝ³)
    (h1 : ∀ i, 0 < det3 (r (i + 1) - r i) (cross ω (r i) + τ) u) (h2 : ∀ i, 0 < det3 (r (i + 1) - r i) (cross ω (r (i + 1)) + τ) u) :
    HasInwardMotion V := by
  classical
  obtain ⟨R, hR, ρ, hρ, hRw⟩ := exists_rotation_to_ez_pos u hu
  set P : ℝ³ → ℝ² := fun y => proj_xy (R.toEuclideanLin y) with hP
  set S := proj_xy '' convexHull ℝ ((V.image R.toEuclideanLin : Finset ℝ³) : Set ℝ³) with hS
  have hSc : Convex ℝ S := by
    rw [hS, show (proj_xy : ℝ³ → ℝ²) = projL from rfl]
    exact (convex_convexHull ℝ _).linear_image projL
  have hmem : ∀ y ∈ V, P y ∈ S := fun y hy => ⟨R.toEuclideanLin y, subset_convexHull ℝ _ (by simp; exact ⟨y, hy, rfl⟩), rfl⟩
  have hpos : ∀ {a b : ℝ³}, 0 < det3 a b u → 0 < cross2 (P a) (P b) := fun h => cross2_proj_rot_pos hR hρ hRw h
  have hsub : ∀ a b : ℝ³, P a - P b = P (a - b) := fun a b => proj_rot_sub R a b
  have hpoly : IsCcwPolygon fun i => P (r i) := ⟨hk, fun i j hi hj => by
    simp only [hsub]; exact hpos (ho i (r j) (hr j) (fun h => hi (hinj h)) fun h => hj (hinj h))⟩
  have hin : interior (convexHull ℝ (Set.range fun i => P (r i))) ⊆ interior S := by
    refine interior_mono (convexHull_min ?_ hSc)
    rintro _ ⟨i, rfl⟩; exact hmem _ (hr i)
  refine hasInwardMotion_of_firstOrderInward_image V R hR (R.toEuclideanLin ω) (R.toEuclideanLin τ) ?_
  intro x' hx'
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
  have hvel : screenVel (R.toEuclideanLin ω) (R.toEuclideanLin τ) (R.toEuclideanLin x) = P (cross ω x + τ) := by
    simp only [screenVel, crossMatrix_apply, hP, map_add, cross_toEuclideanLin hR]
  rw [hvel]
  by_cases hxr : ∃ i, x = r i
  · obtain ⟨i, rfl⟩ := hxr
    set d := P (cross ω (r i) + τ) with hd
    have ev : ∀ j : ZMod k, ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < cross2 (P (r (j + 1)) - P (r j)) (P (r i) + δ • d - P (r j)) := by
      intro j
      have e : ∀ δ : ℝ, cross2 (P (r (j + 1)) - P (r j)) (P (r i) + δ • d - P (r j)) =
          cross2 (P (r (j + 1)) - P (r j)) (P (r i) - P (r j)) + δ * cross2 (P (r (j + 1)) - P (r j)) d := by
        intro δ; simp [cross2]; ring
      simp only [e]
      refine eventually_pos_affine ?_
      by_cases h : i = j
      · subst h
        exact .inr ⟨by simp [cross2], by rw [hsub]; exact hpos (h1 i)⟩
      by_cases h' : i = j + 1
      · subst h'
        exact .inr ⟨by simp [cross2]; ring, by rw [hsub]; exact hpos (h2 j)⟩
      · exact .inl (by rw [hsub, hsub]; exact hpos (ho j (r i) hx (fun h1 => h (hinj h1)) fun h1 => h' (hinj h1)))
    obtain ⟨δ, hδ, hall⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and (eventually_all.2 ev)).exists
    exact ⟨δ, hδ, hin (hpoly.mem_interior_of_left hall)⟩
  · push Not at hxr
    refine isInwardAt_of_mem_interior (hin (hpoly.mem_interior_of_left fun i => ?_)) _
    have h := hpos (ho i x hx (hxr i) (hxr _))
    rw [← hsub, ← hsub] at h; exact h

/-- A polynomial of degree two is positive for small positive numbers. -/
theorem eventually_quad {A B C : ℝ} (h : LexPos3 A B C) : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < A + e * B + e ^ 2 * C := by
  have hc : ∀ p : ℝ → ℝ, Continuous p → 0 < p 0 → ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e := fun p hp h0 =>
    (hp.continuousAt.eventually (lt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have h0 : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · exact hc _ (by fun_prop) (by simpa using h)
  · filter_upwards [hc (fun e => B + e * C) (by fun_prop) (by simpa using h), h0] with e h1 h2
    have := mul_pos h2 h1; linarith only [this]
  · filter_upwards [h0] with e h2
    have := mul_pos (pow_pos h2 2) h; linarith

/-- The inner product of the shadows of `x` and `y`, times `‖u‖ ^ 2`. -/
noncomputable def shadowInner (u x y : ℝ³) : ℝ := ⟪x, y⟫ * ⟪u, u⟫ - ⟪x, u⟫ * ⟪y, u⟫

/-- The velocity of `x` in the motion that is the sum of a slow turn of the screen, a tilt in the direction of `b`, and a translation. The tip `T` has the velocity `s b + y l`. -/
theorem velocity (u b l e x T : ℝ³) (n s y : ℝ) :
    det3 e (cross (n • u - cross u b) x + (s • b + y • l - cross (n • u - cross u b) T)) u =
      n * shadowInner u e (x - T) + (s - ⟪x - T, u⟫) * det3 e b u + y * det3 e l u := by
  simp only [shadowInner, det3_expand, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem shadowInner_sub (u x y z : ℝ³) : shadowInner u (x - y) z = shadowInner u x z - shadowInner u y z := by
  simp only [shadowInner, inner_sub_left]; ring

theorem shadowInner_self {u x y : ℝ³} (h : det3 x y u ≠ 0) : 0 < shadowInner u x x := by
  have h0 : cross u x ≠ 0 := cross_ne_zero (z := y) (by rw [← det3_rot, ← det3_rot] at h; intro h'; apply h; simp only [det3_expand] at h' ⊢; linarith)
  refine (real_inner_self_pos.2 h0).trans_eq ?_
  simp only [shadowInner, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- On the screen, `d` is a combination of `b` and `l`. -/
theorem shadowInner_combo (u b d l : ℝ³) :
    det3 b l u * shadowInner u d l = det3 d l u * shadowInner u b l + det3 b d u * shadowInner u l l := by
  simp only [shadowInner, det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- **A free view whose shadow is a pentagon.** In the direction `u` the shadow of the solid has the corners `T`, `B`, `F`, `D`, `L`, in counterclockwise order, and all other points are strictly inside.
The corners `F`, `D`, `L` have increasing distances from the line `T B`. The corner `L` is higher than `T`, and `B`, `F`, `D` are higher than `L`. The angle at `T` between `B` and `L` is at least 90 degrees.
Then there is a strictly inward motion.

Why: Tilt the solid so that points move to the left, along `B T`, in proportion to their height. Add a translation to the right that stops `L`. Then `B`, `F`, `D` move to the left and `T` moves to the right. Now turn the screen slowly about `T`,
and correct the translation, so that `L` moves along `T L`. The shadows of `B` and `L` form an obtuse angle at `T`, also if the angle in space is 90 degrees, so `L` moves to the inner side of `D L`. The turn lifts `B` from the side `T B`.
A much smaller translation moves `T` and `L` away from the remaining sides. -/
theorem hasInwardMotion_of_pentagon {V : Finset ℝ³} {u T B F D L : ℝ³} (mT : T ∈ V) (mB : B ∈ V) (mF : F ∈ V) (mD : D ∈ V) (mL : L ∈ V)
    (o₀ : ∀ x ∈ V, x ≠ T → x ≠ B → 0 < det3 (B - T) (x - T) u) (o₁ : ∀ x ∈ V, x ≠ B → x ≠ F → 0 < det3 (F - B) (x - B) u)
    (o₂ : ∀ x ∈ V, x ≠ F → x ≠ D → 0 < det3 (D - F) (x - F) u) (o₃ : ∀ x ∈ V, x ≠ D → x ≠ L → 0 < det3 (L - D) (x - D) u)
    (o₄ : ∀ x ∈ V, x ≠ L → x ≠ T → 0 < det3 (T - L) (x - L) u)
    (y₀ : 0 < det3 (B - T) (F - T) u) (y₁ : det3 (B - T) (F - T) u < det3 (B - T) (D - T) u) (y₂ : det3 (B - T) (D - T) u < det3 (B - T) (L - T) u)
    (z₀ : ⟪T, u⟫ < ⟪L, u⟫) (z₁ : ⟪L, u⟫ < ⟪B, u⟫) (z₂ : ⟪L, u⟫ < ⟪F, u⟫) (z₃ : ⟪L, u⟫ < ⟪D, u⟫) (hBL : ⟪B - T, L - T⟫ ≤ 0) :
    HasInwardMotion V := by
  have hu : u ≠ 0 := by rintro rfl; simp at z₀
  have s0 : ∀ x y : ℝ³, det3 x 0 y = 0 := fun x y => by simp only [det3_expand, PiLp.zero_apply]; ring
  have s1 : ∀ x y : ℝ³, det3 0 x y = 0 := fun x y => by simp only [det3_expand, PiLp.zero_apply]; ring
  have bb : ∀ x y : ℝ³, det3 x x y = 0 := fun x y => by simp only [det3_expand]; ring
  have nBT : B ≠ T := fun h => by rw [h, sub_self, s1] at y₀; exact lt_irrefl _ y₀
  have nFT : F ≠ T := fun h => by rw [h, sub_self, s0] at y₀; exact lt_irrefl _ y₀
  have nFB : F ≠ B := fun h => by rw [h, bb] at y₀; exact lt_irrefl _ y₀
  have nDT : D ≠ T := fun h => by rw [h, sub_self, s0] at y₁; linarith
  have nDB : D ≠ B := fun h => by rw [h, bb] at y₁; linarith
  have nDF : D ≠ F := fun h => by rw [h] at y₁; exact lt_irrefl _ y₁
  have nLT : L ≠ T := fun h => by rw [h, sub_self, s0] at y₂; linarith
  have nLB : L ≠ B := fun h => by rw [h, bb] at y₂; linarith
  have nLF : L ≠ F := fun h => by rw [h] at y₂; linarith
  have nLD : L ≠ D := fun h => by rw [h] at y₂; exact lt_irrefl _ y₂
  have y₃ := o₄ D mD nLD.symm nDT
  obtain ⟨b, hb⟩ : ∃ b, b = B - T := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = F - T := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = D - T := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = L - T := ⟨_, rfl⟩
  rw [← hb, ← hf] at y₀ y₁
  rw [← hd] at y₁
  rw [← hb, ← hd, ← hl] at y₂
  rw [← hb, ← hl] at hBL
  have hδ : 0 < det3 b l u := by linarith
  have y₃' : 0 < det3 d l u := by
    refine y₃.trans_eq ?_
    rw [show T - L = -l by rw [hl]; abel, show D - L = d - l by rw [hd, hl]; abel]
    simp only [det3_expand, PiLp.neg_apply, PiLp.sub_apply]; ring
  have w : ∀ x, ⟪x - T, u⟫ = ⟪x, u⟫ - ⟪T, u⟫ := fun x => inner_sub_left _ _ _
  have wb : ⟪b, u⟫ = ⟪B, u⟫ - ⟪T, u⟫ := by rw [hb, w]
  have wf : ⟪f, u⟫ = ⟪F, u⟫ - ⟪T, u⟫ := by rw [hf, w]
  have wd : ⟪d, u⟫ = ⟪D, u⟫ - ⟪T, u⟫ := by rw [hd, w]
  have wl : ⟪l, u⟫ = ⟪L, u⟫ - ⟪T, u⟫ := by rw [hl, w]
  -- the angle on the screen is obtuse
  have hC : shadowInner u b l < 0 := by
    have h1 := mul_pos (show 0 < ⟪b, u⟫ by linarith) (show 0 < ⟪l, u⟫ by linarith)
    have h2 := mul_nonneg (neg_nonneg.2 hBL) (real_inner_self_nonneg (x := u))
    unfold shadowInner; linarith
  have hE := shadowInner_self (u := u) (x := l) (y := b) (by rw [det3_swap₁₂]; exact neg_ne_zero.2 hδ.ne')
  have hA := shadowInner_self (u := u) (x := b) (y := l) hδ.ne'
  obtain ⟨κ, hκ⟩ : ∃ κ, κ * det3 b l u = shadowInner u l l := ⟨_, div_mul_cancel₀ _ hδ.ne'⟩
  have hL : 0 < shadowInner u (l - d) l - κ * (det3 b l u - det3 b d u) := by
    have h1 := shadowInner_combo u b d l
    have h2 := mul_pos y₃' (neg_pos.2 hC)
    refine pos_of_mul_pos_right (a := det3 b l u) ?_ hδ.le
    rw [shadowInner_sub]
    have : det3 b l u * (shadowInner u l l - shadowInner u d l - κ * (det3 b l u - det3 b d u)) = det3 d l u * -shadowInner u b l := by
      linear_combination -h1 - (det3 b l u - det3 b d u) * hκ
    rw [this]; exact h2
  -- the velocities for a small number `e`
  have vel : ∀ g x : ℝ³, LexPos3 ((⟪l, u⟫ - ⟪x - T, u⟫) * det3 g b u) (shadowInner u g (x - T) + κ * det3 g b u) (det3 g b u + det3 g l u) →
      ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < det3 g (cross (e • u - cross u b) x + ((⟪l, u⟫ + e * κ + e ^ 2) • b + e ^ 2 • l - cross (e • u - cross u b) T)) u := by
    intro g x h
    refine (eventually_quad h).mono fun e he => he.trans_eq ?_
    rw [velocity]; ring
  have b0 : det3 b b u = 0 := by simp only [det3_expand]; ring
  have l0 : det3 l l u = 0 := by simp only [det3_expand]; ring
  have sb : ∀ x y : ℝ³, det3 (x - y) b u = det3 b y u - det3 b x u := fun x y => by simp only [det3_expand, PiLp.sub_apply]; ring
  have n0 : ∀ x : ℝ³, shadowInner u x 0 = 0 := fun x => by simp [shadowInner]
  have r0 : ∀ x : ℝ³, (⟪x - x, u⟫ : ℝ) = 0 := fun x => by simp
  have eF : F - B = f - b := by rw [hf, hb]; abel
  have eD : D - F = d - f := by rw [hf, hd]; abel
  have eL : L - D = l - d := by rw [hl, hd]; abel
  have eT : T - L = -l := by rw [hl]; abel
  have nl : ∀ y : ℝ³, det3 (-l) y u = det3 y l u := fun y => by simp only [det3_expand, PiLp.neg_apply]; ring
  have v0 := vel b T (.inr ⟨by rw [b0, mul_zero], .inr ⟨by rw [b0, sub_self, n0]; ring, by rw [b0]; linarith⟩⟩)
  have v1 := vel b B (.inr ⟨by rw [b0, mul_zero], .inl (by rw [b0, ← hb]; linarith)⟩)
  have v2 := vel (f - b) B (.inl (by rw [sb, b0, ← hb]; nlinarith only [z₁, y₀, wb, wl]))
  have v3 := vel (f - b) F (.inl (by rw [sb, b0, ← hf]; nlinarith only [z₂, y₀, wf, wl]))
  have v4 := vel (d - f) F (.inl (by rw [sb, ← hf]; nlinarith only [z₂, y₁, wf, wl]))
  have v5 := vel (d - f) D (.inl (by rw [sb, ← hd]; nlinarith only [z₃, y₁, wd, wl]))
  have v6 := vel (l - d) D (.inl (by rw [sb, ← hd]; nlinarith only [z₃, y₂, wd, wl]))
  have v7 := vel (l - d) L (.inr ⟨by rw [← hl, sub_self, zero_mul], .inl (by rw [sb, ← hl]; linarith)⟩)
  have v8 := vel (-l) L (.inr ⟨by rw [← hl, sub_self, zero_mul], .inr ⟨by
    rw [nl, ← hl, hκ]; simp only [shadowInner, inner_neg_left]; ring, by rw [nl, nl, l0]; linarith⟩⟩)
  have v9 := vel (-l) T (.inl (by rw [nl, r0, sub_zero]; exact mul_pos (by linarith) hδ))
  obtain ⟨e, ⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, ⟨⟨⟨a5, a6⟩, a7⟩, a8⟩, a9⟩ :=
    ((((v0.and v1).and v2).and v3).and v4).and ((((v5.and v6).and v7).and v8).and v9) |>.exists
  have c5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  refine hasInwardMotion_of_outline V hu (k := 5) (by norm_num) ![T, B, F, D, L] ?_ ?_ ?_ (e • u - cross u b)
    ((⟪l, u⟫ + e * κ + e ^ 2) • b + e ^ 2 • l - cross (e • u - cross u b) T) ?_ ?_
  · intro i; rcases c5 i with rfl | rfl | rfl | rfl | rfl
    exacts [mT, mB, mF, mD, mL]
  · intro i j h
    rcases c5 i with rfl | rfl | rfl | rfl | rfl <;> rcases c5 j with rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | exact absurd h (by first | exact nBT | exact nFT | exact nFB | exact nDT | exact nDB | exact nDF | exact nLT | exact nLB | exact nLF | exact nLD
                               | exact nBT.symm | exact nFT.symm | exact nFB.symm | exact nDT.symm | exact nDB.symm | exact nDF.symm | exact nLT.symm
                               | exact nLB.symm | exact nLF.symm | exact nLD.symm)
  · intro i; rcases c5 i with rfl | rfl | rfl | rfl | rfl
    exacts [o₀, o₁, o₂, o₃, o₄]
  · intro i; rcases c5 i with rfl | rfl | rfl | rfl | rfl
    · show 0 < det3 (B - T) _ u
      rw [← hb]; exact a0
    · rw [← eF] at a2; exact a2
    · rw [← eD] at a4; exact a4
    · rw [← eL] at a6; exact a6
    · rw [← eT] at a8; exact a8
  · intro i; rcases c5 i with rfl | rfl | rfl | rfl | rfl
    · show 0 < det3 (B - T) _ u
      rw [← hb]; exact a1
    · rw [← eF] at a3; exact a3
    · rw [← eD] at a5; exact a5
    · rw [← eL] at a7; exact a7
    · rw [← eT] at a9; exact a9

/-- **A free pentagon next to a given view.** The conditions of `hasInwardMotion_of_pentagon` for the direction `u + e v + e² w`, for small positive `e`. -/
theorem hasInwardMotion_of_pentagon_next {V : Finset ℝ³} {u v w T B F D L : ℝ³} (mT : T ∈ V) (mB : B ∈ V) (mF : F ∈ V) (mD : D ∈ V) (mL : L ∈ V)
    (o₀ : ∀ x ∈ V, x ≠ T → x ≠ B → LexPos3 (det3 (B - T) (x - T) u) (det3 (B - T) (x - T) v) (det3 (B - T) (x - T) w))
    (o₁ : ∀ x ∈ V, x ≠ B → x ≠ F → LexPos3 (det3 (F - B) (x - B) u) (det3 (F - B) (x - B) v) (det3 (F - B) (x - B) w))
    (o₂ : ∀ x ∈ V, x ≠ F → x ≠ D → LexPos3 (det3 (D - F) (x - F) u) (det3 (D - F) (x - F) v) (det3 (D - F) (x - F) w))
    (o₃ : ∀ x ∈ V, x ≠ D → x ≠ L → LexPos3 (det3 (L - D) (x - D) u) (det3 (L - D) (x - D) v) (det3 (L - D) (x - D) w))
    (o₄ : ∀ x ∈ V, x ≠ L → x ≠ T → LexPos3 (det3 (T - L) (x - L) u) (det3 (T - L) (x - L) v) (det3 (T - L) (x - L) w))
    (y₀ : 0 < det3 (B - T) (F - T) u) (y₁ : det3 (B - T) (F - T) u < det3 (B - T) (D - T) u) (y₂ : det3 (B - T) (D - T) u < det3 (B - T) (L - T) u)
    (z₀ : LexPos3 ⟪L - T, u⟫ ⟪L - T, v⟫ ⟪L - T, w⟫) (z₁ : ⟪L, u⟫ < ⟪B, u⟫) (z₂ : ⟪L, u⟫ < ⟪F, u⟫) (z₃ : ⟪L, u⟫ < ⟪D, u⟫) (hBL : ⟪B - T, L - T⟫ ≤ 0) :
    HasInwardMotion V := by
  have d3 : ∀ (x y : ℝ³) (e : ℝ), det3 x y (u + e • v + e ^ 2 • w) = det3 x y u + e * det3 x y v + e ^ 2 * det3 x y w := fun x y e => by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have i3 : ∀ (x : ℝ³) (e : ℝ), ⟪x, u + e • v + e ^ 2 • w⟫ = ⟪x, u⟫ + e * ⟪x, v⟫ + e ^ 2 * ⟪x, w⟫ := fun x e => by
    simp only [inner_add_right, real_inner_smul_right]
  have side : ∀ P Q : ℝ³, (∀ x ∈ V, x ≠ P → x ≠ Q → LexPos3 (det3 (Q - P) (x - P) u) (det3 (Q - P) (x - P) v) (det3 (Q - P) (x - P) w)) →
      ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ x ∈ V, x ≠ P → x ≠ Q → 0 < det3 (Q - P) (x - P) (u + e • v + e ^ 2 • w) := by
    intro P Q h
    refine (Filter.eventually_all_finset V).2 fun x hx => ?_
    by_cases h1 : x = P
    · exact .of_forall fun _ h2 => absurd h1 h2
    by_cases h2 : x = Q
    · exact .of_forall fun _ _ h3 => absurd h2 h3
    exact (eventually_quad (h x hx h1 h2)).mono fun e he _ _ => by rw [d3]; exact he
  have hgt : ∀ x y : ℝ³, ⟪x, u⟫ < ⟪y, u⟫ → ∀ᶠ e in 𝓝[>] (0 : ℝ), ⟪x, u + e • v + e ^ 2 • w⟫ < ⟪y, u + e • v + e ^ 2 • w⟫ := by
    intro x y h
    refine (eventually_quad (A := ⟪y, u⟫ - ⟪x, u⟫) (B := ⟪y, v⟫ - ⟪x, v⟫) (C := ⟪y, w⟫ - ⟪x, w⟫) (.inl (sub_pos.2 h))).mono fun e he => ?_
    rw [i3, i3]; linarith
  have dgt : ∀ x y : ℝ³, det3 (B - T) x u < det3 (B - T) y u → ∀ᶠ e in 𝓝[>] (0 : ℝ), det3 (B - T) x (u + e • v + e ^ 2 • w) < det3 (B - T) y (u + e • v + e ^ 2 • w) := by
    intro x y h
    refine (eventually_quad (A := det3 (B - T) y u - det3 (B - T) x u) (B := det3 (B - T) y v - det3 (B - T) x v) (C := det3 (B - T) y w - det3 (B - T) x w)
      (.inl (sub_pos.2 h))).mono fun e he => ?_
    rw [d3, d3]; linarith
  have g0 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ⟪T, u + e • v + e ^ 2 • w⟫ < ⟪L, u + e • v + e ^ 2 • w⟫ := (eventually_quad z₀).mono fun e he => by
    rw [← sub_pos, ← inner_sub_left, i3]; exact he
  obtain ⟨e, ⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, ⟨⟨a5, a6⟩, a7⟩, ⟨⟨a8, a9⟩, a10⟩, a11⟩ :=
    (((((side _ _ o₀).and (side _ _ o₁)).and (side _ _ o₂)).and (side _ _ o₃)).and (side _ _ o₄)).and
      ((((eventually_quad (.inl y₀ : LexPos3 _ (det3 (B - T) (F - T) v) (det3 (B - T) (F - T) w))).and (dgt _ _ y₁)).and (dgt _ _ y₂)).and
        (((g0.and (hgt _ _ z₁)).and (hgt _ _ z₂)).and (hgt _ _ z₃))) |>.exists
  exact hasInwardMotion_of_pentagon mT mB mF mD mL a0 a1 a2 a3 a4 (by rw [d3]; exact a5) a6 a7 a8 a9 a10 a11 hBL

end Minimality.FreePentagon

end
