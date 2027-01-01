module

public import MinimalityExtra.ContactSlide
public import MinimalityExtra.CyclicTriangle
public import MinimalityExtra.CappedOctahedron.Statements3

/-!
# A pentagon next to a copy of the solid

Proofs of `ContactsOnASideAndAtACornerIsRupert` and `RightAngledTipWithAPentagonIsRupert`.

- `turn`: a rotation times a number, without square roots. So the products of two rows stay equal in the two copies.
- `isRupert_of_motion`: a passage with any contacts, if there are velocities of the two copies that remove all contacts to first order.
- `exists_turn`, `exists_motion`: the turn about a side of the outline, or about the line through two contacts, and the translation.
- `rate_side`, `rate_start`, `rate_end`: the three contacts move to the inside.
- `rightAngledTipWithAPentagonIsRupert`: the pictures of `ContactSlide.isRupert_of_slide_pentagon` for a right-angled tip.
- `farExample`, `unevenExample`, `screens_isRupert`: examples.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.PentagonNextToACopy

open SlideCore (area)
open ContactSlide (mem_interior_of_path area_left area_right pic)
open MinimalityExtra.SkewAxes (picture picture_apply)
open TipPiercing (pts image_pts)

/-! ## A turn without square roots -/

/-- A rotation about the axis `e`, times the number `1 + ⟪e, e⟫`. -/
noncomputable def turn (e v : ℝ³) : ℝ³ := (1 - ⟪e, e⟫) • v + (2 : ℝ) • cross e v + (2 * ⟪e, v⟫) • e

theorem inner_turn (e v w : ℝ³) : ⟪turn e v, turn e w⟫ = (1 + ⟪e, e⟫) ^ 2 * ⟪v, w⟫ := by
  simp only [turn, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The turn about `s • e`, times a factor `1 + s ^ 2 * ρ`. The velocity at `s = 0` is `2 • cross e v`. -/
theorem hasDerivAt_turn (e v z : ℝ³) (ρ : ℝ) : HasDerivAt (fun s : ℝ => ⟪(1 + s ^ 2 * ρ) • turn (s • e) v, z⟫) (2 * ⟪cross e v, z⟫) 0 := by
  have h : (fun s : ℝ => ⟪(1 + s ^ 2 * ρ) • turn (s • e) v, z⟫) = fun s : ℝ => (1 + s ^ 2 * ρ) * ((1 - s ^ 2 * ⟪e, e⟫) * ⟪v, z⟫ + s * (2 * ⟪cross e v, z⟫) + s ^ 2 * (2 * ⟪e, v⟫ * ⟪e, z⟫)) := by
    ext s
    simp only [turn, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [h]
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
  have h1 := hasDerivAt_id' (0 : ℝ)
  have k := ((h2.mul_const ρ).const_add 1).mul (((((h2.mul_const ⟪e, e⟫).const_sub 1).mul_const ⟪v, z⟫).add (h1.mul_const (2 * ⟪cross e v, z⟫))).add (h2.mul_const (2 * ⟪e, v⟫ * ⟪e, z⟫)))
  convert k using 1
  simp

theorem turn_zero (v : ℝ³) (ρ : ℝ) (e : ℝ³) : (1 + (0 : ℝ) ^ 2 * ρ) • turn ((0 : ℝ) • e) v = v := by
  have : cross 0 v = 0 := by ext i; fin_cases i <;> simp [cross]
  simp [turn, this]

/-! ## Contacts and velocities on the screen -/

/-- The velocity of `area A B S`, if the three points have the velocities `a`, `b`, `s`. -/
def rate (A B S a b s : Fin 2 → ℝ) : ℝ := (B 0 - A 0) * (s 1 - a 1) + (b 0 - a 0) * (S 1 - A 1) - ((B 1 - A 1) * (s 0 - a 0) + (b 1 - a 1) * (S 0 - A 0))

theorem hasDerivAt_area {A B S : ℝ → Fin 2 → ℝ} {a b s : Fin 2 → ℝ} (hA : ∀ k, HasDerivAt (fun ε => A ε k) (a k) 0) (hB : ∀ k, HasDerivAt (fun ε => B ε k) (b k) 0) (hS : ∀ k, HasDerivAt (fun ε => S ε k) (s k) 0) :
    HasDerivAt (fun ε => area (A ε) (B ε) (S ε)) (rate (A 0) (B 0) (S 0) a b s) 0 := by
  have h := (((hB 0).sub (hA 0)).mul ((hS 1).sub (hA 1))).sub (((hB 1).sub (hA 1)).mul ((hS 0).sub (hA 0)))
  exact (show HasDerivAt (fun ε => area (A ε) (B ε) (S ε)) _ 0 from h).congr_deriv (by simp only [rate, Pi.sub_apply]; ring)

/-- A function that is positive at zero, or zero with a positive derivative, is positive a little later. -/
theorem eventually_pos {F : ℝ → ℝ} {d : ℝ} (hF : HasDerivAt F d 0) (h : 0 < F 0 ∨ F 0 = 0 ∧ 0 < d) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < F ε := by
  rcases h with h | ⟨h0, h⟩
  · exact (hF.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  · have k := (hasDerivAt_iff_tendsto_slope.1 hF).eventually (lt_mem_nhds h)
    have k' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < slope F 0 ε := k.filter_mono (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {0}ᶜ) fun x (hx : 0 < x) => hx.ne')
    filter_upwards [k', self_mem_nhdsWithin] with ε h1 (hε : 0 < ε)
    rw [slope_def_field, h0, sub_zero, sub_zero] at h1
    exact (div_pos_iff_of_pos_right hε).1 h1

/-- **A passage with contacts, and a motion that removes them.** The rows `p`, `p'` of the two pictures have the same products. The outer copy turns with the velocity `2 • cross e _`, and the inner copy with `2 • cross e' _` and the translation `τ'`. The corners of the outer polygon are `o 0`, `o 1`, ..., and the last one is `o 0` again.
If each point of the inner picture is strictly on the left of each side, or on the line of the side with a velocity to the left, then the solid is Rupert. -/
theorem isRupert_of_motion {ι : Type*} [Fintype ι] {x : ι → ℝ³} {p p' : Fin 2 → ℝ³} (hp : ∀ i j, ⟪p i, p j⟫ = ⟪p' i, p' j⟫) (e e' : ℝ³) (τ τ' : Fin 2 → ℝ) {M : ℕ} (o : Fin (M + 2) → ι) (ol : o (Fin.last _) = o 0)
    (h : ∀ i, ∀ k : Fin (M + 1), let P := fun j => picture p (x j); let V := fun j => picture (fun l => (2 : ℝ) • cross e (p l)) (x j)
      0 < area (P (o k.castSucc)) (P (o k.succ)) (picture p' (x i) + τ) ∨ area (P (o k.castSucc)) (P (o k.succ)) (picture p' (x i) + τ) = 0 ∧
        0 < rate (P (o k.castSucc)) (P (o k.succ)) (picture p' (x i) + τ) (V (o k.castSucc)) (V (o k.succ)) (picture (fun l => (2 : ℝ) • cross e' (p' l)) (x i) + τ')) : IsRupert (univ.image x) := by
  let F : ℝ → Fin 2 → ℝ³ := fun s l => (1 + s ^ 2 * ⟪e', e'⟫) • turn (s • e) (p l)
  let G : ℝ → Fin 2 → ℝ³ := fun s l => (1 + s ^ 2 * ⟪e, e⟫) • turn (s • e') (p' l)
  have dF : ∀ j k, HasDerivAt (fun s => picture (F s) (x j) k) (picture (fun l => (2 : ℝ) • cross e (p l)) (x j) k) 0 := fun j k => by
    have := hasDerivAt_turn e (p k) (x j) ⟪e', e'⟫
    simpa only [picture_apply, real_inner_smul_left (cross e (p k))] using this
  have dG : ∀ j k, HasDerivAt (fun s => (picture (G s) (x j) + (τ + s • τ')) k) ((picture (fun l => (2 : ℝ) • cross e' (p' l)) (x j) + τ') k) 0 := fun j k => by
    have h1 := hasDerivAt_turn e' (p' k) (x j) ⟪e, e⟫
    have h2 := h1.add (((hasDerivAt_id' (0 : ℝ)).mul_const (τ' k)).const_add (τ k))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, picture_apply, real_inner_smul_left (cross e' (p' k))]
    convert h2 using 1
    simp
  have F0 : F 0 = p := by ext1 l; exact turn_zero _ _ _
  have G0 : G 0 = p' := by ext1 l; exact turn_zero _ _ _
  have main : ∀ i, ∀ k : Fin (M + 1), ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < area (picture (F s) (x (o k.castSucc))) (picture (F s) (x (o k.succ))) (picture (G s) (x i) + (τ + s • τ')) := fun i k => by
    refine eventually_pos (hasDerivAt_area (dF _) (dF _) (dG i)) ?_
    simp only [F0, G0, zero_smul, add_zero]
    exact h i k
  obtain ⟨s, hs⟩ := (eventually_all.2 fun i => eventually_all.2 (main i)).exists
  refine MinimalityExtra.SkewAxes.isRupert_of_pictures (p := F s) (q := G s) (τ + s • τ') (fun i j => ?_) fun y hy => ?_
  · simp only [F, G, real_inner_smul_left, real_inner_smul_right, inner_turn, hp i j]
    ring
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    refine mem_interior_of_path ((convex_convexHull ℝ _).linear_image _) (v := fun k => picture (F s) (x (o k))) (fun k => ?_) (by simp only [ol]) (hs i)
    exact ⟨x (o k), subset_convexHull ℝ _ (by simp), rfl⟩

/-! ## Two contacts on a side and one at a corner -/

/-- A turn about `d` that moves `f` up by the distance `l`. -/
theorem exists_turn {d f Y : ℝ³} (h : det3 d f Y ≠ 0) (l : ℝ) : ∃ e, ⟪(2 : ℝ) • cross e Y, d⟫ = 0 ∧ ⟪(2 : ℝ) • cross e Y, f⟫ = l := by
  have h1 : ∀ s : ℝ, ⟪(2 : ℝ) • cross (s • d) Y, d⟫ = 0 := fun s => by
    simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h2 : ∀ s : ℝ, ⟪(2 : ℝ) • cross (s • d) Y, f⟫ = -(2 * s) * det3 d f Y := fun s => by
    simp only [cross, det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  exact ⟨(-(l / (2 * det3 d f Y))) • d, h1 _, by rw [h2]; field_simp⟩

/-- The closed path of a polygon. -/
def path {k : ℕ} {α : Type*} (r : Fin (k + 1) → α) : Fin (k + 2) → α := Fin.snoc r (r 0)

theorem path_castSucc {k : ℕ} {α : Type*} (r : Fin (k + 1) → α) (i : Fin (k + 1)) : path r i.castSucc = r i := Fin.snoc_castSucc (α := fun _ => α) ..

theorem path_last {k : ℕ} {α : Type*} (r : Fin (k + 1) → α) : path r (Fin.last _) = path r 0 := by
  rw [← Fin.castSucc_zero, path_castSucc]; exact Fin.snoc_last (α := fun _ => α) ..

theorem path_succ {k : ℕ} {α : Type*} (r : Fin (k + 1) → α) (i : Fin (k + 1)) : path r i.succ = r (i + 1) := by
  induction i using Fin.lastCases with
  | last => rw [Fin.succ_last, path_last, Fin.last_add_one, ← Fin.castSucc_zero, path_castSucc]
  | cast i => rw [Fin.succ_castSucc, path_castSucc, Fin.coeSucc_eq_succ]

/-- A side that is not the first one does not contain both ends of the first side. -/
theorem side_cases {k : ℕ} {i : Fin (k + 3)} (h : i ≠ 0) : (0 ≠ i ∧ 0 ≠ i + 1) ∨ (1 ≠ i ∧ 1 ≠ i + 1) := by
  by_cases h1 : i = 1
  · left
    subst h1
    refine ⟨h.symm, fun k1 => ?_⟩
    have := congrArg Fin.val k1
    rw [Fin.val_add] at this
    simp [Nat.mod_eq_of_lt] at this
  · exact .inr ⟨Ne.symm h1, fun k1 => h (by simpa using k1)⟩

/-- The rates at the three contacts. The polygon has the first side from `A₀` to `B₀`, and `M` is the middle of this side. -/
theorem rate_side {A B S a b s : Fin 2 → ℝ} (h : B 1 = A 1) (h' : A 0 < B 0) (hS : S 1 = A 1) (ab : b 1 = a 1) (hs : s 1 = a 1 + 1) : 0 < rate A B S a b s := by
  have e : rate A B S a b s = B 0 - A 0 := by simp only [rate, h, hS, ab, hs]; ring
  rw [e]; linarith

theorem area_between {A B A₀ B₀ S : Fin 2 → ℝ} (h : B₀ 1 = A₀ 1) (hS : S 1 = A₀ 1) (h0 : A₀ 0 < S 0) (h1 : S 0 < B₀ 0) (ha : 0 ≤ area A B A₀) (hb : 0 ≤ area A B B₀) (hab : 0 < area A B A₀ + area A B B₀) : 0 < area A B S := by
  have e : (B₀ 0 - A₀ 0) * area A B S = (B₀ 0 - S 0) * area A B A₀ + (S 0 - A₀ 0) * area A B B₀ := by
    simp only [area, h, hS]; ring
  refine pos_of_mul_pos_right (a := B₀ 0 - A₀ 0) ?_ (by linarith)
  rw [e]
  rcases ha.eq_or_lt with h2 | h2
  · have := mul_pos (sub_pos.2 h0) (by linarith : 0 < area A B B₀)
    rw [← h2]; linarith
  · have := mul_pos (sub_pos.2 h1) h2
    have := mul_nonneg (sub_pos.2 h0).le hb
    linarith

theorem rate_start {A B A₀ B₀ a b s : Fin 2 → ℝ} {l : ℝ} (l0 : 0 < l) (h : B₀ 1 = A₀ 1) (h1 : s 1 = a 1 - l * (A 1 - A₀ 1)) (h0 : s 0 = a 0 + l * ((A₀ 0 + B₀ 0) / 2 - A 0)) (hab : 0 < area A B A₀ + area A B B₀) : 0 < rate A B A a b s := by
  have e : rate A B A a b s = l / 2 * (area A B A₀ + area A B B₀) := by simp only [rate, area, h0, h1, h]; ring
  rw [e]; positivity

theorem rate_end {A B A₀ B₀ a b s : Fin 2 → ℝ} {l : ℝ} (l0 : 0 < l) (h : B₀ 1 = A₀ 1) (h1 : s 1 = b 1 - l * (B 1 - A₀ 1)) (h0 : s 0 = b 0 + l * ((A₀ 0 + B₀ 0) / 2 - B 0)) (hab : 0 < area A B A₀ + area A B B₀) : 0 < rate A B B a b s := by
  have e : rate A B B a b s = l / 2 * (area A B A₀ + area A B B₀) := by simp only [rate, area, h0, h1, h]; ring
  rw [e]; positivity

/-- The turns and the translation. The height of the first side is `y₀`, and the corner is higher by `H`. -/
theorem exists_motion {xa xb xm ya yb yc X Y X' Y' : ℝ³} (h : det3 (xb - xa) (xm - xa) Y ≠ 0 ∨ det3 (yb - ya) (yc - ya) Y' ≠ 0) (f : ℝ) :
    ∃ (e e' : ℝ³) (τ' : Fin 2 → ℝ), ⟪(2 : ℝ) • cross e Y, xb⟫ = ⟪(2 : ℝ) • cross e Y, xa⟫ ∧ ⟪(2 : ℝ) • cross e' Y', ya⟫ + τ' 1 = ⟪(2 : ℝ) • cross e Y, xa⟫ + 1 ∧ ⟪(2 : ℝ) • cross e' Y', yb⟫ + τ' 1 = ⟪(2 : ℝ) • cross e Y, xa⟫ + 1 ∧
      ⟪(2 : ℝ) • cross e' Y', yc⟫ + τ' 1 = ⟪(2 : ℝ) • cross e Y, xm⟫ - 1 ∧ ⟪(2 : ℝ) • cross e' X', yc⟫ + τ' 0 = ⟪(2 : ℝ) • cross e X, xm⟫ + f := by
  have z : ∀ Z : ℝ³, cross 0 Z = 0 := fun Z => by ext i; fin_cases i <;> simp [cross]
  rcases h with h | h
  · obtain ⟨e, h1, h2⟩ := exists_turn h 2
    rw [inner_sub_right] at h1 h2
    refine ⟨e, 0, ![⟪(2 : ℝ) • cross e X, xm⟫ + f, ⟪(2 : ℝ) • cross e Y, xa⟫ + 1], ?_, ?_, ?_, ?_, ?_⟩ <;> first | linarith | (simp only [z, smul_zero, inner_zero_left, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
  · obtain ⟨e, h1, h2⟩ := exists_turn h (-2)
    rw [inner_sub_right] at h1 h2
    refine ⟨0, e, ![f - ⟪(2 : ℝ) • cross e X', yc⟫, 1 - ⟪(2 : ℝ) • cross e Y', ya⟫], ?_, ?_, ?_, ?_, ?_⟩ <;> first | (simp only [z, smul_zero, inner_zero_left, Matrix.cons_val_zero, Matrix.cons_val_one]; done) | (simp only [z, smul_zero, inner_zero_left, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)

theorem _root_.MinimalityExtra.contactsOnASideAndAtACornerIsRupert : ContactsOnASideAndAtACornerIsRupert := by
  intro n k x X Y X' Y' g h r m a b c hXX hXY hYY P Q D convex level ha hb m0 m1 hc inside depth
  change ∀ i j, j ≠ i → j ≠ i + 1 → 0 < area (P (r i)) (P (r (i + 1))) (P (r j)) at convex
  change ∀ i, i ≠ a → i ≠ b → i ≠ c → ∀ j, 0 < area (P (r j)) (P (r (j + 1))) (Q i) at inside
  have L0 : P (r 0) 0 < P (r 1) 0 := ha.2.1.trans ha.2.2
  -- the corner is above the first side
  have H0 : 0 < P (r m) 1 - P (r 0) 1 := by
    have k1 := convex 0 m m0 (by rwa [zero_add])
    rw [zero_add] at k1
    have e : area (P (r 0)) (P (r 1)) (P (r m)) = (P (r 1) 0 - P (r 0) 0) * (P (r m) 1 - P (r 0) 1) := by simp only [area, level]; ring
    rw [e] at k1
    exact pos_of_mul_pos_right k1 (sub_pos.2 L0).le
  obtain ⟨l, hl⟩ : ∃ l, l * (P (r m) 1 - P (r 0) 1) = 1 := ⟨_, inv_mul_cancel₀ H0.ne'⟩
  have l0 : 0 < l := pos_of_mul_pos_left (hl ▸ one_pos) H0.le
  -- the two ends of the first side are on the left of the other sides
  have ends : ∀ i, i ≠ 0 → 0 ≤ area (P (r i)) (P (r (i + 1))) (P (r 0)) ∧ 0 ≤ area (P (r i)) (P (r (i + 1))) (P (r 1)) ∧ 0 < area (P (r i)) (P (r (i + 1))) (P (r 0)) + area (P (r i)) (P (r (i + 1))) (P (r 1)) := by
    intro i hi
    have w : ∀ j, 0 ≤ area (P (r i)) (P (r (i + 1))) (P (r j)) := fun j => by
      by_cases h1 : j = i
      · rw [h1]; exact (area_left _ _).ge
      by_cases h2 : j = i + 1
      · rw [h2]; exact (area_right _ _).ge
      exact (convex i j h1 h2).le
    refine ⟨w 0, w 1, ?_⟩
    rcases side_cases hi with h1 | h1
    · exact add_pos_of_pos_of_nonneg (convex i 0 h1.1 h1.2) (w 1)
    · exact add_pos_of_nonneg_of_pos (w 0) (convex i 1 h1.1 h1.2)
  obtain ⟨e, e', τ', v1, va, vb, vc, vx⟩ := exists_motion (X := X) (X' := X') depth (l * ((P (r 0) 0 + P (r 1) 0) / 2 - P (r m) 0))
  have hP : ∀ j, picture ![X, Y] (x j) = P j := fun j => by ext i; fin_cases i <;> rfl
  have hQ : ∀ j, picture ![X', Y'] (x j) + ![g, h] = Q j := fun j => by ext i; fin_cases i <;> rfl
  refine isRupert_of_motion (p := ![X, Y]) (p' := ![X', Y']) ?_ e e' ![g, h] τ' (path r) (path_last r) fun i j => ?_
  · intro i j
    fin_cases i <;> fin_cases j
    · exact hXX
    · exact hXY
    · simpa [real_inner_comm] using hXY
    · exact hYY
  simp only [path_castSucc, path_succ, hP, hQ]
  by_cases h1 : i ≠ a ∧ i ≠ b ∧ i ≠ c
  · exact .inl (inside i h1.1 h1.2.1 h1.2.2 j)
  have h1 : i = a ∨ i = b ∨ i = c := by tauto
  have onSide : ∀ i, (Q i 1 = P (r 0) 1 ∧ P (r 0) 0 < Q i 0 ∧ Q i 0 < P (r 1) 0) → ⟪(2 : ℝ) • cross e' Y', x i⟫ + τ' 1 = ⟪(2 : ℝ) • cross e Y, x (r 0)⟫ + 1 →
      0 < area (P (r j)) (P (r (j + 1))) (Q i) ∨ area (P (r j)) (P (r (j + 1))) (Q i) = 0 ∧ 0 < rate (P (r j)) (P (r (j + 1))) (Q i) (picture (fun l => (2 : ℝ) • cross e (![X, Y] l)) (x (r j)))
        (picture (fun l => (2 : ℝ) • cross e (![X, Y] l)) (x (r (j + 1)))) (picture (fun l => (2 : ℝ) • cross e' (![X', Y'] l)) (x i) + τ') := by
    intro i hi v
    by_cases j0 : j = 0
    · subst j0
      rw [zero_add]
      exact .inr ⟨by simp only [area, level, hi.1]; ring, rate_side level L0 hi.1 v1 v⟩
    · obtain ⟨g0, g1, g2⟩ := ends j j0
      exact .inl (area_between level hi.1 hi.2.1 hi.2.2 g0 g1 g2)
  rcases h1 with rfl | rfl | rfl
  · exact onSide _ ha va
  · exact onSide _ hb vb
  · rw [hc]
    by_cases j1 : m = j
    · subst j1
      refine .inr ⟨area_left _ _, rate_start l0 level ?_ vx (ends m m0).2.2⟩
      rw [hl]; exact vc
    by_cases j2 : m = j + 1
    · subst j2
      refine .inr ⟨area_right _ _, rate_end l0 level ?_ vx (ends j fun k0 => m1 (by rw [k0, zero_add])).2.2⟩
      rw [hl]; exact vc
    · exact .inl (convex j m j1 j2)

/-! ## A right-angled tip -/

theorem area_shift (A B S A' B' S' : Fin 2 → ℝ) (z : ℝ) (hA : A = A' + ![z, 0]) (hB : B = B' + ![z, 0]) (hS : S = S' + ![z, 0]) : area A B S = area A' B' S' := by
  subst hA hB hS
  simp [area]

/-- The coordinates of the seven vertices, if the three axes are the basis. -/
def coordinates (q : Fin 3 → Fin 3 → ℝ) : Fin 7 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], q 0, q 1, q 2, ![0, 0, 0]]

theorem coordinates_axis (q : Fin 3 → Fin 3 → ℝ) (l m : Fin 3) : coordinates q (![0, 1, 2] l) m = if l = m then 1 else 0 := by
  fin_cases l <;> fin_cases m <;> rfl

theorem pts_eq (a : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (i : Fin 7) : pts a q i = ∑ m, coordinates q i m • a m := by
  fin_cases i <;> simp [pts, coordinates, Fin.sum_univ_three]

/-- The frame of unit vectors for an order of the axes. -/
theorem frame {a : Fin 3 → ℝ³} {L : Fin 3 → ℝ} (ha : ∀ l m, l ≠ m → ⟪a l, a m⟫ = 0) (hL : ∀ l, L l = ‖a l‖) (L0 : ∀ l, L l ≠ 0) {s : Fin 3 → Fin 3} (hs : Function.Injective s) (i j : Fin 3) :
    ⟪(L (s i))⁻¹ • a (s i), (L (s j))⁻¹ • a (s j)⟫ = if i = j then 1 else 0 := by
  rw [real_inner_smul_left, real_inner_smul_right]
  split_ifs with h
  · subst h
    rw [real_inner_self_eq_norm_sq, ← hL]
    have := L0 (s i)
    field_simp
  · rw [ha _ _ fun k => h (hs k), mul_zero, mul_zero]

theorem frame_coordinates {a : Fin 3 → ℝ³} {L : Fin 3 → ℝ} (q : Fin 3 → Fin 3 → ℝ) (ha : ∀ l m, l ≠ m → ⟪a l, a m⟫ = 0) (hL : ∀ l, L l = ‖a l‖) (L0 : ∀ l, L l ≠ 0) (i : Fin 7) (l : Fin 3) :
    ⟪(L l)⁻¹ • a l, pts a q i - pts a q 6⟫ = coordinates q i l * L l := by
  have h6 : pts a q 6 = 0 := rfl
  rw [h6, sub_zero, pts_eq, inner_sum, Finset.sum_eq_single l]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hL]
    have := L0 l
    field_simp
  · intro m _ hm
    rw [real_inner_smul_left, real_inner_smul_right, ha _ _ hm.symm, mul_zero, mul_zero]
  · simp

theorem injective_three {u v w : Fin 3} (uv : u ≠ v) (vw : v ≠ w) (uw : u ≠ w) : Function.Injective ![u, v, w] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem _root_.MinimalityExtra.rightAngledTipWithAPentagonIsRupert : RightAngledTipWithAPentagonIsRupert := by
  intro a q L ha hL L0 u v w u' v' w' uv vw uw uv' vw' uw' d e p r κ t hr hκ B c O I D h6 hu bd de ec inside
  have pos : ∀ l, 0 < L l := fun l => lt_of_le_of_ne (by rw [hL]; exact norm_nonneg _) (L0 l).symm
  have hB : ∀ l m, coordinates q (B l) m = if l = m then 1 else 0 := coordinates_axis q
  have h0 : ∀ m, coordinates q 6 m = 0 := fun m => by fin_cases m <;> rfl
  have hc : c = coordinates q := rfl
  let z := (r * t + p * κ) * L v
  let cout : Fin 7 → Fin 3 → ℝ := fun i k => coordinates q i (![u, v, w] k) * L (![u, v, w] k)
  let cin : Fin 7 → Fin 3 → ℝ := fun i k => coordinates q i (![u', v', w'] k) * L (![u', v', w'] k)
  have eO : ∀ i, pic p r κ t (cout i) = O i + ![z, 0] := fun i => by
    ext k; fin_cases k
    · simp only [pic, cout, O, z, hc, Pi.add_apply, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [pic, cout, O, hc, Pi.add_apply, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have eI : ∀ i, pic p r (-κ) (-t) (cin i) + ![(r * t + p * κ) * (L v' + L v), 0] = I i + ![z, 0] := fun i => by
    ext k; fin_cases k
    · simp only [pic, cin, I, z, hc, Pi.add_apply, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [pic, cin, I, hc, Pi.add_apply, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have O6 : O 6 0 = -z := by simp [O, z, hc, h0]
  have I6 : I 6 0 = (r * t + p * κ) * L v' := by simp [I, hc, h0]
  have Ou : O (B u) 0 = (1 + p * t) * L u - z := by
    change (1 + p * t) * (coordinates q (B u) u * L u) + (r * t + p * κ) * ((coordinates q (B u) v - 1) * L v) + (p - t) * (coordinates q (B u) w * L w) = _
    rw [hB, hB, hB, ite_eq_left rfl, ite_eq_right uv, ite_eq_right uw]; ring
  have Iu : I (B u') 0 = (1 - p * t) * L u' + (r * t + p * κ) * L v' := by
    change (1 - p * t) * (coordinates q (B u') u' * L u') - (r * t + p * κ) * ((coordinates q (B u') v' - 1) * L v') + (p + t) * (coordinates q (B u') w' * L w') = _
    rw [hB, hB, hB, ite_eq_left rfl, ite_eq_right uv', ite_eq_right uw']; ring
  rw [O6, I6, Ou] at h6
  rw [O6, Iu, Ou] at hu
  have b0 : cout (B u) 0 = L u := by change coordinates q (B u) u * L u = _; rw [hB, ite_eq_left rfl, one_mul]
  have b1 : cout (B u) 1 = 0 := by change coordinates q (B u) v * L v = _; rw [hB, ite_eq_right uv, zero_mul]
  have b2 : cout (B u) 2 = 0 := by change coordinates q (B u) w * L w = _; rw [hB, ite_eq_right uw, zero_mul]
  have c0 : cout (B v) 0 = 0 := by change coordinates q (B v) u * L u = _; rw [hB, ite_eq_right uv.symm, zero_mul]
  have c1 : cout (B v) 1 = L v := by change coordinates q (B v) v * L v = _; rw [hB, ite_eq_left rfl, one_mul]
  have c2 : cout (B v) 2 = 0 := by change coordinates q (B v) w * L w = _; rw [hB, ite_eq_right vw, zero_mul]
  have b0' : cin (B u') 0 = L u' := by change coordinates q (B u') u' * L u' = _; rw [hB, ite_eq_left rfl, one_mul]
  have b1' : cin (B u') 1 = 0 := by change coordinates q (B u') v' * L v' = _; rw [hB, ite_eq_right uv', zero_mul]
  have b2' : cin (B u') 2 = 0 := by change coordinates q (B u') w' * L w' = _; rw [hB, ite_eq_right uw', zero_mul]
  have c0' : cin (B v') 0 = 0 := by change coordinates q (B v') u' * L u' = _; rw [hB, ite_eq_right uv'.symm, zero_mul]
  have c1' : cin (B v') 1 = L v' := by change coordinates q (B v') v' * L v' = _; rw [hB, ite_eq_left rfl, one_mul]
  have c2' : cin (B v') 2 = 0 := by change coordinates q (B v') w' * L w' = _; rw [hB, ite_eq_right vw', zero_mul]
  have aO : ∀ i j k, area (pic p r κ t (cout i)) (pic p r κ t (cout j)) (pic p r κ t (cout k)) = area (O i) (O j) (O k) := fun i j k => area_shift _ _ _ _ _ _ z (eO i) (eO j) (eO k)
  have aI : ∀ i j k, area (pic p r κ t (cout i)) (pic p r κ t (cout j)) (pic p r (-κ) (-t) (cin k) + ![(r * t + p * κ) * (L v' + L v), 0]) = area (O i) (O j) (I k) := fun i j k =>
    area_shift _ _ _ _ _ _ z (eO i) (eO j) (eI k)
  rw [← image_pts]
  refine ContactSlide.isRupert_of_slide_pentagon (v := pts a q) (r := 1) (cin := cin) (cout := cout) (a := 6) (b := B u) (c := B v) (d := d) (e := e) (a' := 6) (b' := B u') (c' := B v') (p := p) (q := r) (κ := κ) (t := t)
    (u := (r * t + p * κ) * (L v' + L v)) (frame ha hL L0 (injective_three uv' vw' uw')) (frame ha hL L0 (injective_three uv vw uw)) (fun i k => frame_coordinates q ha hL L0 i _) (fun i k => frame_coordinates q ha hL L0 i _)
    b1' b2' c2' b1 b2 c2 (by rw [c1']; exact pos _) (by rw [c1]; exact pos _) hr (by rw [c1, c1']; exact hκ) (by rw [c0, c0', c1, c1']; ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linarith [h6.1]
  · rw [b0]; linarith [h6.2]
  · rw [b0']; linarith [hu.1]
  · rw [b0, b0']; linarith [hu.2]
  · simp only [aO]; exact bd
  · simp only [aO]; exact de
  · simp only [aO]; exact ec
  · simp only [aI]; exact inside

/-! ## Examples -/

/-- Three perpendicular axes with the lengths `L`. -/
noncomputable def axes (L : Fin 3 → ℝ) : Fin 3 → ℝ³ := ![!₂[L 0, 0, 0], !₂[0, L 1, 0], !₂[0, 0, L 2]]

theorem axes_perp (L : Fin 3 → ℝ) (l m : Fin 3) (h : l ≠ m) : ⟪axes L l, axes L m⟫ = 0 := by
  fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | simp [axes, PiLp.inner_apply, Fin.sum_univ_three]

theorem axes_norm {L : Fin 3 → ℝ} (h : ∀ l, 0 < L l) (l : Fin 3) : L l = ‖axes L l‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  fin_cases l <;> simp [axes, abs_of_pos (h _), Real.sqrt_sq (h _).le]

/-- A solid with the lengths 1.06, 1, 0.94 of the axes. Without the last number it would be in the family of the Septopert, up to the lengths. -/
noncomputable def farExample : Finset ℝ³ := tipAndTwoTriangles (axes ![53 / 50, 1, 47 / 50]) ![![2 / 7, 11 / 14, 11 / 14], ![11 / 14, 2 / 7, 11 / 14], ![11 / 14, 11 / 14, 121 / 350]]

/-- The first and the last axis are exchanged. The view is `(1, 0, 2.55)`, `(0, 1, 1.1)`, and `t = 0.072`. All `t` with `6 / 145 < t < 17620 / 145979` are possible. The outline is `6`, `2`, `4`, `5`, `1`. -/
theorem farExample_isRupert : IsRupert farExample := by
  refine rightAngledTipWithAPentagonIsRupert _ _ ![53 / 50, 1, 47 / 50] (axes_perp _) (axes_norm ?_) ?_ 2 1 0 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 4 5 (51 / 20) (11 / 10) 0 (9 / 125) (.inl (by norm_num)) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  · intro l; fin_cases l <;> norm_num
  · intro l; fin_cases l <;> norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro i h0 h1 h2
    fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact absurd rfl h2 | norm_num

/-- A solid with the lengths 191, 193, 194 of the axes, close to the family of the Septopert. A numerical search found no unimodal view and no shadow that is a kite. (This is not proved here.) -/
noncomputable def unevenExample : Finset ℝ³ :=
  tipAndTwoTriangles (axes ![191, 193, 194]) ![![57 / 200, 159 / 200, 153 / 200], ![157 / 200, 56 / 200, 157 / 200], ![156 / 200, 160 / 200, 55 / 200]]

/-- The first two axes are exchanged, and they have different lengths, so `κ = 1 / 288` is not zero. The view is `(1, 0, 2.7)`, `(0, 1, 1.5)`, and `t = 0.07`. All `t` between 0.0432 and 0.0933 are possible. The outline is `6`, `2`, `3`, `5`, `0`. -/
theorem unevenExample_isRupert : IsRupert unevenExample := by
  refine rightAngledTipWithAPentagonIsRupert _ _ ![191, 193, 194] (axes_perp _) (axes_norm ?_) ?_ 2 0 1 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 3 5 (27 / 10) (3 / 2) (1 / 288) (7 / 100) (.inl (by norm_num)) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  · intro l; fin_cases l <;> norm_num
  · intro l; fin_cases l <;> norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · intro i h0 h1 h2
    fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact absurd rfl h2 | norm_num

/-- The solid of `farExample`, with the numbers of `ContactsOnASideAndAtACornerIsRupert`. -/
noncomputable def farPoints : Fin 7 → ℝ³ := ![!₂[53 / 50, 0, 0], !₂[0, 1, 0], !₂[0, 0, 47 / 50], !₂[53 / 175, 11 / 14, 517 / 700], !₂[583 / 700, 2 / 7, 517 / 700], !₂[583 / 700, 11 / 14, 5687 / 17500], !₂[0, 0, 0]]

/-- An example for `ContactsOnASideAndAtACornerIsRupert`: the passage of `farExample_isRupert`, with explicit vectors. -/
theorem screens_isRupert : IsRupert (univ.image farPoints) := by
  refine contactsOnASideAndAtACornerIsRupert 7 2 farPoints !₂[1239 / 500, 99 / 1250, 1 + 459 / 2500] !₂[11 / 10, 1, 0] !₂[1 - 459 / 2500, -(99 / 1250), 1311 / 500] !₂[0, 1, 11 / 10] (99 / 625) 0 ![6, 2, 4, 5, 1] 4 6 0 1
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by decide) (by decide) ?_ ?_ (.inl ?_)
  · rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num
  · rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num
  · rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num
  · intro i j h1 h2
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [farPoints, PiLp.inner_apply, Fin.sum_univ_three]
  · norm_num [farPoints, PiLp.inner_apply, Fin.sum_univ_three]
  · norm_num [farPoints, PiLp.inner_apply, Fin.sum_univ_three]
  · norm_num [farPoints, PiLp.inner_apply, Fin.sum_univ_three]
  · ext k; fin_cases k <;> norm_num [farPoints, PiLp.inner_apply, Fin.sum_univ_three]
  · intro i h0 h1 h2 j
    fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact absurd rfl h2 | (fin_cases j <;> norm_num [farPoints, PiLp.inner_apply, Fin.sum_univ_three])
  · norm_num [farPoints, det3]

end MinimalityExtra.PentagonNextToACopy
