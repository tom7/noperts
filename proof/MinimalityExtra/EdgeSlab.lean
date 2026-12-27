module

public import MinimalityExtra
public import MinimalityExtra.ScreenAxis
public import MinimalityExtra.LevelLine
public import MinimalityExtra.WidestPair

/-!
# A turn about an axis parallel to the screen: at most two lowest and at most two highest vertices

`ScreenAxisIsLocallyRupert` has a condition on the lowest and the highest vertices. It is not needed if there are at most two of
each kind (`isLocallyRupert`, for `EdgeSlabIsLocallyRupert`). The proof tilts the view from `u` to `u + ε q n`, where `n` is the direction up.

- If the two edges are not parallel (`hasInwardMotion_of_cross`), then they have different slopes `s ≠ r` in the coordinates horizontal
  position and depth. After the tilt, their shadows are not horizontal any more, and the turn moves the ends of both by an
  amount proportional to `ε`. A second motion of the size `ε` does the rest: Its speed in the direction `n` is an affine
  function with prescribed values on two lines that cross. (The crossing point of the lines need not be on the edges.) The
  values fit if `q` has the correct sign, and if the crossing point is not on the level of the axis. We can move the axis
  a little to the front or to the back (`exists_level`).
- If they are parallel, or one of them is a single vertex (`hasInwardMotion_of_parallel`), then we also tilt the axis, such that it stays
  perpendicular to the edges on the screen. After this, no point of one edge is straight above a point of the other one.

`isLocallyRupert_of_doubleNormal` (for `DoubleNormalIsLocallyRupert`) is the case where the axis goes through a point of each edge.
At the end there is an example with crossing edges.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

namespace Minimality.EdgeSlab

/-- Prove a polynomial identity between inner products, cross products and determinants. -/
local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring))

variable {V : Finset ℝ³} {u n o : ℝ³}

/-- The inner product in the orthogonal basis `n`, `u`, `u × n`. -/
theorem basis (hnu : ⟪n, u⟫ = 0) (m x : ℝ³) :
    ⟪n, n⟫ * ⟪u, u⟫ * ⟪m, x⟫ = ⟪u, u⟫ * (⟪m, n⟫ * ⟪n, x⟫) + ⟪n, n⟫ * (⟪m, u⟫ * ⟪u, x⟫) +
      ⟪m, cross u n⟫ * ⟪cross u n, x⟫ := by
  have e : (⟪n, n⟫ * ⟪u, u⟫ - ⟪n, u⟫ * ⟪n, u⟫) * ⟪m, x⟫ = (⟪u, u⟫ * ⟪n, x⟫ - ⟪n, u⟫ * ⟪u, x⟫) * ⟪m, n⟫ +
      (⟪n, n⟫ * ⟪u, x⟫ - ⟪n, u⟫ * ⟪n, x⟫) * ⟪m, u⟫ + ⟪m, cross u n⟫ * ⟪cross u n, x⟫ := by coords
  rw [hnu] at e
  linear_combination e

/-- The velocity of the turn about `n`. -/
theorem turn (hnu : ⟪n, u⟫ = 0) (m x : ℝ³) :
    ⟪u, u⟫ * ⟪m, cross n x⟫ = ⟪m, u⟫ * ⟪cross u n, x⟫ - ⟪m, cross u n⟫ * ⟪u, x⟫ := by
  have e : ⟪u, u⟫ * ⟪m, cross n x⟫ = ⟪m, u⟫ * ⟪cross u n, x⟫ - ⟪m, cross u n⟫ * ⟪u, x⟫ +
      ⟪n, u⟫ * ⟪m, cross u x⟫ := by coords
  rw [hnu] at e
  linear_combination e

theorem inner_cross_cross (m u d w : ℝ³) (h : ⟪m, u⟫ = 0) : ⟪m, cross (cross u d) w⟫ = ⟪m, d⟫ * ⟪u, w⟫ :=
  MinimalityExtra.LevelLine.inner_cross_cross m u d w h

theorem eq_smul_cross {m u d : ℝ³} (hz : cross u d ≠ 0) (hu : ⟪m, u⟫ = 0) (hd : ⟪m, d⟫ = 0) : ∃ c : ℝ, m = c • cross u d :=
  MinimalityExtra.LevelLine.eq_smul_cross hz hu hd

theorem eq_zero_of_basis {m u n : ℝ³} (hu : u ≠ 0) (hn : n ≠ 0) (hnu : ⟪n, u⟫ = 0) (h1 : ⟪m, u⟫ = 0)
    (h2 : ⟪m, n⟫ = 0) (h3 : ⟪m, cross u n⟫ = 0) : m = 0 :=
  MinimalityExtra.WidestPair.eq_zero_of_basis hu hn (by rw [real_inner_comm]; exact hnu) h1 h2 h3

theorem cross_smul_left (c : ℝ) (a b : ℝ³) : cross (c • a) b = c • cross a b :=
  MinimalityExtra.WidestPair.cross_smul_left' c a b

theorem cross_self (a : ℝ³) : cross a a = 0 := by
  ext i; fin_cases i <;> simp [cross, mul_comm]

theorem side_n' (u n : ℝ³) : ⟪cross u n, n⟫ = 0 := by coords
theorem side_u (u n : ℝ³) : ⟪cross u n, u⟫ = 0 := by coords
theorem side_n (u n : ℝ³) : ⟪n, cross u n⟫ = 0 := by coords
theorem side_side (hnu : ⟪n, u⟫ = 0) : ⟪cross u n, cross u n⟫ = ⟪n, n⟫ * ⟪u, u⟫ := by
  have e : ⟪cross u n, cross u n⟫ = ⟪n, n⟫ * ⟪u, u⟫ - ⟪n, u⟫ * ⟪n, u⟫ := by coords
  rw [e, hnu]; ring

theorem self_pos {x : ℝ³} (h : x ≠ 0) : 0 < ⟪x, x⟫ := real_inner_self_pos.2 h

/-- A direction on the screen that is not vertical has a sideways part. -/
theorem side_ne (hu : u ≠ 0) (hn : n ≠ 0) (hnu : ⟪n, u⟫ = 0) {m : ℝ³} (hmu : ⟪m, u⟫ = 0)
    (hm : ∀ c : ℝ, m ≠ c • n) : ⟪m, cross u n⟫ ≠ 0 := by
  intro h
  refine hm (⟪m, n⟫ * (⟪n, n⟫)⁻¹) (sub_eq_zero.1 ?_)
  have hN := self_pos hn
  refine eq_zero_of_basis hu hn hnu ?_ ?_ ?_
  · rw [inner_sub_left, real_inner_smul_left, hmu, hnu]; ring
  · rw [inner_sub_left, real_inner_smul_left]; field_simp; ring
  · rw [inner_sub_left, real_inner_smul_left, h, side_n]; ring

/-- A vertex that is extreme in the direction `n`, and farthest in the direction `g` among all of these, is extreme in a
direction close to `n`, on the side of `g`. -/
theorem near_extreme {n g v : ℝ³} (hmax : ∀ w ∈ V, ⟪n, w⟫ ≤ ⟪n, v⟫)
    (hg : ∀ w ∈ V, (∀ y ∈ V, ⟪n, y⟫ ≤ ⟪n, w⟫) → ⟪g, w⟫ ≤ ⟪g, v⟫) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ w ∈ V, ⟪n + τ • g, w⟫ ≤ ⟪n + τ • g, v⟫ := by
  have ev : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ w ∈ V, ⟪n + τ • g, w⟫ ≤ ⟪n + τ • g, v⟫ := by
    refine (eventually_all_finset V).2 fun w hw => ?_
    rcases (hmax w hw).eq_or_lt with h | h
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτ' : (0 : ℝ) < τ := hτ
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, h]
      linarith [mul_le_mul_of_nonneg_left (hg w hw fun y hy => by rw [h]; exact hmax y hy) hτ'.le]
    · have h1 : Continuous fun τ : ℝ => ⟪n + τ • g, w⟫ := by fun_prop
      have h2 : Continuous fun τ : ℝ => ⟪n + τ • g, v⟫ := by fun_prop
      exact ((h1.continuousAt.eventually_lt h2.continuousAt (by simpa using h)).filter_mono
        nhdsWithin_le_nhds).mono fun _ h => h.le
  obtain ⟨τ, h1, h2⟩ := (ev.and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨τ, h2, h1⟩

/-- The depth of an end of the top or bottom side (`c` is positive or negative). -/
theorem end_depth {P : ℝ³ → Prop} (hu : u ≠ 0) (hn : n ≠ 0) (hnu : ⟪n, u⟫ = 0)
    (hturn : ∀ m : ℝ³, ⟪m, u⟫ = 0 → (∀ c : ℝ, m ≠ c • n) → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      P v ∨ ⟪m, cross n (v - o)⟫ < 0)
    {c κ : ℝ} (hκ : κ ≠ 0) {v : ℝ³} (hv : v ∈ V) (hmax : ∀ w ∈ V, ⟪c • n, w⟫ ≤ ⟪c • n, v⟫)
    (hg : ∀ w ∈ V, (∀ y ∈ V, ⟪c • n, y⟫ ≤ ⟪c • n, w⟫) → 0 ≤ κ * ⟪cross u n, v - w⟫) :
    P v ∨ 0 < κ * ⟪u, v - o⟫ := by
  obtain ⟨τ, hτ, h⟩ := near_extreme (g := κ • cross u n) hmax fun w hw h => by
    have := hg w hw h
    rw [inner_sub_right] at this
    rw [real_inner_smul_left, real_inner_smul_left]; linarith
  have hNU := mul_pos (self_pos hn) (self_pos hu)
  have hme : ⟪c • n + τ • κ • cross u n, cross u n⟫ = τ * (κ * (⟪n, n⟫ * ⟪u, u⟫)) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, side_side hnu, side_n]; ring
  have hmu : ⟪c • n + τ • κ • cross u n, u⟫ = 0 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, hnu, side_u]; ring
  refine (hturn _ hmu (fun c' hc' => ?_) v hv h).imp id fun h1 => ?_
  · rw [hc', real_inner_smul_left, side_n, mul_zero] at hme
    exact (mul_ne_zero hτ.ne' (mul_ne_zero hκ hNU.ne')) hme.symm
  · have e := turn hnu (c • n + τ • κ • cross u n) (v - o)
    rw [hme, hmu] at e
    have h2 := mul_neg_of_pos_of_neg (self_pos hu) h1
    have h3 : 0 < (τ * (⟪n, n⟫ * ⟪u, u⟫)) * (κ * ⟪u, v - o⟫) := by linarith
    exact (mul_pos_iff_of_pos_left (mul_pos hτ hNU)).1 h3

/-- The two ends of the top or bottom side have different shadows. -/
theorem edge_ne (hu : u ≠ 0) (hn : n ≠ 0) (hnu : ⟪n, u⟫ = 0)
    (hturn : ∀ m : ℝ³, ⟪m, u⟫ = 0 → (∀ c : ℝ, m ≠ c • n) → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      v = o ∨ ⟪m, cross n (v - o)⟫ < 0)
    {c : ℝ} {a b : ℝ³} (hab : a ≠ b) (hset : ∀ v, (v ∈ V ∧ ∀ w ∈ V, ⟪c • n, w⟫ ≤ ⟪c • n, v⟫) ↔ v = a ∨ v = b) :
    ⟪cross u n, b - a⟫ ≠ 0 := by
  intro h0
  have h0' : ⟪cross u n, a - b⟫ = 0 := by rw [← neg_sub, inner_neg_right, h0, neg_zero]
  have key : ∀ v, v = a ∨ v = b → v = o := by
    intro v hv
    obtain ⟨hvV, hmax⟩ := (hset v).2 hv
    have hz : ∀ w ∈ V, (∀ y ∈ V, ⟪c • n, y⟫ ≤ ⟪c • n, w⟫) → ⟪cross u n, v - w⟫ = 0 := by
      intro w hw hw'
      rcases hv with rfl | rfl <;> rcases (hset w).1 ⟨hw, hw'⟩ with rfl | rfl <;> simp [h0, h0']
    rcases end_depth hu hn hnu hturn one_ne_zero hvV hmax fun w hw h => by rw [hz w hw h, mul_zero] with h | h
    · exact h
    rcases end_depth hu hn hnu hturn (neg_ne_zero.2 one_ne_zero) hvV hmax
      fun w hw h => by rw [hz w hw h, mul_zero] with h' | h'
    · exact h'
    · linarith
  exact hab ((key a (Or.inl rfl)).trans (key b (Or.inr rfl)).symm)

/-! ### Edges that are not parallel -/

/-- An end `v` of the top or bottom side, after the tilt of the view by `ε q n`. The other end is `w`, and `s` is the slope. -/
theorem end_row {v w Y : ℝ³} {c q s : ℝ} (hu : u ≠ 0) (hnu : ⟪n, u⟫ = 0) (hw : w ∈ V)
    (hnD : ⟪n, w - v⟫ = 0) (hs : ⟪u, w - v⟫ = s * ⟪cross u n, w - v⟫)
    (hz : ⟪cross u n, w - v⟫ * ⟪u, v - o⟫ < 0)
    (hY : ⟪u, u⟫ * ⟪c • n, Y⟫ - q * ⟪c • n, n⟫ * (⟪cross u n, v - o⟫ + ⟪n, n⟫ * s * ⟪u, v - o⟫) < 0) :
    ∀ᶠ p : ℝ × ℝ³ in 𝓝 ((0 : ℝ), c • n), 0 < p.1 → ⟪p.2, u + p.1 • q • n⟫ = 0 →
      (∀ y ∈ V, ⟪p.2, y⟫ ≤ ⟪p.2, v⟫) → ⟪p.2, cross n (v - o)⟫ + p.1 * ⟪p.2, Y⟫ < 0 := by
  have hc : Continuous fun p : ℝ × ℝ³ => ⟪u, u⟫ * ⟪p.2, Y⟫ -
      q * ⟪p.2, n⟫ * (⟪cross u n, v - o⟫ + ⟪n, n⟫ * s * ⟪u, v - o⟫) := by fun_prop
  have ev : ∀ᶠ p : ℝ × ℝ³ in 𝓝 ((0 : ℝ), c • n), ⟪u, u⟫ * ⟪p.2, Y⟫ -
      q * ⟪p.2, n⟫ * (⟪cross u n, v - o⟫ + ⟪n, n⟫ * s * ⟪u, v - o⟫) < 0 :=
    hc.tendsto ((0 : ℝ), c • n) (Iio_mem_nhds hY)
  filter_upwards [ev] with p hp hε hpu hmax
  obtain ⟨ε, m⟩ := p
  dsimp only at hp hε hpu hmax ⊢
  have hmu : ⟪m, u⟫ = -(ε * (q * ⟪m, n⟫)) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hpu; linarith
  have hD : ⟪m, w - v⟫ ≤ 0 := by rw [inner_sub_right]; linarith [hmax w hw]
  have hU := self_pos hu
  have b1 := basis hnu m (w - v)
  rw [hnD, hs] at b1
  have t1 := turn hnu m (v - o)
  set E := ⟪cross u n, w - v⟫
  set z := ⟪u, v - o⟫
  set x := ⟪cross u n, v - o⟫
  set N := ⟪n, n⟫
  set γ := ⟪m, cross u n⟫
  have hN : 0 ≤ N := real_inner_self_nonneg
  have h1 : (N * ⟪m, u⟫ * s + γ) * E ≤ 0 := by
    have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hN hU.le) hD
    linarith
  have h2 : 0 ≤ (N * ⟪m, u⟫ * s + γ) * z := by
    by_contra! hc
    have hE : 0 < E ^ 2 := by
      have : E ≠ 0 := by intro h; rw [h, zero_mul] at hz; exact lt_irrefl _ hz
      positivity
    linarith only [mul_nonneg_of_nonpos_of_nonpos h1 hz.le, mul_neg_of_neg_of_pos hc hE]
  have h3 : ⟪u, u⟫ * (⟪m, cross n (v - o)⟫ + ε * ⟪m, Y⟫) ≤
      ε * (⟪u, u⟫ * ⟪m, Y⟫ - q * ⟪m, n⟫ * (x + N * s * z)) := by
    have e : ε * (⟪u, u⟫ * ⟪m, Y⟫ - q * ⟪m, n⟫ * (x + N * s * z)) =
        ε * ⟪u, u⟫ * ⟪m, Y⟫ + ⟪m, u⟫ * (x + N * s * z) := by rw [hmu]; ring
    rw [e, mul_add, t1]
    linarith
  exact neg_of_mul_neg_right (h3.trans_lt (mul_neg_of_pos_of_neg hε hp)) hU.le

/-- **Two edges that are not parallel.** The slopes of the edges are `s` and `r`, and the lines cross at the horizontal position `x₀` and the depth
`z₀`, relative to the axis. -/
theorem hasInwardMotion_of_slopes {a b c d : ℝ³} {s r x₀ z₀ : ℝ} (hu : u ≠ 0) (hnu : ⟪n, u⟫ = 0)
    (hflat : ∃ v ∈ V, ∃ w ∈ V, ⟪n, v⟫ ≠ ⟪n, w⟫)
    (hturn : ∀ m : ℝ³, ⟪m, u⟫ = 0 → (∀ c : ℝ, m ≠ c • n) → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      ⟪m, cross n (v - o)⟫ < 0)
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V)
    (htop : ∀ v ∈ V, (∀ w ∈ V, ⟪n, w⟫ ≤ ⟪n, v⟫) → v = a ∨ v = b)
    (hlow : ∀ v ∈ V, (∀ w ∈ V, ⟪n, v⟫ ≤ ⟪n, w⟫) → v = c ∨ v = d)
    (hab : ⟪n, b - a⟫ = 0) (hcd : ⟪n, d - c⟫ = 0)
    (hs : ⟪u, b - a⟫ = s * ⟪cross u n, b - a⟫) (hr : ⟪u, d - c⟫ = r * ⟪cross u n, d - c⟫)
    (ha1 : ⟪cross u n, b - a⟫ * ⟪u, a - o⟫ < 0) (hb1 : 0 < ⟪cross u n, b - a⟫ * ⟪u, b - o⟫)
    (hc1 : ⟪cross u n, d - c⟫ * ⟪u, c - o⟫ < 0) (hd1 : 0 < ⟪cross u n, d - c⟫ * ⟪u, d - o⟫)
    (hsr : s ≠ r) (hz : z₀ ≠ 0) (hax : ⟪u, a - o⟫ = z₀ + s * (⟪cross u n, a - o⟫ - x₀))
    (hcx : ⟪u, c - o⟫ = z₀ + r * (⟪cross u n, c - o⟫ - x₀)) : HasInwardMotion V := by
  classical
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨v, _, w, _, h⟩ := hflat
    simp at h
  have hU := self_pos hu
  have hN := self_pos hn
  have hbx : ⟪u, b - o⟫ = z₀ + s * (⟪cross u n, b - o⟫ - x₀) := by
    have e1 : b - o = (b - a) + (a - o) := by abel
    rw [e1, inner_add_right, inner_add_right, hs, hax]; ring
  have hdx : ⟪u, d - o⟫ = z₀ + r * (⟪cross u n, d - o⟫ - x₀) := by
    have e1 : d - o = (d - c) + (c - o) := by abel
    rw [e1, inner_add_right, inner_add_right, hr, hcx]; ring
  obtain ⟨q, hq⟩ : ∃ q, q = (s - r) * z₀ := ⟨_, rfl⟩
  have hq0 : 0 < q ^ 2 := by
    have : q ≠ 0 := by rw [hq]; exact mul_ne_zero (sub_ne_zero.2 hsr) hz
    positivity
  -- the second motion
  obtain ⟨β, hβ⟩ : ∃ β : ℝ³, β = (⟪n, n⟫ * (⟪u, u⟫)⁻¹) •
    ((q - ⟪n, n⟫ * q * s * r) • cross u n + (⟪n, n⟫ * q * (s + r)) • u) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ⟪n, n⟫ * q * (s * r * x₀ - (s + r) * z₀ / 2) := ⟨_, rfl⟩
  have hβn : ⟪β, n⟫ = 0 := by
    rw [hβ, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, side_n',
      real_inner_comm n u, hnu]; ring
  obtain ⟨ω', hω'⟩ := ScreenAxis.exists_turn hn hβn
  set k : ℝ³ := (G * (⟪u, u⟫)⁻¹) • n with hk
  have hY : ∀ (c : ℝ) (x : ℝ³), ⟪u, u⟫ * ⟪c • n, cross ω' (x - o) + k⟫ = c * ⟪n, n⟫ *
      ((q - ⟪n, n⟫ * q * s * r) * ⟪cross u n, x - o⟫ + ⟪n, n⟫ * q * (s + r) * ⟪u, x - o⟫ + G) := by
    intro c x
    rw [real_inner_smul_left, inner_add_right, hω', hβ, hk, real_inner_smul_right, real_inner_smul_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
    field_simp
  have top_row : ∀ (c : ℝ) (x : ℝ³), 0 < c → ⟪u, x - o⟫ = z₀ + s * (⟪cross u n, x - o⟫ - x₀) →
      ⟪u, u⟫ * ⟪c • n, cross ω' (x - o) + k⟫ -
        q * ⟪c • n, n⟫ * (⟪cross u n, x - o⟫ + ⟪n, n⟫ * s * ⟪u, x - o⟫) < 0 := by
    intro c x hc hx
    have e : ⟪u, u⟫ * ⟪c • n, cross ω' (x - o) + k⟫ -
        q * ⟪c • n, n⟫ * (⟪cross u n, x - o⟫ + ⟪n, n⟫ * s * ⟪u, x - o⟫) = -(c * ⟪n, n⟫ ^ 2 * q ^ 2 / 2) := by
      rw [hY, real_inner_smul_left, hx, hG]
      linear_combination (c * ⟪n, n⟫ ^ 2 * q / 2) * hq
    rw [e, neg_lt_zero]; positivity
  have low_row : ∀ (c : ℝ) (x : ℝ³), c < 0 → ⟪u, x - o⟫ = z₀ + r * (⟪cross u n, x - o⟫ - x₀) →
      ⟪u, u⟫ * ⟪c • n, cross ω' (x - o) + k⟫ -
        q * ⟪c • n, n⟫ * (⟪cross u n, x - o⟫ + ⟪n, n⟫ * r * ⟪u, x - o⟫) < 0 := by
    intro c x hc hx
    have e : ⟪u, u⟫ * ⟪c • n, cross ω' (x - o) + k⟫ -
        q * ⟪c • n, n⟫ * (⟪cross u n, x - o⟫ + ⟪n, n⟫ * r * ⟪u, x - o⟫) = c * (⟪n, n⟫ ^ 2 * q ^ 2 / 2) := by
      rw [hY, real_inner_smul_left, hx, hG]
      linear_combination (c * ⟪n, n⟫ ^ 2 * q / 2) * (-hq)
    rw [e]; exact mul_neg_of_neg_of_pos hc (by positivity)
  have flip : ∀ (l x y : ℝ³), ⟪l, x - y⟫ = -⟪l, y - x⟫ := fun l x y => by rw [← inner_neg_right, neg_sub]
  have loc : ∀ m ∈ Metric.sphere (0 : ℝ³) 1, ∀ᶠ p : ℝ × ℝ³ in 𝓝 ((0 : ℝ), m), ∀ x ∈ V, 0 < p.1 →
      ⟪p.2, u + p.1 • q • n⟫ = 0 → (∀ y ∈ V, ⟪p.2, y⟫ ≤ ⟪p.2, x⟫) →
      ⟪p.2, cross n (x - o)⟫ + p.1 * ⟪p.2, cross ω' (x - o) + k⟫ < 0 := by
    intro m hm
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    rw [eventually_all_finset]
    intro x hx
    have pos : ∀ g : ℝ × ℝ³ → ℝ, Continuous g → g (0, m) < 0 → ∀ᶠ p in 𝓝 ((0 : ℝ), m), g p < 0 :=
      fun g hg h0 => hg.continuousAt.eventually (gt_mem_nhds h0)
    by_cases hmu : ⟪m, u⟫ = 0
    swap
    · have hc : Continuous fun p : ℝ × ℝ³ => ⟪p.2, u + p.1 • q • n⟫ := by fun_prop
      exact (hc.continuousAt.eventually_ne (by simpa using hmu)).mono fun p hp _ h0 => absurd h0 hp
    by_cases hmax : ∀ y ∈ V, ⟪m, y⟫ ≤ ⟪m, x⟫
    swap
    · push Not at hmax
      obtain ⟨y, hy, hlt⟩ := hmax
      exact (pos (fun p => ⟪p.2, x⟫ - ⟪p.2, y⟫) (by fun_prop) (by simpa using hlt)).mono
        fun p hp _ _ hm => absurd (hm y hy) (by linarith only [hp])
    by_cases hmn : ∀ c : ℝ, m ≠ c • n
    · refine (pos (fun p => ⟪p.2, cross n (x - o)⟫ + p.1 * ⟪p.2, cross ω' (x - o) + k⟫) (by fun_prop) ?_).mono
        fun p hp _ _ _ => hp
      simpa using hturn m hmu hmn x hx hmax
    push Not at hmn
    obtain ⟨t, rfl⟩ := hmn
    have ht0 : t ≠ 0 := by rintro rfl; simp at hm0
    simp only [real_inner_smul_left] at hmax
    rcases lt_or_gt_of_ne ht0 with ht | ht
    · rcases hlow x hx fun w hw => (mul_le_mul_left_of_neg ht).1 (hmax w hw) with rfl | rfl
      · exact end_row hu hnu hd hcd hr hc1 (low_row t _ ht hcx)
      · exact end_row (s := r) hu hnu hc (by rw [flip, hcd, neg_zero]) (by rw [flip, hr, flip (cross u n) c]; ring)
          (by rw [flip]; linarith only [hd1]) (low_row t _ ht hdx)
    · rcases htop x hx fun w hw => le_of_mul_le_mul_left (hmax w hw) ht with rfl | rfl
      · exact end_row hu hnu hb hab hs ha1 (top_row t _ ht hax)
      · exact end_row (s := s) hu hnu ha (by rw [flip, hab, neg_zero]) (by rw [flip, hs, flip (cross u n) a]; ring)
          (by rw [flip]; linarith) (top_row t _ ht hbx)
  have ev := ((isCompact_sphere (0 : ℝ³) 1).eventually_forall_of_forall_eventually
    (P := fun ε m => ∀ x ∈ V, 0 < ε → ⟪m, u + ε • q • n⟫ = 0 → (∀ y ∈ V, ⟪m, y⟫ ≤ ⟪m, x⟫) →
      ⟪m, cross n (x - o)⟫ + ε * ⟪m, cross ω' (x - o) + k⟫ < 0) loc)
  obtain ⟨p₁, h1, p₂, h2, p₃, h3, hdet⟩ := ScreenAxis.exists_det_ne (o := o) hu hflat
    fun m hm hmn v hv hmax => Or.inr (hturn m hm hmn v hv hmax)
  have ev1 : ∀ᶠ ε : ℝ in 𝓝 0, u + ε • q • n ≠ 0 := by
    have hc : Continuous fun ε : ℝ => u + ε • q • n := by fun_prop
    exact hc.continuousAt.eventually_ne (by simpa using hu)
  have ev2 : ∀ᶠ ε : ℝ in 𝓝 0, det3 (p₂ - p₁) (p₃ - p₁) (u + ε • q • n) ≠ 0 := by
    have hc : Continuous fun ε : ℝ => det3 (p₂ - p₁) (p₃ - p₁) (u + ε • q • n) := by
      simp only [det3]; fun_prop
    exact hc.continuousAt.eventually_ne (by simpa using hdet)
  obtain ⟨ε, ⟨hε1, hε2, hε3⟩, hε⟩ := (((ev.and (ev1.and ev2)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine EdgeShadow.hasInwardMotion_of_normals (ω := n + ε • ω') (τ := ε • k - cross (n + ε • ω') o)
    hε2 h1 h2 h3 hε3 fun x hx m hm hw hmax => ?_
  have e : cross (n + ε • ω') x + (ε • k - cross (n + ε • ω') o) =
      cross n (x - o) + ε • (cross ω' (x - o) + k) := by
    ext i; fin_cases i <;> simp [cross] <;> ring
  rw [e, inner_add_right, real_inner_smul_right]
  exact hε1 m (by simpa using hm) x hx hε hw hmax

/-- If the points of `R` have positive depth and those of `L` negative depth, except for one point that is not in both sets, then a
whole interval of levels separates them. -/
theorem exists_level (V : Finset ℝ³) (R L : ℝ³ → Prop) (z : ℝ³ → ℝ) (o : ℝ³) (y₀ : ℝ) (hz : z o = 0)
    (hR : ∀ v ∈ V, R v → v = o ∨ 0 < z v) (hL : ∀ v ∈ V, L v → v = o ∨ z v < 0) (ho : ¬(R o ∧ L o)) :
    ∃ κ : ℝ, κ ≠ y₀ ∧ (∀ v ∈ V, R v → κ < z v) ∧ ∀ v ∈ V, L v → z v < κ := by
  wlog hRo : ¬R o generalizing R L z y₀
  · obtain ⟨κ, h1, h2, h3⟩ := this L R (fun v => -z v) (-y₀) (by simp [hz])
      (fun v hv h => (hL v hv h).imp id fun h => neg_pos.2 h) (fun v hv h => (hR v hv h).imp id fun h => neg_neg_iff_pos.2 h)
      (fun h => ho h.symm) (fun h => ho ⟨not_not.1 hRo, h⟩)
    exact ⟨-κ, fun h => h1 (by rw [← h, neg_neg]), fun v hv h => by linarith [h3 v hv h],
      fun v hv h => by linarith [h2 v hv h]⟩
  have ev : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ v ∈ V, R v → κ < z v := by
    refine (eventually_all_finset V).2 fun v hv => ?_
    by_cases h : R v
    · have h1 := (hR v hv h).resolve_left (by rintro rfl; exact hRo h)
      exact ((gt_mem_nhds h1).filter_mono nhdsWithin_le_nhds).mono fun κ hκ _ => hκ
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have ev1 : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ ≠ y₀ := by
    by_cases h : y₀ = 0
    · filter_upwards [self_mem_nhdsWithin] with κ hκ
      rw [h]; exact (show (0 : ℝ) < κ from hκ).ne'
    · exact (continuousAt_id.eventually_ne (Ne.symm h)).filter_mono nhdsWithin_le_nhds
  obtain ⟨κ, ⟨h1, h2⟩, h3⟩ := ((ev.and ev1).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have h3 : 0 < κ := h3
  refine ⟨κ, h2, h1, fun v hv h => ?_⟩
  rcases hL v hv h with rfl | h
  · rw [hz]; exact h3
  · exact h.trans h3

/-- A vertex that is extreme in a direction to the right and in a direction to the left is highest or lowest, and there is no other
vertex on its right or on its left at the same height. -/
theorem not_both {a b c d : ℝ³} (hu : u ≠ 0) (hn : n ≠ 0) (hnu : ⟪n, u⟫ = 0) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V)
    (htop : ∀ v ∈ V, (∀ w ∈ V, ⟪n, w⟫ ≤ ⟪n, v⟫) → v = a ∨ v = b)
    (hlow : ∀ v ∈ V, (∀ w ∈ V, ⟪n, v⟫ ≤ ⟪n, w⟫) → v = c ∨ v = d)
    (hab : ⟪n, b - a⟫ = 0) (hcd : ⟪n, d - c⟫ = 0)
    (hE : ⟪cross u n, b - a⟫ ≠ 0) (hE' : ⟪cross u n, d - c⟫ ≠ 0) (ho : o ∈ V) {m m' : ℝ³}
    (hmu : ⟪m, u⟫ = 0) (hmu' : ⟪m', u⟫ = 0) (h : 0 < ⟪m, cross u n⟫) (h' : ⟪m', cross u n⟫ < 0)
    (hmax : ∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, o⟫) (hmax' : ∀ w ∈ V, ⟪m', w⟫ ≤ ⟪m', o⟫) : False := by
  have hU := self_pos hu
  have hN := self_pos hn
  have hNU := mul_pos hN hU
  -- `m` and `m'` say on which side of `v` the vertex `w` is, if they have the same height
  have key : ∀ v w : ℝ³, ⟪n, w - v⟫ = 0 → ⟪cross u n, w - v⟫ ≠ 0 → ¬(⟪m, w⟫ ≤ ⟪m, v⟫ ∧ ⟪m', w⟫ ≤ ⟪m', v⟫) := by
    rintro v w h1 h2 ⟨h3, h4⟩
    have e := basis hnu m (w - v)
    have e' := basis hnu m' (w - v)
    rw [h1, hmu, inner_sub_right m] at e
    rw [h1, hmu', inner_sub_right m'] at e'
    have g1 := mul_nonneg hNU.le (sub_nonneg.2 h3)
    have g2 := mul_nonneg hNU.le (sub_nonneg.2 h4)
    rcases lt_or_gt_of_ne h2 with h5 | h5
    · linarith [mul_pos_of_neg_of_neg h' h5]
    · linarith [mul_pos h h5]
  have flip : ∀ (l x y : ℝ³), ⟪l, x - y⟫ = -⟪l, y - x⟫ := fun l x y => by rw [← inner_neg_right, neg_sub]
  have hoab : ¬(o = a ∨ o = b) := by
    rintro (rfl | rfl)
    · exact key o b hab hE ⟨hmax b hb, hmax' b hb⟩
    · exact key o a (by rw [flip, hab, neg_zero]) (by rw [flip]; exact neg_ne_zero.2 hE) ⟨hmax a ha, hmax' a ha⟩
  have hocd : ¬(o = c ∨ o = d) := by
    rintro (rfl | rfl)
    · exact key o d hcd hE' ⟨hmax d hd, hmax' d hd⟩
    · exact key o c (by rw [flip, hcd, neg_zero]) (by rw [flip]; exact neg_ne_zero.2 hE') ⟨hmax c hc, hmax' c hc⟩
  -- a positive combination of `m` and `m'` is vertical
  have comb : ∀ x : ℝ³, ⟪n, n⟫ * (-⟪m', cross u n⟫ * ⟪m, x⟫ + ⟪m, cross u n⟫ * ⟪m', x⟫) =
      (-⟪m', cross u n⟫ * ⟪m, n⟫ + ⟪m, cross u n⟫ * ⟪m', n⟫) * ⟪n, x⟫ := by
    intro x
    have e := basis hnu m x
    have e' := basis hnu m' x
    rw [hmu] at e
    rw [hmu'] at e'
    refine mul_left_cancel₀ hU.ne' ?_
    linear_combination (-⟪m', cross u n⟫) * e + ⟪m, cross u n⟫ * e'
  set C := -⟪m', cross u n⟫ * ⟪m, n⟫ + ⟪m, cross u n⟫ * ⟪m', n⟫
  have hC : ∀ w ∈ V, C * ⟪n, w⟫ ≤ C * ⟪n, o⟫ := by
    intro w hw
    rw [← comb, ← comb]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hmax w hw) (neg_nonneg.2 h'.le))
      (mul_le_mul_of_nonneg_left (hmax' w hw) h.le)) hN.le
  rcases lt_trichotomy C 0 with h0 | h0 | h0
  · exact hocd (hlow o ho fun w hw => (mul_le_mul_left_of_neg h0).1 (hC w hw))
  · have all : ∀ w ∈ V, ⟪m, w⟫ = ⟪m, o⟫ := by
      intro w hw
      have e1 := comb w
      have e2 := comb o
      rw [h0, zero_mul] at e1 e2
      have e1 := (mul_eq_zero.1 e1).resolve_left hN.ne'
      have e2 := (mul_eq_zero.1 e2).resolve_left hN.ne'
      by_contra hne
      have h1 := lt_of_le_of_ne (hmax w hw) hne
      linarith [mul_lt_mul_of_pos_left h1 (neg_pos.2 h'), mul_le_mul_of_nonneg_left (hmax' w hw) h.le]
    have e := basis hnu m (b - a)
    rw [hab, hmu, inner_sub_right m, all a ha, all b hb] at e
    exact mul_ne_zero h.ne' hE (by linarith)
  · exact hoab (htop o ho fun w hw => le_of_mul_le_mul_left (hC w hw) h0)

/-- **Two edges that are not parallel**, for the axis through `o`. -/
theorem hasInwardMotion_of_cross {a b c d : ℝ³} (hu : u ≠ 0) (hnu : ⟪n, u⟫ = 0)
    (hflat : ∃ v ∈ V, ∃ w ∈ V, ⟪n, v⟫ ≠ ⟪n, w⟫)
    (hturn : ∀ m : ℝ³, ⟪m, u⟫ = 0 → (∀ c : ℝ, m ≠ c • n) → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      v = o ∨ ⟪m, cross n (v - o)⟫ < 0)
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V)
    (hat : ∀ w ∈ V, ⟪n, w⟫ ≤ ⟪n, a⟫) (hcl : ∀ w ∈ V, ⟪n, c⟫ ≤ ⟪n, w⟫)
    (htop : ∀ v ∈ V, (∀ w ∈ V, ⟪n, w⟫ ≤ ⟪n, v⟫) → v = a ∨ v = b)
    (hlow : ∀ v ∈ V, (∀ w ∈ V, ⟪n, v⟫ ≤ ⟪n, w⟫) → v = c ∨ v = d)
    (hab : ⟪n, b - a⟫ = 0) (hcd : ⟪n, d - c⟫ = 0)
    (hE : ⟪cross u n, b - a⟫ ≠ 0) (hE' : ⟪cross u n, d - c⟫ ≠ 0) (hpar : cross (b - a) (d - c) ≠ 0) :
    HasInwardMotion V := by
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨v, _, w, _, h⟩ := hflat
    simp at h
  have hU := self_pos hu
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ⟪u, b - a⟫ = s * ⟪cross u n, b - a⟫ := ⟨_, (div_mul_cancel₀ _ hE).symm⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ⟪u, d - c⟫ = r * ⟪cross u n, d - c⟫ := ⟨_, (div_mul_cancel₀ _ hE').symm⟩
  have hsr : s ≠ r := by
    rintro rfl
    have h0 : ⟪cross u n, d - c⟫ • (b - a) - ⟪cross u n, b - a⟫ • (d - c) = 0 := by
      refine eq_zero_of_basis hu hn hnu ?_ ?_ ?_
      · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm u (b - a), hs,
          real_inner_comm u (d - c), hr]; ring
      · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm n (b - a), hab,
          real_inner_comm n (d - c), hcd]; ring
      · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (cross u n) (b - a),
          real_inner_comm (cross u n) (d - c)]
        ring
    have h1 : ⟪cross u n, d - c⟫ • cross (b - a) (d - c) = 0 := by
      have e : ⟪cross u n, d - c⟫ • cross (b - a) (d - c) =
          cross (⟪cross u n, d - c⟫ • (b - a) - ⟪cross u n, b - a⟫ • (d - c)) (d - c) := by
        generalize ⟪cross u n, d - c⟫ = p
        generalize ⟪cross u n, b - a⟫ = p'
        ext i; fin_cases i <;> simp [cross] <;> ring
      rw [e, h0]; ext i; fin_cases i <;> simp [cross]
    exact (smul_ne_zero hE' hpar) h1
  -- the crossing point
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, ⟪u, a - o⟫ + s * (x₀ - ⟪cross u n, a - o⟫) =
      ⟪u, c - o⟫ + r * (x₀ - ⟪cross u n, c - o⟫) := by
    refine ⟨(⟪u, c - o⟫ - r * ⟪cross u n, c - o⟫ - ⟪u, a - o⟫ + s * ⟪cross u n, a - o⟫) / (s - r), ?_⟩
    have := sub_ne_zero.2 hsr
    field_simp
    ring
  -- a better level
  obtain ⟨κ, hκ, hR, hL⟩ := exists_level V
    (fun v => ∃ m : ℝ³, ⟪m, u⟫ = 0 ∧ 0 < ⟪m, cross u n⟫ ∧ v ∈ V ∧ ∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫)
    (fun v => ∃ m : ℝ³, ⟪m, u⟫ = 0 ∧ ⟪m, cross u n⟫ < 0 ∧ v ∈ V ∧ ∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫)
    (fun v => ⟪u, v - o⟫) o (⟪u, a - o⟫ + s * (x₀ - ⟪cross u n, a - o⟫)) (by simp)
    (by
      rintro v hv ⟨m, hmu, hm, -, hmax⟩
      refine (hturn m hmu (fun c hc => ?_) v hv hmax).imp id fun h => ?_
      · rw [hc, real_inner_smul_left, side_n, mul_zero] at hm; exact lt_irrefl _ hm
      · have e := turn hnu m (v - o)
        rw [hmu] at e
        by_contra! h0
        linarith [mul_neg_of_pos_of_neg hU h, mul_nonneg hm.le (neg_nonneg.2 h0)])
    (by
      rintro v hv ⟨m, hmu, hm, -, hmax⟩
      refine (hturn m hmu (fun c hc => ?_) v hv hmax).imp id fun h => ?_
      · rw [hc, real_inner_smul_left, side_n, mul_zero] at hm; exact lt_irrefl _ hm
      · have e := turn hnu m (v - o)
        rw [hmu] at e
        by_contra! h0
        linarith [mul_neg_of_pos_of_neg hU h, mul_nonneg (neg_nonneg.2 hm.le) h0])
    (by
      rintro ⟨⟨m, hmu, hm, ho, hmax⟩, m', hmu', hm', -, hmax'⟩
      exact not_both hu hn hnu ha hb hc hd htop hlow hab hcd hE hE' ho hmu hmu' hm hm' hmax hmax')
  set o' : ℝ³ := o + (κ * (⟪u, u⟫)⁻¹) • u with ho'
  have hzo : ∀ v : ℝ³, ⟪u, v - o'⟫ = ⟪u, v - o⟫ - κ := by
    intro v
    rw [ho', ← sub_sub, inner_sub_right, real_inner_smul_right, mul_assoc, inv_mul_cancel₀ hU.ne', mul_one]
  have hxo : ∀ v : ℝ³, ⟪cross u n, v - o'⟫ = ⟪cross u n, v - o⟫ := by
    intro v
    rw [ho', ← sub_sub, inner_sub_right, real_inner_smul_right, side_u, mul_zero, sub_zero]
  have hturn' : ∀ m : ℝ³, ⟪m, u⟫ = 0 → (∀ c : ℝ, m ≠ c • n) → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      ⟪m, cross n (v - o')⟫ < 0 := by
    intro m hmu hmn v hv hmax
    have e := turn hnu m (v - o')
    rw [hmu, hzo] at e
    refine neg_of_mul_neg_right (a := ⟪u, u⟫) ?_ hU.le
    rcases lt_or_gt_of_ne (side_ne hu hn hnu hmu hmn) with h | h
    · have := hL v hv ⟨m, hmu, h, hv, hmax⟩
      linarith [mul_pos_of_neg_of_neg h (sub_neg.2 this)]
    · have := hR v hv ⟨m, hmu, h, hv, hmax⟩
      linarith [mul_pos h (sub_pos.2 this)]
  have hturnF := fun m hmu hmn v hv hmax => Or.inr (a := False) (hturn' m hmu hmn v hv hmax)
  have hb' : ⟪n, b⟫ = ⟪n, a⟫ := by rw [inner_sub_right] at hab; linarith
  have hd' : ⟪n, d⟫ = ⟪n, c⟫ := by rw [inner_sub_right] at hcd; linarith
  have flip : ∀ (l x y : ℝ³), ⟪l, x - y⟫ = -⟪l, y - x⟫ := fun l x y => by rw [← inner_neg_right, neg_sub]
  have top1 : ∀ v : ℝ³, (∀ y ∈ V, ⟪(1 : ℝ) • n, y⟫ ≤ ⟪(1 : ℝ) • n, v⟫) → ∀ y ∈ V, ⟪n, y⟫ ≤ ⟪n, v⟫ := by
    intro v h; simpa only [one_smul] using h
  have low1 : ∀ v : ℝ³, (∀ y ∈ V, ⟪(-1 : ℝ) • n, y⟫ ≤ ⟪(-1 : ℝ) • n, v⟫) → ∀ y ∈ V, ⟪n, v⟫ ≤ ⟪n, y⟫ := by
    intro v h y hy
    have := h y hy
    rw [real_inner_smul_left, real_inner_smul_left] at this; linarith
  refine hasInwardMotion_of_slopes (o := o') (x₀ := x₀) (z₀ := ⟪u, a - o⟫ + s * (x₀ - ⟪cross u n, a - o⟫) - κ)
    hu hnu hflat hturn' ha hb hc hd htop hlow hab hcd hs hr ?_ ?_ ?_ ?_ hsr (sub_ne_zero.2 hκ.symm)
    (by rw [hzo, hxo]; ring) (by rw [hzo, hxo, hx₀]; ring)
  · have := (end_depth hu hn hnu hturnF (c := 1) (neg_ne_zero.2 hE) ha (by simpa only [one_smul] using hat)
      fun w hw h => by
        rcases htop w hw (top1 w h) with rfl | rfl
        · simp
        · rw [flip _ a w]; nlinarith [mul_self_nonneg ⟪cross u n, w - a⟫]).resolve_left id
    linarith
  · exact (end_depth hu hn hnu hturnF (c := 1) hE hb (by simpa only [one_smul, hb'] using hat)
      fun w hw h => by
        rcases htop w hw (top1 w h) with rfl | rfl
        · exact mul_self_nonneg _
        · simp).resolve_left id
  · have := (end_depth hu hn hnu hturnF (c := -1) (neg_ne_zero.2 hE') hc
      (fun w hw => by rw [real_inner_smul_left, real_inner_smul_left]; linarith [hcl w hw])
      fun w hw h => by
        rcases hlow w hw (low1 w h) with rfl | rfl
        · simp
        · rw [flip _ c w]; nlinarith [mul_self_nonneg ⟪cross u n, w - c⟫]).resolve_left id
    linarith
  · exact (end_depth hu hn hnu hturnF (c := -1) hE' hd
      (fun w hw => by rw [real_inner_smul_left, real_inner_smul_left, hd']; linarith [hcl w hw])
      fun w hw h => by
        rcases hlow w hw (low1 w h) with rfl | rfl
        · exact mul_self_nonneg _
        · simp).resolve_left id

/-! ### Parallel edges, or an edge and a vertex -/

/-- The axis perpendicular to `f` on the screen, at the view `u + ε n`. -/
noncomputable def axis (u n f : ℝ³) (ε : ℝ) : ℝ³ := (-(⟪n, n⟫ * (⟪cross u n, f⟫)⁻¹)) • cross (u + ε • n) f

theorem axis_zero {f : ℝ³} (hu : u ≠ 0) (hn : n ≠ 0) (hnu : ⟪n, u⟫ = 0) (hf : ⟪n, f⟫ = 0)
    (hE : ⟪cross u n, f⟫ ≠ 0) : axis u n f 0 = n := by
  refine sub_eq_zero.1 (eq_zero_of_basis hu hn hnu ?_ ?_ ?_)
  · rw [axis, zero_smul, add_zero, inner_sub_left, real_inner_smul_left, hnu, show ⟪cross u f, u⟫ = 0 by coords]; ring
  · rw [axis, zero_smul, add_zero, inner_sub_left, real_inner_smul_left,
      show ⟪cross u f, n⟫ = -⟪cross u n, f⟫ by coords]
    field_simp; ring
  · have e : ⟪cross u f, cross u n⟫ = ⟪u, u⟫ * ⟪n, f⟫ - ⟪n, u⟫ * ⟪u, f⟫ := by coords
    rw [axis, zero_smul, add_zero, inner_sub_left, real_inner_smul_left, side_n, e, hf, hnu]; ring

theorem continuous_axis (u n f : ℝ³) : Continuous (axis u n f) := by
  have h : ∀ ε, axis u n f ε = (-(⟪n, n⟫ * (⟪cross u n, f⟫)⁻¹)) • (cross u f + ε • cross n f) := fun ε => by
    rw [axis]; congr 1; ext i; fin_cases i <;> simp [cross] <;> ring
  rw [show axis u n f = fun ε => _ from funext h]
  fun_prop

/-- An end `v` of the top or bottom side, after the tilt of the view and of the axis. The other end is `v + t f`. -/
theorem end_row' {f v : ℝ³} {t : ℝ} (hn : n ≠ 0)
    (hE : ⟪cross u n, f⟫ ≠ 0) (hw : v + t • f ∈ V) (hz : 0 < -(t * ⟪cross u n, f⟫) * ⟪u, v - o⟫) (m₀ : ℝ³) :
    ∀ᶠ p : ℝ × ℝ³ in 𝓝 ((0 : ℝ), m₀), ⟪p.2, u + p.1 • n⟫ = 0 → (∀ c : ℝ, p.2 ≠ c • axis u n f p.1) →
      (∀ y ∈ V, ⟪p.2, y⟫ ≤ ⟪p.2, v⟫) → ⟪p.2, cross (axis u n f p.1) (v - o)⟫ < 0 := by
  have hc : Continuous fun p : ℝ × ℝ³ => -(t * ⟪cross u n, f⟫) * ⟪u + p.1 • n, v - o⟫ := by fun_prop
  have hc' : Continuous fun p : ℝ × ℝ³ => cross (u + p.1 • n) f := by
    have h : ∀ ε : ℝ, cross (u + ε • n) f = cross u f + ε • cross n f := fun ε => by
      ext i; fin_cases i <;> simp [cross] <;> ring
    simp only [h]; fun_prop
  have h0 : cross u f ≠ 0 := by
    intro h
    have e : ⟪cross u n, f⟫ = -⟪cross u f, n⟫ := by coords
    rw [h, inner_zero_left, neg_zero] at e; exact hE e
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (a := 0) (by simpa only [zero_smul, add_zero] using hz)),
    hc'.continuousAt.eventually_ne (by simpa using h0)] with p hp hp' hpu hpn hmax
  obtain ⟨ε, m⟩ := p
  dsimp only at hp hp' hpu hpn hmax ⊢
  have hN := self_pos hn
  have hmf : ⟪m, f⟫ ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := eq_smul_cross hp' hpu h
    refine hpn (c * (-(⟪n, n⟫ * (⟪cross u n, f⟫)⁻¹))⁻¹) ?_
    rw [axis, smul_smul, mul_assoc, inv_mul_cancel₀ (neg_ne_zero.2 (mul_ne_zero hN.ne' (inv_ne_zero hE))), mul_one, hc]
  have h1 : t * ⟪m, f⟫ ≤ 0 := by
    have := hmax _ hw
    rw [inner_add_right, real_inner_smul_right] at this; linarith
  have e : ⟪m, cross (axis u n f ε) (v - o)⟫ =
      -(⟪n, n⟫ * (⟪cross u n, f⟫)⁻¹) * (⟪m, f⟫ * ⟪u + ε • n, v - o⟫) := by
    rw [axis, cross_smul_left, real_inner_smul_right, inner_cross_cross m _ f _ hpu]
  rw [e]
  set E := ⟪cross u n, f⟫
  set z := ⟪u + ε • n, v - o⟫
  have ht : t ≠ 0 := by intro h; rw [h, zero_mul, neg_zero, zero_mul] at hp; exact lt_irrefl _ hp
  have h2 : 0 < E * (⟪m, f⟫ * z) := by
    have hne : E * (⟪m, f⟫ * z) ≠ 0 := by
      have : z ≠ 0 := by intro h; rw [h, mul_zero] at hp; exact lt_irrefl _ hp
      exact mul_ne_zero hE (mul_ne_zero hmf this)
    refine lt_of_le_of_ne ?_ hne.symm
    by_contra! hc
    have ht2 : 0 < t ^ 2 := by positivity
    linarith only [mul_nonneg (neg_nonneg.2 h1) hp.le, mul_neg_of_pos_of_neg ht2 hc]
  have h3 : 0 < E⁻¹ * (⟪m, f⟫ * z) := by
    have e2 : E⁻¹ * (⟪m, f⟫ * z) = (E⁻¹) ^ 2 * (E * (⟪m, f⟫ * z)) := by field_simp
    rw [e2]; exact mul_pos (by have := inv_ne_zero hE; positivity) h2
  linarith only [mul_pos hN h3]

/-- **Two parallel edges, or an edge and a vertex.** The direction of the edges is `f`. -/
theorem hasInwardMotion_of_parallel {a c f : ℝ³} {t t' : ℝ} (hu : u ≠ 0) (hnu : ⟪n, u⟫ = 0)
    (hflat : ∃ v ∈ V, ∃ w ∈ V, ⟪n, v⟫ ≠ ⟪n, w⟫)
    (hturn : ∀ m : ℝ³, ⟪m, u⟫ = 0 → (∀ c : ℝ, m ≠ c • n) → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      v = o ∨ ⟪m, cross n (v - o)⟫ < 0)
    (ha : a ∈ V) (hb : a + t • f ∈ V) (hc : c ∈ V) (hd : c + t' • f ∈ V)
    (htop : ∀ v ∈ V, (∀ w ∈ V, ⟪n, w⟫ ≤ ⟪n, v⟫) → v = a ∨ v = a + t • f)
    (hlow : ∀ v ∈ V, (∀ w ∈ V, ⟪n, v⟫ ≤ ⟪n, w⟫) → v = c ∨ v = c + t' • f)
    (hac : ⟪n, a⟫ ≠ ⟪n, c⟫) (hf : ⟪n, f⟫ = 0) (hE : ⟪cross u n, f⟫ ≠ 0) : HasInwardMotion V := by
  classical
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hac
  have hf0 : f ≠ 0 := by rintro rfl; simp at hE
  have ax0 := axis_zero hu hn hnu hf hE
  have cax := continuous_axis u n f
  have ccr : ∀ x : ℝ³, Continuous fun p : ℝ × ℝ³ => cross (axis u n f p.1) x := fun x => by
    have h : Continuous fun y : ℝ³ => cross y x := by
      have e : ∀ y : ℝ³, cross y x = !₂[y 1 * x 2 - y 2 * x 1, y 2 * x 0 - y 0 * x 2, y 0 * x 1 - y 1 * x 0] :=
        fun y => rfl
      simp only [e]; fun_prop
    exact h.comp (cax.comp continuous_fst)
  -- the ends of the edges
  have ends : ∀ (c : ℝ) (v : ℝ³) (t : ℝ), v ∈ V → v ≠ o → (∀ w ∈ V, ⟪c • n, w⟫ ≤ ⟪c • n, v⟫) →
      (∀ x ∈ V, (∀ w ∈ V, ⟪c • n, w⟫ ≤ ⟪c • n, x⟫) → x = v ∨ x = v + t • f) →
      0 < -(t * ⟪cross u n, f⟫) * ⟪u, v - o⟫ := by
    intro c v t hv hvo hmax hset
    by_cases ht : t = 0
    · subst ht
      have hz : ∀ (κ : ℝ), ∀ w ∈ V, (∀ y ∈ V, ⟪c • n, y⟫ ≤ ⟪c • n, w⟫) → 0 ≤ κ * ⟪cross u n, v - w⟫ := by
        intro κ w hw h
        rcases hset w hw h with rfl | rfl <;> simp
      have h1 := (end_depth hu hn hnu hturn one_ne_zero hv hmax (hz _)).resolve_left hvo
      have h2 := (end_depth hu hn hnu hturn (neg_ne_zero.2 one_ne_zero) hv hmax (hz _)).resolve_left hvo
      linarith
    · refine (end_depth hu hn hnu hturn (neg_ne_zero.2 (mul_ne_zero ht hE)) hv hmax fun w hw h => ?_).resolve_left hvo
      rcases hset w hw h with rfl | rfl
      · simp
      · rw [sub_add_cancel_left, inner_neg_right, real_inner_smul_right]
        linarith only [mul_self_nonneg (t * ⟪cross u n, f⟫)]
  have loc : ∀ m ∈ Metric.sphere (0 : ℝ³) 1, ∀ᶠ p : ℝ × ℝ³ in 𝓝 ((0 : ℝ), m), ∀ x ∈ V,
      ⟪p.2, u + p.1 • n⟫ = 0 → (∀ c : ℝ, p.2 ≠ c • axis u n f p.1) → (∀ y ∈ V, ⟪p.2, y⟫ ≤ ⟪p.2, x⟫) →
      x = o ∨ ⟪p.2, cross (axis u n f p.1) (x - o)⟫ < 0 := by
    intro m hm
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    rw [eventually_all_finset]
    intro x hx
    have pos : ∀ g : ℝ × ℝ³ → ℝ, Continuous g → g (0, m) < 0 → ∀ᶠ p in 𝓝 ((0 : ℝ), m), g p < 0 :=
      fun g hg h0 => hg.continuousAt.eventually (gt_mem_nhds h0)
    by_cases hxo : x = o
    · exact Eventually.of_forall fun _ _ _ _ => Or.inl hxo
    by_cases hmu : ⟪m, u⟫ = 0
    swap
    · have hc : Continuous fun p : ℝ × ℝ³ => ⟪p.2, u + p.1 • n⟫ := by fun_prop
      exact (hc.continuousAt.eventually_ne (by simpa using hmu)).mono fun p hp h0 => absurd h0 hp
    by_cases hmax : ∀ y ∈ V, ⟪m, y⟫ ≤ ⟪m, x⟫
    swap
    · push Not at hmax
      obtain ⟨y, hy, hlt⟩ := hmax
      exact (pos (fun p => ⟪p.2, x⟫ - ⟪p.2, y⟫) (by fun_prop) (by simpa using hlt)).mono
        fun p hp _ _ hm => absurd (hm y hy) (by linarith)
    by_cases hmn : ∀ c : ℝ, m ≠ c • n
    · refine (pos (fun p => ⟪p.2, cross (axis u n f p.1) (x - o)⟫) (continuous_snd.inner (ccr _)) ?_).mono
        fun p hp _ _ _ => Or.inr hp
      simpa [ax0] using (hturn m hmu hmn x hx hmax).resolve_left hxo
    push Not at hmn
    obtain ⟨q, rfl⟩ := hmn
    have hq0 : q ≠ 0 := by rintro rfl; simp at hm0
    -- the other end
    obtain ⟨τ, hτ, hset⟩ : ∃ τ : ℝ, x + τ • f ∈ V ∧
        ∀ y ∈ V, (∀ w ∈ V, ⟪q • n, w⟫ ≤ ⟪q • n, y⟫) → y = x ∨ y = x + τ • f := by
      have two : ∀ (a : ℝ³) (t : ℝ), a ∈ V → a + t • f ∈ V →
          (∀ y ∈ V, (∀ w ∈ V, ⟪q • n, w⟫ ≤ ⟪q • n, y⟫) → y = a ∨ y = a + t • f) → ∃ τ : ℝ, x + τ • f ∈ V ∧
        ∀ y ∈ V, (∀ w ∈ V, ⟪q • n, w⟫ ≤ ⟪q • n, y⟫) → y = x ∨ y = x + τ • f := by
        intro a t ha hb h
        rcases h x hx hmax with rfl | rfl
        · exact ⟨t, hb, h⟩
        · have e : a + t • f + (-t) • f = a := by rw [neg_smul, add_neg_cancel_right]
          exact ⟨-t, by rwa [e], fun y hy hy' => by rw [e]; exact (h y hy hy').symm⟩
      rcases lt_or_gt_of_ne hq0 with hq | hq
      · exact two c t' hc hd fun y hy h => hlow y hy fun w hw => by
          have := h w hw
          rw [real_inner_smul_left, real_inner_smul_left] at this
          exact (mul_le_mul_left_of_neg hq).1 this
      · exact two a t ha hb fun y hy h => htop y hy fun w hw => by
          have := h w hw
          rw [real_inner_smul_left, real_inner_smul_left] at this
          exact le_of_mul_le_mul_left this hq
    exact (end_row' hn hE hτ (ends q x τ hx hxo hmax hset) _).mono fun p hp h1 h2 h3 => Or.inr (hp h1 h2 h3)
  have ev := ((isCompact_sphere (0 : ℝ³) 1).eventually_forall_of_forall_eventually
    (P := fun ε m => ∀ x ∈ V, ⟪m, u + ε • n⟫ = 0 → (∀ c : ℝ, m ≠ c • axis u n f ε) → (∀ y ∈ V, ⟪m, y⟫ ≤ ⟪m, x⟫) →
      x = o ∨ ⟪m, cross (axis u n f ε) (x - o)⟫ < 0) loc).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have ev0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have ev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, u + ε • n ≠ 0 := by
    have hc : Continuous fun ε : ℝ => u + ε • n := by fun_prop
    exact (hc.continuousAt.eventually_ne (by simpa using hu)).filter_mono nhdsWithin_le_nhds
  have lt_ev : ∀ x y : ℝ³, ⟪n, x⟫ < ⟪n, y⟫ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪axis u n f ε, x⟫ < ⟪axis u n f ε, y⟫ := by
    intro x y h
    exact ((cax.inner continuous_const).continuousAt.eventually_lt (cax.inner continuous_const).continuousAt
      (by simpa [ax0] using h)).filter_mono nhdsWithin_le_nhds
  have ev2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v ∈ V, (∀ w ∈ V, ⟪axis u n f ε, w⟫ ≤ ⟪axis u n f ε, v⟫) →
      v ∈ ({a, a + t • f} : Finset ℝ³) := by
    refine (eventually_all_finset V).2 fun v hv => ?_
    by_cases h : ∀ w ∈ V, ⟪n, w⟫ ≤ ⟪n, v⟫
    · exact Eventually.of_forall fun _ _ => by simpa using htop v hv h
    · push Not at h
      obtain ⟨w, hw, hlt⟩ := h
      exact (lt_ev v w hlt).mono fun ε hε h => absurd (h w hw) (not_le.2 hε)
  have ev3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v ∈ V, (∀ w ∈ V, ⟪axis u n f ε, v⟫ ≤ ⟪axis u n f ε, w⟫) →
      v ∈ ({c, c + t' • f} : Finset ℝ³) := by
    refine (eventually_all_finset V).2 fun v hv => ?_
    by_cases h : ∀ w ∈ V, ⟪n, v⟫ ≤ ⟪n, w⟫
    · exact Eventually.of_forall fun _ _ => by simpa using hlow v hv h
    · push Not at h
      obtain ⟨w, hw, hlt⟩ := h
      exact (lt_ev w v hlt).mono fun ε hε h => absurd (h w hw) (not_le.2 hε)
  have ev4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪axis u n f ε, a⟫ ≠ ⟪axis u n f ε, c⟫ := by
    rcases lt_or_gt_of_ne hac with h | h
    · exact (lt_ev _ _ h).mono fun _ h => h.ne
    · exact (lt_ev _ _ h).mono fun _ h => h.ne'
  -- the plane of the axis and one edge does not contain the other edge
  have ev5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪cross (cross (u + ε • n) f) f, a - c⟫ ≠ 0 := by
    have e : ∀ ε : ℝ, ⟪cross (cross (u + ε • n) f) f, a - c⟫ =
        ⟪cross (cross u f) f, a - c⟫ - ε * (⟪f, f⟫ * ⟪n, a - c⟫ - ⟪n, f⟫ * ⟪f, a - c⟫) := fun ε => by coords
    have hp : ⟪f, f⟫ * ⟪n, a - c⟫ ≠ 0 :=
      mul_ne_zero (self_pos hf0).ne' (by rw [inner_sub_right]; exact sub_ne_zero.2 hac)
    simp only [e, hf, zero_mul, sub_zero]
    by_cases h0 : ⟪cross (cross u f) f, a - c⟫ = 0
    · filter_upwards [ev0] with ε hε
      rw [h0, zero_sub, neg_ne_zero]
      exact mul_ne_zero hε.ne' hp
    · have hc : Continuous fun ε : ℝ => ⟪cross (cross u f) f, a - c⟫ - ε * (⟪f, f⟫ * ⟪n, a - c⟫) := by fun_prop
      exact (hc.continuousAt.eventually_ne (x := 0) (y := 0) (by rwa [zero_mul, sub_zero])).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨ε, h0, h1, h2, h3, h4, h5⟩ := (ev.and (ev1.and (ev2.and (ev3.and (ev4.and ev5))))).exists
  refine ScreenAxis.hasInwardMotion_of_screenAxis (A := {c, c + t' • f}) (B := {a, a + t • f}) (n := axis u n f ε)
    (o := o) h1 ⟨a, ha, c, hc, h4⟩ (fun m hmu hmn v hv hmax => ?_) (fun v hv h => Or.inl (h3 v hv h))
    (fun v hv h => Or.inl (h2 v hv h)) fun x hx y hy τ hxy => ?_
  · -- the direction `m` need not have length 1
    have hm : m ≠ 0 := by rintro rfl; exact hmn 0 (by simp)
    have hk : 0 < ‖m‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hm)
    refine (h0 (‖m‖⁻¹ • m) (by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hm)]) v hv
      (by rw [real_inner_smul_left, hmu, mul_zero]) (fun c' hc' => hmn (‖m‖ * c') ?_) fun y hy => ?_).imp id fun h => ?_
    · rw [mul_smul, ← hc', smul_inv_smul₀ (norm_ne_zero_iff.2 hm)]
    · rw [real_inner_smul_left, real_inner_smul_left]; exact mul_le_mul_of_nonneg_left (hmax y hy) hk.le
    · rw [real_inner_smul_left] at h; exact neg_of_mul_neg_right h hk.le
  · set φ := cross (cross (u + ε • n) f) f with hφ
    have hφf : ⟪φ, f⟫ = 0 := by rw [hφ]; coords
    have hφn : ⟪φ, axis u n f ε⟫ = 0 := by
      rw [axis, real_inner_smul_right, hφ, show ∀ z : ℝ³, ⟪cross z f, z⟫ = 0 from fun z => by coords, mul_zero]
    have e1 := MinimalityExtra.LevelLine.inner_eq_of_hull (φ := φ) (c := ⟪φ, c⟫) (fun v hv => by
      rcases mem_insert.1 hv with rfl | hv
      · rfl
      · rw [mem_singleton.1 hv, inner_add_right, real_inner_smul_right, hφf, mul_zero, add_zero]) hx
    have e2 := MinimalityExtra.LevelLine.inner_eq_of_hull (φ := φ) (c := ⟪φ, a⟫) (fun v hv => by
      rcases mem_insert.1 hv with rfl | hv
      · rfl
      · rw [mem_singleton.1 hv, inner_add_right, real_inner_smul_right, hφf, mul_zero, add_zero]) hy
    rw [← hxy, inner_add_right, real_inner_smul_right, hφn, mul_zero, add_zero, e1] at e2
    exact h5 (by rw [inner_sub_right, e2, sub_self])

/-! ### The theorem -/

/-- At most two lowest and at most two highest vertices, for an axis parallel to the screen. -/
theorem hasInwardMotion {a b c d : ℝ³} (hu : u ≠ 0) (hnu : ⟪n, u⟫ = 0)
    (hflat : ∃ v ∈ V, ∃ w ∈ V, ⟪n, v⟫ ≠ ⟪n, w⟫)
    (hturn : ∀ m : ℝ³, ⟪m, u⟫ = 0 → (∀ c : ℝ, m ≠ c • n) → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      v = o ∨ ⟪m, cross n (v - o)⟫ < 0)
    (hlow : ∀ v, (v ∈ V ∧ ∀ w ∈ V, ⟪n, v⟫ ≤ ⟪n, w⟫) ↔ v = c ∨ v = d)
    (htop : ∀ v, (v ∈ V ∧ ∀ w ∈ V, ⟪n, w⟫ ≤ ⟪n, v⟫) ↔ v = a ∨ v = b) : HasInwardMotion V := by
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨v, _, w, _, h⟩ := hflat
    simp at h
  obtain ⟨ha, hat⟩ := (htop a).2 (Or.inl rfl)
  obtain ⟨hb, hbt⟩ := (htop b).2 (Or.inr rfl)
  obtain ⟨hc, hcl⟩ := (hlow c).2 (Or.inl rfl)
  obtain ⟨hd, hdl⟩ := (hlow d).2 (Or.inr rfl)
  have htop' := fun v hv h => (htop v).1 ⟨hv, h⟩
  have hlow' := fun v hv h => (hlow v).1 ⟨hv, h⟩
  have hab : ⟪n, b - a⟫ = 0 := by rw [inner_sub_right]; linarith [hat b hb, hbt a ha]
  have hcd : ⟪n, d - c⟫ = 0 := by rw [inner_sub_right]; linarith [hcl d hd, hdl c hc]
  have hac : ⟪n, a⟫ ≠ ⟪n, c⟫ := by
    intro h
    obtain ⟨v, hv, w, hw, hvw⟩ := hflat
    exact hvw (by linarith [hat v hv, hcl v hv, hat w hw, hcl w hw])
  have hsetT : ∀ v, (v ∈ V ∧ ∀ w ∈ V, ⟪(1 : ℝ) • n, w⟫ ≤ ⟪(1 : ℝ) • n, v⟫) ↔ v = a ∨ v = b := by
    simpa only [one_smul] using htop
  have hsetL : ∀ v, (v ∈ V ∧ ∀ w ∈ V, ⟪(-1 : ℝ) • n, w⟫ ≤ ⟪(-1 : ℝ) • n, v⟫) ↔ v = c ∨ v = d := by
    simpa only [neg_smul, one_smul, inner_neg_left, neg_le_neg_iff] using hlow
  have eb : ∀ x y : ℝ³, x + (1 : ℝ) • (y - x) = y := fun x y => by rw [one_smul, add_sub_cancel]
  have ez : ∀ x y : ℝ³, x + (0 : ℝ) • y = x := fun x y => by rw [zero_smul, add_zero]
  by_cases h1 : a = b
  · subst h1
    by_cases h2 : c = d
    · -- one lowest and one highest vertex: both are `o`
      subst h2
      have one : ∀ (q : ℝ) (v : ℝ³), (∀ x, (x ∈ V ∧ ∀ w ∈ V, ⟪q • n, w⟫ ≤ ⟪q • n, x⟫) ↔ x = v ∨ x = v) → v = o := by
        intro q v h
        obtain ⟨hv, hmax⟩ := (h v).2 (Or.inl rfl)
        have hz : ∀ (κ : ℝ), ∀ w ∈ V, (∀ y ∈ V, ⟪q • n, y⟫ ≤ ⟪q • n, w⟫) → 0 ≤ κ * ⟪cross u n, v - w⟫ := by
          intro κ w hw h'
          rcases (h w).1 ⟨hw, h'⟩ with rfl | rfl <;> simp
        rcases end_depth hu hn hnu hturn one_ne_zero hv hmax (hz _) with h1 | h1
        · exact h1
        rcases end_depth hu hn hnu hturn (neg_ne_zero.2 one_ne_zero) hv hmax (hz _) with h2 | h2
        · exact h2
        · linarith
      exact absurd (by rw [one 1 a hsetT, one (-1) c hsetL]) hac
    · refine hasInwardMotion_of_parallel (a := a) (c := c) (f := d - c) (t := 0) (t' := 1) hu hnu hflat hturn ha
        (by rwa [ez]) hc (by rwa [eb]) ?_ ?_ hac hcd (edge_ne hu hn hnu hturn h2 hsetL)
      · rwa [ez]
      · rwa [eb]
  have hE := edge_ne hu hn hnu hturn h1 hsetT
  by_cases hpar : cross (b - a) (d - c) = 0
  · obtain ⟨t', ht'⟩ : ∃ t' : ℝ, d - c = t' • (b - a) := ⟨_, eq_smul_of_cross_eq_zero (sub_ne_zero.2 (Ne.symm h1)) hpar⟩
    have ed : c + t' • (b - a) = d := by rw [← ht', add_sub_cancel]
    refine hasInwardMotion_of_parallel (a := a) (c := c) (f := b - a) (t := 1) (t' := t') hu hnu hflat hturn ha
      (by rwa [eb]) hc (by rwa [ed]) ?_ ?_ hac hab hE
    · rwa [eb]
    · rwa [ed]
  have h2 : c ≠ d := by
    rintro rfl
    exact hpar (by rw [sub_self]; ext i; fin_cases i <;> simp [cross])
  exact hasInwardMotion_of_cross hu hnu hflat hturn ha hb hc hd hat hcl htop' hlow' hab hcd hE
    (edge_ne hu hn hnu hturn h2 hsetL) hpar

/-- If the axis is not parallel to the screen, it is a hinge. -/
theorem isLocallyRupert_of_hinge (hu : u ≠ 0) (hnu : ⟪n, u⟫ ≠ 0)
    (hflat : ∃ v ∈ V, ∃ w ∈ V, ⟪n, v⟫ ≠ ⟪n, w⟫)
    (hturn : ∀ m : ℝ³, ⟪m, u⟫ = 0 → (∀ c : ℝ, m ≠ c • n) → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      v = o ∨ ⟪m, cross n (v - o)⟫ < 0) : IsLocallyRupert V := by
  have hmn : ∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 → ∀ c : ℝ, m ≠ c • n := by
    rintro _ hm hmu c rfl
    rw [real_inner_smul_left] at hmu
    exact hm (by rw [(mul_eq_zero.1 hmu).resolve_right hnu, zero_smul])
  have c0 : ∀ a : ℝ³, cross a (o - o) = 0 := fun a => by ext i; fin_cases i <;> simp [cross]
  refine MinimalityExtra.hingeIsLocallyRupert V u o n hu ?_ fun m hm hmu v hv hmax =>
    (hturn m hmu (hmn m hm hmu) v hv hmax).imp (fun h => by rw [h]; exact c0 n) id
  by_contra! h0
  have h0 : ∀ v ∈ V, cross n (v - o) = 0 := h0
  have key : ∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) → v = o := fun m hm hmu v hv hmax =>
    (hturn m hmu (hmn m hm hmu) v hv hmax).resolve_right (by rw [h0 v hv, inner_zero_right]; exact lt_irrefl _)
  obtain ⟨m, hm, hmu⟩ := ScreenAxis.exists_perp u
  obtain ⟨v, hv, w, hw, hvw⟩ := hflat
  obtain ⟨x, hx, hxm⟩ := V.exists_max_image (fun y => ⟪m, y⟫) ⟨v, hv⟩
  obtain ⟨y, hy, hym⟩ := V.exists_max_image (fun y => ⟪-m, y⟫) ⟨v, hv⟩
  have ex := key m hm hmu x hx hxm
  have ey := key (-m) (neg_ne_zero.2 hm) (by rw [inner_neg_left, hmu, neg_zero]) y hy hym
  have all : ∀ z ∈ V, z = o := fun z hz => key m hm hmu z hz fun w hw => by
    have h1 := hxm w hw
    have h2 := hym z hz
    simp only [ex, ey, inner_neg_left] at h1 h2
    linarith
  exact hvw (by rw [all v hv, all w hw])

/-! ### Double normals -/

/-- If all vertices off the line `p + ℝ n` are in two opposite open right angles, then a vertex off the line on the outline is
deeper than the line on the right side, and less deep on the left side. -/
theorem quadrant_row {p : ℝ³} (hu : u ≠ 0) (hn : n ≠ 0) (hnu : ⟪n, u⟫ = 0)
    (hp : p ∈ convexHull ℝ (V : Set ℝ³)) (hq : p + n ∈ convexHull ℝ (V : Set ℝ³)) {m v : ℝ³}
    (h0 : 0 ≤ ⟪n, v - p⟫) (h1 : ⟪n, v - p⟫ ≤ ⟪n, n⟫) (hquad : 0 < ⟪cross u n, v - p⟫ * ⟪u, v - p⟫)
    (hmu : ⟪m, u⟫ = 0) (hme : ⟪m, cross u n⟫ ≠ 0) (hmax : ∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) :
    ⟪m, cross n (v - p)⟫ < 0 := by
  have hU := self_pos hu
  have hN := self_pos hn
  have k1 := EdgeShadow.le_of_mem_convexHull hp hmax
  have k2 := EdgeShadow.le_of_mem_convexHull hq hmax
  rw [inner_add_right] at k2
  have k3 : 0 ≤ ⟪m, v - p⟫ := by rw [inner_sub_right]; linarith
  have k4 : ⟪m, n⟫ ≤ ⟪m, v - p⟫ := by rw [inner_sub_right]; linarith
  have e := basis hnu m (v - p)
  have t := turn hnu m (v - p)
  rw [hmu] at e t
  set x := ⟪cross u n, v - p⟫
  set z := ⟪u, v - p⟫
  set γ := ⟪m, cross u n⟫
  have h2 : 0 ≤ γ * x := by
    have a1 := mul_nonneg (sub_nonneg.2 h1) k3
    have a2 := mul_nonneg h0 (sub_nonneg.2 k4)
    have := mul_nonneg hU.le (add_nonneg a1 a2)
    linarith
  have hx : x ≠ 0 := by intro h; rw [h, zero_mul] at hquad; exact lt_irrefl _ hquad
  have h3 : 0 < γ * x := lt_of_le_of_ne h2 (mul_ne_zero hme hx).symm
  have h4 : 0 < γ * z := by
    have : 0 < x ^ 2 * (γ * z) := by linarith [mul_pos h3 hquad]
    exact (mul_pos_iff_of_pos_left (by positivity)).1 this
  exact neg_of_mul_neg_right (a := ⟪u, u⟫) (by linarith) hU.le

/-- A linear function that is largest at an inner point of a segment is constant on it. -/
theorem eq_of_openSegment {a b x l : ℝ³} (hx : x ∈ openSegment ℝ a b) (ha : ⟪l, a⟫ ≤ ⟪l, x⟫) (hb : ⟪l, b⟫ ≤ ⟪l, x⟫) :
    ⟪l, a⟫ = ⟪l, x⟫ ∧ ⟪l, b⟫ = ⟪l, x⟫ := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at *
  have : s = 1 - t := by linarith
  subst this
  constructor <;> nlinarith

/-- **At most two lowest and at most two highest vertices.** -/
theorem isLocallyRupert {V : Finset ℝ³} {a b c d u n o : ℝ³}
    (hflat : ∃ v ∈ V, ∃ w ∈ V, ⟪n, v⟫ ≠ ⟪n, w⟫)
    (hturn : ∀ m : ℝ³, ⟪m, u⟫ = 0 → (∀ c : ℝ, m ≠ c • n) → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      v = o ∨ ⟪m, cross n (v - o)⟫ < 0)
    (hlow : ∀ v, (v ∈ V ∧ ∀ w ∈ V, ⟪n, v⟫ ≤ ⟪n, w⟫) ↔ v = c ∨ v = d)
    (htop : ∀ v, (v ∈ V ∧ ∀ w ∈ V, ⟪n, w⟫ ≤ ⟪n, v⟫) ↔ v = a ∨ v = b) : IsLocallyRupert V := by
  -- if `u = 0`, then every view is good
  wlog hu : u ≠ 0 generalizing u
  · rw [not_not.1 hu] at hturn
    obtain ⟨u', hu', -⟩ := ScreenAxis.exists_perp 0
    exact this (u := u') (fun m _ => hturn m (inner_zero_right _)) hu'
  by_cases hnu : ⟪n, u⟫ = 0
  · exact (hasInwardMotion hu hnu hflat hturn hlow htop).isLocallyRupert
  · exact isLocallyRupert_of_hinge hu hnu hflat hturn

/-- **A double normal with all other vertices in two opposite open right angles.** The double normal goes from `p` to `p + n`. -/
theorem isLocallyRupert_of_doubleNormal {V : Finset ℝ³} {a b c d p n u : ℝ³}
    (hnu : ⟪n, u⟫ = 0) (hoff : ∃ v ∈ V, cross n (v - p) ≠ 0)
    (hlow : ∀ v, (v ∈ V ∧ ∀ w ∈ V, ⟪n, v⟫ ≤ ⟪n, w⟫) ↔ v = c ∨ v = d)
    (htop : ∀ v, (v ∈ V ∧ ∀ w ∈ V, ⟪n, w⟫ ≤ ⟪n, v⟫) ↔ v = a ∨ v = b)
    (hp : p ∈ openSegment ℝ c d) (hq : p + n ∈ openSegment ℝ a b)
    (hquad : ∀ v ∈ V, cross n (v - p) ≠ 0 → 0 < ⟪cross u n, v - p⟫ * ⟪u, v - p⟫) :
    IsLocallyRupert V := by
  obtain ⟨q, hqn⟩ : ∃ q, p + n = q := ⟨_, rfl⟩
  rw [hqn] at hq
  have hn : q - p = n := by rw [← hqn, add_sub_cancel_left]
  obtain ⟨v₀, hv₀, hoff₀⟩ := hoff
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hquad v₀ hv₀ hoff₀
    simp at this
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hoff₀ (by ext i; fin_cases i <;> simp [cross])
  have hN := self_pos hn0
  obtain ⟨ha, hat⟩ := (htop a).2 (Or.inl rfl)
  obtain ⟨hb, hbt⟩ := (htop b).2 (Or.inr rfl)
  obtain ⟨hc, hcl⟩ := (hlow c).2 (Or.inl rfl)
  obtain ⟨hd, hdl⟩ := (hlow d).2 (Or.inr rfl)
  have sub : ∀ x ∈ V, ∀ y ∈ V, openSegment ℝ x y ⊆ convexHull ℝ (V : Set ℝ³) := fun x hx y hy =>
    (openSegment_subset_segment ℝ x y).trans (segment_subset_convexHull hx hy)
  have hpV := sub c hc d hd hp
  have hqV := sub a ha b hb hq
  -- the heights
  have hp1 : ∀ w ∈ V, ⟪n, p⟫ ≤ ⟪n, w⟫ := by
    intro w hw
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have e : s * ⟪n, w⟫ + t * ⟪n, w⟫ = ⟪n, w⟫ := by rw [← add_mul, hst, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hcl w hw) hs.le, mul_le_mul_of_nonneg_left (hdl w hw) ht.le]
  have hq1 : ∀ w ∈ V, ⟪n, w⟫ ≤ ⟪n, q⟫ := by
    intro w hw
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have e : s * ⟪n, w⟫ + t * ⟪n, w⟫ = ⟪n, w⟫ := by rw [← add_mul, hst, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hat w hw) hs.le, mul_le_mul_of_nonneg_left (hbt w hw) ht.le]
  have hqp : ⟪n, q⟫ = ⟪n, p⟫ + ⟪n, n⟫ := by rw [← hqn, inner_add_right]
  have hcp : ⟪n, c⟫ = ⟪n, p⟫ := le_antisymm (by
    have := EdgeShadow.le_of_mem_convexHull (n := -n) (m := -⟪n, c⟫) hpV fun z hz => by
      rw [inner_neg_left]; linarith [hcl z hz]
    rw [inner_neg_left] at this; linarith) (hp1 c hc)
  have hdp : ⟪n, d⟫ = ⟪n, p⟫ := by linarith [hcl d hd, hdl c hc]
  have haq : ⟪n, a⟫ = ⟪n, q⟫ := le_antisymm (hq1 a ha) (EdgeShadow.le_of_mem_convexHull hqV hat)
  have hbq : ⟪n, b⟫ = ⟪n, q⟫ := by linarith [hat b hb, hbt a ha]
  have h0 : ∀ v ∈ V, 0 ≤ ⟪n, v - p⟫ := fun v hv => by rw [inner_sub_right]; linarith [hp1 v hv]
  have h1 : ∀ v ∈ V, ⟪n, v - p⟫ ≤ ⟪n, n⟫ := fun v hv => by rw [inner_sub_right]; linarith [hq1 v hv]
  -- a vertex on the line, and not at an end of the segment, is not on the outline in a sideways direction
  have line : ∀ x : ℝ³, cross n (x - p) = 0 → x = p + (⟪n, x - p⟫ * (⟪n, n⟫)⁻¹) • n := by
    intro x hx
    have h := eq_smul_of_cross_eq_zero hn0 hx
    rw [real_inner_comm, div_eq_mul_inv] at h
    rw [← h, add_sub_cancel]
  have offline : ∀ x y p' : ℝ³, x ≠ y → p' ∈ openSegment ℝ x y → ⟪n, x⟫ = ⟪n, p'⟫ → cross n (p' - p) = 0 →
      cross n (x - p) ≠ 0 := by
    intro x y p' hxy hp' h1 h2 h3
    have e : x = p' := by
      rw [line x h3, line p' h2, inner_sub_right, inner_sub_right, h1]
    obtain ⟨s, t, hs, ht, hst, h⟩ := hp'
    rw [← e] at h
    have hs' : s = 1 - t := by linarith
    have h4 : t • (y - x) = 0 := by
      have : t • (y - x) = (s • x + t • y) - x := by rw [hs', smul_sub, sub_smul, one_smul]; abel
      rw [this, h, sub_self]
    exact hxy (sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_left ht.ne')).symm
  have cp : cross n (p - p) = 0 := by ext i; fin_cases i <;> simp [cross]
  have cq : cross n (q - p) = 0 := by rw [hn]; exact cross_self n
  -- an inner point of an edge is not extreme in a sideways direction
  have inner_pt : ∀ x y p' : ℝ³, x ∈ V → y ∈ V → x ≠ y → p' ∈ openSegment ℝ x y → ⟪n, x⟫ = ⟪n, p'⟫ → ⟪n, y⟫ = ⟪n, p'⟫ →
      cross n (p' - p) = 0 → ⟪cross u n, p' - p⟫ = 0 → ∀ m : ℝ³, ⟪m, u⟫ = 0 → ⟪m, cross u n⟫ ≠ 0 →
      ¬(∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, p'⟫) := by
    intro x y p' hx hy hxy hp' h1 h2 h3 h4 m hmu hme hmax
    have h5 := (eq_of_openSegment hp' (hmax x hx) (hmax y hy)).1
    have e := basis hnu m (x - p')
    rw [inner_sub_right m, inner_sub_right n, h5, h1, hmu] at e
    have e1 : ⟪cross u n, x - p'⟫ = 0 := by
      refine (mul_eq_zero.1 (?_ : ⟪m, cross u n⟫ * _ = 0)).resolve_left hme
      linarith
    have e2 := hquad x hx (offline x y p' hxy hp' h1 h3)
    have e3 : x - p = (x - p') + (p' - p) := by abel
    rw [e3, inner_add_right, e1, h4] at e2
    simp at e2
  have xp : ⟪cross u n, p - p⟫ = 0 := by simp
  have xq : ⟪cross u n, q - p⟫ = 0 := by rw [hn]; exact side_n' u n
  -- on the line, an extreme vertex is `p` or `q`, or both of them are extreme
  have online : ∀ m : ℝ³, ∀ v ∈ V, cross n (v - p) = 0 → (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) → v = p ∨ v = q ∨
      ((∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, p⟫) ∧ ∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, q⟫) := by
    intro m v hv hv0 hmax
    have ev := line v hv0
    set τ := ⟪n, v - p⟫ * (⟪n, n⟫)⁻¹ with hτ
    have t0 : 0 ≤ τ := mul_nonneg (h0 v hv) (inv_pos.2 hN).le
    have t1 : τ ≤ 1 := by
      rw [hτ, ← div_eq_mul_inv, div_le_one hN]; exact h1 v hv
    rcases t0.eq_or_lt with h | t0
    · left; rw [ev, ← h, zero_smul, add_zero]
    rcases t1.eq_or_lt with h | t1
    · right; left; rw [ev, h, one_smul, hqn]
    right; right
    have k1 := EdgeShadow.le_of_mem_convexHull hpV hmax
    have k2 := EdgeShadow.le_of_mem_convexHull hqV hmax
    have k3 : ⟪m, v⟫ = ⟪m, p⟫ + τ * ⟪m, n⟫ := by rw [ev, inner_add_right, real_inner_smul_right]
    rw [← hqn, inner_add_right] at k2 ⊢
    have k4 : ⟪m, n⟫ = 0 := by
      apply le_antisymm
      · by_contra! h; nlinarith only [t1, k2, k3, h]
      · by_contra! h; nlinarith only [t0, k1, k3, h]
    rw [k4, mul_zero, add_zero] at k3
    rw [k4, add_zero, ← k3]
    exact ⟨hmax, hmax⟩
  have hflat : ∃ v ∈ V, ∃ w ∈ V, ⟪n, v⟫ ≠ ⟪n, w⟫ := ⟨c, hc, a, ha, by rw [hcp, haq, hqp]; linarith⟩
  -- the turn about the axis, if the axis has at most one vertex on the outline
  have main : ∀ o : ℝ³, (o = p ∨ o = q) → (∀ m : ℝ³, ⟪m, u⟫ = 0 → ⟪m, cross u n⟫ ≠ 0 → ∀ v ∈ V,
      cross n (v - p) = 0 → (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) → v = o) → IsLocallyRupert V := by
    intro o ho h
    refine isLocallyRupert (u := u) (o := o) hflat (fun m hmu hmn v hv hmax => ?_) hlow htop
    have hme := side_ne hu0 hn0 hnu hmu hmn
    by_cases hv0 : cross n (v - p) = 0
    · exact Or.inl (h m hmu hme v hv hv0 hmax)
    · right
      have e : cross n (v - o) = cross n (v - p) := by
        rcases ho with rfl | rfl
        · rfl
        · have e1 : cross n (v - p) = cross n (v - o) + cross n (o - p) := by
            ext i; fin_cases i <;> simp [cross] <;> ring
          rw [e1, cq, add_zero]
      rw [e]
      exact quadrant_row hu0 hn0 hnu hpV (by rwa [hqn]) (h0 v hv) (h1 v hv) (hquad v hv hv0) hmu hme hmax
  by_cases hcd : c = d
  · by_cases hab : a = b
    · -- two vertices
      subst hcd hab
      rw [openSegment_same, Set.mem_singleton_iff] at hp hq
      subst hp hq
      refine MinimalityExtra.widestPairIsLocallyRupert V p q u 1 hc ha hu0 (by rw [hn, real_inner_comm]; exact hnu) ⟨v₀, hv₀, by rw [hn]; exact hoff₀⟩
        (fun v hv hv0 => ?_) fun m _ _ v hv _ => ?_
      · rw [hn] at hv0 ⊢
        have n1 : v ≠ p := by rintro rfl; exact hv0 cp
        have n2 : v ≠ q := by rintro rfl; exact hv0 cq
        constructor
        · rw [inner_sub_right, sub_pos]
          by_contra! h
          exact n1 (or_self_iff.1 ((hlow v).1 ⟨hv, fun w hw => h.trans (hp1 w hw)⟩))
        · rw [inner_sub_right, sub_neg]
          by_contra! h
          exact n2 (or_self_iff.1 ((htop v).1 ⟨hv, fun w hw => (hq1 w hw).trans h⟩))
      · rw [hn, one_mul]
        exact or_iff_not_imp_left.2 (hquad v hv)
    · refine main p (Or.inl rfl) fun m hmu hme v hv hv0 hmax => ?_
      have hno := inner_pt a b q ha hb hab hq haq hbq cq xq m hmu hme
      rcases online m v hv hv0 hmax with h | rfl | h
      · exact h
      · exact absurd hmax hno
      · exact absurd h.2 hno
  · refine main q (Or.inr rfl) fun m hmu hme v hv hv0 hmax => ?_
    have hno := inner_pt c d p hc hd hcd hp hcp hdp cp xp m hmu hme
    rcases online m v hv hv0 hmax with rfl | h | h
    · exact absurd hmax hno
    · exact h
    · exact absurd h.1 hno

/-! ### An example with crossing edges -/

/-- Six points. The two highest and the two lowest ones span edges that cross if we look along the third axis. -/
noncomputable def crossing : Finset ℝ³ :=
  {!₂[-1, -2, 1], !₂[1, 2, 1], !₂[-2, -1, -1], !₂[2, 1, -1], !₂[3, 1, 0], !₂[-3, -1, 0]}

theorem mem_crossing (v : ℝ³) : v ∈ crossing ↔ v = !₂[-1, -2, 1] ∨ v = !₂[1, 2, 1] ∨ v = !₂[-2, -1, -1] ∨
    v = !₂[2, 1, -1] ∨ v = !₂[3, 1, 0] ∨ v = !₂[-3, -1, 0] := by
  simp [crossing]

theorem inner_coords (x y : ℝ³) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by coords

theorem forall_crossing (P : ℝ³ → Prop) : (∀ v ∈ crossing, P v) ↔ P !₂[-1, -2, 1] ∧ P !₂[1, 2, 1] ∧ P !₂[-2, -1, -1] ∧
    P !₂[2, 1, -1] ∧ P !₂[3, 1, 0] ∧ P !₂[-3, -1, 0] := by
  simp only [mem_crossing, forall_eq_or_imp, forall_eq]

theorem crossing_turn (m : ℝ³) (hmu : ⟪m, !₂[0, 1, 0]⟫ = 0) (hmn : ∀ c : ℝ, m ≠ c • !₂[0, 0, 1]) :
    ∀ v ∈ crossing, (∀ w ∈ crossing, ⟪m, w⟫ ≤ ⟪m, v⟫) → v = 0 ∨ ⟪m, cross !₂[0, 0, 1] (v - 0)⟫ < 0 := by
  have h1 : m 1 = 0 := by simpa [inner_coords] using hmu
  have h0 : m 0 ≠ 0 := fun h0 => hmn (m 2) (by ext i; fin_cases i <;> simp [h0, h1])
  rw [forall_crossing]
  simp only [forall_crossing, inner_coords, h1, cross]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro ⟨h2, h3, h4, h5, h6, h7⟩ <;> right <;> simp at * <;>
    rcases lt_or_gt_of_ne h0 with h | h <;> linarith

/-- The new theorem applies to the example. -/
theorem isLocallyRupert_crossing : IsLocallyRupert crossing := by
  refine isLocallyRupert (a := !₂[-1, -2, 1]) (b := !₂[1, 2, 1]) (c := !₂[-2, -1, -1]) (d := !₂[2, 1, -1])
    (u := !₂[0, 1, 0]) (n := !₂[0, 0, 1]) (o := 0) ⟨!₂[-1, -2, 1], by simp [mem_crossing], !₂[3, 1, 0], by simp [mem_crossing],
      by simp [inner_coords]⟩ crossing_turn (fun v => ⟨?_, ?_⟩) fun v => ⟨?_, ?_⟩
  · rintro ⟨hv, h⟩
    rw [forall_crossing] at h
    rcases (mem_crossing v).1 hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [inner_coords] at h ⊢ <;> linarith
  · rintro (rfl | rfl) <;> refine ⟨by simp [mem_crossing], ?_⟩ <;> rw [forall_crossing] <;> simp [inner_coords]
  · rintro ⟨hv, h⟩
    rw [forall_crossing] at h
    rcases (mem_crossing v).1 hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [inner_coords] at h ⊢ <;> linarith
  · rintro (rfl | rfl) <;> refine ⟨by simp [mem_crossing], ?_⟩ <;> rw [forall_crossing] <;> simp [inner_coords]

/-- `ScreenAxisIsLocallyRupert` does not apply to the example at this view and this direction `n`: Whatever `A`, `B` and `o` are, its last
hypothesis is false if the two before it are true. -/
theorem not_separated_crossing (A B : Finset ℝ³) (o : ℝ³)
    (hlow : ∀ v ∈ crossing, (∀ w ∈ crossing, ⟪!₂[0, 0, 1], v⟫ ≤ ⟪!₂[0, 0, 1], w⟫) →
      v ∈ A ∨ (v ≠ o ∧ ∃ t : ℝ, 0 < t ∧ v + t • !₂[0, 1, 0] ∈ convexHull ℝ (crossing : Set ℝ³)))
    (htop : ∀ v ∈ crossing, (∀ w ∈ crossing, ⟪!₂[0, 0, 1], w⟫ ≤ ⟪!₂[0, 0, 1], v⟫) →
      v ∈ B ∨ (v ≠ o ∧ ∃ t : ℝ, 0 < t ∧ v - t • !₂[0, 1, 0] ∈ convexHull ℝ (crossing : Set ℝ³))) :
    ¬∀ x ∈ convexHull ℝ (A : Set ℝ³), ∀ y ∈ convexHull ℝ (B : Set ℝ³), ∀ t : ℝ, x + t • !₂[0, 0, 1] ≠ y := by
  have L : ∀ v : ℝ³, v = !₂[-2, -1, -1] ∨ v = !₂[2, 1, -1] → v ∈ A := by
    intro v hv
    refine (hlow v ?_ ?_).resolve_right ?_
    · rcases hv with rfl | rfl <;> simp [mem_crossing]
    · rcases hv with rfl | rfl <;> rw [forall_crossing] <;> simp [inner_coords]
    · rintro ⟨-, t, ht, h⟩
      have := EdgeShadow.le_of_mem_convexHull (n := !₂[-1, 2, -2]) (m := 2) h
        (by rw [forall_crossing]; simp [inner_coords]; norm_num)
      rcases hv with rfl | rfl <;> simp [inner_coords] at this <;> linarith
  have T : ∀ v : ℝ³, v = !₂[-1, -2, 1] ∨ v = !₂[1, 2, 1] → v ∈ B := by
    intro v hv
    refine (htop v ?_ ?_).resolve_right ?_
    · rcases hv with rfl | rfl <;> simp [mem_crossing]
    · rcases hv with rfl | rfl <;> rw [forall_crossing] <;> simp [inner_coords]
    · rintro ⟨-, t, ht, h⟩
      have := EdgeShadow.le_of_mem_convexHull (n := !₂[2, -1, 6]) (m := 6) h
        (by rw [forall_crossing]; simp [inner_coords]; norm_num)
      rcases hv with rfl | rfl <;> simp [inner_coords] at this <;> linarith
  have mid : ∀ (S : Finset ℝ³) (x y z : ℝ³), x ∈ S → y ∈ S → z = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y →
      z ∈ convexHull ℝ (S : Set ℝ³) := fun S x y z hx hy h =>
    segment_subset_convexHull hx hy ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, h.symm⟩
  intro h
  refine h !₂[0, 0, -1] (mid A _ _ _ (L _ (Or.inl rfl)) (L _ (Or.inr rfl)) ?_)
    !₂[0, 0, 1] (mid B _ _ _ (T _ (Or.inl rfl)) (T _ (Or.inr rfl)) ?_) 2 ?_
  all_goals ext i; fin_cases i <;> simp; norm_num

end Minimality.EdgeSlab
