module

public import MinimalityExtra.ReciprocalPair
public import MinimalityExtra.AnEdgeAndOneMoreView

/-!
# Seven points in the coordinates of a common point of three planes, and their outlines

The origin is the common point `C` of the planes `B j`, `B k`, `A i`. The solid has the points `I`, `J`, `K`, `X = a J + u K`, `Y = b I + v K`, `Z = p I + q J`, and the tip `c₁ I + c₂ J + c₃ K`. They have the indices `0` to `6`.

- `Nums`, `Nums.Good`: the numbers, and the inequalities from the faces.
- `outline_ev`: an outline next to a view `r`, tilted by `d`, from the signs of determinants of the numbers.
- `side_*`: the sides of the outlines next to the edge from `K` to `X`. `ck_*`: the sides next to the view `K`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TiePair

open MinimalityExtra.LeverPentagon (S locallyRupert_of_outline)
open MinimalityExtra.EdgeRow (outline_of_sign)

/-- The coefficients of the points. -/
structure Nums where
  (a b u v p q c₁ c₂ c₃ : ℝ)

variable (N : Nums) {P : Fin 3 → ℝ³} {r d : Fin 3 → ℝ}

/-- The coordinates of the seven points. -/
noncomputable def Nums.e : Fin 7 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, N.a, N.u], ![N.b, 0, N.v], ![N.p, N.q, 0], ![N.c₁, N.c₂, N.c₃]]

/-- The vector with the coordinates `r`. -/
noncomputable def vec (P : Fin 3 → ℝ³) (r : Fin 3 → ℝ) : ℝ³ := r 0 • P 0 + r 1 • P 1 + r 2 • P 2

/-- The seven points. -/
noncomputable def pt (P : Fin 3 → ℝ³) (i : Fin 7) : ℝ³ := vec P (N.e i)

/-- The inequalities from the faces. The second one is only for `a = 1`, so it is not here. -/
structure Nums.Good : Prop where
  a : 0 < N.a
  b : 0 < N.b
  u : 0 < N.u
  v : 0 < N.v
  p : 0 < N.p
  q : 0 < N.q
  c₁ : 0 < N.c₁
  c₂ : 0 < N.c₂
  c₃ : 0 < N.c₃
  sum : N.c₁ + N.c₂ + N.c₃ < 1
  pq : 1 < N.p + N.q
  low : N.p * (1 - N.v) * N.a + N.q * (1 - N.u) * N.b < N.a * N.b

/-- The determinant of `B - A`, `C - A`, `r`. -/
def cdet (A B C r : Fin 3 → ℝ) : ℝ :=
  ((B 1 - A 1) * (C 2 - A 2) - (B 2 - A 2) * (C 1 - A 1)) * r 0 + ((B 2 - A 2) * (C 0 - A 0) - (B 0 - A 0) * (C 2 - A 2)) * r 1 + ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) * r 2

/-- `m₀ + τ m₁` is positive for small positive `τ`. -/
def Lex (m₀ m₁ : ℝ) : Prop := 0 < m₀ ∨ m₀ = 0 ∧ 0 < m₁

/-- All other points are on the left of the line from `s` to `t` in the view `r`, tilted by `d`. -/
def Side (r d : Fin 3 → ℝ) (s t : Fin 7) : Prop := ∀ j, j ≠ s → j ≠ t → Lex (cdet (N.e s) (N.e t) (N.e j) r) (cdet (N.e s) (N.e t) (N.e j) d)

variable {N}

theorem Lex.ev {m₀ m₁ : ℝ} (h : Lex m₀ m₁) : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < m₀ + τ * m₁ := by
  rcases h with h | ⟨h, h'⟩
  · refine nhdsWithin_le_nhds ?_
    have c : Continuous fun τ : ℝ => m₀ + τ * m₁ := by fun_prop
    exact c.continuousAt.eventually_const_lt (by simpa using h)
  · filter_upwards [self_mem_nhdsWithin] with τ h0
    rw [h, zero_add]; exact mul_pos h0 h'

theorem S_eq (τ : ℝ) (i j k : Fin 7) : S (pt N P) (vec P r + τ • vec P d) i j k = det3 (P 0) (P 1) (P 2) * (cdet (N.e i) (N.e j) (N.e k) r + τ * cdet (N.e i) (N.e j) (N.e k) d) := by
  simp only [S, pt, vec, det3, cdet, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem vec_ne (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (hr : ∃ i, r i ≠ 0) : vec P r ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := hr
  have c : ∀ l : Fin 3, r 0 * P 0 l + r 1 * P 1 l + r 2 * P 2 l = 0 := fun l => by
    have := congrArg (fun z : ℝ³ => z l) h
    simpa [vec] using this
  refine mul_ne_zero hi hD ?_
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  fin_cases i <;> simp only [det3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (P 1 1 * P 2 2 - P 1 2 * P 2 1) * c0 + (P 1 2 * P 2 0 - P 1 0 * P 2 2) * c1 + (P 1 0 * P 2 1 - P 1 1 * P 2 0) * c2
  · linear_combination (P 2 1 * P 0 2 - P 2 2 * P 0 1) * c0 + (P 2 2 * P 0 0 - P 2 0 * P 0 2) * c1 + (P 2 0 * P 0 1 - P 2 1 * P 0 0) * c2
  · linear_combination (P 0 1 * P 1 2 - P 0 2 * P 1 1) * c0 + (P 0 2 * P 1 0 - P 0 0 * P 1 2) * c1 + (P 0 0 * P 1 1 - P 0 1 * P 1 0) * c2

theorem tends (V D : ℝ³) : Tendsto (fun τ : ℝ => V + τ • D) (𝓝[>] 0) (𝓝 V) := by
  have c : Continuous fun τ : ℝ => V + τ • D := by fun_prop
  simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **An outline for all small tilts**, from the signs of the numbers. -/
theorem outline_ev (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (hr : ∃ i, r i ≠ 0) {k : ℕ} {c : Fin (k + 1) → Fin 7} (h : ∀ i, Side N r d (c i) (c (i + 1))) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, HasOutline (pt N P) (vec P r + τ • vec P d) c := by
  have all := eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun j1 => eventually_imp_distrib_left.2 fun j2 => (h i j j1 j2).ev
  filter_upwards [all, (tends _ (vec P d)).eventually_ne (vec_ne hD hr)] with τ h1 h2
  refine outline_of_sign (σ := det3 (P 0) (P 1) (P 2)) h2 fun i j j1 j2 => ?_
  rw [S_eq, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 hD) (h1 i j j1 j2)

theorem lt_ev {A B V : ℝ³} (D : ℝ³) (h : ⟪A, V⟫ < ⟪B, V⟫) : ∀ᶠ τ : ℝ in 𝓝[>] 0, ⟪A, V + τ • D⟫ < ⟪B, V + τ • D⟫ := by
  have f : Continuous fun w : ℝ³ => ⟪B, w⟫ - ⟪A, w⟫ := by fun_prop
  filter_upwards [((f.tendsto V).comp (tends V D)).eventually_const_lt (sub_pos.2 h)] with τ h
  exact sub_pos.1 h

theorem lt_ev' {A B V D : ℝ³} (h : ⟪A, V⟫ = ⟪B, V⟫) (h' : ⟪A, D⟫ < ⟪B, D⟫) : ∀ᶠ τ : ℝ in 𝓝[>] 0, ⟪A, V + τ • D⟫ < ⟪B, V + τ • D⟫ := by
  filter_upwards [self_mem_nhdsWithin] with τ h0
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, h]
  linarith [mul_lt_mul_of_pos_left h' (show 0 < τ from h0)]

/-! ## The sides next to the edge from `K` to `X` -/

section Edge

variable (G : N.Good) (a1 : 1 ≤ N.a) (b1 : 1 ≤ N.b) (u1 : N.u ≤ 1) {ρ : ℝ} (ρ0 : 0 < ρ) (ρ1 : 1 - N.v < ρ * N.b)

/-- The direction of the edge from `K` to `X`. -/
noncomputable def edge (N : Nums) : Fin 3 → ℝ := ![0, N.a, N.u - 1]

/-- The tilt. -/
noncomputable def tilt (ρ : ℝ) : Fin 3 → ℝ := ![1, 0, -ρ]

/-- The tip is hidden behind the edge from `I` to `J`. -/
def TipIn (N : Nums) (ρ : ℝ) : Prop := Lex ((1 - N.u) * (N.c₁ + N.c₂ - 1) + N.a * N.c₃) (ρ * (N.c₁ + N.c₂ - 1) + N.c₃)

/-- The tip is a corner between `I` and `J`. -/
def TipOut (N : Nums) (ρ : ℝ) : Prop := Lex ((1 - N.u) * (1 - N.c₁ - N.c₂) - N.a * N.c₃) (ρ * (1 - N.c₁ - N.c₂) - N.c₃)

/-- `Z` is a corner between `I` and `Y`. -/
def Far (N : Nums) : Prop := 0 < N.a * N.v * (N.p - 1) - (N.b - 1) * (1 - N.u) * N.q

include G a1 b1 u1 ρ0 in
theorem side_01 (t : TipIn N ρ) : Side N (edge N) (tilt ρ) 0 1 := by
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G
  have w := sub_nonneg.2 u1
  unfold TipIn Lex at t
  intro s s1 s2
  fin_cases s
  · exact absurd rfl s1
  · exact absurd rfl s2
  · left; simp [cdet, Nums.e, edge]; nlinarith
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_nonneg w (sub_nonneg.2 a1), mul_pos a u]
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_nonneg w (sub_nonneg.2 b1), mul_pos a v]
  · rcases w.lt_or_eq with h | h
    · left; simp [cdet, Nums.e, edge]; nlinarith [mul_pos h (sub_pos.2 pq)]
    · have h : N.u = 1 := by linarith
      right; constructor <;> simp [cdet, Nums.e, edge, tilt, h]
      nlinarith [mul_pos ρ0 (sub_pos.2 pq)]
  · refine t.imp (fun t => ?_) fun t => ⟨?_, ?_⟩ <;> simp [cdet, Nums.e, edge, tilt]
    · linarith
    · linarith [t.1]
    · linarith [t.2]

include G a1 u1 in
theorem side_13 : Side N (edge N) (tilt ρ) 1 3 := by
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G
  have w := sub_nonneg.2 u1
  have k : 0 < N.a * N.u + (1 - N.u) * (N.a - 1) := by nlinarith [mul_nonneg w (sub_nonneg.2 a1), mul_pos a u]
  intro s s1 s2
  fin_cases s
  · left; simp [cdet, Nums.e, edge]; nlinarith
  · exact absurd rfl s1
  · right; constructor <;> simp [cdet, Nums.e, edge, tilt]; nlinarith
  · exact absurd rfl s2
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_pos b k]
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_pos p k]
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_pos c1 k]

include G a1 b1 u1 ρ1 in
theorem side_34 : Side N (edge N) (tilt ρ) 3 4 := by
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G
  have w := sub_nonneg.2 u1
  have k : 0 < N.a - (1 - N.u) := by linarith
  intro s s1 s2
  fin_cases s
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_pos a v, mul_nonneg a.le (sub_nonneg.2 b1)]
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_pos b k]
  · right; constructor <;> simp [cdet, Nums.e, edge, tilt]
    · ring
    · nlinarith [mul_pos a (sub_pos.2 ρ1)]
  · exact absurd rfl s1
  · exact absurd rfl s2
  · left; simp [cdet, Nums.e, edge]; nlinarith
  · left; simp [cdet, Nums.e, edge]
    nlinarith [mul_pos (mul_pos a b) (sub_pos.2 sum), mul_pos (mul_pos a c1) (show 0 < N.b - 1 + N.v by linarith), mul_pos (mul_pos b c2) k]

include G b1 u1 ρ0 in
/-- The side from `Y` to `I`, if `Z` is hidden. -/
theorem side_40 (f : ¬ Far N) : Side N (edge N) (tilt ρ) 4 0 := by
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G
  have w := sub_nonneg.2 u1
  have b' := sub_nonneg.2 b1
  have k := mul_nonneg b' w
  have av := mul_pos a v
  unfold Far at f
  push Not at f
  intro s s1 s2
  fin_cases s
  · exact absurd rfl s2
  · left; simp [cdet, Nums.e, edge]; nlinarith
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_nonneg a.le b']
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_nonneg a.le b']
  · exact absurd rfl s1
  · rcases f.lt_or_eq with f | f
    · left; simp [cdet, Nums.e, edge]; nlinarith
    · right; constructor <;> simp [cdet, Nums.e, edge, tilt] <;> nlinarith [mul_pos v q, mul_nonneg (mul_nonneg b' ρ0.le) q.le]
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_pos av (show 0 < 1 - N.c₁ by linarith), mul_nonneg k c2.le, mul_nonneg (mul_nonneg a.le b') c3.le]

include G a1 b1 u1 in
/-- The side from `I` to the tip. -/
theorem side_06 (t : TipOut N ρ) : Side N (edge N) (tilt ρ) 0 6 := by
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G
  have w := sub_nonneg.2 u1
  have b' := sub_nonneg.2 b1
  have k : 0 < 1 - N.c₁ := by linarith
  have k2 : 0 < 1 - N.c₁ - N.c₂ := by linarith
  have t' : 0 ≤ (1 - N.u) * (1 - N.c₁ - N.c₂) - N.a * N.c₃ := t.elim le_of_lt fun h => h.1.ge
  have m : 0 < 1 - N.u := by
    by_contra! h
    nlinarith [mul_pos a c3, mul_nonneg (neg_nonneg.2 h) k2.le]
  have e0 : 0 < N.a * N.c₃ + (1 - N.u) * N.c₂ := by nlinarith [mul_pos a c3, mul_pos m c2]
  unfold TipOut Lex at t
  intro s s1 s2
  fin_cases s
  · exact absurd rfl s1
  · refine t.imp (fun t => ?_) fun t => ⟨?_, ?_⟩ <;> simp [cdet, Nums.e, edge, tilt]
    · linarith
    · linarith [t.1]
    · linarith [t.2]
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_pos k (show 0 < N.a - (1 - N.u) by linarith)]
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_pos k (show 0 < N.a - (1 - N.u) by linarith)]
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_pos (mul_pos a k) v, mul_nonneg e0.le b']
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_pos (mul_pos k m) (sub_pos.2 pq), mul_pos p e0]
  · exact absurd rfl s2

include G a1 b1 u1 in
/-- The side from the tip to `J`. -/
theorem side_61 (t : TipOut N ρ) : Side N (edge N) (tilt ρ) 6 1 := by
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G
  have w := sub_nonneg.2 u1
  have b' := sub_nonneg.2 b1
  have k2 : 0 < 1 - N.c₁ - N.c₂ := by linarith
  have t' : 0 ≤ (1 - N.u) * (1 - N.c₁ - N.c₂) - N.a * N.c₃ := t.elim le_of_lt fun h => h.1.ge
  have m : 0 < 1 - N.u := by
    by_contra! h
    nlinarith [mul_pos a c3, mul_nonneg (neg_nonneg.2 h) k2.le]
  have k : 0 < N.a - (1 - N.u) := by linarith
  unfold TipOut Lex at t
  intro s s1 s2
  fin_cases s
  · refine t.imp (fun t => ?_) fun t => ⟨?_, ?_⟩ <;> simp [cdet, Nums.e, edge, tilt]
    · linarith
    · linarith [t.1]
    · linarith [t.2]
  · exact absurd rfl s2
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_pos c1 k]
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_pos c1 k]
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_pos (mul_pos a c1) v, mul_nonneg b.le t', mul_nonneg (mul_nonneg c1.le m.le) b']
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_pos (mul_pos c1 m) (sub_pos.2 pq), mul_nonneg p.le t']
  · exact absurd rfl s1

include G a1 b1 u1 in
/-- The side from `Y` to `Z`, if `Z` is a corner. -/
theorem side_45 (f : Far N) : Side N (edge N) (tilt ρ) 4 5 := by
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G
  have w := sub_nonneg.2 u1
  have b' := sub_nonneg.2 b1
  have k : 0 < N.a - (1 - N.u) := by linarith
  unfold Far at f
  have hC : 0 < N.a * N.p * N.v - (1 - N.u) * N.b * N.q := by
    rcases le_total N.p N.b with h | h
    · have p1 : 0 < N.p - 1 := by
        by_contra! h'
        nlinarith [mul_nonneg (mul_pos a v).le (neg_nonneg.2 h'), mul_nonneg (mul_nonneg b' w) q.le]
      have : 0 < (N.p - 1) * (N.a * N.v - (1 - N.u) * N.q) := by nlinarith [mul_nonneg (mul_nonneg w q.le) (sub_nonneg.2 h)]
      nlinarith [pos_of_mul_pos_right this p1.le]
    · nlinarith [mul_nonneg a.le (sub_nonneg.2 h)]
  have hJ : 0 < N.a * N.p * N.v - (1 - N.u) * (N.p - N.b * (1 - N.q)) := by
    rcases le_total N.p N.b with h | h
    · nlinarith [mul_nonneg w (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg k.le (sub_nonneg.2 h)]
  have hK : 0 < N.a * N.b - N.p * (1 - N.v) * N.a - N.q * (1 - N.u) * N.b := by linarith
  intro s s1 s2
  fin_cases s
  · left; simp [cdet, Nums.e, edge]; nlinarith
  · left; simp [cdet, Nums.e, edge]; nlinarith
  · left; simp [cdet, Nums.e, edge]; nlinarith
  · left; simp [cdet, Nums.e, edge]; nlinarith
  · exact absurd rfl s1
  · exact absurd rfl s2
  · left; simp [cdet, Nums.e, edge]
    nlinarith [mul_pos c1 f, mul_pos c2 hJ, mul_pos c3 hK, mul_pos (sub_pos.2 sum) hC]

include G b1 u1 ρ0 in
/-- The side from `Z` to `I`, if `Z` is a corner. -/
theorem side_50 (f : Far N) : Side N (edge N) (tilt ρ) 5 0 := by
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G
  have w := sub_nonneg.2 u1
  have b' := sub_nonneg.2 b1
  unfold Far at f
  have p1 : 0 < N.p - 1 := by
    by_contra! h'
    nlinarith [mul_nonneg (mul_pos a v).le (neg_nonneg.2 h'), mul_nonneg (mul_nonneg b' w) q.le]
  have mq := mul_nonneg w q.le
  intro s s1 s2
  fin_cases s
  · exact absurd rfl s2
  · rcases w.lt_or_eq with h | h
    · left; simp [cdet, Nums.e, edge]; nlinarith [mul_pos h (sub_pos.2 pq)]
    · have h : N.u = 1 := by linarith
      right; constructor <;> simp [cdet, Nums.e, edge, tilt, h]
      nlinarith [mul_pos ρ0 (sub_pos.2 pq)]
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_pos a p1]
  · left; simp [cdet, Nums.e, edge]; nlinarith [mul_pos a p1]
  · left; simp [cdet, Nums.e, edge]; nlinarith
  · exact absurd rfl s1
  · left; simp [cdet, Nums.e, edge]
    nlinarith [mul_pos p1 (mul_pos a c3), mul_nonneg p1.le (mul_nonneg w c2.le), mul_nonneg mq (show 0 ≤ 1 - N.c₁ by linarith)]

end Edge

/-! ## The sides next to the view `K` -/

section View

variable (G : N.Good) (ha : N.a = 1) (b1 : 1 ≤ N.b) (hZ : N.b * (1 - N.q) < N.p) {x y : ℝ}

/-- The view `K`. -/
noncomputable def third : Fin 3 → ℝ := ![0, 0, 1]

include G b1 in
theorem ck_24 (hy : 0 < y) : Side N third ![x, y, 0] 2 4 := by
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G
  intro s s1 s2
  fin_cases s
  · right; constructor <;> simp [cdet, Nums.e, third]; nlinarith
  · left; simpa [cdet, Nums.e, third] using b
  · exact absurd rfl s1
  · left; simp [cdet, Nums.e, third]; positivity
  · exact absurd rfl s2
  · left; simp [cdet, Nums.e, third]; positivity
  · left; simp [cdet, Nums.e, third]; positivity

include G hZ ha b1 in
theorem ck_45 (h : 1 < N.b ∨ N.q * x + (1 - N.p) * y < 0) : Side N third ![x, y, 0] 4 5 := by
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G
  have b' := sub_nonneg.2 b1
  intro s s1 s2
  fin_cases s
  · rcases b1.lt_or_eq with h' | h'
    · left; simp [cdet, Nums.e, third]; nlinarith [mul_pos q (sub_pos.2 h')]
    · have h := h.resolve_left h'.ge.not_gt
      right; constructor <;> simp [cdet, Nums.e, third, ← h']; nlinarith [mul_pos v (neg_pos.2 h)]
  · left; simp [cdet, Nums.e, third]; nlinarith
  · left; simp [cdet, Nums.e, third]; nlinarith [mul_pos b q]
  · left; simp [cdet, Nums.e, third, ha]; nlinarith
  · exact absurd rfl s1
  · exact absurd rfl s2
  · left; simp [cdet, Nums.e, third]
    nlinarith [mul_nonneg c1.le (mul_nonneg q.le b'), mul_pos c2 (sub_pos.2 hZ), mul_pos (show 0 < 1 - N.c₁ - N.c₂ by linarith) (mul_pos b q)]

include G hZ in
theorem ck_51 (ha : N.a = 1) (h : 0 < (1 - N.q) * x + N.p * y) : Side N third ![x, y, 0] 5 1 := by
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G
  intro s s1 s2
  fin_cases s
  · left; simp [cdet, Nums.e, third]; nlinarith
  · exact absurd rfl s2
  · left; simp [cdet, Nums.e, third]; nlinarith
  · right; constructor <;> simp [cdet, Nums.e, third, ha] <;> nlinarith [mul_pos u h]
  · left; simp [cdet, Nums.e, third]; nlinarith
  · exact absurd rfl s1
  · left; simp [cdet, Nums.e, third]; nlinarith [mul_pos p (show 0 < 1 - N.c₁ - N.c₂ by linarith), mul_pos c1 (sub_pos.2 pq)]

include G in
theorem ck_12 (ha : N.a = 1) (h : x < 0) : Side N third ![x, y, 0] 1 2 := by
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G
  intro s s1 s2
  fin_cases s
  · left; simp [cdet, Nums.e, third]
  · exact absurd rfl s1
  · exact absurd rfl s2
  · right; constructor <;> simp [cdet, Nums.e, third, ha]; nlinarith
  · left; simpa [cdet, Nums.e, third] using b
  · left; simpa [cdet, Nums.e, third] using p
  · left; simpa [cdet, Nums.e, third] using c1

include G in
theorem ck_20 (b1 : 1 < N.b) (h : y < 0) : Side N third ![x, y, 0] 2 0 := by
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G
  intro s s1 s2
  fin_cases s
  · exact absurd rfl s2
  · left; simp [cdet, Nums.e, third]
  · exact absurd rfl s1
  · left; simpa [cdet, Nums.e, third] using a
  · right; constructor <;> simp [cdet, Nums.e, third]; nlinarith
  · left; simpa [cdet, Nums.e, third] using q
  · left; simpa [cdet, Nums.e, third] using c2

include G in
theorem ck_04 (b1 : 1 < N.b) (h : y < 0) : Side N third ![x, y, 0] 0 4 := by
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G
  have b' := sub_pos.2 b1
  intro s s1 s2
  fin_cases s
  · exact absurd rfl s1
  · left; simpa [cdet, Nums.e, third] using b1
  · right; constructor <;> simp [cdet, Nums.e, third]; nlinarith
  · left; simp [cdet, Nums.e, third]; nlinarith [mul_pos b' a]
  · exact absurd rfl s2
  · left; simp [cdet, Nums.e, third]; nlinarith [mul_pos b' q]
  · left; simp [cdet, Nums.e, third]; nlinarith [mul_pos b' c2]

include G hZ in
theorem ck_53 (ha : N.a = 1) (h : (1 - N.q) * x + N.p * y < 0) : Side N third ![x, y, 0] 5 3 := by
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G
  intro s s1 s2
  fin_cases s
  · left; simp [cdet, Nums.e, third, ha]; nlinarith
  · right; constructor <;> simp [cdet, Nums.e, third, ha]
    · ring
    · nlinarith [mul_pos u (neg_pos.2 h)]
  · left; simp [cdet, Nums.e, third, ha]; nlinarith
  · exact absurd rfl s2
  · left; simp [cdet, Nums.e, third, ha]; nlinarith
  · exact absurd rfl s1
  · left; simp [cdet, Nums.e, third, ha]; nlinarith [mul_pos p (show 0 < 1 - N.c₁ - N.c₂ by linarith), mul_pos c1 (sub_pos.2 pq)]

include G in
theorem ck_32 (ha : N.a = 1) (h : 0 < x) : Side N third ![x, y, 0] 3 2 := by
  obtain ⟨a, b, u, v, p, q, c1, c2, c3, sum, pq, low⟩ := G
  intro s s1 s2
  fin_cases s
  · left; simp [cdet, Nums.e, third, ha]
  · right; constructor <;> simp [cdet, Nums.e, third, ha]; nlinarith
  · exact absurd rfl s2
  · exact absurd rfl s1
  · left; simpa [cdet, Nums.e, third, ha] using b
  · left; simpa [cdet, Nums.e, third, ha] using p
  · left; simpa [cdet, Nums.e, third, ha] using c1

end View

end MinimalityExtra.TiePair
